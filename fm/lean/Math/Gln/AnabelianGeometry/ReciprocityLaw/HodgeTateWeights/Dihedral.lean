import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights.Dihedral
open DihedralGroup

def reduce {m n : ℕ} (h : n ∣ m) : DihedralGroup m →* DihedralGroup n :=
  MonoidHom.mk' (fun
    | r i => r (ZMod.castHom h (ZMod n) i)
    | sr i => sr (ZMod.castHom h (ZMod n) i)) <| by
    rintro (i | i) (j | j) <;> simp [-ZMod.castHom_apply]

theorem reduce_r {m n : ℕ} (h : n ∣ m) (i : ZMod m) :
    reduce h (r i) = r (ZMod.castHom h (ZMod n) i) := rfl

theorem reduce_sr {m n : ℕ} (h : n ∣ m) (i : ZMod m) :
    reduce h (sr i) = sr (ZMod.castHom h (ZMod n) i) := rfl

theorem reduce_reduce {l m n : ℕ} (h : n ∣ m) (h' : m ∣ l) (x : DihedralGroup l) :
    reduce h (reduce h' x) = reduce (h.trans h') x := by
  cases x <;> simp only [reduce_r, reduce_sr, ← RingHom.comp_apply, ZMod.castHom_comp]

def scale {n : ℕ} (u : ZMod n) : DihedralGroup n →* DihedralGroup n :=
  MonoidHom.mk' (fun
    | r i => r (i * u)
    | sr i => sr (i * u)) <| by
    rintro (i | i) (j | j) <;> simp [add_mul, sub_mul]

theorem scale_r {n : ℕ} (u i : ZMod n) : scale u (r i) = r (i * u) := rfl

theorem scale_sr {n : ℕ} (u i : ZMod n) : scale u (sr i) = sr (i * u) := rfl

theorem prod_ofFn_r {n l : ℕ} (a : Fin l → ZMod n) :
    (List.ofFn fun j => r (a j)).prod = r (∑ j, a j) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [List.ofFn_succ, List.prod_cons, ih, r_mul_r, Fin.sum_univ_succ]

variable {p : ℕ} [Fact p.Prime]

theorem reduce_scale {m n : ℕ} (h : m ≤ n) (u : ℤ_[p]) (x : DihedralGroup (p ^ n)) :
    reduce (pow_dvd_pow p h) (scale (PadicInt.toZModPow n u) x) =
      scale (PadicInt.toZModPow m u) (reduce (pow_dvd_pow p h) x) := by
  rw [← PadicInt.zmod_cast_comp_toZModPow m n h]
  cases x <;> simp only [scale_r, scale_sr, reduce_r, reduce_sr, map_mul, RingHom.comp_apply]

theorem dist_le_iff_toZModPow_eq {x y : ℤ_[p]} {n : ℕ} :
    dist x y ≤ (p : ℝ) ^ (-n : ℤ) ↔ PadicInt.toZModPow n x = PadicInt.toZModPow n y := by
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, sub_eq_zero]

theorem exists_padicInt_forall (P : ∀ n : ℕ, ZMod (p ^ n) → Prop) (hP : ∀ n, ∃ i : ℤ, P n i)
    (hle : ∀ n (u : ℤ_[p]), P (n + 1) (PadicInt.toZModPow _ u) → P n (PadicInt.toZModPow n u)) :
    ∃ u : ℤ_[p], ∀ n, P n (PadicInt.toZModPow n u) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.Prime.pos Fact.out)
  have hloc (n : ℕ) : IsLocallyConstant (PadicInt.toZModPow (p := p) n) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x => Filter.mem_of_superset
      (Metric.closedBall_mem_nhds x (zpow_pos hp (-n))) fun _ hy => dist_le_iff_toZModPow_eq.1 hy
  have hcl (n : ℕ) : IsClosed {u : ℤ_[p] | P n (PadicInt.toZModPow n u)} := ⟨hloc n {a | ¬ P n a}⟩
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => {u : ℤ_[p] | P n (PadicInt.toZModPow n u)}) hle
    (fun n => (hP n).elim fun i hi => ⟨i, by simpa using hi⟩) (hcl 0).isCompact hcl
  exact ⟨u, Set.mem_iInter.1 hu⟩

theorem exists_padicInt (a : ∀ n : ℕ, ZMod (p ^ n))
    (ha : ∀ (m n : ℕ) (h : m ≤ n), ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (a n) = a m) :
    ∃ z : ℤ_[p], ∀ n, PadicInt.toZModPow n z = a n :=
  exists_padicInt_forall (fun n x => x = a n) (fun _ => ZMod.intCast_surjective _) fun n u h => by
    rw [← ha n (n + 1) n.le_succ, ← h, ← RingHom.comp_apply,
      PadicInt.zmod_cast_comp_toZModPow n (n + 1) n.le_succ]

theorem continuous_of_toZModPow {X : Type*} [TopologicalSpace X] {φ : X → ℤ_[p]}
    (h : ∀ n, IsLocallyConstant fun x => PadicInt.toZModPow n (φ x)) : Continuous φ := by
  refine Metric.continuous_iff'.2 fun x ε hε => ?_
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
  filter_upwards [(h n).eventually_eq x] with y hy
  exact (dist_le_iff_toZModPow_eq.2 hy).trans_lt hn

theorem exists_character {F : Type*} [Group F] [TopologicalSpace F]
    (f : ∀ n : ℕ, F →* DihedralGroup (p ^ n)) (hf : ∀ n, IsLocallyConstant (f n))
    (hred : ∀ (m n : ℕ) (h : m ≤ n) (x : F), reduce (pow_dvd_pow p h) (f n x) = f m x) (x : F)
    (c : ℤ) (hx : ∀ n, f n x = r c) :
    ∃ (U : Subgroup F) (hU : x ∈ U) (φ : U → ℚ_[p]), IsOpen (U : Set F) ∧ U.index ∣ 2 ∧
      Continuous φ ∧ (∀ u v, φ (u * v) = φ u + φ v) ∧ φ ⟨x, hU⟩ = c := by
  have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 rfl
  have hU : x ∈ (f 0).ker := (hx 0).trans (congrArg r (Subsingleton.elim _ 0))
  have hrot (u : (f 0).ker) (n : ℕ) : ∃ a, f n u = r a := by
    have h := (hred 0 n n.zero_le u).trans u.2
    rcases hu : f n u with a | a
    · exact ⟨a, rfl⟩
    · rw [hu, reduce_sr, one_def] at h
      cases h
  have hlim (u : (f 0).ker) : ∃ z : ℤ_[p], ∀ n, r (PadicInt.toZModPow n z) = f n u := by
    choose a ha using hrot u
    obtain ⟨z, hz⟩ := exists_padicInt a fun m n h => r.inj <| by
      rw [← reduce_r, ← ha, hred m n h, ha]
    exact ⟨z, fun n => by rw [hz, ha]⟩
  choose φ hφ using hlim
  refine ⟨(f 0).ker, hU, fun u => φ u, hf 0 {1}, ?_, ?_, fun u v => ?_, ?_⟩
  · rw [Subgroup.index_ker]
    exact (Subgroup.card_subgroup_dvd_card _).trans (by rw [nat_card, pow_zero, mul_one])
  · refine continuous_subtype_val.comp (continuous_of_toZModPow fun n => ?_)
    refine IsLocallyConstant.desc _ r ?_ fun _ _ => r.inj
    simpa only [Function.comp_def, hφ] using
      (hf n).comp_continuous (continuous_subtype_val (p := (· ∈ (f 0).ker)))
  · have h : φ (u * v) = φ u + φ v := PadicInt.ext_of_toZModPow.1 fun n => r.inj <| by
      rw [map_add, ← r_mul_r, hφ, hφ, hφ, Subgroup.coe_mul, map_mul]
    simp only [h, PadicInt.coe_add]
  · have h : φ ⟨x, hU⟩ = c := PadicInt.ext_of_toZModPow.1 fun n => r.inj <| by
      rw [hφ, map_intCast, ← hx]
    simp only [h, PadicInt.coe_intCast]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights.Dihedral
