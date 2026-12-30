import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part05

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.G
open Filter Topology Multiplicative Subgroup ProPGrothendieck.CurveTowers.X.E ProPGrothendieck.MotivicMarkedExtensions.T1.B
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {P A : Type} [Group P] [TopologicalSpace P] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] {O : Subgroup P} {f : P → A} {d x z : P}
  {τ : P →* Multiplicative ℤ_[p]} {σ : Multiplicative ℤ_[p] →* P} {k : ℕ} {c κ : MulAut P}
variable (τ O z) in
def HfK : Submonoid (MulAut P) where
  carrier := {κ | Continuous κ ∧ (∀ d, τ (κ d) = τ d) ∧ (∀ d ∈ O, κ d ∈ O) ∧ κ z * z⁻¹ ∈ O}
  mul_mem' a b := ⟨a.1.comp b.1, fun d => (a.2.1 _).trans (b.2.1 d), fun d m => a.2.2.1 _ (b.2.2.1 d m), by simpa [mul_assoc] using mul_mem (a.2.2.1 _ b.2.2.2) a.2.2.2⟩
  one_mem' := ⟨continuous_id, fun _ => rfl, fun _ => _root_.id, by simp⟩
theorem aut_apply_mem_inf_ker (h : κ ∈ HfK O z τ) : ∀ d ∈ O ⊓ τ.ker, κ d ∈ O ⊓ τ.ker := fun d m => ⟨h.2.2.1 d m.1, (h.2.1 d).trans m.2⟩
theorem hf_kl (h : κ ∈ HfK O z τ) (k) : ∀ d ∈ O ⊓ LevelSubgroupAt τ k, κ d ∈ O ⊓ LevelSubgroupAt τ k := fun d m => ⟨h.2.2.1 d m.1, mem_level_iff_pow_dvd.2 (h.2.1 d ▸ mem_level_iff_pow_dvd.1 m.2)⟩
theorem aut_apply_mul_inv_mem_inf_ker (h : κ ∈ HfK O z τ) (m : κ d * d⁻¹ ∈ O) : κ d * d⁻¹ ∈ O ⊓ τ.ker := ⟨m, by simp [h.2.1]⟩
omit [TopologicalSpace P] in
theorem hf_l0 (k) : O ⊓ τ.ker ≤ O ⊓ LevelSubgroupAt τ k := fun d u => ⟨u.1, mem_level_iff_pow_dvd.2 (by simp [show τ d = 1 from u.2])⟩
omit [TopologicalSpace P] in
theorem hf_lm {j} (h : j ≤ k) : O ⊓ LevelSubgroupAt τ k ≤ O ⊓ LevelSubgroupAt τ j := fun _ u => ⟨u.1, mem_level_iff_pow_dvd.2 ((pow_dvd_pow _ h).trans (mem_level_iff_pow_dvd.1 u.2))⟩
omit hp in
theorem exists_coprime_pow_apply_mul_inv_mem_openSubgroup (h : HasOrderPrimeToP p c) (W : OpenSubgroup P) : ∃ m, ¬ p ∣ m ∧ ∀ n y, (c ^ (m * n)) y * y⁻¹ ∈ W := (h.2 W).imp fun m u => ⟨u.1, fun n y => n.rec (by simp) fun n v => by
  simpa [Nat.mul_succ, add_comm, pow_add, mul_assoc] using mul_mem (u.2 ((c ^ (m * n)) y)) v⟩
variable (τ σ O) in
def HfC : Prop := Continuous τ ∧ Continuous σ ∧ (∀ y, τ (σ y) = y) ∧ (∀ y, (p : ℤ_[p]) ∣ y → σ (ofAdd y) ∈ O) ∧ IsOpen (O : Set P)
variable (C : HfC O τ σ) (k0 : k ≠ 0)
include C k0
theorem section_mem_inf_level_of_pow_dvd {y} (h : (p : ℤ_[p]) ^ k ∣ y) : σ (ofAdd y) ∈ O ⊓ LevelSubgroupAt τ k := ⟨C.2.2.2.1 y ((dvd_pow_self _ k0).trans h), mem_level_iff_pow_dvd.2 (by rwa [C.2.2.1])⟩
theorem mul_section_inv_mem_inf_ker (m : d ∈ O ⊓ LevelSubgroupAt τ k) : d * (σ (τ d))⁻¹ ∈ O ⊓ τ.ker := ⟨O.mul_mem m.1 (O.inv_mem (section_mem_inf_level_of_pow_dvd C k0 (mem_level_iff_pow_dvd.1 m.2)).1), by simp [C.2.2.1]⟩
theorem hf_z {E : P → ℤ_[p]} (h : E ∈ HfA _ (O ⊓ LevelSubgroupAt τ k)) (a : ∀ x ∈ O ⊓ τ.ker, (p : ℤ_[p]) ∣ E x) (b : (p : ℤ_[p]) ∣ E (σ (ofAdd (p ^ k)))) : ∀ d ∈ O ⊓ LevelSubgroupAt τ k, (p : ℤ_[p]) ∣ E d := fun d m => by
  obtain ⟨y, e⟩ := mem_level_iff_pow_dvd.1 m.2
  have v : E (σ (ofAdd (p ^ k * y))) = y * E (σ (ofAdd (p ^ k))) := PadicInt.denseRange_natCast.induction_on y (isClosed_eq (h.1.comp_continuous (C.2.1.comp (continuous_ofAdd.comp (continuous_const_mul _)))
    fun y => section_mem_inf_level_of_pow_dvd C k0 (dvd_mul_right _ y)) (continuous_mul_const _)) fun n => by rw [← hf_pow h (section_mem_inf_level_of_pow_dvd C k0 dvd_rfl), ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul']
  have := a _ (mul_section_inv_mem_inf_ker C k0 m)
  rw [← ofAdd_toAdd (τ d), hf_div h m (section_mem_inf_level_of_pow_dvd C k0 (mem_level_iff_pow_dvd.1 m.2)), e, v] at this
  simpa using this.add (b.mul_left y)
variable [IsTopologicalGroup P] [N : O.Normal]
theorem exists_extension_to_level_of_conj_invariant [T2Space A] (h : f ∈ HfA A (O ⊓ τ.ker)) (i : ∀ x ∈ O ⊓ τ.ker, f (σ (ofAdd (p ^ k)) * x * (σ (ofAdd (p ^ k)))⁻¹) = f x) : ∃ F ∈ HfA A (O ⊓ LevelSubgroupAt τ k), ∀ x ∈ O ⊓ τ.ker, F x = f x := by
  have n : (O ⊓ τ.ker).Normal := inferInstance
  have c := C.2.1.comp (continuous_ofAdd.comp (continuous_const_mul ((p : ℤ_[p]) ^ k)))
  have v (x) (m : x ∈ O ⊓ τ.ker) (y) : f (σ (ofAdd (p ^ k * y)) * x * (σ (ofAdd (p ^ k * y)))⁻¹) = f x := PadicInt.denseRange_natCast.induction_on y
    (isClosed_eq (h.1.comp_continuous ((c.mul continuous_const).mul c.inv) fun _ => n.conj_mem x m _) continuous_const) fun j => j.rec (by simp) fun j u => by
      rw [← u, ← i _ (n.conj_mem x m (σ (ofAdd (p ^ k * j)))), Nat.cast_succ, mul_add, mul_one, add_comm, ofAdd_add, map_mul]; congr 1; group
  refine ⟨fun d => f (d * (σ (τ d))⁻¹), ⟨h.1.comp (continuous_id.mul (C.2.1.comp C.1).inv).continuousOn fun d => mul_section_inv_mem_inf_ker C k0, fun a m b u => ?_⟩, fun x m => by simp [show τ x = 1 from m.2]⟩
  obtain ⟨y, e⟩ := mem_level_iff_pow_dvd.1 m.2
  beta_reduce
  rw [← v _ (mul_section_inv_mem_inf_ker C k0 u) y, ← e, ← h.2 _ (mul_section_inv_mem_inf_ker C k0 m) _ (n.conj_mem _ (mul_section_inv_mem_inf_ker C k0 u) _), ofAdd_toAdd, map_mul, map_mul]; congr 1; group
variable [CompactSpace P] [TotallyDisconnectedSpace P]
theorem eq_zero_on_ker_of_stable_of_level_extension_zero (V : Set (P → ZMod p)) (a : ∀ f ∈ V, f ∈ HfA _ (O ⊓ τ.ker) ∧ f ∘ MulAut.conj (σ (ofAdd (p ^ k))) - f ∈ V)
    (b : ∀ f ∈ V, ∀ F ∈ HfA _ (O ⊓ LevelSubgroupAt τ k), (∀ x ∈ O ⊓ τ.ker, F x = f x) → ∀ x ∈ O ⊓ τ.ker, f x = 0) : ∀ f ∈ V, ∀ x ∈ O ⊓ τ.ker, f x = 0 := by
  have n : (O ⊓ τ.ker).Normal := inferInstance
  obtain ⟨s, hs⟩ : ∃ s, s = σ (ofAdd (p ^ k)) := ⟨_, rfl⟩
  let S : Module.End (ZMod p) (P → ZMod p) := LinearMap.funLeft _ _ (MulAut.conj s)
  have u (j : ℕ) : ∀ f ∈ V, (∀ x ∈ O ⊓ τ.ker, ((S - 1) ^ j) f x = 0) → ∀ x ∈ O ⊓ τ.ker, f x = 0 := j.rec (fun _ _ => _root_.id) fun j u f m h => by
    obtain ⟨F, F1, F2⟩ := exists_extension_to_level_of_conj_invariant C k0 (a f m).1 fun x v => sub_eq_zero.1 (u _ (a f m).2 (by rw [← hs]; rw [pow_succ] at h; exact h) x v)
    exact b f m F F1 F2
  have w (j : ℕ) : ∀ f x, (S ^ j) f x = f (s ^ j * x * (s ^ j)⁻¹) := j.rec (by simp) fun j u f x => by
    rw [pow_succ, Module.End.mul_apply, u]; exact congrArg f (by simp [pow_succ', mul_assoc])
  intro f m
  obtain ⟨W, e⟩ := exists_openNormalSubgroup_map_mem_nhds_zero (a f m).1 (isOpen_discrete {0}) rfl
  obtain ⟨j, t⟩ := (((C.2.1.comp (continuous_ofAdd.comp (continuous_mul_const ((p : ℤ_[p]) ^ k)))).tendsto' 0 1 (by simp)).comp
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl))).eventually (W.isOpen.mem_nhds W.one_mem) |>.exists
  replace t : s ^ p ^ j ∈ W.toSubgroup := by rw [hs, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_pow]; exact t
  have := charP_of_injective_algebraMap (algebraMap (ZMod p) (Module.End (ZMod p) (P → ZMod p))).injective p
  refine u (p ^ j) f m fun x v => ?_
  rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right S), one_pow, LinearMap.sub_apply, Pi.sub_apply, w, Module.End.one_apply, ← hf_div (a f m).1 (n.conj_mem x v _) v]
  exact e _ (show _ ∈ W.toSubgroup by simpa only [mul_assoc] using mul_mem t (W.2.conj_mem _ (inv_mem t) x)) (mul_mem (n.conj_mem x v _) (inv_mem v))
omit k0 in
theorem hf_or (q : HasOrderPrimeToP p c) (K : c ∈ HfK O z τ) (o : IsOpen (GoodReductionTowerFrames.Lw (O ⊓ LevelSubgroupAt τ 1) p : Set P)) : ∃ m ≠ 0, ∀ E ∈ HfA ℤ_[p] (O ⊓ τ.ker), ∀ x ∈ O ⊓ τ.ker, E ((c ^ m) x) = E x := by
  have n : (O ⊓ τ.ker).Normal := inferInstance
  obtain ⟨m, m0, w⟩ := exists_coprime_pow_apply_mul_inv_mem_openSubgroup q ⟨_, o⟩
  have km (i : ℕ) := aut_apply_mem_inf_ker (pow_mem K i)
  have co {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] {f} (h : f ∈ HfA A (O ⊓ τ.ker)) := sub_mem (hf_co h _ (pow_mem K m).1 (km m)) h
  have tl {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] {f} (h : f ∈ HfA A (O ⊓ τ.ker)) {S} (o : IsOpen S) (z : 0 ∈ S) : ∃ j, ¬ p ∣ j ∧ ∀ x ∈ O ⊓ τ.ker, ∑ i ∈ Finset.range j, (f ∘ ⇑(c ^ m) - f) ((c ^ (m * i)) x) ∈ S := by
    obtain ⟨W, e⟩ := exists_openNormalSubgroup_map_mem_nhds_zero h o z
    refine (exists_coprime_pow_apply_mul_inv_mem_openSubgroup q W.1).imp fun j u => ⟨u.1, fun x v => ?_⟩
    convert e _ (u.2 m x) (mul_mem (km _ x v) (inv_mem v)) using 1
    rw [hf_div h (km _ x v) v, mul_comm j]
    exact (Finset.sum_congr rfl fun i _ => by simp [Nat.mul_succ, add_comm, pow_add]).trans (Finset.sum_range_sub (fun i => f ((c ^ (m * i)) x)) j)
  have s1 (f) (h : f ∈ HfA (ZMod p) (O ⊓ τ.ker)) : ∀ x ∈ O ⊓ τ.ker, (f ∘ ⇑(c ^ m) - f) x = 0 := by
    obtain ⟨j, j0, t⟩ := tl h (isOpen_discrete {0}) rfl
    refine eq_zero_on_ker_of_stable_of_level_extension_zero C one_ne_zero {g ∈ HfA _ (O ⊓ τ.ker) | ∀ x ∈ O ⊓ τ.ker, ∑ i ∈ Finset.range j, g ((c ^ (m * i)) x) = 0} (fun g u => ⟨u.1, sub_mem (hf_co u.1 _ (hf_cc _) fun d v => n.conj_mem d v _) u.1, fun x v => ?_⟩) (fun g u F F1 F2 x v => ?_) _ ⟨co h, t⟩
    · have s := (section_mem_inf_level_of_pow_dvd C one_ne_zero dvd_rfl).1
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, u.2 x v, sub_zero]
      rw [← u.2 _ (n.conj_mem x v (σ (ofAdd (p ^ 1))))]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_mul, map_mul, map_inv, hf_c2 u.1 (aut_apply_mul_inv_mem_inf_ker (pow_mem K _) (mul_mem ((pow_mem K _).2.2.1 _ s) (inv_mem s))) (km _ x v)]; rfl
    have := u.2 x v
    rw [Finset.sum_congr rfl (g := fun _ => g x) fun i _ => ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    · exact (mul_eq_zero.1 this).resolve_left (mt (ZMod.natCast_eq_zero_iff _ _).1 j0)
    have r := mul_mem (km (m * i) x v) (inv_mem v)
    rw [← sub_eq_zero, ← hf_div u.1 (km _ x v) v, ← F2 _ r]
    exact (GoodReductionTowerFrames.mem_Lw_iff_locallyConstant (d := ⟨_, hf_l0 1 r⟩)).1 (w i x) (hf_hom F1) ((IsLocallyConstant.iff_continuous _).2 (hf_hc F1))
  have s2 (f) (h : f ∈ HfA (ZMod p) (O ⊓ τ.ker)) (x) (v : x ∈ O ⊓ τ.ker) (i : ℕ) : f ((c ^ (m * i)) x) = f x := i.rec (by simp) fun i u => by
    rw [← u, Nat.mul_succ, add_comm, pow_add]; exact sub_eq_zero.1 (s1 f h _ (km _ x v))
  refine ⟨m, fun e => m0 (e ▸ dvd_zero p), fun E h x v => sub_eq_zero.1 (padicInt_eq_zero_of_forall_pow_dvd₆ fun j => ?_)⟩
  induction j generalizing x with
  | zero => simp
  | succ j u =>
    have p0 : (p : ℤ_[p]) ^ j ≠ 0 := pow_ne_zero _ (NeZero.ne _)
    obtain ⟨G, G1, G2⟩ := exists_div_continuousHomOn_of_dvd (E ∘ ⇑(c ^ m) - E) p0
    obtain ⟨l, l0, t⟩ := tl h (hf_op (j + 1)) (dvd_zero _)
    have := t x v
    rw [Finset.sum_congr rfl fun i _ => G1 _ (u _ (km _ x v)), ← Finset.mul_sum, Set.mem_ofPred, pow_succ, mul_dvd_mul_iff_left p0, ← r1_z, map_sum,
      Finset.sum_congr rfl (f := fun i => (G ((c ^ (m * i)) x)).toZMod) (g := fun _ => (G x).toZMod) fun i _ => s2 _ (hf_rd (G2 _ (co h) u)) x v i] at this
    exact (pow_succ (p : ℤ_[p]) j).dvd.trans ((mul_dvd_mul_left _ (hf_nz l0 ((r1_z _).1 (by simpa using this)))).trans (G1 x (u x v)).symm.dvd)
end ProPGrothendieck.MotivicMarkedExtensions.T1.G
