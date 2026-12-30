import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms
noncomputable section
namespace ArtinSoluble.L.Rep.Ind
open Matrix C.Gal Module IsLocalRing
variable {A R R' Γ ι : Type} [CommRing A] [CommRing R] [CommRing R'] [Algebra A R] [Fintype ι] [DecidableEq ι]

theorem val_sum (c : Γ →₀ R) (a : ι → R) (z : ι → Γ → R) : val c (fun g => ∑ i, a i * z i g) = ∑ i, a i * val c (z i) := by
  simp only [val_eq, Finset.mul_sum, mul_left_comm]; exact Finset.sum_comm

theorem val_map (f : R →+* R') (c : Γ →₀ R) (z : Γ → R) : val (c.mapRange f f.map_zero) (fun g => f (z g)) = f (val c z) := by
  simp [val, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, map_finsuppSum]

def KillsCoboundaries (χ : Γ → R) (c : Γ →₀ R) : Prop := val c (χ · - 1) = 0

theorem KillsCoboundaries.map {χ : Γ → R} {c} (h : KillsCoboundaries χ c) (f : R →+* R') {χ'} (e : ∀ g, f (χ g) = χ' g) : KillsCoboundaries χ' (c.mapRange f f.map_zero) := by
  have := (val_map f c _).trans (congrArg f h)
  simpa only [KillsCoboundaries, map_sub, map_one, e, map_zero] using this

theorem exists_points {k : Type} [Field k] [Nonempty Γ] : ∀ (n : ℕ) (V : Submodule k (Γ → Unit → k)) [FiniteDimensional k V],
    finrank k V ≤ n → ∃ g : Fin n → Γ, ∀ h ∈ V, (∀ i, h (g i) = 0) → h = 0
  | 0, V, _, h => ⟨Fin.elim0, by simp [Submodule.finrank_eq_zero.1 (Nat.le_zero.1 h)]⟩
  | n + 1, V, _, le => by
    by_cases! a : ∀ h ∈ V, ∀ g, h g = 0
    · exact ⟨Classical.ofNonempty, fun h hh _ => funext (a h hh)⟩
    obtain ⟨h, hh, x, hx⟩ := a
    obtain ⟨g, hg⟩ := exists_points n (V ⊓ LinearMap.ker (LinearMap.proj x))
      (Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 fun a => hx (a hh))).trans_le le))
    exact ⟨Fin.cons x g, fun h hh a => hg h ⟨hh, a 0⟩ fun i => a i.succ⟩

theorem eq_of_val {I : Type} {F : Families A R I Unit} {e : Γ → I} {Δ : (ι → Γ) → R} (h : IsDet F e Δ) {c} (hc : IsUnit (app Δ c)) {a b}
    (ha : a ∈ F R) (hb : b ∈ F R) (E : ∀ i, val (c i) (fun g => a (e g) ()) = val (c i) fun g => b (e g) ()) : a = b := by
  obtain ⟨n, _, _, D, u, P, k⟩ := h
  obtain ⟨x, hx, rfl⟩ := (P R).surjOn ha
  obtain ⟨y, hy, rfl⟩ := (P R).surjOn hb
  rw [app_det (fun g => u (e g) ()) k, ← isUnit_iff_isUnit_det] at hc
  rw [mulVec_injective_of_isUnit hc (a₁ := x) (a₂ := y)]
  ext (i | i)
  exacts [congrFun (hx.trans hy.symm) i, (row_dot u _ x).trans ((E i).trans (row_dot u _ y).symm)]

variable [Group Γ] [TopologicalSpace Γ]

variable (A) in
def Coc (χ z : Γ → R) : Prop := (∀ g h, z (g * h) = z g + χ g * z h) ∧ IsCont A z

variable {ρ : MatRep Γ Unit R}

theorem mem_cocycleFam_empty_iff {h} : h ∈ ρ.cocycleFam A ∅ R ↔ Coc A (ρ · () ()) (h · ()) :=
  ⟨fun (a : IsContCocycle ..) => ⟨fun g x => by simp [a.mul, mulVec, dotProduct], a.cont.apply ()⟩,
    fun a => ⟨fun g x => funext fun _ => by simpa [mulVec, dotProduct] using a.1 g x, .pi fun _ => a.2, nofun⟩⟩

variable (A) in
structure Free (χ : Γ → R) (c : ι → Γ →₀ R) : Prop where
  cl : ∀ i, KillsCoboundaries χ (c i)
  dual : ∀ j, ∃ z, Coc A χ z ∧ ∀ i, val (c i) z = if i = j then 1 else 0

variable [CA.IsCNL A] {d : (Option ι → Γ) → R} {c e : ι → Γ →₀ R} {g : Γ}

theorem exists_matrix (hρ : ρ.Cont A) (hd : IsLocDet A ρ d) (hg : IsUnit (ρ g () () - 1)) (hc : ∀ i, KillsCoboundaries (ρ · () ()) (c i))
    (he : ∀ i, KillsCoboundaries (ρ · () ()) (e i)) (u : IsUnit (app d (Option.elim' (.single g 1) e)))
    (E : app d (Option.elim' (.single g 1) c) = app d (Option.elim' (.single g 1) e)) :
    ∃ a : Matrix ι ι R, a.det = 1 ∧ ∀ z, Coc A (ρ · () ()) z → ∀ i, val (c i) z = ∑ j, a i j * val (e j) z := by
  obtain ⟨b, b1, b2, b3⟩ := hd.exists_basis u
  have b4 (j) : b j g () = (1 : Matrix (Option ι) _ R) none j := by simpa [val] using b2 none j
  have b5 (i j) : val (e i) (b (some j) · ()) = if i = j then 1 else 0 := by simpa [one_apply] using b2 (some i) (some j)
  refine ⟨of fun i j => val (c i) (b (some j) · ()), ?_, fun z hz i => ?_⟩
  · refine .trans ?_ (u.mul_eq_left.1 ((b3 _).symm.trans E))
    rw [← det_submatrix_equiv_self (Equiv.optionEquivSumPUnit.{0} ι).symm]
    refine .trans (by simp) ((det_fromBlocks_zero₂₁ (of fun i j => val (c i) (b (some j) · ()))
      (of fun i (_ : Unit) => val (c i) (b none · ())) 1).symm.trans (congrArg det ?_))
    ext (i | i) (j | j) <;> simp [val, b4]
  obtain ⟨t, ht⟩ := exists_eq_mul_left_of_dvd (hg.dvd (a := z g))
  let y : Option ι → Γ → Unit → R := Option.elim' (fun g _ => ρ g () () - 1) (b <| some ·)
  have hy : ∀ j, y j ∈ ρ.cocycleFam A ∅ R
    | none => mem_cocycleFam_empty_iff.2 ⟨fun a b => by simp [y, mul_apply]; ring, (hρ () ()).sub (.const 1)⟩
    | some j => b1 _
  have key (c : Γ →₀ R) : val c ((∑ j, Option.elim' t (fun j => val (e j) z) j • y j) · ()) =
      t * val c (ρ · () () - 1) + ∑ j, val (e j) z * val c (b (some j) · ()) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, val_sum]; exact Fintype.sum_option _
  have := key (c i)
  rw [eq_of_val hd u (sum_mem fun j _ => Submodule.smul_mem _ _ (hy j)) (b := fun g _ => z g) (mem_cocycleFam_empty_iff.2 hz) fun j => (key _).trans ?_] at this
  · rw [this, hc i]; simp [mul_comm]
  · obtain _ | j := j
    · simp [val, b4, ht]
    · rw [Option.elim'_some, he j]; simp [b5]

theorem exists_free [IsLocalRing R] [Nonempty ι] (hρ : ρ.Cont A) (hd : IsLocDet A ρ d) (hg : IsUnit (ρ g () () - 1))
    [FiniteDimensional (ResidueField R) ((ρ.base (ResidueField R)).cocycleFam A ∅ (ResidueField R))]
    (le : finrank (ResidueField R) ((ρ.base (ResidueField R)).cocycleFam A ∅ (ResidueField R)) ≤ Fintype.card ι + 1) {a : R} (ha : IsUnit a) :
    ∃ e, Free A (ρ · () ()) e ∧ app d (Option.elim' (.single g 1) e) = a := by
  have m : (fun g _ => residue R (ρ g () () - 1)) ∈ (ρ.base (ResidueField R)).cocycleFam A ∅ (ResidueField R) :=
    mem_cocycleFam_empty_iff.2 ⟨fun a b => by simp [mul_apply]; ring, ((hρ () ()).sub (.const 1)).algebraMap (ResidueField R)⟩
  obtain ⟨x, hx⟩ := exists_points _ ((ρ.base (ResidueField R)).cocycleFam A ∅ (ResidueField R) ⊓ LinearMap.ker (LinearMap.proj g))
    (Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 fun a => (hg.map (residue R)).ne_zero (congrFun (a m) ()))).trans_le le))
  let e (i : ι) : Γ →₀ R := .single (x (Fintype.equivFin ι i)) (ρ g () () - 1) + .single g (1 - ρ (x (Fintype.equivFin ι i)) () ())
  have cl (i) : KillsCoboundaries (ρ · () ()) (e i) := by simp only [KillsCoboundaries, val, e, map_add, Finsupp.linearCombination_single, smul_eq_mul]; ring
  have u : IsUnit (app d (Option.elim' (.single g 1) e)) := by
    rw [← residue_ne_zero_iff_isUnit, map_app]
    refine ((hd.base_local (ResidueField R)).ne_zero_iff _).2 fun b hb b0 => ?_
    have b1 : b g () = 0 := by simpa [val] using b0 none
    refine hx b ⟨hb, funext fun _ => b1⟩ ((Fintype.equivFin ι).surjective.forall.2 fun i => funext fun _ => ?_)
    have := b0 (some i)
    simp only [Option.elim'_some, val, e, Finsupp.mapRange_add', Finsupp.mapRange_single, map_add, Finsupp.linearCombination_single, id, b1,
      smul_zero, add_zero] at this
    exact (hg.map (residue R)).smul_eq_zero.1 this
  obtain ⟨t, ht⟩ := exists_eq_mul_left_of_dvd (u.dvd (a := a))
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have E : app d (Option.elim' (.single g 1) fun i => (if i = i₀ then t else 1) • e i) = a := by
    obtain ⟨f, hf, -⟩ := exists_multilinear d
    rw [ht, hf]
    refine (congrArg f ?_).trans ((f.map_smul_univ (fun i => if i = some i₀ then t else 1) (Option.elim' (.single g 1) e)).trans (by simp))
    funext i; cases i <;> simp
  obtain ⟨b, b1, b2, -⟩ := hd.exists_basis (E ▸ ha)
  exact ⟨_, ⟨fun i => (map_smul _ _ _).trans (smul_eq_zero_of_right _ (cl i)), fun j =>
    ⟨_, mem_cocycleFam_empty_iff.1 (b1 (some j)), fun i => (b2 (some i) _).trans (by simp [one_apply])⟩⟩, E⟩

end ArtinSoluble.L.Rep.Ind
