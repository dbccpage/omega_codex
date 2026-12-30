import Gln.ArtinConjecture.GaloisFields.Families.TowerCompactness.CosetTower
set_option autoImplicit false
open NumberField Matrix Filter Topology ArtinSoluble ArtinSoluble.Z
open ArtinGalois.Z ArtinGalois.ZZ
noncomputable section
namespace ArtinGaloisProofs.WittModuleLinearCompactness
variable {p : ℕ} [Fact p.Prime]

theorem padicInt_mem_coefficientRing (a : ℤ_[p]) : algebraMap ℚ_[p] ℂ_[p] a ∈ WittSubring p :=
  PadicInt.denseRange_natCast.induction_on (p := fun a : ℤ_[p] => algebraMap ℚ_[p] ℂ_[p] a ∈ WittSubring p) a
    ((Subring.isClosed_topologicalClosure _).preimage ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val))
    (by simp)

theorem O_span {O : Subring ℂ_[p]} (h : IsO O) :
    ∃ s : Finset ℂ_[p], (O : Set ℂ_[p]) ⊆ Submodule.span (WittSubring p) (s : Set ℂ_[p]) := by
  classical
  obtain ⟨E, hE, hO⟩ := h
  let U : Submodule ℚ_[p] ℂ_[p] := E.toSubalgebra.toSubmodule
  have : FiniteDimensional ℚ_[p] U := hE
  let b := Module.finBasis ℚ_[p] U
  let e : U →L[ℚ_[p]] (Fin (Module.finrank ℚ_[p] U) → ℚ_[p]) := b.equivFunL.toContinuousLinearMap
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖e‖ hp1
  refine ⟨Finset.univ.image fun a => ((p : ℂ_[p]) ^ m)⁻¹ * (b a : ℂ_[p]), fun x hx => ?_⟩
  obtain ⟨hxE, hx1⟩ := (hO x).1 hx
  let u : U := ⟨x, hxE⟩
  have hu : x = ∑ a, e u a • (b a : ℂ_[p]) := by
    have h := congrArg Subtype.val (b.sum_repr u)
    refine h.symm.trans ?_
    rw [Submodule.coe_sum]
    simp [e]
  rw [SetLike.mem_coe, hu]
  refine Submodule.sum_mem _ fun a _ => ?_
  have hc : ‖e u a * (p : ℚ_[p]) ^ m‖ ≤ 1 := by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, ← div_eq_mul_inv, div_le_one (pow_pos (by linarith) m)]
    calc ‖e u a‖ ≤ ‖e u‖ := norm_le_pi_norm _ a
      _ ≤ ‖e‖ * ‖u‖ := e.le_opNorm u
      _ ≤ ‖e‖ * 1 := mul_le_mul_of_nonneg_left hx1 (norm_nonneg e)
      _ ≤ (p : ℝ) ^ m := by rw [mul_one]; exact hm.le
  have hne : ((p : ℂ_[p]) ^ m) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have he : e u a • (b a : ℂ_[p]) =
      (⟨_, padicInt_mem_coefficientRing (⟨_, hc⟩ : ℤ_[p])⟩ : WittSubring p) • (((p : ℂ_[p]) ^ m)⁻¹ * (b a : ℂ_[p])) := by
    rw [Subring.smul_def, smul_eq_mul, Algebra.smul_def]
    simp only [map_mul, map_pow, map_natCast]
    field_simp
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ a))))

def coefficientRingSubmodule (O : Subring ℂ_[p]) : Submodule (WittSubring p) ℂ_[p] where
  carrier := WittExtendedSubring O
  add_mem' := (WittExtendedSubring O).add_mem
  zero_mem' := (WittExtendedSubring O).zero_mem
  smul_mem' w _ hx := (WittExtendedSubring O).mul_mem ((le_sup_right : WittSubring p ≤ WittExtendedSubring O) w.2) hx

theorem coefficientRingSubmodule_fg {O : Subring ℂ_[p]} (h : IsO O) : (coefficientRingSubmodule O).FG := by
  classical
  obtain ⟨s, hs⟩ := O_span h
  refine Submodule.FG.of_le (Submodule.fg_span s.finite_toSet) fun x hx => ?_
  have h1 : WittExtendedSubring O ≤ (Algebra.adjoin (WittSubring p) (O : Set ℂ_[p])).toSubring :=
    sup_le (fun y hy => Algebra.subset_adjoin hy)
      (fun y hy => Subalgebra.algebraMap_mem (Algebra.adjoin (WittSubring p) (O : Set ℂ_[p])) (⟨y, hy⟩ : WittSubring p))
  have h2 : x ∈ Subalgebra.toSubmodule (Algebra.adjoin (WittSubring p) (O : Set ℂ_[p])) := h1 hx
  rw [Algebra.adjoin_eq_span] at h2
  refine Submodule.span_le.2 (fun y hy => hs ?_) h2
  exact (Submonoid.closure_le (S := O.toSubmonoid)).2 le_rfl hy

variable {B : Base p} {star : Bool} {Mx : Set QPlace} {G : Geo B star Mx}

theorem integral_endomorphisms_fg (D : Lev G) (N : Submodule (WittSubring p) (D.GradedEndomorphismCoordinates ℂ_[p]))
    (hN : ∀ e ∈ N, ∀ i a a' β, e i a a' β ∈ WittExtendedSubring G.O) : N.FG := by
  obtain ⟨m, hm⟩ := D.C.bnd
  let T : Type := Σ i : Fin (m + 1), Fin (G.rk i) × Fin (G.rk i) × Fin D.nb
  have : Module.Finite (WittSubring p) (coefficientRingSubmodule G.O) := Module.Finite.iff_fg.2 (coefficientRingSubmodule_fg G.isO)
  let F : N →ₗ[WittSubring p] (T → coefficientRingSubmodule G.O) :=
    { toFun := fun e t => ⟨e.1 t.1 t.2.1 t.2.2.1 t.2.2.2, hN e.1 e.2 _ _ _ _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hF : Function.Injective F := fun e e' h => by
    refine Subtype.ext (funext fun i => funext fun a => funext fun a' => funext fun β => ?_)
    have hi : i < m + 1 := by
      by_contra hc
      exact (Fin.cast (hm i (by omega)) a).elim0
    exact congrArg Subtype.val (congrFun h ⟨⟨i, hi⟩, a, a', β⟩)
  exact Module.Finite.iff_fg.1 (Module.Finite.of_injective F hF)

theorem push_add (D : Lev G) (e e' : D.GradedEndomorphismCoordinates ℂ_[p]) {A : Type} [CommRing A] [Algebra ℂ_[p] A] (y : D.R →+* A) :
    D.push (e + e') y = D.push e y + D.push e' y := by
  funext i; ext a a'
  simp [Lev.push, add_smul, Finset.sum_add_distrib]

theorem push_smul (D : Lev G) (w : WittSubring p) (e : D.GradedEndomorphismCoordinates ℂ_[p]) {A : Type} [CommRing A] [Algebra ℂ_[p] A] (y : D.R →+* A) :
    D.push (w • e) y = (w : ℂ_[p]) • D.push e y := by
  funext i; ext a a'
  simp [Lev.push, Finset.smul_sum, Subring.smul_def, mul_smul]

variable (𝒯 : Tower G)

def red (j : ℕ) : (𝒯.D (j + 1)).GradedEndomorphismCoordinates ℂ_[p] →ₗ[WittSubring p] (𝒯.D j).GradedEndomorphismCoordinates ℂ_[p] where
  toFun e i a a' β := ∑ β', e i a a' β' * (((𝒯.D j).b.repr (𝒯.tr j ((𝒯.D (j + 1)).b β')) β : G.O) : ℂ_[p])
  map_add' e e' := by
    funext i a a' β
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' w e := by
    funext i a a' β
    simp [Finset.smul_sum, Subring.smul_def, mul_assoc]

theorem red_mem (j : ℕ) (e : (𝒯.D (j + 1)).GradedEndomorphismCoordinates ℂ_[p]) (he : ∀ i a a' β, e i a a' β ∈ WittExtendedSubring G.O) (i : ℕ)
    (a a' : Fin (G.rk i)) (β : Fin (𝒯.D j).nb) : red 𝒯 j e i a a' β ∈ WittExtendedSubring G.O :=
  show (∑ β', e i a a' β' * _) ∈ WittExtendedSubring G.O from sum_mem fun β' _ => mul_mem (he i a a' β') ((le_sup_left : G.O ≤ WittExtendedSubring G.O) (Subtype.coe_prop _))

theorem pt_comp (j : ℕ) {A : Type} [CommRing A] [Algebra ℂ_[p] A] (y : (𝒯.D j).R →+* A)
    (hy : (𝒯.D j).IsCoefficientAlgebraMap (RingHom.id _) y) : (𝒯.D (j + 1)).IsCoefficientAlgebraMap (RingHom.id _) (y.comp (𝒯.tr j).toRingHom) := fun o => by
  show y (𝒯.tr j (algebraMap _ _ o)) = _
  rw [AlgHom.commutes]; exact hy o

theorem push_red (j : ℕ) (e : (𝒯.D (j + 1)).GradedEndomorphismCoordinates ℂ_[p]) {A : Type} [CommRing A] [Algebra ℂ_[p] A]
    (y : (𝒯.D j).R →+* A) (hy : (𝒯.D j).IsCoefficientAlgebraMap (RingHom.id _) y) :
    (𝒯.D j).push (red 𝒯 j e) y = (𝒯.D (j + 1)).push e (y.comp (𝒯.tr j).toRingHom) := by
  funext i; ext a a'
  show ∑ β, (∑ β', e i a a' β' * _) • y ((𝒯.D j).b β) = ∑ β', e i a a' β' • y (𝒯.tr j ((𝒯.D (j + 1)).b β'))
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β' _ => ?_
  conv_rhs => rw [← (𝒯.D j).b.sum_repr (𝒯.tr j ((𝒯.D (j + 1)).b β'))]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Algebra.smul_def, map_mul]
  rw [hy, RingHom.id_apply, mul_assoc]

end ArtinGaloisProofs.WittModuleLinearCompactness
