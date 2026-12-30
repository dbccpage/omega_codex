import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.WhittakerMellinTransforms
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MatrixDerivatives.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LieTheory.RowDeterminants.PolynomialInShift

open Complex Matrix Set
open scoped ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.FirstRowExpansion
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.GodementJacquet RamanujanSelberg GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem extendZero_smul (c : ℂ) (f : GL (Fin n) 𝕜 → ℂ) : ex0 (c • f) = fun x => c * ex0 f x := by
  ext x; by_cases h : IsUnit (Matrix.of x) <;> simp [ex0, h]

def V (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Submodule ℂ (GL (Fin n) 𝕜 → ℂ) where
  carrier := {f | Sm f}
  add_mem' := fun {f f'} hf hf' => (smooth_iff_contDiffOn_extendZero _).2 (by
    rw [show f + f' = fun g => f g + f' g from rfl, extendZero_add₂]; exact ((smooth_iff_contDiffOn_extendZero f).1 hf).add ((smooth_iff_contDiffOn_extendZero f').1 hf'))
  zero_mem' := smooth_of_contDiffOn (Ψ := fun _ => 0) (fun _ => rfl) contDiffOn_const
  smul_mem' := fun c f hf => (smooth_iff_contDiffOn_extendZero _).2 (by rw [extendZero_smul]; exact contDiffOn_const.mul ((smooth_iff_contDiffOn_extendZero f).1 hf))

def mulR (X : Matrix (Fin n) (Fin n) 𝕜) : Mx n 𝕜 →L[ℝ] Mx n 𝕜 := LinearMap.toContinuousLinearMap
  { toFun := fun x => (Matrix.of x * X : Matrix (Fin n) (Fin n) 𝕜)
    map_add' := fun x y => Matrix.add_mul (Matrix.of x) (Matrix.of y) X
    map_smul' := fun c x => Matrix.smul_mul c (Matrix.of x) X }

theorem lie_eq' {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (X : Matrix (Fin n) (Fin n) 𝕜) (g : GL (Fin n) 𝕜) :
    lie (MonoidHom.id _) X f g = fderiv ℝ (ex0 f) (vl g) (mulR X (vl g)) := (lie_eq hf X g).trans rfl

def LieDerivative₂ (X : Matrix (Fin n) (Fin n) 𝕜) : Module.End ℂ (V 𝕜 n) where
  toFun f := ⟨lie (MonoidHom.id _) X f.1, smooth_of_contDiffOn (Ψ := fun x => fderiv ℝ (ex0 f.1) x (mulR X x)) (fun g => lie_eq' f.2 X g)
    ((contDiffOn_fderiv_smooth U_open ((smooth_iff_contDiffOn_extendZero _).1 f.2)).clm_apply (mulR X).contDiff.contDiffOn)⟩
  map_add' f f' := Subtype.ext (funext fun g => by
    change lie _ X (fun g => f.1 g + f'.1 g) g = lie _ X f.1 g + lie _ X f'.1 g
    rw [lie_eq' (f := fun g => f.1 g + f'.1 g) ((V 𝕜 n).add_mem f.2 f'.2), lie_eq' f.2, lie_eq' f'.2, extendZero_add₂,
      fderiv_fun_add (dat U_open ((smooth_iff_contDiffOn_extendZero _).1 f.2) (mem_U g)) (dat U_open ((smooth_iff_contDiffOn_extendZero _).1 f'.2) (mem_U g))]
    rfl)
  map_smul' c f := Subtype.ext (funext fun g => by
    change lie _ X (c • f.1) g = c * lie _ X f.1 g
    rw [lie_eq' ((V 𝕜 n).smul_mem c f.2), lie_eq' f.2, extendZero_smul, fderiv_const_mul (dat U_open ((smooth_iff_contDiffOn_extendZero _).1 f.2) (mem_U g))]
    rfl)

abbrev VectorFieldIndex (n : ℕ) : Type := Fin n × Fin n × Bool

def BasisVectorField (p : VectorFieldIndex n) : Module.End ℂ (V 𝕜 n) := LieDerivative₂ (single p.1 p.2.1 (if p.2.2 then RCLike.I else 1))
theorem Fl_val_eq_fld (p : VectorFieldIndex n) (f : V 𝕜 n) : (BasisVectorField p f).1 = fld p f.1 := rfl

def wp (w : List (VectorFieldIndex n)) : Module.End ℂ (V 𝕜 n) := (w.map BasisVectorField).prod
theorem wp_val (w : List (VectorFieldIndex n)) (f : V 𝕜 n) : (wp w f).1 = wordDerivative w f.1 := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    change (BasisVectorField p (wp w f)).1 = fld p (wordDerivative w f.1)
    rw [Fl_val_eq_fld, ih]

def W (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Subalgebra ℂ (Module.End ℂ (V 𝕜 n)) := Algebra.adjoin ℂ (range BasisVectorField)

def ComplexifiedBasisField (a b : Fin n) : W 𝕜 n := ⟨((dd 𝕜 : ℕ) : ℂ)⁻¹ • ((BasisVectorField (a, b, false) : Module.End ℂ (V 𝕜 n)) - I • (BasisVectorField (a, b, true) : Module.End ℂ (V 𝕜 n))),
  Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Algebra.subset_adjoin (mem_range_self _)) (Subalgebra.smul_mem _ (Algebra.subset_adjoin (mem_range_self _)) _)) _⟩

theorem complexifiedBasisField_apply (a b : Fin n) (f : V 𝕜 n) (g : GL (Fin n) 𝕜) : ((ComplexifiedBasisField a b).1 f).1 g = elementaryLieDerivative (MonoidHom.id _) a b f.1 g := by
  change ((dd 𝕜 : ℕ) : ℂ)⁻¹ * (fld (a, b, false) f.1 g - I * fld (a, b, true) f.1 g) = _
  simp [elementaryLieDerivative, fld, dd, div_eq_inv_mul]

theorem rep (D : Module.End ℂ (V 𝕜 n)) (hD : D ∈ W 𝕜 n) : ∃ q : List (VectorFieldIndex n) →₀ ℂ, q.sum (fun w c => c • (wp w : Module.End ℂ (V 𝕜 n))) = D := by
  rw [← Finsupp.mem_span_range_iff_exists_finsupp]
  have h1 : D ∈ Subalgebra.toSubmodule (W 𝕜 n) := hD
  rw [W, Algebra.adjoin_eq_span] at h1
  refine Submodule.span_mono ?_ h1
  intro x hx
  obtain ⟨L, hL, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
  have : ∀ L : List (Module.End ℂ (V 𝕜 n)), (∀ y ∈ L, y ∈ range BasisVectorField) → ∃ w : List (VectorFieldIndex n), w.map BasisVectorField = L := by
    intro L
    induction L with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons y L ih =>
      intro h
      obtain ⟨p, hp⟩ := h y (by simp)
      obtain ⟨w, hw⟩ := ih fun z hz => h z (by simp [hz])
      exact ⟨p :: w, by simp [hp, hw]⟩
  obtain ⟨w, rfl⟩ := this L hL
  exact ⟨w, rfl⟩

theorem act (D : W 𝕜 n) : ∃ q : List (VectorFieldIndex n) →₀ ℂ, ∀ S : Finset (List (VectorFieldIndex n)), q.support ⊆ S → ∀ (f : V 𝕜 n) g,
    (D.1 f).1 g = ∑ w ∈ S, q w * wordDerivative w f.1 g := by
  obtain ⟨q, hq⟩ := rep D.1 D.2
  refine ⟨q, fun S hS f g => ?_⟩
  rw [← hq, Finsupp.sum_of_support_subset q hS _ (by simp), LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  change q w * (wp w f).1 g = _
  rw [wp_val]

theorem map_rowDet {R S : Type} [Ring R] [Ring S] (φ : R →+* S) {m : ℕ} (A : Fin m → Fin m → R) :
    φ (rdt A) = rdt fun a b => φ (A a b) := by
  simp [rdt, map_sum, map_list_prod, List.map_map, Function.comp_def]

theorem foldr_val {ι : Type} (A : ι → Module.End ℂ (V 𝕜 n)) (op : ι → (GL (Fin n) 𝕜 → ℂ) → GL (Fin n) 𝕜 → ℂ)
    (h : ∀ i f, (A i f).1 = op i f.1) (L : List ι) (f : V 𝕜 n) : ((L.map A).prod f).1 = L.foldr op f.1 := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change (A i ((L.map A).prod f)).1 = op i (L.foldr op f.1)
    rw [h, ih]

theorem rowDet_val_apply_eq_sum_perm {m : ℕ} (A : Fin m → Fin m → W 𝕜 n) (op : Equiv.Perm (Fin m) → Fin m → (GL (Fin n) 𝕜 → ℂ) → GL (Fin n) 𝕜 → ℂ)
    (h : ∀ σ a f, ((A a (σ a)).1 f).1 = op σ a f.1) (f : V 𝕜 n) (g : GL (Fin n) 𝕜) :
    ((rdt A).1 f).1 g = ∑ σ : Equiv.Perm (Fin m), (σ.sign : ℤ) * (List.finRange m).foldr (op σ) f.1 g := by
  have e : (rdt A).1 = rdt fun a b => (A a b).1 := map_rowDet (W 𝕜 n).val.toRingHom A
  rw [e, rdt, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← foldr_val (fun a => (A a (σ a)).1) (op σ) (h σ)]
  simp [zsmul_eq_mul]

end GeneralLinearForms.Proofs₂.FirstRowExpansion
