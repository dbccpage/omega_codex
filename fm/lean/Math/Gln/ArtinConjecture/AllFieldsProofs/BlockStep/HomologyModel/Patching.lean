import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx CategoryTheory IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)
open scoped TensorProduct

namespace Bridge
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {h : ℕ}

abbrev ep (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (h : ℕ) : A ⊗[R] (Fin h → R) ≃ₗ[A] (Fin h → A) :=
  TensorProduct.piScalarRight R A A (Fin h)

def cj (L : (Fin h → R) →ₗ[R] (Fin h → R)) : (Fin h → A) →ₗ[A] (Fin h → A) :=
  (ep R A h).toLinearMap ∘ₗ L.baseChange A ∘ₗ (ep R A h).symm.toLinearMap

theorem ep_tmul_eq_smul (a : A) (v : Fin h → R) : ep R A h (a ⊗ₜ v) = fun u => v u • a := by
  simp [ep, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]

theorem ep_baseChange_toLin (Mx : Matrix (Fin h) (Fin h) R) (x : A ⊗[R] (Fin h → R)) :
    ep R A h ((Matrix.toLin' Mx).baseChange A x) = Matrix.toLin' (Mx.map (algebraMap R A)) (ep R A h x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    rw [LinearMap.baseChange_tmul, ep_tmul_eq_smul, ep_tmul_eq_smul]
    funext u
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Algebra.smul_def, map_sum, Finset.sum_mul, mul_assoc]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem cj_matrix_toLin (Mx : Matrix (Fin h) (Fin h) R) : cj (A := A) (Matrix.toLin' Mx) = Matrix.toLin' (Mx.map (algebraMap R A)) := by
  apply LinearMap.ext; intro x
  simp only [cj, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [ep_baseChange_toLin, LinearEquiv.apply_symm_apply]

theorem cj_block (deg : Fin h → ℤ) (i : ℤ) : cj (A := A) (blk deg i : (Fin h → R) →ₗ[R] (Fin h → R)) = blk deg i := by
  unfold blk
  rw [cj_matrix_toLin, Matrix.diagonal_map (map_zero _)]
  simp only [apply_ite (algebraMap R A), map_one, map_zero]

theorem coordBaseChange_comp (L L' : (Fin h → R) →ₗ[R] (Fin h → R)) : cj (A := A) (L ∘ₗ L') = cj L ∘ₗ cj L' := by
  apply LinearMap.ext; intro x
  simp only [cj, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_comp, LinearEquiv.symm_apply_apply]

theorem coordBaseChange_sub (L L' : (Fin h → R) →ₗ[R] (Fin h → R)) : cj (A := A) (L - L') = cj L - cj L' := by
  apply LinearMap.ext; intro x
  simp only [cj, LinearMap.comp_apply, LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.baseChange_sub, map_sub]

theorem baseChange_smul_eq_algebraMap_smul {P Q : Type} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] (r : R) (L : P →ₗ[R] Q) :
    (r • L).baseChange A = algebraMap R A r • L.baseChange A := by
  rw [LinearMap.baseChange_smul, algebraMap_smul]

theorem coordBaseChange_smul (r : R) (L : (Fin h → R) →ₗ[R] (Fin h → R)) : cj (A := A) (r • L) = algebraMap R A r • cj L := by
  apply LinearMap.ext; intro x
  simp only [cj, LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, baseChange_smul_eq_algebraMap_smul, map_smul]

section
variable {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

theorem s_blk (deg : Fin h → ℤ) (i : ℤ) (L : X →ₗ[R] (Fin h → R)) :
    blk deg i ∘ₗ ((ep R A h).toLinearMap ∘ₗ L.baseChange A) = (ep R A h).toLinearMap ∘ₗ (blk deg i ∘ₗ L).baseChange A := by
  rw [← cj_block (R := R) (A := A) deg i]
  apply LinearMap.ext; intro x
  simp only [cj, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.baseChange_comp]

theorem t_blk (deg : Fin h → ℤ) (i : ℤ) (L : (Fin h → R) →ₗ[R] X) :
    (L.baseChange A ∘ₗ (ep R A h).symm.toLinearMap) ∘ₗ blk deg i = (L ∘ₗ blk deg i).baseChange A ∘ₗ (ep R A h).symm.toLinearMap := by
  rw [← cj_block (R := R) (A := A) deg i]
  apply LinearMap.ext; intro x
  simp only [cj, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.baseChange_comp]

theorem s_t (L : X →ₗ[R] (Fin h → R)) (L' : (Fin h → R) →ₗ[R] X) :
    ((ep R A h).toLinearMap ∘ₗ L.baseChange A) ∘ₗ (L'.baseChange A ∘ₗ (ep R A h).symm.toLinearMap) = cj (L ∘ₗ L') := by
  apply LinearMap.ext; intro x
  simp only [cj, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_comp]

theorem t_s (L : (Fin h → R) →ₗ[R] X) (L' : X →ₗ[R] (Fin h → R)) :
    (L.baseChange A ∘ₗ (ep R A h).symm.toLinearMap) ∘ₗ ((ep R A h).toLinearMap ∘ₗ L'.baseChange A) = (L ∘ₗ L').baseChange A := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.baseChange_comp]

theorem s_d_t (L : X →ₗ[R] (Fin h → R)) (D : X →ₗ[R] X) (L' : (Fin h → R) →ₗ[R] X) :
    ((ep R A h).toLinearMap ∘ₗ L.baseChange A) ∘ₗ (D.baseChange A ∘ₗ (L'.baseChange A ∘ₗ (ep R A h).symm.toLinearMap))
      = cj (L ∘ₗ (D ∘ₗ L')) := by
  apply LinearMap.ext; intro x
  simp only [cj, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_comp]

theorem s_d (L : Y →ₗ[R] (Fin h → R)) (D : X →ₗ[R] Y) :
    ((ep R A h).toLinearMap ∘ₗ L.baseChange A) ∘ₗ D.baseChange A = (ep R A h).toLinearMap ∘ₗ (L ∘ₗ D).baseChange A := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, LinearMap.baseChange_comp]

theorem d_t (D : X →ₗ[R] Y) (L : (Fin h → R) →ₗ[R] X) :
    D.baseChange A ∘ₗ (L.baseChange A ∘ₗ (ep R A h).symm.toLinearMap) = (D ∘ₗ L).baseChange A ∘ₗ (ep R A h).symm.toLinearMap := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, LinearMap.baseChange_comp]
end

theorem mem_comp_left {I : Ideal A} {P Q Q' : Type} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
    [AddCommGroup Q'] [Module A Q'] (U : Q →ₗ[A] Q') {L : P →ₗ[A] Q} (hL : L ∈ I • (⊤ : Submodule A (P →ₗ[A] Q))) :
    U ∘ₗ L ∈ I • (⊤ : Submodule A (P →ₗ[A] Q')) := by
  refine Submodule.smul_induction_on (p := fun L : P →ₗ[A] Q => U ∘ₗ L ∈ I • (⊤ : Submodule A (P →ₗ[A] Q'))) hL
    (fun r hr n _ => ?_) (fun x y hx hy => ?_)
  · have : U ∘ₗ (r • n) = r • (U ∘ₗ n) := LinearMap.ext fun x => by simp
    rw [this]; exact Submodule.smul_mem_smul hr Submodule.mem_top
  · rw [LinearMap.comp_add]; exact add_mem hx hy

theorem mem_comp_right {I : Ideal A} {P P' Q : Type} [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
    [AddCommGroup Q] [Module A Q] (V : P' →ₗ[A] P) {L : P →ₗ[A] Q} (hL : L ∈ I • (⊤ : Submodule A (P →ₗ[A] Q))) :
    L ∘ₗ V ∈ I • (⊤ : Submodule A (P' →ₗ[A] Q)) := by
  refine Submodule.smul_induction_on (p := fun L : P →ₗ[A] Q => L ∘ₗ V ∈ I • (⊤ : Submodule A (P' →ₗ[A] Q))) hL
    (fun r hr n _ => ?_) (fun x y hx hy => ?_)
  · have : (r • n) ∘ₗ V = r • (n ∘ₗ V) := LinearMap.ext fun x => by simp
    rw [this]; exact Submodule.smul_mem_smul hr Submodule.mem_top
  · rw [LinearMap.add_comp]; exact add_mem hx hy

theorem baseChange_mem_smul_top {𝔞 : Ideal R} {𝔟 : Ideal A} (h𝔞 : ∀ r ∈ 𝔞, algebraMap R A r ∈ 𝔟) {P Q : Type} [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] {L : P →ₗ[R] Q} (hL : L ∈ 𝔞 • (⊤ : Submodule R (P →ₗ[R] Q))) :
    L.baseChange A ∈ 𝔟 • (⊤ : Submodule A (A ⊗[R] P →ₗ[A] A ⊗[R] Q)) := by
  refine Submodule.smul_induction_on
    (p := fun L : P →ₗ[R] Q => L.baseChange A ∈ 𝔟 • (⊤ : Submodule A (A ⊗[R] P →ₗ[A] A ⊗[R] Q))) hL
    (fun r hr n _ => ?_) (fun x y hx hy => ?_)
  · rw [baseChange_smul_eq_algebraMap_smul]; exact Submodule.smul_mem_smul (h𝔞 r hr) Submodule.mem_top
  · rw [LinearMap.baseChange_add]; exact add_mem hx hy

theorem coordBaseChange_mem_smul_top {𝔞 : Ideal R} {𝔟 : Ideal A} (h𝔞 : ∀ r ∈ 𝔞, algebraMap R A r ∈ 𝔟) {L : (Fin h → R) →ₗ[R] (Fin h → R)}
    (hL : L ∈ 𝔞 • (⊤ : Submodule R _)) : cj (A := A) L ∈ 𝔟 • (⊤ : Submodule A ((Fin h → A) →ₗ[A] (Fin h → A))) :=
  mem_comp_left _ (mem_comp_right _ (baseChange_mem_smul_top h𝔞 hL))

end Bridge

open Bridge

variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (C : Ctx F W) {𝔯' : Rings p W} {k : Type} [Field k] (f' : 𝔯'.Λ →+* k) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B)

set_option maxHeartbeats 1000000 in
theorem Bridge.patch {h : ℕ} (Z : ZetaOperators h F 𝔯'.Λ) (c : StageRingProduct 𝔯'.R) (deg : Fin h → ℤ) {𝔯 : Rings p W} (φ : 𝔯'.Hom 𝔯) {A : Type} [CommRing A] (f : 𝔯.Λ →+* A) {𝔟 : Ideal A}
    (h𝔟 : ∀ a, f' a = 0 → f (φ.f a) ∈ 𝔟) (Y : ArtinAllFields.OperatorCalculus.Cx (StageRingProduct 𝔯.R)) (z : ∀ T : F.Lev, (ClassGroupModTorsion T → 𝔯.Λ) → (Y ⟶ Y)) (Y' : CyclicPatchedModules.Cx A) (z' : ∀ T : F.Lev, (ClassGroupModTorsion T → 𝔯.Λ) → (Y' ⟶ Y'))
    (eY : Y' = (ArtinAllFields.OperatorCalculus.tens (f.comp 𝔯.x)).cx.obj Y) (ez : ∀ T l, HEq (z' T l) ((ArtinAllFields.OperatorCalculus.tens (f.comp 𝔯.x)).cx.map (z T l)))
    (hS : ∀ 𝔞 : Ideal (StageRingProduct 𝔯.R), (∀ a, f' (𝔯'.x a) = 0 → φ.sq a ∈ 𝔞) →
    ∃ (s : ∀ i, Y.X i →ₗ[StageRingProduct 𝔯.R] (Fin h → StageRingProduct 𝔯.R))
      (t : ∀ i, (Fin h → StageRingProduct 𝔯.R) →ₗ[StageRingProduct 𝔯.R] Y.X i),
      (∀ i, blk deg i ∘ₗ s i = s i) ∧ (∀ i, t i ∘ₗ blk deg i = t i) ∧
      (∀ i, s (i + 1) ∘ₗ (Y.d i (i + 1)).hom ∈ 𝔞 • (⊤ : Submodule (StageRingProduct 𝔯.R) _)) ∧
      (∀ i, (Y.d i (i + 1)).hom ∘ₗ t i ∈ 𝔞 • (⊤ : Submodule (StageRingProduct 𝔯.R) _)) ∧
      (∀ i, s i ∘ₗ t i - φ.sq c • blk deg i ∈ 𝔞 • (⊤ : Submodule (StageRingProduct 𝔯.R) _)) ∧
      (∀ i, ∃ (e : StageRingProduct 𝔯'.R) (a : Y.X i →ₗ[StageRingProduct 𝔯.R] Y.X (i - 1))
          (b : Y.X (i + 1) →ₗ[StageRingProduct 𝔯.R] Y.X i), f' (𝔯'.x e) ≠ 0 ∧
        t i ∘ₗ s i - φ.sq e • LinearMap.id - (Y.d (i - 1) i).hom ∘ₗ a
          - b ∘ₗ (Y.d i (i + 1)).hom ∈ 𝔞 • (⊤ : Submodule (StageRingProduct 𝔯.R) _)) ∧
      ∀ (T : F.Lev), IsDeepModulus C.S T → ∀ l : ClassGroupModTorsion T → 𝔯.Λ, CyclicPatchedModules.IsLetter l → ∃ Ml : Matrix (Fin h) (Fin h) (StageRingProduct 𝔯.R),
        Ml.map 𝔯.x = (Z T).map (fun μ => CyclicPatchedModules.integ (Iwasawa.mapCoeff _ φ.f μ) l) ∧ ∀ i,
        s i ∘ₗ ((z T l).f i).hom ∘ₗ t i - Matrix.toLin' Ml ∘ₗ blk deg i
          ∈ 𝔞 • (⊤ : Submodule (StageRingProduct 𝔯.R) _)) :
    ∃ (s : ∀ i, Y'.X i →ₗ[A] (Fin h → A)) (t : ∀ i, (Fin h → A) →ₗ[A] Y'.X i),
      (∀ i, blk deg i ∘ₗ s i = s i) ∧ (∀ i, t i ∘ₗ blk deg i = t i) ∧
      (∀ i, s (i + 1) ∘ₗ (Y'.d i (i + 1)).hom ∈ 𝔟 • (⊤ : Submodule A _)) ∧
      (∀ i, (Y'.d i (i + 1)).hom ∘ₗ t i ∈ 𝔟 • (⊤ : Submodule A _)) ∧
      (∀ i, s i ∘ₗ t i - f (φ.f (𝔯'.x c)) • blk deg i ∈ 𝔟 • (⊤ : Submodule A _)) ∧
      (∀ i, ∃ (e : 𝔯'.Λ) (a : Y'.X i →ₗ[A] Y'.X (i - 1))
          (b : Y'.X (i + 1) →ₗ[A] Y'.X i), f' e ≠ 0 ∧
        t i ∘ₗ s i - f (φ.f e) • LinearMap.id - (Y'.d (i - 1) i).hom ∘ₗ a
          - b ∘ₗ (Y'.d i (i + 1)).hom ∈ 𝔟 • (⊤ : Submodule A _)) ∧
      ∀ (T : F.Lev), IsDeepModulus C.S T → ∀ l : ClassGroupModTorsion T → 𝔯.Λ, CyclicPatchedModules.IsLetter l → ∀ i,
        s i ∘ₗ ((z' T l).f i).hom ∘ₗ t i
          - Matrix.toLin' ((Z T).map fun μ => f (CyclicPatchedModules.integ (Iwasawa.mapCoeff _ φ.f μ) l)) ∘ₗ blk deg i
          ∈ 𝔟 • (⊤ : Submodule A _) := by
  subst eY
  obtain rfl := funext₂ fun T l => eq_of_heq (ez T l)
  letI : Algebra (StageRingProduct 𝔯.R) A := (f.comp 𝔯.x).toAlgebra
  have hsq : ∀ a : StageRingProduct 𝔯'.R, f (φ.f (𝔯'.x a)) = algebraMap (StageRingProduct 𝔯.R) A (φ.sq a) := fun a => by rw [φ.comm]; rfl
  have h𝔞 : ∀ r ∈ Ideal.comap (f.comp 𝔯.x) 𝔟, algebraMap (StageRingProduct 𝔯.R) A r ∈ 𝔟 := fun r hr => Ideal.mem_comap.1 hr
  obtain ⟨sS, tS, h1, h2, h3, h4, h5, h6, h7⟩ := hS (Ideal.comap (f.comp 𝔯.x) 𝔟) (fun a ha => by
    have := h𝔟 _ ha
    rw [hsq] at this
    exact Ideal.mem_comap.2 this)
  refine ⟨fun i => (ep (StageRingProduct 𝔯.R) A h).toLinearMap ∘ₗ (sS i).baseChange A,
    fun i => (tS i).baseChange A ∘ₗ (ep (StageRingProduct 𝔯.R) A h).symm.toLinearMap, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (s_blk deg i (sS i)).trans (congrArg (fun L => (ep (StageRingProduct 𝔯.R) A h).toLinearMap ∘ₗ L.baseChange A) (h1 i))
  · intro i
    exact (t_blk deg i (tS i)).trans (congrArg (fun L => L.baseChange A ∘ₗ (ep (StageRingProduct 𝔯.R) A h).symm.toLinearMap) (h2 i))
  · intro i
    have := mem_comp_left (ep (StageRingProduct 𝔯.R) A h).toLinearMap (baseChange_mem_smul_top (A := A) h𝔞 (h3 i))
    rw [← s_d] at this
    exact this
  · intro i
    have := mem_comp_right (ep (StageRingProduct 𝔯.R) A h).symm.toLinearMap (baseChange_mem_smul_top (A := A) h𝔞 (h4 i))
    rw [← d_t] at this
    exact this
  · intro i
    have := coordBaseChange_mem_smul_top (A := A) h𝔞 (h5 i)
    rw [coordBaseChange_sub, coordBaseChange_smul, cj_block, ← s_t, ← hsq c] at this
    exact this
  · intro i
    obtain ⟨e0, aS, bS, he0, hX⟩ := h6 i
    refine ⟨𝔯'.x e0, aS.baseChange A, bS.baseChange A, he0, ?_⟩
    have := baseChange_mem_smul_top (A := A) h𝔞 hX
    rw [LinearMap.baseChange_sub, LinearMap.baseChange_sub, LinearMap.baseChange_sub, baseChange_smul_eq_algebraMap_smul, LinearMap.baseChange_id,
      ← t_s (tS i) (sS i), LinearMap.baseChange_comp aS, LinearMap.baseChange_comp _ bS, ← hsq e0] at this
    exact this
  · intro T hT l hl
    obtain ⟨Ml, hMl, hL⟩ := h7 T hT l hl
    intro i
    have hMat : (Z T).map (fun μ => f (CyclicPatchedModules.integ (Iwasawa.mapCoeff _ φ.f μ) l)) = Ml.map (algebraMap (StageRingProduct 𝔯.R) A) :=
      Matrix.ext fun u w => (congrArg (fun Mx : Matrix (Fin h) (Fin h) 𝔯.Λ => f (Mx u w)) hMl).symm
    have := coordBaseChange_mem_smul_top (A := A) h𝔞 (hL i)
    rw [coordBaseChange_sub, ← s_d_t, coordBaseChange_comp, cj_matrix_toLin, cj_block, ← hMat] at this
    exact this

attribute [local irreducible] Ctx.katz Oper.nat Num.chr Num.lev chains torRel in
theorem IsRepSt.isRep {y : Datum n (StageRingProduct 𝔯'.R) C.S} {h : ℕ} {Z : ZetaOperators h F 𝔯'.Λ} {c : StageRingProduct 𝔯'.R} (rep : IsRepSt C f' 𝔫 y Z c) :
    IsRep C f' 𝔫 y Z (𝔯'.x c) := by
  obtain ⟨deg, hdeg, hS⟩ := rep
  refine ⟨deg, hdeg, ?_⟩
  intro 𝔯 φ A _ f 𝔟 h𝔟
  exact Bridge.patch C f' Z c deg φ f h𝔟 (stageComplex C 𝔯 𝔫 (y.map φ.sq).δ) (fun _ l => opSt C 𝔯 𝔫 (y.map φ.sq).δ (C.katz 𝔯 n l)) (cx C f 𝔫 (y.map φ.sq).δ)
    (fun _ l => C.katzLetterEndomorphism f B (y.map φ.sq).δ (V₀ C 𝔯 𝔫) l) rfl (fun _ _ => .rfl) (hS 𝔯 φ)

end ArtinAllFieldsProofs.StageRingChange
