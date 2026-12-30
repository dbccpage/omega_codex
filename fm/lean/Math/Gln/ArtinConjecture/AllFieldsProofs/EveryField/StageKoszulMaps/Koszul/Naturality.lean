import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Koszul.Maps
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.RowDiagonal
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.CoefficientsNaturality
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open ArtinAllFields.Ch
section natGen
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup N] [Module R N] [DifferentialGrading N]

theorem natEqZero (h : IsDifferentialGraded R M) {a b : ℤ} (ne : a ≠ b) {x : M} (ha : x ∈ DifferentialGrading.X a) (hb : x ∈ DifferentialGrading.X b) : x = 0 := by
  obtain ⟨P, -, Pe⟩ := exists_gammaGroupProj h a
  have h1 := Pe ha
  have h2 := Pe hb
  rw [if_pos rfl] at h1
  rw [if_neg ne.symm] at h2
  exact h1.symm.trans h2

theorem natValEntry (h : IsDifferentialGraded R M) (k : IsDifferentialGraded R N) {f : M →ₗ[R] N} {e : ℤ} (hf : Deg e f) (i j : ℤ) (x) :
    k.val j (h.entry k f i j x) = if j + e = i then f (h.val i x) else 0 := by
  split_ifs with hj
  · exact h.val_entry k hf hj x
  · unfold IsDifferentialGraded.entry IsDifferentialGraded.block
    split_ifs with m
    · exact natEqZero k (show -j ≠ -i + e by omega) (f.restrict m x).2 (hf (h.val_mem x))
    · rfl

omit [DifferentialGrading M] [DifferentialGrading N] in
theorem natKMap {M' : Type} [AddCommGroup M'] [Module R M'] (k : N →ₗ[R] R) (g : M →ₗ[R] M') (z : M ⊗[R] N) :
    kMap k (TensorProduct.map g LinearMap.id z) = g (kMap k z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [kMap_tmul]
  | add x y a b => simp only [map_add, a, b]
end natGen

section nat
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.Sh.Face ArtinAllFields.EF.BlockStep₂
variable {p n M r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K) {R : Type} [CommRing R] [Algebra ℤ_[p] R]
  (S : Set (Pl K)) (B : Blk n M K) (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ)

theorem natMemπH {V V' : Rep.{0} R (GroupTimesTorus n M K)} (f : V ⟶ V') : ∀ g ∈ πH X S B δ V, ⇑f.hom.toLinearMap ∘ g ∈ πH X S B δ V' :=
  fun g hg => (indMap _ f ⟨g, hg⟩).2

theorem natMemπ0 {V V' : Rep.{0} R (GroupTimesTorus n M K)} (f : V ⟶ V') : ∀ g ∈ π0 X S B δ V, ⇑f.hom.toLinearMap ∘ g ∈ π0 X S B δ V' :=
  fun g hg => (indMap _ f ⟨g, hg⟩).2

theorem natValHigh {V V' : Rep.{0} R (GroupTimesTorus n M K)} (f : V ⟶ V') (i : ℤ) (x) :
    IsDifferentialGraded.val _ i ((((highChainFunctor X S B δ .univ).map f).f i).hom x) =
      change f.hom.toLinearMap (high X S (πH X S B δ V) .univ) (high X S (πH X S B δ V') .univ) (IsDifferentialGraded.val _ i x) := by
  rw [← ArtinAllFields.EF.Sh.PatchedKunneth.Row.map_eq_change (ArtinAllFields.EF.Op.Bd.BoundaryCoefficients.isChange_sys X S (natMemπH X S B δ f) _)]
  exact IsDifferentialGraded.val_toHom _ _ (isHom_sysOf X S _ f le_rfl) x

theorem natValLow {V V' : Rep.{0} R (GroupTimesTorus n M K)} (f : V ⟶ V') (j : ℤ) (x) :
    IsDifferentialGraded.val _ j ((((lowChainFunctor X S B (Fin.init δ)).map f).f j).hom x) =
      change f.hom.toLinearMap (low X S (π0 X S B δ V)) (low X S (π0 X S B δ V')) (IsDifferentialGraded.val _ j x) := by
  rw [← ArtinAllFields.EF.Sh.PatchedKunneth.Row.map_eq_change (ArtinAllFields.EF.Op.Bd.BoundaryCoefficients.isChange_sys X S (natMemπ0 X S B δ f) _)]
  exact IsDifferentialGraded.val_toHom _ _ (isHom_sysOf X S _ f le_rfl) x

variable [NeZero n]

theorem natEndIn (c : IsChar p S δ) (le : B.V ⊆ S) {V V' : Rep.{0} R (GroupTimesTorus n M K)} (f : V ⟶ V') (x : (ends X S (πH X S B δ V) {false}).Ch) :
    endIn X S false (πH X S B δ V') (high X S (πH X S B δ V') .univ) (change f.hom.toLinearMap (ends X S (πH X S B δ V) {false}) (ends X S (πH X S B δ V') {false}) x) =
      change f.hom.toLinearMap (high X S (πH X S B δ V) .univ) (high X S (πH X S B δ V') .univ) (endIn X S false (πH X S B δ V) (high X S (πH X S B δ V) .univ) x) := by
  have hπ := natMemπH X S B δ f
  have cE := ArtinAllFields.EF.Op.Bd.BoundaryCoefficients.isChange_rel X S hπ (X.allow S (types n 1 ∅)) (X.allow S (types n 1 {false}))
  have cH := ArtinAllFields.EF.Op.Bd.BoundaryCoefficients.isChange_sys X S hπ (X.allow S (types n 1 .univ))
  have cP := ArtinAllFields.EF.Op.Bd.BoundaryCoefficients.isChange_rel X S hπ (X.allow S (types n 1 {!false})) (X.allow S (types n 1 .univ))
  have h := isStepH X S B δ c le V
  have h' := isStepH X S B δ c le V'
  refine LinearMap.congr_fun (h.end_ext (F := endIn X S false (πH X S B δ V') (high X S (πH X S B δ V') .univ) ∘ₗ
      change f.hom.toLinearMap (ends X S (πH X S B δ V) {false}) (ends X S (πH X S B δ V') {false}))
    (G := change f.hom.toLinearMap (high X S (πH X S B δ V) .univ) (high X S (πH X S B δ V') .univ) ∘ₗ
      endIn X S false (πH X S B δ V) (high X S (πH X S B δ V) .univ)) fun s ne g hg => ?_) x
  have gE : g ∈ (ends X S (πH X S B δ V) {false}).sub s := by simpa using isMap_ends.sub s ne g hg
  have gH : g ∈ (high X S (πH X S B δ V) .univ).sub s := by simpa using (isMap_high (E := .univ)).sub s ne g hg
  simp only [LinearMap.comp_apply]
  rw [cE.of gE, h'.endIn_of isMap_high (cP.sub s g hg), h.endIn_of isMap_high hg, cH.of gH]

theorem natPre (c : IsChar p S δ) (le : B.V ⊆ S) {V V' : Rep.{0} R (GroupTimesTorus n M K)} (f : V ⟶ V') (i : ℤ)
    (y : (kernelComplex₃ (resT X S (πH X S B δ V))).X i) (y' : (kernelComplex₃ (resT X S (πH X S B δ V'))).X i)
    (hy : (y'.1.1 : (high X S (πH X S B δ V') .univ).Ch) = change f.hom.toLinearMap (high X S (πH X S B δ V) .univ) (high X S (πH X S B δ V') .univ) y.1.1) :
    IsDifferentialGraded.val _ i (pre (isStepH X S B δ c le V') i y') =
      change f.hom.toLinearMap (ends X S (πH X S B δ V) {false}) (ends X S (πH X S B δ V') {false}) (IsDifferentialGraded.val _ i (pre (isStepH X S B δ c le V) i y)) := by
  apply ((isStepH X S B δ c le V').exact_end false).2.1
  rw [natEndIn X S B δ c le f]
  change endIn X S false _ _ (pre (isStepH X S B δ c le V') i y').1 = change _ _ _ (endIn X S false _ _ (pre (isStepH X S B δ c le V) i y).1)
  rw [endIn_pre, endIn_pre]
  exact hy

theorem twistedKoszulComposite_naturality (c : IsChar p S δ) (le : B.V ⊆ S) {V V' : Rep.{0} R (GroupTimesTorus n M K)} (f : V ⟶ V') (χ χ' : (Af K)ˣ →* Rˣ)
    (k0 : (X.one S χ').Ch →ₗ[R] R) (z : (ends X S (πH X S B δ V) {false}).Ch) :
    TwistedKoszulComposite X S B δ V' χ χ' k0 (change f.hom.toLinearMap (ends X S (πH X S B δ V) {false}) (ends X S (πH X S B δ V') {false}) z) =
      change f.hom.toLinearMap (low X S (π0 X S B δ V)) (low X S (π0 X S B δ V')) (TwistedKoszulComposite X S B δ V χ χ' k0 z) := by
  rw [koszulMap_apply₂, koszulMap_apply₂]
  have hμ : ∀ (x : V) (y : R), f.hom.toLinearMap ((LinearMap.lsmul R V).flip x y) =
      (LinearMap.lsmul R V').flip (f.hom.toLinearMap x) ((LinearMap.id : R →ₗ[R] R) y) := fun x y => by simp
  have h₁ : ∀ g ∈ twSub X S 1 (π0 X S B δ V), ⇑f.hom.toLinearMap ∘ g ∈ twSub X S 1 (π0 X S B δ V') := fun g hg => by
    rw [mem_twSub] at hg ⊢
    have := natMemπ0 X S B δ f _ hg
    convert this using 1
    funext a
    exact (f.hom.toLinearMap.map_smul _ _).symm
  have h₂ : ∀ g ∈ π2 X S δ, ⇑(LinearMap.id : R →ₗ[R] R) ∘ g ∈ π2 X S δ := fun g hg => hg
  have := (isStepH X S B δ c le V).faceMap_change (isProdH X S B δ c V) (bijOn_twist_coef X S B δ c V) (isStepH X S B δ c le V')
    (isProdH X S B δ c V') (bijOn_twist_coef X S B δ c V') (Set.mem_singleton false) f.hom.toLinearMap f.hom.toLinearMap LinearMap.id hμ
    (natMemπH X S B δ f) h₁ h₂ z
  rw [ArtinAllFields.EF.Op.Bd.BoundaryCoefficients.change_id] at this
  erw [this]
  exact natKMap _ _ _

variable {X S B δ} in
theorem natCore (c : IsChar p S δ) (le : B.V ⊆ S) {χ χ' : (Af K)ˣ →* Rˣ} {k : Finset (Fin r) → (X.one S χ').Ch →ₗ[R] R}
    (cl : IsClassFn S χ) (e : χ' * χ = δ (Fin.last n)) {t : Fin r → R} (hk : IsKosFam k t)
    {V V' : Rep.{0} R (GroupTimesTorus n M K)} (f : V ⟶ V') (J : Finset (Fin r)) (i j : ℤ)
    (y : (kernelComplex₃ (resT X S (πH X S B δ V))).X i) (y' : (kernelComplex₃ (resT X S (πH X S B δ V'))).X i)
    (hy : (y'.1.1 : (high X S (πH X S B δ V') .univ).Ch) = change f.hom.toLinearMap (high X S (πH X S B δ V) .univ) (high X S (πH X S B δ V') .univ) y.1.1) :
    (X.valid_sys (S := S) (U := cong p K n) (π := π0 X S B δ V') (A := ∅)).isDifferentialGraded₂.val j ((X.valid_rel (S := S) (U := cong p K (n + 1)) (π := πH X S B δ V') (A₀ := X.allow S (types n 1 ∅)) (A := X.allow S (types n 1 {false}))).isDifferentialGraded₂.entry (X.valid_sys (S := S) (U := cong p K n) (π := π0 X S B δ V') (A := ∅)).isDifferentialGraded₂ (TwistedKoszulComposite X S B δ V' χ χ' (k J)) i j (pre (isStepH X S B δ c le V') i y')) =
      change f.hom.toLinearMap (low X S (π0 X S B δ V)) (low X S (π0 X S B δ V'))
        ((X.valid_sys (S := S) (U := cong p K n) (π := π0 X S B δ V) (A := ∅)).isDifferentialGraded₂.val j ((X.valid_rel (S := S) (U := cong p K (n + 1)) (π := πH X S B δ V) (A₀ := X.allow S (types n 1 ∅)) (A := X.allow S (types n 1 {false}))).isDifferentialGraded₂.entry (X.valid_sys (S := S) (U := cong p K n) (π := π0 X S B δ V) (A := ∅)).isDifferentialGraded₂ (TwistedKoszulComposite X S B δ V χ χ' (k J)) i j (pre (isStepH X S B δ c le V) i y))) := by
  rw [natValEntry _ _ (koszulMap_degree c le cl e hk V' J), natValEntry _ _ (koszulMap_degree c le cl e hk V J), natPre X S B δ c le f i y y' hy, twistedKoszulComposite_naturality X S B δ c le f]
  split_ifs <;> simp

theorem natPhiVal (c : IsChar p S δ) (le : B.V ⊆ S) (χ χ' : (Af K)ˣ →* Rˣ) (k : Finset (Fin r) → (X.one S χ').Ch →ₗ[R] R)
    (V : Rep.{0} R (GroupTimesTorus n M K)) (J : Finset (Fin r)) (i j : ℤ) (y : (kernelComplex₃ (resT X S (πH X S B δ V))).X i) :
    (X.valid_sys (S := S) (U := cong p K n) (π := π0 X S B δ V) (A := ∅)).isDifferentialGraded₂.val j (phi X S B δ c le χ χ' k V J i j y) =
      ((((deg K * n : ℕ) : ℤ) + J.card) * i + J.card).negOnePow •
        (X.valid_sys (S := S) (U := cong p K n) (π := π0 X S B δ V) (A := ∅)).isDifferentialGraded₂.val j ((X.valid_rel (S := S) (U := cong p K (n + 1)) (π := πH X S B δ V) (A₀ := X.allow S (types n 1 ∅)) (A := X.allow S (types n 1 {false}))).isDifferentialGraded₂.entry (X.valid_sys (S := S) (U := cong p K n) (π := π0 X S B δ V) (A := ∅)).isDifferentialGraded₂ (TwistedKoszulComposite X S B δ V χ χ' (k J)) i j (pre (isStepH X S B δ c le V) i y)) := by
  rfl

theorem phi_nat (c : IsChar p S δ) (le : B.V ⊆ S) (χ χ' : (Af K)ˣ →* Rˣ) (k : Finset (Fin r) → (X.one S χ').Ch →ₗ[R] R)
    (cl : IsClassFn S χ) (e : χ' * χ = δ (Fin.last n)) {t : Fin r → R} (hk : IsKosFam k t) :
    ∀ (V V' : Rep.{0} R (GroupTimesTorus n M K)) (f : V ⟶ V') (J : Finset (Fin r)) (i j : ℤ) (y : ((highChainRestrictionKernel X S B δ).obj V).X i),
      phi X S B δ c le χ χ' k V' J i j ((((highChainRestrictionKernel X S B δ).map f).f i).hom y) =
        (((lowChainFunctor X S B (Fin.init δ)).map f).f j).hom (phi X S B δ c le χ χ' k V J i j y) := by
  intro V V' f J i j y
  refine IsDifferentialGraded.val_injective _ ?_
  rw [natValLow]
  have h1 := natPhiVal X S B δ c le χ χ' k V' J i j ((((highChainRestrictionKernel X S B δ).map f).f i).hom y)
  have h2 := natPhiVal X S B δ c le χ χ' k V J i j y
  have h3 := natCore c le cl e hk f J i j y ((((highChainRestrictionKernel X S B δ).map f).f i).hom y) (natValHigh X S B δ f i y.1)
  refine h1.trans ((congrArg (_ • ·) h3).trans ?_)
  erw [h2]
  rw [Units.smul_def, Units.smul_def, map_zsmul]

end nat
end ArtinAllFieldsProofs.StageKoszulMapReduction
