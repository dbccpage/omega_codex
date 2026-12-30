import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.Uniqueness

noncomputable section

namespace PadicSections.G.TranslationLinearMap

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.Lemmas₅ PadicSections.G.Uniqueness₄

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} (L : IntermediateField K Ω)

def trL (n : ℕ) (B : T.M) : (T.M → Ω) →ₗ[L] (T.M → Ω) where
  toFun f := T.Tr n B f
  map_add' f g := by funext X; simp only [ThetaVarietyData.Tr, Pi.add_apply, add_div]
  map_smul' c f := by
    funext X
    simp only [ThetaVarietyData.Tr, Pi.smul_apply, RingHom.id_apply]
    exact smul_div_assoc _ _ _

theorem translationLinearMap_apply (n : ℕ) (B : T.M) (f : T.M → Ω) : trL L n B f = T.Tr n B f := rfl

theorem scal_mem [IsAlgClosed L] (U : Submodule L (T.M → Ω)) [FiniteDimensional L U]
    (hU : U ≠ ⊥) (c : Ω) (hc : ∀ v ∈ U, c • v ∈ U) : c ∈ L := by
  let φ : U →ₗ[L] U :=
    { toFun := fun v => ⟨c • (v : T.M → Ω), hc v v.2⟩
      map_add' := fun v w => by ext X; simp [mul_add]
      map_smul' := fun r v => by
        ext X
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Algebra.smul_def, Algebra.smul_def]
        ring }
  haveI : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 hU
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue φ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h1 : φ v = μ • v := Module.End.mem_eigenspace_iff.1 hv.1
  have hv0 : (v : T.M → Ω) ≠ 0 := by
    intro h0; exact hv.2 (Subtype.ext h0)
  obtain ⟨X, hX⟩ : ∃ X, (v : T.M → Ω) X ≠ 0 := by
    by_contra hne
    push_neg at hne
    exact hv0 (funext hne)
  have h2 := congrArg (fun w : U => (w : T.M → Ω) X) h1
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    at h2
  rw [Algebra.smul_def] at h2
  have h3 : c = algebraMap L Ω μ := mul_right_cancel₀ hX h2
  rw [h3]
  exact μ.2

theorem chix_neg_left {y : T.M} (hy : y ∈ T.Λ) (X : T.M) : T.χx (-y) X = (T.χx y X)⁻¹ := by
  have hy' : -y ∈ T.Λ := T.Λ.neg_mem hy
  have e : (⟨-y, hy'⟩ : T.Λ) = -⟨y, hy⟩ := rfl
  rw [chix_eq_coe_toMul_chi hy', chix_eq_coe_toMul_chi hy, e, map_neg, AddMonoidHom.neg_apply, toMul_neg,
    Units.val_inv_eq_inv_val]

end

theorem tr_sec (hS0c : S0c) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {n : ℕ} (hn : 2 ≤ n)
    {A B : T.M} (hA : T.IsFixedOverSubfield L A) (hB : T.IsFixedOverSubfield L B) (hBn : n • B ∈ T.Λ) {f : T.M → Ω}
    (hf : f ∈ T.Sec L n A) : T.Tr n B f ∈ T.Sec L n A := by
  have h1 := (hS0c p K k Ω hp hU h T hT L hL).1 n A B f hn hA hB hf
  have hy : -(n • B) ∈ T.Λ := T.Λ.neg_mem hBn
  have hyF : T.IsFixedOverSubfield L (-(n • B)) := by
    intro σ hσ; rw [smul_neg, (galoisFixed_nsmul₂ L hB n) σ hσ]
  have h2 := ((hS0c p K k Ω hp hU h T hT L hL).1 n (A + n • B) B _ hn
    (galoisFixed_add₂ L hA (galoisFixed_nsmul₂ L hB n)) hB h1.1).2.1 (-(n • B)) hy hyF
  have e : A + n • B + -(n • B) = A := by abel
  rw [e] at h2
  have e2 : T.Tr n B f = fun X => T.χx (-(n • B)) X * f (X + B) := by
    funext X
    rw [chix_neg_left hBn, ThetaVarietyData.Tr, div_eq_inv_mul]
  rw [e2]
  exact h2

theorem lift_ex (hC0 : C0) (hDv : Dv) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {n : ℕ} (hn : ¬ p ∣ n)
    (x : T.TorsionQuotient n) : ∃ B, ∃ hB : B ∈ T.TorsionPreimageSubgroup n,
      (QuotientAddGroup.mk (⟨B, hB⟩ : T.TorsionPreimageSubgroup n) : T.TorsionQuotient n) = x ∧ T.IsFixedOverSubfield (k0 K k Ω) B := by
  obtain ⟨⟨B, hB⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hL : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (hC0 p K k Ω hp hU).1
  have hfl := (hDv p K k Ω hp hU h T hT n hn).2.2 B hB
  obtain ⟨y, hy, hyF⟩ := hT.o6b (k0 K k Ω) hL B hfl
  have hBy : B + y ∈ T.TorsionPreimageSubgroup n := by
    show n • (B + y) ∈ T.Λ
    rw [smul_add]
    exact T.Λ.add_mem hB (T.Λ.nsmul_mem hy n)
  refine ⟨B + y, hBy, ?_, hyF⟩
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  simpa using T.Λ.neg_mem hy

end PadicSections.G.TranslationLinearMap

end
