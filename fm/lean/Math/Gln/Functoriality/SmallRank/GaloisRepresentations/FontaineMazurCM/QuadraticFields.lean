import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FrobeniusOverSubfield
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingWithBounds
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.SimultaneousAvoidance
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Main
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.FrobeniusSquareRoots
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open PolarisedDeformation (kp Spl)
open scoped Pointwise Classical
noncomputable section
namespace ModularityOverCMFields.QuadraticCMExtensionChoice
open EllipticTateModule

theorem gal_cm (hR : ModularityOverCMFields.M.FrobeniusRootsAndCMFields) {k F : Fld} (ck : IsCMNumberField₃ k) (cF : IsCMNumberField₃ F) (h : k ≤ F) : Gal k ⊓ Gal (kp F) ≤ Gal F := by
  intro x hx
  by_contra n
  obtain ⟨φ, c, hc⟩ := InertPlaceTraceZero.ex_cc
  have hc' : IsComplexConjugation₄ c := ⟨φ, hc⟩
  have a := hR.2.2.1 F cF
  have b := hR.2.2.1 k ck
  have m := a.2.1.two x hx.2 c (a.2.2.1 c hc').1 n (a.2.2.1 c hc').2
  have m' : x * c ∈ Gal k := Gal_anti h m
  have hx1 : x ∈ Gal k := hx.1
  exact (b.2.2.1 c hc').2 ((Subgroup.mul_mem_cancel_left _ hx1).1 m')

theorem residueCard_eq_of_split₃ {K F : Fld} (fK : FiniteDimensional ℚ K) (fF : FiniteDimensional ℚ F) (h : K ≤ F) {P : Ideal Zb}
    (hP : P.IsMaximal) (hl : loc K P ≤ Gal F) : GaloisComparison.qq F P = GaloisComparison.qq K P := by
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P
  have m := hl (WeilDeligneTheory.frob_loc hφ)
  obtain ⟨f, f0, e⟩ := DworkFamily.G.BaseFieldRootsOfUnity.exists_residueCard_eq_pow₂ h P
  have q1 := DworkFamily.G.BaseFieldRootsOfUnity.one_lt_residueCard₈ K P
  have le := DworkFamily.G.BaseFieldRootsOfUnity.residueCard_le_of_smul_sub_pow_mem P m q1 hφ.2
  have ge : GaloisComparison.qq K P ≤ GaloisComparison.qq F P := e ▸ Nat.le_self_pow f0.ne' _
  omega

theorem quad (hS : T.SplitPrimesBoundedPPart) (hR : ModularityOverCMFields.M.FrobeniusRootsAndCMFields) (B : Finset ℕ) : ∃ (A : Fld) (x : Qb) (g : G), FiniteDimensional ℚ A ∧
    (∀ F, IsCMNumberField₃ F → IsCMNumberField₃ (F ⊔ A)) ∧ x ∈ A ∧ (∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → c x = x) ∧ g x ≠ x ∧
    ∀ p ∈ B, p.Prime → SplC p A := by
  have key : ∀ N : Fld, FiniteDimensional ℚ N → ∃ (d : ℕ) (δ : Qb), 0 < d ∧ δ ^ 2 = -(d : Qb) ∧
      (∀ p ∈ B, p.Prime → SplC p (IntermediateField.adjoin ℚ {δ})) ∧
      ∃ g ∈ Gal N, g ∉ Gal (IntermediateField.adjoin ℚ {δ}) := by
    intro N fN
    obtain ⟨d, δ, hd, -, -, h2, sp, ex, -⟩ := hS.2 N B 0 (-1) fN
    exact ⟨d, δ, hd.pos, by rw [h2]; simp, sp, ex⟩
  obtain ⟨d, δ, d0, hδ, sp, -⟩ := key ⊥ inferInstance
  obtain ⟨d₁, δ₁, d10, hδ₁, sp₁, g, hg, n⟩ := key (IntermediateField.adjoin ℚ {δ}) (NonDihedralAuxiliaryChoice.fd_adj δ)
  have δ0 : δ ≠ 0 := fun z => by
    rw [z] at hδ
    have : (d : Qb) = 0 := by simpa using hδ.symm
    exact d0.ne' (by exact_mod_cast this)
  have mδ := IntermediateField.mem_adjoin_simple_self ℚ δ
  have mδ₁ := IntermediateField.mem_adjoin_simple_self ℚ δ₁
  refine ⟨IntermediateField.adjoin ℚ {δ} ⊔ IntermediateField.adjoin ℚ {δ₁}, δ * δ₁, g,
    NonDihedralAuxiliaryChoice.fd_sup (NonDihedralAuxiliaryChoice.fd_adj δ) (NonDihedralAuxiliaryChoice.fd_adj δ₁), fun F cF => ?_,
    mul_mem ((le_sup_left : _ ≤ IntermediateField.adjoin ℚ {δ} ⊔ IntermediateField.adjoin ℚ {δ₁}) mδ)
      ((le_sup_right : _ ≤ IntermediateField.adjoin ℚ {δ} ⊔ IntermediateField.adjoin ℚ {δ₁}) mδ₁),
    fun c hc => ?_, fun e => ?_, fun p hp pp => NonDihedralAuxiliaryChoice.splitsCompletely_sup (sp p hp pp) (sp₁ p hp pp)⟩
  · have c1 := ((hR.2.2.1 F cF).2.2.2.2.1 _ ⟨d, δ, d0, hδ, rfl⟩).1
    have c2 := ((hR.2.2.1 _ c1).2.2.2.2.1 _ ⟨d₁, δ₁, d10, hδ₁, rfl⟩).1
    simpa only [sup_assoc] using c2
  · rw [map_mul, PolarisedDeformation.mh1.conj_neg d0 hδ hc, PolarisedDeformation.mh1.conj_neg d10 hδ₁ hc]
    ring
  · rw [map_mul, mem_Gal.1 hg δ mδ] at e
    exact n (mem_Gal_adjoin.2 (mul_left_cancel₀ δ0 e))

theorem not_same {F A : Fld} {P : Ideal Zb} {x : Qb} {g : G} (hx : x ∈ kp F) (xA : x ∈ A) (gx : g x ≠ x)
    (sp : Dec P ≤ Gal A) : ¬ Same (kp F) P (g • P) := by
  rintro ⟨h, hh, e⟩
  have m : h⁻¹ * g ∈ Dec P := by
    change (h⁻¹ * g) • P = P
    rw [mul_smul, e, inv_smul_smul]
  have f := mem_Gal.1 (sp m) x xA
  have f' : h (h⁻¹ (g x)) = h x := congrArg h f
  rw [mem_Gal.1 hh x hx] at f'
  exact gx (by simpa using f')

end ModularityOverCMFields.QuadraticCMExtensionChoice
