import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MonomialRestriction.DoubleCosetInjection
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.Part03
import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.OpenIdealHigherLevel
import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.OpenIdealBaseLevel
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeMonomialRestriction
open ArtinGalois.Fam ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f44 ArtinGaloisProofs.TraceMapHeckeCommute ArtinGalois.BlockPermutationLemmas

variable {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} {n cc : ℕ}

lemma prime_pow_eq_zero_of_mem {c : Coef B} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} (hp : (B.p : LevelWeightDiamondAlgebra D c 0) ^ n ∈ 𝔞) : (B.p : Rb D c n 𝔞) ^ n = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (bI D c n 𝔞)), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  show toLevelZeroQuotient n 𝔞 _ = 0
  rw [map_pow, map_natCast, ← map_natCast (Ideal.Quotient.mk 𝔞), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact hp

lemma norm_ov' {i : Fin D.r} {m : ℕ} {w : RamanujanSelberg.Pl D.K} (h : PlaceLiesAbove w (D.q i m)) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (D.q i m).asIdeal := by
  obtain ⟨P, hP, hPK, hPF⟩ := h
  haveI := hP
  exact (deg_one D.hFK P hPK hPF (D.q_splitsCompletely i m P hP hPF)).1

lemma q_one' {c : Coef B} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} (hp : (B.p : LevelWeightDiamondAlgebra D c 0) ^ n ∈ 𝔞) (w : AuxiliaryLevelPlace D n) :
    ((LocalCorrespondence.lf w.1).q : Rb D c n 𝔞) = 1 := by
  show ((Ideal.absNorm w.1.asIdeal : ℕ) : Rb D c n 𝔞) = 1
  obtain ⟨j, hj⟩ := ArtinGaloisProofs.AuxiliaryPlaceOperator.rn_above w.2
  have h1 : (((Ideal.absNorm w.1.asIdeal : ℤ) - 1 : ℤ) : ZMod (B.p ^ n)) = 0 := by
    rw [norm_ov' hj]; push_cast; rw [D.qnorm j n, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  obtain ⟨k, hk⟩ := h1
  have := congrArg (fun x : ℤ => (x : Rb D c n 𝔞)) hk
  push_cast at this
  rw [prime_pow_eq_zero_of_mem hp, zero_mul, sub_eq_zero] at this
  exact this

section glob
variable [Fintype (AuxiliaryLevelPlace D n)]

theorem hP_mul (g g' : FiniteAdelicGL₁₁ D) : hP (n := n) (g * g') = hP (n := n) g * hP (n := n) g' := by
  funext w; simp [hP, map_mul]

theorem productComponents_productEmbedding (h : ∀ w : AuxiliaryLevelPlace D n, G (LocalCorrespondence.lf w.1) (2 * B.b + 1)) : hP (n := n) (jP h) = h := by
  funext w
  simp only [hP]
  rw [componentAt_productEmbedding, dif_pos w.2, tau_tau]
  exact MulEquiv.symm_apply_apply _ _

theorem remainder_of_localPositive {w : AuxiliaryLevelPlace D n} {k : ℕ} {t : FiniteAdelicGL₁₁ D} (ht : LocPos D w.1 k t) : rr (n := n) t = 1 := by
  obtain ⟨-, -, -, -, -, -, hl⟩ := ht
  refine ArtinGaloisProofs.LocalLevelHeckeOperator.adelicGroup_eq_of_localComponent_eq D fun v => ?_
  rw [componentAt_remainder, map_one]
  split_ifs with hv
  · rfl
  · exact hl v fun e => hv (e ▸ w.2)

theorem support_of_inGeneratedHeckeAlgebra (hcc : 1 ≤ cc) {c : Coef B} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {f : FiniteAdelicGL₁₁ D → Rb D c n 𝔞}
    (hf : InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) f) : ∀ g, f g ≠ 0 → rr (n := n) g ∈ LevelSubgroup D n cc := by
  induction hf with
  | gen h =>
    rcases h with ⟨w, k, t, ht, rfl⟩ | rfl
    · intro g hg
      have hmem : g ∈ doubleCosetSet₅ (LevelSubgroup D n cc) t := by by_contra hn; exact hg (if_neg hn)
      obtain ⟨u, hu, u', hu', rfl⟩ := hmem
      rw [remainder_mul₂, remainder_mul₂, remainder_of_localPositive ht, mul_one]
      exact (LevelSubgroup D n cc).mul_mem (rr_of_mem_levelSubgroup hcc hu) (rr_of_mem_levelSubgroup hcc hu')
    · intro g hg
      have hmem : g ∈ (LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D)) := by by_contra hn; exact hg (if_neg hn)
      exact rr_of_mem_levelSubgroup_zero hcc hmem
  | one =>
    intro g hg
    have hmem : g ∈ (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D)) := by by_contra hn; exact hg (if_neg hn)
    exact rr_of_mem_levelSubgroup hcc hmem
  | zero => intro g hg; exact (hg rfl).elim
  | @add f1 g1 _ _ h1 h2 =>
    intro g hg
    by_cases h : f1 g = 0
    · rw [Pi.add_apply, h, zero_add] at hg; exact h2 g hg
    · exact h1 g h
  | zsmul z _ h =>
    intro g hg
    refine h g fun h0 => hg ?_
    rw [Pi.smul_apply, h0, smul_zero]
  | conv _ _ h1 h2 =>
    intro y hy
    obtain ⟨a, ha⟩ := ArtinGaloisProofs.ConvolutionBiinvariantFunctions.conv_ne hy
    have e : y = a.out * (a.out⁻¹ * y) := by group
    rw [e, remainder_mul₂]
    exact (LevelSubgroup D n cc).mul_mem (h1 _ (left_ne_zero_of_mul ha)) (h2 _ (right_ne_zero_of_mul ha))

theorem faithful (hcc : 1 ≤ cc) (hF : ParahoricHeckeRestrictionBijective) {c : Coef B} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)}
    (ϖ : ∀ w : AuxiliaryLevelPlace D n, (LocalCorrespondence.lf w.1).Kˣ) (hϖ : ∀ w, RamanujanSelberg.Unif (LocalCorrespondence.lf w.1).v (ϖ w))
    (hq : ∀ w : AuxiliaryLevelPlace D n, ((LocalCorrespondence.lf w.1).q : Rb D c n 𝔞) = 1) {f : FiniteAdelicGL₁₁ D → Rb D c n 𝔞}
    (hf : InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) f) (hbi : ArtinGaloisProofs.ConvolutionBiinvariantFunctions.BiI (LevelSubgroup D n cc) f)
    (h0 : ∀ x, f (iota ϖ x) = 0) : f = 0 := by
  funext g
  by_contra hg
  haveI : Nontrivial (Rb D c n 𝔞) := nontrivial_of_ne _ _ hg
  have hz := support_of_inGeneratedHeckeAlgebra hcc hf g hg
  choose e σ u hu u' hu' hdec using fun w => bruhat hF (hϖ w) (hq w) (hP (n := n) g w)
  let x : MWt (AuxiliaryLevelPlace D n) B.b := fun w => (e w, σ w)
  have hx : hP (n := n) g = u * mP ϖ x * u' := funext hdec
  have hg' : g = jP u * iota ϖ x * (jP u' * rr (n := n) g) := by
    conv_lhs => rw [← jP_hP_rr_decomposition (n := n) g, hx, map_mul, map_mul]
    simp only [iota, mul_assoc]
  apply hg
  rw [hg', hbi _ _ ((LevelSubgroup D n cc).mul_mem ((jP_mem_levelSubgroup_iff hcc _).2 hu') hz) _ ((jP_mem_levelSubgroup_iff hcc _).2 hu)]
  exact h0 x

end glob
end ArtinGaloisProofs.HeckeMonomialRestriction
