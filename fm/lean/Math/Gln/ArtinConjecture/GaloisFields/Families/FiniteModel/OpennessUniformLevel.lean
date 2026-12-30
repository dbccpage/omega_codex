import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.Hypotheses
import Gln.ArtinConjecture.GaloisFields.Families.ModelReduction.AugmentationIdeal
import Gln.ArtinConjecture.GaloisFields.Families.HeckeOperators.UniformLevel
import Gln.ArtinConjecture.GaloisFields.Families.ModelComparison.OpenIdealMatching
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ChainEndomorphismSymmetrisation
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem openIS_holds : OpenIS := by
  intro B D c n χ f hμ _ hL hEv hle I hI _ m
  have hiff : ∀ (k : ℕ) (x : LevelWeightDiamondAlgebra D c n), x ∈ aI f I k ↔ ‖chS f x‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ k := fun k x => hI k _
  refine (ArtinGaloisProofs.GroupRingAugmentation₂.open_iff D c n _).2 ⟨⟨m, (hiff m _).2 ?_⟩, ?_⟩
  · have e : ∀ g : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) →+* Ql B.p,
        ‖g ((B.p : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) ^ m)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m := fun g => by
      rw [map_pow, norm_pow, map_natCast]
    exact e (chS f)
  obtain ⟨θ, h0, h1, hker⟩ := ArtinGaloisProofs.CharacterKernelOpenness.ker_small χ hμ hL (chS f) hEv.1 hEv.2
  have hp : 0 < ‖((B.p : ℕ) : Ql B.p)‖ ^ m :=
    pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 B.fp.out.ne_zero)) m
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hp h1
  exact ⟨k, fun x hx => (hiff m x).2
    ((ArtinGaloisProofs.CharacterKernelOpenness.ball_pow (chS f) (fun y => hle ⟨_, ⟨y, rfl⟩⟩) _ h0 hker k x hx).trans hk.le)⟩

theorem root_one {B : Base} {z : Ql B.p} {m : ℕ} (hm : 0 < m) (hz : z ^ m = 1) (h : ‖z - 1‖ < ‖(m : Ql B.p)‖) :
    z = 1 := by
  have h1 : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 (by rw [← norm_pow, hz, norm_one])
  have hs : ‖(∑ i ∈ Finset.range m, z ^ i) - (m : Ql B.p)‖ ≤ ‖z - 1‖ := by
    have e : (∑ i ∈ Finset.range m, z ^ i) - (m : Ql B.p) = ∑ i ∈ Finset.range m, (z ^ i - 1) := by simp
    rw [e]
    refine ArtinGaloisProofs.CharacterKernelOpenness.sum_le _ _ (norm_nonneg _) fun i _ => ?_
    rw [← geom_sum_mul, norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) (ArtinGaloisProofs.CharacterKernelOpenness.sum_le _ _ zero_le_one fun j _ => ?_)
    rw [norm_pow, h1, one_pow]
  have hne : (∑ i ∈ Finset.range m, z ^ i) ≠ 0 := fun h0 => by
    rw [h0, zero_sub, norm_neg] at hs
    exact absurd h (not_lt.2 hs)
  have := geom_sum_mul z m
  rw [hz, sub_self] at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hne)

theorem opUnifS_holds : OpUnifS := by
  intro B D c W0 n χ f hμ _ hL hEv hle I hI hop
  obtain ⟨hC, hG, hK⟩ := hEv.1
  obtain ⟨m, hm, he⟩ := isOfFinOrder_iff_pow_eq_one.1 hμ
  have hm0 : 0 < ‖(m : Ql B.p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hm.ne')
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hm0
    (show ((B.p : ℝ)⁻¹) < 1 from inv_lt_one_of_one_lt₀ (by exact_mod_cast B.fp.out.one_lt))
  obtain ⟨U, hU⟩ := hK k
  have hμU : ∀ x ∈ U, (χ.μ x : Ql B.p) = 1 := fun x hx => by
    refine root_one hm ?_ ?_
    · rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, he]; simp
    · have h := hU (ArtinSoluble.Iwasawa.of c.O x - 1) (by
        rw [← RingHom.mem_ker, ArtinSoluble.Iwasawa.ker_proj]
        exact ArtinSoluble.Iwasawa.of_sub_one_mem_augIdeal hx)
      rw [map_sub, map_one, hG] at h
      exact lt_of_le_of_lt h hk
  obtain ⟨c1, hc1, h⟩ := ArtinGaloisProofs.UniformOperatorLevel.tw_unif D c W0 n U
  refine ⟨c1, fun mm cc hcc => ⟨?_, hc1.trans hcc, h _ (fun x hx => ?_) cc hcc⟩⟩
  · exact (openFin_holds B D c n _ (hop mm)).1
  · have hle' : ArtinSoluble.Iwasawa.augIdeal c.O (U : Set (WeightGroup D)) ≤
        RingHom.ker ((chS f).comp (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n))) :=
      ArtinSoluble.Iwasawa.augIdeal_le.2 fun g hg => by
        rw [RingHom.mem_ker, map_sub, map_one, hG, hμU g hg, sub_self]
    have h0 : chS f (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) x) = 0 := by
      refine hle' ?_
      rw [← ArtinSoluble.Iwasawa.ker_proj]
      exact hx
    refine (hI mm _).2 ?_
    change ‖chS f (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) x)‖ ≤ _
    rw [h0, norm_zero]
    positivity

def MatchG {B : Base} {D : Datum B} {c : Coef B} (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0))
    (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) : Prop :=
  ∃ (ψT : PlaceOutsideLevel D n → Fin D.N → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc)) (ψH : RamifiedHeckeFunction D c W0 → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc))
    (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc))
    (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc))
    (ψG : ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ' : GalK D γ⁻¹), Rep.res (gK D γ⁻¹ hγ') (CoefficientModuleCochains W0 n 𝔞 cc) ⟶ CoefficientModuleCochains W0 n 𝔞 cc),
    HasHeckeGaloisOperators W0 πU 𝔞 cc ψT ψH ψU ψP ψM ψG ∧
    Matches (C.base n (Ideal.Quotient.mk 𝔞)) (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) (InvertibleOperatorIndex D n) (NilpotentOperatorIndex D n)
      (InvertibleOperatorFamily ψU ψP) (NilpotentOperatorFamily ψP ψM) (Tix D c W0 n) (fun t => C.opA n 𝔞 (opY C n t) (operator_isChainMap C n t)) (opX ψT ψH ψG)

end ArtinGaloisProofs.ChainEndomorphismSymmetrisation
