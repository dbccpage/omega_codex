import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.NaturalFiniteModel
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.LevelInclusion
import Gln.ArtinConjecture.GaloisFields.Families.ModelComparison.OpenIdealMatching
import Gln.ArtinConjecture.GaloisFields.Families.ModelReduction.AugmentationIdeal
import Gln.ArtinConjecture.GaloisFields.Families.HeckeOperators.UniformLevelFiniteOrder
import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.LevelLowering
import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.LevelInclusion
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.QuotientCoefficients
import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryOperators.DistinctPlacesCommute
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelZeroOpenUniform
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B}

theorem openI_comapOpenIdeal {χ : Arith D} {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} (hδ : χ.δ = 1) (hμ : IsOfFinOrder χ.μ) (hEv : EvS χ 0 f0)
    (hle : ∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) (I : ℕ → Ideal f0.range)
    (hI : ∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) (m : ℕ) :
    IsOpenLevelIdeal 0 (comapOpenIdeal f0 I m) := by
  have hiff : ∀ (k : ℕ) (x : LevelWeightDiamondAlgebra D c 0), x ∈ comapOpenIdeal f0 I k ↔ ‖f0 x‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ k := fun k x => hI k _
  refine (ArtinGaloisProofs.GroupRingAugmentation₂.open_iff D c 0 _).2 ⟨⟨m, (hiff m _).2 ?_⟩, ?_⟩
  · have e : ∀ g : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D 0) →+* Ql B.p,
        ‖g ((B.p : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D 0)) ^ m)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m := fun g => by
      rw [map_pow, norm_pow, map_natCast]
    exact e f0
  have hL : χ.Lev 0 := by
    intro x
    rw [hδ]; rfl
  obtain ⟨θ, h0, h1, hker⟩ := ArtinGaloisProofs.CharacterKernelOpenness.ker_small χ hμ hL f0 hEv.1 hEv.2
  have hp : 0 < ‖((B.p : ℕ) : Ql B.p)‖ ^ m :=
    pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 B.fp.out.ne_zero)) m
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hp h1
  exact ⟨k, fun x hx => (hiff m x).2
    ((ArtinGaloisProofs.CharacterKernelOpenness.ball_pow f0 (fun y => hle ⟨_, ⟨y, rfl⟩⟩) _ h0 hker k x hx).trans hk.le)⟩

theorem exists_uniform_opHyp_comapOpenIdeal (W0 : BasicWeightData D) {χ : Arith D} {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} (hμ : IsOfFinOrder χ.μ) (hEv : EvS χ 0 f0)
    (I : ℕ → Ideal f0.range) (ho : ∀ m, IsOpenLevelIdeal 0 (comapOpenIdeal f0 I m)) :
    ∃ c1 : ℕ, ∀ m cc, c1 ≤ cc → OpHyp D c W0 0 (comapOpenIdeal f0 I m) cc := by
  obtain ⟨U, hU⟩ := ArtinGaloisProofs.UniformLevelFiniteOrderWeight.exists_open_ker χ.μ χ.cμ hμ
  have hkill := ArtinGaloisProofs.UniformLevelFiniteOrderWeight.killed f0 U (fun q hq => (hEv.1.2.1 q).trans (by rw [hU q hq, Units.val_one]))
  obtain ⟨c1, hc1, h⟩ := ArtinGaloisProofs.UniformOperatorLevel.tw_unif D c W0 0 U
  refine ⟨c1, fun m cc hcc => ?_⟩
  have hm' : ∀ x : WeightIwasawaAlgebra D c, ArtinSoluble.Iwasawa.proj U x = 0 → algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0) x ∈ comapOpenIdeal f0 I m := fun x hx => by
    rw [Ideal.mem_comap]
    have h0 : f0.rangeRestrict (algebraMap _ _ x) = 0 := Subtype.ext (hkill x hx)
    rw [h0]; exact zero_mem _
  obtain ⟨k, hk⟩ := (ho m).1
  exact ⟨⟨k, U, hk, hm'⟩, hc1.trans hcc, h _ hm' cc hcc⟩

end ArtinGaloisProofs.LevelZeroOpenUniform

theorem ArtinGalois.Fam.levelZeroModelMatchingFinOrder_holds : ArtinGalois.Fam.LevelZeroModelMatchingFinOrder := by
  unfold ArtinGalois.Fam.LevelZeroModelMatchingFinOrder
  intro h1 h2 _ h4 B D c W0 C hOK hSp χ f0 hδ hμ hEv hle _ I hI _ _
  have ho := ArtinGaloisProofs.LevelZeroOpenUniform.openI_comapOpenIdeal hδ hμ hEv hle I hI
  obtain ⟨c1, hc1⟩ := ArtinGaloisProofs.LevelZeroOpenUniform.exists_uniform_opHyp_comapOpenIdeal W0 hμ hEv I ho
  obtain ⟨πU, hπ, hK⟩ := ArtinGaloisProofs.fmc0.top h1 h2 h4 W0 C hSp
  have hLD : ArtinGalois.Fam.LevDownM2 :=
    ArtinGalois.Fam.levelLoweringOfInclusion_holds ArtinGalois.Fam.levIncl_holds ArtinGalois.Fam.finCc_holds ArtinGalois.Fam.uCommP_holds
  refine ⟨πU, hπ, c1, fun cc hcc m => ?_⟩
  obtain ⟨K, hKm⟩ := hK 0 _ (ho m)
  exact ArtinGaloisProofs.fmc0.desc (P := fun cc => ArtinGalois.Fam.MatchT W0 C πU 0 (ArtinGalois.Fam.comapOpenIdeal f0 I m) cc)
    (fun cc h hs => hLD B D c W0 C hOK.2 hOK.1 hSp πU hπ 0 _ (ho m) cc (hc1 m cc h) (hc1 m (cc + 1) (by omega)) hs)
    K hKm cc hcc
