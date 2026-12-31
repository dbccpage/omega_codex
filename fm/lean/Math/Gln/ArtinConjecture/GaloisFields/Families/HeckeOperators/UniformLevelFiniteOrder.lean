import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.ConductorBound
import Gln.ArtinConjecture.GaloisFields.Families.HeckeOperators.UniformLevel
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UniformLevelFiniteOrderWeight
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem exists_open_ker {B : Base} {D : Datum B} (μ : WeightGroup D →* (Ql B.p)ˣ) (hc : Continuous fun x => (μ x : Ql B.p))
    (hf : IsOfFinOrder μ) : ∃ U : OpenSubgroup (WeightGroup D), ∀ q ∈ U, μ q = 1 := by
  obtain ⟨k, hk, hk1⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
  set s : Set (Ql B.p) := {y | y ^ k = 1} with hs
  have hsf : s.Finite := ((Polynomial.nthRoots k (1 : Ql B.p)).toFinset.finite_toSet).subset
    fun y (hy : y ^ k = 1) => by simpa [Polynomial.mem_nthRoots hk] using hy
  have ho : IsOpen (s \ {1})ᶜ := (hsf.subset Set.diff_subset).isClosed.isOpen_compl
  have he : (fun x => (μ x : Ql B.p)) ⁻¹' (s \ {1})ᶜ = (μ.ker : Set (WeightGroup D)) := by
    ext x
    have hx : (μ x : Ql B.p) ^ k = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, hk1, MonoidHom.one_apply, Units.val_one]
    simp [hs, hx, MonoidHom.mem_ker]
  exact ⟨⟨μ.ker, (congrArg IsOpen he).mp (ho.preimage hc)⟩, fun q hq => hq⟩

set_option maxHeartbeats 800000 in
theorem killed {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} (g : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (U : OpenSubgroup (WeightGroup D))
    (hU : ∀ q ∈ U, g (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) ((ArtinSoluble.Iwasawa.of (A := c.O)) q)) = 1) :
    ∀ x : WeightIwasawaAlgebra D c, ArtinSoluble.Iwasawa.proj U x = 0 → g (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) x) = 0 := by
  obtain ⟨-, m, ⟨e⟩⟩ := ArtinGaloisProofs.F8R_S.exists_weightGroup_equiv_padicInt_pi D
  have : ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D) := by
    have : T2Space (WeightGroup D) := e.toHomeomorph.symm.t2Space
    exact ArtinSoluble.IsFiniteZpModule.of_surjective (e.symm : Multiplicative (Fin m → ℤ_[B.p]) →ₜ* WeightGroup D) e.symm.surjective
  obtain ⟨hc, -⟩ := (ArtinGaloisProofs.F8R_S.ok_of_coefficientRingProperties coefficientRingProperties_holds c).fin
  intro x hx
  have hle : ArtinSoluble.Iwasawa.augIdeal c.O (U : Set (WeightGroup D)) ≤ (RingHom.ker g).comap (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)) :=
    ArtinSoluble.Iwasawa.augIdeal_le.2 fun q hq => by
      rw [Ideal.mem_comap, RingHom.mem_ker, map_sub, map_one, map_sub, map_one, hU q hq, sub_self]
  exact hle (ArtinSoluble.Iwasawa.mem_augIdeal_iff.2 fun V hV => by
    rw [← ArtinSoluble.Iwasawa.transition_proj (show U ≤ V from hV) x, hx, map_zero])

end ArtinGaloisProofs.UniformLevelFiniteOrderWeight

theorem ArtinGalois.Fam.opUnifF_holds : ArtinGalois.Fam.OpUnifF := by
  unfold ArtinGalois.Fam.OpUnifF
  intro B D c W0 n χ f φ hμ _ _ _ _ hev _ I _ hOpen
  obtain ⟨U, hU⟩ := ArtinGaloisProofs.UniformLevelFiniteOrderWeight.exists_open_ker χ.μ χ.cμ hμ
  have hkill := ArtinGaloisProofs.UniformLevelFiniteOrderWeight.killed (ArtinGalois.Fam.chS f) U (fun q hq => (hev.1.1.2.1 q).trans (by rw [hU q hq, Units.val_one]))
  obtain ⟨c1, hc1, h⟩ := ArtinGaloisProofs.UniformOperatorLevel.tw_unif D c W0 n U
  refine ⟨c1, fun m cc hcc => ?_⟩
  have hm' : ∀ x : ArtinGalois.Fam.WeightIwasawaAlgebra D c, ArtinSoluble.Iwasawa.proj U x = 0 →
      algebraMap (ArtinGalois.Fam.WeightIwasawaAlgebra D c) (ArtinGalois.Fam.LevelWeightDiamondAlgebra D c n) x ∈ ArtinGalois.Fam.aI f I m := fun x hx => by
    rw [Ideal.mem_comap]
    have h0 : (ArtinGalois.Fam.chS f).rangeRestrict (algebraMap _ _ x) = 0 := Subtype.ext (hkill x hx)
    rw [h0]; exact zero_mem _
  obtain ⟨k, hk⟩ := (hOpen m).1
  exact ⟨⟨k, U, hk, hm'⟩, hc1.trans hcc, h _ hm' cc hcc⟩
