import Gln.ArtinConjecture.GaloisFields.Families.HidaSeparation.Statements
import Gln.ArtinConjecture.GaloisFields.Algebra.FiniteExtensions.Degree
import Gln.ArtinConjecture.GaloisFields.Families.Bases.WeightGroup
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.PointSeparation
open ArtinGalois.Fam ArtinGalois.Fam.HidaExistenceSeparation ArtinGalois.Fam.PointSeparation
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000

lemma deg_eq {B Z L : Type} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [CommRing Z] [IsDomain Z] [Algebra B Z] [Module.Finite B Z] [FaithfulSMul B Z]
    [Field L] [IsAlgClosed L] (t : Z) (y : Z →+* L)
    (huniq : ∀ y' : Z →+* L, y'.comp (algebraMap B Z) = y.comp (algebraMap B Z) → y' t = y t → y' = y)
    (het : ∀ (Q : Ideal Z) [Q.IsPrime], Q = RingHom.ker y → Algebra.IsEtaleAt B Q) :
    (minpoly B t).natDegree = Module.finrank B Z := by
  have hI : IsIntegral B t := IsIntegral.of_finite B t
  have hm : (minpoly B t).Monic := minpoly.monic hI
  let C := AdjoinRoot (minpoly B t)
  let j : C →ₐ[B] Z := (Algebra.adjoin B ({t} : Set Z)).val.comp (AdjoinRoot.Minpoly.toAdjoin B t)
  have hj : Function.Injective j := Subtype.val_injective.comp (minpoly.ToAdjoin.injective hI)
  have hjr : j (AdjoinRoot.root _) = t := by simp [j, C, AdjoinRoot.Minpoly.toAdjoin]
  let _ : Algebra C Z := j.toRingHom.toAlgebra
  have : IsScalarTower B C Z := IsScalarTower.of_algebraMap_eq fun b => (j.commutes b).symm
  have : Module.Finite C Z := Module.Finite.of_restrictScalars_finite B C Z
  obtain ⟨s, hs, hsZ⟩ := ArtinGaloisProofs.F8A_deg.exists_surj (B := B) (C := C) y (fun y' h' => by
      refine huniq y' ?_ ?_
      · refine RingHom.ext fun b => ?_
        simp only [RingHom.comp_apply, IsScalarTower.algebraMap_apply B C Z]
        exact RingHom.congr_fun h' _
      · rw [← hjr]; exact RingHom.congr_fun h' _) het
  choose c hc using hsZ
  have hs0 : s ≠ 0 := fun h => hs (by rw [h, map_zero, map_zero])
  have hc' : ∀ z, j (c z) = j s * z := hc
  have hle : Module.finrank B Z ≤ (minpoly B t).natDegree := by
    let F : Z →ₗ[B] C :=
      { toFun := c
        map_add' := fun a b => hj (by simp only [map_add, hc', mul_add])
        map_smul' := fun b a => hj (by simp only [RingHom.id_apply, map_smul, hc', mul_smul_comm]) }
    have : Module.Finite B C := (AdjoinRoot.powerBasis' hm).finite
    have := F.finrank_le_finrank_of_injective (fun a b hab => by
      have := congrArg j (show c a = c b from hab)
      rw [hc', hc'] at this
      exact mul_left_cancel₀ (fun h => hs0 (hj (h.trans (map_zero j).symm))) this)
    rwa [(AdjoinRoot.powerBasis' hm).finrank, AdjoinRoot.powerBasis'_dim] at this
  exact le_antisymm (ArtinGaloisProofs.F8A_deg.natDegree_minpoly_le t) hle

theorem separation_of_parts (h1 : HeckeElementSeparatesFibre) (h2 : ApproximantValuesConverge) (h3 : ApproximantUniqueInFibre) (h4 : EtaleAtApproximantPoint) : ArtinGalois.Fam.PointSeparation.SeparatingElementExists₃ := by
  unfold ArtinGalois.Fam.PointSeparation.SeparatingElementExists₃
  intro _ hH h13 h13o hPD B D c 𝔊 φ0 𝓕 b Z hZ Zn hC1 χ y Fs hA hCap
  obtain ⟨s, hsep⟩ := h1 hH h13 h13o hPD B D c 𝔊 φ0 𝓕 b Z hZ χ y Fs hA
  obtain ⟨_, _⟩ := ArtinGaloisProofs.f6_65.weightAlgebra_isDomain_isIntegrallyClosed (D := D) b.c'
  let r : ℕ → Ql B.p := fun n => if h : ∃ yn, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) yn then
    (Classical.choose h) ((Zn n).bT (prT D c n s)) else 0
  have hrs : ∀ᶠ n in NatHyperfilter₂, ∃ yn, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) yn ∧ r n = yn ((Zn n).bT (prT D c n s)) := by
    filter_upwards [hCap] with n hn
    have h : ∃ yn, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) yn := hn.exists
    exact ⟨Classical.choose h, Classical.choose_spec h, by simp only [r, dif_pos h]⟩
  have hr := h2 hH h13 h13o hPD B D c 𝔊 φ0 𝓕 b Z hZ Zn hC1 χ y Fs hA hCap s r hrs
  have hU := h3 hH h13 h13o hPD B D c 𝔊 φ0 𝓕 b Z hZ Zn hC1 χ y Fs hA hCap s hsep
  have hE := h4 hH h13 h13o hPD B D c 𝔊 φ0 𝓕 b Z hZ Zn hC1 χ y Fs hA hCap
  have key : ∀ᶠ n in NatHyperfilter₂, ∃ yn, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) yn ∧ r n = yn ((Zn n).bT (prT D c n s)) ∧
      (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).natDegree = Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z ∧
      ((minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).map (y.comp Z.bB)).rootMultiplicity (r n) = 1 ∧
      ∀ ρ, ((minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).map (y.comp Z.bB)).IsRoot ρ →
        ∃ z : (Zn n).Z →+* Ql B.p, z.comp (algebraMap (WeightIwasawaAlgebra D b.c') (Zn n).Z) = y.comp Z.bB ∧
          z ((Zn n).ρ (prT D c n s)) = ρ := by
    filter_upwards [hrs, hU r hr, hE] with n hn hun he
    obtain ⟨yn, hon, hrn⟩ := hn
    have := (Zn n).fin
    have : FaithfulSMul (WeightIwasawaAlgebra D b.c') (Zn n).Z := (faithfulSMul_iff_algebraMap_injective _ _).2 (Zn n).inj
    let y0 : (Zn n).Z →+* Ql B.p := yn.comp (algebraMap (Zn n).Z (Zn n).bar)
    have hy0 : y0.comp (algebraMap (WeightIwasawaAlgebra D b.c') (Zn n).Z) = y.comp Z.bB := by
      rw [← hon.1]
      rfl
    have hy0t : y0 ((Zn n).ρ (prT D c n s)) = r n := hrn.symm
    have huq : ∀ y' : (Zn n).Z →+* Ql B.p, y'.comp (algebraMap (WeightIwasawaAlgebra D b.c') (Zn n).Z) = y0.comp (algebraMap _ _) →
        y' ((Zn n).ρ (prT D c n s)) = y0 ((Zn n).ρ (prT D c n s)) → y' = y0 := fun y' h1' h2' =>
      hun y' (h1'.trans hy0) (h2'.trans hy0t) yn hon
    have het : ∀ (Q : Ideal (Zn n).Z) [Q.IsPrime], Q = RingHom.ker y0 → Algebra.IsEtaleAt (WeightIwasawaAlgebra D b.c') Q :=
      fun Q _ hQ => he yn hon Q hQ
    have hdeg := deg_eq ((Zn n).ρ (prT D c n s)) y0 huq het
    have hR := ArtinGaloisProofs.F8A_deg.roots_core (B := WeightIwasawaAlgebra D b.c') (Z := (Zn n).Z) (L := Ql B.p) ((Zn n).ρ (prT D c n s)) (y.comp Z.bB)
    have hk : Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z / (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).natDegree = 1 := by
      rw [hdeg, Nat.div_self (by rw [← hdeg]; exact minpoly.natDegree_pos (IsIntegral.of_finite _ _))]
    simp only [hk, pow_one] at hR
    refine ⟨yn, hon, hrn, hdeg, ?_, fun ρ hρ => (hR.1 ρ).1 hρ⟩
    rw [← hy0t]
    exact hR.2 y0 hy0 (fun y' h1' h2' => huq y' (h1'.trans hy0.symm) h2') het
  refine ⟨s, r, hr, key.mono fun n hn => ?_, fun ρ hρ hρt => ?_, hsep⟩
  · obtain ⟨yn, -, -, hd, hm, -⟩ := hn
    exact ⟨hd, hm⟩
  · filter_upwards [key, hρ, hU ρ hρt] with n hn hρn hun
    obtain ⟨yn, hon, hrn, -, -, hz⟩ := hn
    obtain ⟨z, hz1, hz2⟩ := hz (ρ n) hρn
    rw [← hz2, hun z hz1 hz2 yn hon, hrn]
    rfl

end ArtinGaloisProofs.PointSeparation
