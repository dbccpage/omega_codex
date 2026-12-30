import Mathlib
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.F8A_deg
open scoped TensorProduct

theorem lift_unique {B Z L T : Type} [CommRing B] [CommRing Z] [Algebra B Z] [Field L]
    [CommRing T] [Algebra L T] (y : Z →+* L)
    (het : ∀ (Q : Ideal Z) [Q.IsPrime], Q = RingHom.ker y → Algebra.IsEtaleAt B Q)
    (g : Z →+* T) (I : Ideal T) (hI : I ^ 2 = ⊥)
    (hB : ∀ b, g (algebraMap B Z b) = algebraMap L T (y (algebraMap B Z b)))
    (hg : ∀ z, g z - algebraMap L T (y z) ∈ I) (z : Z) :
    g z = algebraMap L T (y z) := by
  have : (RingHom.ker y).IsPrime := RingHom.ker_isPrime y
  set Q := RingHom.ker y
  have hE : Algebra.IsEtaleAt B Q := het Q rfl
  have : Algebra.FormallyEtale B (Localization.AtPrime Q) := hE
  let g2 : Z →+* T := (algebraMap L T).comp y
  have h2 : ∀ s : Q.primeCompl, IsUnit (g2 s) := fun s =>
    (Ne.isUnit (show y s ≠ 0 from s.2)).map (algebraMap L T)
  have h1 : ∀ s : Q.primeCompl, IsUnit (g s) := fun s => by
    have hn : IsNilpotent (g s - g2 s) := ⟨2, by
      have := Ideal.pow_mem_pow (hg s) 2
      rw [hI] at this; exact this⟩
    have := hn.isUnit_add_left_of_commute (h2 s) (Commute.all _ _)
    simpa using this
  let G1 : Localization.AtPrime Q →+* T := IsLocalization.lift h1
  let G2 : Localization.AtPrime Q →+* T := IsLocalization.lift h2
  letI : Algebra B T := (g.comp (algebraMap B Z)).toAlgebra
  let A1 : Localization.AtPrime Q →ₐ[B] T := { G1 with
    commutes' := fun b => by
      show G1 (algebraMap B _ b) = g (algebraMap B Z b)
      rw [IsScalarTower.algebraMap_apply B Z (Localization.AtPrime Q)]
      exact IsLocalization.lift_eq h1 _ }
  let A2 : Localization.AtPrime Q →ₐ[B] T := { G2 with
    commutes' := fun b => by
      show G2 (algebraMap B _ b) = g (algebraMap B Z b)
      rw [IsScalarTower.algebraMap_apply B Z (Localization.AtPrime Q), hB]
      exact IsLocalization.lift_eq h2 _ }
  have key : (Ideal.Quotient.mk I).comp G1 = (Ideal.Quotient.mk I).comp G2 := by
    refine IsLocalization.ringHom_ext Q.primeCompl (RingHom.ext fun w => ?_)
    simp only [RingHom.comp_apply, G1, G2, IsLocalization.lift_eq]
    exact Ideal.Quotient.eq.2 (hg w)
  have hA : A1 = A2 := Algebra.FormallyUnramified.ext I ⟨2, hI⟩ fun w => RingHom.congr_fun key w
  have := DFunLike.congr_fun hA (algebraMap Z _ z)
  simp only [A1, A2, G1, G2, AlgHom.coe_mk] at this
  exact ((IsLocalization.lift_eq h1 z).symm.trans this).trans (IsLocalization.lift_eq h2 z)

theorem exists_kill {C L M : Type} [CommRing C] [Field L] [Algebra C L] [AddCommGroup M] [Module C M]
    [Module.Finite C M] (h : Subsingleton (L ⊗[C] M)) :
    ∃ s : C, algebraMap C L s ≠ 0 ∧ ∀ m : M, s • m = 0 := by
  have hq : (RingHom.ker (algebraMap C L)).IsPrime := RingHom.ker_isPrime _
  set q := RingHom.ker (algebraMap C L)
  by_contra hc
  push Not at hc
  have hs : (⟨q, hq⟩ : PrimeSpectrum C) ∈ Module.support C M := by
    rw [Module.support_eq_zeroLocus]
    intro s hs
    by_contra hsq
    obtain ⟨m, hm⟩ := hc s hsq
    exact hm (Module.mem_annihilator.1 hs m)
  have hn : Nontrivial (q.ResidueField ⊗[C] M) :=
    (Module.mem_support_iff_nontrivial_residueField_tensorProduct ⟨q, hq⟩).1 hs
  let k : q.ResidueField →ₐ[C] L := Ideal.ResidueField.liftₐ q (Algebra.ofId C L)
    le_rfl (fun s hs => Ne.isUnit hs)
  letI : Algebra q.ResidueField L := k.toRingHom.toAlgebra
  haveI : IsScalarTower C q.ResidueField L := IsScalarTower.of_algebraMap_eq fun c => (k.commutes c).symm
  have : Nontrivial (L ⊗[q.ResidueField] (q.ResidueField ⊗[C] M)) := inferInstance
  have := (TensorProduct.AlgebraTensorModule.cancelBaseChange C q.ResidueField L L M).symm.toEquiv.nontrivial
  exact not_nontrivial _ this

theorem exists_point {C Z L : Type} [CommRing C] [CommRing Z] [Algebra C Z] [Module.Finite C Z]
    [Field L] [IsAlgClosed L] (hinj : Function.Injective (algebraMap C Z)) (φ : C →+* L) :
    ∃ y : Z →+* L, y.comp (algebraMap C Z) = φ := by
  letI : Algebra C L := φ.toAlgebra
  have hn : Nontrivial (L ⊗[C] Z) := by
    refine not_subsingleton_iff_nontrivial.1 fun h => ?_
    obtain ⟨s, hs, hs'⟩ := exists_kill h
    have : algebraMap C Z s = 0 := by simpa [Algebra.smul_def] using hs' 1
    exact hs (by rw [hinj (this.trans (map_zero _).symm), map_zero])
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (L ⊗[C] Z)
  letI := Ideal.Quotient.field m
  have hb : Function.Bijective (algebraMap L ((L ⊗[C] Z) ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let π : L ⊗[C] Z →+* L := (RingEquiv.ofBijective _ hb).symm.toRingHom.comp (Ideal.Quotient.mk m)
  refine ⟨π.comp (Algebra.TensorProduct.includeRight : Z →ₐ[C] L ⊗[C] Z).toRingHom, RingHom.ext fun c => ?_⟩
  apply (RingEquiv.ofBijective _ hb).injective
  simp only [π, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.toRingHom_eq_coe,
    RingEquiv.apply_symm_apply, RingEquiv.ofBijective_apply, AlgHom.commutes]
  rfl

theorem exists_surj {B C Z L : Type} [CommRing B] [CommRing C] [CommRing Z] [Algebra B C] [Algebra B Z]
    [Algebra C Z] [IsScalarTower B C Z] [Module.Finite C Z] [Field L] [IsAlgClosed L] (y : Z →+* L)
    (huniq : ∀ y' : Z →+* L, y'.comp (algebraMap C Z) = y.comp (algebraMap C Z) → y' = y)
    (het : ∀ (Q : Ideal Z) [Q.IsPrime], Q = RingHom.ker y → Algebra.IsEtaleAt B Q) :
    ∃ s : C, y (algebraMap C Z s) ≠ 0 ∧ ∀ z : Z, ∃ c : C, algebraMap C Z c = algebraMap C Z s * z := by
  letI : Algebra C L := (y.comp (algebraMap C Z)).toAlgebra
  let yA : Z →ₐ[C] L := { y with commutes' := fun _ => rfl }
  let π : L ⊗[C] Z →ₐ[L] L := Algebra.TensorProduct.lift (AlgHom.id L L) yA fun _ _ => Commute.all _ _
  let m := RingHom.ker π
  have hmax : ∀ J : Ideal (L ⊗[C] Z), J.IsMaximal → J = m := by
    intro J hJ
    letI := Ideal.Quotient.field J
    have hb : Function.Bijective (algebraMap L ((L ⊗[C] Z) ⧸ J)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    let π' : L ⊗[C] Z →ₐ[L] L :=
      (AlgEquiv.ofBijective (Algebra.ofId L ((L ⊗[C] Z) ⧸ J)) hb).symm.toAlgHom.comp (Ideal.Quotient.mkₐ L J)
    have h' := huniq (((π'.restrictScalars C).comp Algebra.TensorProduct.includeRight).toRingHom)
      (RingHom.ext fun c => ((π'.restrictScalars C).comp Algebra.TensorProduct.includeRight).commutes c)
    have he : π' = π := Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun z => by
      simpa [π, yA] using RingHom.congr_fun h' z)
    show J = RingHom.ker π
    rw [← he]
    ext w; simp [π', RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  have : IsArtinianRing (L ⊗[C] Z) := IsArtinianRing.of_finite L _
  have hnil : IsNilpotent m := by
    obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := L ⊗[C] Z)
    refine ⟨N, le_bot_iff.1 ((Ideal.pow_right_mono ?_ N).trans hN.le)⟩
    exact le_sInf fun J hJ => (hmax J hJ.2).ge
  have hI : (m.map (Ideal.Quotient.mk (m ^ 2))) ^ 2 = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_quotient_self]
  let g : Z →+* (L ⊗[C] Z) ⧸ m ^ 2 :=
    (Ideal.Quotient.mk (m ^ 2)).comp (Algebra.TensorProduct.includeRight : Z →ₐ[C] L ⊗[C] Z).toRingHom
  have hg : ∀ z, g z = algebraMap L _ (y z) := lift_unique y het g _ hI
    (fun b => by
      rw [IsScalarTower.algebraMap_apply B C Z]
      exact congrArg (Ideal.Quotient.mk (m ^ 2))
        ((Algebra.TensorProduct.includeRight : Z →ₐ[C] L ⊗[C] Z).commutes _))
    (fun z => by
      show Ideal.Quotient.mk (m ^ 2) _ - Ideal.Quotient.mk (m ^ 2) (algebraMap L (L ⊗[C] Z) (y z)) ∈ _
      rw [← map_sub]
      exact Ideal.mem_map_of_mem _ (by simp [m, RingHom.mem_ker, π, yA]))
  have hsq : ∀ r : L ⊗[C] Z, r - algebraMap L _ (π r) ∈ m ^ 2 := by
    intro r
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul l z =>
      have hz : (1 : L) ⊗ₜ[C] z - algebraMap L _ (y z) ∈ m ^ 2 := Ideal.Quotient.eq.1 (hg z)
      have := Ideal.mul_mem_left _ (algebraMap L (L ⊗[C] Z) l) hz
      simpa [π, yA, mul_sub, Algebra.TensorProduct.algebraMap_apply] using this
    | add a b ha hb =>
      simpa [map_add, add_sub_add_comm] using (m ^ 2).add_mem ha hb
  have hle : m ≤ m ^ 2 := fun r hr => by simpa [RingHom.mem_ker.1 hr] using hsq r
  have hpow : ∀ k, m ≤ m ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine hle.trans ?_
      rw [pow_two, pow_succ _ (k + 1)]
      exact Ideal.mul_mono ih le_rfl
  obtain ⟨N, hN⟩ := hnil
  have hm0 : ∀ r : L ⊗[C] Z, r = algebraMap L _ (π r) := by
    intro r
    have h2 : r - algebraMap L _ (π r) ∈ m := Ideal.pow_le_self two_ne_zero (hsq r)
    have := hpow N h2
    rw [pow_succ, hN] at this
    exact sub_eq_zero.1 (by simpa using this)
  have hker : Subsingleton (L ⊗[C] (Z ⧸ LinearMap.range (Algebra.linearMap C Z))) := by
    refine ⟨fun a b => ?_⟩
    suffices h : ∀ a : L ⊗[C] (Z ⧸ LinearMap.range (Algebra.linearMap C Z)), a = 0 by rw [h a, h b]
    intro a
    obtain ⟨r, rfl⟩ := LinearMap.lTensor_surjective L (Submodule.mkQ_surjective _) a
    rw [hm0 r, Algebra.TensorProduct.algebraMap_apply, LinearMap.lTensor_tmul,
      show (LinearMap.range (Algebra.linearMap C Z)).mkQ 1 = 0 from
        (Submodule.Quotient.mk_eq_zero _).2 ⟨1, by simp⟩, TensorProduct.tmul_zero]
  obtain ⟨s, hs, hs'⟩ := exists_kill hker
  refine ⟨s, hs, fun z => ?_⟩
  have := hs' (Submodule.Quotient.mk z)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
  obtain ⟨c, hc⟩ := this
  exact ⟨c, by simpa [Algebra.smul_def] using hc⟩

end ArtinGaloisProofs.F8A_deg
