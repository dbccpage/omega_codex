import Gln.ArtinConjecture.AllFieldsProofs.Lattices.LatticeChainComplex.Defs
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal

set_option autoImplicit false

open Module

namespace ArtinAllFieldsLemmas.LatticeStabiliser₃

theorem isPrincipalIdealRing_of_isLocalization {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (M : Submonoid R)
    [IsLocalization M S] [IsPrincipalIdealRing R] : IsPrincipalIdealRing S := by
  refine ⟨fun I => ?_⟩
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (I.comap (algebraMap R S))).principal
  refine ⟨⟨algebraMap R S g, ?_⟩⟩
  rw [← IsLocalization.map_under (S := S) M I]
  change Ideal.map (algebraMap R S) (I.comap (algebraMap R S)) = _
  rw [hg]
  rw [Ideal.submodule_span_eq, Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton]

theorem lat_stab (N n ℓ k : ℕ) (hn : n ≠ 0) (hℓ : ℓ.Prime) (hk : 1 ≤ k)
    (L : AddSubgroup (Fin N → ArtinAllFieldsProofs.Dim.IntLocalizationAway n ℓ k)) (hL : ArtinAllFieldsProofs.Dim.IsLat N n ℓ k L)
    (H : Subgroup (GL (Fin N) (ArtinAllFieldsProofs.Dim.IntLocalizationAway n ℓ k))) (hH : ∀ g ∈ H, ArtinAllFieldsProofs.Dim.matrixImageSubgroup g L = L) :
    ∃ f : H →* GL (Fin N) (Localization.Away ((n : ℕ) : ℤ)), Function.Injective f := by
  let R := ArtinAllFieldsProofs.Dim.IntLocalizationAway n ℓ k
  let A := Localization.Away ((n : ℕ) : ℤ)
  let m : ℤ := ((n * ℓ ^ k : ℕ) : ℤ)
  have hm : m ≠ 0 := by
    simpa [m] using And.intro hn (fun h : ℓ = 0 => absurd h hℓ.ne_zero)
  have hn' : ((n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hn
  have hpA : Submonoid.powers ((n : ℕ) : ℤ) ≤ nonZeroDivisors ℤ :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hn'
  have : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors A hpA
  have : IsPrincipalIdealRing A := isPrincipalIdealRing_of_isLocalization (Submonoid.powers ((n : ℕ) : ℤ))
  have hmR : (n : R) * (ℓ : R) ^ k * IsLocalization.Away.invSelf m = 1 := by
    have h := IsLocalization.Away.mul_invSelf (S := R) m
    simpa [m] using h
  have hnN : (n : R) * ArtinAllFieldsProofs.Dim.invN n ℓ k = 1 := by
    rw [ArtinAllFieldsProofs.Dim.invN, ← mul_assoc]
    exact hmR
  have hnR : IsUnit (algebraMap ℤ R ((n : ℕ) : ℤ)) := by
    rw [map_natCast]
    exact IsUnit.of_mul_eq_one _ hnN
  have hℓR : IsUnit (ℓ : R) := by
    apply (isUnit_pow_iff (by omega : k ≠ 0)).mp
    exact IsUnit.of_mul_eq_one ((n : R) * IsLocalization.Away.invSelf m)
      (by rw [← hmR]; ring)
  let φ : A →+* R := IsLocalization.Away.lift ((n : ℕ) : ℤ) hnR
  let : Algebra A R := φ.toAlgebra
  have hsurj : ∀ x : A, ∃ (j : ℕ) (z : ℤ), x * (n : A) ^ j = (z : A) := fun x => by
    obtain ⟨j, z, h⟩ := IsLocalization.Away.surj ((n : ℕ) : ℤ) x
    exact ⟨j, z, by simpa using h⟩
  have hnA : IsUnit (n : A) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := A) ((n : ℕ) : ℤ)
  have hinjR : Function.Injective (algebraMap ℤ R) :=
    IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors hm)
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨j, z, h⟩ := hsurj x
    have hz : z = 0 := by
      apply hinjR
      have := congrArg φ h
      simpa [hx] using this.symm
    rw [hz, Int.cast_zero] at h
    exact ((hnA.pow j).mul_left_eq_zero).mp h
  obtain ⟨hdiv, a, ha1, ha2⟩ := hL
  have hdivj : ∀ (j : ℕ) (v : Fin N → R), (n : R) ^ j • v ∈ L → v ∈ L := by
    intro j
    induction j with
    | zero => intro v hv; simpa using hv
    | succ j ih =>
      intro v hv
      apply hdiv
      apply ih
      rwa [smul_smul, ← pow_succ]
  have hsmul : ∀ (x : A) (v : Fin N → R), v ∈ L → x • v ∈ L := by
    intro x v hv
    obtain ⟨j, z, h⟩ := hsurj x
    apply hdivj j
    have h' : (n : R) ^ j * φ x = (z : R) := by
      have := congrArg φ h
      simpa [mul_comm] using this
    have e : (n : R) ^ j • x • v = z • v := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, zsmul_eq_mul]
      rw [← mul_assoc]
      exact congrArg (· * v i) h'
    rw [e]
    exact L.zsmul_mem hv z
  let L' : Submodule A (Fin N → R) := { L.toAddSubmonoid with smul_mem' := hsmul }
  have hmem : ∀ v, v ∈ L' ↔ v ∈ L := fun v => Iff.rfl
  let E : (Fin N → A) →ₗ[A] (Fin N → R) := (Algebra.linearMap A R).compLeft (Fin N)
  have hE : ∀ w i, E w i = φ (w i) := fun w i => rfl
  have hE1 : ∀ p, E (Pi.single p 1) = Pi.single p 1 := by
    intro p
    funext i
    rw [hE, Pi.single_apply, Pi.single_apply]
    split <;> simp
  let ul : R := (ℓ : R) ^ a
  have hul : IsUnit ul := hℓR.pow a
  let U : (Fin N → R) →ₗ[A] (Fin N → R) :=
    (LinearMap.lsmul R (Fin N → R) ul).restrictScalars A
  have hU : ∀ v, U v = ul • v := fun v => rfl
  have hUinj : Function.Injective U := fun v w h => hul.smul_left_cancel.mp h
  have hEinj : Function.Injective E := fun v w h => funext fun i => hφ (congrFun h i)
  have hEL : ∀ w, U (E w) ∈ L' := by
    intro w
    rw [pi_eq_sum_univ' w, map_sum, map_sum]
    refine Submodule.sum_mem _ fun p _ => ?_
    rw [map_smul, map_smul, hE1, hU]
    refine L'.smul_mem _ ?_
    rw [hmem]
    refine ha1 _ (AddSubgroup.subset_closure ⟨(p, 0), ?_⟩)
    simp
  have hL0 : ∀ v ∈ ArtinAllFieldsProofs.Dim.L0 N n ℓ k, v ∈ LinearMap.range E := by
    intro v hv
    refine AddSubgroup.closure_le (K := (LinearMap.range E).toAddSubgroup) |>.mpr ?_ hv
    rintro _ ⟨⟨p, q⟩, rfl⟩
    obtain ⟨y, hy⟩ := hnA.exists_right_inv
    refine ⟨Pi.single p (y ^ q), ?_⟩
    have hy' : φ y = ArtinAllFieldsProofs.Dim.invN n ℓ k := by
      have h1 : (n : R) * φ y = 1 := by simpa using congrArg φ hy
      calc φ y = ((n : R) * ArtinAllFieldsProofs.Dim.invN n ℓ k) * φ y := by rw [hnN, one_mul]
        _ = ArtinAllFieldsProofs.Dim.invN n ℓ k * ((n : R) * φ y) := by ring
        _ = ArtinAllFieldsProofs.Dim.invN n ℓ k := by rw [h1, mul_one]
    funext i
    rw [hE]
    simp only [Pi.single_apply]
    split <;> simp [hy']
  let eE := LinearEquiv.ofInjective E hEinj
  let T : L' →ₗ[A] (Fin N → A) := eE.symm.toLinearMap.comp
    ((U.comp L'.subtype).codRestrict (LinearMap.range E) fun v => hL0 _ (ha2 v.1 v.2))
  have hT : Function.Injective T := by
    intro v w h
    exact Subtype.ext (hUinj (congrArg Subtype.val (eE.symm.injective h)))
  let S : (Fin N → A) →ₗ[A] L' := (U.comp E).codRestrict L' hEL
  have hS : Function.Injective S := fun v w h => hEinj (hUinj (congrArg Subtype.val h))
  obtain ⟨c, ⟨b0⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun A (Fin N)) (LinearMap.range T)
  let b1 : Basis (Fin c) A L' := b0.map (LinearEquiv.ofInjective T hT).symm
  have : Module.Finite A L' := Module.Finite.of_basis b1
  have hc : c = N := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hT
    have h2 := LinearMap.finrank_le_finrank_of_injective hS
    rw [Module.finrank_eq_card_basis b1, Fintype.card_fin, Module.finrank_fin_fun] at h1 h2
    omega
  subst hc
  let G : GL (Fin c) R → ((Fin c → R) →ₗ[A] (Fin c → R)) := fun g =>
    (Matrix.mulVecLin (g : Matrix (Fin c) (Fin c) R)).restrictScalars A
  have hG : ∀ g ∈ H, ∀ v ∈ L', G g v ∈ L' := by
    intro g hg v hv
    have h : Matrix.mulVecLin (g : Matrix (Fin c) (Fin c) R) v ∈ ArtinAllFieldsProofs.Dim.matrixImageSubgroup g L := ⟨v, hv, rfl⟩
    rw [hH g hg] at h
    exact h
  let ρ : H →* Module.End A L' :=
    { toFun := fun g => (G g.1).restrict (hG g.1 g.2)
      map_one' := by
        ext v
        simp [G]
      map_mul' := fun g g' => by
        ext v
        simp [G] }
  let F : H →* Matrix (Fin c) (Fin c) A :=
    (LinearMap.toMatrixAlgEquiv b1).toAlgHom.toRingHom.toMonoidHom.comp ρ
  refine ⟨F.toHomUnits, fun g g' h => ?_⟩
  have h1 : ρ g = ρ g' := (LinearMap.toMatrixAlgEquiv b1).injective (congrArg Units.val h)
  apply Subtype.ext
  apply Units.ext
  apply Matrix.toLin'.injective
  apply (Pi.basisFun R (Fin c)).ext
  intro p
  have hp : ul • (Pi.single p 1 : Fin c → R) ∈ L' := by
    have := hEL (Pi.single p 1)
    rwa [hE1, hU] at this
  have h2 : (g.1 : Matrix (Fin c) (Fin c) R).mulVec (ul • Pi.single p 1) =
      (g'.1 : Matrix (Fin c) (Fin c) R).mulVec (ul • Pi.single p 1) :=
    congrArg Subtype.val (LinearMap.congr_fun h1 ⟨_, hp⟩)
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul] at h2
  simpa using hul.smul_left_cancel.mp h2

end ArtinAllFieldsLemmas.LatticeStabiliser₃

theorem ArtinAllFieldsProofs.Dim.latStab_holds : ArtinAllFieldsProofs.Dim.LatStab := by
  unfold ArtinAllFieldsProofs.Dim.LatStab
  intro N n ℓ k hn hℓ _ hk L hL H hH
  exact ArtinAllFieldsLemmas.LatticeStabiliser₃.lat_stab N n ℓ k hn hℓ hk L hL H hH
