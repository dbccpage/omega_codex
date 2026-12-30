import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.UnramifiedQuotient.CompoundMatrices
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.UnramifiedQuotient.RankBound
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.UnramifiedQuotient.PointsFiniteExtension
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.UnramifiedQuotient.KrullIntersection
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.UnramifiedQuotient.HodgeTateWeights
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open scoped Matrix TensorProduct
noncomputable section
namespace ArtinGaloisProofs.UnramifiedQuotientOnComponent
open DworkFamily.St ArtinGalois.Data ArtinGalois.Loc AutomorphyLiftingStatement

theorem smul_isUnit {A : Type} [CommRing A] {q : ℕ} (a : A) (ha : IsUnit a) (L : Matrix (Fin q) (Fin q) A)
    (hL : IsUnit L) : IsUnit (a • L) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
  exact (ha.pow _).mul ((Matrix.isUnit_iff_isUnit_det L).1 hL)

theorem map_smul_sub {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {q : ℕ} (s : A)
    (L : Matrix (Fin q) (Fin q) A) : f.mapMatrix (s • L - 1) = f s • f.mapMatrix L - 1 := by
  rw [map_sub, map_one]
  congr 1
  ext a b
  simp [Matrix.smul_apply]

theorem Wi_val_eq_smul_lam {p : ℕ} [Fact p.Prime] {N : ℕ} (κ i : ℕ) (U : LocalGaloisMatrixFunction p N) (γ : Γ p) :
    (TwistedExteriorPower κ i U γ).val = ((localCyclotomicCharacter γ : PadicAlgClosure p) ^ (κ * i * (N - i) / 2)) • ArtinGalois.AutomorphyLiftingGlobalData.lam i (U γ).val := by
  have hu : IsUnit (((localCyclotomicCharacter γ : PadicAlgClosure p) ^ (κ * i * (N - i) / 2)) • ArtinGalois.AutomorphyLiftingGlobalData.lam i (U γ).val) :=
    smul_isUnit _ ((Units.isUnit (localCyclotomicCharacter γ)).pow _) _ (lam_isUnit i (U γ))
  unfold TwistedExteriorPower
  dsimp only
  split
  · rfl
  · exact absurd hu ‹_›

variable {p : ℕ} [Fact p.Prime]

theorem one_side (hK : KisinCrystallineLiftingRings) (hWD : ArtinGalois.AutomorphyLiftingGlobalData.ExteriorTwistWeilDeligne) (hCA : ArtinGalois.AutomorphyLiftingGlobalData.ExteriorTwistCrystallineAlgebra) (hAU : ArtinGalois.AutomorphyLiftingGlobalData.ArtinianInertiaCoinvariantsFree)
    {b κ i : ℕ} (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (ρ₁ ρ₂ : AutomorphyLiftingStatement.Rep (2 * b + 1) (AutomorphyLiftingStatement.Ol p))
    (hAt : ArtinGalois.Loc.IsPadicPlace p k P) (hκ : 0 < κ) (hi0 : 0 < i) (hiN : i < 2 * b + 1) (hC : Connect k P ρ₁ ρ₂)
    (hs1 : ArtinGalois.BEnd.StepAt k P b κ (AutomorphyLiftingStatement.gen ρ₁)) (hs2 : ArtinGalois.BEnd.StepAt k P b κ (AutomorphyLiftingStatement.gen ρ₂))
    (j : CharactersWithLocalConditions.Qb →+* AutomorphyLiftingStatement.Ql p) (hj : DworkFamily.St.Ind j P) :
    UnrQuot (localGaloisSubgroup j k P) (TwistedExteriorPower κ i (pullbackToLocalGalois j (AutomorphyLiftingStatement.gen ρ₁))) ≤
      UnrQuot (localGaloisSubgroup j k P) (TwistedExteriorPower κ i (pullbackToLocalGalois j (AutomorphyLiftingStatement.gen ρ₂))) := by
  classical
  obtain ⟨-, h, E, R, ρ, I, hCR, hS1, hS2, x₁, x₂, hp1, hp2, 𝔭, hmin, h𝔭1, h𝔭2⟩ := hC
  set H := localGaloisSubgroup j k P with hH
  set U₁ := pullbackToLocalGalois j (AutomorphyLiftingStatement.gen ρ₁) with hU₁
  set U₂ := pullbackToLocalGalois j (AutomorphyLiftingStatement.gen ρ₂) with hU₂
  set c := κ * i * (2 * b + 1 - i) / 2 with hc
  set m := Fintype.card {I : Finset (Fin (2 * b + 1)) // I.card = i} with hm
  haveI fdE : FiniteDimensional ℚ_[p] E := hCR.fd
  have hArt := ((hK p (2 * b + 1) k P h E hAt hCR.fd hCR.large).2 R ρ I hCR).2
  have hCr1 : IsCrystallineRep H U₁ := hS1.2.2 j hj
  have hCr2 : IsCrystallineRep H U₂ := hS2.2.2 j hj
  obtain ⟨-, hyp327, -, -⟩ := hWD p b κ i H U₁ hκ hi0 hiN hCr1 (hs1 j hj)
  obtain ⟨hW2c, -, -, -⟩ := hWD p b κ i H U₂ hκ hi0 hiN hCr2 (hs2 j hj)
  have hHodgeTateWeightsLeOne : ∀ γ M, HasHodgeTateWeightMultiset H (TwistedExteriorPower κ i U₁) γ M → ∀ x ∈ M, x ≤ 0 := fun γ M hM x hx => by
    obtain ⟨M', hM', hle, -⟩ := hyp327 γ
    rw [ht_uniq hM hM'] at hx
    exact hle x hx
  set r := m - UnrQuot H (TwistedExteriorPower κ i U₁) with hr
  have hrU : r + UnrQuot H (TwistedExteriorPower κ i U₁) = m := Nat.sub_add_cancel (unr_le _ _)
  let eO : Γ p → LocalLiftingRing.OE E := fun γ => ⟨_, eps_mem E γ c⟩
  let eE : Γ p → E := fun γ => ⟨_, (LocalLiftingRing.mem_coefficientRing_iff.1 (eps_mem E γ c)).1⟩
  have heE0 : ∀ γ, eE γ ≠ 0 := fun γ h0 => by
    have := congrArg (fun e : E => (e : PadicAlgClosure p)) h0
    exact pow_ne_zero c (Units.ne_zero (localCyclotomicCharacter γ)) this
  let D := R.R ⧸ I
  let ρD : AutomorphyLiftingStatement.Rep (2 * b + 1) D := LocalLiftingRing.push (Ideal.Quotient.mk I) ρ
  obtain ⟨E', hEE', hE'⟩ := pt_fin R (x₁.comp (Ideal.Quotient.mkₐ (LocalLiftingRing.OE E) I))
  obtain ⟨fdE', hy⟩ := @hE' fdE
  have hx1 : ∀ d, x₁ d ∈ E' := fun d => by
    obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective d
    exact hy r'
  let Δ : (Fin (r + 1) → Γ p) → (Fin (r + 1) → Fin m) → (Fin (r + 1) → Fin m) → D := fun g row col =>
    (Matrix.of fun a t => (algebraMap (LocalLiftingRing.OE E) D (eO (g t)) •
      ArtinGalois.AutomorphyLiftingGlobalData.lam i (ρD (DworkFamily.St.res j (g t))).val - 1) (row a) (col t)).det
  have hvan : ∀ g row col, (∀ t, g t ∈ H ∧ PadicHodge.Deg (g t) 0 0) → x₂ (Δ g row col) = 0 := by
    intro g row col hg
    obtain ⟨s, hs, hsΔ⟩ := krull E' hEE' D x₁ hx1 (Δ g row col) (by
      intro A _ _ _ _ f π hf hπ
      let UA : Γ p → GL (Fin (2 * b + 1)) A := fun γ => LocalLiftingRing.push f ρD (DworkFamily.St.res j γ)
      have hUA : IsCrystallineOverFiniteAlgebra E A H UA := hArt A f hf j hj
      have hWAu : ∀ γ, IsUnit (eE γ • ArtinGalois.AutomorphyLiftingGlobalData.lam i (UA γ).val) := fun γ => by
        rw [← algebraMap_smul A (eE γ)]
        exact smul_isUnit _ ((isUnit_iff_ne_zero.2 (heE0 γ)).map (algebraMap E A)) _ (lam_isUnit i (UA γ))
      let WA : Γ p → GL (Fin m) A := fun γ => (hWAu γ).unit
      have hWAv : ∀ γ, (WA γ).val = eE γ • ArtinGalois.AutomorphyLiftingGlobalData.lam i (UA γ).val := fun γ => IsUnit.unit_spec _
      have hWA : IsCrystallineOverFiniteAlgebra E A H WA := hCA p (2 * b + 1) i c E A H UA eE WA fdE hUA (fun _ => rfl) (fun γ _ => hWAv γ)
      let fib : LocalGaloisMatrixFunction p m := fun γ => Matrix.GeneralLinearGroup.map (π : A →+* PadicAlgClosure p) (WA γ)
      have exists_place_above₆ : ∀ γ ∈ H, fib γ = TwistedExteriorPower κ i U₁ γ := fun γ hγ => by
        apply Units.ext
        rw [Wi_val_eq_smul_lam]
        change (π : A →+* PadicAlgClosure p).mapMatrix (WA γ).val = _
        rw [hWAv]
        have e1 : (π : A →+* PadicAlgClosure p).mapMatrix (eE γ • ArtinGalois.AutomorphyLiftingGlobalData.lam i (UA γ).val) =
            (eE γ : PadicAlgClosure p) • ArtinGalois.AutomorphyLiftingGlobalData.lam i ((π : A →+* PadicAlgClosure p).mapMatrix (UA γ).val) := by
          rw [lam_map]
          ext a b'
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, AlgHom.coe_toRingHom, map_smul]
          rfl
        rw [e1]
        congr 2
        have hpt := hp1 (DworkFamily.St.res j γ) hγ
        ext a b'
        have := congrArg (fun u : GL (Fin (2 * b + 1)) (PadicAlgClosure p) => u.val a b') hpt
        simp only [LocalLiftingRing.push, RingHom.mapMatrix_apply, Matrix.map_apply] at this ⊢
        change π (f ((Ideal.Quotient.mk I) ((ρ (DworkFamily.St.res j γ)).val a b'))) = _
        rw [hπ]
        exact this
      have hHTfib : ∀ γ M, HasHodgeTateWeightMultiset H fib γ M → ∀ x ∈ M, x ≤ 0 := fun γ M hM =>
        hHodgeTateWeightsLeOne γ M ((ht_congr H fib (TwistedExteriorPower κ i U₁) exists_place_above₆ γ M).1 hM)
      have hrfib : r + UnrQuot H fib = m := by rw [unr_congr H fib _ exists_place_above₆]; exact hrU
      have hdet := hAU p m r E A π H WA fdE hWA hHTfib hrfib g row col hg
      rw [← hdet]
      simp only [Δ]
      rw [RingHom.map_det]
      congr 1
      ext a t
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
      rw [hWAv]
      have e2 : f.mapMatrix (algebraMap (LocalLiftingRing.OE E) D (eO (g t)) • ArtinGalois.AutomorphyLiftingGlobalData.lam i (ρD (DworkFamily.St.res j (g t))).val - 1) =
          eE (g t) • ArtinGalois.AutomorphyLiftingGlobalData.lam i (UA (g t)).val - 1 := by
        rw [map_smul_sub, ← lam_map, hf, algebraMap_smul]
        rfl
      exact congrFun (congrFun e2 (row a)) (col t))
    have hprime : 𝔭.IsPrime := hmin.1.1
    have h1 : (1 : AutomorphyLiftingStatement.Ql p) ⊗ₜ[LocalLiftingRing.OE E] s * ((1 : AutomorphyLiftingStatement.Ql p) ⊗ₜ[LocalLiftingRing.OE E] Δ g row col) ∈ 𝔭 := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hsΔ, TensorProduct.tmul_zero]
      exact 𝔭.zero_mem
    have hs𝔭 : (1 : AutomorphyLiftingStatement.Ql p) ⊗ₜ[LocalLiftingRing.OE E] s ∉ 𝔭 := fun h0 => hs (by
      have := h𝔭1 h0
      rw [RingHom.mem_ker] at this
      simpa [LocalLiftingRing.bar] using this)
    have hΔ := h𝔭2 ((hprime.mem_or_mem h1).resolve_left hs𝔭)
    rw [RingHom.mem_ker] at hΔ
    simpa [LocalLiftingRing.bar] using hΔ
  have hmin2 : ∀ (g : Fin (r + 1) → Γ p) (row col : Fin (r + 1) → Fin m), (∀ t, g t ∈ H ∧ PadicHodge.Deg (g t) 0 0) →
      (Matrix.of fun a t => ((TwistedExteriorPower κ i U₂ (g t)).val - 1) (row a) (col t)).det = 0 := by
    intro g row col hg
    have key : (x₂ : D →+* AutomorphyLiftingStatement.Ql p) (Δ g row col) = 0 := hvan g row col hg
    rw [← key]
    simp only [Δ]
    rw [RingHom.map_det]
    congr 1
    ext a t
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [Wi_val_eq_smul_lam]
    have hpt := hp2 (DworkFamily.St.res j (g t)) (hg t).1
    have e2 : (x₂ : D →+* AutomorphyLiftingStatement.Ql p).mapMatrix
        (algebraMap (LocalLiftingRing.OE E) D (eO (g t)) • ArtinGalois.AutomorphyLiftingGlobalData.lam i (ρD (DworkFamily.St.res j (g t))).val - 1) =
        ((localCyclotomicCharacter (g t) : PadicAlgClosure p) ^ c) • ArtinGalois.AutomorphyLiftingGlobalData.lam i (U₂ (g t)).val - 1 := by
      rw [map_smul_sub, ← lam_map]
      congr 2
      · exact x₂.commutes _
      · congr 1
        ext a' b'
        have := congrArg (fun u : GL (Fin (2 * b + 1)) (PadicAlgClosure p) => u.val a' b') hpt
        simp only [LocalLiftingRing.push, RingHom.mapMatrix_apply, Matrix.map_apply] at this ⊢
        exact this
    exact (congrFun (congrFun e2 (row a)) (col t)).symm
  have hlow := unr_lower H (TwistedExteriorPower κ i U₂) r hW2c.1.2.1 hmin2
  have : m - r = UnrQuot H (TwistedExteriorPower κ i U₁) := by omega
  rw [← this]
  exact hlow

theorem unramifiedOnComponentOfKisin_holds : ArtinGalois.AutomorphyLiftingGlobalData.UnramifiedOnComponentOfKisin := by
  intro hK hWD hCA hAU p b κ i _ k P ρ₁ ρ₂ hAt hκ hi0 hiN hC hst j hj
  obtain ⟨-, h, E, R, ρ, I, hCR, hS1, hS2, -⟩ := id hC
  have hst2 := stepAt_of_deRham k P h ρ₁ ρ₂ hS1 hS2 hst
  exact le_antisymm (one_side hK hWD hCA hAU k P ρ₁ ρ₂ hAt hκ hi0 hiN hC hst hst2 j hj)
    (one_side hK hWD hCA hAU k P ρ₂ ρ₁ hAt hκ hi0 hiN (connect_symm k P ρ₁ ρ₂ hC) hst2 hst j hj)

end ArtinGaloisProofs.UnramifiedQuotientOnComponent

theorem ArtinGalois.AutomorphyLiftingGlobalData.unramifiedOnComponentOfKisin_holds : ArtinGalois.AutomorphyLiftingGlobalData.UnramifiedOnComponentOfKisin := ArtinGaloisProofs.UnramifiedQuotientOnComponent.unramifiedOnComponentOfKisin_holds
