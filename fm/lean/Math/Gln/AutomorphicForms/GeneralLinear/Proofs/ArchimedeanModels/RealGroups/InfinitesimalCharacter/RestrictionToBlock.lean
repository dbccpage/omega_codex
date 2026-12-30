import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InfinitesimalCharacter.WhittakerDerivative

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InfinitesimalCharacterLowerRank
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {𝕜 : Type} [RCLike 𝕜] {l n : ℕ}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

def pr (ε : ℂ →+* ℂ) (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) (v : X) : (GL (Fin (1 + l)) 𝕜 → ℂ) × (GL (Fin l) 𝕜 → ℂ) :=
  (fun g => ε (TwistedWhittakerCoefficient R ℓ z v g), fun h => ε (TwistedWhittakerCoefficient (R.comp blockOneEmbedding) ℓ (z + 1 / 2) v h))

variable {ε : ℂ →+* ℂ} {R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)} {ℓ : X →ₗ[ℂ] ℂ} {z : ℂ}

theorem restrictionPair_smul_add (hε : IsSmoothInvolution 𝕜 ε) (a : ℂ) (v v' : X) : pr ε R ℓ z (ε a • v + v') = a • pr ε R ℓ z v + pr ε R ℓ z v' := by
  refine Prod.ext (funext fun g => ?_) (funext fun g => ?_)
  · simp [pr, whittakerFunction_smul_add, hε.inv]
  · simp [pr, whittakerFunction_smul_add, hε.inv]

theorem restrictionPair_zero : pr ε R ℓ z 0 = 0 := by
  refine Prod.ext (funext fun g => ?_) (funext fun g => ?_) <;> simp [pr, TwistedWhittakerCoefficient]

def BlockRestrictionPairs (hε : IsSmoothInvolution 𝕜 ε) (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) (𝒱 : Submodule ℂ X) :
    Submodule ℂ ((GL (Fin (1 + l)) 𝕜 → ℂ) × (GL (Fin l) 𝕜 → ℂ)) where
  carrier := {P | ∃ v ∈ 𝒱, P = pr ε R ℓ z v}
  add_mem' := by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨v', hv', rfl⟩
    exact ⟨ε 1 • v + v', 𝒱.add_mem (𝒱.smul_mem _ hv) hv', by rw [restrictionPair_smul_add hε, one_smul]⟩
  zero_mem' := ⟨0, 𝒱.zero_mem, restrictionPair_zero.symm⟩
  smul_mem' := by
    rintro c _ ⟨v, hv, rfl⟩
    exact ⟨ε c • v + 0, 𝒱.add_mem (𝒱.smul_mem _ hv) 𝒱.zero_mem, by rw [restrictionPair_smul_add hε, restrictionPair_zero, add_zero]⟩

theorem restrictionPair_mem_blockRestrictionPairs (hε : IsSmoothInvolution 𝕜 ε) {𝒱 : Submodule ℂ X} {v : X} (hv : v ∈ 𝒱) : pr ε R ℓ z v ∈ BlockRestrictionPairs hε R ℓ z 𝒱 := ⟨v, hv, rfl⟩

theorem lowerIndex_inj {a b : Fin l} : (ArchimedeanModels.lw b : Fin (1 + l)) = ArchimedeanModels.lw a ↔ b = a := by
  simp [ArchimedeanModels.lw, Fin.ext_iff]

theorem hy (hrp2 : FunctionalCoefficientsSmooth) (hrsL : LowerBlockRestrictionSmooth) (hε : IsSmoothInvolution 𝕜 ε) {𝒱 : Submodule ℂ X} {𝔑 : ℕ → X → ℝ → Prop} {x : CharacterEntry} (hR : SmoothVectorSpace R 𝒱 𝔑) (hP : IsParabolicEquivariantFunctional R 𝒱 𝔑 z x ℓ)
    (y : CharacterEntry) (hy : ∀ t : 𝕜ˣ, ε (ArchimedeanWhittaker.ch x t * mp t.val ((l : ℂ) / 2)) = ArchimedeanWhittaker.ch y t) : Hy (BlockRestrictionPairs hε R ℓ z 𝒱) y := by
  have A1 := (hrp2 𝕜 (1 + l) X R 𝒱 𝔑 ℓ z hR hP.ct).1
  obtain ⟨hR', hd⟩ := hrsL 𝕜 l X R 𝒱 𝔑 hR
  have A2 := (hrp2 𝕜 l X (R.comp blockOneEmbedding) 𝒱 𝔑 ℓ (z + 1 / 2) hR' hP.ct).1
  have hDD : ∀ v ∈ 𝒱, ∀ a b, DD ε R a b v ∈ 𝒱 := fun v hv a b => 𝒱.add_mem (𝒱.smul_mem _ (hR.fl v hv _)) (𝒱.smul_mem _ (hR.fl v hv _))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩; exact hε.sm _ _ (A1 v hv).1
  · rintro _ ⟨v, hv, rfl⟩; exact hε.sm _ _ (A2 v hv).1
  · rintro _ ⟨v, hv, rfl⟩ p
    refine ⟨ε (if p.1 = p.2.1 ∧ p.2.2 = false then z * dd 𝕜 else 0) • pr ε R ℓ z v + pr ε R ℓ z (vectorDerivative R p v),
      Submodule.add_mem _ (Submodule.smul_mem _ _ (restrictionPair_mem_blockRestrictionPairs hε hv)) (restrictionPair_mem_blockRestrictionPairs hε (hR.fl v hv p)), funext fun g => ?_⟩
    have : fld p (pr ε R ℓ z v).1 g = ε (fld p (TwistedWhittakerCoefficient R ℓ z v) g) := hε.lie _ _ _ _
    rw [this, (A1 v hv).2 p g, map_add, map_mul]
    simp only [pr, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rintro _ ⟨v, hv, rfl⟩ a b
    refine ⟨(if b = a then ε z + 1 / 2 else 0) • pr ε R ℓ z v + pr ε R ℓ z (DD ε R (ArchimedeanModels.lw a) (ArchimedeanModels.lw b) v),
      Submodule.add_mem _ (Submodule.smul_mem _ _ (restrictionPair_mem_blockRestrictionPairs hε hv)) (restrictionPair_mem_blockRestrictionPairs hε (hDD v hv _ _)), funext fun g => ?_, funext fun g => ?_⟩
    · have := dE_Wv_eq_add_ite hε R ℓ z v (A1 v hv).2 (ArchimedeanModels.lw a) (ArchimedeanModels.lw b) g
      simp only [pr, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [this]
      simp only [lowerIndex_inj]
      by_cases h : b = a
      · simp only [if_pos h]; ring
      · simp only [if_neg h]; ring
    · have := dE_Wv_eq_add_ite hε (R.comp blockOneEmbedding) ℓ (z + 1 / 2) v (A2 v hv).2 a b g
      have e : DD ε (R.comp blockOneEmbedding) a b v = DD ε R (ArchimedeanModels.lw a) (ArchimedeanModels.lw b) v := by
        unfold DD; rw [hd v hv, hd v hv]
      have e2 : ε (z + 1 / 2) = ε z + 1 / 2 := by
        rw [map_add]; congr 1
        have := hε.re (1 / 2); push_cast at this; exact this
      simp only [pr, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [this, e, e2]
      by_cases h : b = a
      · simp only [if_pos h]; ring
      · simp only [if_neg h]; ring
  · rintro _ ⟨v, hv, rfl⟩ h
    have e1 : ε (mp h.val.det (1 / 2)) = mp h.val.det (1 / 2) := by
      have := mp_real h.val.det (1 / 2)
      rw [show (((1 / 2 : ℝ) : ℝ) : ℂ) = 1 / 2 by push_cast; rfl] at this
      rw [this]; exact hε.re _
    show ε (TwistedWhittakerCoefficient (R.comp blockOneEmbedding) ℓ (z + 1 / 2) v h) = ε (TwistedWhittakerCoefficient R ℓ z v (bl 1 h)) * _
    rw [← e1, ← map_mul]
    congr 1
    simp only [TwistedWhittakerCoefficient, det_block₃, Units.val_one, Matrix.det_one, one_mul, mp_add]
    rw [mul_assoc]; rfl
  · rintro _ ⟨v, hv, rfl⟩ u g
    show ε _ = ε _
    congr 1
    rw [whittakerFunction_apply_mul]
    simp only [TwistedWhittakerCoefficient, det_hi, mp_one, mul_one, hP.hi _ (hR.tr v hv g)]
  · rintro _ ⟨v, hv, rfl⟩ t g
    show ε _ = _ * ε _
    rw [← hy, ← map_mul]
    congr 1
    rw [whittakerFunction_apply_mul, hP.tor _ (hR.tr v hv g)]
    simp only [TwistedWhittakerCoefficient]
    rw [show (dt t).val = t.val.det from rfl]
    ring

theorem fin (hrp2 : FunctionalCoefficientsSmooth) (hrsL : LowerBlockRestrictionSmooth) (hrow : CapelliFirstRowExpansion) (hcapR : CapelliOperatorRowDeterminant) (hchd : DetCharacterShiftsDiagonalOperators) (hε : IsSmoothInvolution 𝕜 ε) {𝒱 : Submodule ℂ X} {𝔑 : ℕ → X → ℝ → Prop} {x : CharacterEntry}
    (hR : SmoothVectorSpace R 𝒱 𝔑) (hP : IsParabolicEquivariantFunctional R 𝒱 𝔑 z x ℓ) (y : CharacterEntry) (hy' : ∀ t : 𝕜ˣ, ε (ArchimedeanWhittaker.ch x t * mp t.val ((l : ℂ) / 2)) = ArchimedeanWhittaker.ch y t) (p : Multiset ℂ)
    (hI : ∀ v ∈ 𝒱, InfAt (MonoidHom.id _) (fun g => ε (TwistedWhittakerCoefficient R ℓ z v g)) p) :
    ∃ p₁, p = (rA 𝕜 y - (l : ℂ) / 2) ::ₘ p₁ ∧ ∀ v ∈ 𝒱, InfAt (MonoidHom.id _) (fun h => ε (TwistedWhittakerCoefficient (R.comp blockOneEmbedding) ℓ (z + 1 / 2) v h)) p₁ := by
  obtain ⟨v0, hv0, hn⟩ := hP.ne
  obtain ⟨p₁, e, h⟩ := core hrow hcapR hchd (hy hrp2 hrsL hε hR hP y hy') p (hI v0 hv0).1
    (by rintro _ ⟨v, hv, rfl⟩ u g; exact (hI v hv).2.2 u g)
    ⟨_, restrictionPair_mem_blockRestrictionPairs hε hv0, by
      show ε _ ≠ 0
      rw [map_ne_zero]
      simpa [TwistedWhittakerCoefficient, mp_one] using hn⟩
  exact ⟨p₁, e, fun v hv => h _ (restrictionPair_mem_blockRestrictionPairs hε hv)⟩

end GeneralLinearForms.Proofs₂.InfinitesimalCharacterLowerRank
