import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.InducedFamilyMackeyFormula
set_option linter.unusedSectionVars false
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem smulComm : SMulCommClass Gal(K/F) (𝓞 F) (𝓞 K) where
  smul_comm σ r x := by
    apply RingOfIntegers.coe_injective
    change σ ((r • x : 𝓞 K) : K) = ((r • (σ • x) : 𝓞 K) : K)
    simp only [Algebra.smul_def, map_mul]
    rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K, IsScalarTower.algebraMap_apply (𝓞 F) F K, AlgEquiv.commutes]
    rfl

def act (σ : Gal(K/F)) (w : Pl K) : Pl K where
  asIdeal := σ • w.asIdeal
  isPrime := Ideal.IsPrime.smul σ
  ne_bot := by
    intro h
    apply w.ne_bot
    have := congrArg (fun I : Ideal (𝓞 K) => σ⁻¹ • I) h
    simpa using this

theorem act_asIdeal (σ : Gal(K/F)) (w : Pl K) : (act σ w).asIdeal = σ • w.asIdeal := rfl

theorem act_eq_iff (σ : Gal(K/F)) (w w' : Pl K) : w'.asIdeal = σ • w.asIdeal ↔ w' = act σ w := by
  rw [HeightOneSpectrum.ext_iff, act_asIdeal]

theorem act_mul (σ τ : Gal(K/F)) (w : Pl K) : act (σ * τ) w = act σ (act τ w) := by
  ext1; simp only [act_asIdeal, mul_smul]

theorem act_one (w : Pl K) : act (1 : Gal(K/F)) w = w := by
  ext1; simp only [act_asIdeal, one_smul]

theorem act_inv_act (σ : Gal(K/F)) (w : Pl K) : act σ⁻¹ (act σ w) = w := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem act_act_inv (σ : Gal(K/F)) (w : Pl K) : act σ (act σ⁻¹ w) = w := by
  rw [← act_mul, mul_inv_cancel, act_one]

theorem act_inj (σ : Gal(K/F)) : Function.Injective (act σ) := fun w w' h => by
  rw [← act_inv_act σ w, h, act_inv_act]

theorem act_tendsto (σ : Gal(K/F)) : Tendsto (act σ) cofinite cofinite := (act_inj σ).tendsto_cofinite

theorem under_act (σ : Gal(K/F)) (w : Pl K) : (act σ w).under (𝓞 F) = w.under (𝓞 F) := by
  have := smulComm (F := F) (K := K)
  ext1
  exact Ideal.under_smul (𝓞 F) w.asIdeal σ

theorem deg_act (σ : Gal(K/F)) (w : Pl K) :
    (act σ w).asIdeal.inertiaDeg (𝓞 F) = w.asIdeal.inertiaDeg (𝓞 F) := by
  have := smulComm (F := F) (K := K)
  exact Ideal.inertiaDeg_smul (𝓞 F) w.asIdeal σ

theorem ram_act (σ : Gal(K/F)) (w : Pl K) :
    (act σ w).asIdeal.ramificationIdx (𝓞 F) = w.asIdeal.ramificationIdx (𝓞 F) := by
  have := smulComm (F := F) (K := K)
  exact Ideal.ramificationIdx_smul (𝓞 F) w.asIdeal σ

theorem conj_iff (σ : Gal(K/F)) (b b' : Fam K) : IsGaloisConjugate σ b b' ↔ ∀ᶠ w in cofinite, b (act σ w) = b' w := by
  unfold IsGaloisConjugate
  constructor
  · intro h
    filter_upwards [h] with w hw
    exact hw _ rfl
  · intro h
    filter_upwards [h] with w hw w' hw'
    rw [(act_eq_iff σ w w').1 hw']
    exact hw

theorem c_ex (σ : Gal(K/F)) (b : Fam K) : ∃ b', IsGaloisConjugate σ b b' :=
  ⟨fun w => b (act σ w), (conj_iff σ b _).2 (Eventually.of_forall fun _ => rfl)⟩

theorem c_one (b b' : Fam K) : IsGaloisConjugate (1 : Gal(K/F)) b b' ↔ Iso b b' := by
  rw [conj_iff]; simp only [act_one]; rfl

theorem c_uniq (σ : Gal(K/F)) (b b' b'' : Fam K) (h : IsGaloisConjugate σ b b') : IsGaloisConjugate σ b b'' ↔ Iso b' b'' := by
  rw [conj_iff] at h ⊢
  constructor
  · intro h2
    filter_upwards [h, h2] with w h1 h2
    exact h1.symm.trans h2
  · intro h3
    filter_upwards [h, h3] with w h1 h3
    exact h1.trans h3

theorem isGaloisConjugate_of_iso_left (σ : Gal(K/F)) (b d b' : Fam K) (hi : Iso b d) (h : IsGaloisConjugate σ b b') : IsGaloisConjugate σ d b' := by
  rw [conj_iff] at h ⊢
  filter_upwards [h, (act_tendsto σ).eventually hi] with w h1 h2
  exact h2.symm.trans h1

theorem c_mul (σ τ : Gal(K/F)) (b b' b'' : Fam K) (h1 : IsGaloisConjugate σ b b') (h2 : IsGaloisConjugate τ b' b'') :
    IsGaloisConjugate (σ * τ) b b'' := by
  rw [conj_iff] at h1 h2 ⊢
  filter_upwards [h2, (act_tendsto τ).eventually h1] with w e2 e1
  rw [act_mul, e1, e2]

theorem c_inv (σ : Gal(K/F)) (b b' : Fam K) (h : IsGaloisConjugate σ b b') : IsGaloisConjugate σ⁻¹ b' b := by
  rw [conj_iff] at h ⊢
  filter_upwards [(act_tendsto σ⁻¹).eventually h] with w e
  rw [act_act_inv] at e
  exact e.symm

theorem c_add (σ : Gal(K/F)) (b b' d d' : Fam K) (h1 : IsGaloisConjugate σ b b') (h2 : IsGaloisConjugate σ d d') :
    IsGaloisConjugate σ (b + d) (b' + d') := by
  rw [conj_iff] at h1 h2 ⊢
  filter_upwards [h1, h2] with w e1 e2
  simp only [Pi.add_apply, e1, e2]

theorem c_zero (σ : Gal(K/F)) : IsGaloisConjugate σ (0 : Fam K) 0 :=
  (conj_iff σ _ _).2 (Eventually.of_forall fun _ => rfl)

theorem c_tens (σ : Gal(K/F)) (b b' d d' : Fam K) (h1 : IsGaloisConjugate σ b b') (h2 : IsGaloisConjugate σ d d') :
    IsGaloisConjugate σ (tensorSatake b d) (tensorSatake b' d') := by
  rw [conj_iff] at h1 h2 ⊢
  filter_upwards [h1, h2] with w e1 e2
  simp only [tensorSatake, e1, e2]

theorem isGaloisConjugate_baseChange_self (σ : Gal(K/F)) (a : Fam F) : IsGaloisConjugate σ (bc K a) (bc K a) := by
  rw [conj_iff]
  refine Eventually.of_forall fun w => ?_
  simp only [bc, under_act, deg_act]

theorem c_rank (σ : Gal(K/F)) (b b' : Fam K) (n : ℕ) (h : IsGaloisConjugate σ b b') (hr : Rank b n) : Rank b' n := by
  rw [conj_iff] at h
  unfold Rank at hr ⊢
  filter_upwards [h, (act_tendsto σ).eventually hr] with w e1 e2
  rw [← e1, e2]

end TransferCuspidality.InducedFamilyMackeyFormula
