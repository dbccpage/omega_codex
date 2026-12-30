import Gln.AutomorphicForms.GeneralLinear.Proofs.HeckeCharacterExistence.ArchimedeanPart

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric Topology
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleClassCharacterExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.Hk GeneralLinearForms.Proofs₂.IsobaricHeckeCharacter

theorem main : TwistsAndConjugates.UniformiserAndDetCompatibility → IsobaricUniqueness.St_ord → St_cmp → ExistsFormOfUnramifiedCharacter := by
  intro hp hord hcmp k _ _ μ m t hμ hγ
  obtain ⟨ord, hmul, hfin, hopen, hint, hKO, hunif⟩ := hord k
  choose z hzc hzm hz0 hzk hzj using hcmp k
  set ar : (Ad k)ˣ → ℂ := arr z m t with har
  have harc : Continuous ar := continuous_arr hzc hz0
  have harm : ∀ x y, ar (x * y) = ar x * ar y := archimedeanPart_mul hzm hz0
  have harn : ∀ x, ‖ar x‖ = 1 := norm_arr_eq_one hz0
  have hark : ∀ (γ : k) (x : (Ad k)ˣ), (x : Ad k) = algebraMap k (Ad k) γ → ar x = ac m t γ :=
    fun γ x hx => arr_eq_ac_of_eq_embedding γ x (fun ι => hzk ι γ x hx)
  have harj : ∀ (v : Pl k) (h : GL (Fin 1) (v.adicCompletion k)),
      ar (Matrix.GeneralLinearGroup.det (finitePlaceEmbedding v h : G k 1)) = 1 :=
    fun v h => archimedeanPart_eq_one _ (fun ι => hzj ι v h)
  have hμ0 : ∀ v, μ v ≠ 0 := fun v h => by
    have := hμ v; rw [h, norm_zero] at this; exact zero_ne_one this
  have hcm : ∀ x y, chi μ ord ar 1 (x * y) = chi μ ord ar 1 x * chi μ ord ar 1 y :=
    chi_mul hμ0 hmul hfin harm
  have hcint : ∀ (γ : 𝓞 k) (x : (Ad k)ˣ), γ ≠ 0 → (x : Ad k) = algebraMap k (Ad k) γ →
      chi μ ord ar 1 x = 1 := by
    intro γ x hγ0 hx
    have hP : P μ ord x = ac m t (γ : k) := by
      rw [← hγ γ hγ0]; unfold P; congr 1; funext v; rw [hint γ x hγ0 hx v, zpow_natCast]
    have hA : ar x = ac m t (γ : k) := hark γ x hx
    have hr : ac m t (γ : k) ≠ 0 := by rw [← hA]; exact ar_ne harn x
    unfold chi
    rw [hP, hA, pow_one, div_self hr]
  have hcrat : ∀ (c : k) (x : (Ad k)ˣ), c ≠ 0 → (x : Ad k) = algebraMap k (Ad k) c →
      chi μ ord ar 1 x = 1 := by
    intro c x hc hx
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 k) c
    have hab' : (a : k) / (b : k) = c := hab
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_div] at hab; exact hc hab.symm
    have ha0' : (a : k) ≠ 0 := by exact_mod_cast ha0
    have hb0' : (b : k) ≠ 0 := by exact_mod_cast hb0
    let xa : (Ad k)ˣ := Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 (a : k) ha0')
    let xb : (Ad k)ˣ := Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 (b : k) hb0')
    have hxa : (xa : Ad k) = algebraMap k (Ad k) (a : k) := rfl
    have hxb : (xb : Ad k) = algebraMap k (Ad k) (b : k) := rfl
    have e : x * xb = xa := by
      apply Units.ext
      rw [Units.val_mul, hx, hxb, hxa, ← map_mul]
      congr 1
      rw [← hab']; field_simp
    have h1 := hcm x xb
    rw [e, hcint a xa ha0 hxa, hcint b xb hb0 hxb, mul_one] at h1
    exact h1.symm
  let φ : G k 1 → ℂ := fun g => chi μ ord ar 1 (Matrix.GeneralLinearGroup.det g)
  have hφm : ∀ g h, φ (g * h) = φ g * φ h := fun g h => by simp only [φ, map_mul, hcm]
  have hcusp : IsCuspForm φ := {
    cont := (chi_cont hμ0 hmul hfin hopen harc harn).comp Matrix.GeneralLinearGroup.continuous_det
    inv := fun γ g => by
      rw [hφm]
      have h1 : φ (Matrix.GeneralLinearGroup.map (algebraMap k (Ad k)) γ) = 1 := by
        simp only [φ, Matrix.GeneralLinearGroup.map_det]
        exact hcrat ((Matrix.GeneralLinearGroup.det γ : kˣ) : k) _ (Units.ne_zero _) (by simp)
      rw [h1, one_mul]
    cen := fun z => ⟨chi μ ord ar 1 z, fun g => by
      rw [hφm]; simp only [φ, GeneralLinearForms.Proofs₂.TwistsOfForms.det_partialScalar₄ le_rfl, pow_one]⟩
    bdd := ⟨1, fun g => (chi_norm hμ harn _).le⟩
    cusp := fun i hi hin => by omega
    ne := fun h => by
      have h1 : ‖φ 1‖ = 1 := chi_norm hμ harn _
      rw [congrFun h 1] at h1
      simp at h1 }
  have hKOinv : ∀ v, ∀ h ∈ KO v 1, ∀ g, φ (g * finitePlaceEmbedding v h) = φ g := by
    intro v h hh g
    rw [hφm]
    have h1 : φ (finitePlaceEmbedding v h) = 1 := by
      show chi μ ord ar 1 _ = 1
      unfold chi
      rw [P_one_of (hKO v h hh), harj v h, one_pow, div_one]
    rw [h1, mul_one]
  refine ⟨⟨1, one_pos, φ, hcusp⟩, fun v => ⟨Multiset.card_singleton _, hKOinv v, fun ϖ hϖ i hi g => ?_⟩⟩
  have h6 := (hp k 1 v).2.2.2.2.2 φ ϖ (hKOinv v) g
  interval_cases i
  · rw [h6.2]; simp [Multiset.esymm]
  · rw [h6.1, hφm]
    have hs : ∏ᶠ w, μ w ^ ord w (Matrix.GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 ϖ) : G k 1)) = μ v := by
      rw [finprod_eq_single _ v]
      · rw [hunif v ϖ hϖ v, if_pos rfl, zpow_one]
      · intro w hw; rw [hunif v ϖ hϖ w, if_neg hw, zpow_zero]
    have h1 : φ (finitePlaceEmbedding v (blockScalarDiagonal 1 ϖ)) = μ v := by
      show chi μ ord ar 1 _ = μ v
      unfold chi P
      rw [harj, one_pow, div_one, hs]
    rw [h1]
    simp [Multiset.esymm, Multiset.powersetCard_one, mul_comm]

end GeneralLinearForms.Proofs₂.IdeleClassCharacterExistence
