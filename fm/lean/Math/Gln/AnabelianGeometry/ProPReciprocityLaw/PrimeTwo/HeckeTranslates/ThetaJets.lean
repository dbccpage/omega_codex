import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.MobiusTransform
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.ThetaCoordinates

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Hecke
open Filter Topology Matrix MvPowerSeries ProP.Family ProP.Comparison Two.Comparison
open ProP.Count (Mat)

variable {g : ℕ} {Ω Ω' : Mat g ℂ} {ι : ℂ ≃+* ℂ_[2]} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem SumsTo.congr {F G : ℂ → ℂ} {v : ℂ} (h : SumsTo ι F v) (e : ∀ᶠ z in 𝓝 0, F z = G z) : SumsTo ι G v :=
  ⟨h.1.congr e, by simpa only [HasTaylorSum, Filter.EventuallyEq.iteratedDeriv_eq _ e] using h.2⟩

namespace Jets

theorem analyticAt_coeff {σ : Type} [Fintype σ] [DecidableEq σ] {F : E × (σ → ℂ) → ℂ} {e : E}
    (h : AnalyticAt ℂ F (e, 0)) (d : σ →₀ ℕ) : AnalyticAt ℂ (fun e => coeff d (MumfordTateTateForms.tc fun u => F (e, u))) e := by
  obtain ⟨s, rfl⟩ := Multiset.toFinsupp.surjective d
  induction s using Multiset.induction generalizing F with
  | empty => simpa only [Multiset.toFinsupp_zero, MumfordTateTateForms.taylorCoeff_zero₄] using h.curry_left
  | cons k s ih =>
    have := ih (F := fun x => fderiv ℂ F x (0, Pi.single k 1))
      (((ContinuousLinearMap.apply ℂ ℂ ((0, Pi.single k 1) : E × (σ → ℂ))).analyticAt _).comp h.fderiv)
    refine (this.div_const (c := (s.toFinsupp k : ℂ) + 1)).congr ?_
    filter_upwards [h.eventually_analyticAt.curry_nhds] with x hx
    have eq : MumfordTateTateForms.partialDerivAt k (fun u => F (x, u)) =ᶠ[𝓝 0] fun u => fderiv ℂ F (x, u) (0, Pi.single k 1) :=
      hx.mono fun u hu =>
        congr($((hu.differentiableAt.hasFDerivAt.comp u (hasFDerivAt_prodMk_right x u)).fderiv) (Pi.single k 1))
    rw [← MumfordTateTateForms.taylorSeries_congr₂ eq, MumfordTateTateForms.coeff_taylorSeries_partialDeriv hx.self_of_nhds.curry_right, mul_div_cancel_left₀ _ (Nat.cast_add_one_ne_zero _),
      ← Multiset.singleton_add, Multiset.add_comm {k}, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]

theorem analyticAt_thetaJet {Ω : E → Mat g ℂ} {e : E} (h : IsPeriodMatrix (Ω e))
    (hΩ : ∀ i j, AnalyticAt ℂ (Ω · i j) e) (N m β d) :
    AnalyticAt ℂ (fun e => coeff d (thetaJet (Ω e) 1 N m β)) e := by
  simp only [thetaJet_one]
  exact analyticAt_coeff (F := fun x => thetaGerm (Ω x.1) N m β x.2)
    (analyticAt_thetaGerm (Ω := fun x : E × _ => Ω x.1) h (fun i j => (hΩ i j).fun_comp_of_eq analyticAt_fst rfl)
      analyticAt_snd ..) d

theorem hasTaylor_thetaJet (h : IsPeriodMatrix Ω) (T N m β) :
    HasTaylor (fun u => thetaGerm Ω N m β (T *ᵥ u)) (thetaJet Ω T N m β) :=
  hasTaylor ((hasTaylor_thetaGerm h N m β).comp (hasTaylor_mulVec T) (mulVec_zero T)).1

theorem coeff_zero_thetaJet_eq_null (T β) : coeff 0 (thetaJet Ω T 1 0 β) = null Ω β := by
  rw [thetaJet, MumfordTateTateForms.taylorCoeff_zero₄, mulVec_zero, thetaGerm_origin_zero]

theorem thetaJet_mul (h : IsPeriodMatrix Ω) (T R N m β) :
    thetaJet Ω (T * R) N m β = subst (act R X) (thetaJet Ω T N m β) :=
  (hasTaylor_thetaJet h ..).unique ((hasTaylor_thetaJet h T N m β).comp (hasTaylor_mulVec R) (mulVec_zero R))
    (by simp)

theorem sumsTo_thetaJet {ε : ℝ} (h : IsPeriodMatrix Ω) (t : Transport ι ε Ω Ω') {N : ℕ} (hN : Odd N) (R m β d) :
    SumsTo ι (fun z => coeff d (thetaJet (Ω + z • t.step) R N m β))
      (t.scalar * coeff d (thetaJet Ω' (t.deRham * R) N (t.label N *ᵥ m) β)) := by
  have e := Series.coeff_subst_eq_sum (K := ℂ) (constantCoeff_act_eq_zero R constantCoeff_X)
  simp only [thetaJet_mul t.isPeriodMatrix, e, Finset.mul_sum, ← mul_assoc]
  refine .congr (.sum _ fun c =>
    .mul ⟨(hasFPowerSeriesAt_thetaJet h t.step N m β c).analyticAt, t.jets N hN m β c⟩ (.const _)) ?_
  filter_upwards [Mobius.eventually_isPeriodMatrix_line h t.isSymm] with z hz
  rw [thetaJet_eq_subst hz R, e]

theorem thetaJet_nsmul {D : ℕ} (hD : D ≠ 0) (T m β) : thetaJet Ω T (D ^ 2) (D • m) β = thetaJet Ω T D m β := by
  unfold thetaJet thetaGerm
  congr! 4
  simp [field]

theorem thetaJet_add_nsmul (h : IsPeriodMatrix Ω) {N : ℕ} (hN : N ≠ 0) {m n : Fin (g + g) → ℤ}
    (hn : (N : ℤ) ∣ n ⬝ᵥ riemannForm ℤ g *ᵥ m) (T β) : thetaJet Ω T N (m + N • n) β = thetaJet Ω T N m β := by
  suffices thetaGerm Ω N m β = thetaGerm Ω N (m + N • n) β by simp only [thetaJet, this]
  obtain ⟨k, hk⟩ := hn
  have fixed : complexWeyl ((8 : ℂ) • fun i => (n i : ℂ)) (thetaGerm Ω 1 0 β) = thetaGerm Ω 1 0 β := by
    ext u
    rw [← (thetaGerm_mem h β).2.2 (2 • n) u, cocycle_riemannForm]
    exact congrArg (complexWeyl · _ u) (by ext; simp; ring)
  have eq m : thetaGerm Ω N m β = complexWeyl ((8 / N : ℂ) • fun i => (m i : ℂ)) (thetaGerm Ω 1 0 β) := by
    rw [thetaGerm_origin]
    exact congrArg (complexWeyl · _) (by ext; simp; ring)
  have pairing : (fun i => (n i : ℂ)) ⬝ᵥ riemannForm ℂ g *ᵥ (fun i => (m i : ℂ)) = N * k := by
    rw [← Motives.Subvarieties.riemannForm_map]
    simpa [dotProduct, mulVec] using congr(($hk : ℂ))
  rw [eq, eq]
  nth_rw 1 [← fixed]
  rw [complexWeyl_complexWeyl, mulVec_smul, dotProduct_smul, smul_dotProduct, pairing,
    Complex.exp_eq_one_iff.2 ⟨32 * k, by simp [field]; ring⟩]
  simp only [one_mul]
  exact congrArg (complexWeyl · _) (by ext; simp [field])

end Jets
end MainClauses.AnabelianReciprocity.ProP.Two.Hecke
