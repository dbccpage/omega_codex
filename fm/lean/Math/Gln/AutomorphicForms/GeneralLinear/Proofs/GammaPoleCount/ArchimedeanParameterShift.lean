import Gln.AutomorphicForms.GeneralLinear.GammaPoleCount.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanParameterShift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.GammaPoleCount

theorem eig {k : Type} [Field k] [NumberField k] {f : Form k} {S : Finset (Pl k)} {a : Sys k} (h : Par f S a) : Eigen f := by
  have : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
  exact this.mono fun v hv => ⟨a v, h v hv⟩

theorem syP {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Form k → (k →+* ℂ) → Multiset (ℤ × ℂ)} (h : ArchimedeanParameterAssignment P) (f : Form k) (τ : k →+* ℂ) (hf : Eigen f) : IsSignSymmetricList (P f τ) := by
  have := (h.re f τ hf).2.2.1
  rwa [ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal τ)] at this

theorem norm_residueCardPow_imaginary {k : Type} [Field k] [NumberField k] (v : Pl k) (hq : 2 ≤ q v) (y : ℝ) : ‖qs v (y * I)‖ = 1 := by
  unfold qs
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp

theorem twist (hq : NumberFieldPlaces.St_q1) (htw : NormTwist.St_twInf) (huR : ConverseTheoremPreliminaries.SymmetricRealParameterUniqueness) {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {P : Form F → (F →+* ℂ) → Multiset (ℤ × ℂ)} (h : ArchimedeanParameterAssignment P)
    (θ : Form F) (S : Finset (Pl F)) (a : Sys F) (ha : Par θ S a) (h1 : ∀ v ∉ S, ∀ z ∈ a v, ‖z‖ = 1) (y : ℝ) :
    ∃ Θ : Form F, Θ.n = θ.n ∧ Θ.IsTemperedAtAlmostAllPlaces ∧ ∀ τ, P Θ τ = (P θ τ).map fun x => (x.1, x.2 + y * I) := by
  have ev : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
  obtain ⟨g, hg, hl⟩ := h.vec θ S a ha
  have hPg : P θ = P g := h.same θ g (ev.mono fun v hv => ⟨a v, ha v hv, hg v hv⟩)
  obtain ⟨Θ, hn, hΘ, hI⟩ := htw F g S a y hg
  have := (hq F).2.1
  obtain ⟨v₀, hv₀⟩ := Infinite.exists_notMem_finset S
  refine ⟨Θ, by rw [hn, ← (hg v₀ hv₀).1, (ha v₀ hv₀).1], ev.mono fun v hv => ⟨_, hΘ v hv, fun z hz => ?_⟩, fun τ => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_mul, h1 v hv w hw, norm_residueCardPow_imaginary v ((hq F).1 v), one_mul]
  · obtain ⟨l, hl⟩ := hl τ
    have e1 := (h.re g τ (eig hg)).2.2.2.2 l hl
    have e2 := (h.re Θ τ (eig hΘ)).2.2.2.2 _ (hI τ l hl)
    refine huR _ _ (syP h _ τ (eig hΘ)) ?_ ?_ ?_
    · have := syP h θ τ (eig ha)
      unfold IsSignSymmetricList at *
      conv_rhs => rw [← this]
      simp only [Multiset.map_map, Function.comp_def]
    · rw [← e2, e1, hPg]
      simp only [pR, Multiset.map_map, Function.comp_def, add_assoc]
    · intro x hx
      rcases Multiset.mem_add.1 hx with hx | hx
      · exact (h.re Θ τ (eig hΘ)).2.1 x hx
      · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hx
        simpa using (h.re θ τ (eig ha)).2.1 w hw

theorem main : NumberFieldPlaces.St_q1 → NormTwist.St_twInf → ConverseTheoremPreliminaries.SymmetricRealParameterUniqueness → GammaPoleCount.RealParameterRealisedByLowRankForm := by
  intro hq htw huR F K _ _ _ _ _ _ _ _ _ _ _ A A' μ' Φ π P T η κ E τ i y
  have h := E.pp.p0
  by_cases hi : i = 0
  · have hη := E.odd.1
    have := (hq F).2.1
    obtain ⟨v₀, hv₀⟩ := Infinite.exists_notMem_finset T
    have hn : η.n = 1 := by rw [← (hη v₀ hv₀).1]; simp [SatakeSystemBackground.ch]
    have hP : ∀ τ', P η τ' = {(0, 0)} := by
      intro τ'
      obtain ⟨x, hx⟩ := Multiset.card_eq_one.1 ((h.re η τ' (eig hη)).1.trans hn)
      have h1 := syP h η τ' (eig hη)
      have h2 := (h.re η τ' (eig hη)).2.2.2.2 _ (E.odd.2.1 τ')
      unfold IsSignSymmetricList at h1
      rw [hx] at h1 h2 ⊢
      simp only [pR, Multiset.map_singleton, Multiset.singleton_inj] at h1 h2 ⊢
      have h3 : x.1 = 0 := by have := congrArg Prod.fst h1; simp only at this; omega
      rw [h3] at h2
      exact Prod.ext h3 (by simpa using h2.symm)
    obtain ⟨Θ, h1, h2, h3⟩ := twist hq htw huR h η T _ hη (fun v hv z hz => by
      have : z = κ v := by simpa [SatakeSystemBackground.ch] using hz
      rcases E.ql v hv with e | e <;> simp [this, e.1]) y
    refine ⟨Θ, by omega, h2, fun τ' x hx => ?_, ?_⟩
    · rw [h3, hP] at hx
      simp at hx
      simp [hx]
    · rw [h3, hP]; simp [GammaPoleCount.orb, hi]
  · obtain ⟨θ, ht, hn, hP⟩ := E.th (fun _ => i.natAbs) fun _ => Int.natAbs_pos.2 hi
    have hf : {v : Pl F | ¬ ∃ a, Sat v θ.φ a ∧ ∀ z ∈ a, ‖z‖ = 1}.Finite := ht
    have hc : ∀ v ∉ hf.toFinset, ∃ a, Sat v θ.φ a ∧ ∀ z ∈ a, ‖z‖ = 1 := fun v hv => by
      by_contra hh
      exact hv (hf.mem_toFinset.2 hh)
    choose! a ha1 ha2 using hc
    obtain ⟨Θ, h1, h2, h3⟩ := twist hq htw huR h θ _ a ha1 ha2 y
    refine ⟨Θ, by omega, h2, fun τ' x hx => ?_, ?_⟩
    · rw [h3, hP] at hx
      simp at hx
      rcases hx with hx | hx <;> simp [hx]
    · rw [h3, hP]
      simp only [GammaPoleCount.orb, hi, if_false, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, zero_add]
      rcases Int.natAbs_eq i with e | e
      · rw [← e]
      · have e' : (i.natAbs : ℤ) = -i := by omega
        rw [e', neg_neg]
        exact Multiset.cons_swap _ _ 0

end GeneralLinearForms.Proofs₂.ArchimedeanParameterShift
