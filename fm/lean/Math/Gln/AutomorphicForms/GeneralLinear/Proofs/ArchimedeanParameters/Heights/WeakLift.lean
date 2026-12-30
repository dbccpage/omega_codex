import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Heights.BelowOneHalf
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Extensions.CompletionMap

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterHeights
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters

theorem unif_ex {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have e := v.valuedAdicCompletion_eq_valuation' π
  have hne : (π : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero, hπ] at e; exact WithZero.exp_ne_zero e.symm
  exact ⟨Units.mk0 _ hne, by rw [Unif, Units.val_mk0, e, hπ]⟩

theorem multiset_eq_of_card_eq_of_esymm_eq₂ (a b : Multiset ℂ) (hc : Multiset.card a = Multiset.card b)
    (he : ∀ i ≤ Multiset.card a, a.esymm i = b.esymm i) : a = b := by
  have h : (a.map fun t => X - C t).prod = (b.map fun t => X - C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ← hc]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [he j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  have := congrArg Polynomial.roots h
  rwa [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this

theorem q_pos {k : Type} [Field k] [NumberField k] (v : Pl k) : 0 < q v := by
  have := HeightOneSpectrum.one_lt_absNorm v
  simp only [q]; exact_mod_cast (by omega : 0 < Ideal.absNorm v.asIdeal)

theorem sat_uniq {F : Type} [Field F] [NumberField F] (f : Form F) (v : Pl F)
    {a b : Multiset ℂ} (ha : Sat v f.φ a) (hb : Sat v f.φ b) : a = b := by
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  obtain ⟨g, hg⟩ : ∃ g, f.φ g ≠ 0 := by
    by_contra h
    push Not at h
    exact f.cusp.ne (funext h)
  refine multiset_eq_of_card_eq_of_esymm_eq₂ a b (ha.1.trans hb.1.symm) fun i hi => ?_
  have h1 := ha.2.2 ϖ hϖ i (ha.1 ▸ hi) g
  have h2 := hb.2.2 ϖ hϖ i (ha.1 ▸ hi) g
  rw [h1] at h2
  have hs : ((√(q v) : ℝ) : ℂ) ^ (i * (f.n - i)) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 (q_pos v)).ne')
  exact mul_left_cancel₀ hs (mul_right_cancel₀ hg h2)

theorem par_of {k : Type} [Field k] [NumberField k] (f : Form k) (h : Eigen f) : ∃ S a, Par f S a := by
  have hf : {v | ¬ ∃ a, Sat v f.φ a}.Finite := h
  refine ⟨hf.toFinset, fun v => if hv : ∃ a, Sat v f.φ a then hv.choose else 0, fun v hv => ?_⟩
  have hv' : ∃ a, Sat v f.φ a := by
    by_contra hn
    exact hv (hf.mem_toFinset.2 hn)
  simp only [hv', dif_pos]
  exact hv'.choose_spec

theorem fourier_coeff_zero_function {k : Type} [Field k] [NumberField k] {n : ℕ} [AdeleTopologyProperties k] (c : k) (j : ℕ) : coF c (0 : G k n → ℂ) j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext g
    simp [coF, ih, step, avg]

section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

def Lift (f : Form F) (D : RealIsobaricSum K) : Prop :=
  ∀ᶠ w in cofinite, ∃ a, Sat (w.under (𝓞 F)) f.φ a ∧ D.HasIsobaricSatakeParameters w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))

theorem lift_same (f g : Form F) (D : RealIsobaricSum K) (h : Same f g) (hD : Lift f D) : Lift g D := by
  have h' := (GeneralLinearForms.Proofs₂.AdelicExtensionEmbedding.under_tendsto (k := F) (k' := K)).eventually h
  filter_upwards [hD, h'] with w ⟨a, h1, h2⟩ ⟨b, h3, h4⟩
  rw [sat_uniq f _ h1 h3] at h2
  exact ⟨b, h4, h2⟩

theorem lift_ex (hL : PrimeBaseChange) (hcS : WhittakerExponentBound.St_cS) [IsTotallyReal F] [IsGalois F K] (h2 : Module.finrank F K = 2) (f : Form F) (h : Eigen f) :
    ∃ D : RealIsobaricSum K, Lift f D := by
  obtain ⟨S0, a, hP⟩ := par_of f h
  obtain ⟨M, N, V, T, V', T', fd, fd', -, -, -, -, -, hB, -, hO, hN, h6, h6', hS, hS'⟩ := hcS F K 2 S0 ∅ Nat.prime_two
  have hP' : Par f (V ∪ T) a := fun v hv => hP v fun hv' => hv (hB hv')
  obtain ⟨Y, hY⟩ := hL F K N (V ∪ T) (V' ∪ T') (fun _ h1 _ => h1 F (Or.inl inferInstance)) (h2 ▸ Nat.prime_two) hN h6 h6' hS hS' f a hP'
  refine ⟨Y, ?_⟩
  filter_upwards [(V' ∪ T').finite_toSet.compl_mem_cofinite] with w hw
  have hw' : w ∉ V' ∪ T' := hw
  exact ⟨_, hP' _ fun hh => hw' ((hO w).2 hh), hY w hw'⟩
end

section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (μ : Measure ℝ)

theorem exists_local_parameter_of_eigen (hcs : St_cs) (hmod : ArchimedeanModels.PrincipalSeriesModelExists) (hμ : IsSelfDualMeasure μ) (f : Form F) (h : Eigen f) : ∃ L, IsArchimedeanParameterList μ A f L := by
  obtain ⟨S0, a, hP⟩ := par_of f h
  obtain ⟨M, 𝒰, -, hC, hne, -⟩ := hcs F f S0 a hP
  obtain ⟨L, hL, -⟩ := hmod F ℝ μ _ A 1 f M 𝒰 hμ (Or.inl rfl) hC hne
  exact ⟨L, hL⟩

theorem vec (hcs : St_cs) (hmod : ArchimedeanModels.PrincipalSeriesModelExists) (hnz : ArchimedeanParameters.St_nz) (hμ : IsSelfDualMeasure μ)
    (hj : ∀ (n : ℕ) (τ : F →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ), (jA A τ : GL (Fin n) ℝ →* G F n) = infinitePlaceEmbedding _ e)
    (f : Form F) (S : Finset (Pl F)) (a : Sys F) (hP : Par f S a) : ∃ g : Form F, Par g S a ∧ ∀ τ, ∃ l, HasInfinitesimalCharacter τ g.φ l := by
  obtain ⟨M, 𝒰, -, hC, hne, hsat⟩ := hcs F f S a hP
  obtain ⟨L, hL, κ, ⟨y, hy, hκ⟩, hm⟩ := hmod F ℝ μ _ A 1 f M 𝒰 hμ (Or.inl rfl) hC hne
  choose φ hφ hφ1 using fun τ => hnz ℝ μ hμ f.n (1 : ℝ) (L τ) one_ne_zero (hL.1 τ)
  obtain ⟨v, hv, -, hsm, he⟩ := hm φ hφ
  have he1 := he y 1 hy
  have hv0 : v ≠ 0 := by
    rintro rfl
    have h0 : co (((1 : ℤ) : F)) 0 (((0 : AdelicBoundedContinuous F f.n)) : G F f.n → ℂ) = 0 := fourier_coeff_zero_function _ _
    rw [h0] at he1
    simp only [map_one, Int.cast_one, Pi.zero_apply] at he1
    exact (mul_ne_zero hκ (Finset.prod_ne_zero_iff.2 fun τ _ => hφ1 τ)) he1.symm
  have hcl : InCuspidalClass f v := ((hC.2 v hv).1).resolve_left hv0
  obtain ⟨hcu, -, -⟩ := id hcl
  refine ⟨⟨f.n, f.pos, v, hcu⟩, fun u hu => hsat v hv u hu, fun τ => ⟨(L τ : Multiset CharacterEntry).map (rA ℝ), fun e => ?_, fun e _ _ =>
    (no_iso (InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal (InfinitePlace.mk τ))) e).elim⟩⟩
  rw [← hj f.n τ e]
  exact ((hL.2 v hcl τ).2 hsm).1
end

end GeneralLinearForms.Proofs₂.ParameterHeights
