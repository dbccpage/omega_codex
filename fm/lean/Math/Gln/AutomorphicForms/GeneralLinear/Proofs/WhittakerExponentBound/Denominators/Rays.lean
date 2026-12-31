import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.GodementJacquetDenominator
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.IsobaricUniqueness
import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.IwahoriHeckeOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerDenominatorRays
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.WhittakerExponentBound

variable {k : Type} [Field k] [NumberField k]

theorem diff_prod (L : Form k → ℂ → ℂ) (hL : ∀ f, Differentiable ℂ (L f)) (x : Multiset (ℝ × Form k × Sys k)) :
    Differentiable ℂ fun s : ℂ => (x.map fun p => L p.2.1 (s - p.1)).prod := by
  induction x using Multiset.induction with
  | empty => simp
  | cons p x ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact ((hL p.2.1).comp (differentiable_id.sub_const _)).mul ih

theorem main : NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.FinitePlaceAdelicEmbedding → GodementJacquet.St_end → GodementJacquet.St_same → IwahoriForms.RayDependsOnClassOnly → WhittakerExponentBound.GodementJacquetDenominatorExists → WhittakerExponentBound.St_eFm → WhittakerRays.St_endR := by
  intro hq hlcF hlcF2 hglF hend hsame hrayS heGJ heFm k _ _ _ _ v Y a α hα hY hLead
  obtain ⟨hPS, ⟨μ, hμ⟩, _⟩ := hlcF k v
  have hLc := hlcF2 k v μ hμ
  obtain ⟨ι, hι, hGl⟩ := hglF k v
  obtain ⟨S, Φ, r, M, σ, Ψ, hΨ, hΦ0, hMG, hInv, hLev, hSat, hZ⟩ := @hLead μ hμ
  have hq2 := (hq k).1 v
  have hq0 : 0 < q v := by linarith
  have hqc : (q v : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hlog : Real.log (q v) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hlogc : (Real.log (q v) : ℂ) ≠ 0 := by exact_mod_cast hlog
  set s₀ : ℂ := Complex.log α / Real.log (q v) with hs₀
  have hqs : ∀ y : ℝ, qs v (s₀ - y) = α⁻¹ * ((q v ^ y : ℝ) : ℂ) := by
    intro y
    unfold qs
    rw [neg_sub, sub_eq_add_neg, Complex.cpow_add _ _ hqc, mul_comm, Complex.ofReal_cpow hq0.le]
    congr 1
    rw [Complex.cpow_def_of_ne_zero hqc, ← Complex.ofReal_log hq0.le, hs₀, mul_neg, mul_div_cancel₀ _ hlogc, Complex.exp_neg, Complex.exp_log hα]
  have h1 : α * qs v s₀ = 1 := by
    have := hqs 0
    rw [Complex.ofReal_zero, sub_zero, Real.rpow_zero, Complex.ofReal_one, mul_one] at this
    rw [this, mul_inv_cancel₀ hα]
  obtain ⟨𝒜, hFm, hInvariantApproximateIdentitiesExist⟩ := @heFm k _ _ _ _ v hPS μ hμ Y.rank a α S Φ r M σ s₀ Ψ hΨ hΦ0 hMG hInv hLev hSat hZ h1
  obtain ⟨L, hGJ, hzero⟩ := @heGJ k _ _ _ _ v μ hμ ι hι
  rw [← hι Y.rank] at hFm
  obtain ⟨x, S', hx1, hx2, hx3⟩ := @hend k _ _ _ _ (v.adicCompletion k) _ hPS _ _ μ (KO v) (TsF _) ι (pv v) {v} hLc hGl L hGJ Y.rank (insert v S) a s₀ 1 (fun _ => 1) 𝒜
    (by simp) (differentiable_const _) hFm hInvariantApproximateIdentitiesExist
  have hd := diff_prod L hGJ.1 x
  have hval : (x.map fun p => L p.2.1 (s₀ - p.1)).prod = 0 := by
    have han : AnalyticAt ℂ (fun s : ℂ => (1 : ℂ) * (x.map fun p => L p.2.1 (s - p.1)).prod) s₀ := ((differentiable_const _).mul hd).analyticAt s₀
    have hne : analyticOrderAt (fun s : ℂ => (1 : ℂ) * (x.map fun p => L p.2.1 (s - p.1)).prod) s₀ ≠ 0 := by
      intro h0; rw [h0] at hx3; simp at hx3
    have := han.analyticOrderAt_ne_zero.1 hne
    simpa using this
  obtain ⟨_, hmem, h0⟩ : ∃ z ∈ x.map (fun p => L p.2.1 (s₀ - p.1)), z = 0 := ⟨0, Multiset.prod_eq_zero_iff.1 hval, rfl⟩
  obtain ⟨p, hp, hLp⟩ := Multiset.mem_map.1 hmem
  rw [h0] at hLp
  have hEp : Eigen p.2.1 := by
    have : {u | ¬ ∃ c, Sat u p.2.1.φ c} ⊆ (S' : Set (Pl k)) := fun u hu => by
      by_contra h; exact hu ⟨_, hx1 p hp u h⟩
    exact S'.finite_toSet.subset this
  have hRp := hzero p.2.1 _ hEp hLp
  have hfin : {u | ¬ Y.HasIsobaricSatakeParameters u (a u)}.Finite := hY
  have hexb : ∀ u, ∃ b : Fin Y.r → Multiset ℂ, u ∉ hfin.toFinset → (∀ i, Sat u (Y.f i).φ (b i)) ∧ a u = ∑ i, (b i).map fun z : ℂ => z * (q u ^ (-Y.x i) : ℝ) := by
    intro u
    by_cases hu : Y.HasIsobaricSatakeParameters u (a u)
    · obtain ⟨b, hb⟩ := hu; exact ⟨b, fun _ => hb⟩
    · exact ⟨fun _ => 0, fun h => absurd (hfin.mem_toFinset.2 hu) h⟩
  choose b hb using hexb
  set x' : Multiset (ℝ × Form k × Sys k) := Finset.univ.val.map fun i : Fin Y.r => (-Y.x i, Y.f i, fun u => b u i) with hx'
  have hrel := hsame k x x' (S' ∪ hfin.toFinset) (fun p' hp' => by
      rcases Multiset.mem_add.1 hp' with h | h
      · exact fun u hu => hx1 p' h u fun h' => hu (Finset.mem_union_left _ h')
      · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 h
        exact fun u hu => (hb u fun h' => hu (Finset.mem_union_right _ h')).1 i)
    (by
      have : {u | ¬ ((x.bind fun p => (p.2.2 u).map (· * ((q u ^ p.1 : ℝ) : ℂ))) = x'.bind fun p => (p.2.2 u).map (· * ((q u ^ p.1 : ℝ) : ℂ)))} ⊆
          ((S' ∪ hfin.toFinset : Finset (Pl k)) : Set (Pl k)) := fun u hu => by
        by_contra h
        apply hu
        have h1 : u ∉ S' := fun h' => h (Finset.mem_coe.2 (Finset.mem_union_left _ h'))
        have h2 : u ∉ hfin.toFinset := fun h' => h (Finset.mem_coe.2 (Finset.mem_union_right _ h'))
        rw [← hx2 u h1, (hb u h2).2, hx', Multiset.bind_map]
        rfl
      exact (Finset.finite_toSet _).subset this)
  obtain ⟨p', hp', hpp, hsm⟩ := Multiset.exists_mem_of_rel_of_mem hrel hp
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hp'
  refine ⟨i, hrayS k v (Y.f i) p.2.1 _ (hsm.mono fun u ⟨c, h1, h2⟩ => ⟨c, h2, h1⟩) ?_⟩
  have e : (qs v (s₀ - p.1))⁻¹ = α * ((q v ^ Y.x i : ℝ) : ℂ) := by
    rw [hqs, hpp, mul_inv, inv_inv, Real.rpow_neg hq0.le, Complex.ofReal_inv, inv_inv]
  rw [← e]; exact hRp

end GeneralLinearForms.Proofs₂.WhittakerDenominatorRays
