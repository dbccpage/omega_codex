import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.UnitaryWeakLifts
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlaceNorms.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedLiftShiftVanishes
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters

theorem ev_fin {k : Type} [Field k] [NumberField k] {P : Pl k → Prop} (h : ∀ᶠ v in cofinite, P v) : ∃ B : Finset (Pl k), ∀ v ∉ B, P v := by
  have h' : {v | ¬ P v}.Finite := h
  refine ⟨h'.toFinset, fun v hv => ?_⟩
  by_contra hn
  exact hv (h'.mem_toFinset.2 hn)

theorem ev_of {k : Type} [Field k] [NumberField k] (B : Finset (Pl k)) {P : Pl k → Prop} (h : ∀ v ∉ B, P v) : ∀ᶠ v in cofinite, P v :=
  Filter.eventually_cofinite.2 (B.finite_toSet.subset fun v hv => by
    by_contra hn
    exact hv (h v (by simpa using hn)))

theorem mem_fs {α : Type} (s : Set α) (f : α → Multiset ℂ) (z : ℂ) (hz : z ∈ ∑ᶠ w ∈ s, f w) : ∃ w ∈ s, z ∈ f w := by
  by_cases hf : (s ∩ Function.support f).Finite
  · rw [finsum_mem_eq_sum f hf] at hz
    obtain ⟨w, hw, h⟩ := Multiset.mem_sum.1 hz
    exact ⟨w, ((hf.mem_toFinset).1 hw).1, h⟩
  · rw [finsum_mem_eq_zero_of_infinite hf] at hz
    simp at hz

theorem ind_norm {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (b : Sys K) (v : Pl F)
    (hb : ∀ w : Pl K, w.under (𝓞 F) = v → ∀ z ∈ b w, ‖z‖ = 1) : ∀ z ∈ ind K b v, ‖z‖ = 1 := by
  intro z hz
  have hz' : z ∈ ∑ᶠ w ∈ {w : Pl K | w.under (𝓞 F) = v}, (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F))) := hz
  obtain ⟨w, hw, h⟩ := mem_fs _ _ z hz'
  obtain ⟨y, hy, h'⟩ := Multiset.mem_bind.1 h
  rcases Nat.eq_zero_or_pos (w.asIdeal.inertiaDeg (𝓞 F)) with h0 | h0
  · rw [h0, Polynomial.nthRoots_zero] at h'
    simp at h'
  · have h2 := (Polynomial.mem_nthRoots h0).1 h'
    have h1 : ‖z‖ ^ (w.asIdeal.inertiaDeg (𝓞 F)) = 1 := by rw [← norm_pow, h2, hb w hw y hy]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) h0.ne').1 h1

theorem shift0 (a : Multiset ℂ) (Q x : ℝ) (hQ : 1 < Q) (ha : 0 < a.card) (hinv : a.map (·⁻¹) = a.map conj)
    (hn : ∀ y ∈ a, ‖y‖ * Q ^ (-x) = 1) : x = 0 := by
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 ha
  have h2 : z⁻¹ ∈ a.map conj := hinv ▸ Multiset.mem_map_of_mem _ hz
  obtain ⟨y, hy, hyz⟩ := Multiset.mem_map.1 h2
  have a1 := hn z hz
  have a2 := hn y hy
  have hyn : ‖y‖ = ‖z‖⁻¹ := by rw [← norm_inv, ← hyz, Complex.norm_conj]
  obtain ⟨ρ, hρe⟩ : ∃ ρ, ρ = Q ^ (-x) := ⟨_, rfl⟩
  rw [← hρe] at a1 a2
  have hρ : 0 < ρ := hρe ▸ Real.rpow_pos_of_pos (by linarith) _
  have hz0 : ‖z‖ ≠ 0 := by
    intro h
    rw [h] at a1
    simp at a1
  have hρ1 : ρ = 1 := by
    rw [hyn] at a2
    have h3 : ρ = ‖z‖ := by
      field_simp at a2
      linarith
    rw [← h3] at a1
    nlinarith
  have hl := Real.log_rpow (show 0 < Q by linarith) (-x)
  rw [← hρe, hρ1, Real.log_one] at hl
  have hlq := Real.log_pos hQ
  rcases mul_eq_zero.1 hl.symm with h | h
  · linarith
  · linarith

theorem main : InductionPlaceByPlaceComparison → CMQuadraticCharacterExists → GodementJacquet.CuspidalSumHasNoShift → ArchimedeanModels.PrincipalSeriesModelExists → St_cs → WhittakerExponentBound.St_cS → RankinSelbergIntegrals.SatakeTheoryBasicProperties → St_vec → QuadraticCMThetaSeriesExponents := by
  intro hIC heta _ hmod hcs hcS hapi hvec h0 hA hL hS F K _ _ _ _ _ _ _ _ _ _ _ A A' μ μ' π t hμ hμ' h2 hj hπ χ l hl hχ1 hχE hχT hχL
  obtain ⟨p, c1, c2, -, c4, -, -⟩ := hS F
  obtain ⟨T₀, η, κ, hodd, hquad, hηL⟩ := heta h0 hA hL F K A A' μ μ' hμ hμ' h2 hj
  obtain ⟨B, hB⟩ := ev_fin hχT
  obtain ⟨M, N, V, T, V', T', fd, fd', -, -, -, -, -, -, hBK, hOv, hN, hd, hd', hSm, hSm'⟩ := hcS F K 2 ∅ B Nat.prime_two
  have hB2 : ∀ w ∉ V' ∪ T', ∃ e : ℂ, Sat w χ.φ {e} ∧ ‖e‖ = 1 := by
    intro w hw
    obtain ⟨a, ha, hn⟩ := hB w fun h => hw (hBK h)
    have hc : a.card = 1 := by rw [ha.1, hχ1]
    obtain ⟨e, rfl⟩ := Multiset.card_eq_one.1 hc
    exact ⟨e, ha, hn e (Multiset.mem_singleton_self e)⟩
  choose! e he hen using hB2
  have hpr : (Module.finrank F K).Prime := by rw [h2]; exact Nat.prime_two
  obtain ⟨Y, hY⟩ := hA F K N (V ∪ T) (V' ∪ T') (fun _ hre _ => hre F (Or.inl inferInstance)) hpr hN hd hd' hSm hSm' χ (SatakeSystemBackground.ch e) (fun w hw => he w hw)
  have hY' : ∀ v ∉ V ∪ T, Y.HasIsobaricSatakeParameters v (ind K (SatakeSystemBackground.ch e) v) := hY
  have hdn : ∀ w : Pl K, w.under (𝓞 F) ∉ V ∪ T → w ∉ V' ∪ T' := fun w h hw => h ((hOv w).1 hw)
  have hY2 : ∀ v ∉ V ∪ T, ∃ b : Fin Y.r → Multiset ℂ, (∀ i, RamanujanSelberg.Sat v (Y.f i).φ (b i)) ∧
      ind K (SatakeSystemBackground.ch e) v = ∑ i, (b i).map fun z : ℂ => z * (q v ^ (-Y.x i) : ℝ) := hY'
  choose! c hc hsum using hY2
  have hx : ∀ i, Y.x i = 0 := by
    intro i
    have : Infinite (Pl F) := (GeneralLinearForms.Proofs₂.PlaceNormsFirst.main F).2.1
    obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset (V ∪ T)
    have hq : 1 < q v := by linarith [(GeneralLinearForms.Proofs₂.PlaceNormsFirst.main F).1 v]
    have hcu : satakeSystemTheory.Cusp (V ∪ T) (fun v => c v i) := show ∃ f, Par f _ _ from ⟨Y.f i, fun v hv => hc v hv i⟩
    obtain ⟨hinv, -⟩ := (hapi F).uni _ _ hcu v hv
    refine shift0 (c v i) (q v) _ hq (by rw [(hc v hv i).1]; exact (Y.f i).pos) hinv ?_
    intro y hy
    have hm : y * ((q v ^ (-Y.x i) : ℝ) : ℂ) ∈ ind K (SatakeSystemBackground.ch e) v := by
      rw [hsum v hv]
      exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_map_of_mem _ hy⟩
    have h1 := ind_norm (SatakeSystemBackground.ch e) v (fun w hw z hz => by
      rw [Multiset.mem_singleton.1 hz]
      exact hen w (hdn w (hw ▸ hv))) _ hm
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
  have hLs : ∀ i, ∃ L, IsArchimedeanParameterList μ A (Y.f i) L := by
    intro i
    obtain ⟨M', 𝒰, -, hCS, hne, -⟩ := hcs F (Y.f i) (V ∪ T) (fun v => c v i) (fun v hv => hc v hv i)
    obtain ⟨L, hL', -⟩ := hmod F ℝ μ (F →+* ℂ) A 1 (Y.f i) M' 𝒰 hμ (Or.inl rfl) hCS hne
    exact ⟨L, hL'⟩
  choose L hLL using hLs
  have hic := hIC F K A A' μ μ' π t hμ hμ' h2 hπ η κ T₀ χ Y (fun _ => [((l : ℤ), 0)]) L hodd.1 hquad hηL
    (ev_of (V ∪ T) fun v hv => ⟨SatakeSystemBackground.ch e, fun w hw => he w (hdn w (hw ▸ hv)), hY' v hv⟩) hχL hLL
  have hic' : ∀ τ, ∑ j, (L j τ : Multiset CharacterEntry).map Prod.snd = {(l : ℂ) / 2, -(l : ℂ) / 2} := by
    intro τ
    have h := hic τ
    simp only [hx, ofReal_zero, add_zero] at h
    rw [h]
    have hdd : dd ℂ = 2 := Complex.finrank_real_complex
    simp [rA, rB, hdd]
    have h3 : ((2 : ℂ) - 1) * l / 2 = l / 2 := by ring
    rw [h3, neg_div]
  have hE : ∀ j, Eigen (Y.f j) := fun j => ev_of (V ∪ T) fun v hv => ⟨_, hc v hv j⟩
  have hp : ∀ j τ, p (Y.f j) τ = (L j τ : Multiset CharacterEntry).map Prod.snd := fun j τ => hvec F A μ p hμ hj c1 c2 (Y.f j) (L j) τ (hE j) (hLL j)
  obtain ⟨τ₀⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl
  have hn1 : ∀ j, (Y.f j).n ≠ 1 := by
    intro j h1
    have hcd : (p (Y.f j) τ₀).card = 1 := by rw [(c4 _ τ₀ (hE j)).1, h1]
    obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 hcd
    have hm := (c4 _ τ₀ (hE j)).2
    rw [hz, Multiset.map_singleton, Multiset.singleton_inj] at hm
    have hre : z.re = 0 := by
      have h4 := congrArg Complex.re hm
      simp at h4
      linarith
    have hmem : z ∈ ({(l : ℂ) / 2, -(l : ℂ) / 2} : Multiset ℂ) := by
      rw [← hic' τ₀]
      exact Multiset.mem_sum.2 ⟨j, Finset.mem_univ _, by rw [← hp j τ₀, hz]; exact Multiset.mem_singleton_self z⟩
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    have e1 : ((l : ℂ) / 2).re = (l : ℝ) / 2 := by simp
    have e2 : (-(l : ℂ) / 2).re = -(l : ℝ) / 2 := by simp
    rcases hmem with h | h
    · rw [h, e1] at hre
      linarith
    · rw [h, e2] at hre
      linarith
  have hsumn : ∑ j, (Y.f j).n = 2 := by
    have h := congrArg Multiset.card (hic' τ₀)
    rw [Multiset.card_sum] at h
    simpa [fun j => (hLL j).1 τ₀] using h
  have hr : Y.r = 1 := by
    have h2n : ∀ j, 2 ≤ (Y.f j).n := fun j => by
      have := (Y.f j).pos
      have := hn1 j
      omega
    have hle : ∑ _j : Fin Y.r, 2 ≤ ∑ j, (Y.f j).n := Finset.sum_le_sum fun j _ => h2n j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hsumn, smul_eq_mul] at hle
    have hne : Y.r ≠ 0 := by
      intro h0'
      have : IsEmpty (Fin Y.r) := by rw [h0']; infer_instance
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hsumn
      omega
    omega
  let j0 : Fin Y.r := ⟨0, by omega⟩
  have hu : ∀ j : Fin Y.r, j = j0 := fun j => Fin.ext (by
    have := j.2
    show j.val = 0
    omega)
  refine ⟨Y.f j0, L j0, hLL j0, fun τ => ?_, ev_of (V ∪ T) fun v hv => ⟨e, fun w hw => he w (hdn w (hw ▸ hv)), ?_⟩⟩
  · rw [← hic' τ, Fintype.sum_eq_single j0 fun j hj => absurd (hu j) hj]
  · rw [hsum v hv, Fintype.sum_eq_single j0 fun j hj => absurd (hu j) hj, hx j0]
    simpa using hc v hv j0

end GeneralLinearForms.Proofs₂.TemperedLiftShiftVanishes
