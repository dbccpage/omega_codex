import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.UltrametricLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.AuxiliaryChoice
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem approx (hb : St_bas) (hs : St_sa) (T : Finset (Pl k)) (u₀ : Pl k) (h0 : u₀ ∉ T) (D : (Ad k)ˣ) :
    ∃ c : k, (∀ u ∈ T, ‖pv u (algebraMap k (Ad k) c)‖ = ‖pv u D.val‖) ∧ ‖pv u₀ (algebraMap k (Ad k) c) - 1‖ < 1 := by
  obtain ⟨a, -, ha⟩ := (hb k).ex 0 (fun u => if u ∈ T then pv u D.val else if u = u₀ then 1 else 0) (by
    rw [Filter.eventually_cofinite]
    refine T.finite_toSet.subset fun u hu => ?_
    by_contra hT
    apply hu
    have hT' : u ∉ T := hT
    show ‖(if u ∈ T then pv u D.val else if u = u₀ then 1 else 0 : u.adicCompletion k)‖ ≤ 1
    rw [if_neg hT']
    split_ifs <;> simp)
  have hD0 : ∀ u, pv u D.val ≠ 0 := fun u => (D.isUnit.map (pv u)).ne_zero
  set U : Set (Ad k) := (⋂ u ∈ T, {x | ‖pv u x - pv u D.val‖ < ‖pv u D.val‖}) ∩ {x | ‖pv u₀ x - 1‖ < 1} with hU
  have hUo : IsOpen U := by
    refine IsOpen.inter (isOpen_biInter_finset fun u _ => ?_) ?_
    · exact isOpen_lt (((hb k).cont.2.2 u).1.sub continuous_const).norm continuous_const
    · exact isOpen_lt (((hb k).cont.2.2 u₀).1.sub continuous_const).norm continuous_const
  have haU : a ∈ U := by
    refine ⟨Set.mem_iInter₂.2 fun u hu => ?_, ?_⟩
    · show ‖pv u a - pv u D.val‖ < _
      rw [ha u, if_pos hu, sub_self, norm_zero]; exact norm_pos_iff.2 (hD0 u)
    · show ‖pv u₀ a - 1‖ < 1
      rw [ha u₀, if_neg h0, if_pos rfl, sub_self, norm_zero]; exact one_pos
  obtain ⟨⟨c, e⟩, hc⟩ := (hs k).2.2.2.2.1.exists_mem_open hUo ⟨a, haU⟩
  have hp : ∀ u, pv u (algebraMap k (Ad k) c + infiniteInclusion e) = pv u (algebraMap k (Ad k) c) := fun u => by
    rw [map_add, ((hb k).infiniteEmbeddingComponents e).2 u, add_zero]
  refine ⟨c, fun u hu => ?_, ?_⟩
  · have : ‖pv u (algebraMap k (Ad k) c + infiniteInclusion e) - pv u D.val‖ < ‖pv u D.val‖ := Set.mem_iInter₂.1 hc.1 u hu
    rw [hp] at this
    exact iso hb this
  · have : ‖pv u₀ (algebraMap k (Ad k) c + infiniteInclusion e) - 1‖ < 1 := hc.2
    rwa [hp] at this

theorem bad_fin (hb : St_bas) (x y : (Ad k)ˣ) : {u : Pl k | ‖pv u x.val‖ ≠ ‖pv u y.val‖}.Finite := by
  have h := (((hb k).ae x.val).and ((hb k).ae (x⁻¹).val)).and (((hb k).ae y.val).and ((hb k).ae (y⁻¹).val))
  rw [Filter.eventually_cofinite] at h
  refine h.subset fun u hu hh => hu ?_
  have one : ∀ z : (Ad k)ˣ, ‖pv u z.val‖ ≤ 1 → ‖pv u (z⁻¹).val‖ ≤ 1 → ‖pv u z.val‖ = 1 := fun z h1 h2 => by
    have h3 : ‖pv u z.val‖ * ‖pv u (z⁻¹).val‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, norm_one]
    nlinarith [norm_nonneg (pv u z.val), norm_nonneg (pv u (z⁻¹).val)]
  rw [one x hh.1.1 hh.1.2, one y hh.2.1 hh.2.2]

theorem main : AdelicBasicFactsHold → NumberFieldPlaces.St_q3 → EigenvectorFromZeros.St_two → St_disc → St_pi2 → ExistsPlacePolynomialChoice := by
  intro K h3 h2 hdi hpi k _ _ m v S hk
  obtain ⟨p, hp, hpv⟩ := prime_under v
  obtain ⟨p', u₂, u₃, f₂, f₃, hp', hnd, h23, hf2, hf3, hq2, hq3, hu2, hu3⟩ := h2 k hk p hp.ne_zero
  have hne : p ≠ p' := fun e => hnd (by rw [e])
  obtain ⟨T, hT, -⟩ := h3 k ((p : 𝓞 k) * (p' : 𝓞 k)) (mul_ne_zero (Nat.cast_ne_zero.2 hp.ne_zero) (Nat.cast_ne_zero.2 hp'.ne_zero))
  have hT' : ∀ u : Pl k, (p : 𝓞 k) ∈ u.asIdeal ∨ (p' : 𝓞 k) ∈ u.asIdeal → u ∈ T := fun u h => by
    rw [hT]
    rcases h with h | h
    · exact u.asIdeal.mul_mem_right _ h
    · exact u.asIdeal.mul_mem_left _ h
  have := (K.q1 k).2.1
  obtain ⟨u₀, hu0⟩ := Infinite.exists_notMem_finset T
  obtain ⟨δ, ϖ₀, hLv, hϖ₀⟩ := exists_level_and_uniformizer K.bas K.q1 K.dif u₀
  obtain ⟨D, hD⟩ := K.dif k
  obtain ⟨c, hcT, hc0⟩ := approx K.bas K.sa T u₀ hu0 D
  have hcne : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, zero_sub, norm_neg, norm_one] at hc0
    exact lt_irrefl _ hc0
  have hfin := bad_fin K.bas (Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 c hcne)) D
  set S₂ : Finset (Pl k) := S ∪ T ∪ {u₀} ∪ hfin.toFinset with hS2
  obtain ⟨u₁, hu1⟩ := Infinite.exists_notMem_finset S₂
  obtain ⟨P₁, d₁, -, hh1, hz1⟩ := hdi m
  obtain ⟨P₂, d₂, hn2, hh2, hz2⟩ := hpi m f₂ f₃ hf2 hf3
  refine ⟨S₂, T, u₀, u₁, u₂, u₃, δ, ϖ₀, c, p, p', f₂, f₃, P₁, d₁, P₂, d₂, ?_, ?_, ?_, hu0, hLv, hϖ₀, ⟨hcne, ?_⟩, hc0, ?_⟩
  · intro u hu; simp [hS2, hu]
  · intro u hu; simp [hS2, hu]
  · simp [hS2]
  · intro D' hD' u hu
    rw [dif_uniq K.bas hD' hD u]
    by_cases huT : u ∈ T
    · exact hcT u huT
    · by_contra hb
      apply hu
      refine ⟨?_, huT⟩
      have : u ∈ hfin.toFinset := hfin.mem_toFinset.2 hb
      exact Finset.mem_coe.2 (Finset.mem_union_right _ this)
  · exact ⟨⟨hT' v (Or.inl hpv), hT' u₂ (Or.inr hu2), hT' u₃ (Or.inr hu3), fun e => not_two v hp hp' hne hpv (e ▸ hu2),
      fun e => not_two v hp hp' hne hpv (e ▸ hu3), h23⟩, hu1, ⟨hp, hp', hpv, hT'⟩, ⟨hf2, hf3, hq2, hq3⟩, hh1, hz1, hn2, hh2, hz2⟩

end GeneralLinearForms.Proofs₂.AuxiliaryChoice
