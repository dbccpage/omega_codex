import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.Towers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LiftsInTowers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.WeakTransferTowers

section
variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Field K] [NumberField K] [Algebra F E]
  [Algebra E K] [Algebra F K] [IsScalarTower F E K]

theorem tow (w : Pl K) : (w.under (𝓞 E)).under (𝓞 F) = w.under (𝓞 F) ∧
    w.asIdeal.inertiaDeg (𝓞 F) = (w.under (𝓞 E)).asIdeal.inertiaDeg (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 E) := by
  refine ⟨?_, Ideal.inertiaDeg_tower (R := 𝓞 F) (S := 𝓞 E) (T := 𝓞 K) (w.asIdeal.under (𝓞 E)) w.asIdeal⟩
  apply HeightOneSpectrum.ext
  exact Ideal.under_under (A := 𝓞 F) (B := 𝓞 E) w.asIdeal
end

theorem ev_up (hup : NumberFieldPlaces.St_up) {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]
    {P : Pl E → Prop} (h : ∀ᶠ w in cofinite, P w) : ∀ᶠ x : Pl K in cofinite, P (x.under (𝓞 E)) := by
  rw [eventually_cofinite] at h ⊢
  obtain ⟨S', hS'⟩ := (hup E K).1 h.toFinset
  refine S'.finite_toSet.subset fun x hx => ?_
  have := (hS' x).2 (by simpa using hx)
  simpa using this

theorem map_finset_sum₂ {ι : Type*} (s : Finset ι) (m : ι → Multiset ℂ) (f : ℂ → ℂ) :
    (∑ i ∈ s, m i).map f = ∑ i ∈ s, (m i).map f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]

theorem main : NumberFieldPlaces.St_up → SatakeUniqueness.SatakeParametersUnique₂ → St_flat → WeakLiftsCompose := by
  intro hup hsat hflat F E K _ _ _ _ _ _ _ _ _ _ hFE hEK f hf
  obtain ⟨D, hD⟩ := hFE f hf
  have hE : ∀ j, Eigen (D.f j) := by
    intro j
    refine hD.mono ?_
    rintro w ⟨a, -, b, hb, -⟩
    exact ⟨b j, hb j⟩
  choose D' hD' using fun j => hEK (D.f j) (hE j)
  obtain ⟨Y, hY⟩ := hflat K D.r D' D.x
  refine ⟨Y, ?_⟩
  have h1 := ev_up hup (K := K) hD
  have h2 : ∀ᶠ x : Pl K in cofinite, ∀ j, ∃ a, Sat (x.under (𝓞 E)) (D.f j).φ a ∧
      (D' j).HasIsobaricSatakeParameters x (a.map (· ^ x.asIdeal.inertiaDeg (𝓞 E))) := eventually_all.2 hD'
  filter_upwards [h1, h2] with x h1 h2
  obtain ⟨a, ha, b, hb, hab⟩ := h1
  obtain ⟨t1, t2⟩ := tow (F := F) (E := E) x
  rw [t1] at ha
  refine ⟨a, ha, ?_⟩
  have h3 : ∀ j, (D' j).HasIsobaricSatakeParameters x ((b j).map (· ^ x.asIdeal.inertiaDeg (𝓞 E))) := by
    intro j
    obtain ⟨a', ha', hs⟩ := h2 j
    rwa [hsat E (D.f j) _ _ _ ha' (hb j)] at hs
  have h4 := hY x _ h3
  convert h4 using 1
  have hq := ((hup E K).2.2 x).2
  have hq0 : 0 ≤ q (x.under (𝓞 E)) := by unfold q; positivity
  rw [t2]
  have : a.map (· ^ ((x.under (𝓞 E)).asIdeal.inertiaDeg (𝓞 F) * x.asIdeal.inertiaDeg (𝓞 E))) =
      (a.map (· ^ (x.under (𝓞 E)).asIdeal.inertiaDeg (𝓞 F))).map (· ^ x.asIdeal.inertiaDeg (𝓞 E)) := by
    rw [Multiset.map_map]; simp [pow_mul]
  rw [this, hab, map_finset_sum₂]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp]
  rw [mul_pow, hq, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hq0,
    ← Real.rpow_mul hq0, mul_comm (-D.x j)]

end GeneralLinearForms.Proofs₂.LiftsInTowers
