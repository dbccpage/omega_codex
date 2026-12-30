import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.AsaiPoles.AsaiProduct

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.AsaiPolesTheorem
open GeneralLinearForms.SatakeSystemBackground

theorem c2 (hq1 : GeneralLinearForms.NumberFieldPlaces.St_q1) (hup : GeneralLinearForms.NumberFieldPlaces.St_up) (hok : satakeSystemTheory.Ok) (halpha : GeneralLinearForms.RankinSelbergIntegrals.St_alpha) (heqs : GeneralLinearForms.RankinSelbergIntegrals.CuspSystemsEqOffCharacterKernel)
    {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] (h2 : Module.finrank k k' = 2)
    (κ l : Pl k → ℂ) (S : Finset (Pl k)) (S' : Finset (Pl k')) (a : Sys k) (hQ : QuadLaw k' κ S) (hO : Over S S')
    (ha : satakeSystemTheory.Cusp S a) (hra : satakeSystemTheory.Cusp S' (res k' a)) (hl : satakeSystemTheory.Cusp S (ch l)) (hrl : satakeSystemTheory.Cusp S' (ch (characterBaseChange k' l)))
    (u : ℝ) (hsd : ∀ v ∉ S, κ v = 1 → a v = (a v).map fun z => (qs v (u * I))⁻¹ / l v / z) :
    EqOff S' (SatakeSystemBackground.cj (SatakeSystemBackground.tw (res k' a) (characterBaseChange k' l))) (SatakeSystemBackground.tw (res k' a) fun v => qs v (u * I)) := by
  obtain ⟨α, hαc, hα1, hαinf⟩ := halpha hok k k' κ S S' h2 hQ hO
  have hB' : satakeSystemTheory.Cusp S' (SatakeSystemBackground.cj (SatakeSystemBackground.tw (res k' a) (characterBaseChange k' l))) :=
    (hok.api k').cj _ _ ((hok.api k').tw _ _ _ hra hrl)
  refine heqs satakeSystemTheory hok k' S' _ _ α u hB' hra hαc hαinf fun w hw => ?_
  have hv : w.under (𝓞 k) ∉ S := fun h => hw ((hO w).2 h)
  rcases hQ _ hv with ⟨hκ, hsp⟩ | ⟨hκ, -⟩
  · right
    obtain ⟨w₁, w₂, -, hiff, hf₁, hf₂⟩ := hsp
    have hf : w.asIdeal.inertiaDeg (𝓞 k) = 1 := by
      rcases (hiff w).1 rfl with rfl | rfl
      exacts [hf₁, hf₂]
    have hqw : q w = q (w.under (𝓞 k)) := by rw [((hup k k').2.2 w).2, hf, pow_one]
    have hqs : qs w (u * I) = qs (w.under (𝓞 k)) (u * I) := by unfold qs; rw [hqw]
    have hl1 : ‖l (w.under (𝓞 k))‖ = 1 := by
      simpa [ch] using ((hok.api k).nrm S (ch l) hl _ hv).1
    have hl0 : l (w.under (𝓞 k)) ≠ 0 := fun h => by rw [h, norm_zero] at hl1; exact zero_ne_one hl1
    have hcl : conj (l (w.under (𝓞 k))) = (l (w.under (𝓞 k)))⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hl1]; simp
    have hinv := ((hok.api k).uni S a ha _ hv).1
    have hz := ((hok.api k).nrm S a ha _ hv).2
    have hq := normCpow_ne_zero hq1 (w.under (𝓞 k)) (u * I)
    show (((a (w.under (𝓞 k))).map (· ^ w.asIdeal.inertiaDeg (𝓞 k))).map
        (· * l (w.under (𝓞 k)) ^ w.asIdeal.inertiaDeg (𝓞 k))).map conj =
      ((a (w.under (𝓞 k))).map (· ^ w.asIdeal.inertiaDeg (𝓞 k))).map (· * qs w (u * I))
    rw [hf, hqs]
    simp only [pow_one, Multiset.map_id']
    rw [map_conj_map_mul, ← hinv]
    conv_rhs => rw [hsd _ hv hκ]
    simp only [Multiset.map_map, Function.comp_def]
    refine Multiset.map_congr rfl fun z hzm => ?_
    have hz0 := hz z hzm
    rw [hcl]
    field_simp
  · left
    exact hα1 w hw (by rw [hκ]; norm_num)
end GeneralLinearForms.Proofs₂.AsaiPolesTheorem
