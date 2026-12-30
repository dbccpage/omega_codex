import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.LinearIndependence

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SeparationPowerSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.ComplexPlaces GeneralLinearForms.RecurrencesAndSeparation

def pw (i : ℕ) (a : Multiset ℂ) : ℂ := (a.map (· ^ i)).sum

theorem pw_eq_sumAddMonoidHom_comp_map (i : ℕ) : pw i = ⇑(Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (fun z : ℂ => z ^ i))) := rfl

theorem powerSum_finset_sum₃ {I : Type} (s : Finset I) (i : ℕ) (f : I → Multiset ℂ) : pw i (∑ g ∈ s, f g) = ∑ g ∈ s, pw i (f g) := by
  rw [pw_eq_sumAddMonoidHom_comp_map, map_sum]

theorem powerSum_bind₃ {X : Type} (i : ℕ) (m : Multiset X) (f : X → Multiset ℂ) : pw i (m.bind f) = (m.map fun x => pw i (f x)).sum := by
  unfold pw; rw [Multiset.map_bind, Multiset.sum_bind]

theorem powerSum_map_eq_mul (i : ℕ) (a : Multiset ℂ) (g : ℂ → ℂ) (t : ℂ) (h : ∀ z, g z ^ i = t * z ^ i) : pw i (a.map g) = t * pw i a := by
  unfold pw
  rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
  exact congrArg _ (Multiset.map_congr rfl fun z _ => h z)

theorem pw_ten_eq_mul (i : ℕ) (a b : Multiset ℂ) : pw i (ten a b) = pw i a * pw i b := by
  unfold ten
  rw [powerSum_bind₃]
  have : ∀ z, pw i (b.map (z * ·)) = z ^ i * pw i b := fun z => powerSum_map_eq_mul i b _ _ fun w => mul_pow z w i
  simp only [this]
  rw [Multiset.sum_map_mul_right]; rfl

theorem multisetSum_apply {X P : Type} (φ : X → P → ℂ) (m : Multiset X) (p : P) : EisensteinSums.sm φ m p = (m.map fun x => φ x p).sum := by
  unfold EisensteinSums.sm
  rw [show ((m.map φ).sum) p = Pi.evalAddMonoidHom (fun _ => ℂ) p (m.map φ).sum from rfl, map_multiset_sum,
    Multiset.map_map]
  rfl

theorem systemPowerSum_one_eq_powerSum {k : Type} [Field k] [NumberField k] (a : Sys k) (p : PlaceExponentPair k) : ps 1 a p = pw p.2 (a p.1) := by
  simp [ps, pw]

theorem evalTerms_eq_bind {k : Type} [Field k] [NumberField k] {S : Finset (Pl k)} (m : Multiset (ShiftedCuspidalTerm S)) (v : Pl k) :
    evO m v = m.bind fun x => ev {x.1} v := by
  unfold evO ev
  rw [Multiset.bind_map]
  exact Multiset.bind_congr fun x _ => by rw [Multiset.singleton_bind]

theorem evalTerms_bind {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] {S : Finset (Pl k)} {T : Finset (Pl K)}
    (m : Multiset (ShiftedCuspidalTerm S)) (Dl : ShiftedCuspidalTerm S → Multiset (ShiftedCuspidalTerm T)) (u : Pl K) : evO (m.bind Dl) u = m.bind fun x => evO (Dl x) u := by
  rw [evalTerms_eq_bind, Multiset.bind_assoc]
  exact Multiset.bind_congr fun x _ => (evalTerms_eq_bind _ _).symm

theorem main : PlacesOverLevelProperties → St_pt → St_em → DegreeOnePlaceGaloisEmbeddings → St_e1 := by
  intro hov _ hem h1a F K M _ _ _ _ _ _ _ _ _ o N N₁ S S₀ S₁ SM c D κ Y Dl ⟨hS, hNN, _, hS1, hSM⟩ hY hL j
  funext p
  obtain ⟨⟨u, i⟩, hu, hpn⟩ := p
  obtain ⟨hbij, hgF, hpl⟩ := hem F K M o N₁ SM hSM u hu hpn
  have hun : (gU o u).under (𝓞 F) = u.under (𝓞 F) := hbij.mapsTo (Set.mem_univ o)
  have hvS : gU o u ∉ S := by
    intro h
    have h1 : gU o u ∈ S₁ := hov.2.2.2.1 K N N₁ S S₁ hS hS1 hNN h
    let _ := o.toRingHom.toAlgebra
    exact hu (((hov.2.2.1 K M N₁ S₁ SM hS1 hSM) u).2 h1)
  have hZ : evO ((Y j).bind Dl) u = evO (Y j) (gU o u) := by
    rw [evalTerms_bind, evalTerms_eq_bind]
    refine Multiset.bind_congr fun x _ => ?_
    rw [hL x u hu]
    simp [gR, hgF o]
  rw [multisetSum_apply]
  have hl : (((Y j).bind Dl).map fun x => fM F SM x ⟨(u, i), hu, hpn⟩).sum = pw i (evO ((Y j).bind Dl) u) := by
    rw [evalTerms_eq_bind, powerSum_bind₃]
    exact congrArg _ (Multiset.map_congr rfl fun x _ => by simp only [fM, fn]; rw [systemPowerSum_one_eq_powerSum])
  rw [hl, hZ, hY j _ hvS (hpl _ hun), hun, h1a F K M o N₁ SM hSM u hu hpn, pw_ten_eq_mul, Finset.sum_apply]
  rw [powerSum_map_eq_mul i _ _ ((1 / κ (gU o u) ^ j) ^ (i : ℕ)) (fun z => by rw [← mul_pow]; congr 1; ring), powerSum_finset_sum₃,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Pi.mul_apply, Pi.pow_apply, xi, RecurrencesAndSeparation.ph, systemPowerSum_one_eq_powerSum, tw]
  rw [powerSum_map_eq_mul i _ _ ((κ (gU g u) ^ j) ^ (i : ℕ)) (fun z => by rw [mul_pow]; ring)]
  rw [div_pow, div_pow, div_pow, one_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm j]
  ring

end GeneralLinearForms.Proofs₂.SeparationPowerSum
