import Gln.AutomorphicForms.GeneralLinear.Proofs.PrimeOrderCharacters.CoveringCount

open NumberField IsDedekindDomain RamanujanSelberg Complex Filter
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimeOrderPoleCount
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.PrimeOrderCharacters GeneralLinearForms.Proofs₂

theorem main : DirichletAnalysis.St_pole → GeneralLinearForms.NumberFieldPlaces.St_q1 → GeneralLinearForms.EulerProductPoles.St_pair → GeneralLinearForms.EulerProductPoles.TwistingCharactersFinite → PrimeOrderCharacterFamily₂ → St_z1 := by
  intro hpole hq1 hpair htwfin hfamp Θ F _ _ S C c p hOk hChr hp δ hδ
  have hP : DirichletSeriesPoleRules (Qp (k := F)) := hpole (PlaceExponentPair F) Qp (L_b17.one_lt_primePowerNorm_of_two_le (hq1 F).1)
  have api := hOk.api F
  obtain ⟨G, hG⟩ := htwfin Θ F S C hOk c c
  obtain ⟨Cc, A, hfam⟩ := hfamp Θ hOk F hChr p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((G.card : ℝ) * max Cc 0 / δ) hp1
  obtain ⟨T, J, hJcard, -, hJ, havg⟩ := hfam n
  have hJ0 : (J.card : ℂ) ≠ 0 := by rw [hJcard]; exact_mod_cast (pow_pos hp.pos n).ne'
  refine ⟨S ∪ T, Finset.subset_union_left, fun x => (GeneralLinearForms.NumberFieldPlaces.avg J (fun e => e x.1 ^ (x.2 : ℕ))).re,
    (J.card : ℂ)⁻¹ * (J.map fun e => if EqOff (S ∪ T) (tw (C.sys c) e) (C.sys c) then (1 : ℂ) else 0).sum,
    fun x hx => ?_, ?_, ?_⟩
  · have hxT : x.1 ∉ T := fun h => hx (Finset.mem_union_right _ h)
    dsimp only
    refine ⟨?_, fun hdiv => ?_⟩
    · rcases havg x.1 hxT x.2 with h | h <;> rw [h] <;> simp
    · have : GeneralLinearForms.NumberFieldPlaces.avg J (fun e => e x.1 ^ (x.2 : ℕ)) = 1 := by
        unfold GeneralLinearForms.NumberFieldPlaces.avg
        have hm : (J.map fun e => e x.1 ^ (x.2 : ℕ)) = J.map fun _ => (1 : ℂ) :=
          Multiset.map_congr rfl fun e he => by
            obtain ⟨k, hk⟩ := hdiv
            rw [hk, pow_mul, (hJ e he).2.1 x.1 hxT, one_pow]
        rw [hm, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one, div_self hJ0]
      rw [this]; simp
  · rw [sum_boole, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast, hJcard]
    have hcount : (((J.filter fun e => EqOff (S ∪ T) (tw (C.sys c) e) (C.sys c)).card : ℕ) : ℝ) ≤ G.card * max Cc 0 := by
      have h1 := card_cover J G (fun g e => EqAlmostEverywhere (C.sys g) (ch e)) (fun e => EqOff (S ∪ T) (tw (C.sys c) e) (C.sys c))
        (fun e he hPe => hG T e (hJ e he).1 (L_b17.almostEverywhereEq_of_eqOff hPe))
      have h2 : ∀ g ∈ G, (((J.filter fun e => EqAlmostEverywhere (C.sys g) (ch e)).card : ℕ) : ℝ) ≤ max Cc 0 := by
        intro g _
        by_cases hex : ∃ e1 ∈ J, EqAlmostEverywhere (C.sys g) (ch e1)
        · obtain ⟨e1, he1, hR1⟩ := hex
          refine le_trans ?_ (le_max_left _ _)
          refine le_trans ?_ (hJ e1 he1).2.2
          exact_mod_cast Multiset.card_le_card (Multiset.monotone_filter_right J (fun e hR =>
            (Filter.Eventually.and hR hR1).mono fun v hv => by
              have h := hv.1.symm.trans hv.2
              simpa [ch] using h))
        · have : J.filter (fun e => EqAlmostEverywhere (C.sys g) (ch e)) = 0 :=
            Multiset.filter_eq_nil.mpr fun e he h => hex ⟨e, he, h⟩
          rw [this]; simp
      calc (((J.filter fun e => EqOff (S ∪ T) (tw (C.sys c) e) (C.sys c)).card : ℕ) : ℝ)
          ≤ ((∑ g ∈ G, (J.filter fun e => EqAlmostEverywhere (C.sys g) (ch e)).card : ℕ) : ℝ) := by exact_mod_cast h1
        _ = ∑ g ∈ G, (((J.filter fun e => EqAlmostEverywhere (C.sys g) (ch e)).card : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ∑ g ∈ G, max Cc 0 := Finset.sum_le_sum h2
        _ = G.card * max Cc 0 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hpn : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by linarith) n
    rw [div_lt_iff₀ hδ] at hn
    push_cast
    rw [inv_mul_le_iff₀ hpn]
    nlinarith
  · have hcc : Θ.Cusp (S ∪ T) (C.sys c) := api.mono S (S ∪ T) _ Finset.subset_union_left (C.cusp c)
    have hterm : ∀ e ∈ J, HasSimplePoleOnLogDerivSeries (Set.Ici 1) (S ∪ T) (fun x => ps 1 (tw (C.sys c) e) x * conj (ps 1 (C.sys c) x))
        (if EqOff (S ∪ T) (tw (C.sys c) e) (C.sys c) then 1 else 0) := fun e he =>
      hpair Θ hOk F (S ∪ T) _ _ (api.tw (S ∪ T) _ e hcc (api.mono T (S ∪ T) _ Finset.subset_union_right (hJ e he).1)) hcc
    have hs := L_b17.pole_sum₂ hP J _ _ hterm
    have hsm : HasSimplePoleOnLogDerivSeries (Set.Ici 1) (S ∪ T)
        (fun x => (J.card : ℂ)⁻¹ * (J.map fun e => ps 1 (tw (C.sys c) e) x * conj (ps 1 (C.sys c) x)).sum)
        ((J.card : ℂ)⁻¹ * (J.map fun e => if EqOff (S ∪ T) (tw (C.sys c) e) (C.sys c) then (1 : ℂ) else 0).sum) := by
      unfold HasSimplePoleOnLogDerivSeries at hs ⊢
      have e : lw (S ∪ T) (fun x => (J.card : ℂ)⁻¹ * (J.map fun e => ps 1 (tw (C.sys c) e) x * conj (ps 1 (C.sys c) x)).sum) =
          fun x => (J.card : ℂ)⁻¹ * lw (S ∪ T) (fun x => (J.map fun e => ps 1 (tw (C.sys c) e) x * conj (ps 1 (C.sys c) x)).sum) x := by
        funext x; unfold lw; split_ifs <;> ring
      rw [e]; exact hP.smul _ _ _ _ hs
    refine L_b17.pole_congr_off (fun x hx => ?_) hsm
    have hxT : x.1 ∉ T := fun h => hx (Finset.mem_union_right _ h)
    have hre : ((GeneralLinearForms.NumberFieldPlaces.avg J (fun e => e x.1 ^ (x.2 : ℕ))).re : ℂ) = GeneralLinearForms.NumberFieldPlaces.avg J (fun e => e x.1 ^ (x.2 : ℕ)) := by
      rcases havg x.1 hxT x.2 with h | h <;> rw [h] <;> simp
    dsimp only
    rw [hre]; unfold GeneralLinearForms.NumberFieldPlaces.avg
    simp only [L_b17.ps_tw, one_mul]
    rw [Multiset.sum_map_mul_right, Multiset.sum_map_mul_right]
    ring

end GeneralLinearForms.Proofs₂.PrimeOrderPoleCount
