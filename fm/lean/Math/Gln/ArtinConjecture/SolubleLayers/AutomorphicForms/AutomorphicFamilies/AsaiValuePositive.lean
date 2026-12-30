import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.AsaiPositivity.Pole
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.AsaiPositivity.InertPlaces
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.AsaiPositivity.Series
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.EulerProductResidue
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.MinimumModulus
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.Existence
namespace ArtinSoluble.X.Fr
open NumberField Filter ArtinGalois.AsaiFamilyMasses ArtinGalois.AW.Places ArtinGalois.PW ArtinGaloisProofs.a12_as
open ArtinSoluble.X.A12.Norm (above)
open scoped Classical

theorem Pos.eq_of_dat {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {v : (places k).V} {s t : Multiset ℂ} (c : s.card = t.card)
    (h : ∀ p : (places k).P, pl p = v → wOf p = v.1 →
      (s.map (· ^ deg p)).sum / (√(deg p * nm p) : ℂ) = (-1) ^ deg p * ((t.map (· ^ deg p)).sum / (√(deg p * nm p) : ℂ))) : s = t.map (-1 * ·) :=
  AutomorphicRepresentationsGL.psum_inj fun m => by
    obtain rfl | pos := m.eq_zero_or_pos
    · simp [c]
    let p : (places k).P := ⟨(v, false, ⟨m, pos⟩), by simp⟩
    have a : 0 < deg p := pos
    have b := placeNorm_pos₃ (placeNormCount_holds k) p
    simp only [Multiset.map_map, Function.comp, mul_pow, Multiset.sum_map_mul_left]
    exact (div_left_inj' (Complex.ofReal_ne_zero.2 (by positivity))).1 ((h p rfl rfl).trans (mul_div_assoc' ..))

set_option maxHeartbeats 400000 in
theorem AsPos'_holds (cen : ArtinGalois.BaseChangeLemmaOfInputs.CenInf) (b41 : SatakeBoundAndDual) (twa : AsaiSignTwistExists) : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.AsPos' := by
  intro shape I _ _ _ _ _ _ hAs k _ _ k' L K _ _ hS T gc hk n Tw _ hN i τ π M
  have fl : τ.1 ∈ Tw.Floor i.1 := let ⟨_, _, e⟩ := i.2.2; (e.le τ.2.1).1
  have ax : (base T).toPlaces.HasBoundedNormMultiplicity := placeNormCount_holds k
  have out {w} (m : w ∉ above (PlacesOfRealSubfield Tw)) := A12.Norm.Res.notMem_S (Tw := Tw) le_rfl m
  have out' (p : (places k).P) (m : pl p ∉ PlacesOfRealSubfield Tw) := (A12.Norm.Res.notMem_iff p).2 m
  have shp := shape k Tw n _ hk hN _ fl
  have val (p : (base T).P) (m : pl (B := places k) p ∉ PlacesOfRealSubfield Tw) :
      (W0 T Tw n gc).dat π p = ((satAt Tw τ.1 (wOf p)).map (· ^ deg p)).sum / (√(deg p * nm p) : ℂ) :=
    (M.2 p m).trans (congrArg (· / _) (ArtinGaloisProofs.g1true.trace_eq_satake_power_sum shape hk T Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩ hN i τ p (out (out' p m))))
  have zero (p : (base T).P) (m : pl (B := places k) p ∈ PlacesOfRealSubfield Tw) : (W0 T Tw n gc).dat π p = 0 := if_pos m
  obtain ⟨f, hf⟩ := id fl
  obtain ⟨α, one, eq, g, d, ne, hg⟩ := A12.Norm.Res.pole (above (PlacesOfRealSubfield Tw)) I f (hf.1.1.trans hN) (t := satAt Tw τ.1) fun w m =>
    ⟨by rw [show satAt Tw τ.1 w = τ.1 ⟨w, out m⟩ from dif_pos _]; exact hf.2.2.1 ⟨w, out m⟩, (shp w (out m)).1⟩
  have D := A12.Norm.Res.D_eq (Sg := PlacesOfRealSubfield Tw) (α := α) (a := (base T).dat π) fun p m =>
    (if_neg m).symm.trans ((val p m).trans (by rw [eq _ (out' p m), Multiset.map_map]; rfl))
  have bd (p) : ‖(W0 T Tw n gc).dat π p‖ ≤ (2 * n + 1) * (nm p : ℝ) ^ (-(1 / 2) : ℝ) := by
    by_cases m : pl (B := places k) p ∈ PlacesOfRealSubfield Tw
    · rw [zero p m, norm_zero]; positivity
    have := placeNorm_pos₃ ax p
    rw [val p m, eq _ (out' p m), Multiset.map_map, Finset.sum_map_val, norm_div, Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div₀ (by positivity) ((norm_sum_le ..).trans (by simp [one _ (out' p m)])) (by positivity)
      (Real.sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.2 p.1.2.2.2)))
  have sd : st ((W0 T Tw n gc).dat π) = (W0 T Tw n gc).dat π := funext fun p => by
    have e : pl (B := places k) (bar p :) ∈ PlacesOfRealSubfield Tw ↔ pl (B := places k) p ∈ PlacesOfRealSubfield Tw := .of_eq (congrArg _ (place_bar₃ p))
    by_cases m : pl (B := places k) p ∈ PlacesOfRealSubfield Tw
    · rw [st, zero p m, zero _ (e.2 m), map_zero]
    obtain ⟨a, b, -⟩ := shp _ (out (out' p m))
    rw [st, val p m, val _ (e.not.2 m), deg_bar, placeNorm_bar₂, show wOf (bar p :) = _ from (ArtinGaloisProofs.a12_b41.wOf_bar p).1, b, map_div₀, Complex.conj_ofReal,
      map_multiset_sum, Multiset.map_map, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun z m => by simp [Complex.inv_eq_conj (a z m)]
  have hF (c) : IsAs (W0 T Tw n gc) c π (AsC (W0 T Tw n gc) c π) := by
    have h := (hAs k k' L K hS T gc hk Tw n c π).1
    rw [show AsC (W0 T Tw n gc) c π = h.choose from dif_pos h]; exact h.choose_spec
  have neg : -1 / (((base T).rank π : ℝ) ^ 2 + 1) < 0 := div_neg_of_neg_of_pos (by simp) (by positivity)
  refine Pos.deriv_pos ax (inSum_holds k) bd neg hF d sd ne (fun u h => (hg _ (by simpa using h)).trans (congrArg₂ _ (add_sub_cancel_right u 1) (D u).symm)) ?_
  obtain ⟨w, P : Finset (base T).V, hw⟩ := twa k k' L K hS T gc hk
  obtain ⟨π', rk, -, tw⟩ := (hw _).choose_spec π le_rfl
  obtain ⟨ρ, U, c, sat⟩ := centralExponent_zero_holds cen k _ π'.out.2
  obtain ⟨S₀, β, hβ, H⟩ := Pos.asai (Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield k) k) π'.out.1.pos c
  obtain ⟨S', S, sub, br⟩ := bridge T gc Tw n I b41 hk π' ρ U sat S₀ β hβ
  obtain ⟨F, x, dF, eF, per⟩ := H S' sub
  obtain ⟨C, hC⟩ := dat_bound T gc Tw n b41 hk ((base T).rank π')
  have θ : 0 < th ((base T).rank π') := by unfold th; positivity
  refine Pos.eq_zero ax (inSum_holds k) bd neg hF dF (S := P ∪ S) (x := x) (by_contra fun ne => ?_)
    (exS_diff ax (P \ S) 1 _ C _ fun p => (norm_off_le S _ p).trans (hC π' le_rfl p)).fun_neg.cexp θ fun u a b => ?_
  swap
  · obtain ⟨A, h, e⟩ := eF (1 + 2 * u) (by simp; linarith only [a, b])
    rw [Apm_neg_one_eq_Apm_one_twist _ _ (twOf w) (fun p h => if_neg h) (twOf_bar w) (twist_off T gc Tw n P (P ∪ S) Finset.subset_union_left w π π' tw) u,
      Apm_off_union_eq_mul_exp ax (inSum_holds k) _ C _ θ (hC π' le_rfl) P S 1 u (by linarith only [a]), e, br u a A h, add_sub_cancel_left, mul_assoc]
  have ine : ∃ᶠ v : (places k).V in cofinite, conjOf v.1 = v.1 := frequently_cofinite_iff_infinite.2 <|
    (frequently_cofinite_iff_infinite.1 (Pos.inert k)).preimage (f := fun v : (places k).V => v.1)
      fun w (h : _ = _) => ⟨⟨w, by rw [Chosen, h]; exact irrefl _⟩, rfl⟩
  obtain ⟨v, ine, p1, ⟨vP, vS⟩, sph⟩ := (ine.and_eventually ((ch_injective₃.tendsto_cofinite.eventually (per ne)).and
    ((P.eventually_cofinite_notMem.and (PlacesOfRealSubfield Tw).eventually_cofinite_notMem).and (Subtype.val_injective.tendsto_cofinite.eventually π'.out.2.1)))).exists
  obtain ⟨he, p1⟩ := p1 v.1 (by simp [plOv_ch_eq_pair_conjOf, ine])
  have r : roots π'.out.1 v.1 = AutomorphicRepresentationsGL.ms (β v.1) := (dif_pos sph).trans ((sat _ _ sph.choose_spec).2.symm.trans (AutomorphicTensorProduct.sat_of_hecke he))
  have o : v.1 ∉ above (PlacesOfRealSubfield Tw) := out' ⟨(v, false, 1), by simp⟩ vS
  obtain ⟨nrm, -, l⟩ := shp _ (out o)
  obtain ⟨l, hl⟩ := l ine
  have card : (satAt Tw τ.1 v.1).card = 2 * n + 1 := by rw [eq _ o, Multiset.card_map]; exact Fintype.card_fin _
  have key := Pos.eq_of_dat (v := v) (s := roots π'.out.1 v.1) (t := satAt Tw τ.1 v.1)
    (by rw [r, card, Multiset.card_map]; exact (Fintype.card_fin _).trans (rk.trans M.1)) fun p a b => by
      subst a
      rw [← b]
      refine Eq.trans (b := normalizedPowerSumDatum π'.out.1 p) (by rw [normalizedPowerSumDatum, nm, Nat.cast_pow, b]; rfl) ?_
      exact (tw p vP).trans (congrArg₂ (· ^ deg p * ·) (if_neg (not_not.2 ine)) ((if_neg vS).symm.trans (val p vS)))
  have l0 (j) : l j ≠ 0 := norm_ne_zero_iff.1 ((nrm _ (hl ▸ Multiset.mem_add.2 (.inr (Multiset.mem_sum.2 ⟨j, by simp⟩)))).trans_ne one_ne_zero)
  rw [← r, key] at p1
  simp only [neg_one_mul, Multiset.prod_map_neg, card] at p1
  norm_num [hl, Multiset.prod_sum, l0, pow_succ] at p1

theorem asaiValue_pos : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.AsaiPositivityForLocalData := fun _ _ _ _ c _ b t _ => AsPos'_holds c b t

end ArtinSoluble.X.Fr
