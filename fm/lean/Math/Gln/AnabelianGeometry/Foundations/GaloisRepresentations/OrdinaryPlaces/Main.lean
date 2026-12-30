import Gln.AnabelianGeometry.Foundations.Statements.Places.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.ConstantField
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Reduction
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.SemilinearTrace
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.CohenRingReduction

namespace PadicSections.G.AffineCurveCorrespondences

noncomputable section

open PadicSections.G.RamifiedWittVectors PadicSections.G.RamifiedWittReduction PadicSections.G.RankOneMatrixTrace PadicSections.G.ResidueFieldReduction PadicSections.G.HR

theorem placesReductionOne_holds : PlacesReductionOne := by
  intro hW1 hW2 hPc
  unfold OrdinaryCriterionOnMatrix ForallWittFrameAtPlace
  intro p l _ _ hpl ka K _ _ _ _ _ hK E a F y A ι w hE hFD hcF hPB hFm hw hEt H F₁ Φ τ δ g n hF₁ hdet hEv hg hFr
  have hp : p.Prime := Fact.out
  obtain ⟨⟨rs, hrs, -⟩, -⟩ := hPc p l hpl ka K hK ⟨F, ∅⟩ w hFD hw
  haveI := charP_w (p := p) w
  haveI : PerfectRing w p := perf_w w
  haveI : IsAlgClosed (kF (K := K) p) := FrobeniusFixedConstants.isAlgClosed_constantField hp inferInstance
  obtain ⟨-, -, h3C, h4C, -⟩ := hW1 p E (HE.Cl K) hE
  obtain ⟨-, h2w, h3w, h4w, -⟩ := hW1 p E w hE
  obtain ⟨-, -, h3k, h4k, -⟩ := hW1 p E (kF (K := K) p) hE
  obtain ⟨hOK, -, -, -, hrange, hπ, -, hφ⟩ := hFm
  obtain ⟨hwinj, hw2, -, -⟩ := hW2 p E (HE.Cl K) hE w w.subtype Subtype.val_injective
  obtain ⟨Φw, hΦw, hEv'⟩ := hEv
  have hgF₁ : g.1 ∈ F₁.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
    exact fun x hx => hg x (hF₁ hx)
  have hT := (hEv' rs hrs g n hgF₁ hFr).1
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · have := hFr.1; simp [h] at this
    · exact h
  set rdW := rd p E h3w h4w with hrdW
  set truncationReduction₂ := rd p E h3k h4k with hrdK
  set rdC := rd p E h3C h4C with hrdC
  set ρ : RamifiedWittVector p E w →+* kF (K := K) p := rs.comp rdW with hρ
  set σ : kF (K := K) p →+* kF (K := K) p := iterateFrobenius (kF (K := K) p) p a with hσdef
  set N : Matrix (Fin 2) (Fin 2) (kF (K := K) p) := Φw.map ρ with hN
  have hσ : ∀ (i : ℕ) (x : kF (K := K) p), (σ ^ i) x = iterateFrobenius (kF (K := K) p) p (a * i) x := by
    intro i; induction i with
    | zero => intro x; simp [iterateFrobenius_def]
    | succ i ih =>
      intro x
      rw [pow_succ, RingHom.mul_def, RingHom.comp_apply, ih]
      simp only [hσdef, iterateFrobenius_def]
      rw [← pow_mul, ← pow_add]
      congr 2; ring
  have f1 : ∀ z, truncationReduction₂ (wm p E rs z) = ρ z := fun z => rd_wm_eq_map_rd p E h3w h4w h3k h4k rs z
  have f2 : ∀ (i : ℕ) (x : RamifiedWittVector p E (kF (K := K) p)), truncationReduction₂ (fr p E _ (a * i) x) = (σ ^ i) (truncationReduction₂ x) := by
    intro i x; rw [hσ]; exact rd_wm_eq_map_rd p E h3k h4k h3k h4k _ x
  have f3 : ∀ z, rdW (fr p E w a z) = rdW z ^ p ^ a := by
    intro z; have := rd_wm_eq_map_rd p E h3w h4w h3w h4w (iterateFrobenius w p a) z
    rw [iterateFrobenius_def] at this; exact this
  have f4 : ∀ z, rdC (wm p E w.subtype z) = (rdW z : HE.Cl K) := fun z => rd_wm_eq_map_rd p E h3w h4w h3C h4C w.subtype z
  have hent : ∀ i j, wm p E w.subtype (Φw i j) = ι (Φ i j) := fun i j => by
    have := congrFun (congrFun hΦw i) j; simpa using this
  have hrdτ : truncationReduction₂ (τ g) = ((List.range n).map fun i => N.map (⇑(σ ^ i : _ →+* _))).prod.trace := by
    rw [← hT]
    have htr : ∀ M : Matrix (Fin 2) (Fin 2) (RamifiedWittVector p E (kF (K := K) p)), truncationReduction₂ M.trace = (M.map truncationReduction₂).trace := fun M => by
      simp [Matrix.trace, Fin.sum_univ_two, map_add]
    rw [htr]
    have hpr := map_list_prod (RingHom.mapMatrix truncationReduction₂)
      ((List.range n).map fun i => Φw.map ((fr p E _ (a * i)).comp (wm p E rs)))
    rw [RingHom.mapMatrix_apply] at hpr
    rw [hpr, List.map_map]
    congr 2
    apply List.map_congr_left
    intro i _
    ext r s
    simp only [Function.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply, RingHom.comp_apply]
    rw [f2, f1]
    rfl
  have hNdet : N.det = 0 := by
    obtain ⟨c, hc⟩ := hdet
    have e1 : wm p E w.subtype Φw.det = pw p E (HE.Cl K) * ι c := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hΦw, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hc, map_mul, hπ]
    obtain ⟨c', hc'⟩ := hw2 (ι c) ⟨_, e1⟩
    have e2 : Φw.det = pw p E w * c' := hwinj (by rw [map_mul, wittMap_uniformizer, hc', e1])
    rw [hN, ← RingHom.mapMatrix_apply, ← RingHom.map_det, e2, map_mul]
    have : ρ (pw p E w) = 0 := by
      simp only [hρ, RingHom.comp_apply]
      rw [(residue_eq_zero_iff_uniformizer_dvd p E h3w h4w _).mpr (dvd_refl _), map_zero]
    rw [this, zero_mul]
  have hfix : ∀ i j, (σ ^ n) (N i j) = N i j := by
    intro i j
    set cz := rdW (Φw i j) with hcz
    have hmem : ι (Φ i j) ∈ TeichmullerGeneratedSubring p E F.toSubfield y := by rw [← hrange]; exact ⟨_, rfl⟩
    obtain ⟨c, hcF', hcd⟩ := CO_red (p := p) E h4C F.toSubfield y hPB.1 hmem
    have hczc : (cz : HE.Cl K) = c := by
      rw [hcz, ← f4, hent]; exact residue_eq_of_uniformizer_dvd_sub_teichmuller p E h3C h4C hcd
    have hgc : g.1 c = c := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg c hcF'
    have hv1 : w.valuation (g.1 (cz : HE.Cl K) - (cz : HE.Cl K) ^ p ^ (a * n)) < 1 := hFr.2.2 _ cz.2
    rw [hczc, hgc, ← hczc] at hv1
    simp only [hN, Matrix.map_apply, hρ, RingHom.comp_apply]
    rw [hσ, iterateFrobenius_def, ← map_pow]
    rw [← sub_eq_zero, ← map_sub]
    set d : w := cz ^ p ^ (a * n) - cz with hd
    by_contra hne
    have hv2 : w.valuation ((d : HE.Cl K)) < 1 := by
      rw [hd]; push_cast; rw [Valuation.map_sub_swap]; exact hv1
    have hv3 := hrs d
    have hk : ((rs d : kF (K := K) p) : HE.Cl K) ≠ 0 := by exact_mod_cast hne
    have hv4 := valuation_of_mem_constantField w (rs d).2 hk
    have : w.valuation ((rs d : kF (K := K) p) : HE.Cl K) < 1 := by
      have e : ((rs d : kF (K := K) p) : HE.Cl K) = (d : HE.Cl K) - ((d : HE.Cl K) - (rs d : HE.Cl K)) := by ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hv2 hv3)
    rw [hv4] at this; exact lt_irrefl _ this
  set Z := Φw * Φw.map (fr p E w a) with hZ
  have hfrS : ∀ z, fr p E (HE.Cl K) a (wm p E w.subtype z) = wm p E w.subtype (fr p E w a z) := by
    intro z; unfold fr; rw [wm_wm_eq_wm_comp, wm_wm_eq_wm_comp]; congr 1
  have e2 : ∀ i j, ι ((Φ * Φ.map A.φ) i j) = wm p E w.subtype (Z i j) := by
    intro i j
    simp only [hZ, Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply, hφ, ← hfrS, hent]
  have e3 : ∀ i j, (N * N.map σ) i j = ρ (Z i j) := by
    intro i j
    simp only [hZ, hN, Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply]
    congr 1; funext k; congr 1
    simp only [hρ, RingHom.comp_apply, f3, map_pow, hσdef, iterateFrobenius_def]
  have hentry : ∀ i j, (∃ r ∈ DigitsInValuationSubring p E ι w, (Φ * Φ.map A.φ) i j * r = 1) ↔ ρ (Z i j) ≠ 0 := by
    intro i j
    constructor
    · rintro ⟨r, hr, hxr⟩
      obtain ⟨r', hr'⟩ := Subring.mem_comap.mp hr
      have : Z i j * r' = 1 := hwinj (by rw [map_mul, hr', ← e2, ← map_mul, hxr, map_one, map_one])
      have h2 : ρ (Z i j) * ρ r' = 1 := by rw [← map_mul, this, map_one]
      exact left_ne_zero_of_mul_eq_one h2
    · intro hne
      set cz := rdW (Z i j) with hcz
      have hrsne : ((rs cz : kF (K := K) p) : HE.Cl K) ≠ 0 := by exact_mod_cast hne
      have hv1 := valuation_of_mem_constantField w (rs cz).2 hrsne
      have hv2 := hrs cz
      have hvcz : w.valuation (cz : HE.Cl K) = 1 := by
        have e : (cz : HE.Cl K) = ((cz : HE.Cl K) - (rs cz : HE.Cl K)) + (rs cz : HE.Cl K) := by ring
        rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hv1]; exact hv2), hv1]
      obtain ⟨u, hu⟩ := (ValuationSubring.valuation_eq_one_iff w cz).mpr hvcz
      obtain ⟨q, hq⟩ := pw_dvd_sub_tc_rd p E h3w h4w (Z i j)
      have htc : tc p E cz * tc p E (↑u⁻¹ : w) = 1 := by rw [← ramifiedTeichmuller_mul, ← hu, Units.mul_inv, ramifiedTeichmuller_one]
      have hZu : IsUnit (Z i j) := by
        have e : Z i j = tc p E cz * (pw p E w * q * tc p E (↑u⁻¹ : w) * 1 + 1) := by
          have : Z i j = tc p E cz + pw p E w * q := by linear_combination hq
          rw [this]; linear_combination (-(pw p E w * q)) * htc
        rw [e]
        haveI := h2w
        refine (show IsUnit (tc p E cz) from ⟨⟨_, _, htc, by rw [mul_comm]; exact htc⟩, rfl⟩).mul ?_
        exact Ideal.mem_jacobson_bot.mp (IsAdicComplete.le_jacobson_bot _
          (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))) 1
      have hxnot : (Φ * Φ.map A.φ) i j ∉ Ideal.span {A.π} := by
        intro hx
        obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hx
        have e4 : wm p E w.subtype (Z i j) = pw p E (HE.Cl K) * ι t := by rw [← e2, ← ht, map_mul, hπ, mul_comm]
        obtain ⟨t', ht'⟩ := hw2 (ι t) ⟨_, e4⟩
        have e5 : Z i j = pw p E w * t' := hwinj (by rw [map_mul, wittMap_uniformizer, ht', e4])
        apply hne
        simp only [hρ, RingHom.comp_apply, e5, map_mul]
        have hz : rdW (pw p E w) = 0 := (residue_eq_zero_iff_uniformizer_dvd p E h3w h4w _).mpr (dvd_refl _)
        simp [hz]
      obtain ⟨-, -, -, hmax, hcomp, -⟩ := hOK
      obtain ⟨y', i', hi', hyi⟩ := hmax.exists_inv hxnot
      haveI := hcomp
      have hyx : IsUnit (y' * (Φ * Φ.map A.φ) i j) := by
        have e : y' * (Φ * Φ.map A.φ) i j = -i' * 1 + 1 := by linear_combination hyi
        rw [e]
        exact Ideal.mem_jacobson_bot.mp (IsAdicComplete.le_jacobson_bot _ (neg_mem hi')) 1
      obtain ⟨xu, hxu⟩ := isUnit_of_mul_isUnit_right hyx
      obtain ⟨Zu, hZu'⟩ := hZu
      refine ⟨↑xu⁻¹, ?_, by rw [← hxu, Units.mul_inv]⟩
      apply Subring.mem_comap.mpr
      refine ⟨↑Zu⁻¹, ?_⟩
      have h1 : ι (↑xu⁻¹) * ι ((Φ * Φ.map A.φ) i j) = 1 := by rw [← map_mul, ← hxu, Units.inv_mul, map_one]
      have h2 : ι ((Φ * Φ.map A.φ) i j) * wm p E w.subtype ↑Zu⁻¹ = 1 := by
        rw [e2, ← map_mul, ← hZu', Units.mul_inv, map_one]
      exact (left_inv_eq_right_inv h1 h2).symm
  rw [← residue_eq_zero_iff_uniformizer_dvd p E h3k h4k, hrdτ]
  rw [show (∃ i j, ∃ r ∈ DigitsInValuationSubring p E ι w, (Φ * Φ.map A.φ) i j * r = 1) ↔ ∃ i j, (N * N.map σ) i j ≠ 0 from
    ⟨fun ⟨i, j, h⟩ => ⟨i, j, by rw [e3]; exact (hentry i j).mp h⟩,
     fun ⟨i, j, h⟩ => ⟨i, j, (hentry i j).mpr (by rw [← e3]; exact h)⟩⟩]
  exact trace_lem N hNdet σ n hn hfix

end

end PadicSections.G.AffineCurveCorrespondences
