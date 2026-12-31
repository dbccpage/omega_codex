import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.VirtualRestriction.GaloisOrbitSums
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.IntermediateStatements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InvariantMultiplierVirtual
open ArtinGalois.Pair ArtinGalois.Aut

variable {M : Type} [Field M] [NumberField M]

theorem one_val {ξ : RamanujanSelberg.Form M} (hn : ξ.n = 1) (hs : Sph ξ.φ) :
    ∀ᶠ v : RamanujanSelberg.Pl M in cofinite, ∃ z : ℂ, z ≠ 0 ∧ ∀ m, cuspFormDatum ξ v m = z ^ m := by
  filter_upwards [hs] with v hv
  obtain ⟨a, ha⟩ := hv
  obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 (ha.1.trans hn)
  have h0 := ArtinGaloisProofs.WeakTransferDataEquality.sat_zero ξ.cusp.ne ha
  refine ⟨z, fun e => h0 (by simp [e]), fun m => ?_⟩
  rw [cuspFormDatum, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ ha]
  simp [ps]

theorem twist_pow (hT : ArtinGalois.InducedDatumApproximation.Tw) {ξ f : RamanujanSelberg.Form M} (hn : ξ.n = 1) (hs : Sph ξ.φ) (hf : Sph f.φ) (k : ℕ) :
    ∃ g : RamanujanSelberg.Form M, Sph g.φ ∧ EqAtAlmostAllPlaces (cuspFormDatum g) (cuspFormDatum ξ ^ k * cuspFormDatum f) := by
  induction k with
  | zero => exact ⟨f, hf, ae_of_eq (by rw [pow_zero, one_mul])⟩
  | succ k ih =>
    obtain ⟨g, hg, e⟩ := ih
    obtain ⟨g', hg', -, e'⟩ := (hT M).1 g ξ hg hs hn
    exact ⟨g', hg', ae_trans e' (ae_trans (ae_mul e (ae_refl _)) (ae_of_eq (by rw [pow_succ]; ring)))⟩

theorem near_pow {ξ f g f' g' : RamanujanSelberg.Form M} (hn : ξ.n = 1) (hs : Sph ξ.φ) {k : ℕ}
    (hg : EqAtAlmostAllPlaces (cuspFormDatum g) (cuspFormDatum ξ ^ k * cuspFormDatum f)) (hg' : EqAtAlmostAllPlaces (cuspFormDatum g') (cuspFormDatum ξ ^ k * cuspFormDatum f')) :
    Near g g' ↔ Near f f' := by
  refine ⟨fun h => ?_, fun h => ae_trans hg (ae_trans (ae_mul (ae_refl _) h) (ae_symm hg'))⟩
  filter_upwards [ae_trans (ae_symm hg) (ae_trans h hg'), one_val hn hs] with v e ⟨z, z0, hz⟩ m hm
  have := e m hm
  simp only [Pi.mul_apply, Pi.pow_apply, hz] at this
  exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ z0)) this

theorem cancel (hT : ArtinGalois.InducedDatumApproximation.Tw) (hS : ArtinGalois.BaseChangeIntermediate.VirtualStrongMultiplicityOne) {ξ η : RamanujanSelberg.Form M} (hξn : ξ.n = 1) (hξ : Sph ξ.φ)
    (hηn : η.n = 1) (hη : Sph η.φ) (hne : ∀ N : ℕ, 0 < N → ¬ EqAtAlmostAllPlaces (cuspFormDatum ξ ^ N) (cuspFormDatum η ^ N))
    {b : Dat M} (hb : IsVirtualSum b) (h : EqAtAlmostAllPlaces ((cuspFormDatum ξ - cuspFormDatum η) * b) 0) : EqAtAlmostAllPlaces b 0 := by
  obtain ⟨r, f, n, hf, eb⟩ := hb
  set c : Fin r → ℤ := fun i => ∑ j with Near (f i) (f j), n j with hc
  by_cases hz : ∀ i, c i = 0
  · have hne' : ∀ i, (Finset.univ.filter fun j => Near (f i) (f j)).Nonempty := fun i => ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ae_refl _⟩⟩
    set ρ : Fin r → Fin r := fun i => (Finset.univ.filter fun j => Near (f i) (f j)).min' (hne' i) with hρ
    have sp : ∀ i, Near (f i) (f (ρ i)) := fun i => (Finset.mem_filter.1 (Finset.min'_mem _ (hne' i))).2
    have same : ∀ i j, Near (f i) (f j) → ρ i = ρ j := by
      intro i j e
      have : (Finset.univ.filter fun l => Near (f i) (f l)) = Finset.univ.filter fun l => Near (f j) (f l) :=
        Finset.filter_congr fun l _ => ⟨fun e' => ae_trans (ae_symm e) e', fun e' => ae_trans e e'⟩
      simp only [hρ, this]
    refine ae_trans eb ?_
    have e1 : EqAtAlmostAllPlaces (fun v m => ∑ i, (n i : ℂ) * cuspFormDatum (f i) v m) (∑ i, (n i : Dat M) * cuspFormDatum (f (ρ i))) :=
      ae_trans (ae_of_eq (b := ∑ i, (n i : Dat M) * cuspFormDatum (f i)) (by funext v m; simp))
        (ae_sum _ fun i _ => ae_mul (ae_refl _) (sp i))
    refine ae_trans e1 (ae_of_eq ?_)
    rw [← Finset.sum_fiberwise Finset.univ ρ]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finset.sum_congr rfl (g := fun i => (n i : Dat M) * cuspFormDatum (f j)) fun i hi => by rw [(Finset.mem_filter.1 hi).2],
      ← Finset.sum_mul, ← Int.cast_sum]
    rcases (Finset.univ.filter fun i => ρ i = j).eq_empty_or_nonempty with e | ⟨i, hi⟩
    · simp [e]
    · have hi' : ρ i = j := (Finset.mem_filter.1 hi).2
      have : (Finset.univ.filter fun l => ρ l = j) = Finset.univ.filter fun l => Near (f i) (f l) :=
        Finset.filter_congr fun l _ => ⟨fun e => ae_trans (sp i) (by rw [hi', ← e]; exact ae_symm (sp l)),
          fun e => (same i l e).symm.trans hi'⟩
      rw [this, show (∑ l with Near (f i) (f l), n l) = 0 from hz i]
      simp
  · exfalso
    push Not at hz
    obtain ⟨i0, hi0⟩ := hz
    have eqk : ∀ k : ℕ, EqAtAlmostAllPlaces (cuspFormDatum ξ ^ k * b) (cuspFormDatum η ^ k * b) := by
      intro k
      induction k with
      | zero => exact ae_refl _
      | succ k ih =>
        have h1 : EqAtAlmostAllPlaces (cuspFormDatum ξ * b) (cuspFormDatum η * b) := by
          filter_upwards [h] with v e m hm
          have := e m hm
          simp only [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply, sub_mul, sub_eq_zero] at this
          exact this
        exact ae_trans (ae_of_eq (by rw [pow_succ]; ring)) (ae_trans (ae_mul (ae_refl (cuspFormDatum ξ)) ih)
          (ae_trans (ae_of_eq (by ring)) (ae_trans (ae_mul (ae_refl (cuspFormDatum η ^ k)) h1) (ae_of_eq (by rw [pow_succ]; ring)))))
    have step : ∀ k : ℕ, ∃ j, EqAtAlmostAllPlaces (cuspFormDatum ξ ^ k * cuspFormDatum (f i0)) (cuspFormDatum η ^ k * cuspFormDatum (f j)) := by
      intro k
      choose g hg eg using fun i => twist_pow hT hξn hξ (hf i) k
      choose g' hg' eg' using fun i => twist_pow hT hηn hη (hf i) k
      by_contra hno
      push Not at hno
      have z : EqAtAlmostAllPlaces (fun v m => ∑ i : Fin (r + r), (Fin.append (fun i => (n i : ℂ)) (fun i => -(n i : ℂ)) i) *
          cuspFormDatum (Fin.append g g' i) v m) 0 := by
        filter_upwards [eqk k, eb, eventually_all.2 eg, eventually_all.2 eg'] with v e1 e2 e3 e4 m hm
        have := e1 m hm
        simp only [Pi.mul_apply, Pi.pow_apply, e2 m hm, Finset.mul_sum] at this
        simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, neg_mul, Finset.sum_neg_distrib, Pi.zero_apply]
        rw [← sub_eq_add_neg, sub_eq_zero]
        simp only [e3 _ m hm, e4 _ m hm, Pi.mul_apply, Pi.pow_apply]
        calc _ = _ := Finset.sum_congr rfl fun i _ => by ring
          _ = _ := this
          _ = _ := Finset.sum_congr rfl fun i _ => by ring
      have hall : ∀ i, Sph (Fin.append g g' i).φ := fun i => by
        induction i using Fin.addCases with
        | left i => rw [Fin.append_left]; exact hg i
        | right i => rw [Fin.append_right]; exact hg' i
      have := hS M (r + r) _ _ hall z (Fin.castAdd r i0)
      rw [Finset.sum_filter, Fin.sum_univ_add] at this
      simp only [Fin.append_left, Fin.append_right] at this
      have no : ∀ j, ¬ Near (g i0) (g' j) := fun j e =>
        hno j (ae_trans (ae_symm (eg i0)) (ae_trans e (eg' j)))
      simp only [no, if_false, Finset.sum_const_zero, add_zero, near_pow hξn hξ (eg i0) (eg _)] at this
      rw [← Finset.sum_filter, ← Int.cast_sum] at this
      exact hi0 (by exact_mod_cast this)
    choose j hj using step
    obtain ⟨k, k', hne', he⟩ := Finite.exists_ne_map_eq_of_infinite j
    wlog hlt : k < k' generalizing k k'
    · exact this k' k (Ne.symm hne') he.symm (by omega)
    obtain ⟨d, rfl⟩ : ∃ d, k' = k + (d + 1) := ⟨k' - k - 1, by omega⟩
    refine hne ((d + 1) * (f i0).n) (Nat.mul_pos d.succ_pos (f i0).pos) ?_
    filter_upwards [hj k, he ▸ hj (k + (d + 1)), one_val hξn hξ, one_val hηn hη, hf i0] with v e e' ⟨a, a0, ha⟩ ⟨b', b0, hb'⟩
      ⟨A, hA⟩ m hm
    have hA0 := ArtinGaloisProofs.WeakTransferDataEquality.sat_zero (f i0).cusp.ne hA
    have hp : ∀ l, 0 < l → ps (A.map (a ^ (d + 1) * ·)) l = ps (A.map (b' ^ (d + 1) * ·)) l := by
      intro l hl
      have hps : ∀ c : ℂ, ps (A.map (c * ·)) l = c ^ l * ps A l := fun c => by
        simp only [ps, Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_left]
      have v1 := e l hl
      have v2 := e' l hl
      simp only [Pi.mul_apply, Pi.pow_apply, ha, hb'] at v1 v2
      rw [show cuspFormDatum (f i0) v l = ps A l by rw [cuspFormDatum, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ hA]] at v1 v2
      rw [hps, hps]
      have ne : (a ^ l) ^ k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ a0)
      refine mul_left_cancel₀ ne ?_
      rw [pow_add ((a ^ l)) k, pow_add ((b' ^ l)) k] at v2
      calc _ = (a ^ l) ^ k * (a ^ l) ^ (d + 1) * ps A l := by rw [← pow_mul, ← pow_mul, mul_comm (d + 1) l]; ring
        _ = (b' ^ l) ^ k * (b' ^ l) ^ (d + 1) * cuspFormDatum (f (j k)) v l := v2
        _ = (b' ^ l) ^ (d + 1) * ((a ^ l) ^ k * ps A l) := by rw [v1]; ring
        _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm (d + 1) l]; ring
    have z : ∀ c : ℂ, c ≠ 0 → (0 : ℂ) ∉ A.map (c ^ (d + 1) * ·) := fun c hc hm' => by
      obtain ⟨x, hx, hx'⟩ := Multiset.mem_map.1 hm'
      rcases mul_eq_zero.1 hx' with e | e
      · exact pow_ne_zero _ hc e
      · exact hA0 (e ▸ hx)
    have := congrArg Multiset.prod (ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (z a a0) (z b' b0) hp)
    rw [Multiset.prod_map_mul, Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.map_const',
      Multiset.prod_replicate, Multiset.prod_replicate, hA.1] at this
    have h2 := mul_right_cancel₀ (Multiset.prod_ne_zero hA0) this
    rw [← pow_mul, ← pow_mul] at h2
    simp only [Pi.pow_apply, ha, hb']
    rw [← pow_mul, ← pow_mul, mul_comm m, pow_mul, pow_mul b', h2]

end ArtinGaloisProofs.InvariantMultiplierVirtual
