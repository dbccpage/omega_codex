import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.MinorOnSupport
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceMinorEstimates
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW
variable {k : Fld} [NumberField k] [IsCMField k]

def phi (w : RamanujanSelberg.Pl k) : RamanujanSelberg.Ad k →+* w.adicCompletion k :=
  { toFun := fun a => a.2 w, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }

theorem det_cpt {N : ℕ} (w : RamanujanSelberg.Pl k) (x : RamanujanSelberg.G k N) : (cpt w x).val.det = (x.val.det).2 w :=
  (RingHom.map_det (phi w) x.val).symm

theorem det_bar (g : GlobalChoices k) {N : ℕ} (x : RamanujanSelberg.G k N) : (g.bar x).val.det = g.c x.val.det :=
  (RingHom.map_det g.c.toRingHom x.val).symm

theorem norm_minor (g : GlobalChoices k) (hC2 : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(g.c x).2 w‖ = ‖x.2 (conjOf w)‖)
    {r : ℕ} (a : RamanujanSelberg.G k r) (w : RamanujanSelberg.Pl k) : ‖(cpt w (g.bar a)).val.det‖ = localAbsDet a (conjOf w) := by
  rw [det_cpt, det_bar, hC2, localAbsDet, det_cpt]

theorem q_pos (w : RamanujanSelberg.Pl k) : 0 < RamanujanSelberg.q w := by
  unfold RamanujanSelberg.q
  exact_mod_cast Nat.pos_of_ne_zero (by rw [_root_.Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot)

def pi (w : RamanujanSelberg.Pl k) : {w : RamanujanSelberg.Pl k // Chosen w} :=
  if h : Chosen w then ⟨w, h⟩ else ⟨conjOf w, (ArtinGaloisProofs.g1true.chosen_or w).resolve_left h⟩

theorem pi_eq (w : RamanujanSelberg.Pl k) (v : {w : RamanujanSelberg.Pl k // Chosen w}) : pi w = v ↔ w = v.1 ∨ w = conjOf v.1 := by
  constructor
  · intro h
    unfold pi at h
    split_ifs at h with hc
    · exact Or.inl (congrArg Subtype.val h)
    · right
      have := congrArg (fun x : {w : RamanujanSelberg.Pl k // Chosen w} => conjOf x.1) h
      simp only [ArtinGaloisProofs.g1true.conjOf_conjOf] at this
      exact this
  · rintro (rfl | rfl)
    · unfold pi; rw [dif_pos v.2]
    · by_cases hc : Chosen (conjOf v.1)
      · unfold pi; rw [dif_pos hc]
        exact Subtype.ext (ArtinGaloisProofs.g1true.conjOf_of_chosen v.2 hc)
      · unfold pi; rw [dif_neg hc]
        exact Subtype.ext (ArtinGaloisProofs.g1true.conjOf_conjOf v.1)

theorem prod_group (T : Finset (RamanujanSelberg.Pl k)) (hT : ∀ w ∈ T, conjOf w ∈ T) (f : RamanujanSelberg.Pl k → ℝ) :
    ∏ w ∈ T, f w = ∏ v ∈ T.subtype Chosen, (if conjOf v.1 ≠ v.1 then f v.1 * f (conjOf v.1) else f v.1) := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := pi) (t := T.subtype Chosen) (fun w hw => ?_) f]
  · apply Finset.prod_congr rfl
    intro v hv
    have hv1 : v.1 ∈ T := Finset.mem_subtype.mp hv
    have exists_place_above₆ : T.filter (fun w => pi w = v) = {v.1, conjOf v.1} := by
      ext w
      rw [Finset.mem_filter, pi_eq, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl)
        · exact ⟨hv1, Or.inl rfl⟩
        · exact ⟨hT _ hv1, Or.inr rfl⟩
    rw [exists_place_above₆]
    by_cases hsp : conjOf v.1 ≠ v.1
    · rw [if_pos hsp, Finset.prod_pair (Ne.symm hsp)]
    · rw [if_neg hsp]
      have e : conjOf v.1 = v.1 := not_not.mp hsp
      rw [e, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.prod_singleton]
  · rw [Finset.mem_subtype]
    unfold pi
    split_ifs
    · exact hw
    · exact hT w hw

theorem Q_eq (t : ValuationSlice k) : t.Q = ∏ v ∈ t.support, RamanujanSelberg.q v.1 ^ t v := rfl

theorem Q_pos (t : ValuationSlice k) : 0 < t.Q := by
  rw [Q_eq]; exact Finset.prod_pos fun v _ => zpow_pos (q_pos v.1) _

theorem quot_bound (g : GlobalChoices k) {r : ℕ} (hC2 : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(g.c x).2 w‖ = ‖x.2 (conjOf w)‖)
    (a : RamanujanSelberg.G k r) (t : ValuationSlice k) (hs : ∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v)) (L : ℕ) (hL : 0 < L) (Y : ℝ)
    (hY : ∀ T : Finset (RamanujanSelberg.Pl k), (∀ w ∈ T, conjOf w ∈ T) → (∀ w, (L : 𝓞 k) ∈ w.asIdeal → w ∈ T) →
      ∏ w ∈ T, ‖(cpt w (g.bar a)).val.det‖ ≤ Y) : Y⁻¹ ≤ t.Q := by
  have hLf : {w : RamanujanSelberg.Pl k | (L : 𝓞 k) ∈ w.asIdeal}.Finite := by
    have hne : Ideal.span {(L : 𝓞 k)} ≠ 0 := by
      rw [_root_.Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hL.ne'
    refine (Ideal.finite_factors hne).subset fun w hw => ?_
    simp only [Set.mem_setOf_eq] at hw ⊢
    exact Ideal.dvd_span_singleton.mpr hw
  set T0 : Finset (RamanujanSelberg.Pl k) := t.support.image (fun v => v.1) ∪ hLf.toFinset with hT0
  set T : Finset (RamanujanSelberg.Pl k) := T0 ∪ T0.image conjOf with hTdef
  have hT : ∀ w ∈ T, conjOf w ∈ T := by
    intro w hw
    rw [hTdef, Finset.mem_union, Finset.mem_image] at hw ⊢
    rcases hw with h | ⟨w', h, rfl⟩
    · exact Or.inr ⟨w, h, rfl⟩
    · left; rwa [ArtinGaloisProofs.g1true.conjOf_conjOf]
  have hTL : ∀ w, (L : 𝓞 k) ∈ w.asIdeal → w ∈ T := by
    intro w hw
    rw [hTdef, Finset.mem_union]; left
    rw [hT0, Finset.mem_union]; right
    exact hLf.mem_toFinset.mpr hw
  have h1 := hY T hT hTL
  have h2 : ∏ w ∈ T, ‖(cpt w (g.bar a)).val.det‖ = ∏ w ∈ T, localAbsDet a w := by
    rw [Finset.prod_congr rfl (fun w _ => norm_minor g hC2 a w)]
    exact Finset.prod_nbij' conjOf conjOf (fun w hw => hT w hw) (fun w hw => hT w hw)
      (fun w _ => ArtinGaloisProofs.g1true.conjOf_conjOf w) (fun w _ => ArtinGaloisProofs.g1true.conjOf_conjOf w) (fun w _ => rfl)
  obtain ⟨VT, hVT⟩ : ∃ VT : Finset (places k).V, VT = T.subtype Chosen := ⟨_, rfl⟩
  have h3 : ∏ w ∈ T, localAbsDet a w = ∏ v ∈ VT, avF a v := by
    rw [prod_group T hT, hVT]
    refine Finset.prod_congr rfl fun v _ => ?_
    unfold avF
    by_cases h : conjOf v.1 ≠ v.1
    · rw [if_pos h, if_pos (show (places k).split v from h)]
    · rw [if_neg h, if_neg (show ¬ (places k).split v from h)]
  have hsub : t.support ⊆ VT := by
    rw [hVT]
    intro v hv
    refine Finset.mem_subtype.mpr ?_
    rw [hTdef, Finset.mem_union]; left
    rw [hT0, Finset.mem_union]; left
    exact Finset.mem_image_of_mem _ hv
  have h4 : ∏ v ∈ VT, avF a v = (t.Q)⁻¹ := by
    rw [Finset.prod_congr rfl (fun v _ => hs v), ← Finset.prod_subset hsub, Q_eq, ← Finset.prod_inv_distrib]
    · exact Finset.prod_congr rfl fun v _ => zpow_neg _ _
    · intro v _ hv
      rw [Finsupp.notMem_support_iff.mp hv, neg_zero, zpow_zero]
  rw [h2, h3, h4] at h1
  have := inv_anti₀ (inv_pos.mpr (Q_pos t)) h1
  rwa [inv_inv] at this

end ArtinGaloisProofs.SliceMinorEstimates
