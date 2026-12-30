import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Deuring
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Lattice
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.NormalCover

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Rigidity Module StableReduction
open WithZero hiding map
open Finsupp (single mapDomain)

variable {k G : Type} [Field k] [Group G] [Fintype G] {n g : ℕ}

namespace StableReduction

theorem exists_of_nonspecial [CharZero k] {W : Cover G n k} (h : W.dualizing ⊓ invariants G n k ⊓ degreeLE G n k (-3) = ⊥)
    {a : Series G n k} (ha : a ∈ invariants G n k) : ∃ w ∈ W.ring, w ∈ invariants G n k ∧ a - w ∈ degreeLE G n k 1 := by
  have deg {m f} (hf : f ∈ degreeLE G n k m) : Covers.average f ∈ degreeLE G n k m := fun i l hl => by
    simp [Covers.average_apply, hf _ l hl]
  have : a ∈ W.ring.toSubmodule ⊔ degreeLE G n k 1 := by_contra fun H => by
    obtain ⟨φ, h₀, hφ⟩ := Submodule.exists_le_ker_of_notMem H
    rw [sup_le_iff] at hφ
    obtain ⟨u, hu⟩ := exists_residue_mul_eq φ hφ.2
    simp only [map_id] at hu
    have : Covers.average u = 0 := h.le ⟨⟨Covers.average_dualizing fun w hw => (hu w).trans (hφ.1 hw),
      Covers.average_mem_invariants u⟩, deg fun i l hl => by
        simpa [residue_mul_monomialAt] using (hu _).trans (hφ.2 (monomialAt_mem_degreeLE i (j := 1 - l) (by omega)))⟩
    have := congrArg residue (this ▸ Covers.average_mul u ha)
    simp only [Covers.average_apply, map_smul, map_sum, residue_group_smul, Covers.inv_card_smul_sum, hu] at this
    simp [h₀] at this
  obtain ⟨w, hw, b, hb, rfl⟩ := Submodule.mem_sup.1 this
  refine ⟨_, Covers.average_mem hw, Covers.average_mem_invariants w, ?_⟩
  rw [← Covers.average_eq ha, map_add, add_sub_cancel_left]
  exact deg hb

section invariant
variable {F : Type} [Field F] [Algebra k F] (p : G × Fin n ↪ Place k F)

def sumOfPlaces : Divisor k F := ∑ i, single (p i) 1

open Classical in
omit [Group G] in
theorem sumOfPlaces_apply (v : Place k F) : sumOfPlaces p v = if v ∈ Set.range p then 1 else 0 := by
  split_ifs with h
  · obtain ⟨i, rfl⟩ := h
    simp [sumOfPlaces, Finsupp.single_apply]
  · simp [sumOfPlaces, not_exists.1 h]

omit [Group G] in
theorem sumOfPlaces_nonneg : 0 ≤ sumOfPlaces p := Finset.sum_nonneg fun _ _ => by simp

variable [IsFunctionField k F] [MulSemiringAction G F]

theorem NormalCover.mem_sections_sum (N : NormalCover k G n F) {f : F} {m : ℕ} :
    f ∈ sections (m • sumOfPlaces N.pole) ↔ N.expand f ∈ N.cover.ring ∧ N.expand f ∈ degreeLE G n k m := by
  rw [← N.mem_sections, natCast_zsmul]
  congr! 3
  ext v
  rw [sumOfPlaces_apply, negPart_principalDivisor_apply]
  split_ifs with h
  · obtain ⟨i, rfl⟩ := h
    simp [Place.ord, N.valuation_pole]
  · simp [v.ord_nonneg_iff.2 (not_not.1 (mt (N.exists_pole v) h))]

variable [SMulCommClass G k F]

abbrev invariantSections (m : ℕ) : Submodule k F :=
  sections (m • sumOfPlaces p) ⊓ (FixedPoints.subalgebra k F G).toSubmodule

variable {p}

theorem smul_mem_sections_sum (hp : ∀ (γ : G) i, γ • p i = p (γ * i.1, i.2)) (γ : G) {f : F} {m : ℕ}
    (hf : f ∈ sections (m • sumOfPlaces p)) : γ • f ∈ sections (m • sumOfPlaces p) := by
  have mem (γ : G) {v} : v ∈ Set.range p → γ • v ∈ Set.range p := fun ⟨i, e⟩ => ⟨_, e ▸ (hp γ i).symm⟩
  refine (MulAction.surjective γ).forall.2 fun v => ?_
  have : γ • v ∈ Set.range p ↔ v ∈ Set.range p := ⟨fun h => inv_smul_smul γ v ▸ mem _ h, mem γ⟩
  classical
  rw [valuation_smul_place, inv_smul_smul, Finsupp.smul_apply, sumOfPlaces_apply, if_congr this rfl rfl, ← sumOfPlaces_apply]
  exact hf v

variable [IsAlgClosed k]

theorem finrank_invariantSections_le (hp : ∀ (γ : G) i, γ • p i = p (γ * i.1, i.2)) (s : ℕ) :
    finrank k (invariantSections p (s + 1)) ≤ finrank k (invariantSections p 1) + n * s := by
  classical
  set Z := (s + 1) • sumOfPlaces p - ∑ j, single (p (1, j)) (s : ℤ) with e
  have le : Z ≤ (s + 1) • sumOfPlaces p := sub_le_self _ (Finset.sum_nonneg fun _ _ => by simp)
  have h₁ := finrank_sections_le le
  rw [show ((s + 1) • sumOfPlaces p - Z).degree = (n * s : ℕ) by simp [e]] at h₁
  have := Submodule.finrank_sup_add_finrank_inf_eq (invariantSections p (s + 1)) (sections Z)
  have := Submodule.finrank_mono (sup_le (a := invariantSections p (s + 1)) inf_le_left (sections_mono le))
  have := Submodule.finrank_mono (s := invariantSections p (s + 1) ⊓ sections Z) (t := invariantSections p 1)
    fun f ⟨⟨h, hG⟩, hZ⟩ => ⟨fun v => ?_, hG⟩
  · omega
  by_cases hv : v ∈ Set.range p
  · obtain ⟨⟨γ, j⟩, rfl⟩ := hv
    have := hZ (p (1, j))
    rw [← hG γ⁻¹, ← valuation_smul_place, hp] at this
    simpa [e, sumOfPlaces_apply, Finsupp.single_apply] using this
  · simpa only [Finsupp.smul_apply, sumOfPlaces_apply, hv, ite_false, smul_zero] using h v

theorem NormalCover.le_finrank_invariantSections [CharZero k] (N : NormalCover k G n F)
    (h : N.cover.dualizing ⊓ invariants G n k ⊓ degreeLE G n k (-3) = ⊥) (s : ℕ) :
    finrank k (invariantSections N.pole 1) + n * s ≤ finrank k (invariantSections N.pole (s + 1)) := by
  let δ : F →ₗ[k] Fin n × Finset.Ico (-(s + 1) : ℤ) (-1) → k :=
    LinearMap.pi fun i => coeff (1, i.1) i.2 ∘ₗ N.expand.toLinearMap
  have top : (invariantSections N.pole (s + 1)).map δ = ⊤ := top_unique fun c _ => by
    obtain ⟨a, ha⟩ := exists_coeff_eq (G := G) (fun i l => if h : l ∈ _ then c (i.2, ⟨l, h⟩) else 0) (-(s + 1))
      fun i l hl => dite_eq_right (by rw [Finset.mem_Ico]; omega)
    obtain ⟨w, hw, hG, H⟩ := exists_of_nonspecial h (a := a) fun γ => Series.ext fun i l => by rw [coeff_smul, ha, ha]
    replace H (i l) (hl : l < -1) : coeff i l w = coeff i l a := (sub_eq_zero.1 ((map_sub ..).symm.trans (H i l hl))).symm
    obtain ⟨f, rfl⟩ := N.exists_expand_eq hw
    refine ⟨f, ⟨N.mem_sections_sum.2 ⟨hw, fun i l hl => ?_⟩, fun γ => N.injective ((N.expand_smul γ f).trans (hG γ))⟩,
      funext fun i => (H _ _ (Finset.mem_Ico.1 i.2.2).2).trans (by rw [ha, dite_eq_left i.2.2])⟩
    rw [H i l (by omega), ha, dite_eq_right (by rw [Finset.mem_Ico]; omega)]
  rw [← finrank_map_add_finrank_inf δ (invariantSections N.pole (s + 1)), top, add_comm]
  refine add_le_add (by simp) (Submodule.finrank_mono fun f ⟨hf, hG⟩ => ⟨⟨?_, hG⟩, funext fun i => ?_⟩)
  · exact sections_mono (nsmul_le_nsmul_left (sumOfPlaces_nonneg _) (by omega)) hf
  · exact (N.mem_sections_sum.1 hf).2 _ _ (Finset.mem_Ico.1 i.2.2).2

end invariant

variable [IsAlgClosed k] [CharZero k] {T : Trait k} {C : GaloisCurve T.K g G} {C₀ : GaloisCurve k g G}
  (r : C.Reduction T C₀)

abbrev constantReduction : ConstantReduction T C.F C₀.F := ⟨r.ring, r.reduce, r.surjective, r.reduce_const⟩

omit [Fintype G] in
theorem maps_smul (γ : G) {f : C.F} {f₀ : C₀.F} (h : (constantReduction r).Maps f f₀) :
    (constantReduction r).Maps (γ • f) (γ • f₀) := h.2 ▸ r.reduce_smul γ ⟨f, h.1⟩

omit [Fintype G] in
variable (C C₀) in
theorem genus_eq_genus : genus T.K C.F = genus k C₀.F := by have := C.genus_eq; have := C₀.genus_eq; omega

section poles
variable {r} {N₀ : NormalCover k G n C₀.F} {p : G × Fin n ↪ Place T.K C.F}
  (hs : ∀ i, (constantReduction r).point (genus_eq_genus C C₀) (p i) = N₀.pole i)
include hs

theorem mapDomain_sumOfPlaces (m : ℕ) :
    mapDomain ((constantReduction r).point (genus_eq_genus C C₀)) (m • sumOfPlaces p) = m • sumOfPlaces N₀.pole := by
  simp only [Finsupp.mapDomain_smul, sumOfPlaces, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, hs]

theorem image_sections_sum {m : ℕ} (hm : 2 * genus k C₀.F ≤ m) :
    (constantReduction r).image (sections (m • sumOfPlaces p)) = sections (m • sumOfPlaces N₀.pole) := by
  rw [← mapDomain_sumOfPlaces hs, ConstantReduction.image_sections _ _ (nsmul_nonneg (sumOfPlaces_nonneg p) m)]
  have := hm.trans (Nat.le_mul_of_pos_right m (Fintype.card_pos_iff.2 ⟨N₀.first⟩))
  zify at this
  simpa [sumOfPlaces] using this

theorem exists_regular_lift (hp : ∀ (γ : G) i, γ • p i = p (γ * i.1, i.2))
    (h : N₀.cover.dualizing ⊓ invariants G n k ⊓ degreeLE G n k (-3) = ⊥) :
    ∃ x ∈ invariantSections p 1, (constantReduction r).Maps x N₀.x := by
  refine ((constantReduction r).image_eq_of_finrank_le (M := invariantSections N₀.pole 1) ?_ ?_).ge
    ⟨N₀.mem_sections_sum.2 ⟨N₀.expand_x ▸ N₀.cover.coord_mem, N₀.mem_degreeLE.2 fun i => (N₀.valuation_pole i).le⟩, N₀.smul_x⟩
  · rintro f₀ ⟨f, ⟨hf, hG⟩, m⟩
    exact ⟨mapDomain_sumOfPlaces hs 1 ▸ m.mem_sections _ hf, fun γ => (maps_smul r γ m).unique ((hG γ).symm ▸ m)⟩
  refine Nat.le_of_add_le_add_right ((N₀.le_finrank_invariantSections h (2 * genus k C₀.F)).trans
    (le_trans ((constantReduction r).finrank_le_of_le_image ?_) (finrank_invariantSections_le hp _)))
  rintro f₀ ⟨hf, hG : ∀ γ : G, γ • f₀ = f₀⟩
  obtain ⟨f, hf, m⟩ := (image_sections_sum hs (Nat.le_succ _)).ge hf
  refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := k).2 (Fintype.card_ne_zero (α := G)))).1
    ⟨∑ γ : G, γ • f, ⟨sum_mem fun γ _ => smul_mem_sections_sum hp γ hf,
      fun γ => Finset.smul_sum.trans (Fintype.sum_equiv (.mulLeft γ) _ _ fun _ => smul_smul _ _ _)⟩, ?_⟩
  simpa [hG, Algebra.smul_def] using ConstantReduction.Maps.sum .univ fun γ : G => maps_smul r γ m

end poles

theorem exists_normalCover_specializes (N₀ : NormalCover k G n C₀.F)
    (h : N₀.cover.dualizing ⊓ invariants G n k ⊓ degreeLE G n k (-3) = ⊥) :
    ∃ N : NormalCover T.K G n C.F, (∀ i, (constantReduction r).point (genus_eq_genus C C₀) (N.pole i) = N₀.pole i) ∧
      ∀ {f f₀}, (constantReduction r).Maps f f₀ → N.expand f ∈ N.cover.ring →
        ∀ i, T.Specializes (sheet i (N.expand f)) (sheet i (N₀.expand f₀)) := by
  have hg := genus_eq_genus C C₀
  obtain ⟨p, hp, hs⟩ : ∃ p : G × Fin n ↪ Place T.K C.F, (∀ (γ : G) i, γ • p i = p (γ * i.1, i.2)) ∧
      ∀ i, (constantReduction r).point hg (p i) = N₀.pole i := by
    choose w hw using fun j => (constantReduction r).point_surjective hg (N₀.pole (1, j))
    have (i : G × Fin n) : (constantReduction r).point hg (i.1 • w i.2) = N₀.pole i := by
      rw [ConstantReduction.point_smul hg (maps_smul r i.1), hw, N₀.smul_pole, mul_one]
    exact ⟨⟨fun i => i.1 • w i.2, fun i j e => N₀.pole.injective (by simp only [← this, e])⟩,
      fun γ i => (mul_smul ..).symm, this⟩
  obtain ⟨x, ⟨hx, hG⟩, m⟩ := exists_regular_lift hs hp h
  have val {Q i} (hQ : (constantReduction r).point hg Q = N₀.pole i) : Q.valuation x = exp ((1 • sumOfPlaces p) Q) :=
    (hx Q).eq_of_not_lt fun H => by
      have := m.mem_sections hg (D := 1 • sumOfPlaces p + single Q (-1)) (fun v => by
        rcases eq_or_ne Q v with rfl | e
        · exact Place.mem_stalk_iff_lt.2 (H.trans_eq (congrArg _ (by simp)))
        · simpa [e] using hx v) (N₀.pole i)
      rw [Finsupp.mapDomain_add, mapDomain_sumOfPlaces hs, Finsupp.mapDomain_single, hQ, N₀.valuation_pole, exp_le_exp] at this
      simp [sumOfPlaces_apply] at this
  have zero {v} (hv : v ∉ Set.range p) : exp ((1 • sumOfPlaces p) v) = 1 := by
    rw [one_smul, sumOfPlaces_apply, ite_eq_right hv, exp_zero]
  obtain ⟨N, rfl, rfl⟩ := NormalCover.exists_pole_eq N₀.pos hG p hp (fun i => by simpa [sumOfPlaces_apply] using val (hs i))
    fun v hv => by_contra fun H => hv (v.valuation_le_one_iff.1 ((hx v).trans_eq (zero H)))
  refine ⟨N, hs, fun {f f₀} hm hf i => ?_⟩
  have unit (Q) (h₁ : Q ≠ N.pole i) (h₂ : (constantReduction r).point hg Q = (constantReduction r).point hg (N.pole i)) :
      Q.valuation N.x = 1 := (val (h₂.trans (hs i))).trans (zero (by rintro ⟨j, rfl⟩; rw [hs, hs] at h₂; simp_all))
  exact m.specializes hg (N.isExpansion i) (hs i ▸ N₀.isExpansion i) (by simp [N.expand_x]) (by simp [N₀.expand_x]) unit hm
    fun Q h₁ h₂ => (N.mem_ring f).1 hf Q (Q.valuation_le_one_iff.1 (unit Q h₁ h₂).le)

theorem compatible_of_ring (hn : 0 < n) {W : Cover G n T.O} {j : C.Presentation (W.map (algebraMap T.O T.K))}
    {j₀ : C₀.F →ₐ[k] Series G n k} (h : ∀ w ∈ W.ring, ∃ f f₀, (constantReduction r).Maps f f₀ ∧
      j.expand f = map (algebraMap T.O T.K) w ∧ j₀ f₀ = map (T.special : T.O →+* k) w) : r.Compatible W j j₀ := by
  rintro w ⟨p, hp, hw⟩
  obtain ⟨a, a₀, ha, h₁, h₂⟩ := h _ (W.poly_mem p)
  obtain ⟨b, b₀, hb, h₃, h₄⟩ := h _ hw
  have := (sheet (A := k) ((1 : G), (⟨0, hn⟩ : Fin n))).domain_nontrivial
  have h₀ : a₀ ≠ 0 := fun e => ((isUnit_poly hp).map _).ne_zero (h₂.symm.trans (by rw [e, map_zero]))
  obtain ⟨mem, e⟩ := (ha.inv h₀).mul hb
  refine ⟨⟨_, mem⟩, ?_, (congrArg j₀ e).trans ?_⟩
  · rw [map_mul, h₃, map_mul, ← h₁, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (ha.ne_zero h₀), map_one, one_mul]
  · rw [map_mul, h₄, map_mul, ← h₂, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h₀, map_one, one_mul]

end StableReduction

theorem GaloisCurve.Reduction.exists_model [IsAlgClosed k] [CharZero k] {T : Trait k} {C : GaloisCurve T.K g G}
    {C₀ : GaloisCurve k g G} (r : Reduction T C C₀) {W₀ : Cover G n k} (hW₀ : W₀.IsSmooth g) (j₀ : C₀.Presentation W₀) :
    ∃ (W : Cover G n T.O) (j : C.Presentation (W.map (algebraMap T.O T.K))),
      W.map (T.special : T.O →+* k) = W₀ ∧ r.Compatible W j j₀.expand := by
  obtain ⟨N₀, hj, rfl⟩ := NormalCover.exists_of_isSmooth hW₀ j₀
  obtain ⟨N, hs, H⟩ := exists_normalCover_specializes r N₀ (by simpa using hW₀.choose_spec.1.nonspecial k (.id k))
  have key {w} (hw : w ∈ N.cover.ring) (h₀ : w ≠ 0) : ∃ (c : T.K) (f : C.F) (f₀ : C₀.F), N.expand f = c • w ∧
      (constantReduction r).Maps f f₀ ∧ N.expand f ∈ N.cover.ring ∧ N₀.expand f₀ ≠ 0 := by
    obtain ⟨f, rfl⟩ := N.exists_expand_eq hw
    obtain ⟨c, f₀, m, h₀⟩ := (constantReduction r).exists_smul_maps ((map_ne_zero_iff _ N.injective).1 h₀)
    exact ⟨c, _, f₀, map_smul .., m, by simpa using N.cover.ring.smul_mem hw c, (map_ne_zero_iff _ N₀.injective).2 h₀⟩
  obtain ⟨W, e, e₀⟩ := exists_cover_of_specializes N.cover N₀.cover
    (fun w hw h₀ => by
      obtain ⟨c, f, f₀, e, m, hf, h₀⟩ := key hw h₀
      obtain ⟨d, hd⟩ := exists_mem_degreeLE (N.expand f)
      have := m.mem_sections (genus_eq_genus C C₀) (N.mem_sections_sum.2 ⟨hf, hd⟩)
      rw [mapDomain_sumOfPlaces hs, N₀.mem_sections_sum] at this
      exact ⟨c, _, this.1, h₀, e ▸ H m hf⟩)
    ((Filter.eventually_ge_atTop _).mono fun d hd w hw hm => by
      obtain ⟨f₀, rfl⟩ := N₀.exists_expand_eq hw
      obtain ⟨f, hf, m⟩ := (image_sections_sum hs hd).ge (N₀.mem_sections_sum.2 ⟨hw, hm⟩)
      rw [N.mem_sections_sum] at hf
      exact ⟨_, hf.1, hf.2, H m hf.1⟩)
  refine ⟨W, ⟨N.expand, N.expand_smul, e ▸ N.range_eq⟩, e₀, compatible_of_ring r N.pos fun w hw => ?_⟩
  rcases eq_or_ne w 0 with rfl | h₀
  · exact ⟨0, 0, ConstantReduction.maps_zero _, by simp⟩
  obtain ⟨c, f, f₀, e, m, hf, h₀⟩ := key (e ▸ W.map_mem _ hw) ((map_ne_zero_iff _ (map_generic_injective T)).2 h₀)
  obtain ⟨u, h₁, h₂⟩ := exists_map_eq_of_specializes (H m hf)
  obtain ⟨d, hd⟩ := exists_smul_eq_of_gauss_le (h₁.trans e) (h₂ ▸ h₀) fun i => (specializes_map w i).gauss_le
  obtain rfl := map_generic_injective T hd
  exact ⟨_, _, m.smul d, by simp [h₁], by simp [h₂, hj]⟩

end MainClauses.AnabelianReciprocity.Forms.Moduli
