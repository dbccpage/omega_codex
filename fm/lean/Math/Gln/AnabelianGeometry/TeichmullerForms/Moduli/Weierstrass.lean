import Gln.AnabelianGeometry.TeichmullerForms.Moduli.ConstantExtension
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Derivations
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Automorphisms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Weierstrass
open Rigidity WithZero Module
open Finsupp (single)

variable {k K F E : Type} [Field k] [Field F] [Algebra k F] [IsFunctionField k F] {v : Place k F} {f : F}

def IsPoint [IsAlgClosed k] [CharZero k] (v : Place k F) : Prop := 1 < finrank k (sections (single v (genus k F : ℤ)))

theorem mem_sections_single {m : ℤ} (hm : 0 ≤ m) :
    f ∈ sections (single v m) ↔ -m ≤ v.ord f ∧ ∀ w ≠ v, 0 ≤ w.ord f := by
  obtain rfl | h₀ := eq_or_ne f 0
  · simp [Place.ord_zero, hm]
  rw [mem_sections, or_iff_right h₀, ← and_forall_ne v]
  simp +contextual [neg_le_iff_add_nonneg]

theorem ord_const_mul (v : Place k F) {a : k} (ha : a ≠ 0) (f : F) : v.ord (algebraMap k F a * f) = v.ord f := by
  rw [Place.ord, map_mul, Valuation.IsTrivialOn.eq_one _ ha, one_mul, Place.ord]

theorem affine_mem_iff {a b c : k} (ha : a ≠ 0) :
    a * c + b ∈ finiteBranchValues k (algebraMap k F a * f + algebraMap k F b) ↔ c ∈ finiteBranchValues k f := by
  simp [finiteBranchValues, ← mul_sub, ord_const_mul _ ha]

variable [IsAlgClosed k]

theorem exists_ord_sub_pos (hf : Transcendental k f) (hv : f ∈ v.ring) : ∃ c, 0 < v.ord (f - algebraMap k F c) :=
  (v.existsUnique_value hv).exists.imp fun c hc => by
    simpa [v.valuation_eq_exp (sub_ne_zero.2 fun h : f = _ => hf (h ▸ isAlgebraic_algebraMap c))] using hc

variable [CharZero k]

theorem pluecker (n : ℕ) (V : Submodule k F) [Module.Finite k V] (hV : finrank k V = n) :
    ∃ R : Divisor k F, R.degree = n * (n - 1) * (genus k F - 1) ∧ ∀ v : Place k F, ∃ s : Finset ℤ, s.card = n ∧
      (∀ m, m ∈ s ↔ ∃ f ∈ V, f ≠ 0 ∧ v.ord f = m) ∧ ∑ m ∈ s, m = R v + ∑ i ∈ .range n, (i : ℤ) := by
  induction n generalizing V with
  | zero => exact ⟨0, by simp [Submodule.finrank_eq_zero.1 hV]⟩
  | succ n ih =>
  obtain ⟨x, hx, -⟩ := ‹IsFunctionField k F›
  obtain ⟨u, hu, h₀⟩ := V.exists_mem_ne_zero_of_ne_bot (by rintro rfl; simp at hV)
  obtain ⟨L, hL⟩ : ∃ L : F →ₗ[k] F, ∀ f, L f = derivative k x (f * u⁻¹) :=
    ⟨(derivative k x).toLinearMap ∘ₗ .mulRight k u⁻¹, fun _ => rfl⟩
  have zero (f) : L f = 0 ↔ ∃ c : k, c • u = f := by
    rw [hL, ← not_ne_iff, derivative_ne_zero_iff hx, transcendental_iff_notMem_range]
    simp [Algebra.smul_def, eq_mul_inv_iff_mul_eq₀ h₀]
  obtain ⟨R, hR, H⟩ := ih (V.map L) <| by
    have ker : LinearMap.ker (L.domRestrict V) = k ∙ ⟨u, hu⟩ := by
      ext; simp [zero, Submodule.mem_span_singleton, Subtype.ext_iff]
    have := (L.domRestrict V).finrank_range_add_finrank_ker
    rwa [LinearMap.range_domRestrict, ker, finrank_span_singleton (by simpa), hV, add_left_inj] at this
  refine ⟨R + (n + 1) • principalDivisor k u + n • canonicalDivisor k x, ?_, fun v => ?_⟩
  · simp only [map_add, map_nsmul, hR, degree_principalDivisor, degree_canonicalDivisor hx, nsmul_eq_mul]
    push_cast
    ring
  obtain ⟨s, card, hs, sum⟩ := H v
  let d := v.ord u + 1 + canonicalDivisor k x v
  have quotient {f} (hf : f ≠ 0) : v.ord (f * u⁻¹) = v.ord f - v.ord u := by
    rw [v.ord_mul hf (inv_ne_zero h₀), v.ord_inv, sub_eq_add_neg]
  have order {f} (hf : v.ord (f * u⁻¹) ≠ 0) : f ≠ 0 ∧ L f ≠ 0 ∧ v.ord (L f) + d = v.ord f := by
    have ne := left_ne_zero_of_mul (v.ne_zero_of_ord_ne_zero hf)
    have tr := v.transcendental_of_ord_ne_zero hf
    have h₁ := canonicalDivisor_apply_of_ord_ne_zero (x := f * u⁻¹) (v := v) 0 (by simpa)
    rw [canonicalDivisor_eq hx tr, map_zero, sub_zero, quotient ne, Finsupp.add_apply, principalDivisor_apply, ← hL] at h₁
    exact ⟨ne, hL f ▸ (derivative_ne_zero_iff hx).2 tr, by omega⟩
  have key (m) : m ∈ s.map (addRightEmbedding d) ↔ m ≠ v.ord u ∧ ∃ f ∈ V, f ≠ 0 ∧ v.ord f = m := by
    simp only [Finset.mem_map, hs, addRightEmbedding_apply]
    constructor
    · rintro ⟨_, ⟨_, ⟨f, hf, rfl⟩, ne, rfl⟩, rfl⟩
      obtain ⟨c, hc⟩ : ∃ c : k, v.ord ((f - c • u) * u⁻¹) ≠ 0 := by
        obtain h | h := ne_or_eq (v.ord (f * u⁻¹)) 0
        · exact ⟨0, by simpa⟩
        exact (exists_ord_sub_pos ((derivative_ne_zero_iff hx).1 (hL f ▸ ne)) (v.ord_nonneg_iff.1 h.ge)).imp
          fun c hc => by simpa [sub_mul, Algebra.smul_def, h₀] using hc.ne'
      obtain ⟨ne', -, e⟩ := order hc
      rw [map_sub, (zero _).2 ⟨c, rfl⟩, sub_zero] at e
      exact ⟨by rwa [e, ← sub_ne_zero, ← quotient ne'], _, sub_mem hf (V.smul_mem c hu), ne', e.symm⟩
    · rintro ⟨hm, f, hf, ne, rfl⟩
      obtain ⟨-, ne', e⟩ := order (f := f) (by rwa [quotient ne, sub_ne_zero])
      exact ⟨_, ⟨_, ⟨f, hf, rfl⟩, ne', rfl⟩, e⟩
  refine ⟨.cons (v.ord u) _ fun h => ((key _).1 h).1 rfl, by rw [Finset.card_cons, Finset.card_map, card], fun m => ?_, ?_⟩
  · rw [Finset.mem_cons, key]
    exact ⟨(·.elim (⟨u, hu, h₀, ·.symm⟩) And.right), fun h => (em _).imp_right (⟨·, h⟩)⟩
  · simp only [Finset.sum_cons, Finset.sum_map, addRightEmbedding_apply, Finset.sum_add_distrib, sum, d,
      Finset.sum_const, card, Finset.sum_range_succ, Finsupp.add_apply, Finsupp.smul_apply, principalDivisor_apply]
    ring

private theorem sum_ne_iff {s : Finset ℤ} {a : ℤ} (h : ∀ m ∈ s, a ≤ m) :
    ∑ m ∈ s, m ≠ ∑ i ∈ .range s.card, (a + i) ↔ ∃ m ∈ s, a + s.card ≤ m := by
  constructor
  · contrapose!
    intro h'
    have : s = .Ico a (a + s.card) :=
      Finset.eq_of_subset_of_card_le (fun m hm => Finset.mem_Ico.2 ⟨h m hm, h' m hm⟩) (by simp)
    conv_lhs => rw [this, Int.Ico_eq_finset_map]
    simp
  · rintro ⟨m, hm, le⟩
    have := Finset.sum_range_le_sum (s := s.erase m) fun m hm => h m (Finset.mem_of_mem_erase hm)
    rw [← Finset.card_erase_add_one hm] at le ⊢
    rw [Finset.sum_range_succ, ← Finset.sum_erase_add _ _ hm]
    omega

variable (k F) in
theorem exists_divisor : ∃ R : Divisor k F, R.degree = (genus k F - 1) * genus k F * (genus k F + 1) ∧
    ∀ v, IsPoint v ↔ R v ≠ 0 := by
  obtain ⟨x, hx, -⟩ := ‹IsFunctionField k F›
  obtain ⟨R, hR, H⟩ := pluecker _ _ (finrank_sections_canonicalDivisor hx)
  refine ⟨R + genus k F • canonicalDivisor k x, ?_, fun v => ?_⟩
  · rw [map_add, map_nsmul, hR, degree_canonicalDivisor hx]
    ring
  obtain ⟨s, card, hs, sum⟩ := H v
  have h₁ := sum_ne_iff (s := s) (a := -canonicalDivisor k x v) fun m hm => by
    obtain ⟨f, hf, h₀, rfl⟩ := (hs m).1 hm
    linarith [(mem_sections.1 hf).resolve_left h₀ v]
  have h₂ : sections (canonicalDivisor k x - single v (genus k F : ℤ)) ≠ ⊥ ↔
      ∃ m ∈ s, -canonicalDivisor k x v + s.card ≤ m := by
    simp only [Submodule.ne_bot_iff, hs, card]
    constructor
    · rintro ⟨f, hf, h₀⟩
      have := (mem_sections.1 hf).resolve_left h₀ v
      exact ⟨_, ⟨f, sections_mono (by simp) hf, h₀, rfl⟩, by simp at this; omega⟩
    · rintro ⟨_, ⟨f, hf, h₀, rfl⟩, le⟩
      refine ⟨f, (and_forall_ne v).1 ⟨v.mem_stalk_of_le (by simp; omega), fun w hw => ?_⟩, h₀⟩
      simpa [hw] using hf w
  have h₃ := riemannRoch hx (single v (genus k F))
  rw [← h₂, sum, card, Finset.sum_add_distrib, Ne, Ne, ← Submodule.finrank_eq_zero] at h₁
  simp only [Finset.sum_const, Finset.card_range, smul_neg, Finsupp.degree_single, IsPoint, Finsupp.add_apply,
    Finsupp.smul_apply] at h₁ h₃ ⊢
  omega

structure IsFirstFunction (v : Place k F) (f : F) : Prop where
  pole : v.ord f < 0
  le_ord : -genus k F ≤ v.ord f
  regular : ∀ w ≠ v, 0 ≤ w.ord f
  exists_affine : ∀ h, v.ord f ≤ v.ord h → (∀ w ≠ v, 0 ≤ w.ord h) → ∃ a b, h = algebraMap k F a * f + algebraMap k F b

variable (k F) in
def functions : Set F :=
  {f | (∃ v : Place k F, IsFirstFunction v f) ∧ 0 ∈ finiteBranchValues k f ∧ 1 ∈ finiteBranchValues k f}

omit [CharZero k] in
private theorem finrank_lt {l m : ℤ} (hl : 0 ≤ l) (h₁ : v.ord f < -l) (h₂ : -m ≤ v.ord f) (h : ∀ w ≠ v, 0 ≤ w.ord f) :
    finrank k (sections (single v l)) < finrank k (sections (single v m)) :=
  Submodule.finrank_lt_finrank_of_lt <| SetLike.lt_iff_le_and_exists.2 ⟨sections_mono (Finsupp.single_mono (by omega)),
    f, (mem_sections_single (by omega)).2 ⟨h₂, h⟩, fun hf => h₁.not_ge ((mem_sections_single hl).1 hf).1⟩

theorem IsFirstFunction.isPoint (h : IsFirstFunction v f) : IsPoint v := by
  have := finrank_lt le_rfl h.pole h.le_ord h.regular
  rwa [Finsupp.single_zero, finrank_sections_zero] at this

theorem IsPoint.exists_mem_functions (hg : 2 ≤ genus k F) (hv : IsPoint v) : (functions k F).Nonempty := by
  have H : ∃ m : ℕ, 1 < finrank k (sections (single v (m : ℤ))) := ⟨_, hv⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.2 <| (Nat.find_pos H).2 <| by
    rw [Nat.cast_zero, Finsupp.single_zero, finrank_sections_zero]
    exact lt_irrefl 1
  have le := Nat.find_min' H hv
  have h₁ := Nat.find_min H (m := m) (by omega)
  have h₂ := hm ▸ Nat.find_spec H
  have one (l : ℕ) : 1 ≤ sections (single v (l : ℤ)) := sections_zero.ge.trans (sections_mono (by simp))
  have low : sections 0 = sections (single v (m : ℤ)) :=
    Submodule.eq_of_le_of_finrank_le (sections_mono (by simp)) (by rw [finrank_sections_zero]; omega)
  have first (f) (hf : f ∈ sections (single v (m + 1 : ℤ))) (tr : Transcendental k f) : IsFirstFunction v f := by
    rw [transcendental_iff_notMem_range, Set.mem_range, ← Submodule.mem_one, ← sections_zero, low] at tr
    rw [mem_sections_single (by omega)] at hf tr
    have e : v.ord f = -(m + 1) := by have := mt (And.intro · hf.2) tr; omega
    refine ⟨by omega, by omega, hf.2, fun h hh regular => ?_⟩
    obtain ⟨a, ha⟩ := v.exists_sub_smul_mem_stalk (f := f) (h := h) (n := m)
      (by rw [v.valuation_eq_exp (v.ne_zero_of_ord_ne_zero (by omega)), e, neg_neg]) (v.mem_stalk_of_le (by omega))
    obtain ⟨b, hb⟩ := Submodule.mem_one.1 <| sections_zero.le <| low.ge (x := h - a • f) <| (and_forall_ne v).1
      ⟨by simpa using v.mem_stalk.1 ha, fun w hw => (w.stalk _).sub_mem (w.mem_stalk_of_le (by simp [hw, regular]))
        (Submodule.smul_mem _ _ (w.mem_stalk_of_le (by simp [hw, hf.2])))⟩
    exact ⟨a, b, by simp [hb, Algebra.smul_def]⟩
  obtain ⟨f, hf, tr⟩ := SetLike.not_le_iff_exists.1 <| mt (Submodule.finrank_mono (R := k) (M := F))
    ((finrank_sections_zero k F).trans_lt h₂).not_ge
  rw [sections_zero, Submodule.mem_one, ← Set.mem_range, ← transcendental_iff_notMem_range] at tr
  obtain ⟨c, hc, -⟩ := exists_mem_finiteBranchValues_ne hg tr 0
  obtain ⟨d, hd, ne⟩ := exists_mem_finiteBranchValues_ne hg tr c
  rw [← affine_mem_iff (b := -((d - c)⁻¹ * c)) (inv_ne_zero (sub_ne_zero.2 ne))] at hc hd
  rw [add_neg_cancel] at hc
  rw [← sub_eq_add_neg, ← mul_sub, inv_mul_cancel₀ (sub_ne_zero.2 ne)] at hd
  refine ⟨_, ⟨v, first _ (add_mem ?_ (one (m + 1) (Submodule.algebraMap_mem _))) ?_⟩, hc, hd⟩
  · exact Algebra.smul_def (d - c)⁻¹ f ▸ Submodule.smul_mem _ _ hf
  · obtain ⟨w, hw⟩ := hc
    rw [map_zero, sub_zero] at hw
    exact w.transcendental_of_ord_ne_zero (by omega)

theorem functions_nonempty (hg : 2 ≤ genus k F) : (functions k F).Nonempty := by
  obtain ⟨R, hR, H⟩ := exists_divisor k F
  obtain ⟨v, hv⟩ := Finsupp.ne_iff.1 (show R ≠ 0 by rintro rfl; simp at hR; omega)
  exact ((H v).2 hv).exists_mem_functions hg

theorem transcendental (hf : f ∈ functions k F) : Transcendental k f :=
  hf.1.elim fun v h => v.transcendental_of_ord_ne_zero h.pole.ne

variable (k F) in
theorem functions_finite : (functions k F).Finite := by
  obtain ⟨R, -, H⟩ := exists_divisor k F
  suffices ∀ (v : Place k F) (m : ℤ), {f ∈ functions k F | IsFirstFunction v f ∧ v.ord f = m}.Finite by
    refine (R.hasFiniteSupport.biUnion fun v _ => (Set.finite_Ico (-genus k F : ℤ) 0).biUnion fun m _ => this v m).subset ?_
    exact fun f hf => hf.1.elim fun v h =>
      Set.mem_biUnion ((H v).1 h.isPoint) (Set.mem_biUnion ⟨h.le_ord, h.pole⟩ ⟨hf, h, rfl⟩)
  refine fun v m => Set.not_infinite.1 fun infinite => ?_
  obtain ⟨x, hx, first, rfl⟩ := infinite.nonempty
  have finite := finite_finiteBranchValues (transcendental hx)
  refine infinite <| (finite.image2 (fun c d => (x - algebraMap k F c) / algebraMap k F (d - c)) finite).subset ?_
  rintro f ⟨⟨-, h₀, h₁⟩, h, e⟩
  obtain ⟨a, b, rfl⟩ := h.exists_affine x e.le first.regular
  have ha : a ≠ 0 := fun ha => by simpa [ha] using first.pole
  exact ⟨_, (affine_mem_iff ha).2 h₀, _, (affine_mem_iff ha).2 h₁, by simp [ha]⟩

variable (k F) in
def branchValues : Set k := ⋃ f ∈ functions k F, finiteBranchValues k f

variable (k F) in
theorem branchValues_finite : (branchValues k F).Finite :=
  (functions_finite k F).biUnion fun _ hf => finite_finiteBranchValues (transcendental hf)

theorem mapsTo_branchValues [Field K] [IsAlgClosed K] [CharZero K] [Field E] [Algebra K E] [IsFunctionField K E]
    {σ : k →+* K} {ε : F →+* E} (hσ : ∀ c, ε (algebraMap k F c) = algebraMap K E (σ c)) (hε : Function.Surjective ε) :
    Set.MapsTo σ (branchValues k F) (branchValues K E) := by
  have H := IsConstantExtension.of_surjective hσ hε
  obtain ⟨e, he⟩ := H.exists_placeEquiv hε
  have branch {f c} (h : c ∈ finiteBranchValues k f) : σ c ∈ finiteBranchValues K (ε f) :=
    h.elim fun v hv => ⟨e v, by rwa [← hσ, ← map_sub, he]⟩
  have regular (v f) : (∀ w ≠ e v, 0 ≤ w.ord (ε f)) ↔ ∀ w ≠ v, 0 ≤ w.ord f := by simp [e.surjective.forall, he]
  intro c hc
  obtain ⟨f, ⟨⟨v, h⟩, h₀, h₁⟩, hc⟩ := Set.mem_iUnion₂.1 hc
  refine Set.mem_biUnion ⟨⟨e v, he v f ▸ h.pole, ?_, (regular v f).2 h.regular, hε.forall.2 fun u le hu => ?_⟩,
    σ.map_zero ▸ branch h₀, σ.map_one ▸ branch h₁⟩ (branch hc)
  · simpa only [he, H.genus_eq] using h.le_ord
  · obtain ⟨a, b, rfl⟩ := h.exists_affine u (by rwa [he, he] at le) ((regular v u).1 hu)
    exact ⟨σ a, σ b, by simp [hσ]⟩

variable {D : Derivation ℤ F F}

theorem IsFirstFunction.isHorizontal (h : IsFirstFunction v f) (hD : KeepsPlaces k D) : IsHorizontal D v := by
  by_contra hv
  have pole := h.pole
  have key (j : ℕ) : ∃ u, v.ord u = v.ord f - j ∧ (∀ w ≠ v, 0 ≤ w.ord u) ∧
      j + 1 < finrank k (sections (single v (-v.ord u))) := by
    induction j with
    | zero =>
      have := finrank_lt le_rfl h.pole (neg_neg _).le h.regular
      exact ⟨f, by simp, h.regular, by rwa [Finsupp.single_zero, finrank_sections_zero] at this⟩
    | succ j ih =>
      obtain ⟨u, e, regular, lt⟩ := ih
      have := hD.ord_apply hv (f := u) (by omega)
      have regular (w hw) := Place.ord_nonneg_iff w |>.2 (hD w u (w.ord_nonneg_iff.1 (regular w hw)))
      exact ⟨D u, by omega, regular, Nat.lt_of_le_of_lt lt (finrank_lt (by omega) (by omega) (neg_neg _).le regular)⟩
  obtain ⟨u, e, -, lt⟩ := key (2 * genus k F)
  have := finrank_sections_of_lt (D := single v (-v.ord u))
  rw [Finsupp.degree_single] at this
  have := h.le_ord
  omega

theorem derivation_eq_zero (hD : KeepsPlaces k D) (hf : f ∈ functions k F) : D f = 0 := by
  obtain ⟨⟨v, h⟩, h₀, h₁⟩ := hf
  by_contra ne
  obtain ⟨a, b, e⟩ := h.exists_affine (D f)
    (by simpa only [v.valuation_eq_exp ne, v.valuation_eq_exp (v.ne_zero_of_ord_ne_zero h.pole.ne), exp_le_exp,
      neg_le_neg_iff] using h.isHorizontal hD f)
    fun w hw => w.ord_nonneg_iff.2 (hD w f (w.ord_nonneg_iff.1 (h.regular w hw)))
  have key {c} (hc : c ∈ finiteBranchValues k f) (zero : D (algebraMap k F c) = 0) : a * c + b = 0 := by
    obtain ⟨w, hw⟩ := hc
    have small : D (f - algebraMap k F c) - a • (f - algebraMap k F c) ∈ w.stalk (-1) := by
      refine sub_mem ((hD.valuation_le w _).trans ?_) (Submodule.smul_mem _ _ (w.mem_stalk_of_le (by omega)))
      rw [w.valuation_eq_exp (w.ne_zero_of_ord_ne_zero (by omega)), ← exp_add, exp_le_exp]
      omega
    refine by_contra fun ne => (w.mem_stalk_iff_lt.1 small).ne (.trans (congrArg _ ?_)
      (Valuation.IsTrivialOn.eq_one (v := w.valuation) _ ne))
    simp only [map_sub, map_add, map_mul, e, zero, Algebra.smul_def]
    ring
  obtain rfl : b = 0 := by simpa using key h₀
  obtain rfl : a = 0 := by simpa using key h₁
  simp [e] at ne

theorem exists_keepsPlaces (hf : Transcendental k f) {R : Type} [CommRing R] [Algebra R k] (δ : Derivation R k k)
    (h : ∀ c ∈ finiteBranchValues k f, δ c = 0) :
    ∃ D, KeepsPlaces k D ∧ ∀ c, D (algebraMap k F c) = algebraMap k F (δ c) := by
  obtain ⟨D, hD, zero⟩ := exists_derivation_apply_eq δ hf 0
  refine ⟨D, fun v u => ?_, hD⟩
  obtain hv | hv := ne_or_eq (v.ord f) 0
  · exact (isHorizontal_of_valuation_le hD hv (by simp [zero])).mem_ring
  obtain ⟨c, hc⟩ := exists_ord_sub_pos hf (v.ord_nonneg_iff.1 hv.ge)
  obtain e | lt := (Int.add_one_le_of_lt hc).eq_or_lt
  · exact derivation_mem_of_uniformizer hD e.symm (by simpa [zero, hD] using v.algebraMap_mem (δ c))
  · exact (isHorizontal_of_valuation_le hD hc.ne' (by simp [zero, hD, h c ⟨v, lt⟩])).mem_ring

end MainClauses.AnabelianReciprocity.Forms.Moduli.Weierstrass
