import Mathlib
section
open Filter Topology
open scoped ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.HomogeneousDataLemmas
theorem tube {H X : Type} [TopologicalSpace H] [TopologicalSpace X] (m : H → X → X)
    (hm : Continuous fun p : H × X => m p.1 p.2) (e : H) (he : ∀ p, m e p = p) {f : X → ℂ}
    (hl : IsLocallyConstant f) {S : Set X} (hS : IsCompact S) :
    ∃ W ∈ 𝓝 e, ∀ u ∈ W, ∀ p ∈ S, f (m u p) = f p := by
  have l3 : IsLocallyConstant fun q : H × X => f (m q.1 q.2) - f q.2 :=
    (hl.comp_continuous hm).sub (hl.comp_continuous continuous_snd)
  have ho : IsOpen ((fun q : H × X => f (m q.1 q.2) - f q.2) ⁻¹' {0}) := l3.isOpen_fiber 0
  obtain ⟨u, w, hu, hw, h1, h2, h3⟩ := generalized_tube_lemma (isCompact_singleton (x := e)) hS ho
    (fun q hq => by
      obtain ⟨a, b⟩ := q
      have : a = e := hq.1
      subst this
      simp [he])
  refine ⟨u, hu.mem_nhds (h1 rfl), fun x hx p hp => ?_⟩
  have := h3 (Set.mk_mem_prod hx (h2 hp))
  simpa [sub_eq_zero] using this
theorem stabOpen {H X : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace X]
    (m : H → X → X) (hm : Continuous fun p : H × X => m p.1 p.2) (h1 : ∀ p, m 1 p = p)
    (hmul : ∀ u v p, m (u * v) p = m u (m v p)) {f : X → ℂ} (hl : IsLocallyConstant f)
    (hc : HasCompactSupport f) : ∃ U : Subgroup H, IsOpen (U : Set H) ∧ ∀ u ∈ U, ∀ p, f (m u p) = f p := by
  obtain ⟨W, hW, h⟩ := tube m hm 1 h1 hl hc.isCompact
  let U : Subgroup H :=
    { carrier := {u | ∀ p, f (m u p) = f p}
      mul_mem' := fun {a b} ha hb p => by rw [hmul, ha, hb]
      one_mem' := fun p => by rw [h1]
      inv_mem' := fun {a} ha p => by
        have := ha (m a⁻¹ p)
        rw [← hmul, mul_inv_cancel, h1] at this
        exact this.symm }
  refine ⟨U, ?_, fun u hu => hu⟩
  have hW' : W ∩ W⁻¹ ∈ 𝓝 (1 : H) := inter_mem hW (inv_mem_nhds_one H hW)
  refine Subgroup.isOpen_of_mem_nhds U (Filter.mem_of_superset hW' fun u hu p => ?_)
  by_cases hp : p ∈ tsupport f
  · exact h u hu.1 p hp
  · by_cases hq : m u p ∈ tsupport f
    · have := h u⁻¹ hu.2 _ hq
      rw [← hmul, inv_mul_cancel, h1] at this
      exact this.symm
    · rw [image_eq_zero_of_notMem_tsupport hp, image_eq_zero_of_notMem_tsupport hq]
theorem reps {A : Type} [TopologicalSpace A] (s : Setoid A) (ho : ∀ a, IsOpen {x | s.r a x}) {C : Set A}
    (hC : IsCompact C) : ∃ R : Finset A, ∀ a ∈ C, ∃ g ∈ R, s.r g a ∧ ∀ g' ∈ R, s.r g' a → g' = g := by
  classical
  obtain ⟨t, -, ht⟩ := hC.elim_nhds_subcover (fun a => {x | s.r a x})
    fun a _ => (ho a).mem_nhds (s.refl' a)
  let o : A → A := fun a => Quotient.out (Quotient.mk s a)
  have oo : ∀ a, s.r (o a) a := fun a => Quotient.mk_out (s := s) a
  refine ⟨t.image o, fun a ha => ?_⟩
  obtain ⟨b, hb, hab⟩ : ∃ b ∈ t, s.r b a := by simpa using ht ha
  refine ⟨o b, Finset.mem_image_of_mem _ hb, s.trans' (oo b) hab, fun g' hg' h' => ?_⟩
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hg'
  have : Quotient.mk s c = Quotient.mk s b :=
    Quotient.sound (s.trans' (s.symm' (oo c)) (s.trans' h' (s.symm' hab)))
  simp only [o, this]
theorem psum {A W : Type} (F : A → W → ℂ) (e : A → A → ℂ) (R : Finset A)
    (h1 : ∀ g a w, e g a ≠ 0 → F a w = e g a * F g w)
    (h2 : ∀ a w, F a w ≠ 0 → ∃ g ∈ R, e g a ≠ 0 ∧ ∀ g' ∈ R, e g' a ≠ 0 → g' = g) (a : A) (w : W) :
    F a w = ∑ g ∈ R, e g a * F g w := by
  classical
  by_cases h : F a w = 0
  · rw [h]
    refine (Finset.sum_eq_zero fun g _ => ?_).symm
    by_cases hg : e g a = 0
    · rw [hg, zero_mul]
    · rw [← h1 g a w hg, h]
  · obtain ⟨g, hg, h3, h4⟩ := h2 a w h
    rw [Finset.sum_eq_single_of_mem g hg fun b hb hne => ?_, ← h1 g a w h3]
    by_contra h5
    exact hne (h4 b hb (left_ne_zero_of_mul h5))
def ec {G : Type} [Group G] (H : Subgroup G) (c : G → ℂ) (g a : G) : ℂ :=
  open Classical in if g⁻¹ * a ∈ H then conj (c (g⁻¹ * a)) else 0
structure IsOpenCompactCharacter {G : Type} [Group G] [TopologicalSpace G] (H : Subgroup G) (c : G → ℂ) : Prop where
  op : IsOpen (H : Set G)
  cpt : IsCompact (H : Set G)
  mul : ∀ a ∈ H, ∀ b ∈ H, c (a * b) = c a * c b
  one : ∀ᶠ a in 𝓝 1, c a = 1
section ty
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G} {c : G → ℂ} (t : IsOpenCompactCharacter H c)
include t
theorem IsOpenCompactCharacter.ne {a : G} (ha : a ∈ H) : c a ≠ 0 := fun h => by
  have e := t.mul a ha a⁻¹ (inv_mem ha)
  rw [mul_inv_cancel, t.one.self_of_nhds, h, zero_mul] at e
  exact one_ne_zero e
theorem inv_mul_mem_of_cosetCharacter_ne_zero {g a : G} (h : ec H c g a ≠ 0) : g⁻¹ * a ∈ H := by
  classical
  by_contra h'
  exact h (by simp [ec, h'])
theorem ec_ne_zero_of_inv_mul_mem {g a : G} (h : g⁻¹ * a ∈ H) : ec H c g a ≠ 0 := by
  classical
  simpa [ec, h] using t.ne h
theorem cosetCharacter_mul_right {g a j : G} (hj : j ∈ H) : ec H c g (a * j) = conj (c j) * ec H c g a := by
  classical
  have e : g⁻¹ * (a * j) = g⁻¹ * a * j := by group
  unfold ec
  rw [e]
  by_cases h : g⁻¹ * a ∈ H
  · rw [if_pos (mul_mem h hj), if_pos h, t.mul _ h _ hj, map_mul, mul_comm]
  · rw [if_neg h, if_neg (fun h' => h (by simpa using mul_mem h' (inv_mem hj))), mul_zero]
theorem isLocallyConstant_ec (g : G) : IsLocallyConstant (ec H c g) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have h1 : ∀ᶠ u in 𝓝 (1 : G), u ∈ H ∧ c u = 1 := Filter.Eventually.and (t.op.mem_nhds (one_mem H)) t.one
  have h2 : Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
    have : Continuous fun y => x⁻¹ * y := continuous_const.mul continuous_id
    simpa using this.tendsto x
  filter_upwards [h2.eventually h1] with y hy
  have := cosetCharacter_mul_right t (g := g) (a := x) hy.1
  rw [hy.2] at this
  simpa using this
theorem hasCompactSupport_ec [T2Space G] (g : G) : HasCompactSupport (ec H c g) := by
  refine HasCompactSupport.intro (t.cpt.image (continuous_const.mul continuous_id : Continuous fun h => g * h)) fun x hx => ?_
  by_contra h
  exact hx ⟨g⁻¹ * x, inv_mul_mem_of_cosetCharacter_ne_zero t h, by simp⟩
end ty
end CyclicBaseChange.E.S.HomogeneousDataLemmas
end
end
section
open Filter Topology
open scoped ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.HomogeneousDataLemmas
variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V]
def el (L : AddSubgroup V) (ξ x : V) : ℂ := open Classical in if x - ξ ∈ L then 1 else 0
theorem sub_mem_of_cosetIndicator_ne_zero {L : AddSubgroup V} {ξ x : V} (h : el L ξ x ≠ 0) : x - ξ ∈ L := by
  classical
  by_contra h'
  exact h (by simp [el, h'])
theorem el_ne_zero_of_sub_mem {L : AddSubgroup V} {ξ x : V} (h : x - ξ ∈ L) : el L ξ x ≠ 0 := by
  classical
  simp [el, h]
theorem isLocallyConstant_el {L : AddSubgroup V} (lo : IsOpen (L : Set V)) (ξ : V) : IsLocallyConstant (el L ξ) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have h2 : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
    have : Continuous fun y : V => y - x := continuous_id.sub continuous_const
    simpa using this.tendsto x
  filter_upwards [h2.eventually (lo.mem_nhds (zero_mem L))] with y hy
  classical
  have e : y - ξ = (x - ξ) + (y - x) := by abel
  have : y - ξ ∈ L ↔ x - ξ ∈ L := by rw [e]; exact L.add_mem_cancel_right hy
  simp only [el, this]
theorem hasCompactSupport_el {L : AddSubgroup V} (lc : IsCompact (L : Set V)) (ξ : V) : HasCompactSupport (el L ξ) := by
  refine HasCompactSupport.intro (lc.image (f := fun h => ξ + h) (continuous_const.add continuous_id)) fun x hx => ?_
  by_contra h
  exact hx ⟨x - ξ, sub_mem_of_cosetIndicator_ne_zero h, by show ξ + (x - ξ) = x; abel⟩
theorem exists_eq_sum_cosetCharacter_mul {H : Subgroup G} {c : G → ℂ} (t : IsOpenCompactCharacter H c) {W : Type} (Φ : G → W → ℂ) {C : Set G} (hC : IsCompact C)
    (hs : ∀ a w, Φ a w ≠ 0 → a ∈ C) (he : ∀ j ∈ H, ∀ a w, Φ (a * j) w = conj (c j) * Φ a w) :
    ∃ R : Finset G, ∀ a w, Φ a w = ∑ g ∈ R, ec H c g a * Φ g w := by
  classical
  let s : Setoid G := ⟨fun a b => a⁻¹ * b ∈ H, ⟨fun a => by simp [one_mem], fun {a b} h => by
    simpa using inv_mem h, fun {a b c} h h' => by simpa [mul_assoc] using mul_mem h h'⟩⟩
  have ho : ∀ a, IsOpen {x | s.r a x} := fun a =>
    t.op.preimage (continuous_const.mul continuous_id : Continuous fun x => a⁻¹ * x)
  obtain ⟨R, hR⟩ := reps s ho hC
  refine ⟨R, fun a w => psum Φ (ec H c) R (fun g a w h => ?_) (fun a w h => ?_) a w⟩
  · have hm := inv_mul_mem_of_cosetCharacter_ne_zero t h
    have e : ec H c g a = conj (c (g⁻¹ * a)) := by simp [ec, hm]
    rw [e, ← he _ hm]; simp
  · obtain ⟨g, hg, h1, h2⟩ := hR a (hs a w h)
    exact ⟨g, hg, ec_ne_zero_of_inv_mul_mem t h1, fun g' hg' h3 => h2 g' hg' (inv_mul_mem_of_cosetCharacter_ne_zero t h3)⟩
theorem exists_eq_sum_cosetIndicator_mul {L : AddSubgroup V} (lo : IsOpen (L : Set V)) {W : Type} (Φ : V → W → ℂ) {C : Set V} (hC : IsCompact C)
    (hs : ∀ a w, Φ a w ≠ 0 → a ∈ C) (he : ∀ u ∈ L, ∀ a w, Φ (a + u) w = Φ a w) :
    ∃ R : Finset V, ∀ a w, Φ a w = ∑ g ∈ R, el L g a * Φ g w := by
  classical
  let s : Setoid V := ⟨fun a b => b - a ∈ L, ⟨fun a => by simp [zero_mem], fun {a b} h => by
    simpa using neg_mem h, fun {a b c} h h' => by simpa using add_mem h' h⟩⟩
  have ho : ∀ a, IsOpen {x | s.r a x} := fun a =>
    lo.preimage (continuous_id.sub continuous_const : Continuous fun x => x - a)
  obtain ⟨R, hR⟩ := reps s ho hC
  refine ⟨R, fun a w => psum Φ (el L) R (fun g a w h => ?_) (fun a w h => ?_) a w⟩
  · have hm := sub_mem_of_cosetIndicator_ne_zero h
    have e : el L g a = 1 := by simp [el, hm]
    rw [e, one_mul]
    have := he _ hm g w
    rwa [add_sub_cancel] at this
  · obtain ⟨g, hg, h1, h2⟩ := hR a (hs a w h)
    exact ⟨g, hg, el_ne_zero_of_sub_mem h1, fun g' hg' h3 => h2 g' hg' (sub_mem_of_cosetIndicator_ne_zero h3)⟩
variable {H₁ H₂ : Subgroup G} {c₁ c₂ : G → ℂ} {L : AddSubgroup V} {F : G × G × V × V → ℂ}
theorem decomp (hF : HasCompactSupport F) (t₁ : IsOpenCompactCharacter H₁ c₁) (t₂ : IsOpenCompactCharacter H₂ c₂) (lo : IsOpen (L : Set V))
    (e₁ : ∀ j ∈ H₁, ∀ a b x y, F (a * j, b, x, y) = conj (c₁ j) * F (a, b, x, y))
    (e₂ : ∀ j ∈ H₂, ∀ a b x y, F (a, b * j, x, y) = conj (c₂ j) * F (a, b, x, y))
    (i₃ : ∀ u ∈ L, ∀ a b x y, F (a, b, x + u, y) = F (a, b, x, y))
    (i₄ : ∀ u ∈ L, ∀ a b x y, F (a, b, x, y + u) = F (a, b, x, y)) :
    ∃ I : Finset (G × G × V × V), (∀ t ∈ I, F t ≠ 0) ∧ ∀ a b x y, F (a, b, x, y) =
      ∑ t ∈ I, F t * ec H₁ c₁ t.1 a * ec H₂ c₂ t.2.1 b * el L t.2.2.1 x * el L t.2.2.2 y := by
  classical
  have hc := hF.isCompact
  have ts : ∀ {p}, F p ≠ 0 → p ∈ tsupport F := fun h => subset_tsupport _ h
  obtain ⟨R₁, h₁⟩ := exists_eq_sum_cosetCharacter_mul t₁ (fun a (w : G × V × V) => F (a, w)) (hc.image continuous_fst)
    (fun a w h => ⟨_, ts h, rfl⟩) (fun j hj a w => e₁ j hj a w.1 w.2.1 w.2.2)
  obtain ⟨R₂, h₂⟩ := exists_eq_sum_cosetCharacter_mul t₂ (fun b (w : G × V × V) => F (w.1, b, w.2)) (hc.image (continuous_fst.comp continuous_snd))
    (fun a w h => ⟨_, ts h, rfl⟩) (fun j hj a w => e₂ j hj w.1 a w.2.1 w.2.2)
  obtain ⟨R₃, h₃⟩ := exists_eq_sum_cosetIndicator_mul lo (fun x (w : G × G × V) => F (w.1, w.2.1, x, w.2.2))
    (hc.image (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    (fun a w h => ⟨_, ts h, rfl⟩) (fun j hj a w => i₃ j hj w.1 w.2.1 a w.2.2)
  obtain ⟨R₄, h₄⟩ := exists_eq_sum_cosetIndicator_mul lo (fun y (w : G × G × V) => F (w.1, w.2.1, w.2.2, y))
    (hc.image (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    (fun a w h => ⟨_, ts h, rfl⟩) (fun j hj a w => i₄ j hj w.1 w.2.1 w.2.2 a)
  refine ⟨(R₁ ×ˢ R₂ ×ˢ R₃ ×ˢ R₄).filter fun t => F t ≠ 0, fun t ht => (Finset.mem_filter.1 ht).2, fun a b x y => ?_⟩
  rw [Finset.sum_filter_of_ne fun t _ h => left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h)))]
  simp only [Finset.sum_product]
  rw [h₁ a (b, x, y)]
  refine Finset.sum_congr rfl fun g₁ _ => ?_
  rw [h₂ b (g₁, x, y), Finset.mul_sum]
  refine Finset.sum_congr rfl fun g₂ _ => ?_
  rw [h₃ x (g₁, g₂, y), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [h₄ y (g₁, g₂, ξ), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  ring
theorem exists_pure_tensor_decomposition (hF : HasCompactSupport F) (t₁ : IsOpenCompactCharacter H₁ c₁) (t₂ : IsOpenCompactCharacter H₂ c₂) (lo : IsOpen (L : Set V))
    (lc : IsCompact (L : Set V))
    (e₁ : ∀ j ∈ H₁, ∀ a b x y, F (a * j, b, x, y) = conj (c₁ j) * F (a, b, x, y))
    (e₂ : ∀ j ∈ H₂, ∀ a b x y, F (a, b * j, x, y) = conj (c₂ j) * F (a, b, x, y))
    (i₃ : ∀ u ∈ L, ∀ a b x y, F (a, b, x + u, y) = F (a, b, x, y))
    (i₄ : ∀ u ∈ L, ∀ a b x y, F (a, b, x, y + u) = F (a, b, x, y))
    (nd : G → ℝ) (r : Fin 2 → ℝ) (n₁ : ∀ g, ∀ j ∈ H₁, nd (g * j) = nd g) (n₂ : ∀ g, ∀ j ∈ H₂, nd (g * j) = nd g)
    (hr : ∀ t, F t ≠ 0 → nd t.1 = r 0 ∧ nd t.2.1 = r 1) :
    ∃ (m : ℕ) (p : Fin m → Fin 2 → G → ℂ) (q : Fin m → Fin 2 → V → ℂ),
      (∀ a i, (IsLocallyConstant (p a i) ∧ HasCompactSupport (p a i)) ∧ IsLocallyConstant (q a i) ∧ HasCompactSupport (q a i)) ∧
      (∀ x, F x = ∑ a, p a 0 x.1 * p a 1 x.2.1 * q a 0 x.2.2.1 * q a 1 x.2.2.2) ∧
      (∀ a i g, p a i g ≠ 0 → nd g = r i) ∧
      (∀ a, ∀ j ∈ H₁, ∀ g, p a 0 (g * j) = conj (c₁ j) * p a 0 g) ∧
      (∀ a, ∀ j ∈ H₂, ∀ g, p a 1 (g * j) = conj (c₂ j) * p a 1 g) := by
  classical
  obtain ⟨I, hI, hs⟩ := decomp hF t₁ t₂ lo e₁ e₂ i₃ i₄
  let f : Fin I.card → G × G × V × V := fun a => (I.equivFin.symm a).1
  have fI : ∀ a, f a ∈ I := fun a => (I.equivFin.symm a).2
  refine ⟨I.card, fun a => ![fun g => F (f a) * ec H₁ c₁ (f a).1 g, ec H₂ c₂ (f a).2.1],
    fun a => ![el L (f a).2.2.1, el L (f a).2.2.2], fun a i => ?_, fun x => ?_, fun a i g h => ?_, fun a j hj g => ?_, fun a j hj g => ?_⟩
  · fin_cases i
    · exact ⟨⟨(IsLocallyConstant.const _).mul (isLocallyConstant_ec t₁ _), (hasCompactSupport_ec t₁ _).mul_left⟩, isLocallyConstant_el lo _, hasCompactSupport_el lc _⟩
    · exact ⟨⟨isLocallyConstant_ec t₂ _, hasCompactSupport_ec t₂ _⟩, isLocallyConstant_el lo _, hasCompactSupport_el lc _⟩
  · obtain ⟨a, b, x, y⟩ := x
    rw [hs a b x y, ← Finset.sum_coe_sort I]
    refine (Fintype.sum_equiv I.equivFin _ _ fun t => ?_)
    simp [f]
  · have hf := hr _ (hI _ (fI a))
    fin_cases i
    · have h' : ec H₁ c₁ (f a).1 g ≠ 0 := right_ne_zero_of_mul h
      have e : g = (f a).1 * ((f a).1⁻¹ * g) := by group
      show nd g = r 0
      rw [e, n₁ _ _ (inv_mul_mem_of_cosetCharacter_ne_zero t₁ h')]; exact hf.1
    · have h' : ec H₂ c₂ (f a).2.1 g ≠ 0 := h
      have e : g = (f a).2.1 * ((f a).2.1⁻¹ * g) := by group
      show nd g = r 1
      rw [e, n₂ _ _ (inv_mul_mem_of_cosetCharacter_ne_zero t₂ h')]; exact hf.2
  · show F (f a) * ec H₁ c₁ (f a).1 (g * j) = conj (c₁ j) * (F (f a) * ec H₁ c₁ (f a).1 g)
    rw [cosetCharacter_mul_right t₁ hj]; ring
  · exact cosetCharacter_mul_right t₂ hj
end CyclicBaseChange.E.S.HomogeneousDataLemmas
end
end
