import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.PrincipalSeries.Kirillov
import Gln.ArtinConjecture.SolubleLayers.Algebra.JacquetLemma.Main
noncomputable section
open Filter Topology Pointwise
namespace ArtinSoluble.ClassicalResults.PS
open Jacquet
set_option linter.unusedSectionVars false
variable {G C V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field C] [CharZero C] [AddCommGroup V] [Module C V]
  (ρ : Representation C G V) (ev : G → V →ₗ[C] C) (B : Subgroup G)

structure IsInd : Prop where
  smooth : ∀ v, IsLocallyConstant (ρ · v)
  right : ∀ x g v, ev x (ρ g v) = ev (x * g) v
  left : ∀ b ∈ B, ∃ c, ∀ x v, ev (b * x) v = c * ev x v
  inj : ∀ v, (∀ x, ev x v = 0) → v = 0
  cut : ∀ S : Set G, (∀ᶠ y in 𝓝 1, ∀ x, x * y ∈ S ↔ x ∈ S) → (∀ b ∈ B, ∀ x, b * x ∈ S ↔ x ∈ S) → ∀ v, ∃ w, ∀ x, ev x w = S.indicator (ev · v) x
  closed : IsClosed (B : Set G)
  cocompact : ∃ Ω, IsCompact Ω ∧ ∀ x : G, ∃ b ∈ B, b * x ∈ Ω

def Same (H : Subgroup G) (x y : G) : Prop := ∃ b ∈ B, ∃ h ∈ H, y = b * x * h

variable {ρ ev B} {H H' : Subgroup G} {x y z b : G} {v : V} {Z : Set G}

theorem Same.symm : Same B H x y → Same B H y x := by simp only [Same, ← DoubleCoset.eq]; exact .symm
theorem Same.trans : Same B H x y → Same B H y z → Same B H x z := by simp only [Same, ← DoubleCoset.eq]; exact .trans
theorem Same.mono (le : H ≤ H') : Same B H x y → Same B H' x y := fun ⟨b, hb, h, hh, e⟩ => ⟨b, hb, h, le hh, e⟩
theorem Same.left (h : b ∈ B) : Same B H x (b * x) := ⟨b, h, 1, one_mem _, by simp⟩
theorem Same.right (h : b ∈ H) : Same B H x (x * b) := ⟨1, one_mem _, b, h, by simp⟩
theorem Same.rfl : Same B H x x := ⟨1, one_mem _, 1, one_mem _, by simp⟩

theorem Same.nhds (hZ : ∀ x ∈ Z, ∀ y, Same B H x y → y ∈ Z) (s : Same B H x y) (h : ∀ᶠ z in 𝓝 y, z ∈ Z → Same B H y z) :
    ∀ᶠ z in 𝓝 x, z ∈ Z → Same B H y z := by
  obtain ⟨b, hb, u, hu, e⟩ := s
  filter_upwards [(Continuous.tendsto' (f := (b * · * u)) (by fun_prop) x y e.symm).eventually h] with z h hz
  have : Same B H z (b * z * u) := ⟨b, hb, u, hu, Eq.refl _⟩
  exact (h (hZ z hz _ this)).trans this.symm

namespace IsInd
variable (I : IsInd ρ ev B)
include I

theorem zero (s : Same B H x y) (fx : ∀ h ∈ H, ρ h v = v) (h : ev x v = 0) : ev y v = 0 := by
  obtain ⟨b, hb, u, hu, rfl⟩ := s
  obtain ⟨c, hc⟩ := I.left b hb
  rw [← I.right, fx u hu, hc, h, mul_zero]

theorem isClosed (hH : IsCompact (H : Set G)) (x : G) : IsClosed {y | Same B H x y} := by
  convert (I.closed.mul_right_of_isCompact (isCompact_singleton (x := x))).mul_right_of_isCompact hH using 1
  exact Set.ext fun _ => DoubleCoset.mem_doubleCoset.symm

theorem finite (hH : IsCompact (H : Set G)) (v : V) : (Set.range (ρ.comp H.subtype · v)).Finite :=
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH
  ((I.smooth v).comp_continuous (f := H.subtype) continuous_subtype_val).range_finite

theorem mean (hH : IsCompact (H : Set G)) (v : V) : ∃ a, (∀ P : Submodule C V, (∀ h ∈ H, ρ h v - v ∈ P) → a - v ∈ P) ∧ (∀ h ∈ H, ρ h a = a) ∧
    (∀ x, ev x a ≠ 0 → ∃ y, Same B H y x ∧ ev y v ≠ 0) ∧ ∀ x, ev x v ≠ 0 → (∀ h ∈ H, ev (x * h) v ≠ 0 → ev (x * h) v = ev x v) → ev x a ≠ 0 := by
  classical
  obtain ⟨s, hs⟩ := (I.finite hH v).exists_finset
  replace hs w : w ∈ s ↔ ∃ h ∈ H, ρ h v = w := by simp [hs]
  have mem : v ∈ s := (hs v).2 ⟨1, one_mem _, by simp⟩
  refine ⟨(s.card : C)⁻¹ • ∑ w ∈ s, w, fun P hP => mean_sub_mem ⟨v, mem⟩ (by simpa [hs]), fun h hh => ?_, fun x => ?_, fun x a b => ?_⟩ <;>
    rw [map_smul, map_sum]
  · refine congrArg _ (sum_self (ρ.apply_bijective h).1 fun w hw => ?_)
    obtain ⟨k, hk, rfl⟩ := (hs w).1 hw
    exact (hs _).2 ⟨h * k, mul_mem hh hk, by simp⟩
  · intro n
    obtain ⟨w, hw, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul n)
    obtain ⟨k, hk, rfl⟩ := (hs w).1 hw
    exact ⟨_, (Same.right hk).symm, I.right _ _ _ ▸ n⟩
  · rw [← Finset.sum_filter_ne_zero, Finset.sum_eq_card_nsmul (b := ev x v) (by simpa [hs, I.right] using b)]
    exact smul_ne_zero (by simpa using Finset.ne_empty_of_mem mem) (smul_ne_zero (Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨mem, a⟩)) a)

variable [LocallyCompactSpace G] {U : ℤ → Subgroup G} (mono : Monotone U) (cpt : ∀ m, IsCompact (U m : Set G)) {s : Finset G}
include mono cpt

theorem baire (cl : IsClosed Z) (ne : Z.Nonempty) (hZ : ∀ m, ∀ x ∈ Z, ∀ y, Same B (U m) x y → y ∈ Z) (cov : ∀ z ∈ Z, ∃ w ∈ s, ∃ m, Same B (U m) w z) :
    ∃ w ∈ s, ∀ᶠ m in atTop, ∀ᶠ z in 𝓝 w, z ∈ Z → Same B (U m) w z := by
  have := cl.locallyCompactSpace; have := ne.to_subtype
  obtain ⟨⟨w, m⟩, x, hx⟩ := nonempty_interior_of_iUnion_of_closed (f := fun i : s × ℤ => {z : Z | Same B (U i.2) i.1 z})
    (fun i => (I.isClosed (cpt _) _).preimage continuous_subtype_val)
    (Set.iUnion_eq_univ_iff.2 fun z => let ⟨w, hw, m, h⟩ := cov z z.2; ⟨(⟨w, hw⟩, m), h⟩)
  have a : Same B (U m) w x := interior_subset (s := {z : Z | Same B (U m) w z}) hx
  have b := eventually_nhdsWithin_iff.1 ((eventually_nhds_subtype_iff Z x (Same B (U m) w)).1 (mem_interior_iff_mem_nhds.1 hx))
  exact ⟨w, w.2, (eventually_ge_atTop m).mono fun n le => (a.nhds (hZ m) (b.mono fun z h hz => a.symm.trans (h hz))).mono
    fun z h hz => (a.trans (h hz)).mono (mono le)⟩

theorem exists_gens (cl : IsClosed Z) (hZ : ∀ m, ∀ x ∈ Z, ∀ y, Same B (U m) x y → y ∈ Z) (cov : ∀ z ∈ Z, ∃ w ∈ s, ∃ m, Same B (U m) w z)
    (P : Submodule C V) (hP : ∀ m, ∀ u ∈ U m, ∀ v, ρ u v - v ∈ P) (van : ∀ v, (∀ z ∈ Z, ev z v = 0) → v ∈ P) :
    ∃ t : Finset V, t.card ≤ s.card ∧ P ⊔ .span C t = ⊤ := by
  classical
  induction s using Finset.strongInduction generalizing Z P with | H s ih
  rcases Z.eq_empty_or_nonempty with rfl | ne
  · exact ⟨∅, by simp, top_unique fun v _ => Submodule.mem_sup_left (van v (by simp))⟩
  obtain ⟨w, hw, op⟩ := I.baire mono cpt cl ne hZ cov
  let Z' := {z ∈ Z | ∀ m, ¬ Same B (U m) w z}
  have near x (hx : x ∉ Z') : ∃ m, ∀ᶠ z in 𝓝 x, z ∈ Z → Same B (U m) w z := by
    by_cases c : x ∈ Z
    · obtain ⟨n, hn⟩ := not_forall_not.1 fun h => hx ⟨c, h⟩
      obtain ⟨m, le, h⟩ := ((eventually_ge_atTop n).and op).exists
      exact ⟨m, (hn.mono (mono le)).symm.nhds (hZ m) h⟩
    · exact ⟨0, mem_of_superset (cl.compl_mem_nhds c) fun _ a b => (a b).elim⟩
  have avg v (hv : ∀ z ∈ Z', ev z v = 0) : ∀ᶠ m in atTop, ∃ a, a - v ∈ P ∧ (∀ h ∈ U m, ρ h a = a) ∧ ∀ z ∈ Z, ¬ Same B (U m) w z → ev z a = 0 := by
    obtain ⟨Ω, hΩ, red⟩ := I.cocompact
    obtain ⟨n, hn⟩ := hΩ.elim_directed_cover (fun m => {x | ∀ᶠ z in 𝓝 x, ev z v ≠ 0 → z ∈ Z → Same B (U m) w z}) (fun _ => isOpen_setOf_eventually_nhds)
      (fun x _ => Set.mem_iUnion.2 <| by
        by_cases c : x ∈ Z'
        · exact ⟨0, ((I.smooth v).eventually_eq x).mono fun z e n => (n (by simpa [I.right, hv x c] using congrArg (ev 1) e)).elim⟩
        · exact (near x c).imp fun _ h => h.mono fun _ h _ => h)
      (Monotone.directed_le fun _ _ le _ h => Eventually.mono h fun _ h a b => (h a b).mono (mono le))
    filter_upwards [eventually_ge_atTop n] with m le
    obtain ⟨a, h1, h2, h3, -⟩ := I.mean (cpt m) v
    refine ⟨a, h1 P fun h hh => hP m h hh v, h2, fun z hz => not_imp_comm.1 fun c => ?_⟩
    obtain ⟨y, sy, c⟩ := h3 z c
    obtain ⟨b, hb, o⟩ := red y
    have e := (Same.left hb).symm.trans sy
    exact ((Eventually.self_of_nhds (hn o) (mt (I.zero (H := ⊥) (Same.left hb).symm (by simp)) c) (hZ m z hz _ e.symm)).mono (mono le)).trans e
  obtain ⟨v₀, h₀⟩ : ∃ v₀, ∀ v, (∀ z ∈ Z', ev z v = 0) → v ∈ P ⊔ C ∙ v₀ := by
    by_cases! c : ∀ v, (∀ z ∈ Z', ev z v = 0) → v ∈ P
    · exact ⟨0, by simpa using c⟩
    obtain ⟨v₀, h₀, n⟩ := c
    refine ⟨v₀, fun v hv => ?_⟩
    obtain ⟨m, ⟨a, a1, a2, a3⟩, b, b1, b2, b3⟩ := ((avg v hv).and (avg v₀ h₀)).exists
    have b0 : ev w b ≠ 0 := fun e => n ((P.sub_mem_iff_right (van b fun z hz => (em _).elim (I.zero · b2 e) (b3 z hz))).1 b1)
    have := van (a - (ev w a / ev w b) • b) fun z hz => (em (Same B (U m) w z)).elim
      (I.zero · (fun h hh => by simp [a2 h hh, b2 h hh]) (by simp [b0])) fun c => by simp [a3 z hz c, b3 z hz c]
    exact Submodule.mem_sup.2 ⟨_, add_mem (sub_mem this a1) (P.smul_mem (ev w a / ev w b) b1), _,
      Submodule.smul_mem _ (ev w a / ev w b) (Submodule.mem_span_singleton_self _), by module⟩
  obtain ⟨t, ht, e⟩ := ih _ (Finset.erase_ssubset hw) (Z := Z')
    (isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun x hx => let ⟨m, h⟩ := near x hx; h.mono fun z h c => c.2 m (h c.1)))
    (fun m x hx y h => ⟨hZ m x hx.1 y h, fun n c => hx.2 (max n m) ((c.mono (mono le_sup_left)).trans (h.symm.mono (mono le_sup_right)))⟩)
    (fun z hz => let ⟨x, hx, m, h⟩ := cov z hz.1; ⟨x, Finset.mem_erase.2 ⟨fun e => hz.2 m (e ▸ h), hx⟩, m, h⟩)
    (P ⊔ C ∙ v₀) (fun m u hu v => Submodule.mem_sup_left (hP m u hu v)) h₀
  exact ⟨insert v₀ t, (Finset.card_insert_le _ _).trans (ht.trans_lt (Finset.card_erase_lt_of_mem hw)),
    by rw [Finset.coe_insert, Submodule.span_insert, ← sup_assoc, e]⟩

theorem exists_bumps (cov : ∀ z, ∃ w ∈ s, ∃ m, Same B (U m) w z)
    (conj : ∀ w ∈ s, ∀ m n, ∃ t, w * t * w⁻¹ ∈ B ∧ ∀ u, t * u * t⁻¹ ∈ U n ↔ u ∈ U m)
    (unip : ∀ w ∈ s, ∀ m, ∀ u ∈ U m, w * u * w⁻¹ ∈ B → ∀ v, ev (w * u) v = ev w v)
    {M : Submodule C V} (hM : ∀ g, ∀ v ∈ M, ρ g v ∈ M) (onto : ∀ v, ∃ m, v ∈ M ⊔ co ρ (U m)) (ne : ev x v ≠ 0) (small : ∀ S ∈ 𝓝 (1 : G), ∃ m, ↑(U m) ⊆ S) :
    ∃ w, ∀ n, ∃ a ∈ M, ev w a ≠ 0 ∧ (∀ u ∈ U n, ρ u a = a) ∧ ∀ z, ev z a ≠ 0 → Same B (U n) w z := by
  obtain ⟨w, hw, op⟩ := I.baire mono cpt isClosed_univ Set.univ_nonempty (by simp) fun z _ => cov z
  have cj m n : ∃ t, Same B ⊥ w (w * t) ∧ (∀ u, t * u * t⁻¹ ∈ U n ↔ u ∈ U m) ∧ ∀ z, Same B (U m) w (z * t) → Same B (U n) w z := by
    obtain ⟨t, a, b⟩ := conj w hw m n
    exact ⟨t, ⟨_, a, 1, one_mem _, by group⟩, b, fun z ⟨c, hc, u, hu, e⟩ =>
      ⟨_, mul_mem hc (inv_mem a), _, (b u).2 hu, by rw [eq_mul_inv_of_mul_eq e]; group⟩⟩
  obtain ⟨f, f0⟩ : ∃ f, ev w f ≠ 0 := ⟨ρ (w⁻¹ * x) v, by rwa [I.right, mul_inv_cancel_left]⟩
  obtain ⟨k, hk⟩ := small {g | ρ g f = f} (((I.smooth f).isOpen_fiber f).mem_nhds (by simp))
  have lf b (hb : b ∈ B) x : Same B (U k) w (b * x) ↔ Same B (U k) w x := ⟨(·.trans (Same.left hb).symm), (·.trans (.left hb))⟩
  have lc x : ∀ᶠ y in 𝓝 x, Same B (U k) w y ↔ Same B (U k) w x := by
    by_cases c : Same B (U k) w x
    swap; exact mem_of_superset ((I.isClosed (cpt k) w).compl_mem_nhds c) fun _ h => iff_of_false h c
    refine (c.symm.nhds (Z := .univ) (by simp) ?_).mono fun _ h => iff_of_true (h trivial) c
    obtain ⟨m, hm⟩ := op.exists
    obtain ⟨t, a, -, b⟩ := cj m k
    exact (((continuous_mul_const t).tendsto w).eventually ((a.mono bot_le).symm.nhds (by simp) hm)).mono fun z h _ => b z (h trivial)
  obtain ⟨φ, hφ⟩ := I.cut {x | Same B (U k) w x} (by
    obtain ⟨Ω, hΩ, red⟩ := I.cocompact
    refine (hΩ.eventually_forall_of_forall_eventually (P := fun y x => Same B (U k) w (x * y) ↔ Same B (U k) w x) fun x _ => ?_).mono fun y h x => ?_
    · filter_upwards [((continuous_snd.mul continuous_fst).tendsto' (1, x) x (mul_one x)).eventually (lc x),
        (continuous_snd.tendsto ((1 : G), x)).eventually (lc x)] with _ a b using a.trans b.symm
    · obtain ⟨b, hb, o⟩ := red x
      simpa [mul_assoc, lf b hb] using h _ o) lf f
  have supp x (h : ev x φ ≠ 0) : x ∈ {x | Same B (U k) w x} := Set.mem_of_indicator_ne_zero (hφ x ▸ h)
  have at_w : ev w φ = ev w f := (hφ w).trans (Set.indicator_of_mem (by exact Same.rfl) _)
  obtain ⟨m, le, hm⟩ : ∃ m ≥ k, φ ∈ M ⊔ co ρ (U m) := let ⟨m, h⟩ := onto φ
    ⟨max k m, le_sup_left, sup_le_sup_left (co_mono (σ := ρ) (SetLike.coe_subset_coe.2 (mono (le_max_right k m)))) M h⟩
  obtain ⟨a, a1, a2, a3, a4⟩ := I.mean (cpt m) φ
  have ha : a ∈ M := by
    refine mem_of_fixed (S := .univ) (I.finite (cpt m)) (fun g => hM g) (fun g => by simp [a2 g g.2])
      (SetLike.le_def.1 (sup_le_sup_left (co_le (σ := ρ) (S := U m) fun g hg => ?_) M) ?_)
    · exact sub_mem_co (σ := ρ.comp (U m).subtype) (Set.mem_univ ⟨g, hg⟩)
    · exact (Submodule.sub_mem_iff_left _ hm).1 (a1 _ fun h hh => Submodule.mem_sup_right (sub_mem_co (SetLike.mem_coe.2 hh) φ))
  have a0 : ev w a ≠ 0 := a4 w (at_w ▸ f0) fun h hh c => by
    obtain ⟨b, hb, u, hu, e⟩ := supp _ c
    rw [hφ, Set.indicator_of_mem (supp _ c), at_w, ← unip w hw m _ (mul_mem hh (inv_mem (mono le hu))) (by simpa [← mul_assoc, e]) f,
      ← mul_assoc, ← I.right _ u⁻¹, show ρ u⁻¹ f = f from hk (inv_mem hu)]
  refine ⟨w, fun n => ?_⟩
  obtain ⟨t, t1, t2, t3⟩ := cj m n
  refine ⟨ρ t a, hM t a ha, ?_, fun u hu => ?_, fun z c => t3 z ?_⟩
  · rw [I.right]; exact mt (I.zero t1.symm (by simp)) a0
  · simpa using congrArg (ρ t) (a2 (t⁻¹ * u * t) ((t2 _).1 (by simpa [mul_assoc])))
  · obtain ⟨y, h, c⟩ := a3 (z * t) (I.right _ _ _ ▸ c)
    exact (Same.mono (mono le) (supp y c)).trans h

omit mono cpt in
theorem eq_top {J₀ : Subgroup G} (oJ : IsOpen (J₀ : Set G)) (cJ : IsCompact (J₀ : Set G)) (small : ∀ S ∈ 𝓝 (1 : G), ∃ m, ↑(U m) ⊆ S)
    {M : Submodule C V} (hM : ∀ g, ∀ v ∈ M, ρ g v ∈ M) {w : G}
    (bump : ∀ n, ∃ a ∈ M, ev w a ≠ 0 ∧ (∀ u ∈ U n, ρ u a = a) ∧ ∀ z, ev z a ≠ 0 → Same B (U n) w z) (f : V) : f ∈ M := by
  classical
  obtain ⟨J, oJ, cJ, fx⟩ : ∃ J : Subgroup G, IsOpen (J : Set G) ∧ IsCompact (J : Set G) ∧ ∀ h ∈ J, ρ h f = f :=
    let _ := MulAction.compHom V ρ
    ⟨J₀ ⊓ MulAction.stabilizer G f, oJ.inter ((I.smooth f).isOpen_fiber f), cJ.inter_right ((I.smooth f).isClosed_fiber f), fun _ h => h.2⟩
  obtain ⟨t, ht⟩ : ∃ t : Finset G, ∀ x, ev x f ≠ 0 → ∃ z ∈ t, Same B J z x := by
    obtain ⟨Ω, hΩ, red⟩ := I.cocompact
    obtain ⟨t, -, ht⟩ := hΩ.elim_nhds_subcover (fun z => (z⁻¹ * ·) ⁻¹' J) fun z _ => (oJ.preimage (by fun_prop)).mem_nhds (by simp)
    refine ⟨t, fun x _ => ?_⟩
    obtain ⟨b, hb, o⟩ := red x
    obtain ⟨z, hz, h⟩ := Set.mem_iUnion₂.1 (ht o)
    exact ⟨z, hz, _, inv_mem hb, _, h, by group⟩
  induction t using Finset.induction generalizing f with
  | empty => simp [I.inj f (by simpa using ht)]
  | insert z t _ ih =>
  simp only [Finset.mem_insert, exists_eq_or_imp] at ht
  by_cases z0 : ev z f = 0
  · exact ih f fx fun x n => (ht x n).resolve_left fun c => n (I.zero c fx z0)
  obtain ⟨y, rfl⟩ := mul_left_surjective z w
  obtain ⟨n, hn⟩ := small ((y * · * y⁻¹) ⁻¹' J) ((oJ.preimage (by fun_prop)).mem_nhds (by simp))
  obtain ⟨v, hv, v0, v1, v2⟩ := bump n
  have key x (c : ev (x * y) v ≠ 0) : Same B J z x ∧ ev (x * y) v * ev z f = ev (z * y) v * ev x f := by
    obtain ⟨b, hb, u, hu, e⟩ := v2 _ c
    obtain ⟨c, hc⟩ := I.left b hb
    have e' : x = b * z * (y * u * y⁻¹) := by rw [eq_mul_inv_of_mul_eq e]; group
    refine ⟨⟨b, hb, _, hn hu, e'⟩, ?_⟩
    rw [e, ← I.right _ u, v1 u hu, hc, e', ← I.right (b * z), fx _ (hn hu), hc]; ring
  obtain ⟨a, a1, a2, a3, a4⟩ := I.mean cJ (ρ y v)
  simp only [I.right] at a3 a4
  have a0 := a4 z v0 fun h hh c => mul_right_cancel₀ z0 (by rw [(key _ c).2, ← I.right z h, fx h hh])
  have hy := hM y v hv
  refine (M.sub_mem_iff_left (M.smul_mem (ev z f / ev z a) ((M.sub_mem_iff_left hy).1 (a1 M fun h _ => sub_mem (hM h _ hy) hy)))).1 ?_
  have fx' h (hh : h ∈ J) : ρ h (f - (ev z f / ev z a) • a) = f - (ev z f / ev z a) • a := by simp [fx h hh, a2 h hh]
  refine ih _ fx' fun x n => ?_
  have c : ¬ Same B J z x := fun c => n (I.zero c fx' (by simp [a0]))
  have : ev x a = 0 := by_contra fun e => let ⟨x', h, e⟩ := a3 x e; c ((key x' e).1.trans h)
  exact (ht x (by simpa [this] using n)).resolve_left c

end IsInd
end ArtinSoluble.ClassicalResults.PS
