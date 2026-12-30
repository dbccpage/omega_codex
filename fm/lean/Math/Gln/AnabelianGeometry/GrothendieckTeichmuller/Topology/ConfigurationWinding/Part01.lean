import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.Defs
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace OrderedIntervalTurns

variable {I : Type}

def fs (o o' : I ↪ ℝ) (s : ℝ) (i : I) : ℝ := (1 - s) * o i + s * o' i

theorem ord_le {o o' : I ↪ ℝ} (hord : ∀ i j, o i < o j ↔ o' i < o' j) (i j : I) :
    o i ≤ o j ↔ o' i ≤ o' j := by
  rw [← not_lt, ← not_lt, hord]

theorem interval_of_same_order {o o' : I ↪ ℝ} (hord : ∀ i j, o i < o j ↔ o' i < o' j) {A : Set I}
    (hA : Itv o A) : Itv o' A := fun i hi k hk j h1 h2 =>
  hA i hi k hk j ((ord_le hord i j).2 h1) ((ord_le hord j k).2 h2)

theorem fs_lt {o o' : I ↪ ℝ} (hord : ∀ i j, o i < o j ↔ o' i < o' j) {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ 1) {i j : I} (h : o i < o j) : fs o o' s i < fs o o' s j := by
  have h' := (hord i j).1 h
  unfold fs
  rcases lt_or_eq_of_le h1 with hs | rfl
  · nlinarith [mul_pos (sub_pos.2 hs) (sub_pos.2 h), mul_nonneg h0 (sub_pos.2 h').le]
  · simp only [sub_self, zero_mul, one_mul, zero_add]; exact h'

theorem fs_le {o o' : I ↪ ℝ} (hord : ∀ i j, o i < o j ↔ o' i < o' j) {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ 1) {i j : I} (h : o i ≤ o j) : fs o o' s i ≤ fs o o' s j := by
  rcases eq_or_lt_of_le h with e | e
  · rw [o.injective e]
  · exact (fs_lt hord h0 h1 e).le

theorem fs_inj {o o' : I ↪ ℝ} (hord : ∀ i j, o i < o j ↔ o' i < o' j) {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ 1) : Function.Injective (fs o o' s) := by
  intro i j e
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (o.injective h)) with c | c
  · exact (fs_lt hord h0 h1 c).ne e
  · exact (fs_lt hord h0 h1 c).ne e.symm

def seg (o o' : I ↪ ℝ) (hord : ∀ i j, o i < o j ↔ o' i < o' j) : Path (rc o) (rc o') where
  toFun s := ⟨fun i => ((fs o o' s i : ℝ) : ℂ),
    fun i j e => fs_inj hord s.2.1 s.2.2 (Complex.ofReal_injective e)⟩
  continuous_toFun := (continuous_pi fun i => Complex.continuous_ofReal.comp
    (by unfold fs; fun_prop)).subtype_mk _
  source' := Subtype.ext (funext fun i => by simp [fs, rc])
  target' := Subtype.ext (funext fun i => by simp [fs, rc])

theorem pathClass_eq_conj_segment (tp : ModuliFrameLemmas.TurnTransport) [Finite I] (o o' : I ↪ ℝ) (hord : ∀ i j, o i < o j ↔ o' i < o' j)
    (A : Set I) (hA : Itv o A) (γ : Path (rc o) (rc o)) (γ' : Path (rc o') (rc o'))
    (h : Turn A γ) (h' : Turn A γ') :
    cls γ' = cls (seg o o' hord) * cls γ * (cls (seg o o' hord))⁻¹ := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact tp I ∅ _ _ (seg o o' hord) (ContinuousMap.const _ 0) γ γ'
      (fun _ i hi _ _ => by simp at hi) h h'
  obtain ⟨i0, hi0, h0⟩ := Set.exists_min_image A o A.toFinite hne
  obtain ⟨i1, hi1, h1⟩ := Set.exists_max_image A o A.toFinite hne
  let z : C(unitInterval, ℂ) :=
    ⟨fun s => (((fs o o' s i0 + fs o o' s i1) / 2 : ℝ) : ℂ), by unfold fs; fun_prop⟩
  refine tp I A _ _ (seg o o' hord) z γ γ' (fun s i hi k hk => ?_) h h'
  have hs := dist_midpoint_separation (fs o o' s) A i0 i1
    (fun i hi => ⟨fs_le hord s.2.1 s.2.2 (h0 i hi), fs_le hord s.2.1 s.2.2 (h1 i hi)⟩)
    (fun k hk => by
      rcases lt_or_ge (o k) (o i0) with c | c
      · exact Or.inl (fs_lt hord s.2.1 s.2.2 c)
      rcases lt_or_ge (o i1) (o k) with c' | c'
      · exact Or.inr (fs_lt hord s.2.1 s.2.2 c')
      exact absurd (hA i0 hi0 i1 hi1 k c c') hk)
  show ‖((fs o o' s i : ℝ) : ℂ) - (((fs o o' s i0 + fs o o' s i1) / 2 : ℝ) : ℂ)‖ <
    ‖((fs o o' s k : ℝ) : ℂ) - (((fs o o' s i0 + fs o o' s i1) / 2 : ℝ) : ℂ)‖
  rw [nrm, nrm]
  exact (hs.1 i hi).trans_lt (hs.2 k hk)

end OrderedIntervalTurns

theorem OrderedIntervalTurns.main (cn : ConfigurationFact) (tc : T.ClusterTurnsExistAndConjugate) (tp : ModuliFrameLemmas.TurnTransport) : ModuliFrameLemmas.FrameProperties₂ := by
  intro I _ o a
  refine ⟨?_, fun A => ⟨OrderedIntervalTurns.exists_turn_of_interval tc o A, fun ⟨γ, h⟩ => OrderedIntervalTurns.interval_of_turn o A γ h⟩,
    fun g hg => ?_⟩
  · have := (cn I).2.1
    exact ⟨_, OrderedIntervalTurns.frame_frameTwist tp o (cls_mem (PathConnectedSpace.somePath (mk (rc o)) a))⟩
  obtain ⟨p, hp, hgp⟩ := hg
  refine ⟨fun A hA => ?_, fun A hA => ?_, fun a' q hq => ?_, fun o' a' g' hord hg' => ?_,
    fun J j => ?_⟩
  · obtain ⟨γ, hγ⟩ := OrderedIntervalTurns.exists_turn_of_interval tc o A hA
    refine ⟨?_, rc o, γ, hγ, p, hp, hgp A γ hγ⟩
    rw [hgp A γ hγ, mem_Pi]
    exact P.mul (P.mul hp (P.map mk (cls_mem γ))) (P.inv hp)
  · have hI : Itv o A := by
      rcases hA with hA | rfl
      · intro i hi k hk j h1 h2
        have := hA hi hk; subst this
        have : o j = o i := le_antisymm h2 h1
        rw [o.injective this]; exact hi
      · intro _ _ _ _ _ _ _; trivial
    obtain ⟨γ, hγ⟩ := OrderedIntervalTurns.exists_turn_of_interval tc o A hI
    rw [hgp A γ hγ]
    have : profinitePathMap mk (cls γ) = 1 := by
      rcases hA with hA | rfl
      · rw [OrderedIntervalTurns.turn_sub tc tp hA hγ, map_one]
      · exact OrderedIntervalTurns.turn_univ hγ
    rw [this]; group
  · exact ⟨q * p, P.mul hq hp, fun A γ hγ => by simp only [hgp A γ hγ]; group⟩
  · obtain ⟨p', hp', hg'p⟩ := hg'
    refine ⟨p' * profinitePathMap mk (cls (OrderedIntervalTurns.seg o o' hord)) * p⁻¹,
      P.mul (P.mul hp' (P.map mk (cls_mem _))) (P.inv hp), fun A hA => ?_⟩
    obtain ⟨γ, hγ⟩ := OrderedIntervalTurns.exists_turn_of_interval tc o A hA
    obtain ⟨γ', hγ'⟩ := OrderedIntervalTurns.exists_turn_of_interval tc o' A (OrderedIntervalTurns.interval_of_same_order hord hA)
    rw [hg'p A γ' hγ', hgp A γ hγ, OrderedIntervalTurns.pathClass_eq_conj_segment tp o o' hord A hA γ γ' hγ hγ', map_mul, map_mul,
      map_inv]
    group
  · have : Finite J := Finite.of_injective _ j.injective
    have hp1 : profinitePathMap (fg j) p ∈ P (mk (rc (j.trans o))) (fg j a) := P.map (fg j) hp
    refine ⟨_, OrderedIntervalTurns.frame_frameTwist tp (j.trans o) hp1, fun A hA => ?_⟩
    obtain ⟨γ, hγ⟩ := OrderedIntervalTurns.exists_turn_of_interval tc o A hA
    obtain ⟨z, r, h1, h2, h3⟩ := hγ
    let γ2 : Path (rc (j.trans o)) (rc (j.trans o)) := γ.map (forgetConfiguration j).continuous
    have hγ2 : Turn (j ⁻¹' A) γ2 := ⟨z, r, fun i hi => h1 (j i) hi, fun i hi => h2 (j i) hi,
      fun s => ⟨fun i hi => (h3 s).1 (j i) hi, fun i hi => (h3 s).2 (j i) hi⟩⟩
    rw [hgp A γ ⟨z, r, h1, h2, h3⟩, OrderedIntervalTurns.frameTwist_eq_conj_turn tp _ _ hγ2, map_mul, map_mul, map_inv,
      ← profinitePathMap_comp]
    have e : (fg j).comp (mk (I := I)) = mk.comp (forgetConfiguration j) := ContinuousMap.ext fun _ => rfl
    rw [e, profinitePathMap_comp, gmap_cls_eq_cls_map]
    rfl

end PadicSections.GrothendieckTeichmullerTheory
