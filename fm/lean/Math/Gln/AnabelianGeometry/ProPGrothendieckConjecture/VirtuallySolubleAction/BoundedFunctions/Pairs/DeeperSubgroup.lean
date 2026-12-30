import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.PointData
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Submodule Module
open scoped Classical
theorem p1_sec {K E F : Type} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F] (P : Submodule K (E × F)) {e f} (m : (e, f) ∈ P) (n : e ≠ 0) :
    ∃ s : E →ₗ[K] F, s e = f ∧ ∀ v w, (v, w) ∈ P → (v, s v) ∈ P := by
  obtain ⟨r, hr⟩ := (LinearMap.fst K E F ∘ₗ P.subtype).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨s, hs⟩ := (LinearMap.snd K E F ∘ₗ P.subtype ∘ₗ r).exists_extend
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K n
  have k : ∀ v w, (v, w) ∈ P → (v, s v) ∈ P := fun v w o => by
    convert (r ⟨v, ⟨_, o⟩, rfl⟩).2 using 1
    exact Prod.ext (congrArg Subtype.val (LinearMap.congr_fun hr ⟨v, ⟨_, o⟩, rfl⟩)).symm (LinearMap.congr_fun hs ⟨v, ⟨_, o⟩, rfl⟩)
  refine ⟨s + l.smulRight (f - s e), by simp [hl], fun v w o => ?_⟩
  simpa using add_mem (k v w o) (smul_mem _ (l v) (sub_mem m (k e f m)))
theorem p1_jet {A J C : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Field C] (e : A →+* C) (D : A →+ C) (h : ∀ a b, D (a * b) = e a * D b + D a * e b) (W : Submodule A (J → A)) [Module.Finite A W]
    (r : finrank A W ≤ finrank C (vs e W)) : ∀ z ∈ span C ((fun w => (e ∘ w, D ∘ w)) '' (W : Set (J → A))), z.1 = 0 → z.2 ∈ vs e W := by
  induction q : finrank A W using Nat.strong_induction_on generalizing W with | _ q ih
  subst q
  by_cases z : ∀ w ∈ W, ∀ j, e (w j) = 0
  · have : vs e W = ⊥ := span_eq_bot.2 (by rintro _ ⟨w, m, rfl⟩; exact funext (z w m))
    rw [this, finrank_bot, Nat.le_zero, finrank_eq_zero] at r
    subst r
    intro z m _
    rw [span_eq_bot.2 (by rintro _ ⟨w, rfl, rfl⟩; ext <;> simp)] at m
    rw [(mem_bot _).1 m]
    exact zero_mem _
  push Not at z
  obtain ⟨w, m, j, n⟩ := z
  have k := finrank_eq_finrank_inf_ker_proj_add_one W m (j := j) fun o => n (by rw [o, map_zero])
  generalize hW : W ⊓ LinearMap.ker (LinearMap.proj j : _ →ₗ[A] A) = W' at k
  have le : W' ≤ W := hW ▸ inf_le_left
  have : Module.Finite A W' := .of_injective _ (inclusion_injective le)
  have w' : ∀ s ∈ W, w j • s - s j • w ∈ W' := fun s l => hW ▸ ⟨sub_mem (smul_mem _ _ l) (smul_mem _ _ m), by simp [mul_comm]⟩
  have l1 : vs e W ≤ vs e W' ⊔ span C {e ∘ w} := span_le.2 (by
    rintro _ ⟨s, l, rfl⟩
    rw [SetLike.mem_coe, ← smul_mem_iff _ n]
    convert add_mem (mem_sup_left (comp_mem_valueSpan e (w' s l))) (mem_sup_right (smul_mem _ (e (s j)) (mem_span_singleton_self (e ∘ w)))) using 1
    ext; simp)
  have := (finrank_mono l1).trans ((finrank_add_le_finrank_add_finrank _ _).trans (add_le_add le_rfl (finrank_span_le_card _)))
  replace ih := ih _ (by omega) W' (by simp at this; omega) rfl
  generalize hR : span C ((fun w => (e ∘ w, D ∘ w)) '' (W' : Set (J → A))) = R at ih
  have r0 : R ≤ LinearMap.ker (LinearMap.proj j ∘ₗ LinearMap.fst C _ _) := hR ▸ span_le.2 (by rintro _ ⟨s, l, rfl⟩; exact (congrArg e (hW.ge l).2).trans (map_zero e))
  intro z o z1
  obtain ⟨_, a, ⟨_, f⟩, ⟨rfl, b⟩, rfl⟩ := mem_sup.1 ((span_le (p := (R ⊔ span C {(e ∘ w, D ∘ w)}) ⊔ (⊥ : Submodule C _).prod (vs e W))).2 (by
    rintro _ ⟨s, l, rfl⟩
    rw [SetLike.mem_coe, ← smul_mem_iff _ n]
    convert add_mem (mem_sup_left (add_mem (mem_sup_left (hR.le (subset_span ⟨_, w' s l, rfl⟩))) (mem_sup_right (smul_mem _ (e (s j)) (mem_span_singleton_self (e ∘ w, D ∘ w))))))
      (mem_sup_right (show (0, D (s j) • e ∘ w - D (w j) • e ∘ s) ∈ (⊥ : Submodule C _).prod (vs e W) from ⟨rfl, sub_mem (smul_mem _ _ (comp_mem_valueSpan e m)) (smul_mem _ _ (comp_mem_valueSpan e l))⟩)) using 1
    ext <;> simp [h]
    ring) o)
  obtain ⟨y, c, _, d, rfl⟩ := mem_sup.1 a
  obtain ⟨t, rfl⟩ := mem_span_singleton.1 d
  obtain rfl : t = 0 := by simpa [show y.1 j = 0 from r0 c, n] using congrFun z1 j
  exact add_mem (by simpa [vs] using span_mono (Set.image_mono le) (ih y c (by simpa using z1))) b
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {N N' : Set (V → V)} {ψ χ ω : Pt p V} {C D : Submodule ℂ_[p] (V → ℂ_[p])}
theorem map_mem_of_moving_tops [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ω)] (sC : IsStableCocycleSubmodule N χ C) (sD : IsStableCocycleSubmodule N ω D) (tm : yk N χ C = C) (dj : OnlyTrivialCommonConstituent N χ ω) (f : End ℂ_[p] (V → ℂ_[p])) (f1 : ∀ c ∈ C, f c ∈ ContinuousTwistedCocycles ω) (f2 : ∀ c ∈ TwistedCoboundaries χ, f c ∈ D)
    (f3 : ∀ k ∈ N, ∀ c ∈ C, f (c ∘ k) - f c ∘ k ∈ D) : ∀ c ∈ C, f c ∈ D := by
  have st : ∀ X ≤ C, ∀ T, IsStableCocycleSubmodule N χ X → D ≤ T → IsStableCocycleSubmodule N ω T → IsStableCocycleSubmodule N ω (T ⊔ X.map f) := fun X l T s d t => ⟨t.1.trans le_sup_left, sup_le t.2.1 (map_le_iff_le_comap.2 fun c m => f1 c (l m)), fun k o z m => by
    obtain ⟨a, b, _, ⟨c, u, rfl⟩, rfl⟩ := mem_sup.1 m
    convert add_mem (mem_sup_left (sub_mem (t.2.2 k o a b) (d (f3 k o c (l u))))) (mem_sup_right (mem_map_of_mem (s.2.2 k o c u))) using 1
    ext; simp; ring⟩
  by_contra! H
  have lt : D < D ⊔ C.map f := left_lt_sup.2 fun o => let ⟨c, m, n⟩ := H; n (o (mem_map_of_mem m))
  obtain ⟨T, ⟨t1, t2, t3⟩, mx⟩ := Set.Finite.exists_maximalFor' (fun T : Submodule ℂ_[p] (V → ℂ_[p]) => finrank ℂ_[p] T) {T | IsStableCocycleSubmodule N ω T ∧ D ≤ T ∧ T < D ⊔ C.map f}
    ((Set.finite_le_nat (finrank ℂ_[p] (ContinuousTwistedCocycles ω))).subset (by rintro _ ⟨T, t, rfl⟩; exact finrank_mono t.1.2.1)) ⟨D, sD, le_rfl, lt⟩
  have c2 : IsSimpleStep₃ N ω T (D ⊔ C.map f) := ⟨t1, st C le_rfl D sC le_rfl sD, t3, fun X s a b => b.eq_or_lt.resolve_right fun o => by
    have := finiteDimensional_of_le s.2.1
    exact (finrank_lt_finrank_of_lt a).not_ge (mx ⟨s, t2.trans a.le, o⟩ (finrank_mono a.le))⟩
  have n : ¬ C ≤ C ⊓ T.comap f := fun o => t3.not_ge (sup_le t2 (map_le_iff_le_comap.2 (o.trans inf_le_right)))
  have sm : ∀ b : (V → V) →₀ ℂ_[p], ↑b.support ⊆ N → ∀ c ∈ C, (b.sum fun k a => a • c ∘ k) ∈ C ∧ f (b.sum fun k a => a • c ∘ k) - (b.sum fun k a => a • f c ∘ k) ∈ T := fun b s c m =>
    ⟨sum_mem fun k o => smul_mem _ _ (sC.2.2 k (s o) c m), by
      rw [Finsupp.sum, Finsupp.sum, map_sum, ← Finset.sum_sub_distrib]
      exact sum_mem fun k o => by rw [map_smul, ← smul_sub]; exact smul_mem _ _ (t2 (f3 k (s o) c m))⟩
  refine n (tm.ge.trans (dj _ _ _ _ ⟨⟨fun c m => ⟨sC.1 m, t2 (f2 c m)⟩, inf_le_left.trans sC.2.1, fun k o c m => ⟨sC.2.2 k o c m.1, (sub_mem_iff_left _ (t1.2.2 k o _ m.2)).1 (t2 (f3 k o c m.1))⟩⟩,
    sC, lt_of_le_not_ge inf_le_left n, fun X s a b => b.antisymm fun c m => ?_⟩ c2 (Set.ext fun b => and_congr_right fun s => ⟨fun h z m => ?_, fun h c m => ⟨(sm b s c m).1,
      (sub_mem_iff_left _ (h _ (mem_sup_right (mem_map_of_mem m)))).1 (sm b s c m).2⟩⟩)))
  · have := c2.2.2.2 _ (st X b T s t2 t1) (left_lt_sup.2 fun o => a.not_ge (le_inf b (map_le_iff_le_comap.1 o))) (sup_le t3.le ((map_mono b).trans le_sup_right))
    obtain ⟨t, u, _, ⟨x, w, rfl⟩, e⟩ := mem_sup.1 (this.ge (mem_sup_right (mem_map_of_mem m)))
    exact (sub_mem_iff_left _ w).1 (a.le ⟨sub_mem m (b w), show f _ ∈ T by rwa [map_sub, ← e, add_sub_cancel_right]⟩)
  · obtain ⟨d, u, _, ⟨c, w, rfl⟩, rfl⟩ := mem_sup.1 m
    simp only [Finsupp.sum, Pi.add_comp, smul_add, Finset.sum_add_distrib]
    exact add_mem (sum_mem fun k o => smul_mem _ _ (t1.2.2 k (s o) d (t2 u))) ((sub_mem_iff_right T (h c w).2).1 (sm b s c w).2)
omit [TopologicalSpace V] in
theorem p1_b {k : V → V} (h : ∀ y, ψ (k y) = ψ y) {b} (m : b ∈ TwistedCoboundaries ψ) : b ∘ k = b := by
  obtain ⟨t, rfl⟩ := mem_span_singleton.1 m
  exact funext fun y => by simp [h]
theorem isCupProductPrimitive_comp {O : Type} [Group O] [TopologicalSpace O] (k : O →* V) (ck : Continuous k) {ψ' χ'} (h : ∀ y, ψ (k y) = ψ' y ∧ χ (k y) = χ' y) {v c b} (m : IsCupProductPrimitive₂ ψ χ v c b) : IsCupProductPrimitive₂ ψ' χ' (v ∘ k) (c ∘ k) (b ∘ k) :=
  ⟨m.1.comp ck, fun a b => by simp [m.2, h]⟩
theorem comp_mem_cocycles_of_eq {O : Type} [Group O] [TopologicalSpace O] (k : O →* V) (ck : Continuous k) {ψ'} (h : ∀ y, ψ (k y) = ψ' y) {v} (m : v ∈ ContinuousTwistedCocycles ψ) : v ∘ k ∈ ContinuousTwistedCocycles ψ' :=
  mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 m).1.comp ck, fun a b => by simp [(mem_continuousTwistedCocycles_iff₂.1 m).2, h]⟩
variable (N ψ χ C D) in
def oneDirectionSplittings : Submodule ℂ_[p] ((V → ℂ_[p]) × End ℂ_[p] (V → ℂ_[p])) where
  carrier := {z | z.2 (⇑χ - 1) - z.1 * χ ∈ TwistedCoboundaries (ψ * χ) ∧ ∀ c ∈ C, IsCupProductPrimitive₂ ψ χ z.1 c (z.2 c) ∧ ∀ k ∈ N, z.2 (c ∘ k) - z.2 c ∘ k ∈ D}
  zero_mem' := ⟨by simp, fun c _ => ⟨pr_zero_iff_mem_cocycles.2 (zero_mem _), fun k _ => by simp⟩⟩
  add_mem' a b := ⟨by convert add_mem a.1 b.1 using 1; ext; simp; ring, fun c m => ⟨⟨(a.2 c m).1.1.add (b.2 c m).1.1, fun x y => by simp [(a.2 c m).1.2, (b.2 c m).1.2]; ring⟩,
    fun k o => by convert add_mem ((a.2 c m).2 k o) ((b.2 c m).2 k o) using 1; ext; simp; ring⟩⟩
  smul_mem' t _ a := ⟨by convert smul_mem _ t a.1 using 1; ext; simp; ring, fun c m => ⟨⟨(a.2 c m).1.1.const_smul t, fun x y => by simp [(a.2 c m).1.2]; ring⟩,
    fun k o => by convert smul_mem _ t ((a.2 c m).2 k o) using 1; ext; simp; ring⟩⟩
theorem p1_sq [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles (ψ * χ))] (n : ψ ≠ 1) (sC : IsStableCocycleSubmodule N χ C) (sD : IsStableCocycleSubmodule N (ψ * χ) D) (tm : yk N χ C = C) (dj : OnlyTrivialCommonConstituent N χ (ψ * χ)) (le : LiesInSpanOnPointSum N N' ![χ, ψ * χ])
    (g : ∀ k ∈ N, ∃ e : MulAut V, k = e ∧ ⇑e⁻¹ ∈ N ∧ Continuous e ∧ (∀ y, ψ (e y) = ψ y ∧ χ (e y) = χ y) ∧ ∀ k' ∈ N', e ∘ k' ∘ ⇑e⁻¹ ∈ N')
    (h : ∀ v ∈ ContinuousTwistedCocycles ψ, ∃ S, (v, S) ∈ oneDirectionSplittings N' ψ χ C D) : HasInvariantPrimitives N ψ χ (ContinuousTwistedCocycles ψ) (TwistedCoboundaries χ) C D := by
  obtain ⟨s, s1, s2⟩ := p1_sec (oneDirectionSplittings N' ψ χ C D) (e := ⇑ψ - 1) (f := -1) ⟨by convert neg_mem (sub_one_mem_coboundaries (ψ * χ)) using 1; ext; simp; ring,
    fun c m => ⟨⟨(mem_continuousTwistedCocycles_iff₂.1 (sC.2.1 m)).1.neg, fun x y => by simp [(mem_continuousTwistedCocycles_iff₂.1 (sC.2.1 m)).2]; ring⟩, fun k _ => by convert zero_mem D using 1; ext; simp⟩⟩ fun o => n (DFunLike.ext' (sub_eq_zero.1 o))
  replace s2 := fun v m => (h v m).elim (s2 v)
  refine ⟨s, fun v m c o => ⟨((s2 v m).2 c o).1, by rintro rfl -; simp [s1], by rintro rfl; exact (s2 v m).1, fun k u => ?_⟩⟩
  obtain ⟨e, rfl, e1, e2, e3, e4⟩ := g k u
  have m' : v ∘ e ∈ ContinuousTwistedCocycles ψ := comp_mem_cocycles_of_eq e.toMonoidHom e2 (fun y => (e3 y).1) m
  have ee : ∀ c : V → ℂ_[p], (c ∘ ⇑e⁻¹) ∘ e = c ∧ (c ∘ e) ∘ ⇑e⁻¹ = c := fun c => ⟨funext fun y => by simp, funext fun y => by simp⟩
  have b : ∀ c ∈ TwistedCoboundaries χ, s (v ∘ e) c - s v c ∘ e ∈ TwistedCoboundaries (ψ * χ) := fun c o => by
    obtain ⟨t, rfl⟩ := mem_span_singleton.1 o
    have := sub_mem (s2 _ m').1 ((p1_b (k := e) (fun y => by simp [e3]) (s2 v m).1).symm ▸ (s2 v m).1)
    convert smul_mem _ t this using 1
    rw [map_smul, map_smul]
    ext y
    simp [e3, show (fun u => χ u - 1) = ⇑χ - 1 from rfl]
    ring
  have bi : ∀ c ∈ TwistedCoboundaries χ, c ∘ ⇑e⁻¹ = c := fun c o => (congrArg (· ∘ _) (p1_b (fun y => (e3 y).2) o).symm).trans (ee c).2
  refine ⟨?_, by split_ifs with w; exacts [by rw [p1_b (fun y => (e3 y).2) w]; exact b c w, trivial]⟩
  obtain ⟨f, hf⟩ : ∃ f : End ℂ_[p] (V → ℂ_[p]), ∀ c, f c = s (v ∘ e) c - s v (c ∘ ⇑e⁻¹) ∘ e := ⟨s (v ∘ e) - LinearMap.funLeft _ _ e ∘ₗ s v ∘ₗ LinearMap.funLeft _ _ ⇑e⁻¹, fun _ => rfl⟩
  have f1 : ∀ c ∈ C, f c ∈ ContinuousTwistedCocycles (ψ * χ) := fun c o => by
    have : IsCupProductPrimitive₂ ψ χ (v ∘ e) ((c ∘ ⇑e⁻¹) ∘ e) _ := isCupProductPrimitive_comp e.toMonoidHom e2 e3 ((s2 v m).2 _ (sC.2.2 _ e1 c o)).1
    rw [(ee c).1] at this
    rw [hf, ← pr_zero_iff_mem_cocycles (c := c), ← sub_self (v ∘ e)]
    exact pr_sub₂ ((s2 _ m').2 c o).1 this
  have f2 : ∀ c ∈ TwistedCoboundaries χ, f c ∈ D := fun c o => by rw [hf, bi c o]; exact sD.1 (b c o)
  have := map_mem_of_moving_tops sC sD tm dj f f1 f2 (fun k u c o => by
    obtain ⟨β, b1, b2⟩ := le k u
    have : f (β.sum fun k a => a • c ∘ k) - (β.sum fun k a => a • f c ∘ k) ∈ D := by
      rw [Finsupp.sum, Finsupp.sum, map_sum, ← Finset.sum_sub_distrib]
      refine sum_mem fun k w => ?_
      rw [map_smul, ← smul_sub]
      refine smul_mem _ _ ?_
      convert sub_mem (((s2 _ m').2 c o).2 k (b1 w)) (sD.2.2 _ ‹⇑e ∈ N› _ (((s2 v m).2 _ (sC.2.2 _ e1 c o)).2 _ (e4 k (b1 w)))) using 1
      rw [hf, hf, show (c ∘ ⇑e⁻¹) ∘ e ∘ k ∘ ⇑e⁻¹ = (c ∘ k) ∘ ⇑e⁻¹ from funext fun y => by simp]
      ext y
      simp
      ring
    convert add_mem (sub_mem (f2 _ (b2 0 c (sC.2.1 o))) (sD.1 (b2 1 _ (f1 c o)))) this using 1
    rw [map_sub]
    abel) _ (sC.2.2 _ u c o)
  rwa [hf, (ee c).2] at this
end ProPGrothendieck.VirtuallySolubleAction
