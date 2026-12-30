import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.Lemmas.Part02

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Module Submodule
open scoped Classical
section
variable {C F : Type} [Field C] [AddCommGroup F] [Module C F] {R : Subalgebra C (End C F)}
variable (R) in
def isStableSubspace (T : Submodule C F) : Prop := ∀ r ∈ R, ∀ x ∈ T, r x ∈ T
variable (R) in
def isSimpleStep₂ (T' T : Submodule C F) : Prop := isStableSubspace R T' ∧ isStableSubspace R T ∧ T' < T ∧ ∀ X, isStableSubspace R X → T' < X → X ≤ T → X = T
theorem exists_separating_element_of_simple_steps {P' P S' S : Submodule C F} [FiniteDimensional C S] (p' : isStableSubspace R P') (p : isStableSubspace R P) (s' : isStableSubspace R S') (s : isStableSubspace R S) (le : S' ≤ S)
    (h : ∀ T' T, S' ≤ T' → T ≤ S → isSimpleStep₂ R T' T → ∃ j ∈ R, (∀ x ∈ P, j x ∈ P') ∧ ∃ t ∈ T, j t ∉ T') : ∃ b ∈ R, (∀ x ∈ P, b x ∈ P') ∧ ∀ x ∈ S, b x - x ∈ S' := by
  suffices k : ∀ X : Finset F, ↑X ⊆ (S : Set F) → ∃ b ∈ R, (∀ x ∈ P, b x ∈ P') ∧ ∀ x ∈ X, b x - x ∈ S' by
    obtain ⟨X, rfl⟩ := Module.Finite.iff_fg.1 ‹_›
    obtain ⟨b, m, n, o⟩ := k X subset_span
    exact ⟨b, m, n, fun x a => (span_le (p := S'.comap (b - 1 : End C F))).2 (fun x a => o x a) a⟩
  intro X
  induction X using Finset.induction_on with
  | empty => exact fun _ => ⟨0, zero_mem _, fun _ _ => zero_mem _, by simp⟩
  | insert y X _ ih =>
    intro l
    rw [Finset.coe_insert, Set.insert_subset_iff] at l
    obtain ⟨b, m, n, o⟩ := ih l.2
    let L : Submodule C (End C F) := R.toSubmodule ⊓ (span C X).compatibleMaps S'
    let T : Submodule C (End C F) → Submodule C F := fun J => S' ⊔ J.map (LinearMap.applyₗ y)
    have t : ∀ {J J'} j, j ∈ R → (∀ l ∈ J, j * l ∈ J') → T J ≤ (T J').comap j := fun j m k => sup_le (fun x a => mem_sup_left (s' j m x a)) (by rintro _ ⟨l, a, rfl⟩; exact mem_sup_right ⟨_, k l a, rfl⟩)
    have t1 : ∀ j ∈ R, ∀ l ∈ L, j * l ∈ L := fun j m l a => ⟨R.mul_mem m a.1, fun x c => s' j m _ (a.2 c)⟩
    have ts : T L ≤ S := sup_le le (by rintro _ ⟨r, a, rfl⟩; exact s r a.1 y l.1)
    have e : T (L ⊓ P.compatibleMaps P') = T L := by_contra fun e => by
      obtain ⟨T', a, c⟩ := (wellFounded_lt.onFun (f := fun X : Submodule C F => finrank C (T L) - finrank C X)).has_min {X | isStableSubspace R X ∧ T (L ⊓ P.compatibleMaps P') ≤ X ∧ X < T L}
        ⟨_, fun j m _ z => t (J := L ⊓ P.compatibleMaps P') (J' := L ⊓ P.compatibleMaps P') j m (fun l a => ⟨t1 j m l a.1, fun x c => p' j m _ (a.2 c)⟩) z, le_rfl, (sup_le_sup_left (map_mono inf_le_left) _).lt_of_ne e⟩
      have := finiteDimensional_of_le ts
      obtain ⟨j, m, n, x, u, w⟩ := h T' (T L) (le_sup_left.trans a.2.1) ts ⟨a.1, fun j m _ z => t j m (t1 j m) z, a.2.2, fun X q u w => by_contra fun z => c X ⟨q, a.2.1.trans u.le, w.lt_of_ne z⟩ (by
        have := finiteDimensional_of_le w
        have := finrank_lt_finrank_of_lt u
        have := finrank_mono w
        show _ - _ < _ - _
        omega)⟩
      exact w (a.2.1 (t (J' := L ⊓ P.compatibleMaps P') j m (fun l c => ⟨t1 j m l c, fun x d => n _ (p l c.1 x d)⟩) u))
    obtain ⟨z, u, _, ⟨j, w, rfl⟩, q⟩ := mem_sup.1 (e.ge (mem_sup_right ⟨1 - b, ⟨R.sub_mem R.one_mem m, span_le.2 fun x a => show x - b x ∈ S' from neg_mem_iff.1 (by simpa using o x a)⟩, rfl⟩))
    refine ⟨b + j, R.add_mem m w.1.1, fun x a => add_mem (n x a) (w.2 a), fun x a => (Finset.mem_insert.1 a).elim (fun c => ?_) fun a => ?_⟩
    · rw [c, show (b + j) y - y = -z from by simp at q ⊢; linear_combination (norm := abel) q]; exact neg_mem u
    · rw [LinearMap.add_apply, add_sub_right_comm]; exact add_mem (o x a) (w.1.2 (subset_span a))
theorem exists_separating_element_of_ann_ne {P' P S' S : Submodule C F} [FiniteDimensional C S] [FiniteDimensional C P] (p' : isStableSubspace R P') (p : isStableSubspace R P) (lp : P' ≤ P) (s' : isStableSubspace R S') (s : isStableSubspace R S) (le : S' ≤ S)
    (h : ∀ T' T X' X, S' ≤ T' → T ≤ S → isSimpleStep₂ R T' T → P' ≤ X' → X ≤ P → isSimpleStep₂ R X' X → ¬ ∀ r ∈ R, (∀ x ∈ T, r x ∈ T') ↔ ∀ x ∈ X, r x ∈ X') : ∃ b ∈ R, (∀ x ∈ P, b x ∈ P') ∧ ∀ x ∈ S, b x - x ∈ S' := by
  have k : ∀ {T' T X' X : Submodule C F}, T' < T → (∃ b ∈ R, (∀ x ∈ T, b x ∈ T') ∧ ∀ x ∈ X, b x - x ∈ X') → ∃ j ∈ R, (∀ x ∈ X, j x ∈ X') ∧ ∃ t ∈ T, j t ∉ T' := fun l ⟨b, m, u, w⟩ =>
    let ⟨t, a, c⟩ := SetLike.exists_of_lt l; ⟨1 - b, sub_mem (one_mem _) m, fun x d => neg_mem_iff.1 (by simpa using w x d), t, a, fun d => c (by simpa using add_mem d (u t a))⟩
  refine exists_separating_element_of_simple_steps p' p s' s le fun T' T a c d => k d.2.2.1 (exists_separating_element_of_simple_steps d.1 d.2.1 p' p lp fun X' X e f g => by_contra fun n => ?_)
  have := finiteDimensional_of_le c
  refine n (k g.2.2.1 (exists_separating_element_of_simple_steps g.1 g.2.1 d.1 d.2.1 d.2.2.1.le fun Y' Y u w z => ?_))
  obtain rfl := d.2.2.2 Y z.2.1 (u.trans_lt z.2.2.1) w
  obtain rfl : T' = Y' := by_contra fun o => z.2.2.1.ne (d.2.2.2 Y' z.1 (u.lt_of_ne o) z.2.2.1.le)
  by_contra! o
  push Not at n
  exact h _ _ _ _ a c d e f g fun r m => ⟨n r m, o r m⟩
theorem exists_separating_element_family {J : Type} {S' S : J → Submodule C F} (s' : ∀ j, isStableSubspace R (S' j)) (s : ∀ j, isStableSubspace R (S j)) (J1 J2 : Finset J) (h : ∀ j ∈ J1, ∀ j' ∈ J2, ∃ b ∈ R, (∀ x ∈ S j', b x ∈ S' j') ∧ ∀ x ∈ S j, b x - x ∈ S' j) :
    ∃ b ∈ R, (∀ j ∈ J2, ∀ x ∈ S j, b x ∈ S' j) ∧ ∀ j ∈ J1, ∀ x ∈ S j, b x - x ∈ S' j := by
  have k : ∀ (A X : Finset J), (∀ j' ∈ X, ∃ b ∈ R, (∀ x ∈ S j', b x ∈ S' j') ∧ ∀ j ∈ A, ∀ x ∈ S j, b x - x ∈ S' j) → ∃ b ∈ R, (∀ j ∈ X, ∀ x ∈ S j, b x ∈ S' j) ∧ ∀ j ∈ A, ∀ x ∈ S j, b x - x ∈ S' j := fun A X => by
    induction X using Finset.induction_on with
    | empty => exact fun _ => ⟨1, one_mem _, by simp, by simp⟩
    | insert y X _ ih =>
      intro o
      obtain ⟨b, m, u, w⟩ := ih fun j a => o j (Finset.mem_insert_of_mem a)
      obtain ⟨c, m', u', w'⟩ := o y (Finset.mem_insert_self ..)
      exact ⟨c * b, mul_mem m' m, fun j a x d => (Finset.mem_insert.1 a).elim (fun e => by subst e; exact u' _ (s _ b m x d)) fun a => s' j c m' _ (u j a x d),
        fun j a x d => by simpa using add_mem (s' j c m' _ (w j a x d)) (w' j a x d)⟩
  obtain ⟨b, m, u, w⟩ := k J2 J1 fun j a => by
    obtain ⟨b, m, u, w⟩ := k {j} J2 fun j' a' => by simpa only [Finset.mem_singleton, forall_eq] using h j a j' a'
    exact ⟨1 - b, sub_mem (one_mem _) m, fun x d => neg_mem_iff.1 (by simpa using w j (Finset.mem_singleton_self j) x d), fun j a x d => by simpa using u j a x d⟩
  exact ⟨1 - b, sub_mem (one_mem _) m, fun j a x d => neg_mem_iff.1 (by simpa using w j a x d), fun j a x d => by simpa using u j a x d⟩
theorem exists_subquotient_coordinates (B Z : Submodule C F) [FiniteDimensional C Z] : ∃ (n : ℕ) (π : F →ₗ[C] Fin n → C) (ι : (Fin n → C) →ₗ[C] F), (∀ x, ι x ∈ Z) ∧ (∀ x, π (ι x) = x) ∧ ∀ z ∈ Z, π z = 0 ↔ z ∈ B := by
  let f := (finBasis C (Z ⧸ B.submoduleOf Z)).equivFun.toLinearMap ∘ₗ (B.submoduleOf Z).mkQ
  obtain ⟨π, e⟩ := f.exists_extend
  obtain ⟨g, o⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (by exact (finBasis C (Z ⧸ B.submoduleOf Z)).equivFun.surjective.comp (mkQ_surjective (B.submoduleOf Z))))
  refine ⟨_, π, Z.subtype ∘ₗ g, fun x => (g x).2, fun x => (LinearMap.congr_fun e _).trans (LinearMap.congr_fun o x), fun z m => ?_⟩
  rw [show π z = f ⟨z, m⟩ from LinearMap.congr_fun e ⟨z, m⟩]
  exact ((finBasis C (Z ⧸ B.submoduleOf Z)).equivFun.map_eq_zero_iff).trans (Quotient.mk_eq_zero (B.submoduleOf Z))
end
theorem g8_x8 (x8 : X8) (p : ℕ) [Fact p.Prime] {C Γ K E F I : Type} [Field C] [IsAlgClosed C] [CharZero C] [CommGroup Γ] [Finite Γ] [Group K] [AddCommGroup E] [Module C E] [AddCommGroup F] [Module C F] [Fintype I]
    (M : Subgroup K) [M.Normal] (t : Γ →* End C E) (a : K →* End C E) (a' : K →* End C F) (ψ : I → Γ →* C) (S : I → F →ₗ[C] End C E) (v : I → F) {B Z : Submodule C E} (B' A : I → Submodule C F)
    [FiniteDimensional C Z] [∀ i, FiniteDimensional C (A i)] (pg : IsPGroup p Γ) (bz : B ≤ Z) (ba : ∀ i, B' i ≤ A i) (va : ∀ i, v i ∈ A i) (tz : ∀ g, (∀ z ∈ Z, t g z ∈ Z) ∧ ∀ z ∈ B, t g z ∈ B)
    (az : ∀ g, (∀ z ∈ Z, a g z ∈ Z) ∧ ∀ z ∈ B, a g z ∈ B) (aa : ∀ i g, (∀ z ∈ A i, a' g z ∈ A i) ∧ ∀ z ∈ B' i, a' g z ∈ B' i) (cm : ∀ g k, Commute (t g) (a k))
    (le : ∀ k, ∃ b ∈ span C (a '' M), ∀ z ∈ Z, a k z - b z ∈ B) (mt : ∀ i, ∀ m ∈ M, ∀ u ∈ A i, a' m u - u ∈ B' i)
    (ls : ∀ i W, B' i ≤ W → W ≤ A i → v i ∈ W → (∀ k, ∀ u ∈ W, a' k u ∈ W) → A i ≤ W) (D : I → K → F →ₗ[C] End C E) (hD : ∀ i k u, D i k u = a k * S i u - S i (a' k u) * a k)
    (dz : ∀ i k, ∀ u ∈ A i, (∀ z ∈ Z, D i k u z ∈ Z) ∧ (∀ z ∈ B, D i k u z ∈ B) ∧ (u ∈ B' i → ∀ z ∈ Z, D i k u z ∈ B)) (dg : ∀ i u g, t g * S i u = ψ i g • S i u * t g)
    (s1 : ∀ i, ∃ b : K →₀ C, (b.sum fun _ c => c) = 0 ∧ ∀ j, ∀ u ∈ A j, (b.sum fun k c => c • a' k) u - (if j = i then u else 0) ∈ B' j)
    (s2 : ∀ i (ζ : Γ →* C), ∃ b ∈ span C (Set.range a), ∀ z ∈ Z, ((∀ g, t (g ^ p) z - ζ (g ^ p) • z ∈ B) → b z - z ∈ B) ∧ ((∀ g, t (g ^ p) z - (ψ i * ζ) (g ^ p) • z ∈ B) → b z ∈ B))
    (W₀ : Submodule C E) (w1 : B ≤ W₀) (w2 : W₀ ≤ Z) (w3 : ¬ W₀ ≤ B) (w4 : ¬ Z ≤ W₀) (w5 : ∀ k ∈ M, ∀ z ∈ W₀, a k z ∈ W₀)
    (w6 : ∀ b : M →₀ C, (∀ z ∈ Z, (b.sum fun k c => c • a k z) ∈ B) → ∀ z ∈ W₀, (b.sum fun k c => c • ∑ i, D i k (v i) z) ∈ W₀) :
    ∃ W : Submodule C E, B ≤ W ∧ W ≤ Z ∧ ¬ W ≤ B ∧ ¬ Z ≤ W ∧ (∀ z ∈ W, (∀ k, a k z ∈ W) ∧ ∀ g, t (g ^ p) z ∈ W) ∧ ∀ i, ∃ T : F →ₗ[C] End C E, ∀ u, (∀ z, T u z ∈ Z) ∧ (∀ z ∈ B, T u z = 0) ∧ (u ∈ B' i → T u = 0) ∧
      (u ∈ A i → ∀ k, ∀ z ∈ W, D i k u z + a k (T u z) - T (a' k u) (a k z) ∈ W) := by
  obtain ⟨n, π, ι, i1, i2, i3⟩ := exists_subquotient_coordinates B Z
  choose m π' ι' j1 j2 j3 using fun i => exists_subquotient_coordinates (B' i) (A i)
  have q : ∀ {E V : Type} [AddCommGroup E] [Module C E] [AddCommGroup V] [Module C V] {B Z : Submodule C E} {π : E →ₗ[C] V} {ι : V →ₗ[C] E}, (∀ x, ι x ∈ Z) → (∀ x, π (ι x) = x) → (∀ z ∈ Z, π z = 0 ↔ z ∈ B) → B ≤ Z →
      ∀ T : End C E, (∀ z ∈ B, T z ∈ B) → ∀ z ∈ Z, π (T (ι (π z))) = π (T z) := fun i1 i2 i3 bz T h z o =>
    have := h _ ((i3 _ (sub_mem (i1 _) o)).1 (by rw [map_sub, i2, sub_self]))
    sub_eq_zero.1 (by rw [← map_sub, ← map_sub]; exact (i3 _ (bz this)).2 this)
  have hm : ∀ {E V G : Type} [AddCommGroup E] [Module C E] [AddCommGroup V] [Module C V] [Group G] {B Z : Submodule C E} {π : E →ₗ[C] V} {ι : V →ₗ[C] E}, (∀ x, ι x ∈ Z) → (∀ x, π (ι x) = x) → (∀ z ∈ Z, π z = 0 ↔ z ∈ B) → B ≤ Z →
      ∀ a : G →* End C E, (∀ g, (∀ z ∈ Z, a g z ∈ Z) ∧ ∀ z ∈ B, a g z ∈ B) → ∃ ρ : G →* End C V, ∀ g x, ρ g x = π (a g (ι x)) := fun {_ _ _} _ _ _ _ _ _ _ π ι i1 i2 i3 bz a h =>
    ⟨⟨⟨fun g => π ∘ₗ a g ∘ₗ ι, LinearMap.ext fun x => by simp [i2]⟩, fun g g' => LinearMap.ext fun x => by simpa using (q i1 i2 i3 bz _ (h g).2 _ ((h g').1 _ (i1 x))).symm⟩, fun _ _ => rfl⟩
  obtain ⟨τ, hτ⟩ := hm i1 i2 i3 bz t tz
  obtain ⟨ρ, hρ⟩ := hm i1 i2 i3 bz a az
  choose α hα using fun i => hm (j1 i) (j2 i) (j3 i) (ba i) a' (aa i)
  replace j3 := fun i => And.intro (j3 i) (q (j1 i) (j2 i) (j3 i) (ba i))
  replace q := q i1 i2 i3 bz
  let Q : End C E →ₗ[C] End C (Fin n → C) := LinearMap.llcomp C _ _ _ π ∘ₗ LinearMap.lcomp C _ ι
  have hQ : ∀ T x, Q T x = π (T (ι x)) := fun _ _ => rfl
  have pb : ∀ {y z}, y ∈ Z → z ∈ Z → (π y = π z ↔ y - z ∈ B) := fun y z => by rw [← i3 _ (sub_mem y z), map_sub, sub_eq_zero]
  have ip : ∀ i, ∀ u ∈ A i, ι' i (π' i u) - u ∈ B' i := fun i u o => ((j3 i).1 _ (sub_mem (j1 i _) o)).1 (by rw [map_sub, j2, sub_self])
  have dv : ∀ i k, ∀ u ∈ A i, ∀ z ∈ Z, π (D i k (ι' i (π' i u)) (ι (π z))) = π (D i k u z) := fun i k u o z w => by
    rw [q _ (dz i k _ (j1 i _)).2.1 z w, pb ((dz i k _ (j1 i _)).1 z w) ((dz i k u o).1 z w), ← LinearMap.sub_apply, ← map_sub]
    exact (dz i k _ (ba i (ip i u o))).2.2 (ip i u o) z w
  have sp : ∀ {X : Set K} {b}, b ∈ span C (a '' X) → Q b ∈ span C (ρ '' X) ∧ ∀ z ∈ Z, b z ∈ Z := fun {X _} o => ⟨(span_le (p := comap Q (span C (ρ '' X)))).2 (by rintro _ ⟨k, o, rfl⟩; exact subset_span (s := ρ '' X) ⟨k, o, LinearMap.ext (hρ k)⟩) o,
    (span_le (p := Z.compatibleMaps Z)).2 (by rintro _ ⟨k, -, rfl⟩; exact (az k).1) o⟩
  have mw : ∀ {W : Submodule C E}, B ≤ W → W ≤ Z → ∀ z ∈ Z, π z ∈ W.map π → z ∈ W := fun b w z o ⟨y, u, e⟩ => by simpa using sub_mem u (b ((pb (w u) o).1 e))
  refine (x8 p C Γ K _ I (fun i => Fin (m i) → C) M τ ρ α ψ (fun i k => Q ∘ₗ D i k ∘ₗ ι' i) (fun i => π' i (v i)) pg
    (fun k => ⟨fun g => LinearMap.ext fun x => by
        rw [End.mul_apply, End.mul_apply, hτ, hρ, hρ, hτ, q _ (tz g).2 _ ((az k).1 _ (i1 x)), q _ (az k).2 _ ((tz g).1 _ (i1 x)), ← End.mul_apply, (cm g k).eq]; rfl,
      (le k).elim fun b o => (show Q b = ρ k from LinearMap.ext fun x => by rw [hρ, hQ, eq_comm, pb ((az k).1 _ (i1 x)) ((sp o.1).2 _ (i1 x))]; exact o.2 _ (i1 x)) ▸ (sp o.1).1⟩)
    (fun i => ⟨fun k o => LinearMap.ext fun x => by
        rw [hα, ← sub_eq_zero, End.one_apply, ← congrArg (_ - ·) (j2 i x), ← map_sub]; exact ((j3 i).1 _ (ba i (mt i k o _ (j1 i x)))).2 (mt i k o _ (j1 i x)),
      eq_top_iff.2 fun x _ => j2 i x ▸ (ls i (A i ⊓ comap (π' i) (span C (Set.range (α i · (π' i (v i)))))) (le_inf (ba i) fun u o => by rw [mem_comap, ((j3 i).1 u (ba i o)).2 o]; exact zero_mem _) inf_le_left ⟨va i, mem_comap.2 (subset_span ⟨1, by simp⟩)⟩ (fun k u o =>
        ⟨(aa i k).1 u o.1, mem_comap.2 <| by
          rw [← (j3 i).2 _ (aa i k).2 u o.1, ← hα]
          exact (span_le (p := comap (α i k) (span C (Set.range (α i · (π' i (v i))))))).2 (by rintro _ ⟨g, rfl⟩; exact mem_comap.2 (subset_span ⟨k * g, by simp⟩)) o.2⟩) (j1 i x)).2,
      fun k u => ⟨fun k' => LinearMap.ext fun x => ?_, fun g => LinearMap.ext fun x => ?_⟩, (s1 i).imp fun b o => ⟨o.1, fun j => LinearMap.ext fun x => ?_⟩, fun ζ => (s2 i ζ).elim fun b o => ⟨Q b, ?_, fun x => ⟨fun e => ?_, fun e => ?_⟩⟩⟩)
    (W₀.map π) (fun e => w3 fun z o => (i3 z (w2 o)).1 (e.le ⟨z, o, rfl⟩)) (fun e => w4 fun z o => mw w1 w2 z o (e.ge trivial)) (by
      rintro _ ⟨z, o, rfl⟩
      refine ⟨fun k u => ⟨_, w5 k u z o, by rw [hρ, q _ (az k).2 z (w2 o)]⟩, fun b e => ⟨_, w6 b (fun y u => (i3 _ (sum_mem fun k _ => smul_mem _ _ ((az _).1 y u))).1 ?_) z o, ?_⟩⟩
      · simpa [Finsupp.sum, hρ, q _ (az _).2 y u] using LinearMap.congr_fun e (π y)
      · simp [Finsupp.sum, hQ, dv _ _ _ (va _) z (w2 o)])).elim fun W ⟨n0, n1, st, sq⟩ => ?_
  · have := dv i k _ ((aa i k').1 _ (j1 i u)) _ ((az k').1 _ (i1 x))
    simp only [LinearMap.comp_apply, LinearMap.add_apply, End.mul_apply, hQ, hρ, hα, this, q _ (az k).2 _ ((dz i k' _ (j1 i u)).1 _ (i1 x)), ← map_add]
    simp [hD]
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, End.mul_apply, hQ, hτ, q _ (tz g).2 _ ((dz i k _ (j1 i u)).1 _ (i1 x)), q _ (dz i k _ (j1 i u)).2.1 _ ((tz g).1 _ (i1 x))]
    rw [← End.mul_apply (t g), hD, mul_sub, ← mul_assoc, ← mul_assoc, (cm g k).eq, mul_assoc (a k), dg, dg, mul_assoc _ (t g), (cm g k).eq]
    simp [smul_sub]
  · have := ((j3 j).1 _ (ba j (o.2 j _ (j1 j x)))).2 (o.2 j _ (j1 j x))
    rw [map_sub, sub_eq_zero] at this
    split_ifs at this ⊢ <;> simpa [Finsupp.sum, hα, j2] using this
  · exact Set.image_univ ▸ (sp (X := .univ) (Set.image_univ.symm ▸ o.1)).1
  · rw [hQ, ← congrArg (_ = ·) (i2 x), pb ((sp (X := .univ) (Set.image_univ.symm ▸ o.1)).2 _ (i1 x)) (i1 x)]
    exact (o.2 _ (i1 x)).1 fun g => (pb ((tz _).1 _ (i1 x)) (smul_mem _ _ (i1 x))).1 (by rw [← hτ, e, map_smul, i2])
  · exact (i3 _ ((sp (X := .univ) (Set.image_univ.symm ▸ o.1)).2 _ (i1 x))).2 ((o.2 _ (i1 x)).2 fun g => (pb ((tz _).1 _ (i1 x)) (smul_mem _ _ (i1 x))).1 (by rw [← hτ, e, map_smul, i2]))
  · have pw : ∀ T : End C E, (∀ z ∈ B, T z ∈ B) → ∀ z ∈ Z, π (T (ι (π z))) ∈ W → T z ∈ W.comap π := fun T h z o w => by rwa [q T h z o] at w
    refine ⟨Z ⊓ W.comap π, le_inf bz fun z o => by rw [mem_comap, (i3 z (bz o)).2 o]; exact zero_mem _, inf_le_left, fun e => n0 (eq_bot_iff.2 fun x o => (i2 x).symm.trans ((i3 _ (i1 x)).2 (e ⟨i1 x, mem_comap.2 (by rwa [i2])⟩))),
      fun e => n1 (eq_top_iff.2 fun x _ => i2 x ▸ (e (i1 x)).2), fun z o => ⟨fun k => ⟨(az k).1 z o.1, pw _ (az k).2 z o.1 (hρ k _ ▸ (st _ o.2).1 k)⟩, fun g => ⟨(tz _).1 z o.1, pw _ (tz _).2 z o.1 (hτ _ _ ▸ (st _ o.2).2 g)⟩⟩, fun i => ?_⟩
    obtain ⟨T, h⟩ := sq i
    refine ⟨(LinearMap.llcomp C _ _ _ ι ∘ₗ LinearMap.lcomp C _ π) ∘ₗ T ∘ₗ π' i, fun u => ⟨fun z => i1 _, fun z o => by simp [(i3 z (bz o)).2 o], fun o => by simp [((j3 i).1 u (ba i o)).2 o], fun o k z w =>
      ⟨sub_mem (add_mem ((dz i k u o).1 z w.1) ((az k).1 _ (i1 _))) (i1 _), ?_⟩⟩⟩
    simpa [hQ, hρ, hα, i2, dv i k u o z w.1, q _ (az k).2 z w.1, (j3 i).2 _ (aa i k).2 u o] using (h (π' i u)).2 k _ w.2
end ProPGrothendieck.VirtuallySolubleAction
