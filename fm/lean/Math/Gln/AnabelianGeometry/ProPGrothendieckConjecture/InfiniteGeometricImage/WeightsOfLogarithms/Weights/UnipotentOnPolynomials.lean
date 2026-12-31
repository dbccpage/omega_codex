import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.LayerHomology

noncomputable section
namespace ProPGrothendieck.SO.F
open Module Polynomial Submodule
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {K R V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
def prodXSubC₄ (L : List K) : K[X] := (L.map fun κ => X - C κ).prod
theorem map_pow_apply_of_semiconj (f : V →ₗ[K] W) (g : End K V) (g' : End K W) (h : ∀ x, f (g x) = g' (f x)) (i : ℕ) (x) : f ((g ^ i) x) = (g' ^ i) (f x) :=
  (LinearMap.congr_fun (End.commute_pow_left_of_commute (f := f) (LinearMap.ext fun x => (h x).symm) i) x).symm
theorem wp_fin [FiniteDimensional K V] (δ : End K V) (g : Set K) (u t : Submodule K V) (st : ∀ a ∈ t, δ a ∈ t) (h : u ≤ (⨆ κ : g, δ.maxGenEigenspace κ) ⊔ t) :
    ∃ L : List K, (∀ κ ∈ L, κ ∈ g) ∧ ∀ a ∈ u, aeval δ (prodXSubC₄ L) a ∈ t := by
  let F : {L : List K // ∀ κ ∈ L, κ ∈ g} → Submodule K V := fun L => t.comap (aeval δ (prodXSubC₄ L.1))
  have sq : ∀ (q q' : K[X]) a, aeval δ q' a ∈ t → aeval δ (q * q') a ∈ t := fun q q' a m => by
    rw [map_mul]; exact aeval_apply_smul_mem_of_le_comap m q δ st
  obtain ⟨_, ⟨L, rfl⟩, mx⟩ := (wellFounded_gt (α := Submodule K V)).has_min (Set.range F) ⟨_, ⟨[], by simp⟩, rfl⟩
  have top : ∀ L', F L' ≤ F L := fun L' => by
    have e : prodXSubC₄ (L'.1 ++ L.1) = prodXSubC₄ L'.1 * prodXSubC₄ L.1 := by simp [prodXSubC₄]
    let M : {L : List K // ∀ κ ∈ L, κ ∈ g} := ⟨L'.1 ++ L.1, fun κ m => (List.mem_append.1 m).elim (L'.2 κ) (L.2 κ)⟩
    have a : F L ≤ F M := fun x m => show aeval δ (prodXSubC₄ (L'.1 ++ L.1)) x ∈ t from e ▸ sq _ _ x m
    have b : F L' ≤ F M := fun x m => show aeval δ (prodXSubC₄ (L'.1 ++ L.1)) x ∈ t from (e.trans (mul_comm _ _)) ▸ sq _ _ x m
    exact b.trans (a.eq_of_not_lt (mx _ ⟨M, rfl⟩)).ge
  refine ⟨L.1, L.2, fun a m => (h.trans (sup_le (iSup_le fun κ x n => ?_) fun x n => top ⟨[], by simp⟩ (by simpa [F, prodXSubC₄] using n)) : u ≤ F L) m⟩
  obtain ⟨k, e⟩ := (End.mem_maxGenEigenspace _ _ _).1 n
  refine top ⟨.replicate k κ, fun _ m => List.eq_of_mem_replicate m ▸ κ.2⟩ ?_
  simp [F, prodXSubC₄, Algebra.algebraMap_eq_smul_one, e]
theorem wp_alg [IsAlgClosed K] [Ring R] [Algebra K R] [FiniteDimensional K R] (S : R) (g : AddSubmonoid K) (u t J : Submodule K R) {r : ℕ} (hJ : J ^ r = ⊥) (uJ : u ≤ J)
    (su : ∀ a ∈ u, ⁅S, a⁆ ∈ u) (ut : ∀ a ∈ u, ∀ b ∈ t, ⁅a, b⁆ ∈ t) (uu : ∀ a b : u, ⁅a.1, b.1⁆ ∈ u) (π : u →ₗ[K] W) (N : End K W) (hN : ∀ κ ∈ spectrum K N, κ ∈ g)
    (hπ : ∀ a : u, π ⟨_, su _ a.2⟩ = N (π a)) (k : ∀ a, π a = 0 → a.1 ∈ t ⊔ span K {c | ∃ a b : u, c = ⁅a.1, b.1⁆}) :
    u ≤ (⨆ κ : (g : Set K), (LieModule.toEnd K R R S).maxGenEigenspace κ) ⊔ t := by
  set δ := LieModule.toEnd K R R S
  set G := ⨆ κ : (g : Set K), δ.maxGenEigenspace κ
  set B := span K {c | ∃ a b : u, c = ⁅a.1, b.1⁆}
  replace uu : ∀ a ∈ u, ∀ b ∈ u, ⁅a, b⁆ ∈ u := fun a m b n => uu ⟨a, m⟩ ⟨b, n⟩
  have GG : ∀ a ∈ G, ∀ b ∈ G, ⁅a, b⁆ ∈ G := fun a m b n => by
    refine iSup_induction _ (motive := fun a => ⁅a, b⁆ ∈ G) m (fun κ a m => ?_) (by simp) fun x y v w => by rw [add_lie]; exact add_mem v w
    refine iSup_induction _ (motive := fun b => ⁅a, b⁆ ∈ G) n (fun κ' b n => ?_) (by simp) fun x y v w => by rw [lie_add]; exact add_mem v w
    exact mem_iSup_of_mem (⟨κ + κ', add_mem κ.2 κ'.2⟩ : (g : Set K)) (LieModule.lie_mem_maxGenEigenspace_toEnd m n)
  let H := u ⊓ G ⊔ u ⊓ t
  have Hu : H ≤ u := sup_le inf_le_left inf_le_left
  have HH : ∀ a ∈ H, ∀ b ∈ H, ⁅a, b⁆ ∈ H := fun a m0 b n0 => by
    have mu := Hu m0
    obtain ⟨a, m, a', m', rfl⟩ := mem_sup.1 m0
    obtain ⟨b, n, b', n', rfl⟩ := mem_sup.1 n0
    rw [lie_add, add_lie a a' b, ← lie_skew a' b]
    exact add_mem (add_mem (mem_sup_left ⟨uu _ m.1 _ n.1, GG _ m.2 _ n.2⟩) (neg_mem (mem_sup_right ⟨uu _ n.1 _ m'.1, ut _ n.1 _ m'.2⟩))) (mem_sup_right ⟨uu _ mu _ n'.1, ut _ mu _ n'.2⟩)
  have Bu : B ≤ u := span_le.2 (by rintro _ ⟨a, b, rfl⟩; exact uu _ a.2 _ b.2)
  have h1 : u ≤ H ⊔ B := by
    refine (eq_iSup_inf_genEigenspace (f := δ) ⊤ su δ.iSup_maxGenEigenspace_eq_top).le.trans (iSup_le fun κ a m => ?_)
    by_cases c : κ ∈ g
    · exact mem_sup_left (mem_sup_left ⟨m.1, mem_iSup_of_mem (⟨κ, c⟩ : (g : Set K)) m.2⟩)
    obtain ⟨i, e⟩ := (End.mem_maxGenEigenspace _ _ _).1 m.2
    have un : IsUnit ((N - κ • 1) ^ i) := .pow _ (by
      have := (spectrum.notMem_iff.1 (mt (hN κ) c)).neg
      rwa [neg_sub, Algebra.algebraMap_eq_smul_one] at this)
    let d : End K u := δ.restrict su - κ • 1
    have e1 := map_pow_apply_of_semiconj π d (N - κ • 1) (fun a => by
      simp only [d, LinearMap.sub_apply, map_sub, LinearMap.smul_apply, map_smul, End.one_apply, ← hπ]; rfl) i ⟨a, m.1⟩
    have e2 := map_pow_apply_of_semiconj u.subtype d (δ - κ • 1) (fun _ => rfl) i ⟨a, m.1⟩
    rw [show (d ^ i) ⟨a, m.1⟩ = 0 from Subtype.ext (e2.trans e), map_zero] at e1
    obtain ⟨x, v, y, w, s⟩ := mem_sup.1 (k ⟨a, m.1⟩ (((End.isUnit_iff _).1 un).1 (e1.symm.trans (map_zero _).symm)))
    exact mem_sup.2 ⟨x, mem_sup_right ⟨(eq_sub_of_add_eq s).symm ▸ sub_mem m.1 (Bu w), v⟩, y, w, s⟩
  have h2 : ∀ i, u ≤ H ⊔ u ⊓ J ^ (i + 1) := fun i => by
    induction i with
    | zero => exact le_sup_of_le_right (le_inf le_rfl (by simpa using uJ))
    | succ i I =>
    have JJ : ∀ a ∈ u, ∀ b ∈ u ⊓ J ^ (i + 1), ⁅a, b⁆ ∈ u ⊓ J ^ (i + 1 + 1) := fun a m b n =>
      ⟨uu _ m _ n.1, sub_mem (_root_.pow_succ' J (i + 1) ▸ mul_mem_mul (uJ m) n.2) (_root_.pow_succ J (i + 1) ▸ mul_mem_mul n.2 (uJ m))⟩
    refine h1.trans (sup_le le_sup_left (span_le.2 ?_))
    rintro _ ⟨⟨a, mu⟩, ⟨b, nu⟩, rfl⟩
    obtain ⟨a, m, a', m', rfl⟩ := mem_sup.1 (I mu)
    obtain ⟨b, n, b', n', rfl⟩ := mem_sup.1 (I nu)
    show ⁅a + a', b + b'⁆ ∈ H ⊔ u ⊓ J ^ (i + 1 + 1)
    rw [lie_add, add_lie a a' b, ← lie_skew a' b]
    exact add_mem (add_mem (mem_sup_left (HH _ m _ n)) (neg_mem (mem_sup_right (JJ _ (Hu n) _ m')))) (mem_sup_right (JJ _ mu _ n'))
  refine (h2 r).trans ?_
  rw [_root_.pow_succ, hJ, bot_mul, inf_bot_eq, sup_bot_eq]
  exact sup_le_sup inf_le_right inf_le_right
theorem wp_two {A B : End K V} (c : Commute A B) (N : Submodule K V) (sa : ∀ x ∈ N, A x ∈ N) (sb : ∀ x ∈ N, B x ∈ N) {a b : ℕ} {v} (ha : ((A - 1) ^ a) v ∈ N) (hb : ((B - 1) ^ b) v ∈ N) :
    ((A * B - 1) ^ (a + b)) v ∈ N := by
  let P : Subring (End K V) := ⟨⟨⟨⟨{T | ∀ x ∈ N, T x ∈ N}, fun s t x m => s _ (t x m)⟩, fun _ m => m⟩, fun s t x m => add_mem (s x m) (t x m), fun _ _ => zero_mem _⟩, fun s x m => neg_mem (s x m)⟩
  have pa : A - 1 ∈ P := sub_mem sa (one_mem P)
  have pb : B - 1 ∈ P := sub_mem sb (one_mem P)
  have c1 : Commute (A - 1) B := c.sub_left (.one_left _)
  have c2 : Commute (A - 1) (B - 1) := c1.sub_right (.one_right _)
  have c3 : Commute B (B - 1) := (Commute.refl _).sub_right (.one_right _)
  rw [show A * B - 1 = B * (A - 1) + (B - 1) by rw [mul_sub, mul_one, ← c.eq, sub_add_sub_cancel], (c3.mul_left c2).add_pow', LinearMap.sum_apply]
  refine sum_mem fun ⟨i, j⟩ m => nsmul_mem (S := N) (x := ((B * (A - 1)) ^ i * (B - 1) ^ j) v) ?_ _
  have : i + j = a + b := by simpa using m
  by_cases h : b ≤ j
  · rw [← Nat.sub_add_cancel h, pow_add, ← mul_assoc]
    exact P.mul_mem (P.pow_mem (P.mul_mem sb pa) _) (P.pow_mem pb _) _ hb
  · rw [c1.symm.mul_pow, mul_assoc, (c2.pow_pow _ _).eq, ← Nat.sub_add_cancel (show a ≤ i by omega), pow_add (A - 1), ← mul_assoc, ← mul_assoc]
    exact P.mul_mem (P.mul_mem (P.pow_mem sb _) (P.pow_mem pb _)) (P.pow_mem pa _) _ ha
end
section
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂ iteratedDifferenceLinearMap)
open ProPGrothendieck.SurfaceGroupOuterActions.A (iteratedDifference_append a2_pre)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} {c : ℕ} {f : Y.Q → ℂ_[p]} {k : MulAut Y.Q}
variable (U c) in
def polynomialsSupportedOn : Submodule ℂ_[p] (Y.Q → ℂ_[p]) where
  carrier := {f | VirtuallySolubleAction.lgP U c f ∧ ∀ y ∉ U, f y = 0}
  add_mem' a b := ⟨⟨a.1.1.add b.1.1, fun l u v => ((iteratedDifferenceLinearMap l).map_add _ _).trans ((congrArg₂ (· + ·) (a.1.2 l u v) (b.1.2 l u v)).trans (add_zero _))⟩, fun y m => by simp [a.2 y m, b.2 y m]⟩
  zero_mem' := ⟨⟨continuous_const, fun l _ _ => (iteratedDifferenceLinearMap l).map_zero⟩, fun _ _ => rfl⟩
  smul_mem' t _ a := ⟨⟨a.1.1.const_smul t, fun l u v => ((iteratedDifferenceLinearMap l).map_smul _ _).trans ((congrArg (t • ·) (a.1.2 l u v)).trans (smul_zero _))⟩, fun y m => by simp [a.2 y m]⟩
theorem wp_k (ck : Continuous k) (ko : ∀ y, k y ∈ U ↔ y ∈ U) (h : f ∈ polynomialsSupportedOn U c) : pb k f ∈ polynomialsSupportedOn U c := ⟨⟨h.1.1.comp ck, fun l u v => (a2_pre k.toMonoidHom l f).trans (by
  rw [h.1.2 _ (by simpa using u) (by simpa using fun x m => (ko x).2 (v x m))]; rfl)⟩, fun y m => h.2 _ (mt (ko y).1 m)⟩
theorem wp_dn (h : f ∈ polynomialsSupportedOn U (c + 1)) {x} (m : x ∈ U) : IteratedDifference₂ [x] f ∈ polynomialsSupportedOn U c := ⟨⟨(h.1.1.comp (continuous_const_mul x)).sub h.1.1, fun l u v => (iteratedDifference_append ..).symm.trans
  (h.1.2 _ (by simp [u]) fun y n => (List.mem_append.1 n).elim (v y) fun n => List.mem_singleton.1 n ▸ m)⟩, fun y n => by simp [IteratedDifference₂, h.2 y n, h.2 (x * y) (by rwa [U.mul_mem_cancel_left m])]⟩
theorem wp_up {c'} (h : f ∈ polynomialsSupportedOn U c') (a : ∀ x ∈ U, IteratedDifference₂ [x] f ∈ polynomialsSupportedOn U c) : f ∈ polynomialsSupportedOn U (c + 1) := ⟨⟨h.1.1, fun l u v => by
  obtain rfl | ⟨l, x, rfl⟩ := l.eq_nil_or_concat'
  · cases u
  exact (iteratedDifference_append ..).trans ((a x (v x (by simp))).1.2 l (by simpa using u) fun y n => v y (by simp [n]))⟩, h.2⟩
theorem wp_con (h : Continuous f) (l : List Y.Q) : ∀ y, Continuous fun x => IteratedDifference₂ l (IteratedDifference₂ [x] f) y := by
  induction l with
  | nil => exact fun y => (h.comp (continuous_mul_const y)).sub continuous_const
  | cons a l I => exact fun y => (I _).sub (I _)
theorem unipotent_on_polynomialsSupportedOn (o : IsOpen (U : Set Y.Q)) (ck : Continuous k) (ko : ∀ y, k y ∈ U ↔ y ∈ U) {m : ℕ} (e : EqOnHomology U ((pb k - 1) ^ m) 0) (c : ℕ) : ∃ M : ℕ, ∀ f ∈ polynomialsSupportedOn U (c + 1), ((pb k - 1) ^ M) f = 0 := by
  classical
  induction c with
  | zero =>
    refine ⟨1, fun f h => funext fun y => ?_⟩
    have a : ∀ x ∈ U, f x = f 1 := fun x n => by simpa [IteratedDifference₂, sub_eq_zero] using congrFun (h.1.2 [x] rfl (by simpa using n)) 1
    rw [pow_one]
    refine sub_eq_zero.2 (show f (k y) = f y from ?_)
    by_cases n : y ∈ U
    · rw [a _ n, a _ ((ko y).2 n)]
    · rw [h.2 _ n, h.2 _ (mt (ko y).1 n)]
  | succ c I =>
  obtain ⟨M, I⟩ := I
  refine ⟨M + (m + M), fun f h => ?_⟩
  let β : (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] Y.Q → Y.Q → ℂ_[p] := .pi fun x => if x ∈ U then iteratedDifferenceLinearMap [x] else 0
  have b1 : ∀ f, ∀ x ∈ U, β f x = IteratedDifference₂ [x] f := fun f x n => LinearMap.congr_fun (if_pos n) f
  have b2 : ∀ f, ∀ x ∉ U, β f x = 0 := fun f x n => LinearMap.congr_fun (if_neg n) f
  have b3 : ∀ x, β f x ∈ polynomialsSupportedOn U (c + 1) := fun x => if n : x ∈ U then b1 f x n ▸ wp_dn h n else b2 f x n ▸ zero_mem _
  let A : End ℂ_[p] (Y.Q → Y.Q → ℂ_[p]) := .funLeft _ _ k
  let B : End ℂ_[p] (Y.Q → Y.Q → ℂ_[p]) := (pb k).compLeft _
  have t := wp_two (A := A) (B := B) rfl (.pi .univ fun _ => polynomialsSupportedOn U c) (fun v n x _ => n _ trivial) (fun v n x _ => wp_k ck ko (n x trivial)) (a := m) (b := M) (v := β f) (fun x _ => ?_)
    fun x _ => Set.mem_of_eq_of_mem ((map_pow_apply_of_semiconj (.proj x) (B - 1) (pb k - 1) (fun _ => rfl) M (β f)).trans (I (β f x) (b3 x))) (zero_mem (polynomialsSupportedOn U c))
  · rw [pow_add, End.mul_apply]
    refine I _ (wp_up (End.pow_apply_mem_of_forall_mem _ (fun g n => sub_mem (wp_k ck ko n) n) f h) fun x n => ?_)
    rw [← b1 _ x n, map_pow_apply_of_semiconj β (pb k - 1) (A * B - 1) fun g => ?_]
    · exact t x trivial
    refine (map_sub ..).trans (congrArg (· - _) (funext fun x => show β (pb k g) x = pb k (β g (k x)) from ?_))
    by_cases n : x ∈ U
    · rw [b1 _ _ n, b1 _ _ ((ko x).2 n)]
      exact funext fun y => congrArg (g · - _) (map_mul k x y)
    · rw [b2 _ _ n, b2 _ _ (mt (ko x).1 n), map_zero]
  have w := End.pow_apply_mem_of_forall_mem (f' := A - 1) (p := .pi .univ fun _ => polynomialsSupportedOn U (c + 1)) m (fun v n x _ => sub_mem (n _ trivial) (n _ trivial)) (β f) (fun x _ => b3 x) x trivial
  refine ⟨⟨w.1.1, fun l u v => funext fun y => ?_⟩, w.2⟩
  refine congrFun ((map_pow_apply_of_semiconj (((LinearMap.proj y : (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] _) ∘ₗ iteratedDifferenceLinearMap l).compLeft Y.Q) (A - 1) (pb k - 1) (fun _ => map_sub ..) m (β f)).trans (e _ ?_)) x
  show IsZeroExtendedHom U fun x => IteratedDifference₂ l (β f x) y
  have z : ∀ x ∉ U, IteratedDifference₂ l (β f x) y = 0 := fun x n => b2 f x n ▸ congrFun (iteratedDifferenceLinearMap l).map_zero y
  refine ⟨((IsClopen.continuous_indicator ⟨U.isClosed_of_isOpen o, o⟩ (wp_con h.1.1 l y))).congr fun x => ?_, z, fun x n x' n' => ?_⟩
  · by_cases n : x ∈ U
    · rw [b1 _ _ n]; exact Set.indicator_of_mem n _
    · rw [z _ n]; exact Set.indicator_of_notMem n _
  dsimp only
  rw [b1 _ _ n, b1 _ _ n', b1 _ _ (mul_mem n n'), show IteratedDifference₂ [x * x'] f = IteratedDifference₂ [x'] (IteratedDifference₂ [x] f) + (IteratedDifference₂ [x] f + IteratedDifference₂ [x'] f) from funext fun y => by simp only [IteratedDifference₂, mul_assoc, Pi.add_apply]; ring,
    SurfaceGroupOuterActions.A.a2_add, SurfaceGroupOuterActions.A.a2_add, (wp_dn (wp_dn h n) n').1.2 l u v, zero_add]
  rfl
end
end ProPGrothendieck.SO.F
