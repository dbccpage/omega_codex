import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part09

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open ProPGrothendieck.CurveTowers.S Finset
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p} {t a b z : X.E} {o : ValuationSubring X.E → X.E → ℤ} {W W' O : ValuationSubring X.E} {γ : X.F}
theorem l4_two {A : Type} [AddCommGroup A] (f g : A →+ ℤ) {s s' : A} (u : f s = 1) (v : g s' = 1) (e : ∀ a, 0 ≤ f a ↔ 0 ≤ g a) (a : A) : f a = g a := by
  have k : ∀ a, g a = f a * g s := fun a => by
    have h := (e (a - f a • s)).1 (by simp [u])
    have h' := (e (-(a - f a • s))).1 (by simp [u])
    simp only [map_neg, map_sub, map_zsmul, smul_eq_mul] at h h'
    omega
  rw [k, Int.eq_one_of_mul_eq_one_left ((e s).1 (by omega)) ((k s').symm.trans v), mul_one]
def subfieldOfSubgroup (V : Subgroup X.F) : Subfield X.E := (FixedPoints.subfield V X.E).copy {a | X.IsFixedBySubgroup₆ V a} (Set.ext fun _ => ⟨fun o γ => o γ γ.2, fun o γ m => o ⟨γ, m⟩⟩)
theorem l4_c (V : Subgroup X.F) (c : X.k) : algebraMap _ X.E c ∈ subfieldOfSubgroup V := fun γ _ => smul_algebraMap γ c
theorem l4_up (V : Subgroup X.F) (h : X.IsFixedBySubgroup₆ ⊤ a) : a ∈ subfieldOfSubgroup V := fun γ _ => h γ trivial
theorem l4_G (h : a ∈ W) : valuationOrderCondition W 1 a := fun s m => mul_mem h (by rw [zpow_one]; exact (W.valuation_le_one_iff s).1 m.2.2.1.le)
theorem valuationOrderCondition_sub {d} (h : valuationOrderCondition W d a) (h' : valuationOrderCondition W d b) : valuationOrderCondition W d (a - b) := fun s m => by rw [sub_mul]; exact sub_mem (h s m) (h' s m)
theorem l4_R {V σ β} (be : IsLevelMapOver X V σ β) : ∃ R : subfieldOfSubgroup V →+* X.E, ∀ a, R a = β a :=
  ⟨.mk' ⟨⟨fun a => β a, by simpa using be.2.1 1⟩, fun a b => (be.2.2 _ _ a.2 b.2).2⟩ fun a b => (be.2.2 _ _ a.2 b.2).1, fun _ => rfl⟩
def carriesValuationSubring (V : Subgroup X.F) (β : X.E → X.E) (W W' : ValuationSubring X.E) : Prop := IsPlaceTrivialOnConstants X.k W ∧ IsPlaceTrivialOnConstants X.k W' ∧ ∀ a, X.IsFixedBySubgroup₆ V a → (β a ∈ W' ↔ a ∈ W)
theorem l4_fr (ok : IsUnramifiedOrdinaryGenusOne X) (w : IsPlaceTrivialOnConstants X.k O) {g g' : X.F} (e : g • O = g' • O) : g = g' :=
  (inv_mul_eq_one.1 (ok.2.2.2.2.2.2.2.1 O (g'⁻¹ * g) w (by rw [mul_smul, e, inv_smul_smul]))).symm
theorem placesInDistinctOrbits_smul_of_injective (ok : IsUnramifiedOrdinaryGenusOne X) (w : IsPlaceTrivialOnConstants X.k O) {V : Subgroup X.F} [V.Normal] {I : Type} {g : I → X.F} (i : Function.Injective fun i => (g i : X.F ⧸ V)) : PlacesInDistinctOrbits X V fun i => g i • O :=
  fun _ => ⟨place_smul₂ w _, fun _ ν m e => i (by
    rw [← mul_smul] at e
    simp only [← l4_fr ok w e, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff ν).2 m, one_mul])⟩
theorem l4_sum {V : Subgroup X.F} {I J : Type} {S : I → ValuationSubring X.E} {T : J → ValuationSubring X.E} (u : PlacesInDistinctOrbits X V S) (v : PlacesInDistinctOrbits X V T) (n : ∀ i j (ν : X.F), ν • S i ≠ T j) : PlacesInDistinctOrbits X V (Sum.elim S T) := by
  rintro (i | i)
  · refine ⟨(u i).1, ?_⟩
    rintro (j | j) ν m e
    exacts [congrArg _ ((u i).2 j ν m e), (n _ _ _ e).elim]
  · refine ⟨(v i).1, ?_⟩
    rintro (j | j) ν m e
    exacts [(n j i ν⁻¹ (inv_smul_eq_iff.2 (Eq.symm e))).elim, congrArg _ ((v i).2 j ν m e)]
namespace l4H
variable (H : l4H t o)
include H
theorem mem (w : IsPlaceTrivialOnConstants X.k W) (n : a ≠ 0) : a ∈ W ↔ 0 ≤ o W a := by
  obtain ⟨s, h, -⟩ := H.par w
  exact Iff.trans ⟨fun m _ _ => by simpa using m, fun m => by simpa using m s h⟩ (H.g 0 w n)
theorem one (w : IsPlaceTrivialOnConstants X.k W) : o W 1 = 0 := by simpa using H.mul w one_ne_zero one_ne_zero
theorem div (w : IsPlaceTrivialOnConstants X.k W) (n : a ≠ 0) (n' : b ≠ 0) : o W (a / b) = o W a - o W b := by
  have := H.mul w (div_ne_zero n n') n'
  rw [div_mul_cancel₀ _ n'] at this
  omega
theorem prod (w : IsPlaceTrivialOnConstants X.k W) {I : Type} (s : Finset I) {f : I → X.E} (n : ∀ i, f i ≠ 0) : o W (∏ i ∈ s, f i) = ∑ i ∈ s, o W (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact H.one w
  | cons i s _ h => rw [prod_cons, sum_cons, H.mul w (n i) (prod_ne_zero_iff.2 fun i _ => n i), h]
theorem pow (w : IsPlaceTrivialOnConstants X.k W) (n : a ≠ 0) (k : ℕ) : o W (a ^ k) = k * o W a := by simpa using H.prod w (range k) fun _ => n
theorem cst (w : IsPlaceTrivialOnConstants X.k W) (n : a ≠ 0) (c : ∃ c, a = algebraMap X.k X.E c) : o W a = 0 := by
  obtain ⟨c, rfl⟩ := c
  have u := (H.mem w n).1 (SurfaceActionLimitTower.A.place_algebraMap_mem w c)
  have v := (H.mem w (one_div_ne_zero n)).1 (by simpa using SurfaceActionLimitTower.A.place_algebraMap_mem w c⁻¹)
  rw [H.div w one_ne_zero n, H.one w] at v
  omega
theorem tr {L : Type} [Field L] (i j : L →+* X.E) (w : IsPlaceTrivialOnConstants X.k W) (w' : IsPlaceTrivialOnConstants X.k W') (e : ∀ a, i a ∈ W ↔ j a ∈ W') (r : ∀ s, X.IsFixedBySubgroup₆ ⊤ s → s ∈ i.range ∧ s ∈ j.range) {a : L} (n : a ≠ 0) : o W (i a) = o W' (j a) := by
  have k : ∀ (i : L →+* X.E) W, IsPlaceTrivialOnConstants X.k W → (∀ s, X.IsFixedBySubgroup₆ ⊤ s → s ∈ i.range) → ∃ f : Additive Lˣ →+ ℤ, (∀ a, f a = o W (i a.toMul)) ∧ ∃ s, f s = 1 := fun i W w r => by
    obtain ⟨s, h, n, e⟩ := H.par w
    obtain ⟨s, rfl⟩ := r s h.2.1
    exact ⟨.mk' _ fun a b => by simpa using H.mul w (by simp) (by simp), fun _ => rfl, .ofMul (.mk0 s (by simpa using n)), e⟩
  obtain ⟨f, f1, s, u⟩ := k i W w fun s h => (r s h).1
  obtain ⟨g, g1, s', v⟩ := k j W' w' fun s h => (r s h).2
  simpa [f1, g1] using l4_two f g u v (fun a => by rw [f1, g1, ← H.mem w (by simp), ← H.mem w' (by simp), e]) (.ofMul (.mk0 a n))
theorem sm (w : IsPlaceTrivialOnConstants X.k W) (n : a ≠ 0) (γ : X.F) : o (γ • W) (γ • a) = o W a :=
  H.tr (MulSemiringAction.toRingHom _ _ γ) (.id _) (place_smul₂ w γ) w (fun _ => ValuationSubring.smul_mem_pointwise_smul_iff) (fun s h => ⟨⟨s, h γ trivial⟩, s, rfl⟩) n
theorem ext {L : Type} [Field L] (i j : L →+* X.E) (w : IsPlaceTrivialOnConstants X.k W) (r : ∀ s, X.IsFixedBySubgroup₆ ⊤ s → s ∈ i.range) (c : ∀ c, ∃ a c', j a = algebraMap X.k _ c ∧ i a = algebraMap X.k _ c') :
    ∃ W', IsPlaceTrivialOnConstants X.k W' ∧ ∀ a, j a ∈ W' ↔ i a ∈ W := by
  obtain ⟨W', e⟩ := PadicSimpsonCocycles.exists_valuationSubring_extension j (W.comap i)
  have k : ∀ a, j a ∈ W' ↔ i a ∈ W := fun a => SetLike.ext_iff.1 e a
  refine ⟨W', SurfaceActionLimitTower.A.place_of_ne_top_of_isAlgClosed ?_ fun d => ?_, k⟩
  · rintro rfl
    obtain ⟨s, h, n, -⟩ := H.par w
    obtain ⟨s, rfl⟩ := r s h.2.1
    exact inv_notMem_of_valuation_lt_one h.2.2.1 n (by simpa using (k s⁻¹).1 trivial)
  · obtain ⟨a, c', u, v⟩ := c d
    rw [← u, k, v]; exact SurfaceActionLimitTower.A.place_algebraMap_mem w _
theorem n1 (V : OpenSubgroup X.F) (w : IsPlaceTrivialOnConstants X.k O) (f : X.IsFixedBySubgroup₆ V a) (g : valuationOrderCondition O 1 a) (m : ∀ W, IsPlaceTrivialOnConstants X.k W → (∀ γ ∈ V, γ • O ≠ W) → a ∈ W) : ∃ c, a = algebraMap X.k X.E c := by
  obtain ⟨u, -, -, k⟩ := H.rr V (fun _ : Unit => O) (fun _ => 1) (fun _ => ⟨w, fun _ _ _ _ => rfl⟩) rfl
  obtain ⟨c, e⟩ := k 1 ⟨(subfieldOfSubgroup _).one_mem, fun _ => l4_G (one_mem _), fun W _ => one_mem _⟩
  obtain ⟨c', rfl⟩ := k a ⟨f, fun _ => g, fun W w => m W w.1 (w.2 ())⟩
  have : c ≠ 0 := by rintro rfl; simp at e
  exact ⟨c' / c, by rw [Algebra.algebraMap_eq_smul_one, ← e, smul_smul, div_mul_cancel₀ _ this]⟩
variable {V : Subgroup X.F} {σ β} (be : IsLevelMapOver X V σ β)
include be
theorem fw (w : IsPlaceTrivialOnConstants X.k W) : ∃ W', carriesValuationSubring V β W W' := by
  obtain ⟨R, r⟩ := l4_R be
  obtain ⟨W', u, v⟩ := H.ext (subfieldOfSubgroup V).subtype R w (fun s h => ⟨⟨s, l4_up V h⟩, rfl⟩) fun c => ⟨⟨_, l4_c V (σ.symm c)⟩, _, by simp [r, be.2.1], rfl⟩
  exact ⟨W', w, u, fun a h => by simpa [r] using v ⟨a, h⟩⟩
theorem bw (w : IsPlaceTrivialOnConstants X.k W') : ∃ W, carriesValuationSubring V β W W' := by
  obtain ⟨R, r⟩ := l4_R be
  obtain ⟨W, u, v⟩ := H.ext R (subfieldOfSubgroup V).subtype w (fun s h => let ⟨a, m, e⟩ := be.1.2.2 (l4_up V h); ⟨⟨a, m⟩, (r _).trans e⟩) fun c => ⟨⟨_, l4_c V c⟩, _, rfl, (r _).trans (be.2.1 c)⟩
  exact ⟨W, u, w, fun a h => by simpa [r] using (v ⟨a, h⟩).symm⟩
theorem mv (m : carriesValuationSubring V β W W') (f : X.IsFixedBySubgroup₆ V a) (n : a ≠ 0) : o W' (β a) = o W a := by
  obtain ⟨R, r⟩ := l4_R be
  simpa [r] using H.tr R (subfieldOfSubgroup V).subtype m.2.1 m.1 (fun a => r a ▸ m.2.2 a a.2) (fun s h => let ⟨a, m, e⟩ := be.1.2.2 (l4_up V h); ⟨⟨⟨a, m⟩, (r _).trans e⟩, ⟨s, l4_up V h⟩, rfl⟩)
    (a := ⟨a, f⟩) fun e => n (congrArg Subtype.val e)
end l4H
theorem levelMap_dlog [Fact p.Prime] (H : l4H t o) (ok : IsUnramifiedOrdinaryGenusOne X) (w : IsPlaceTrivialOnConstants X.k O) {V : OpenSubgroup X.F} {σ β} (be : IsLevelMapOver X V σ β) (f : X.IsFixedBySubgroup₆ V a) : β (X.d a / a) * X.d (β X.x) = X.d (β a) / β a := by
  obtain ⟨R, r⟩ := l4_R be
  obtain ⟨s, h, -⟩ := H.par w
  have dk : ∀ a, X.IsFixedBySubgroup₆ V a → X.d a ∈ subfieldOfSubgroup V.toSubgroup := fun a f γ m => by rw [← ok.2.2.2.2.2.1, f γ m]
  have sk := l4_up V.toSubgroup h.2.1
  have k : ∀ a, X.IsFixedBySubgroup₆ V a → ∃ u, β (X.d a) = u * β (X.d s) ∧ X.d (β a) = u * X.d (β s) := fun a f => by
    obtain ⟨b, m, rfl⟩ := H.bas V h f
    lift b to Fin p → subfieldOfSubgroup V.toSubgroup using m
    lift s to subfieldOfSubgroup V.toSubgroup using sk
    refine ⟨∑ i, R (b i) ^ p * (i.1 * R s ^ (i.1 - 1)), ?_, ?_⟩
    · have := r ((∑ i, b i ^ p * (i.1 * s ^ (i.1 - 1))) * ⟨_, dk s s.2⟩)
      rw [p2L.der]
      simpa [r ⟨_, dk s s.2⟩] using this.symm
    · have := r (∑ i, b i ^ p * s ^ i.1)
      rw [← r s, ← p2L.der]
      exact congrArg _ (by simpa using this.symm)
  obtain ⟨u, u1, u2⟩ := k a f
  obtain ⟨v, v1, v2⟩ := k _ (l4_up _ ok.2.2.2.1)
  rw [ok.2.2.2.2.1, show β 1 = 1 by simpa using be.2.1 1] at v1
  have := r (⟨_, dk a f⟩ / ⟨a, f⟩)
  rw [map_div₀, r, r] at this
  rw [show β (X.d a / a) = _ from this.symm, u1, u2, v2]
  linear_combination (-u * X.d (β s) / β a) * v1
end ProPGrothendieck.CurveTowers.A.H
