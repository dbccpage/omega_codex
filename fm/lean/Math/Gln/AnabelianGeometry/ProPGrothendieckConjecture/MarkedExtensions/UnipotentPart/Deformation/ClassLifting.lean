import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Deformation.Basis

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Submodule
section
variable {O O' R A J : Type} [Group O] [TopologicalSpace O] [Group O'] [TopologicalSpace O'] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CommRing A] [Fintype J]
  {θ : O →* R} {a : R →+* A} {z : J → O} {d : J → R}
def cocyclesGivenByRelationValues (θ : O →* R) (z : J → O) (d : J → R) : Prop := (∀ v, ∑ i, d i * v i = 0 ↔ ∃ y, IsContinuousCocycle₃ θ y ∧ y ∘ z = v) ∧ ∃ T : O → J → R, ∀ y, IsContinuousCocycle₃ θ y → ∀ x, y x = ∑ i, T x i * y (z i)
theorem isContinuousCocycle_sub_one₂ (h : Continuous θ) : IsContinuousCocycle₃ θ fun x => θ x - 1 := ⟨by fun_prop, fun x y => by simp only [map_mul]; ring⟩
theorem sub_one_mem_cocycleSpan (h : Continuous θ) : (fun x => a (θ x) - 1) ∈ CocycleSpan θ a := subset_span ⟨_, isContinuousCocycle_sub_one₂ h, funext fun x => by simp⟩
omit [IsTopologicalRing R]
theorem comp_mem_cocycleSpan₂ {θ' : O' →* R} (g : O' →* O) (c : Continuous g) (e : ∀ x, θ (g x) = θ' x) {w} (m : w ∈ CocycleSpan θ a) : w ∘ g ∈ CocycleSpan θ' a :=
  span_le (p := (CocycleSpan θ' a).comap (LinearMap.funLeft A A g)).2 (by
    rintro _ ⟨y, h, rfl⟩
    exact subset_span ⟨y ∘ g, ⟨h.1.comp c, fun u v => by simp [h.2, e]⟩, rfl⟩) m
theorem s5_k1 (H : cocyclesGivenByRelationValues θ z d) {w} (m : w ∈ CocycleSpan θ a) : ∑ i, a (d i) * w (z i) = 0 ∧ ((∀ i, w (z i) = 0) → w = 0) := by
  obtain ⟨T, h⟩ := H.2
  suffices ∑ i, a (d i) * w (z i) = 0 ∧ ∀ x, w x = ∑ i, a (T x i) * w (z i) from ⟨this.1, fun e => funext fun x => by simp [this.2 x, e]⟩
  induction m using span_induction with
  | mem _ m =>
    obtain ⟨y, u, rfl⟩ := m
    exact ⟨by simpa using congrArg a ((H.1 _).2 ⟨y, u, rfl⟩), fun x => by simpa using congrArg a (h y u x)⟩
  | zero => simp
  | add u v _ _ i j => exact ⟨by simp [mul_add, Finset.sum_add_distrib, i.1, j.1], fun x => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ← i.2, ← j.2]⟩
  | smul c u _ i => exact ⟨by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, i.1, mul_zero],
      fun x => by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, ← i.2]⟩
theorem s5_k2 (H : cocyclesGivenByRelationValues θ z d) {k} (u : IsUnit (a (d k))) (v : J → A) (e : ∑ i, a (d i) * v i = 0) : ∃ w ∈ CocycleSpan θ a, ∀ i, w (z i) = v i := by
  classical
  choose y y1 y2 using fun j => (H.1 (Pi.single j (d k) - Pi.single k (d j))).1 (by simp [mul_sub, Pi.single_apply, mul_comm])
  obtain ⟨s, hs⟩ := u.exists_left_inv
  refine ⟨s • ∑ j, v j • a ∘ y j, smul_mem _ _ (sum_mem fun j _ => smul_mem _ _ (subset_span ⟨_, y1 j, rfl⟩)), fun i => ?_⟩
  have : ∀ j i, y j (z i) = _ := fun j i => congrFun (y2 j) i
  simp only [mul_comm (a _)] at e
  by_cases h : i = k <;> simp [this, Pi.single_apply, apply_ite a, mul_sub, h, e, mul_left_comm s, hs]
end
section
variable {O O' R K : Type} [Group O] [TopologicalSpace O] [TopologicalSpace O'] [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
variable (R K O) in
def continuousUpToDenominator : Submodule K (O → K) where
  carrier := {w | ∃ δ ≠ 0, ∃ y : O → R, Continuous y ∧ ∀ x, algebraMap R K δ * w x = algebraMap R K (y x)}
  zero_mem' := ⟨1, one_ne_zero, 0, continuous_const, by simp⟩
  add_mem' := fun ⟨δ, a, y, b, c⟩ ⟨δ', a', y', b', c'⟩ => ⟨δ * δ', mul_ne_zero a a', fun x => δ' * y x + δ * y' x, by fun_prop, fun x => by simp [← c, ← c']; ring⟩
  smul_mem' := fun s w ⟨δ, a, y, b, c⟩ => by
    obtain ⟨u, v, h, rfl⟩ := IsFractionRing.div_surjective (A := R) s
    have := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) h
    exact ⟨δ * v, mul_ne_zero a (nonZeroDivisors.ne_zero h), fun x => u * y x, by fun_prop, fun x => by simp [← c]; field_simp⟩
omit [Group O] in
theorem s5_q1 {y : O → R} (h : Continuous y) : algebraMap R K ∘ y ∈ continuousUpToDenominator O R K := ⟨1, one_ne_zero, y, h, by simp⟩
omit [Group O] in
theorem s5_q2 {w} (h : w ∈ continuousUpToDenominator O R K) {g : O' → O} (c : Continuous g) : w ∘ g ∈ continuousUpToDenominator O' R K := let ⟨δ, a, y, b, e⟩ := h; ⟨δ, a, y ∘ g, b.comp c, fun _ => e _⟩
variable {θ χ : O →* R} {m : O → R}
theorem mem_extensionCocycleSpan_iff {c b : O → K} : (c, b) ∈ ExtensionCocycleSpan θ (algebraMap R K) χ m ↔ c ∈ continuousUpToDenominator O R K ∧ b ∈ continuousUpToDenominator O R K ∧ ∀ x y, b (x * y) = b x + algebraMap R K (θ x) * b y ∧
    c (x * y) = c x + algebraMap R K (χ x * θ x) * c y + algebraMap R K (m x * θ x) * b y := by
  constructor
  · intro h
    refine span_induction (p := fun w _ => w.1 ∈ continuousUpToDenominator O R K ∧ w.2 ∈ continuousUpToDenominator O R K ∧ ∀ x y, w.2 (x * y) = w.2 x + algebraMap R K (θ x) * w.2 y ∧
      w.1 (x * y) = w.1 x + algebraMap R K (χ x * θ x) * w.1 y + algebraMap R K (m x * θ x) * w.2 y) ?_ (by simp) (fun u v _ _ i j => ⟨add_mem i.1 j.1, add_mem i.2.1 j.2.1, fun x y => ?_⟩)
      (fun s u _ i => ⟨smul_mem _ _ i.1, smul_mem _ _ i.2.1, fun x y => ?_⟩) h
    · rintro _ ⟨c, b, u, v, w, rfl⟩
      exact ⟨s5_q1 v, s5_q1 u.1, fun x y => by simp [u.2, w]⟩
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, i.2.2, j.2.2]
      constructor <;> ring
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, i.2.2, smul_eq_mul]
      constructor <;> ring
  · rintro ⟨⟨δ, a, u, s, e⟩, ⟨δ', a', v, s', e'⟩, h⟩
    have i := IsFractionRing.injective R K
    have n := (map_ne_zero_iff _ i).2 (mul_ne_zero a a')
    rw [← smul_mem_iff _ n]
    refine subset_span ⟨fun x => δ' * u x, fun x => δ * v x, ⟨by fun_prop, fun x y => i ?_⟩, by fun_prop, fun x y => i ?_, Prod.ext (funext fun x => ?_) (funext fun x => ?_)⟩ <;>
      simp only [map_add, map_mul, ← e, ← e', h, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Function.comp] <;> ring
theorem mem_cocycleSpan_algebraMap_iff {b : O → K} : b ∈ CocycleSpan θ (algebraMap R K) ↔ b ∈ continuousUpToDenominator O R K ∧ ∀ x y, b (x * y) = b x + algebraMap R K (θ x) * b y := by
  constructor
  · intro h
    have := (mem_extensionCocycleSpan_iff (χ := 1) (m := 0)).1 (span_le (p := (ExtensionCocycleSpan θ _ 1 0).comap (LinearMap.inr K _ _)).2 (by
      rintro _ ⟨y, u, rfl⟩
      exact subset_span ⟨0, y, u, continuous_const, by simp, Prod.ext (funext fun _ => by simp) rfl⟩) h)
    exact ⟨this.2.1, fun x y => (this.2.2 x y).1⟩
  · intro h
    refine span_le (p := (CocycleSpan θ _).comap (LinearMap.snd K _ _)).2 ?_ ((mem_extensionCocycleSpan_iff (χ := 1) (m := 0)).2 ⟨zero_mem _, h.1, by simpa using h.2⟩)
    rintro _ ⟨c, b, u, -, -, rfl⟩
    exact subset_span ⟨b, u, rfl⟩
theorem s5_y0 {c : O → K} : (c, 0) ∈ ExtensionCocycleSpan θ (algebraMap R K) χ m ↔ c ∈ CocycleSpan (χ * θ) (algebraMap R K) := by
  simp [mem_extensionCocycleSpan_iff, mem_cocycleSpan_algebraMap_iff]
omit [IsDomain R] [IsFractionRing R K] in
theorem mul_sub_one_mem_extensionCocycleSpan (h : Continuous θ) (u : IsContinuousCocycle₃ χ m) : ((fun x => algebraMap R K (m x * θ x)), fun x => algebraMap R K (θ x) - 1) ∈ ExtensionCocycleSpan θ (algebraMap R K) χ m :=
  subset_span ⟨fun x => m x * θ x, _, isContinuousCocycle_sub_one₂ h, u.1.mul h, fun x y => by simp only [u.2, map_mul]; ring, Prod.ext rfl (funext fun x => by simp)⟩
theorem comp_mem_extensionCocycleSpan [Group O'] {θ' χ' : O' →* R} {m' : O' → R} (g : O' →* O) (h : Continuous g) (e : ∀ x, θ (g x) = θ' x ∧ χ (g x) = χ' x ∧ m (g x) = m' x) {c b : O → K}
    (u : (c, b) ∈ ExtensionCocycleSpan θ (algebraMap R K) χ m) : (c ∘ g, b ∘ g) ∈ ExtensionCocycleSpan θ' (algebraMap R K) χ' m' :=
  let ⟨i, j, k⟩ := mem_extensionCocycleSpan_iff.1 u; mem_extensionCocycleSpan_iff.2 ⟨s5_q2 i h, s5_q2 j h, fun x y => by simp only [Function.comp, map_mul g, k, e, and_self]⟩
theorem s5_c {J : Type} [Fintype J] {z : J → O} {d u : J → R} {k} (n : d k ≠ 0) (H : ∀ b, IsContinuousCocycle₃ θ b → ∀ v : J → R, ∑ i, d i * v i = ∑ i, u i * b (z i) →
    ∃ c, Continuous c ∧ ∀ x y, c (x * y) = c x + χ x * θ x * c y + m x * θ x * b y) {b} (h : b ∈ CocycleSpan θ (algebraMap R K)) : ∃ c, (c, b) ∈ ExtensionCocycleSpan θ (algebraMap R K) χ m := by
  classical
  obtain ⟨⟨c, _⟩, e, rfl⟩ := span_le (p := (ExtensionCocycleSpan θ (algebraMap R K) χ m).map (LinearMap.snd K _ _)).2 (by
    rintro _ ⟨y, a, rfl⟩
    have a' : IsContinuousCocycle₃ θ fun x => d k * y x := ⟨continuous_const.mul a.1, fun x y => by simp only [a.2]; ring⟩
    obtain ⟨c, c1, c2⟩ := H _ a' (Pi.single k (∑ i, u i * y (z i))) (by simp [Pi.single_apply, Finset.mul_sum, mul_left_comm])
    rw [SetLike.mem_coe, ← smul_mem_iff _ ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 n)]
    exact ⟨_, subset_span ⟨c, _, a', c1, c2, rfl⟩, funext fun x => by simp⟩) h
  exact ⟨c, e⟩
end
end ProPGrothendieck.MarkedExtensions₂.B
