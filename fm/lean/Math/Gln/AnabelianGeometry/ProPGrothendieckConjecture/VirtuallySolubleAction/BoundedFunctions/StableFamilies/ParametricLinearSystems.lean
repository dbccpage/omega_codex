import Mathlib

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Module Matrix Submodule
variable {X C : Type} [Field C] (R : Subring (X → C))
def RegularAwayFromZeros (d : R) : Subring (X → C) where
  carrier := {f | ∃ (n : ℕ) (g : R), ∀ x, d.1 x ≠ 0 → f x * d.1 x ^ n = g.1 x}
  mul_mem' := fun ⟨n, g, a⟩ ⟨m, h, b⟩ => ⟨n + m, g * h, fun x o => by simp [← a x o, ← b x o]; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := fun ⟨n, g, a⟩ ⟨m, h, b⟩ => ⟨n + m, g * d ^ m + h * d ^ n, fun x o => by simp [← a x o, ← b x o]; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := fun ⟨n, g, a⟩ => ⟨n, -g, fun x o => by simp [← a x o]⟩
variable {R} {d : R}
theorem le_localisedSubring : R ≤ RegularAwayFromZeros R d := fun f m => ⟨0, ⟨f, m⟩, by simp⟩
theorem rd_le_rd_of_dvd {e : R} (h : d ∣ e) : RegularAwayFromZeros R d ≤ RegularAwayFromZeros R e := by
  obtain ⟨e, rfl⟩ := h
  exact fun f ⟨n, g, a⟩ => ⟨n, g * e ^ n, fun x o => by simp [← a x (left_ne_zero_of_mul o), mul_pow, mul_assoc]⟩
theorem exists_dvd_inv_mem_localisedSubring {f} (m : f ∈ RegularAwayFromZeros R d) : ∃ e : R, d ∣ e ∧ (∀ x, e.1 x ≠ 0 ↔ d.1 x ≠ 0 ∧ f x ≠ 0) ∧ f⁻¹ ∈ RegularAwayFromZeros R e := by
  obtain ⟨n, g, a⟩ := m
  have k : ∀ x, (d * g).1 x ≠ 0 ↔ d.1 x ≠ 0 ∧ f x ≠ 0 := fun x => mul_ne_zero_iff.trans (and_congr_right fun o => by simp [← a x o, o])
  refine ⟨d * g, ⟨g, rfl⟩, k, 1, d ^ (n + 1), fun x o => ?_⟩
  obtain ⟨u, v⟩ := (k x).1 o
  simp [← a x u]; field_simp; ring
theorem sum_fun_mem_subring {I : Type} [Fintype I] {S : Subring (X → C)} {f : I → X → C} (h : ∀ i, f i ∈ S) : (fun x => ∑ i, f i x) ∈ S := (funext fun x => (Finset.sum_apply x _ f).symm : (fun x => ∑ i, f i x) = ∑ i, f i) ▸ sum_mem fun i _ => h i
theorem exists_det_ne_zero_of_dotProduct_injective {I T : Type} [Fintype I] [DecidableEq I] (M : T → I → C) (h : ∀ σ, (∀ t, M t ⬝ᵥ σ = 0) → σ = 0) : ∃ τ : I → T, (of fun i => M (τ i)).det ≠ 0 := by
  obtain ⟨κ, a, -, s, l⟩ := exists_linearIndependent' C M
  have t : ⊤ ≤ span C (Set.range (M ∘ a)) := s ▸ by_contra fun n => by
    obtain ⟨f, f0, e⟩ := exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 (mt top_le_iff.2 n))
    refine f0 (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
    simpa using congrFun (h (fun i => f (Pi.single i 1)) fun t => (by rw [← show f (M t) = 0 from e (subset_span ⟨t, rfl⟩)]; conv_rhs => rw [pi_eq_sum_univ' (M t), map_sum]
                                                                      simp [dotProduct])) i
  let e := ((Basis.mk l t).indexEquiv (Pi.basisFun C I)).symm
  exact ⟨a ∘ e, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (l.comp e e.injective))).ne_zero⟩
theorem exists_parametric_projector {T J : Type} [Fintype J] (s : T → X → J → C) (m : ∀ t j, (s t · j) ∈ RegularAwayFromZeros R d) {y} (o : d.1 y ≠ 0) : ∃ (e : R) (P : X → Matrix J J C), d ∣ e ∧ e.1 y ≠ 0 ∧ (∀ i j, (P · i j) ∈ RegularAwayFromZeros R e) ∧ ∀ x, e.1 x ≠ 0 →
    ∃ W ≤ span C (Set.range (s · x)), finrank C W = finrank C (span C (Set.range (s · y))) ∧ ∀ w, P x *ᵥ w ∈ W ∧ (w ∈ W → P x *ᵥ w = w) := by
  classical
  obtain ⟨κ, a, -, sp, l⟩ := exists_linearIndependent' C (s · y)
  have := l.finite
  have := Fintype.ofFinite κ
  obtain ⟨τ, h⟩ := exists_det_ne_zero_of_dotProduct_injective (fun j k => s (a k) y j) fun σ q => funext (Fintype.linearIndependent_iff.1 l σ (funext fun j => by simpa [dotProduct, mul_comm] using q j))
  let A : Matrix κ κ (RegularAwayFromZeros R d) := of fun i k => ⟨_, m (a k) (τ i)⟩
  let ev := fun x => (Pi.evalRingHom _ x).comp (RegularAwayFromZeros R d).subtype
  obtain ⟨e, e1, e2, e3⟩ := exists_dvd_inv_mem_localisedSubring A.det.2
  have dt : ∀ x, A.det.1 x = (A.map (ev x)).det := fun x => (ev x).map_det A
  refine ⟨e, fun x => of (fun j k => s (a k) x j) * (A.map (ev x))⁻¹ * (1 : Matrix J J C).submatrix τ id, e1, (e2 y).2 ⟨o, dt y ▸ h⟩, fun i j => sum_fun_mem_subring fun k => mul_mem (sum_fun_mem_subring fun n => mul_mem (rd_le_rd_of_dvd e1 (m _ _)) ?_) ?_, fun x q => ?_⟩
  · convert mul_mem e3 (rd_le_rd_of_dvd e1 (A.adjugate n k).2) using 1
    exact funext fun x => by rw [inv_def, Ring.inverse_eq_inv, ← dt, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; rfl
  · simp only [submatrix_apply, one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  have u := (dt x ▸ ((e2 x).1 q).2).isUnit
  have k : ∀ c, (1 : Matrix J J C).submatrix τ id *ᵥ of (fun j k => s (a k) x j) *ᵥ c = A.map (ev x) *ᵥ c := fun c => funext fun i => congrFun (one_mulVec _) (τ i)
  refine ⟨LinearMap.range (of fun j k => s (a k) x j).mulVecLin, (range_mulVecLin _).le.trans (span_mono (Set.range_comp_subset_range a (s · x))), ?_, fun w => ⟨⟨_, (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ w) (Matrix.mul_assoc _ _ _).symm)⟩, ?_⟩⟩
  · rw [LinearMap.finrank_range_of_inj fun c c' q => mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u) (by rw [← k, ← k]; exact congrArg _ q), ← sp, finrank_span_eq_card l, finrank_fintype_fun_eq_card]
  rintro ⟨c, rfl⟩
  rw [← mulVec_mulVec, mulVecLin_apply, k, ← mulVec_mulVec, mulVec_mulVec c, nonsing_inv_mul _ u, one_mulVec]
theorem exists_point_both_ne_zero_of_isDomain [IsDomain R] {a b : R} {x y} (h : a.1 x ≠ 0) (k : b.1 y ≠ 0) : ∃ z, a.1 z ≠ 0 ∧ b.1 z ≠ 0 := by
  have : a * b ≠ 0 := mul_ne_zero (by rintro rfl; exact h rfl) (by rintro rfl; exact k rfl)
  exact (Function.ne_iff.1 (mt Subtype.ext this)).imp fun _ => mul_ne_zero_iff.1
theorem exists_projector_onto_family_of_generic_rank [IsDomain R] {T J : Type} [Fintype J] (s : T → X → J → C) (m : ∀ t j, (s t · j) ∈ RegularAwayFromZeros R d) {y z} (o : d.1 y ≠ 0) {φ : R} (n : φ.1 z ≠ 0)
    (h : ∀ x, φ.1 x ≠ 0 → finrank C (span C (Set.range (s · x))) ≤ finrank C (span C (Set.range (s · y)))) : ∃ (e : R) (P : X → Matrix J J C), d ∣ e ∧ e.1 y ≠ 0 ∧ (∀ i j, (P · i j) ∈ RegularAwayFromZeros R e) ∧ ∀ x, e.1 x ≠ 0 →
      ∀ w, P x *ᵥ w ∈ span C (Set.range (s · x)) ∧ (w ∈ span C (Set.range (s · x)) → P x *ᵥ w = w) := by
  obtain ⟨e, P, ⟨c, rfl⟩, a, b, k⟩ := exists_parametric_projector s m o
  refine ⟨_, P, ⟨c, rfl⟩, a, b, fun x q => ?_⟩
  obtain ⟨W, l, r, t⟩ := k x q
  obtain ⟨e', _, -, a', -, k'⟩ := exists_parametric_projector s m (left_ne_zero_of_mul q)
  obtain ⟨u, u1, u2⟩ := exists_point_both_ne_zero_of_isDomain a' n
  obtain ⟨W', l', r', -⟩ := k' u u1
  exact eq_of_le_of_finrank_le l (r'.ge.trans ((finrank_mono l').trans ((h u u2).trans r.ge))) ▸ t
theorem parametric_linear_system_spread [IsDomain R] (uf : UniqueFactorizationMonoid R) {I T : Type} [Fintype I] (M : T → X → I → C) (β : T → X → C) (m : ∀ t, β t ∈ RegularAwayFromZeros R d ∧ ∀ i, (M t · i) ∈ RegularAwayFromZeros R d) {s u : X → Prop}
    (h : ∀ x, d.1 x ≠ 0 → (s x ↔ ∃ σ, ∀ t, M t x ⬝ᵥ σ = β t x) ∧ (u x ↔ ∀ σ, (∀ t, M t x ⬝ᵥ σ = 0) → σ = 0)) {y} (o : d.1 y ≠ 0) : (∃ (φ : R) (z : X), φ.1 z ≠ 0 ∧ ((∀ x, φ.1 x ≠ 0 → s x) ∨ ∀ x, φ.1 x ≠ 0 → ¬ s x)) ∧
      (u y → ∃ φ : R, φ.1 y ≠ 0 ∧ ∀ x, φ.1 x ≠ 0 → u x) ∧ ∀ (φ : R) z, φ.1 z ≠ 0 → (∀ x, φ.1 x ≠ 0 → s x) → (∀ f : R, Prime f → f.1 y = 0 → ∃ x, f.1 x = 0 ∧ d.1 x ≠ 0 ∧ u x) → s y := by
  classical
  refine ⟨?_, ?_⟩
  · let r : T → X → Option I → C := fun t x j => j.elim (β t x) (M t x)
    have : Nonempty {x // d.1 x ≠ 0} := ⟨⟨y, o⟩⟩
    obtain ⟨⟨z, z0⟩, mx⟩ : ∃ z : {x // d.1 x ≠ 0}, ∀ x : {x // d.1 x ≠ 0}, Fintype.card (Option I) - finrank C (span C (Set.range (r · z))) ≤ Fintype.card (Option I) - finrank C (span C (Set.range (r · x))) :=
      ⟨_, fun x => Function.argmin_le (fun x : {x // d.1 x ≠ 0} => Fintype.card (Option I) - finrank C (span C (Set.range (r · x)))) x⟩
    obtain ⟨_, P, ⟨c, rfl⟩, a, b, k⟩ := exists_projector_onto_family_of_generic_rank r (fun t j => by cases j; exacts [(m t).1, (m t).2 _]) z0 z0 fun x q => by
      have := mx ⟨x, q⟩
      have := (finrank_le (span C (Set.range (r · x)))).trans_eq (finrank_fintype_fun_eq_card C)
      dsimp only at *; omega
    have e : ∀ x, (d * c).1 x ≠ 0 → (s x ↔ P x *ᵥ Pi.single none 1 ≠ Pi.single none 1) := fun x q => (h x (left_ne_zero_of_mul q)).1.trans ⟨fun ⟨σ, t⟩ n => by
      have := span_le (p := LinearMap.ker (dotProductBilin C C fun j => j.elim (-1) σ)) |>.2 (by rintro _ ⟨i, rfl⟩; simpa [dotProduct, r, mul_comm, neg_add_eq_zero] using (t i).symm) (n ▸ (k x q _).1)
      simp at this, fun n => by
      obtain ⟨j, n⟩ := Function.ne_iff.1 n
      have : (P x - 1) j none ≠ 0 := by simpa [sub_ne_zero, one_apply, Pi.single_apply] using n
      refine ⟨fun i => -(P x - 1) j (some i) / (P x - 1) j none, fun t => ?_⟩
      have v := congrFun ((sub_mulVec _ 1 _).trans (sub_eq_zero.2 (((k x q _).2 (subset_span ⟨t, rfl⟩)).trans (one_mulVec _).symm))) j
      simp only [mulVec, dotProduct, Fintype.sum_option, r, Option.elim, Pi.zero_apply, mul_comm (M t x _), div_mul_eq_mul_div, ← Finset.sum_div, neg_mul, Finset.sum_neg_distrib] at v ⊢
      rw [div_eq_iff this]; linear_combination -v⟩
    by_cases n : ∃ x, (d * c).1 x ≠ 0 ∧ s x
    · obtain ⟨x, q, n⟩ := n
      obtain ⟨j, n⟩ := Function.ne_iff.1 ((e x q).1 n)
      obtain ⟨g, -, g2, -⟩ := exists_dvd_inv_mem_localisedSubring (sub_mem (b j none) (show (fun _ => if j = none then (1 : C) else 0) ∈ _ by split_ifs; exacts [one_mem _, zero_mem _]))
      exact ⟨g, x, (g2 x).2 ⟨q, by simpa [sub_ne_zero, one_apply, Pi.single_apply] using n⟩, .inl fun w v => (e w ((g2 w).1 v).1).2 (Function.ne_iff.2 ⟨j, by simpa [sub_ne_zero, one_apply, Pi.single_apply] using ((g2 w).1 v).2⟩)⟩
    exact ⟨_, z, a, .inr fun x q v => n ⟨x, q, v⟩⟩
  obtain ⟨A, b, k⟩ : ∃ (A : T → I → R) (b : T → R), ∀ t x, d.1 x ≠ 0 → ∃ c ≠ (0 : C), (fun i => (A t i).1 x) = c • M t x ∧ (b t).1 x = c * β t x := by
    choose n g a using fun t => (m t).1
    choose n' g' a' using fun t => (m t).2
    refine ⟨fun t i => g' t i * d ^ (n t + ∑ j ∈ Finset.univ.erase i, n' t j), fun t => g t * d ^ ∑ j, n' t j, fun t x q => ⟨d.1 x ^ (n t + ∑ j, n' t j), pow_ne_zero _ q, funext fun i => ?_, ?_⟩⟩
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp [← a' t i x q]; ring
    · simp [← a t x q]; ring
  let ev := fun x => (Pi.evalRingHom _ x).comp R.subtype
  have eq : ∀ x, d.1 x ≠ 0 → ∀ σ ε t, M t x ⬝ᵥ σ = ε * β t x ↔ (ev x ∘ A t) ⬝ᵥ σ = ε * ev x (b t) := fun x q σ ε t => by
    obtain ⟨c, c0, k1, k2⟩ := k t x q
    rw [show ev x ∘ A t = _ from k1, show ev x (b t) = _ from k2, smul_dotProduct, mul_left_comm]; exact (mul_right_inj' c0).symm
  have mn : ∀ x, d.1 x ≠ 0 → (u x ↔ ∃ τ : I → T, ev x (of fun i => A (τ i)).det ≠ 0) := fun x q => (h x q).2.trans ⟨fun v => (exists_det_ne_zero_of_dotProduct_injective (fun t => ev x ∘ A t) fun σ w => v σ fun t => by simpa [w] using eq x q σ 0 t).imp fun τ w => ((ev x).map_det _).trans_ne w,
    fun ⟨τ, w⟩ σ v => eq_zero_of_mulVec_eq_zero (((ev x).map_det _).symm.trans_ne w) (funext fun i => show (ev x ∘ A (τ i)) ⬝ᵥ σ = 0 by simpa [v] using eq x q σ 0 (τ i))⟩
  refine ⟨fun v => let ⟨τ, w⟩ := (mn y o).1 v; ⟨d * _, mul_ne_zero o w, fun x q => (mn x (left_ne_zero_of_mul q)).2 ⟨τ, right_ne_zero_of_mul q⟩⟩, fun φ z z0 hs hu => ?_⟩
  have pf : ∀ g : R, g ≠ 0 → g.1 y = 0 → ∃ (f : R) (x : X) (τ : I → T), Prime f ∧ f ∣ g ∧ f.1 x = 0 ∧ ev x (of fun i => A (τ i)).det ≠ 0 := fun g g0 q => by
    obtain ⟨f, f1, f2, f3⟩ : ∃ f, Prime f ∧ f ∣ g ∧ f.1 y = 0 := by
      induction g using UniqueFactorizationMonoid.induction_on_prime with
      | h₁ => exact (g0 rfl).elim
      | h₂ _ w => exact ((w.map (ev y)).ne_zero q).elim
      | h₃ a f a0 w i => exact (mul_eq_zero.1 q).elim (⟨f, w, ⟨a, rfl⟩, ·⟩) fun q => (i a0 q).imp fun _ v => ⟨v.1, v.2.1.mul_left f, v.2.2⟩
    obtain ⟨x, x1, x2, x3⟩ := hu f f1 f3
    exact ((mn x x2).1 x3).elim fun τ w => ⟨f, x, τ, f1, f2, x1, w⟩
  refine (em (φ.1 y = 0)).elim (fun q => ?_) (hs y)
  have φ0 : φ ≠ 0 := by rintro rfl; exact z0 rfl
  obtain ⟨_, x, τ, -, -, -, w⟩ := pf φ φ0 q
  obtain ⟨g, ⟨g0, σ, e⟩, mi⟩ := wellFounded_dvdNotUnit.has_min {g : R | g ≠ 0 ∧ ∃ σ, ∀ t, A t ⬝ᵥ σ = g * b t} ⟨(of fun i => A (τ i)).det, fun n => w (by rw [n, map_zero]), (of fun i => A (τ i)).adjugate *ᵥ (b ∘ τ), fun t =>
    mul_left_cancel₀ (mul_ne_zero φ0 (show d ≠ 0 by rintro rfl; exact o rfl)) (Subtype.ext (funext fun x => (em (ev x (φ * d) = 0)).elim (fun n => show ev x _ = ev x _ by rw [map_mul _ _ (_ ⬝ᵥ _), n, map_mul _ (φ * d), n, zero_mul, zero_mul]) fun n => by
      obtain ⟨σ, v⟩ := (h x (right_ne_zero_of_mul n)).1.1 (hs x (left_ne_zero_of_mul n))
      replace v := fun t => ((eq x (right_ne_zero_of_mul n) σ 1 t).1 (by rw [v, one_mul])).trans (one_mul _)
      refine congrArg (ev x (φ * d) * ·) (show ev x (_ ⬝ᵥ _) = ev x (_ * _) from ?_)
      rw [RingHom.map_dotProduct, map_mul, ← v, show ev x ∘ (_ *ᵥ (b ∘ τ)) = _ from funext (RingHom.map_mulVec _ _ _), show ev x ∘ b ∘ τ = (of fun i => A (τ i)).map (ev x) *ᵥ σ from funext fun i => (v _).symm, mulVec_mulVec, ← Matrix.map_mul, adjugate_mul]
      simp [Matrix.map_smul', smul_mulVec]))⟩
  have gy : ev y g ≠ 0 := fun q => by
    obtain ⟨f, x, τ, f1, ⟨g, rfl⟩, f3, w⟩ := pf g g0 q
    choose σ' hσ using fun i => (f1.dvd_or_dvd (show f ∣ (of fun i => A (τ i)).det * σ i from ⟨g * ((of fun i => A (τ i)).adjugate *ᵥ (b ∘ τ)) i, by
      have := congrFun (congrArg ((of fun i => A (τ i)).adjugate *ᵥ ·) (show (of fun i => A (τ i)) *ᵥ σ = (f * g) • (b ∘ τ) from funext fun i => e _)) i
      simpa [mulVec_mulVec, adjugate_mul, smul_mulVec, mulVec_smul, mul_assoc] using this⟩)).resolve_left fun ⟨c, v⟩ => w (by rw [v, map_mul]; exact mul_eq_zero_of_left f3 _)
    exact mi g ⟨right_ne_zero_of_mul g0, σ', fun t => mul_left_cancel₀ f1.ne_zero (by rw [← mul_assoc, ← e, show σ = f • σ' from funext hσ, dotProduct_smul, smul_eq_mul])⟩ ⟨right_ne_zero_of_mul g0, f, f1.not_unit, mul_comm _ _⟩
  refine (h y o).1.2 ⟨(ev y g)⁻¹ • (ev y ∘ σ), fun t => ((eq y o _ 1 t).2 ?_).trans (one_mul _)⟩
  rw [dotProduct_smul, ← RingHom.map_dotProduct, e, map_mul, smul_eq_mul, inv_mul_cancel_left₀ gy, one_mul]
end ProPGrothendieck.VirtuallySolubleAction
