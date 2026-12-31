import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.IdempotentSemiring
noncomputable section
namespace ArtinAllFields.ComplexKTheory.KTheoryExactness
open Matrix Function

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

structure Milnor (f : B →+* A) (g : C →+* A) (u : D →+* B) (v : D →+* C) : Prop where
  comm : ∀ d, f (u d) = g (v d)
  surj : Surjective f
  ex : ∀ b c, f b = g c → ∃ d, u d = b ∧ v d = c
  inj : ∀ d d', u d = u d' → v d = v d' → d = d'

variable {f : B →+* A} {g : C →+* A} {u : D →+* B} {v : D →+* C} {ι κ : Type}

theorem Milnor.mat_ex (s : Milnor f g u v) (b : Matrix ι κ B) (c : Matrix ι κ C) (h : b.map f = c.map g) :
    ∃ d : Matrix ι κ D, d.map u = b ∧ d.map v = c := by
  choose d h1 h2 using fun i j => s.ex _ _ (congrFun₂ h i j)
  exact ⟨Matrix.of d, Matrix.ext h1, Matrix.ext h2⟩

theorem Milnor.mat_inj (s : Milnor f g u v) {d d' : Matrix ι κ D} (h : d.map u = d'.map u) (h' : d.map v = d'.map v) : d = d' :=
  Matrix.ext fun i j => s.inj _ _ (congrFun₂ h i j) (congrFun₂ h' i j)

theorem mat_surj (hf : Surjective f) (a : Matrix ι κ A) : ∃ b : Matrix ι κ B, b.map f = a :=
  ⟨a.map (surjInv hf), Matrix.ext fun _ _ => surjInv_eq hf _⟩

theorem lift_sim (hf : Surjective f) (P : IdempotentMatrix B) (Q : IdempotentMatrix A) (h : (P.map f).Sim Q) :
    ∃ (e : Matrix (Q.ι ⊕ P.ι) (Q.ι ⊕ P.ι) B) (he : e * e = e), (IdempotentMatrix.mk e he).Sim P ∧ e.map f = fromBlocks Q.e 0 0 0 := by
  classical
  obtain ⟨a, b, h, h'⟩ := h
  obtain ⟨a, rfl⟩ := mat_surj (ι := P.ι) hf a
  obtain ⟨b, rfl⟩ := mat_surj (κ := P.ι) hf b
  dsimp only at h h'
  have hp : P.e.map f * P.e.map f = P.e.map f := (P.map f).idem
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - a * b := ⟨_, rfl⟩
  have hfc : c.map f = 1 - P.e.map f := by simp [hc, Matrix.map_sub, h]
  obtain ⟨U, W, h1, h2, h3⟩ : ∃ (U : Matrix (Q.ι ⊕ P.ι) P.ι B) (W : Matrix P.ι (Q.ι ⊕ P.ι) B), W * U = 1 ∧
      (U * P.e).map f = fromRows (b.map f * P.e.map f) 0 ∧ (P.e * W).map f = fromCols (P.e.map f * a.map f) 0 := by
    refine ⟨fromRows b c, fromCols (a + c * a) c, ?_, ?_, ?_⟩
    · rw [fromCols_mul_fromRows, Matrix.add_mul, Matrix.mul_assoc, hc]; noncomm_ring
    · simp [fromRows_map, hfc, sub_mul, hp]
    · simp [fromCols_map, hfc, mul_sub, hp, Matrix.mul_add, Matrix.map_add, ← Matrix.mul_assoc]
  have h4 : P.e * W * (U * P.e) = P.e := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc W, h1, one_mul, P.idem]
  refine ⟨U * P.e * (P.e * W), ?_, ⟨_, _, rfl, h4⟩, ?_⟩
  · rw [Matrix.mul_assoc (U * P.e), ← Matrix.mul_assoc (P.e * W), h4, ← Matrix.mul_assoc P.e, P.idem]
  · have : b.map f * P.e.map f * (P.e.map f * a.map f) = Q.e * Q.e * Q.e := by simp only [← h, ← h', Matrix.mul_assoc]
    rw [Matrix.map_mul, h2, h3, fromRows_mul_fromCols, this]; simp [Q.idem]

theorem Milnor.v_ex (s : Milnor f g u v) (b : V B) (c : V C) (h : V.map f b = V.map g c) : ∃ d, V.map u d = b ∧ V.map v d = c := by
  obtain ⟨P, rfl⟩ := v_surj b
  obtain ⟨Q, rfl⟩ := v_surj c
  obtain ⟨e, he, h1, h2⟩ := lift_sim s.surj P (Q.map g) (v_eq.1 h)
  obtain ⟨d, rfl, hd⟩ := s.mat_ex e (fromBlocks Q.e 0 0 0) (by simp [h2, fromBlocks_map])
  refine ⟨(IdempotentMatrix.mk d (s.mat_inj (by simpa using he) (by simp [hd, fromBlocks_multiply, Q.idem]))).v, v_eq.2 h1, ?_⟩
  rw [map_v, v_eq]
  refine ⟨fromRows Q.e 0, fromCols Q.e 0, ?_, by simp [fromCols_mul_fromRows, Q.idem]⟩
  dsimp only
  rw [fromRows_mul_fromCols]; simp [hd, Q.idem]

theorem Milnor.k_ex (s : Milnor f g u v) (y : K0 B) (z : K0 C) (h : K0.map f y = K0.map g z) :
    ∃ w, K0.map u w = y ∧ K0.map v w = z := by
  obtain ⟨b, m, rfl⟩ := exists_eq_toK_sub_natCast y
  obtain ⟨c, n, rfl⟩ := exists_eq_toK_sub_natCast z
  obtain ⟨k, hk⟩ := stable (R := A) (a := V.map f b + n) (b := V.map g c + m) (by simp [map_toK] at h ⊢; linear_combination h)
  obtain ⟨d, h1, h2⟩ := s.v_ex (b + n + k) (c + m + k) (by simpa using hk)
  exact ⟨toK d - (m + n + k), by simp [map_toK, h1], by simp [map_toK, h2]; ring⟩

variable (f) in
def LiftsGL : Prop := ∀ (n : ℕ) (x y : Matrix (Fin n) (Fin n) A), x * y = 1 →
  ∃ x' y' : Matrix (Fin n) (Fin n) B, x' * y' = 1 ∧ x'.map f = x

theorem LiftsGL.of_split (r : A →+* B) (h : ∀ a, f (r a) = a) : LiftsGL f := fun _ x y hx =>
  ⟨x.map r, y.map r, by rw [← Matrix.map_mul, hx]; simp, Matrix.ext fun _ _ => h _⟩

theorem Milnor.v_inj (s : Milnor f g u v) (hl : LiftsGL f) (d : V D) (n : ℕ) (h : V.map u d = n) (h' : V.map v d = n) : d = n := by
  obtain ⟨P, rfl⟩ := v_surj d
  rw [← v_fin, map_v, v_eq] at h h'
  obtain ⟨a, b, h1, h2⟩ := h
  obtain ⟨c, d, k1, k2⟩ := h'
  dsimp only at *
  have e1 : a.map f * b.map f = c.map g * d.map g := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, h1, k1]; exact Matrix.ext fun _ _ => s.comm _
  have e2 : d.map g * c.map g = 1 := by rw [← Matrix.map_mul, k2]; simp
  have e3 : a.map f * (b.map f * c.map g) = c.map g := by rw [← Matrix.mul_assoc, e1, Matrix.mul_assoc, e2, Matrix.mul_one]
  have e4 : d.map g * a.map f * (b.map f * c.map g) = 1 := by rw [Matrix.mul_assoc, e3, e2]
  obtain ⟨x, y, hxy, hx⟩ := hl n _ _ (mul_eq_one_comm.1 e4)
  have hy : d.map g * a.map f = y.map f := left_inv_eq_right_inv e4 (by rw [← hx, ← Matrix.map_mul, hxy]; simp)
  obtain ⟨p, p1, p2⟩ := s.mat_ex (a * x) c (by rw [Matrix.map_mul, hx, e3])
  obtain ⟨q, q1, q2⟩ := s.mat_ex (y * b) d (by rw [Matrix.map_mul, ← hy, Matrix.mul_assoc, e1, ← Matrix.mul_assoc, e2, Matrix.one_mul])
  rw [← v_fin, v_eq]
  refine ⟨p, q, s.mat_inj ?_ (by simp [p2, q2, k1]), s.mat_inj ?_ (by simp [p2, q2, k2])⟩
  · rw [Matrix.map_mul, p1, q1, Matrix.mul_assoc, ← Matrix.mul_assoc x, hxy, Matrix.one_mul, h1]
  · rw [Matrix.map_mul, p1, q1, Matrix.mul_assoc, ← Matrix.mul_assoc b, h2, Matrix.one_mul, mul_eq_one_comm.1 hxy]; simp

theorem Milnor.k_inj (s : Milnor f g u v) (hl : LiftsGL f) (w : K0 D) (h : K0.map u w = 0) (h' : K0.map v w = 0) : w = 0 := by
  obtain ⟨d, m, rfl⟩ := exists_eq_toK_sub_natCast w
  obtain ⟨k, hk⟩ := stable (a := V.map u d) (b := m) (by simpa [map_toK, sub_eq_zero] using h)
  obtain ⟨l, hl'⟩ := stable (R := C) (a := V.map v d + k) (b := m + k) (by simpa [map_toK, sub_eq_zero] using h')
  simpa [sub_eq_zero] using congrArg toK (s.v_inj hl (d + k + l) (m + k + l) (by simp [hk]) (by simp [hl']))

theorem prod_bijective (u : D →+* B) (v : D →+* C) (h : Bijective fun d => (u d, v d)) :
    Bijective fun w => (K0.map u w, K0.map v w) := by
  let z (B : Type) [CommRing B] : B →+* Unit := ⟨1, rfl, fun _ _ => rfl⟩
  have s : Milnor (z B) (z C) u v := ⟨fun _ => rfl, fun _ => ⟨0, rfl⟩, fun b c _ => by simpa using h.2 (b, c),
    fun _ _ h1 h2 => h.1 (Prod.ext h1 h2)⟩
  have : Subsingleton (K0 Unit) := subsingleton_of_zero_eq_one (by
    rw [← _root_.map_zero toK, ← _root_.map_one toK]; exact congrArg toK (v_eq.2 ⟨0, 0, rfl, rfl⟩))
  refine ⟨fun x y e => ?_, fun ⟨b, c⟩ => by simpa using s.k_ex b c (Subsingleton.elim _ _)⟩
  simp only [Prod.mk.injEq] at e
  exact sub_eq_zero.1 (s.k_inj (fun _ _ _ _ => ⟨1, 1, mul_one 1, rfl⟩) _ (by simp [e.1]) (by simp [e.2]))

theorem sim_of_connected [TopologicalSpace A] [IsTopologicalRing A] (hA : IsOpen {a : A | IsUnit a}) {T : Type} [TopologicalSpace T]
    [PreconnectedSpace T] [Fintype ι] (e : T → Matrix ι ι A) (he : ∀ t, e t * e t = e t) (hc : Continuous e) (s t : T) :
    (IdempotentMatrix.mk (e s) (he s)).v = (IdempotentMatrix.mk (e t) (he t)).v := by
  classical
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun t => (IdempotentMatrix.mk (e t) (he t)).v)
    ((IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_) s t
  have h : Continuous fun s => (e s * e t + (1 - e s) * (1 - e t)).det := Continuous.matrix_det (by fun_prop)
  filter_upwards [(hA.preimage h).mem_nhds (x := t) (by simp [mul_sub, sub_mul, he])] with s hs
  obtain ⟨w, hw⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hs
  have h1 : w.1 * e t = e s * w.1 := by
    trans e s * e t
    · rw [hw, add_mul, mul_assoc, mul_assoc, sub_mul 1 (e t)]; simp [he]
    · rw [hw, mul_add, ← mul_assoc, ← mul_assoc, mul_sub _ 1 (e s)]; simp [he]
  exact v_eq.2 ⟨w.1 * e t, w⁻¹.1, by rw [h1]; exact w.mul_inv_cancel_right _, w.inv_mul_cancel_left _⟩

theorem K0_map_eq_of_preconnected [TopologicalSpace A] [IsTopologicalRing A] (hA : IsOpen {a : A | IsUnit a}) {T : Type} [TopologicalSpace T]
    [PreconnectedSpace T] (φ : T → B →+* A) (hc : ∀ b, Continuous fun t => φ t b) (s t : T) : K0.map (φ s) = K0.map (φ t) := by
  refine RingHom.ext fun x => ?_
  obtain ⟨a, n, rfl⟩ := exists_eq_toK_sub_natCast x
  obtain ⟨P, rfl⟩ := v_surj a
  have : (P.map (φ s)).v = (P.map (φ t)).v :=
    sim_of_connected hA (fun t => P.e.map (φ t)) (fun t => (P.map (φ t)).idem) (continuous_matrix fun _ _ => hc _) s t
  simp only [_root_.map_sub, _root_.map_natCast, map_toK, map_v, this]

theorem v_complex (a : V ℂ) : ∃ n : ℕ, a = n := by
  classical
  obtain ⟨P, rfl⟩ := v_surj a
  let W := LinearMap.range (toLin' P.e)
  let ε := (Module.finBasis ℂ W).equivFun
  refine ⟨Module.finrank ℂ W, ?_⟩
  rw [← v_fin, v_eq]
  refine ⟨LinearMap.toMatrix' (W.subtype ∘ₗ ε.symm.toLinearMap), LinearMap.toMatrix' (ε.toLinearMap ∘ₗ (toLin' P.e).rangeRestrict), ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    refine (congrArg _ (LinearMap.ext fun x => ?_)).trans (LinearMap.toMatrix'_toLin' P.e)
    exact congrArg Subtype.val (ε.symm_apply_apply _)
  · rw [← LinearMap.toMatrix'_comp]
    refine (congrArg _ (LinearMap.ext fun x => ?_)).trans LinearMap.toMatrix'_id
    have : ∀ w : W, (toLin' P.e).rangeRestrict w.1 = w := by
      rintro ⟨_, y, rfl⟩; exact Subtype.ext (by simp [P.idem])
    exact (congrArg ε (this _)).trans (ε.apply_symm_apply x)

theorem int_complex : Bijective (Int.cast : ℤ → K0 ℂ) := by
  have : CharZero (K0 ℂ) := ⟨fun m n h => by
    obtain ⟨k, hk⟩ := stable (R := ℂ) (a := m) (b := n) (by simpa using h)
    rw [← Nat.cast_add, ← Nat.cast_add, ← v_fin, ← v_fin, v_eq] at hk
    obtain ⟨a, b, h1, h2⟩ := hk
    have := trace_mul_comm a b
    rw [h1, h2] at this
    simpa using this⟩
  refine ⟨Int.cast_injective, fun x => ?_⟩
  obtain ⟨a, n, rfl⟩ := exists_eq_toK_sub_natCast x
  obtain ⟨m, rfl⟩ := v_complex a
  exact ⟨m - n, by simp⟩

theorem int_bijective (φ : A →+* ℂ) (h : ∀ x, K0.map φ x = 0 → x = 0) : Bijective (Int.cast : ℤ → K0 A) := by
  refine ⟨fun m n e => int_complex.1 (by simpa using congrArg (K0.map φ) e), fun x => ?_⟩
  obtain ⟨n, hn⟩ := int_complex.2 (K0.map φ x)
  exact ⟨n, sub_eq_zero.1 (h _ (by simp [hn]))⟩

end ArtinAllFields.ComplexKTheory.KTheoryExactness
