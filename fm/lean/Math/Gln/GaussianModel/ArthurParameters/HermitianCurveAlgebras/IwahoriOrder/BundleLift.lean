import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.IwahoriOrder.Iwahori

namespace ArthurParameters.Spectator.Order

open RamanujanBound Variety Function Module Matrix

noncomputable section

variable {k V V' ι κ : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'] [Fintype ι] [Fintype κ] {r δ : ℕ} {𝒜 : FAlg k r}

theorem finrank_span_image {f : V →ₗ[k] V'} {s : Set V} {s' : Set V'} (W : Submodule k V) (le : s ⊆ W) (inj : Set.InjOn f W) (e : f '' s = s') :
    finrank k (Submodule.span k s) = finrank k (Submodule.span k s') := by
  rw [← e, ← Submodule.map_span, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj]
  exact (inj.mono (Submodule.span_le.2 le)).injective

namespace Setup

variable (X : Setup k r δ)

def Fixed (c : ℕ) (e : Fin (r + 1) → Matrix ι ι X.N) (x : ι → X.N) : Prop := ∀ i, e i *ᵥ x = X.π (X.t i) ^ c • x

def solutions (c : ℕ) (e : Fin (r + 1) → Matrix ι ι X.N) (c' : ℕ) (e' : Fin (r + 1) → Matrix κ κ X.N) (j : ℕ) : Set (κ → ι → X.N) :=
  {x | (∀ a b, x a b ∈ X.FN j) ∧ (∀ a, X.Fixed c e (x a)) ∧ ∀ b, X.Fixed c' e' (x · b)}

variable {X}

def Over.matrix (P : X.Over 𝒜) (V : Bundle 𝒜.alg) (i : Fin (r + 1)) : Matrix V.ι V.ι X.N := (V.e i).map (P.f.comp 𝒜.val)

theorem Over.finrank_sections (P : X.Over 𝒜) (V W) (j : ℕ) : finrank k (P.bisheaf.sections V W j) =
    finrank k (Submodule.span k (X.solutions V.c (P.matrix V) W.c (X.right.matrix W) (j + V.twist + W.twist + δ))) := by
  have key {ℬ : FAlg k r} (Q : X.Over ℬ) (V : Bundle ℬ.alg) {n : ℤ} (x : V.ι → P.act.mod) (h : ∀ b, x b ∈ P.act.mod.deg n) :
      (∀ i a, ∑ b, P.act.op Q.act (V.e i a b) (x b) = Spectator.coord 𝒜.alg i ^ V.c • x a) ↔ X.Fixed V.c (Q.matrix V) (P.act.val ∘ x) := by
    refine forall_congr' fun i => .trans (forall_congr' fun a => ?_) funext_iff.symm
    rw [← (P.act.bijOn _).injOn.eq_iff (sum_mem fun b _ => P.act.op_mem _ (V.mem i a b) (h b))
      (show _ • x a ∈ _ from P.act.op_mem P.act (𝒜.alg.mod.mem_of_eq (SetLike.pow_mem_graded V.c (𝒜.coord_mem i)) (Int.mul_one V.c)) (h a))]
    simp only [map_sum, Action.val_op, Action.val_smul, ρ_apply]
    simp [Matrix.mulVec, dotProduct, matrix, P.coord]
  let n : ℤ := j + V.twist + W.twist
  let v : P.bisheaf.mod →ₗ[k] X.N := P.act.val
  have B : Set.BijOn v (P.bisheaf.mod.deg n) (X.FN (j + V.twist + W.twist + δ)) := P.act.bijOn n
  refine finrank_span_image (f := (v.compLeft V.ι).compLeft W.ι) (.pi .univ fun _ => .pi .univ fun _ => P.bisheaf.mod.deg n) (fun x h a _ b _ => h.1 a b)
    (fun x hx y hy e => funext₂ fun a b => B.injOn (hx a trivial b trivial) (hy a trivial b trivial) (congrFun₂ e a b)) (Set.ext fun y => ⟨?_, fun ⟨m, h, h'⟩ => ?_⟩)
  · rintro ⟨x, ⟨m, h, h'⟩, rfl⟩
    exact ⟨fun a b => B.1 (m a b), fun a => (key P V _ (m a)).1 fun i => congrFun (h a i), fun b => (key X.right W _ (m · b)).1 (h' · · b)⟩
  choose x hx e using fun a b => B.surjOn (m a b)
  obtain rfl := funext₂ e
  exact ⟨x, ⟨hx, fun a i => funext ((key P V _ (hx a)).2 (h a) i), fun i a b => (key X.right W _ (hx · b)).2 (h' b) i a⟩, rfl⟩

variable (X) in
theorem exists_matrices {c : ℕ} (e : Fin (r + 1) → Matrix ι ι X.N) (l : δ ≤ c) (mem : ∀ i a b, e i a b ∈ X.FN c) (mul : ∀ i j, e i * e j = X.π (X.t i) ^ c • e j) :
    ∃ E : Fin (r + 1) → Matrix (Fin (r + 1) × ι) (Fin (r + 1) × ι) X.matrices, (∀ i a b, E i a b ∈ X.order.F (c + c : ℕ)) ∧
      (∀ i j, E i * E j = X.order.t i ^ c • X.order.t i ^ c • E j) ∧ ∀ j a b, X.corner.f (E j a b) = if b.1 = j then X.π (X.t a.1) ^ c * e j a.2 b.2 else 0 := by
  classical
  obtain ⟨f, hf, E⟩ : ∃ f : Fin (r + 1) → Matrix ι ι X.S, (∀ i a b, f i a b ∈ X.FS c) ∧ ∀ i, (f i).map X.π = e i := by
    choose f h E using fun i a b => X.surj c l (mem i a b)
    exact ⟨f, h, fun i => Matrix.ext (E i)⟩
  have T (i a b) : (X.t i ^ c • 1 : Matrix ι ι X.S) a b ∈ X.FS c := by simpa [one_apply, ite_mem] using fun _ => X.FS.pow (X.mem i) c
  obtain ⟨A, B, m, BA, low, top⟩ : ∃ A B : Fin (r + 1) → Fin 2 → Matrix ι ι X.S, (∀ i u a b, A i u a b ∈ X.FS c ∧ B i u a b ∈ X.FS c) ∧
      (∀ i, ∑ u, B i u * A i u = X.t i ^ c • X.t i ^ c • 1) ∧ (∀ i j a b, X.π ((A i 1 * B j 0) a b) = 0) ∧ ∀ i j, A i 0 * B j 0 = X.t i ^ c • f j :=
    ⟨fun i => ![X.t i ^ c • 1, X.t i ^ c • 1 - f i], fun i => ![f i, X.t i ^ c • 1],
      fun i => Fin.forall_fin_two.2 ⟨fun a b => ⟨T .., hf ..⟩, fun a b => ⟨sub_mem (T ..) (hf ..), T ..⟩⟩, by simp [smul_sub], fun i j a b => by
        have := congrFun₂ (mul i j) a b
        simp [← E, mul_apply] at this
        simp [sub_mul]; simp [mul_apply, this], by simp⟩
  let M (j) (a b : Fin (r + 1) × ι) : X.matrices := ⟨.of fun u v => if b.1 = j then (A a.1 u * B j v) a.2 b.2 else 0, show X.π _ = 0 by simp [apply_ite, low]⟩
  refine ⟨fun j => .of (M j), fun i a b u v => ite_mem.2 ⟨fun _ => sum_mem fun _ _ => X.FS.mul (m ..).1 (m ..).2, fun _ => zero_mem _⟩, fun i j => ?_,
    fun j a b => show X.π ((M j a b).1 0 0) = _ by simp [M, top, apply_ite X.π, ← E]⟩
  ext a b u v
  have : ∑ w, A a.1 u * B i w * (A i w * B j v) = X.t i ^ c • X.t i ^ c • (A a.1 u * B j v) := by
    simpa [mul_assoc, mul_add, add_mul] using congr(A a.1 u * $(BA i) * B j v)
  replace this := congrFun₂ this a.2 b.2
  simp only [Matrix.sum_apply, mul_apply (M := _ * _)] at this
  rw [Finset.sum_comm] at this
  simp only [mul_apply (M := Matrix.of (M i)), AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, MulMemClass.coe_mul,
    SubmonoidClass.coe_pow, diagonal_pow, diagonal_mul, mul_apply (M := (M _ _ _).1)]
  by_cases h : b.1 = j
  · rw [Fintype.sum_prod_type, Fintype.sum_eq_single i (by simp +contextual [M])]
    simpa [M, h] using this
  · simp [M, h]

theorem Fixed.smul {c e} {x : ι → X.N} (h : X.Fixed c e x) (a : X.N) : X.Fixed c e (a • x) := fun i => by rw [mulVec_smul, h, smul_comm]

theorem exists_lift (V : Bundle X.curve.alg) : ∃ V' : Bundle X.order.alg, V'.twist = V.twist + (δ + V.c) ∧ V'.c = 2 * (δ + V.c) ∧
    Fintype.card V'.ι = (r + 1) * Fintype.card V.ι ∧ ∀ W (j : ℕ), finrank k (X.corner.bisheaf.sections V' W j) = finrank k (X.right.bisheaf.sections V W j) := by
  simp only [Over.finrank_sections]
  have mul (i j) : X.right.matrix V i * X.right.matrix V j = X.π (X.t i) ^ V.c • X.right.matrix V j := by
    ext a b
    simpa [mul_apply, Over.matrix, ← X.right.coord, X.curve.val_coord] using congr(X.right.f (X.curve.val ($(V.mul i j) a b)))
  have mem (i a b) : X.right.matrix V i a b ∈ X.FN V.c := X.right.mem _ _ ((X.curve.bijOn _).1 (V.mem i a b))
  generalize X.right.matrix V = e at *
  have pow (i n) : X.π (X.t i) ^ n ∈ X.FN n := by simpa using X.FN.pow (X.π_mem _ _ (X.mem i)) n
  obtain ⟨E, m, EE, top⟩ := X.exists_matrices (c := δ + V.c) (fun i => X.π (X.t i) ^ δ • e i) (by omega) (fun i a b => X.FN.mul (pow ..) (mem ..))
    fun i j => by simp only [Matrix.smul_mul, Matrix.mul_smul, mul]; module
  choose L hL val using fun i a b => (X.order.bijOn _).surjOn (m i a b)
  let V' : Bundle X.order.alg := ⟨Fin (r + 1) × V.ι, V.twist + (δ + V.c), δ + V.c + (δ + V.c), fun i => .of (L i), hL, fun i j => Matrix.ext fun a b =>
    (X.order.bijOn _).injOn (sum_mem fun _ _ => X.order.mul_mem (hL ..) (hL ..))
      (X.order.mul_mem (X.order.alg.mod.mem_of_eq (SetLike.pow_mem_graded _ (X.order.coord_mem i)) (Int.mul_one _)) (hL ..)) <| by
      simpa only [mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_pow, val, X.order.val_coord, pow_add, mul_assoc] using congrFun₂ (EE i j) a b⟩
  refine ⟨V', rfl, (two_mul _).symm, by simp [V'], fun W j => .symm ?_⟩
  have fixed (x : Fin (r + 1) × V.ι → X.N) : X.Fixed V'.c (X.corner.matrix V') x ↔
      ∀ j i b, X.π (X.t i) ^ (δ + V.c) * (X.π (X.t j) ^ δ * (e j *ᵥ fun b => x (j, b)) b) = X.π (X.t j) ^ (δ + V.c + (δ + V.c)) * x (i, b) := by
    simp [Fixed, funext_iff, V', Over.matrix, Matrix.mulVec, dotProduct, val, top, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  refine finrank_span_image (f := ⟨⟨fun x a (b : Fin (r + 1) × V.ι) => X.π (X.t b.1) ^ (δ + V.c) * x a b.2, fun _ _ => by ext; simp [mul_add]⟩, fun _ _ => by ext; simp⟩) ⊤
    (by simp) (fun x _ y _ e => funext₂ fun a b => by simpa [π_zero] using congrFun₂ e a (0, b)) (Set.ext fun y => ⟨?_, fun ⟨m, h, h'⟩ => ?_⟩)
  · rintro ⟨x, ⟨m, h, h'⟩, rfl⟩
    refine ⟨fun a b => X.FN.mul' (pow ..) (m ..) (by dsimp [V']; omega), fun a => (fixed _).2 fun j i b => ?_, fun b => (h' b.2).smul _⟩
    change _ * (_ * (e j *ᵥ (X.π (X.t j) ^ (δ + V.c) • x a)) b) = _
    rw [mulVec_smul, h a j]
    simp; ring
  have zero (a i b) : X.π (X.t i) ^ (δ + V.c) * (e 0 *ᵥ fun b => y a (0, b)) b = y a (i, b) := by simpa [π_zero] using (fixed _).1 (h a) 0 i b
  have one (a) : (e 0 *ᵥ fun b => y a (0, b)) = fun b => y a (0, b) := funext (by simpa [π_zero] using zero a 0)
  simp only [one] at zero
  refine ⟨fun a b => y a (0, b), ⟨fun a b => X.reg'.saturated (c := δ + V.c) X.π_zero (by omega) fun i => ?_, fun a i => ?_, fun b => h' (0, b)⟩, funext₂ fun a b => zero ..⟩
  · exact Set.mem_of_eq_of_mem (zero a i b) (X.FN.mono (m a (i, b)) (by dsimp [V']; omega))
  · dsimp only
    rw [← one, mulVec_mulVec, mul, smul_mulVec]

theorem exists_lift_sum_finrank_sections_eq {c : ℕ} {w : Bundle X.curve.alg →₀ ℝ} (h : IsBoundedBundleCombination c w) : ∃ w' : Bundle X.order.alg →₀ ℝ, IsBoundedBundleCombination ((r + 2) * (δ + c)) w' ∧
    ∀ (θ : Bundle X.curve.alg →₀ ℝ) (j : ℕ), (w'.sum fun V a => θ.sum fun W a' => a * a' * finrank k (X.corner.bisheaf.sections V W j)) =
      w.sum fun V a => θ.sum fun W a' => a * a' * finrank k (X.right.bisheaf.sections V W j) := by
  classical
  choose L twist deg card e using X.exists_lift
  refine ⟨w.mapDomain L, ⟨fun V m => ?_, ?_⟩, fun θ j => ?_⟩
  · obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support m)
    have := h.degrees V hV
    rw [twist, deg, add_mul]
    omega
  · refine (Finset.le_sum_of_subadditive (fun w : Bundle X.order.alg →₀ ℝ => w.sum fun W a => |a| * Fintype.card W.ι) (by simp) (fun u v => ?_) ..).trans ?_
    · rw [Finsupp.sum_of_support_subset _ Finsupp.support_add _ (by simp), u.sum_of_support_subset (s := _ ∪ v.support) Finset.subset_union_left _ (by simp),
        v.sum_of_support_subset (s := u.support ∪ _) Finset.subset_union_right _ (by simp), ← Finset.sum_add_distrib]
      gcongr
      rw [← add_mul]
      gcongr
      exact abs_add_le ..
    simp only [Finsupp.sum_single_index, abs_zero, zero_mul, card, Nat.cast_mul, mul_left_comm |_|, ← Finset.mul_sum]
    gcongr
    exacts [by omega, h.cost.trans (by simp)]
  rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [e]

end Setup

end

end ArthurParameters.Spectator.Order
