import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HerrComplex.FiniteResolution
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.Orbit
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk.HerrComplex
open Tate
variable {a b c : ℕ}
section
variable {S S' V W V' W' : Type} [CommRing S] [CommRing S'] [AddCommGroup V] [Module S V] [AddCommGroup W] [Module S W]
  [AddCommGroup V'] [Module S' V'] [AddCommGroup W'] [Module S' W'] {Z B : V → Prop} {T : W → Prop} {P : V → W → Prop}

variable (S Z B T P) in
def IsSubquotientIsoWithin : Prop := ∃ Γ : Submodule S (V × W), (∀ x, Z x → ∃ y, (x, y) ∈ Γ) ∧ (∀ y, T y → ∃ x, (x, y) ∈ Γ) ∧
  ∀ x y, (x, y) ∈ Γ → Z x ∧ T y ∧ (y = 0 ↔ B x) ∧ P x y

theorem IsSubquotientIsoWithin.comap {Z' B' : V' → Prop} {T' : W' → Prop} {P'} (h : IsSubquotientIsoWithin S' Z' B' T' P') {e : S →+* S'} (f : V →ₛₗ[e] V') (g : W →ₛₗ[e] W')
    (bf : Function.Bijective f) (bg : Function.Bijective g) (z : ∀ x, Z' (f x) ↔ Z x) (b : ∀ x, B' (f x) ↔ B x) (t : ∀ y, T' (g y) ↔ T y)
    (q : ∀ x y, P' (f x) (g y) → P x y) : IsSubquotientIsoWithin S Z B T P := by
  obtain ⟨Γ, h1, h2, h3⟩ := h
  refine ⟨Γ.comap (σ₁₂ := e) ⟨⟨Prod.map f g, by simp⟩, by simp [map_smulₛₗ]⟩, fun x k => (bg.2.exists.1 (h1 _ ((z x).2 k)) :),
    fun y k => (bf.2.exists.1 (h2 _ ((t y).2 k)) :), fun x y k => ?_⟩
  have := h3 (f x) (g y) k
  rw [z, b, t, map_eq_zero_iff g bg.1] at this
  exact ⟨this.1, this.2.1, this.2.2.1, q _ _ this.2.2.2⟩

theorem IsSubquotientIsoWithin.exists_map (h : IsSubquotientIsoWithin S Z B T P) (b : B 0) {X : Type} [AddCommGroup X] [Module S X] (f : X →ₗ[S] V) (z : ∀ x, Z (f x))
    (s : ∀ v, Z v → ∃ x, f x = v) : ∃ κ : X →ₗ[S] W, (∀ y, T y → ∃ x, κ x = y) ∧ ∀ x, T (κ x) ∧ (κ x = 0 ↔ B (f x)) ∧ P (f x) (κ x) := by
  obtain ⟨Γ, h1, h2, h3⟩ := h
  choose κ k using fun x => h1 _ (z x)
  have u {x y} (m : (f x, y) ∈ Γ) : κ x = y := sub_eq_zero.1 ((h3 (f x - f x) (κ x - y) (sub_mem (k x) m)).2.2.1.2 (by simpa))
  refine ⟨⟨⟨κ, fun x y => u (by simpa using add_mem (k x) (k y))⟩, fun r x => u (by simpa using Γ.smul_mem r (k x))⟩, fun y t => ?_, fun x => (h3 _ _ (k x)).2⟩
  obtain ⟨v, m⟩ := h2 y t
  obtain ⟨x, rfl⟩ := s v (h3 _ _ m).1
  exact ⟨x, u m⟩

def rows (A : Matrix (Fin b) (Fin a) S) (E : Matrix (Fin c) (Fin a) S) : Matrix (Fin (b + c)) (Fin a) S := .of (Fin.append (fun i => A i) fun i => E i)
def diag (A : Matrix (Fin c) (Fin b) S) (E : Matrix (Fin a) (Fin a) S) : Matrix (Fin (c + a)) (Fin (b + a)) S :=
  .of (Fin.append (fun i => Fin.append (A i) 0) fun i => Fin.append 0 (E i))

variable (A : Matrix (Fin c) (Fin b) S) (A' : Matrix (Fin b) (Fin a) S) (E E' : Matrix (Fin a) (Fin a) S)
theorem rows_map (f : S →+* S') : (rows A' (1 - E)).map f = rows (A'.map f) (1 - E.map f) := by
  simp [← Matrix.ext_iff, Fin.forall_fin_add, rows, Matrix.one_apply]
theorem diag_map (f : S →+* S') : (diag A E).map f = diag (A.map f) (E.map f) := by simp [← Matrix.ext_iff, Fin.forall_fin_add, diag]
theorem diag_mul {d : ℕ} (X : Matrix (Fin b) (Fin d) S) : diag A E * diag X E' = diag (A * X) (E * E') := by
  simp [← Matrix.ext_iff, Fin.forall_fin_add, diag, Matrix.mul_apply, Fin.sum_univ_add]
theorem diag_rows (h : A * A' = 0) (k : E * E' = 0) : diag A E * rows A' E' = 0 := by
  simp_all [← Matrix.ext_iff, Fin.forall_fin_add, diag, rows, Matrix.mul_apply, Fin.sum_univ_add]
theorem rows_eq (y x) : rows A' E *ᵥ y = x ↔ A' *ᵥ y = x ∘ Fin.castAdd a ∧ E *ᵥ y = x ∘ Fin.natAdd b := by
  simp [funext_iff, Fin.forall_fin_add, rows, Matrix.mulVec]
theorem diag_eq (x) : diag A E *ᵥ x = 0 ↔ A *ᵥ (x ∘ Fin.castAdd a) = 0 ∧ E *ᵥ (x ∘ Fin.natAdd b) = 0 := by
  simp [funext_iff, Fin.forall_fin_add, diag, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

variable {A A' E}

theorem IsSubquotientIsoWithin.pad₁ {P} (h : IsSubquotientIsoWithin S (A *ᵥ · = 0) (∃ y, A' *ᵥ y = ·) (fun _ : W => True) P) (ee : E * E = E) (ae : A' * E = A') :
    ∃ κ : LinearMap.ker (diag A E).mulVecLin →ₗ[S] W, Function.Surjective κ ∧ ∀ x, (κ x = 0 ↔ ∃ y, rows A' (1 - E) *ᵥ y = x.1) ∧ P (x.1 ∘ Fin.castAdd a) (κ x) := by
  obtain ⟨κ, s, k⟩ := h.exists_map ⟨0, by simp⟩ (LinearMap.funLeft S S (Fin.castAdd a) ∘ₗ (LinearMap.ker (diag A E).mulVecLin).subtype)
    (fun x => ((diag_eq A E x.1).1 x.2).1) fun v e => ⟨⟨Fin.append v 0, (diag_eq A E _).2 (by simpa [Function.comp_def, ← Pi.zero_def] using e)⟩, funext (Fin.append_left v 0)⟩
  refine ⟨κ, fun y => s y trivial, fun x => ⟨(k x).2.1.trans ?_, (k x).2.2⟩⟩
  simp only [rows_eq]
  refine ⟨fun ⟨y, (e : _ = x.1 ∘ Fin.castAdd a)⟩ => ⟨E *ᵥ y + x.1 ∘ Fin.natAdd b, ?_⟩, fun ⟨y, e, _⟩ => ⟨y, e⟩⟩
  have z := ((diag_eq A E x.1).1 x.2).2
  have z' : A' *ᵥ (x.1 ∘ Fin.natAdd b) = 0 := by rw [← ae, ← Matrix.mulVec_mulVec, z, Matrix.mulVec_zero]
  simp [Matrix.mulVec_add, Matrix.sub_mulVec, sub_mul, ae, ee, z, z', e]

theorem IsSubquotientIsoWithin.pad_map {P} {f : S →+* S'} (h : IsSubquotientIsoWithin S' (A.map f *ᵥ · = 0) (∃ y, A'.map f *ᵥ y = ·) (fun _ : W' => True) P) (ee : E * E = E) (ae : A' * E = A') :
    ∃ κ : LinearMap.ker ((diag A E).map f).mulVecLin →ₗ[S'] W', Function.Surjective κ ∧
      ∀ x, (κ x = 0 ↔ ∃ y, (rows A' (1 - E)).map f *ᵥ y = x.1) ∧ P (x.1 ∘ Fin.castAdd a) (κ x) := by
  rw [diag_map, rows_map]; exact h.pad₁ (by rw [← Matrix.map_mul, ee]) (by rw [← Matrix.map_mul, ae])

theorem IsSubquotientIsoWithin.pad₀ {N : Submodule S W} (h : IsSubquotientIsoWithin S (fun x => A' *ᵥ x = 0 ∧ E *ᵥ x = x) (· = 0) (· ∈ N) fun _ _ => True) :
    Nonempty (LinearMap.ker (rows A' (1 - E)).mulVecLin ≃ₗ[S] N) := by
  have m (x) : x ∈ LinearMap.ker (rows A' (1 - E)).mulVecLin ↔ A' *ᵥ x = 0 ∧ E *ᵥ x = x := by simp [rows_eq, Matrix.sub_mulVec, sub_eq_zero, eq_comm (a := x)]
  obtain ⟨κ, s, k⟩ := h.exists_map rfl (LinearMap.ker (rows A' (1 - E)).mulVecLin).subtype (fun x => (m _).1 x.2) fun v e => ⟨⟨v, (m v).2 e⟩, rfl⟩
  exact ⟨(LinearEquiv.ofInjective κ ((injective_iff_map_eq_zero κ).2 fun x e => Subtype.ext ((k x).2.1.1 e))).trans
    (.ofEq _ _ (le_antisymm (fun _ ⟨x, e⟩ => e ▸ (k x).1) s))⟩
end

variable {R A B C W M : Type} [NormedCommRing R] [NormedAddCommGroup A] [Module R A] [IsBoundedSMul R A] [NormedAddCommGroup B] [Module R B] [IsBoundedSMul R B]
  [NormedAddCommGroup C] [Module R C] [IsBoundedSMul R C] [AddCommGroup W] [Module R W] [AddCommGroup M] [Module R M] {f : A →L[R] B} {g : B →L[R] C}

theorem tendsto_matrix_pow [IsUltrametricDist R] {n : Type} [Fintype n] [DecidableEq n] {X : Matrix n n R} (h : ∀ i j, ‖X i j‖ < 1) (i j) :
    Tendsto (fun k : ℕ => (X ^ k) i j) atTop (𝓝 0) := by
  obtain ⟨θ, t1, t⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => eventually_ge_nhds (h i j)).exists_lt
  have t0 := (norm_nonneg _).trans (t i j)
  refine squeeze_zero_norm (a := fun k => ‖(1 : R)‖ * θ ^ k) (fun k => ?_) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one t0 t1).const_mul ‖(1 : R)‖)
  induction k generalizing j with
  | zero => by_cases e : i = j <;> simp [e]
  | succ k ih => rw [pow_succ, pow_succ, Matrix.mul_apply, ← mul_assoc]; exact norm_sum_le_of_forall_le₄ fun l => norm_mul_le_of_le (ih l) (t l j)

theorem sum_single (L : (Fin b → R) →ₗ[R] W) (x) : ∑ i, x i • L (Pi.single i 1) = L x := by
  simp only [← map_smul, ← map_sum]; congr 1; ext; simp [Pi.single_apply]

namespace Res
variable (P : Res f g a b c)

def m₀ : Matrix (Fin b) (Fin a) R := LinearMap.toMatrix' (.snd R _ _ ∘ₗ P.u₀.1)
def m₁ : Matrix (Fin c) (Fin b) R := LinearMap.toMatrix' (.snd R _ _ ∘ₗ P.u₁.1)
def e : Matrix (Fin a) (Fin a) R := LinearMap.toMatrix' (P.l.1 ∘ₗ P.u₀.1)
def gen (i : Fin b) : B := (P.u₁ (Pi.single i 1)).1

theorem m₀_eq (x) : P.m₀ *ᵥ x = (P.u₀ x).2 := LinearMap.toMatrix'_mulVec ..
theorem m₁_eq (x) : P.m₁ *ᵥ x = (P.u₁ x).2 := LinearMap.toMatrix'_mulVec ..
theorem e_eq (x) : P.e *ᵥ x = P.l (P.u₀ x) := LinearMap.toMatrix'_mulVec ..

theorem u₁_u₀ (x) : P.u₁ (P.u₀ x).2 = -(f (P.u₀ x).1, 0) := eq_neg_of_add_eq_zero_right congr($P.c₀ x)
theorem u₀_l (x : A × (Fin b → R)) (h : P.u₁ x.2 = -(f x.1, 0)) : P.u₀ (P.l x) = x := by
  obtain ⟨s, e⟩ := P.s₀
  simpa [h, Prod.mk_zero_zero] using congr($e x)

theorem rels : P.m₁ * P.m₀ = 0 ∧ P.e * P.e = P.e ∧ P.m₀ * P.e = P.m₀ := by
  refine ⟨?_, ?_, ?_⟩ <;> refine Matrix.ext_iff_mulVec.2 fun x => ?_ <;> simp [← Matrix.mulVec_mulVec, m₀_eq, m₁_eq, e_eq, u₁_u₀, P.u₀_l _ (P.u₁_u₀ x)]

theorem corr_cohomology_one (z : ∀ x, g (f x) = 0) (Γ : Submodule R (B × W)) (dom : ∀ {x}, g x = 0 → ∃ c, (x, c) ∈ Γ) (sur : ∀ c, ∃ x, g x = 0 ∧ (x, c) ∈ Γ)
    (zero : ∀ {x c}, (x, c) ∈ Γ → (c = 0 ↔ ∃ y, f y = x)) {Q : (Fin b → R) → W → Prop} (q : ∀ (x : Fin b → R) c, (∑ i, x i • P.gen i, c) ∈ Γ → Q x c) :
    IsSubquotientIsoWithin R (P.m₁ *ᵥ · = 0) (∃ y, P.m₀ *ᵥ y = ·) (fun _ => True) Q := by
  obtain ⟨N, m⟩ : ∃ N : Submodule R ((Fin b → R) × W), ∀ x c, (x, c) ∈ N ↔ P.m₁ *ᵥ x = 0 ∧ ((P.u₁ x).1, c) ∈ Γ :=
    ⟨LinearMap.ker (P.m₁.mulVecLin ∘ₗ .fst R _ _) ⊓ Γ.comap (LinearMap.prodMap (.fst R _ _ ∘ₗ P.u₁.1) .id), fun _ _ => Iff.rfl⟩
  use N
  simp only [m, m₀_eq, m₁_eq]
  refine ⟨fun x e => (dom (by simpa [e] using congr($P.c₁ x))).imp fun _ => .intro e, fun c _ => ?_, fun x c ⟨e, r⟩ =>
    ⟨e, trivial, (zero r).trans ⟨fun ⟨y, k⟩ => ⟨_, congrArg Prod.snd (P.u₀_l (-y, x) (by simp [Prod.ext_iff, k, e]))⟩, ?_⟩, q _ _ ?_⟩⟩
  · obtain ⟨x, e, r⟩ := sur c
    obtain ⟨h, s, k⟩ := P.s₁
    have k : (f (h (x, 0)).1, 0) + P.u₁ (h (x, 0)).2 = (x, 0) := by simpa [e] using congr($k (x, 0))
    obtain ⟨d, r'⟩ := dom (z (h (x, 0)).1)
    obtain rfl := (zero r').2 ⟨_, rfl⟩
    exact ⟨(h (x, 0)).2, by simpa [eq_sub_of_add_eq' k] using sub_mem r r'⟩
  · rintro ⟨y, rfl⟩; exact ⟨-(P.u₀ y).1, by simp [u₁_u₀]⟩
  · rwa [show ∑ i, x i • P.gen i = (P.u₁ x).1 from sum_single (.fst R _ _ ∘ₗ P.u₁.1) x]

theorem corr_cohomology_zero (r : W →ₗ[R] M) (i : A →ₗ[R] M) (hr : Function.Injective r) (hi : Function.Injective i) {T : W → Prop}
    (dom : ∀ {y}, f y = 0 → ∃ x, T x ∧ r x = i y) (sur : ∀ {x}, T x → ∃ y, f y = 0 ∧ r x = i y) :
    IsSubquotientIsoWithin R (fun x => P.m₀ *ᵥ x = 0 ∧ P.e *ᵥ x = x) (· = 0) T fun _ _ => True := by
  obtain ⟨N, m⟩ : ∃ N : Submodule R ((Fin a → R) × W), ∀ x c, (x, c) ∈ N ↔ (P.m₀ *ᵥ x = 0 ∧ P.e *ᵥ x = x) ∧ r c = i (P.u₀ x).1 :=
    ⟨(LinearMap.ker P.m₀.mulVecLin ⊓ LinearMap.eqLocus P.e.mulVecLin .id).comap (.fst R _ W) ⊓
      LinearMap.eqLocus (r ∘ₗ .snd R _ _) (i ∘ₗ .fst R _ _ ∘ₗ P.u₀.1 ∘ₗ .fst R _ _), fun _ _ => Iff.rfl⟩
  use N
  simp only [m, m₀_eq, e_eq]
  have d {x} (e : (P.u₀ x).2 = 0) := dom (y := (P.u₀ x).1) (by simpa [e] using (P.u₁_u₀ x).symm)
  refine ⟨fun x e => (d e.1).imp fun _ k => ⟨e, k.2⟩, fun x t => ?_, fun x c ⟨e, k⟩ => ⟨e, (d e.1).elim fun _ t => hr (t.2.trans k.symm) ▸ t.1, ?_, trivial⟩⟩
  · obtain ⟨y, e, k⟩ := sur t
    exact ⟨P.l (y, 0), by simp [P.u₀_l (y, 0) (by simp [e, Prod.mk_zero_zero]), k]⟩
  · rw [← map_eq_zero_iff r hr, k, map_eq_zero_iff i hi]
    exact ⟨fun z => by rw [← e.2, show P.u₀ x = 0 from Prod.ext z e.1, map_zero], by rintro rfl; simp⟩

theorem kills {r : R} {X : Matrix (Fin b) (Fin c) R} (h : P.m₁ * X = r • 1) (y : C) : ∃ x, g x = r • y := by
  obtain ⟨x, v, rfl⟩ : ∃ x v, g x + P.u₂ v = y := P.s₂.elim fun t e => ⟨(t y).1, (t y).2, congr($e y)⟩
  have k : g (P.u₁ (X *ᵥ v)).1 = -P.u₂ (P.u₁ (X *ᵥ v)).2 := eq_neg_of_add_eq_zero_left congr($P.c₁ (X *ᵥ v))
  exact ⟨r • x - (P.u₁ (X *ᵥ v)).1, by simp [k, ← m₁_eq, h, Matrix.smul_mulVec]⟩

theorem surjective [IsUltrametricDist R] [CompleteSpace R] (d : DenseRange g) : Function.Surjective P.m₁.mulVec := by
  obtain ⟨h, s, k⟩ := P.s₁
  have near (v) : ∃ x, ‖P.m₁ *ᵥ x - v‖ < 1 / 2 := by
    obtain ⟨y, hy⟩ := d.exists_mem_open (s := {z | ‖(s (z + P.u₂ v)).2‖ < 1 / 2}) (isOpen_lt (by fun_prop) continuous_const) ⟨-P.u₂ v, by simp⟩
    have k : P.m₁ *ᵥ (h (y, v)).2 + (s (g y + P.u₂ v)).2 = v := by simpa [m₁_eq] using congr(($k (y, v)).2)
    exact ⟨_, by rwa [norm_sub_rev, ← eq_sub_of_add_eq' k]⟩
  choose x hx using fun i => near (Pi.single i 1)
  let L := P.m₁.mulVecLin ∘ₗ Fintype.linearCombination R x
  obtain ⟨G, e, -⟩ := neumann ⟨L, L.continuous_on_pi⟩ one_half_lt_one fun v => ueq (norm_sum_le_of_forall_le₄ fun i => by
    grw [norm_smul_le, norm_le_pi_norm v, ← hx i]; simp [L, mul_comm]) (sum_single (L - .id) v)
  exact fun v => ⟨_, e v⟩

variable {S A' B' C' : Type} [NormedCommRing S] {σ : R →+* S} [NormedAddCommGroup A'] [Module S A'] [NormedAddCommGroup B'] [Module S B']
  [NormedAddCommGroup C'] [Module S C'] {i : A →SL[σ] A'} {j : B →SL[σ] B'} {k : C →SL[σ] C'} [IsUltrametricDist S] [CompleteSpace S]
  [IsBoundedSMul S A'] [IsUltrametricDist A'] [CompleteSpace A'] [IsBoundedSMul S B'] [IsUltrametricDist B'] [CompleteSpace B']
  [IsBoundedSMul S C'] [IsUltrametricDist C'] [CompleteSpace C']

theorem baseChange' (hσ : Continuous σ) (hi : IsBC i) (hj : IsBC j) (hk : IsBC k) {f' : A' →L[S] B'} {g' : B' →L[S] C'}
    (hf : ∀ x, f' (i x) = j (f x)) (hg : ∀ x, g' (j x) = k (g x)) :
    ∃ P' : Res f' g' a b c, P.m₀.map σ = P'.m₀ ∧ P.m₁.map σ = P'.m₁ ∧ P.e.map σ = P'.e ∧ ∀ x, P'.gen x = j (P.gen x) := by
  obtain ⟨P', h0, h1, h2⟩ := P.baseChange hσ hi hj hk hf hg
  have s {m : ℕ} (x : Fin m) : (Pi.single x 1 : Fin m → S) = σ ∘ (Pi.single x 1 : Fin m → R) := by ext; simp [Pi.single_apply]
  exact ⟨P', by simp [← Matrix.ext_iff, m₀, m₁, e, gen, s, h0, h1, h2]⟩

end Res
end ArtinSoluble.L.Blk.HerrComplex
