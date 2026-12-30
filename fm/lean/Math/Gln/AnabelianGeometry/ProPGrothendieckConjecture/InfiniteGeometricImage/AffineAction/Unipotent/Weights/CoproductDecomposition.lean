import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.LogarithmsOnLevel

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Module Module.End TensorProduct LinearMap Submodule
variable {K X : Type} [Field K] [AddCommGroup X] [Module K X]
theorem bilinear_mem_maxGenEigenspace_add {Y Z : Type} [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z] (b : X →ₗ[K] Y →ₗ[K] Z) {A : End K X} {B : End K Y} {T : End K Z} (h : ∀ x y, T (b x y) = b (A x) y + b x (B y)) {α β x y}
    (u : x ∈ A.maxGenEigenspace α) (v : y ∈ B.maxGenEigenspace β) : b x y ∈ T.maxGenEigenspace (α + β) := by
  rw [mem_maxGenEigenspace] at *
  obtain ⟨m, u⟩ := u
  obtain ⟨n, v⟩ := v
  refine ⟨m + n, ?_⟩
  induction m generalizing x y n with
  | zero => simp [show x = 0 from u]
  | succ m ih =>
  induction n generalizing y with
  | zero => simp [show y = 0 from v]
  | succ n ih' =>
    rw [← add_assoc, pow_succ, mul_apply, show (T - (α + β) • 1) (b x y) = b ((A - α • 1) x) y + b x ((B - β • 1) y) by simp [h, add_smul]; abel, map_add, ih' (by rwa [pow_succ] at v), add_zero, add_right_comm]
    exact ih (by rwa [pow_succ] at u) (n + 1) v
variable (φ : K →+ ℝ) (Θ : End K X)
def weightAtLeastSubmodule (r : ℝ) : Submodule K X := ⨆ ω : {ω // r ≤ φ ω}, Θ.maxGenEigenspace ω
variable {φ Θ}
theorem eq_zero_of_mem_weightAtLeast_of_weight_lt {r ω x} (a : x ∈ weightAtLeastSubmodule φ Θ r) (b : x ∈ Θ.maxGenEigenspace ω) (c : φ ω < r) : x = 0 :=
  disjoint_def.1 (Θ.independent_maxGenEigenspace ω) x b ((iSup_le fun z => le_iSup₂_of_le z.1 (fun e : z.1 = ω => c.not_ge (e ▸ z.2)) le_rfl : weightAtLeastSubmodule φ Θ r ≤ _) a)
theorem apply_mem_weightAtLeastSubmodule {r x} (a : x ∈ weightAtLeastSubmodule φ Θ r) : Θ x ∈ weightAtLeastSubmodule φ Θ r := (iSup_le fun (ω : {ω // r ≤ φ ω}) _ m => mem_comap.2 (mem_iSup_of_mem ω (mapsTo_maxGenEigenspace_of_comm rfl ω.1 m)) : weightAtLeastSubmodule φ Θ r ≤ comap Θ (weightAtLeastSubmodule φ Θ r)) a
variable [FiniteDimensional K X]
theorem exists_foldr_eq_of_weight_not_mem (δ : End K X) (g : Submodule K X) (ad : ∀ N ∈ g, δ N ∈ g) {κ} (L : List K) (c : κ ∉ L) (N) (m : N ∈ g) (e : N ∈ δ.maxGenEigenspace κ) : ∃ N' ∈ g ⊓ δ.maxGenEigenspace κ, L.foldr (fun κ A => δ A - κ • A) N' = N := by
  induction L generalizing N with
  | nil => exact ⟨N, ⟨m, e⟩, rfl⟩
  | cons a L ih =>
    obtain ⟨M, y⟩ := LinearMap.surjective_of_injective (f := (δ - a • 1).restrict (p := g ⊓ δ.maxGenEigenspace κ) fun M y => sub_mem ⟨ad M y.1, mapsTo_maxGenEigenspace_of_comm rfl _ y.2⟩ (smul_mem _ a y)) ((injective_iff_map_eq_zero _).2 fun M z =>
      Subtype.ext (disjoint_def.1 (δ.disjoint_genEigenspace (fun q : κ = a => c (q ▸ .head _)) ⊤ ⊤) _ M.2.2 ((mem_maxGenEigenspace ..).2 ⟨1, (pow_one (δ - a • 1)).symm ▸ congrArg Subtype.val z⟩))) ⟨N, m, e⟩
    obtain ⟨N', u, z⟩ := ih (fun q => c (.tail _ q)) M M.2.1 M.2.2
    exact ⟨N', u, by rw [List.foldr_cons, z]; exact congrArg Subtype.val y⟩
theorem le_of_pow_eq_bot_of_le_inf_sup_mul_self {R : Type} [Ring R] [Algebra K R] (g T : Submodule K R) (t : T * T ≤ T) {n} (nil : g ^ n = ⊥) (k : ∀ A, g ≤ A → g * g ≤ A → g ≤ T ⊓ A ⊔ g * g) : g ≤ T := by
  let A := fun m => ⨆ k, g ^ (m + k)
  have am : ∀ m m', A m * A m' ≤ A (m + m') := fun m m' => by
    simp only [A, iSup_mul, mul_iSup, ← pow_add]
    exact iSup₂_le fun a b => le_iSup_of_le (a + b) (le_of_eq (congrArg _ (by ring)))
  have a0 : ∀ m, g ^ m ≤ A m := fun m => le_iSup (fun k => g ^ (m + k)) 0
  have a1 : ∀ m, A (m + 1) ≤ A m := fun m => iSup_le fun k => le_iSup_of_le (1 + k) (by rw [add_assoc])
  have g1 : g ≤ A 1 := (pow_one g).ge.trans (a0 1)
  have gg : g * g ≤ A 2 := (sq g).ge.trans (a0 2)
  let S := T ⊓ A 1
  have k1 : g ≤ S ⊔ A 2 := (k _ g1 (gg.trans (a1 1))).trans (sup_le_sup_left gg _)
  replace k1 : A 1 ≤ S ⊔ A 2 := iSup_le fun k => k.rec ((pow_one g).le.trans k1) fun k _ => le_sup_right.trans' (le_iSup_of_le k (le_of_eq (congrArg _ (by omega))))
  have k2 : ∀ m, A 1 ≤ S ⊔ A (m + 1) := fun m => m.rec le_sup_right fun m ih => k1.trans (sup_le le_sup_left ((iSup_le fun k => by
      rw [show 2 + k = 1 + (1 + k) by ring, pow_add]; exact mul_le_mul' (a0 1) (le_iSup (fun k => g ^ (1 + k)) k) : A 2 ≤ A 1 * A 1).trans ((mul_le_mul' (le_inf ih le_rfl) le_rfl).trans ((mul_le_mul' inf_le_left le_rfl).trans (by
    rw [Submodule.sup_mul]
    refine sup_le ((mul_le_mul' le_rfl ih).trans ?_) ((am _ _).trans le_sup_right)
    rw [Submodule.mul_sup]
    exact sup_le_sup (mul_le.2 fun a u b v => ⟨t (mul_mem_mul u.1 v.1), a1 1 (am 1 1 (mul_mem_mul u.2 v.2))⟩) ((mul_le_mul' inf_le_right le_rfl).trans ((am _ _).trans (by rw [add_comm]))))))))
  have := g1.trans (k2 n)
  rw [show A (n + 1) = ⊥ from iSup_eq_bot.2 fun k => by rw [add_assoc, pow_add, nil, bot_mul], sup_bot_eq] at this
  exact this.trans inf_le_left
variable [IsAlgClosed K]
theorem le_of_forall_maxGenEigenspace_mem₂ {V W : Submodule K X} (s : ∀ x ∈ V, Θ x ∈ V) (h : ∀ ω, ∀ x ∈ V, x ∈ Θ.maxGenEigenspace ω → x ∈ W) : V ≤ W :=
  (eq_iSup_inf_genEigenspace ⊤ s Θ.iSup_maxGenEigenspace_eq_top).trans_le (iSup_le fun ω x m => h ω x m.1 m.2)
set_option maxHeartbeats 500000 in
theorem exists_add_coproduct_weight_cocommutative (Δ : X →ₗ[K] X ⊗[K] X) (P : Submodule K X) (g I : Submodule K (End K X)) (r : ℝ) (co : ∀ N, N ∈ g ∨ N = Θ → ∀ x, Δ (N x) = (N.rTensor X + N.lTensor X) (Δ x) ∧ (x ∈ P → N x ∈ P))
    (ad : ∀ N ∈ g, N * Θ - Θ * N ∈ g) {n} (nil : g ^ n = ⊥) (kl : ∀ N ∈ g, ∀ β, ∀ x ∈ P, Δ x = 0 → x ∈ Θ.maxGenEigenspace β → φ β < 2 ∨ r ≤ φ β → N x = 0) (Ig : I ≤ g)
    (hI : ∀ N ∈ I, ∀ W ≤ P, W.map Δ ≤ map₂ (mk K X X) W W → ∀ x ∈ W, N x ∈ W) (L : List K) (hL : ∀ κ ∈ L, φ κ ≤ 1)
    (gn : ∀ N ∈ g, ∃ M ∈ g * g ⊔ I, ∀ x ∈ P, L.foldr (fun κ A => A * Θ - Θ * A - κ • A) N x = M x) {H₀ V₀ : Submodule K X} (h0 : H₀ ≤ P ⊓ weightAtLeastSubmodule φ Θ 1 ⊓ eqLocus ((TensorProduct.comm K X X).toLinearMap ∘ₗ Δ) Δ ⊓ (map₂ (mk K X X) H₀ H₀).comap Δ)
    (v0 : V₀ ≤ P ⊓ weightAtLeastSubmodule φ Θ r ⊓ (map₂ (mk K X X) H₀ V₀).comap Δ) {N} (m : N ∈ g) {x} (o : x ∈ V₀) :
    ∃ v h, N x = v + h ∧ Δ v ∈ map₂ (mk K X X) ⊤ (P ⊓ weightAtLeastSubmodule φ Θ r) ∧ TensorProduct.comm K X X (Δ h) = Δ h := by
  have ten : ∀ (N : End K X) {A B A' B' : Submodule K X}, A ⊔ A.map N ≤ A' → B ⊔ B.map N ≤ B' → map₂ (mk K X X) A B ≤ (map₂ (mk K X X) A' B').comap (N.rTensor X + N.lTensor X) := fun N _ _ _ _ a b => map₂_le.2 fun x u y v => by
    rw [mem_comap, LinearMap.add_apply, TensorProduct.mk_apply, rTensor_tmul, lTensor_tmul]
    exact add_mem (apply_mem_map₂ (mk K X X) (a (mem_sup_right ⟨x, u, rfl⟩)) (b (mem_sup_left v))) (apply_mem_map₂ (mk K X X) (a (mem_sup_left u)) (b (mem_sup_right ⟨y, v, rfl⟩)))
  have big : ∀ (T : Submodule K X) (f : Submodule K X →o Submodule K X), ∃ V, V ≤ T ⊓ (map₂ (mk K X X) (f V) V).comap Δ ∧ (∀ W, W ≤ T ⊓ (map₂ (mk K X X) (f W) W).comap Δ → W ≤ V) ∧
      ∀ N, N ∈ g ∨ N = Θ → V.map N ≤ T → (f V).map N ≤ f (V ⊔ V.map N) → ∀ x ∈ V, N x ∈ V := fun T f => by
    obtain ⟨V, e⟩ : ∃ V, IsLUB {W | W ≤ T ⊓ (map₂ (mk K X X) (f W) W).comap Δ} V := ⟨_, isLUB_sSup _⟩
    have u : ∀ {W W'}, W ≤ T ⊓ (map₂ (mk K X X) (f W) W).comap Δ → W ≤ W' → W ≤ T ⊓ (map₂ (mk K X X) (f W') W').comap Δ := fun w l => w.trans (inf_le_inf_left _ (comap_mono (map₂_le_map₂ (f.mono l) l)))
    have a : V ≤ T ⊓ (map₂ (mk K X X) (f V) V).comap Δ := e.2 fun W w => u w (e.1 w)
    refine ⟨V, a, fun W w => e.1 w, fun N c b d x m => (e.1 (sup_le (u a le_sup_left) (le_inf b ?_)) : V ⊔ V.map N ≤ V) (mem_sup_right ⟨x, m, rfl⟩)⟩
    rintro _ ⟨y, u, rfl⟩
    rw [mem_comap, (co N c y).1]
    exact ten N (sup_le (f.mono le_sup_left) d) le_rfl (a u).2
  have tq := fun r x => apply_mem_weightAtLeastSubmodule (φ := φ) (Θ := Θ) (r := r) (x := x)
  have sy : ∀ N, N ∈ g ∨ N = Θ → ∀ x, TensorProduct.comm K X X (Δ x) = Δ x → TensorProduct.comm K X X (Δ (N x)) = Δ (N x) := fun N c x e => by
    rw [(co N c x).1, LinearMap.add_apply, map_add, ← lTensor_comm, ← rTensor_comm, e, add_comm]
  obtain ⟨H, h1, h2, h3⟩ := big (P ⊓ weightAtLeastSubmodule φ Θ 1 ⊓ eqLocus ((TensorProduct.comm K X X).toLinearMap ∘ₗ Δ) Δ) .id
  obtain ⟨V, v1, v2, v3⟩ := big (P ⊓ weightAtLeastSubmodule φ Θ r) (.const _ H)
  have hΘ := h3 Θ (.inr rfl) (by rintro _ ⟨x, u, rfl⟩; exact ⟨⟨(co _ (.inr rfl) x).2 (h1 u).1.1.1, tq _ x (h1 u).1.1.2⟩, sy _ (.inr rfl) x (h1 u).1.2⟩) le_sup_right
  have vΘ := v3 Θ (.inr rfl) (by rintro _ ⟨x, u, rfl⟩; exact ⟨(co _ (.inr rfl) x).2 (v1 u).1.1, tq _ x (v1 u).1.2⟩) (map_le_iff_le_comap.2 hΘ)
  let δ : End K (End K X) := mulRight K Θ - mulLeft K Θ
  have lo : ∀ N ∈ g, ∀ κ, φ κ ≤ 1 → N ∈ δ.maxGenEigenspace κ → ∀ (W : Submodule K X) ρ, (∀ x ∈ W, Θ x ∈ W) → W ≤ P ⊓ weightAtLeastSubmodule φ Θ ρ ⊓ (map₂ (mk K X X) H W).comap Δ → ρ = 1 ∨ ρ = r → W ≤ (weightAtLeastSubmodule φ Θ ρ).comap N := fun N m κ k e W ρ s w z => le_of_forall_maxGenEigenspace_mem₂ s fun ω x u v => by
    by_cases c : ρ + 1 ≤ φ ω
    · refine mem_iSup_of_mem (⟨-κ + ω, by rw [map_add, map_neg]; linarith⟩ : {ω // ρ ≤ φ ω}) (bilinear_mem_maxGenEigenspace_add (A := -δ) LinearMap.id (fun _ _ => by simp [δ]) ?_ v)
      rw [mem_maxGenEigenspace] at *
      exact e.imp fun i e => by rw [neg_smul, ← neg_sub', neg_pow, mul_apply, e, map_zero]
    by_cases d : φ ω < ρ
    · simp [eq_zero_of_mem_weightAtLeast_of_weight_lt (w u).1.2 v d]
    refine mem_comap.2 (kl N m ω x (w u).1.1 (eq_zero_of_mem_weightAtLeast_of_weight_lt (φ := φ) (Θ := Θ.rTensor X + Θ.lTensor X) (r := 1 + ρ) (((map₂_le_map₂ (fun _ y => (h1 y).1.1.2) fun _ y => (w y).1.2).trans ?_) (w u).2) (ω := ω) ?_ (by linarith)) v (z.imp (fun z => by linarith) fun z => by linarith) ▸ zero_mem _)
    · simp only [weightAtLeastSubmodule, map₂_iSup_left, map₂_iSup_right]
      exact iSup₂_le fun a b => map₂_le.2 fun y u z v => mem_iSup_of_mem (⟨b + a, by rw [map_add]; exact add_le_add b.2 a.2⟩ : {ω // 1 + ρ ≤ φ ω}) (bilinear_mem_maxGenEigenspace_add (mk K X X) (fun _ _ => by simp) u v)
    simpa using bilinear_mem_maxGenEigenspace_add (B := 0) (β := 0) (y := 1) ((lsmul K _).flip ∘ₗ Δ) (fun x y => by simp [(co _ (.inr rfl) x).1]) v ((mem_maxGenEigenspace ..).2 ⟨1, by simp⟩)
  have WP : V ⊔ H ≤ P := sup_le (fun _ y => (v1 y).1.1) fun _ y => (h1 y).1.1.1
  have := le_of_pow_eq_bot_of_le_inf_sup_mul_self g ((V ⊔ H).compatibleMaps (V ⊔ H)) (mul_le.2 fun a u b v x y => u (v y)) nil (fun A g1 gg => le_of_forall_maxGenEigenspace_mem₂ (Θ := δ) ad fun κ N m e => by
    by_cases c : κ ∈ L
    · have a := h3 N (.inl m) (by rintro _ ⟨x, u, rfl⟩; exact ⟨⟨(co _ (.inl m) x).2 (h1 u).1.1.1, lo N m κ (hL κ c) e H 1 hΘ (fun _ y => ⟨(h1 y).1.1, (h1 y).2⟩) (.inl rfl) u⟩, sy _ (.inl m) x (h1 u).1.2⟩) le_sup_right
      exact mem_sup_left ⟨show V ⊔ H ≤ comap N (V ⊔ H) from sup_le (fun x u => mem_sup_left (S := V) (v3 N (.inl m) (by rintro _ ⟨x, u, rfl⟩; exact ⟨(co _ (.inl m) x).2 (v1 u).1.1, lo N m κ (hL κ c) e V r vΘ v1 (.inr rfl) u⟩) (map_le_iff_le_comap.2 a) x u)) fun x u => mem_sup_right (T := H) (a x u), g1 m⟩
    obtain ⟨N', ⟨u, -⟩, q⟩ := exists_foldr_eq_of_weight_not_mem δ g ad L c N m e
    obtain ⟨M, y, z⟩ := gn N' u
    rw [show L.foldr (fun κ A => A * Θ - Θ * A - κ • A) N' = N from q] at z
    rw [← sub_add_cancel N M]
    exact add_mem (mem_sup_left ⟨fun x v => by simp [z x (WP v)], sub_mem (g1 m) (sup_le gg (Ig.trans g1) y)⟩) ((sup_comm (g * g) _).le (sup_le_sup_left (le_inf (fun M y => hI M y _ WP
      (map_le_iff_le_comap.2 (sup_le (fun _ y => map₂_le_map₂ le_sup_right le_sup_left (v1 y).2) fun _ y => map₂_le_map₂ le_sup_right le_sup_right (h1 y).2))) (Ig.trans g1)) _ y))) m
  obtain ⟨v, a, h, b, e⟩ := mem_sup.1 (this (mem_sup_left (v2 V₀ (v0.trans (inf_le_inf_left _ (comap_mono (map₂_le_map₂_left (h2 H₀ h0))))) o)))
  exact ⟨v, h, e.symm, map₂_le_map₂ le_top (fun _ y => (v1 y).1) (v1 a).2, (h1 b).1.2⟩
end ProPGrothendieck.SO.A.U
