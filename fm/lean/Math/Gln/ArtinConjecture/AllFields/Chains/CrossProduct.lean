import Gln.ArtinConjecture.AllFields.Chains.Kunneth
import Gln.ArtinConjecture.AllFields.Chains.ScalarPairing
noncomputable section
open scoped TensorProduct
namespace ArtinAllFields.Ch
open ArtinSoluble.Z.K Shuffle Models
variable {R G G' Γ Γ' Δ Δ' I J L I' J' L' A B C A' B' C' M : Type} [CommRing R] [Group G] [Group G'] [Group Γ] [Group Γ'] [Group Δ] [Group Δ']
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup M] [Module R M]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']

namespace Cross

theorem d_tmul' [DifferentialGrading A] [DifferentialGrading B] (hA : IsDifferentialGraded R A) (hB : IsDifferentialGraded R B) {k : ℕ} {e : ℤ} (ev : Even e) {x : A} (m : x ∈ DifferentialGrading.X (k - 1 + e)) (y : B) :
    d (x ⊗ₜ[R] y) = d x ⊗ₜ y - (-1 : ℤ) ^ k • (x ⊗ₜ[R] d y) := by
  obtain l | l := lt_or_ge (k - 1 + e) 0
  · obtain rfl : x = 0 := by rwa [hA.neg _ l] at m
    simp
  obtain ⟨n, h⟩ := Int.eq_ofNat_of_zero_le l
  obtain ⟨e, rfl⟩ := ev
  rw [d_tmul hA hB (n := n) (h ▸ m), neg_one_pow_eq_pow_mod_two (n := k), show k % 2 = (n + 1) % 2 by omega, ← neg_one_pow_eq_pow_mod_two, pow_succ]
  module

theorem isHom_map [DifferentialGrading A] [DifferentialGrading B] [DifferentialGrading A'] [DifferentialGrading B'] (hA : IsDifferentialGraded R A) (hB : IsDifferentialGraded R B) (hA' : IsDifferentialGraded R A') (hB' : IsDifferentialGraded R B') {e e'} {f : A →ₗ[R] A'}
    {g : B →ₗ[R] B'} (hf : IsHom e f) (hg : IsHom e' g) (ev : Even e) : IsHom (e + e') (TensorProduct.map f g) := by
  refine ⟨fun n z m => KunnethModels.X_le hA hB ((DifferentialGrading.X (n + (e + e'))).comap (TensorProduct.map f g).toAddMonoidHom)
    (fun i j l x a y b => KunnethModels.tmul_mem (R := R) (hf.deg a) (hg.deg b) (by omega)) m, KunnethModels.ind₂ hA hB (fun i j x a y _ => ?_) (by simp +contextual)⟩
  rw [TensorProduct.map_tmul, d_tmul' hA' hB' (k := i + 1) ev (by simpa using hf.deg a), d_tmul hA hB a]
  simp [hf.comm, hg.comm, pow_succ]

theorem cob_left (F : A ⊗[R] B →ₗ[R] M) (c : List I → A) (s y) : F (cob c s ⊗ₜ y) = cob (fun t => F (c t ⊗ₜ y)) s :=
  map_cob ((TensorProduct.curry F).flip y) c s

theorem cob_right (F : A ⊗[R] B →ₗ[R] M) (c : List I → B) (s x) : F (x ⊗ₜ cob c s) = cob (fun t => F (x ⊗ₜ c t)) s :=
  map_cob (TensorProduct.curry F x) c s

theorem map_alexanderWhitney (f : A →ₗ[R] B) (m : List I → List I → A) (s) : f (AlexanderWhitney m s) = AlexanderWhitney (fun t u => f (m t u)) s := map_alexanderWhitney₂ f.toAddMonoidHom m s

theorem ext {Φ : Sys R Γ I A} {Ψ : Sys R Γ' J B} (f g : Φ.Ch ⊗[R] Ψ.Ch →ₗ[R] M)
    (h : ∀ s t, ∀ a ∈ Φ.sub s, ∀ b ∈ Ψ.sub t, f (Φ.of s a ⊗ₜ Ψ.of t b) = g (Φ.of s a ⊗ₜ Ψ.of t b)) (z) : f z = g z :=
  LinearMap.congr_fun (TensorProduct.ext (Sys.hom_ext fun s _ a ha => Sys.hom_ext fun t _ b hb => h s t a ha b hb)) z

def mid (x : (I × J) × I' × J') : (I × I') × J × J' := ((x.1.1, x.2.1), x.1.2, x.2.2)

def rect (s : List (J × J')) : List (J × J') := s.map Prod.fst ×ˢ s.map Prod.snd

theorem mem_rect {s : List (J × J')} {j} : j ∈ rect s ↔ j.1 ∈ s.map Prod.fst ∧ j.2 ∈ s.map Prod.snd := List.mem_product

theorem valid_cover {Φ : Sys R (G × Γ) (I × J) A} (v : Φ.Valid) : Φ.cover.Valid := v.res _ (Prod.mk_left_injective 1)

theorem deck_of {Φ : Sys R (G × Γ) (I × J) A} (v : Φ.Valid) (γ s a) : Φ.deck _ γ (Φ.cover.of s a) = Φ.cover.of (s.map (Φ.act γ)) (Φ.ρ γ a) :=
  v.deck_of _ ⟨by rintro _ ⟨x, rfl⟩ g; exact ⟨g.1 * x * g.1⁻¹, by ext <;> simp⟩⟩ γ s a

end Cross
open Cross
namespace Sys

structure IsCross (Φ : Sys R Γ I A) (Ψ : Sys R Γ' J B) (Θ : Sys R Δ L C) (q : Γ × Γ' → Δ) (π : I × J → L) (μ : A →ₗ[R] B →ₗ[R] C) : Prop where
  left : Φ.Valid
  right : Ψ.Valid
  valid : Θ.Valid
  act : ∀ γ i, π (Prod.map (Φ.act γ.1) (Ψ.act γ.2) i) = Θ.act (q γ) (π i)
  eqv : ∀ γ a b, μ (Φ.ρ γ.1 a) (Ψ.ρ γ.2 b) = Θ.ρ (q γ) (μ a b)
  sub : ∀ r, r ≠ [] → ∀ a ∈ Φ.sub (r.map Prod.fst), ∀ b ∈ Ψ.sub (r.map Prod.snd), μ a b ∈ Θ.sub (r.map π)
  null : ∀ r, r ≠ [] → ∀ a ∈ Φ.sub (r.map Prod.fst), ∀ b ∈ Ψ.sub (r.map Prod.snd),
    a ∈ Φ.null (r.map Prod.fst) ∨ b ∈ Ψ.null (r.map Prod.snd) → μ a b ∈ Θ.null (r.map π)

namespace IsCross
variable {Φ : Sys R Γ I A} {Ψ : Sys R Γ' J B} {Θ : Sys R Δ L C} {q : Γ × Γ' → Δ} {π : I × J → L} {μ : A →ₗ[R] B →ₗ[R] C} (h : IsCross Φ Ψ Θ q π μ)
include h

theorem congr {c c' : List (I × J) → M} {s t} (e : ∀ r : List (I × J), (∀ {a b}, a ∈ Φ.sub s → b ∈ Ψ.sub t → μ a b ∈ Θ.sub (r.map π) ∧
    (a ∈ Φ.null s ∨ b ∈ Ψ.null t → μ a b ∈ Θ.null (r.map π))) → c r = c' r) : ez c s t = ez c' s t :=
  eilenbergZilber_congr₂ fun r n _ x y => e r fun {a b} ha hb => by
    have x : r.map Prod.fst ⊆ s := fun i => (x i).1
    have y : r.map Prod.snd ⊆ t := fun i => (y i).1
    have ha := h.left.sub_anti (by simpa) x ha
    have hb := h.right.sub_anti (by simpa) y hb
    exact ⟨h.sub r n a ha b hb, fun z => h.null r n a ha b hb (z.imp (h.left.null_anti (by simpa) x ·) (h.right.null_anti (by simpa) y ·))⟩

theorem exists_map : ∃ F : Φ.Ch ⊗[R] Ψ.Ch →ₗ[R] Θ.Ch,
    ∀ s t, ∀ a ∈ Φ.sub s, ∀ b ∈ Ψ.sub t, F (Φ.of s a ⊗ₜ Ψ.of t b) = ez (fun r => Θ.of (r.map π) (μ a b)) s t := by
  refine ((KunnethModels.univ_pair h.left h.right).ex Θ.Ch (fun x a b => ez (fun r => Θ.of (r.map π) (μ a b)) x.1.l x.2.l)
    ⟨fun x b hb => .of_comb fun c a ha a' ha' => ?_, fun x a ha => .of_comb fun c b hb b' hb' => ?_,
      fun x a ha b hb n => (h.congr fun r m => of_null ((m ha hb).2 n)).trans eilenbergZilber_zero, fun γ γ' x a ha b hb => ?_⟩).imp fun F e s t => ?_
  · rw [← ez_fun_smul, ← eilenbergZilber_add₂]
    exact h.congr fun r m => by simpa using (Θ.isCo_of.lin _).comb c (m ha hb).1 (m ha' hb).1
  · rw [← ez_fun_smul, ← eilenbergZilber_add₂]
    exact h.congr fun r m => by simpa using (Θ.isCo_of.lin _).comb c (m ha hb).1 (m ha hb').1
  · refine (ez_list_map_map (Φ.act γ) (Ψ.act γ') _ x.1.l x.2.l).trans (h.congr fun r m => ?_)
    simpa only [List.map_map, Function.comp_def, ← h.act, ← h.eqv] using h.valid.of_act (q (γ, γ')) (m ha hb).1
  · rcases s with _ | ⟨x, s⟩
    · simp
    rcases t with _ | ⟨y, t⟩
    · simp
    exact e (⟨x, s⟩, ⟨y, t⟩)

def map : Φ.Ch ⊗[R] Ψ.Ch →ₗ[R] Θ.Ch := h.exists_map.choose

theorem map_of {s t a b} (ha : a ∈ Φ.sub s) (hb : b ∈ Ψ.sub t) : h.map (Φ.of s a ⊗ₜ Ψ.of t b) = ez (fun r => Θ.of (r.map π) (μ a b)) s t :=
  h.exists_map.choose_spec s t a ha b hb

theorem map_face {s t s' t' a b} (ha : a ∈ Φ.sub s') (hb : b ∈ Ψ.sub t') (x : s ⊆ s') (y : t ⊆ t') :
    h.map (Φ.of s a ⊗ₜ Ψ.of t b) = ez (fun r => Θ.of (r.map π) (μ a b)) s t := by
  by_cases p : s = []
  · simp [p]
  by_cases q : t = []
  · simp [q]
  exact h.map_of (h.left.sub_anti p x ha) (h.right.sub_anti q y hb)

theorem isHom : IsHom 0 h.map := by
  have u := KunnethModels.univ_pair h.left h.right
  refine ⟨fun n z m => u.le n ((DifferentialGrading.X (n + 0)).comap h.map.toAddMonoidHom) (fun x l a ha b hb => ?_) m,
    u.ext (d.comp h.map.toAddMonoidHom) (h.map.toAddMonoidHom.comp d) fun x a ha b hb => ?_⟩
  all_goals simp only [AddSubgroup.mem_comap, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, KunnethModels.pair_p, KunnethModels.pair_q] at ha hb ⊢
  · rw [h.map_of ha hb]
    exact ez_mem_of_forall_mem fun r _ k _ _ => Sys.of_mem (by simp [square, NonemptySimplex.l] at l k ⊢; omega)
  · rw [h.map_of ha hb, map_eilenbergZilber₂, d_tmul' h.left.isDifferentialGraded₂ h.right.isDifferentialGraded₂ (k := x.1.l.length) Even.zero (Sys.of_mem (by ring)), h.left.d_of ha, h.right.d_of hb,
      map_sub, map_zsmul, cob_left, cob_right, cob_congr fun t l _ => h.map_face ha hb l (List.Subset.refl _),
      cob_congr fun t l _ => h.map_face ha hb (List.Subset.refl _) l, ← eilenbergZilber_coboundary₃ (c := fun r => Θ.of (r.map π) (μ a b)) of_nil]
    exact h.congr fun r m => by rw [h.valid.d_of (m ha hb).1, cob_map]

theorem natural {Φ' : Sys R G I' A'} {Ψ' : Sys R G' J' B'} {Θ' : Sys R Δ' L' C'} {q' π' μ'} (h' : IsCross Φ' Ψ' Θ' q' π' μ')
    {f : Φ.Ch →ₗ[R] Φ'.Ch} {g : Ψ.Ch →ₗ[R] Ψ'.Ch} {k : Θ.Ch →ₗ[R] Θ'.Ch} {α β γ} {f₀ : A → A'} {g₀ : B → B'} {k₀ : C → C'}
    (hf : ∀ s, s ≠ [] → ∀ a ∈ Φ.sub s, f (Φ.of s a) = Φ'.of (s.map α) (f₀ a) ∧ f₀ a ∈ Φ'.sub (s.map α))
    (hg : ∀ s, s ≠ [] → ∀ a ∈ Ψ.sub s, g (Ψ.of s a) = Ψ'.of (s.map β) (g₀ a) ∧ g₀ a ∈ Ψ'.sub (s.map β))
    (hk : ∀ s, ∀ a ∈ Θ.sub s, k (Θ.of s a) = Θ'.of (s.map γ) (k₀ a))
    (vx : ∀ i, γ (π i) = π' (Prod.map α β i)) (co : ∀ a b, k₀ (μ a b) = μ' (f₀ a) (g₀ b)) (x y) : k (h.map (x ⊗ₜ y)) = h'.map (f x ⊗ₜ g y) := by
  refine Cross.ext (k ∘ₗ h.map) (h'.map ∘ₗ TensorProduct.map f g) (fun s t a ha b hb => ?_) (x ⊗ₜ y)
  by_cases p : s = []
  · simp [p]
  by_cases q : t = []
  · simp [q]
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul]
  rw [(hf s p a ha).1, (hg t q b hb).1, h.map_of ha hb, h'.map_of (hf s p a ha).2 (hg t q b hb).2, eilenbergZilber_list_map, map_eilenbergZilber₂]
  exact h.congr fun r m => by simp only [hk _ _ (m ha hb).1, co, List.map_map, Function.comp_def, vx]

theorem map_map {Φ' : Sys R G I' A'} {Ψ' : Sys R G' J' B'} {Θ' : Sys R Δ' L' C'} {q' π' μ'} (h' : IsCross Φ' Ψ' Θ' q' π' μ') {q₁ q₂ q₃ α β γ f g k}
    (hf : Φ.IsMap Φ' q₁ α f) (hg : Ψ.IsMap Ψ' q₂ β g) (hk : Θ.IsMap Θ' q₃ γ k) (vx : ∀ i, γ (π i) = π' (Prod.map α β i))
    (co : ∀ a b, k (μ a b) = μ' (f a) (g b)) (x y) : Θ.map Θ' γ k (h.map (x ⊗ₜ y)) = h'.map (Φ.map Φ' α f x ⊗ₜ Ψ.map Ψ' β g y) :=
  h.natural h' (fun s n a m => ⟨hf.map_of m, hf.sub s n a m⟩) (fun s n a m => ⟨hg.map_of m, hg.sub s n a m⟩) (fun _ _ => hk.map_of) vx co x y

theorem mem_chainsOnVertices {U V T x y} (hx : x ∈ Φ.chainsOnVertices U) (hy : y ∈ Ψ.chainsOnVertices V) (le : ∀ i ∈ U, ∀ j ∈ V, π (i, j) ∈ T) : h.map (x ⊗ₜ y) ∈ Θ.chainsOnVertices T := by
  refine (?_ : _ ≤ Θ.chainsOnVertices T) (Submodule.apply_mem_map₂ (TensorProduct.curry h.map) hx hy)
  rw [chainsOnVertices, chainsOnVertices, Submodule.map₂_span_span, Submodule.span_le]
  rintro _ ⟨_, ⟨s, a, p, rfl⟩, _, ⟨t, b, q, rfl⟩, rfl⟩
  obtain ha | ha := em' (a ∈ Φ.sub s)
  · simp [of_eq_zero (.inr (.inl ha))]
  obtain hb | hb := em' (b ∈ Ψ.sub t)
  · simp [of_eq_zero (.inr (.inl hb))]
  simp only [TensorProduct.curry_apply, h.map_of ha hb, SetLike.mem_coe]
  exact ez_mem_of_forall_mem fun r _ _ x y => Submodule.subset_span ⟨_, _, List.forall_mem_map.2 fun i m =>
    le _ (p _ ((x _).1 (List.mem_map_of_mem m))) _ (q _ ((y _).1 (List.mem_map_of_mem m))), rfl⟩

end IsCross

structure IsUnitLoc (Φ : Sys R (G × Γ) (I × J) A) (act : Γ → J → J) (V : List J → List J) (e : ℤ) (F : List J → Φ.cover.Ch) : Prop where
  nil : F [] = 0
  deg : ∀ s, F s ∈ DifferentialGrading.X (s.length - 1 + e)
  mem : ∀ s, F s ∈ Φ.car (V s)
  eqv : ∀ γ s, F (List.map (act γ) s) = Φ.deck _ (1, γ) (F s)

structure IsUnitLift (Φ : Sys R (G × Γ) (I × J) A) (act : Γ → J → J) (V : List J → List J) (e : ℤ) (F : List J → Φ.cover.Ch) : Prop
    extends Φ.IsUnitLoc act V e F where
  closed : ∀ s, d (F s) = cob F s

variable {Φ : Sys R (G × Γ) (I × J) A} {Ψ : Sys R (G' × Γ') (I' × J') B} {Θ : Sys R ((G × G') × Γ × Γ') ((I × I') × J × J') C}
  {μ : A →ₗ[R] B →ₗ[R] C} {τ : Representation R Γ Φ.cover.Ch} {e e' : ℤ}

theorem IsLift.unitLift {Ψ₀ : Sys R Γ J M} {F} (h : Ψ₀.IsLift τ Φ.car e F) (hτ : ∀ γ, τ γ = Φ.deck _ (1, γ)) {o} (m : ∀ s, o ∈ Ψ₀.sub s)
    (inv : ∀ γ, Ψ₀.ρ γ o = o) : Φ.IsUnitLift Ψ₀.act id e (F · o) :=
  ⟨⟨h.nil o, fun s => h.deg s o (m s), fun s => h.mem s o (m s), fun γ s => by rw [← hτ, ← h.eqv γ s o (m s), inv]⟩, fun s => h.closed s o (m s)⟩

theorem IsUnitLift.isLift {Ψ₀ : Sys R Γ J R} {F} (h : Φ.IsUnitLift Ψ₀.act id e F) (v : Φ.Valid) (hτ : ∀ γ, τ γ = Φ.deck _ (1, γ))
    (inv : ∀ γ r, Ψ₀.ρ γ r = r) : Ψ₀.IsLift τ Φ.car e fun s r => r • F s :=
  ⟨⟨by simp [h.nil], fun _ => ⟨fun _ _ _ _ => add_smul .., fun _ _ _ => mul_smul ..⟩, fun s r _ => (valid_cover v).isDifferentialGraded₂.smul_mem r (h.deg s),
    fun s r _ => Submodule.smul_mem _ r (h.mem s), fun γ s r _ => by rw [inv, hτ, h.eqv, map_smul]⟩, fun s r _ => by rw [d_smul, h.closed, cob_smul]⟩

namespace IsCross
variable (h : IsCross Φ Ψ Θ mid mid μ)
include h

theorem cover : IsCross Φ.cover Ψ.cover Θ.cover id mid μ :=
  ⟨valid_cover h.left, valid_cover h.right, valid_cover h.valid, fun γ => h.act ((γ.1, 1), γ.2, 1), fun γ => h.eqv ((γ.1, 1), γ.2, 1), h.sub, h.null⟩

def lift (F : List J → Φ.cover.Ch) (F' : List J' → Ψ.cover.Ch) : List (J × J') → Θ.cover.Ch :=
  AlexanderWhitney fun t u => h.cover.map (F (t.map Prod.fst) ⊗ₜ F' (u.map Prod.snd))

theorem lift_vertex (F F' j) : h.lift F F' [j] = h.cover.map (F [j.1] ⊗ₜ F' [j.2]) := by simp [lift, AlexanderWhitney]

theorem isUnitLift {act act' F F'} (l : Φ.IsUnitLift act id e F) (l' : Ψ.IsUnitLift act' id e' F') (ev : Even e) :
    Θ.IsUnitLift (fun γ => Prod.map (act γ.1) (act' γ.2)) rect (e + e') (h.lift F F') where
  nil := rfl
  deg s := AW_mem_addSubgroup fun t _ u _ _ k => add_zero (s.length - 1 + (e + e')) ▸
    h.cover.isHom.deg (KunnethModels.tmul_mem (l.deg _) (l'.deg _) (by simp only [List.length_map]; omega))
  mem s := AW_mem_addSubgroup (S := (Θ.cover.chainsOnVertices _).toAddSubgroup) fun t a u b _ _ =>
    h.cover.mem_chainsOnVertices (l.mem _) (l'.mem _) fun i p j q => mem_rect.2 ⟨List.map_subset _ a p, List.map_subset _ b q⟩
  eqv γ s := by
    simp only [lift, map_alexanderWhitney, AW_list_map, h.cover.natural h.cover (fun s _ a m => ⟨deck_of h.left (1, γ.1) s a, h.left.sub_act _ s a m⟩)
      (fun s _ a m => ⟨deck_of h.right (1, γ.2) s a, h.right.sub_act _ s a m⟩) (fun s a _ => deck_of h.valid (1, γ) s a)
      (fun i => (h.act ((1, γ.1), 1, γ.2) i).symm) fun a b => (h.eqv ((1, γ.1), 1, γ.2) a b).symm, ← l.eqv, ← l'.eqv, List.map_map]
    rfl
  closed s := by
    have k := AW_cob_eq_cob_AW_add_sub (fun t u => h.cover.map (F (t.map Prod.fst) ⊗ₜ F' (u.map Prod.snd))) s
    simp only [List.map_nil, l.nil, l'.nil, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, add_zero, smul_zero, sub_zero] at k
    rw [lift, ← k, map_alexanderWhitney₂]
    refine congrArg (AlexanderWhitney · s) (funext₂ fun t u => ?_)
    rw [h.cover.isHom.comm, d_tmul' h.cover.left.isDifferentialGraded₂ h.cover.right.isDifferentialGraded₂ ev (l.deg _), l.closed, l'.closed, map_sub, map_zsmul, cob_left, cob_right,
      cob_map, cob_map, List.length_map, cob₂]

end ArtinAllFields.Ch.Sys.IsCross
