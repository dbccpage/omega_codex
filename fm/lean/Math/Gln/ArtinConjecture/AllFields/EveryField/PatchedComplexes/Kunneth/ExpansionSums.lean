import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BoundaryValueDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.PatchedElements
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
variable {p N M n n' : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  [IsLocalRing A] [IsNoetherianRing A] {x : StageRingProduct R →+* A} (l : Pat.IsLim StageUltrafilter₃ x)

include l

theorem Kunneth₂.exists_coords {ι : Type} [Fintype ι] (Z : Submodule A (ι → A)) (c : ι → ℕ → StageRingProduct R) (h : ∀ s : StageIndex₂ → ℕ, (fun k => x fun i => c k (s i) i) ∈ Z) :
    ∃ (r : ℕ) (ρ : Fin r → ι → StageRingProduct R) (d : Fin r → ℕ → StageRingProduct R), (∀ j, x ∘ ρ j ∈ Z) ∧
      ∀ k (s : StageIndex₂ → ℕ), (x fun i => c k (s i) i) = x (∑ j, (fun i => d j (s i) i) * ρ j k) := by
  obtain ⟨G, ad⟩ := exists_adic l
  obtain ⟨r, ρ, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian Z)
  obtain ⟨ρ, rfl⟩ := l.surj.comp_left.comp_left ρ
  obtain ⟨d, k⟩ := uniform (C := fun i => Fin r → R i.1) (fun n i a d => ∀ k, c k a i - ∑ j, d j * ρ j k i ∈ G i ^ n)
    (fun _ _ le i a d h k => Ideal.pow_le_pow_right le (h k)) fun s => by
    obtain ⟨d, e⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 (h s)
    obtain ⟨d, rfl⟩ := l.surj.comp_left d
    refine ⟨fun i j => d j i, fun n => Filter.eventually_all.2 fun k => ?_⟩
    simpa using (ad.ring ((fun i => c k (s i) i) - ∑ j, d j * ρ j k)).1 (by simp [← congrFun e k]) n
  refine ⟨r, ρ, fun j a i => d i a j, fun j => Submodule.subset_span ⟨j, rfl⟩, fun j s => ?_⟩
  rw [← sub_eq_zero, ← map_sub, ad.ring]
  exact fun n => (k n).mono fun i h => by simpa using h (s i) j

namespace Num
variable {D} (t : D.OperatorTensorSum n n' S R) {M₂ V : Type} [AddCommGroup M₂] [Module A M₂] [AddCommGroup V] [Module A V] {F₂ : D.Ops n' S R → M₂} {r : ℕ} {m : Fin r → M₂}

theorem OperatorTensorSum.Expands.change {c} (h : t.Expands x F₂ c m) {r'} {m' : Fin r' → M₂} (sp : ∀ s, F₂ (t.pick s) ∈ Submodule.span A (Set.range m')) :
    ∃ c', t.Expands x F₂ c' m' := by
  obtain ⟨q, ρ, d, mem, e⟩ := Kunneth₂.exists_coords l ((Submodule.span A (.range m')).comap (Fintype.linearCombination A m)) c fun s =>
    (congrArg (· ∈ Submodule.span A (.range m')) (h s)).mp (sp s)
  choose w hw using fun j => (Submodule.mem_span_range_iff_exists_fun A).1 (Submodule.mem_comap.1 (mem j))
  obtain ⟨w, rfl⟩ := l.surj.comp_left.comp_left w
  simp only [Function.comp_apply, Fintype.linearCombination_apply] at hw
  refine ⟨fun k a => ∑ j, d j a * w j k, fun s => ?_⟩
  have this (k) : (fun i => (∑ j, d j (s i) * w j k) i) = ∑ j, (fun i => d j (s i) i) * w j k := by ext; simp
  simp only [h s, e, this, map_sum, map_mul, Finset.sum_smul, mul_smul]
  simp only [Finset.sum_comm (t := (.univ : Finset (Fin q))), ← Finset.smul_sum, hw]

theorem OperatorTensorSum.sum_zero {ι : Type} [Fintype ι] (c : ι → ℕ → StageRingProduct R) (m : ι → M₂) (h : ∀ s : StageIndex₂ → ℕ, ∑ k, (x fun i => c k (s i) i) • m k = 0)
    (β : D.Ops n S R →ₛₗ[x] M₂ →ₗ[A] V) : ∑ k, β (t.comb (c k)) (m k) = 0 := by
  obtain ⟨q, ρ, d, mem : ∀ j, ∑ k, x (ρ j k) • m k = 0, e⟩ := Kunneth₂.exists_coords l (Fintype.linearCombination A m).ker c h
  obtain ⟨L, hL⟩ : ∃ L : (ℕ → StageRingProduct R) →ₛₗ[x] M₂ →ₗ[A] V, ∀ c, β (t.comb c) = L c := ⟨β.comp (σ₁₂ := .id _) ⟨⟨t.comb, fun a b => funext fun i =>
    (Finset.sum_congr rfl fun k _ => add_smul (a k i) (b k i) (t.fst k i)).trans Finset.sum_add_distrib⟩, fun a b => funext fun i =>
    (Finset.sum_congr rfl fun k _ => mul_smul (a i) (b k i) (t.fst k i)).trans 
      (Finset.smul_sum (r := a i) (s := .range (t.len i)) (f := fun k => b k i • t.fst k i)).symm⟩, fun _ => rfl⟩
  have this (k) : L (c k) = L (∑ j, ρ j k • d j) := by
    obtain ⟨r, z, z0, sp⟩ := l.exists_gen (𝔟 := ⊥) (X := fun _ => ℕ) (f := fun i a => (c k - ∑ j, ρ j k • d j) a i) fun s => by
      rw [Ideal.mem_bot, ← sub_eq_zero.2 (e k s), ← map_sub]; exact congrArg x (by ext; simp [mul_comm])
    choose w hw using fun i a => Ideal.mem_span_range_iff_exists_fun.1 (sp i a)
    rw [← sub_eq_zero, ← map_sub, show c k - ∑ j, ρ j k • d j = ∑ j, z j • fun a i => w i a j by ext a i; rw [← hw]; simp [mul_comm]]
    simp [Ideal.mem_bot.1 (z0 _)]
  simp only [hL, this, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => by simpa using congrArg (L (d j)) (mem j)

theorem OperatorTensorSum.Expands.sums' {c} (h : t.Expands x F₂ c m) (β : D.Ops n S R →ₛₗ[x] M₂ →ₗ[A] V) : t.Sums x F₂ (fun T => β T) (∑ k, β (t.comb (c k)) (m k)) :=
  fun r' c' m' h' => by
  simpa [add_neg_eq_zero] using t.sum_zero l (Sum.elim c c') (Sum.elim m (-m')) (fun s => by simpa [add_neg_eq_zero] using (h s).symm.trans (h' s)) β

theorem OperatorTensorSum.Expands.sums {c} (h : t.Expands x F₂ c m) {M₁ : Type} [AddCommGroup M₁] [Module A M₁] (F₁ : D.Ops n S R →ₛₗ[x] M₁)
    (fg : (Submodule.span A (Set.range F₁)).FG) (β : M₁ →ₗ[A] M₂ →ₗ[A] V) : t.Sums x F₂ (fun T => β (F₁ T)) (∑ k, β (F₁ (t.comb (c k))) (m k)) :=
  h.sums' l t (β.comp F₁)

theorem OperatorTensorSum.Expands.swap {M₁ : Type} [AddCommGroup M₁] [Module A M₁] {r'} (a : Fin r' → ∀ i : StageIndex₂, Oper n (R i.1) D.X (D.lev S i.2) →ₗ[R i.1] R i.1)
    (b : Fin r → ∀ i : StageIndex₂, Oper n' (R i.1) D.X (D.lev S i.2) →ₗ[R i.1] R i.1) (m' : Fin r' → M₁) (β : M₁ →ₗ[A] M₂ →ₗ[A] V) :
    t.Sums x (fun T => ∑ k, x (fun i => b k i (T i)) • m k) (fun T => β (∑ j, x (fun i => a j i (T i)) • m' j))
      (∑ j, ∑ k, x (fun i => ∑ s ∈ Finset.range (t.len i), a j i (t.fst s i) * b k i (t.snd s i)) • β (m' j) (m k)) := by
  obtain ⟨L, hL⟩ : ∃ L : D.Ops n S R →ₛₗ[x] M₁, ∀ T, L T = ∑ j, x (fun i => a j i (T i)) • m' j :=
    ⟨(Fintype.linearCombination A m').comp (σ₁₂ := x) ⟨⟨fun T j => x fun i => a j i (T i),
      fun T T' => funext fun j => (congrArg x (funext fun i => (a j i).map_add (T i) (T' i))).trans (x.map_add _ _)⟩,
      fun c T => funext fun j => (congrArg x (funext fun i => (a j i).map_smul (c i) (T i))).trans (x.map_mul c _)⟩, fun _ => rfl⟩
  have := OperatorTensorSum.Expands.sums' l t (F₂ := fun T => ∑ k, x (fun i => b k i (T i)) • m k) (c := fun k s i => b k i (t.snd s i)) (m := m) (fun _ => rfl) (β.comp L)
  simp only [LinearMap.comp_apply, hL] at this
  refine fun r c m h => .trans ?_ (this r c m h)
  rw [Finset.sum_comm]
  simp only [OperatorTensorSum.comb, map_sum, LinearMap.map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm]

end ArtinAllFields.EF.Sh.Num
