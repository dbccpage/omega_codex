import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CancellationLemmas.ModuleMeasures
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Measure
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.CancellationLemmas₂
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter MC
variable {p : ℕ} [Fact p.Prime] {B G X ι : Type} [CommRing B] [IsCNL B] [CommGroup G] [TopologicalSpace G] [AddCommGroup X] [Module B X] [Fintype ι]

theorem coeff_lim (x y : 𝕆 B) (k : ℤ) (e : ℕ) :
    ∀ᶠ M : ℕ in atTop, (x * y).coeff k - ∑ a ∈ Finset.Icc (-M : ℤ) M, x.coeff a * y.coeff (k - a) ∈ maximalIdeal B ^ e := by
  obtain ⟨a, ha⟩ := MC.BoundaryRing₂.tends x e
  obtain ⟨b, hb⟩ := MC.BoundaryRing₂.tends y e
  filter_upwards [eventually_ge_atTop (a.natAbs + (k - b).natAbs)] with M l
  have := 𝕆.coeff_mul (a := -M) (b := k - M) (fun j _ => ha j (by omega)) (fun j _ => hb j (by omega)) k
  rwa [sub_sub_cancel] at this

section
variable (U : OpenSubgroup G) [Fintype (G ⧸ U.toSubgroup)] (θ : 𝔸 B G) (g : G) (k : ℤ) (e : ℕ)

theorem co_lim (μ : 𝔸 B G) : ∀ᶠ M : ℕ in atTop,
    co (θ * μ) U g k - ∑ h : G ⧸ U.toSubgroup, ∑ a ∈ Finset.Icc (-M : ℤ) M, co θ U (g / h.out) (k - a) * co μ U h.out a ∈ maximalIdeal B ^ e := by
  have s (y : G ⧸ U.toSubgroup → 𝕆 B) : (∑ a, y a).coeff k = ∑ a, (y a).coeff k := map_sum ((𝕆.isLinear_coeff k).mk' _) _ _
  simp only [mul_comm θ, mul_comm (co θ _ _ _)]
  simp only [co, map_mul, coeff_mul, s, ← Finset.sum_sub_distrib, QuotientGroup.mk_div, QuotientGroup.out_eq', inv_mul_eq_div]
  exact (eventually_all.2 fun h => coeff_lim ((Iwasawa.proj U μ).coeff h) ((Iwasawa.proj U θ).coeff (g / h)) k e).mono fun M m => Ideal.sum_mem _ fun h _ => m h

theorem comb_lim (μ : ι → 𝔸 B G) (x : ι → X) : ∀ᶠ M : ℕ in atTop, comb (fun i => θ * μ i) x U g k -
    ∑ h : G ⧸ U.toSubgroup, ∑ a ∈ Finset.Icc (-M : ℤ) M, co θ U (g / h.out) (k - a) • comb μ x U h.out a ∈ maximalIdeal B ^ e • (⊤ : Submodule B X) := by
  filter_upwards [eventually_all.2 fun i => co_lim U θ g k e (μ i)] with M m
  simp only [comb, Finset.smul_sum, smul_smul]
  simp only [Finset.sum_comm (t := (.univ : Finset ι)), ← Finset.sum_smul, ← Finset.sum_sub_distrib, ← sub_smul]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (m i) trivial
end

variable (B) in
structure IsDist (a : OpenSubgroup G → G → ℤ → X) : Prop where
  tail : ∀ U g (e : ℕ), ∀ᶠ k in atBot, a U g k ∈ maximalIdeal B ^ e • (⊤ : Submodule B X)
  add : ∀ (U V : OpenSubgroup G) (s : Finset (G ⧸ U.toSubgroup)) (g : G) k, (∀ x : G, ↑x ∈ s ↔ (x : G ⧸ V.toSubgroup) = g) → a V g k = ∑ x ∈ s, a U x.out k

variable [hG : IsFiniteZpModule p G]
include hG

theorem IsDist.meas {a : OpenSubgroup G → G → ℤ → B} (h : IsDist B a) : ∃ θ : 𝔸 B G, ∀ U g k, co θ U g k = a U g k := by
  have fin (U : OpenSubgroup G) := Fintype.ofFinite (G ⧸ U.toSubgroup)
  obtain ⟨θ, e⟩ := Th.exists_meas (fun U g k => a U g.out k) (fun U g e => by simpa using h.tail U g.out e) fun U V s g k m => h.add U V s _ k (by simpa using m)
  exact ⟨θ, fun U g k => by rw [e, h.add U U {(g : G ⧸ U.toSubgroup)} g k fun _ => Finset.mem_singleton, Finset.sum_singleton]⟩

open TrivSqZeroExt in
theorem IsDist.comb [Module.Finite B X] {a : OpenSubgroup G → G → ℤ → X} (h : IsDist B a) : ∃ (m : ℕ) (μ : Fin m → 𝔸 B G) (x : Fin m → X), ∀ U g k, CancellationLemmas₂.comb μ x U g k = a U g k := by
  obtain ⟨P, _, _, _, r, _, j, inj, mul⟩ : ∃ (P : Type) (_ : CommRing P) (_ : IsCNL P) (_ : Algebra B P) (r : P →ₐ[B] B) (_ : IsLocalHom r.toRingHom) (j : X →ₗ[B] P),
      Function.Injective j ∧ ∀ s x, s * j x = j (r s • x) := by
    let _ : Module Bᵐᵒᵖ X := Module.compHom X ((RingHom.id B).fromOpposite mul_comm)
    have : IsCentralScalar B X := ⟨fun _ _ => rfl⟩
    have l : IsLocalHom (fstHom B B X).toRingHom := ⟨fun _ => isUnit_iff_isUnit_fst.2⟩
    have := (fstHom B B X).toRingHom.domain_isLocalRing
    exact ⟨TrivSqZeroExt B X, inferInstance, isCNL_of_finite_of_isLocalRing (algebraMap B _) (RingHom.finite_algebraMap.2 (inferInstanceAs (Module.Finite B (B × X)))), inferInstance,
      fstHom B B X, l, inrHom B X, inr_injective, fun s x => by ext <;> simp⟩
  have le : (maximalIdeal B).map (algebraMap B P) ≤ maximalIdeal P := Ideal.map_le_iff_le_comap.2 fun b m (u : IsUnit _) => m (by simpa using u.map r)
  obtain ⟨θ, hθ⟩ := IsDist.meas (p := p) (a := fun U g k => j (a U g k)) ⟨fun U g e => (h.tail U g e).mono fun k m =>
    Submodule.smul_induction_on (p := (j · ∈ maximalIdeal P ^ e • (⊤ : Submodule P P))) m (fun b m x _ => by
      rw [map_smul, ← algebraMap_smul P b]
      exact Submodule.smul_mem_smul (Ideal.pow_right_mono le e (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ m)) trivial)
      fun _ _ a b => by rw [map_add]; exact add_mem a b, fun U V s g k m => by rw [h.add U V s g k m, map_sum]⟩
  obtain ⟨m, x, top⟩ := Module.Finite.exists_fin (R := B) (M := X)
  have c (U g k) : CancellationLemmas₂.comb (fun _ : Unit => θ) (fun _ => (1 : P)) U g k = j (a U g k) := by simp [CancellationLemmas₂.comb, hθ]
  obtain ⟨ν, hν⟩ := lift (p := p) (N := ⊥) (μ := fun _ : Unit => θ) (x := fun _ => (1 : P)) (v := j ∘ x) (by simp) (coefs_le fun U g k _ => by
    rw [c, Set.range_comp]
    exact Submodule.span_subset_span B P _ (Submodule.apply_mem_span_image_of_mem_span j (top.ge trivial)))
  refine ⟨m, fun i => measureRingMap r.toRingHom (ν i), x, fun U g k => inj ?_⟩
  rw [← c, hν U bot_le, CancellationLemmas₂.comb, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [coeff_measureMap]; exact (mul _ _).symm

end ArtinAllFields.EF.RankInduction₂.Purity₃.CancellationLemmas₂
