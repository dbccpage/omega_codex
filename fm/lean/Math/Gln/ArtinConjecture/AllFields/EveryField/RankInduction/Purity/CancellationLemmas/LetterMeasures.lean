import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CancellationLemmas.ModuleMeasures
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CancellationLemmas.GenericSimpleModules
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.CancellationLemmas₂
open ArtinSoluble ArtinSoluble.CA Function
open MC (𝔸 co)
variable {p : ℕ} [Fact p.Prime] {R B G L : Type} [CommRing R] [CommRing B] [CommGroup G] [TopologicalSpace G] {N : Subgroup G} {g : R →+* B}

theorem lift_subst (su : Surjective g) (e : L → L →₀ B) : ∃ d : L → L →₀ R, (∀ l, (d l).support ⊆ (e l).support) ∧
    ∀ {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] (φ : B →+* k) (ρ : L → V), subst d (φ.comp g) ρ = subst e φ ρ := by
  obtain ⟨s, z, h⟩ : ∃ s : B → R, s 0 = 0 ∧ ∀ b, g (s b) = b :=
    ⟨fun b => if b = 0 then 0 else surjInv su b, if_pos rfl, fun b => by by_cases h : b = 0 <;> simp [h, surjInv_eq su]⟩
  refine ⟨fun l => (e l).mapRange s z, fun l => Finsupp.support_mapRange, fun φ ρ => funext fun l => ?_⟩
  rw [subst, Finsupp.sum_mapRange_index (by simp)]
  simp only [RingHom.comp_apply, h, subst]

theorem exists_lin {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] (φ : B →+* k) (ρ : L → V) :
    ∃ E : (L →₀ B) →ₛₗ[φ] V, (∀ l, E (.single l 1) = ρ l) ∧ ∀ d, subst d φ ρ = fun l => E (d l) :=
  let := Module.compHom V φ
  ⟨⟨(Finsupp.linearCombination B ρ).toAddHom, (Finsupp.linearCombination B ρ).map_smul⟩,
    fun l => (Finsupp.linearCombination_single B _ _).trans (one_smul B _), fun _ => rfl⟩

variable (N) in
abbrev Idx : Type := {U : OpenSubgroup G // N ≤ U.toSubgroup} × G × ℤ

variable [IsCNL B] [hG : IsFiniteZpModule p G] (hN : N ∈ [⊥, CommGroup.torsion G])
include hG hN

theorem joint {τ : Type} [Fintype τ] {X : τ → Type} [∀ t, AddCommGroup (X t)] [∀ t, Module B (X t)] (c : Idx N → ∀ t, X t)
    (h : ∀ t, ∃ (m : ℕ) (x : Fin m → X t) (μ : Fin m → 𝔸 B G), ∀ b, c b t = comb μ x b.1.1 b.2.1 b.2.2) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → Idx N) (ν : ι → 𝔸 B G), ∀ b t, c b t = ∑ i, co (ν i) b.1.1 b.2.1 b.2.2 • c (a i) t := by
  obtain ⟨ι, _, x, μ, e⟩ : ∃ (ι : Type) (_ : Fintype ι) (x : ι → ∀ t, X t) (μ : ι → 𝔸 B G), ∀ b, c b = comb μ x b.1.1 b.2.1 b.2.2 := by
    choose m x μ h using h
    refine ⟨Σ t, Fin (m t), inferInstance, fun i => LinearMap.single B X i.1 (x i.1 i.2), fun i => μ i.1 i.2, fun b => ?_⟩
    rw [comb, Fintype.sum_sigma, ← Finset.univ_sum_single (c b)]
    exact Finset.sum_congr rfl fun t _ => by rw [h]; exact map_comb (LinearMap.single B X t) _ _ _ _
  obtain ⟨s, le, eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (coefs_fg (N := N) μ x)
  have ex (y : s) : ∃ b, c b = y.1 := have ⟨U, g, k, l, q⟩ := le y.2; ⟨(⟨U, l⟩, g, k), (e _).trans q⟩
  choose a ha using ex
  obtain ⟨ν, hν⟩ := lift (p := p) (μ := μ) (x := x) (v := fun y => c (a y)) hN (eq.le.trans (Submodule.span_mono fun y m => ⟨⟨y, m⟩, ha _⟩))
  exact ⟨s, inferInstance, a, ν, fun b t => (congrFun ((e b).trans (hν _ b.1.2 _ _)) t).trans (Finset.sum_apply ..)⟩

theorem HasGen.rep {Φ : GeometricPointModule R L → Prop} (H : HasGen Φ) (ℓ : Idx N → L) (su : Surjective g) (ker : ∀ M, Φ M → RingHom.ker g ≤ RingHom.ker M.g)
    (me : ∀ M, Φ M → ∀ φ : B →+* M.k, φ.comp g = M.g → ∀ f : Module.End M.k M.V →ₗ[M.k] M.k, ∃ (m : ℕ) (x : Fin m → M.k) (μ : Fin m → 𝔸 B G),
      ∀ b, f (M.ρ (ℓ b)) = ∑ i, x i * φ (co (μ i) b.1.1 b.2.1 b.2.2)) : ∃ (ι : Type) (_ : Fintype ι) (a : ι → Idx N) (ν : ι → 𝔸 B G),
    ∀ M, Φ M → ∀ φ : B →+* M.k, φ.comp g = M.g → ∀ b, M.ρ (ℓ b) = ∑ i, φ (co (ν i) b.1.1 b.2.1 b.2.2) • M.ρ (ℓ (a i)) := by
  obtain ⟨τ, _, V, oc, sp⟩ := H
  choose ψ hψ using fun t => factor su (ker _ (oc t))
  let al (t) : Algebra B (V t).k := (ψ t).toAlgebra
  have e (t) := Module.finBasis (V t).k (Module.End (V t).k (V t).V)
  obtain ⟨ι, _, a, ν, h⟩ := joint (p := p) (B := B) hN (τ := Σ t, Fin (Module.finrank (V t).k (Module.End (V t).k (V t).V))) (X := fun t => (V t.1).k)
    (fun b t => (e t.1).coord t.2 ((V t.1).ρ (ℓ b))) fun t => by
      obtain ⟨m, x, μ, h⟩ := me _ (oc t.1) _ (hψ t.1) ((e t.1).coord t.2)
      exact ⟨m, x, μ, fun b => (h b).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)⟩
  refine ⟨ι, ‹_›, a, ν, fun M o φ hφ b => ?_⟩
  choose c hc using fun i => su (co (ν i) b.1.1 b.2.1 b.2.2)
  obtain ⟨t, le⟩ := sp M o
  have := rel_of_le le (c := c) (a := fun i => ℓ (a i)) (l := ℓ b)
  simp only [← hφ, ← hψ, RingHom.comp_apply, hc] at this
  refine this ((e t).ext_elem fun j => (h b ⟨t, j⟩).trans ?_)
  rw [← Module.Basis.coord_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ => (((e t).coord j).map_smul _ _).symm

end ArtinAllFields.EF.RankInduction₂.Purity₃.CancellationLemmas₂
