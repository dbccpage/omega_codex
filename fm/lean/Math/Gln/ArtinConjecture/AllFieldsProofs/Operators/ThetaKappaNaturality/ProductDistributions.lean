import Gln.ArtinConjecture.AllFields.EveryField.Operators.MeasureConstantTerm
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.FaceKernel.LastColumn
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ThetaMeasures.ThetaMap
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Op
open Kron (IsTest IsDist)
open ArtinAllFields.Cx (integ)
open ArtinAllFields.Cx.Lc (integ_ite)
open ArtinAllFields.Bd.Loc (fibrewiseCupProduct_dist isSchwartz_measure_fibre dist_slice)

section
variable {P X M R : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]

theorem isTest_pi [Finite P] {U : P → Set X} (hU : ∀ v, IsClopen (U v)) : IsTest .univ (Set.univ.pi U) := by
  have := (IsTest.pi (O := fun _ : P => (Set.univ : Set X)) fun v => (⟨(hU v).1.isCompact, (hU v).2, Set.subset_univ _⟩ : IsTest .univ (U v)))
  simpa using this

theorem pi_ext [Fintype P] [AddCommGroup M] {κ κ' : Set (P → X) → M} (d : IsDist .univ κ) (d' : IsDist .univ κ')
    (h : ∀ U : P → Set X, (∀ v, IsClopen (U v)) → κ (Set.univ.pi U) = κ' (Set.univ.pi U)) {W : Set (P → X)} (hW : IsClopen W) :
    κ W = κ' W := by
  have t : IsTest .univ W := ⟨hW.1.isCompact, hW.2, Set.subset_univ _⟩
  have m := (d.sub d').mem_of_cover (Q := ⊥) (𝓑 := {B | ∃ U : P → Set X, (∀ v, IsClopen (U v)) ∧ B = Set.univ.pi U}) t
    (by
      rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩
      exact ⟨fun v => U v ∩ V v, fun v => (hU v).inter (hV v), (Set.pi_inter_distrib).symm⟩)
    (by
      rintro _ ⟨U, hU, rfl⟩
      exact ⟨isTest_pi hU, by simp [h U hU]⟩)
    (by
      intro y hy
      have hn : W ∈ nhds y := hW.2.mem_nhds hy
      rw [nhds_pi, Filter.mem_pi] at hn
      obtain ⟨I, -, t, ht, sub⟩ := hn
      have b := loc_compact_Haus_tot_disc_of_zero_dim (H := X)
      choose C hC yC Ct using fun v => b.mem_nhds_iff.1 (ht v)
      refine ⟨Set.univ.pi C, ⟨C, fun v => hC v, rfl⟩, fun v _ => yC v, fun x hx => sub fun v _ => Ct v (hx v trivial)⟩)
  simpa [sub_eq_zero] using m

theorem exists_prod {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space A] [T2Space B] [CommRing R] {μ : Set A → R} {ν : Set B → R}
    (d : IsDist .univ μ) (d' : IsDist .univ ν) : ∃ m : Set (A × B) → R, IsDist .univ m ∧ ∀ U V, m (U ×ˢ V) = μ U * ν V :=
  ⟨fun W => integ μ fun a => ν (Prod.mk a ⁻¹' W),
    fibrewiseCupProduct_dist (c := fun _ : List Unit => μ) (k := fun _ U a => ν (Prod.mk a ⁻¹' U)) 0 (fun _ => d)
      (fun _ _ => isSchwartz_measure_fibre (fun _ => d'.empty) fun _ _ => .const _) (fun _ => dist_slice d') [],
    fun U V => by simp only [Set.mk_preimage_prod_right_eq_if, apply_ite ν, d'.empty, integ_ite d.empty, smul_eq_mul]⟩

theorem exists_pi_fin [CommRing R] (n : ℕ) (μ : Fin n → Set X → R) (d : ∀ v, IsDist .univ (μ v)) :
    ∃ κ : Set (Fin n → X) → R, IsDist .univ κ ∧ ∀ U : Fin n → Set X, κ (Set.univ.pi U) = ∏ v, μ v (U v) := by
  induction n with
  | zero =>
    refine ⟨fun W => if (Fin.elim0 : Fin 0 → X) ∈ W then 1 else 0, fun U U' _ _ j => ?_, fun U => by simp⟩
    have e (x : Fin 0 → X) : x = Fin.elim0 := funext fun i => i.elim0
    by_cases a : (Fin.elim0 : Fin 0 → X) ∈ U
    · have : (Fin.elim0 : Fin 0 → X) ∉ U' := fun b => Set.disjoint_left.1 j a b
      simp [a, this]
    · simp [a]
  | succ n ih =>
    obtain ⟨κ, dκ, hκ⟩ := ih (fun j => μ j.succ) fun j => d _
    obtain ⟨m, dm, hm⟩ := exists_prod (d 0) dκ
    let e : (Fin (n + 1) → X) ≃ₜ X × (Fin n → X) :=
      { toFun := fun x => (x 0, fun j => x j.succ)
        invFun := fun q => Fin.cons q.1 q.2
        left_inv := fun x => Fin.cons_self_tail x
        right_inv := fun q => by simp
        continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun j => continuous_apply _)
        continuous_invFun := by
          refine continuous_pi fun i => ?_
          induction i using Fin.cases with
          | zero => simpa using continuous_fst
          | succ j => exact ((continuous_apply j).comp continuous_snd).congr fun q => by simp }
    refine ⟨fun W => m (e '' W), dm.image e (Set.mapsTo_univ _ _), fun U => ?_⟩
    have : e '' Set.univ.pi U = U 0 ×ˢ Set.univ.pi fun j => U j.succ := by
      ext ⟨a, f⟩
      rw [e.image_eq_preimage_symm]
      change (Fin.cons a f : Fin (n + 1) → X) ∈ Set.univ.pi U ↔ (a, f) ∈ U 0 ×ˢ Set.univ.pi fun j => U j.succ
      simp [Fin.forall_fin_succ]
    simp only [this, hm, hκ, Fin.prod_univ_succ]
theorem exists_pi [Fintype P] [CommRing R] (μ : P → Set X → R) (d : ∀ v, IsDist .univ (μ v)) :
    ∃ κ : Set (P → X) → R, IsDist .univ κ ∧ ∀ U : P → Set X, (∀ v, IsClopen (U v)) → κ (Set.univ.pi U) = ∏ v, μ v (U v) := by
  let σ := Fintype.equivFin P
  obtain ⟨κ, dκ, hκ⟩ := exists_pi_fin (Fintype.card P) (fun j => μ (σ.symm j)) fun j => d _
  let h : (P → X) ≃ₜ (Fin (Fintype.card P) → X) :=
    { toFun := fun f j => f (σ.symm j)
      invFun := fun g i => g (σ i)
      left_inv := fun f => by ext; simp
      right_inv := fun g => by ext; simp
      continuous_toFun := continuous_pi fun j => continuous_apply _
      continuous_invFun := continuous_pi fun i => continuous_apply _ }
  refine ⟨fun W => κ (h '' W), dκ.image h (Set.mapsTo_univ _ _), fun U _ => ?_⟩
  have : h '' Set.univ.pi U = Set.univ.pi fun j => U (σ.symm j) := by
    ext g
    rw [h.image_eq_preimage_symm]
    change (fun i => g (σ i)) ∈ Set.univ.pi U ↔ g ∈ Set.univ.pi fun j => U (σ.symm j)
    simp only [Set.mem_univ_pi]
    exact ⟨fun H j => by simpa using H (σ.symm j), fun H i => by simpa using H (σ i)⟩
  simp only [this, hκ]
  exact Equiv.prod_comp σ.symm fun v => μ v (U v)
end

variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : ArtinSoluble.L.Loc.Curve p} {k : Type} [Field k] [NumberField k] (Q : ArtinSoluble.L.Op.Quad p k 𝔈)
  {P : Type} [Fintype P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] (F : ∀ v, ArtinSoluble.L.Loc.Model 𝔈 (𝒦 v)) (a b : ℕ)
  [NeZero a] [NeZero b] {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra (Witt p) Λ] [CommRing A] [Algebra Λ A]

include Q in
theorem kappaAll_spec (root : ∀ v, ∃ ζ : 𝒦 v, IsPrimitiveRoot ζ p) (𝔟 : ∀ v, Bd Λ A (𝒦 v)) (s : Bool) :
    IsDist .univ (kappaAll F a b 𝔟 s) ∧ ∀ U : P → Set _, (∀ v, IsClopen (U v)) →
      kappaAll F a b 𝔟 s (Set.univ.pi U) = ∏ v, (𝔟 v).φ (kappa (F v) s a b (𝔟 v).S (𝔟 v).Λ₀ (U v)) := by
  obtain ⟨κ, dκ, hκ⟩ := exists_pi (fun v U => (𝔟 v).φ (kappa (F v) s a b (𝔟 v).S (𝔟 v).Λ₀ U))
    fun v => (isKappa (F v) s a b (𝔟 v).S (𝔟 v).Λ₀ Q (root v)).dist.map (𝔟 v).φ.toAddMonoidHom
  exact Classical.epsilon_spec (p := fun κ : Set (P → _) → A => IsDist .univ κ ∧ ∀ U : P → Set _, (∀ v, IsClopen (U v)) →
    κ (Set.univ.pi U) = ∏ v, (𝔟 v).φ (kappa (F v) s a b (𝔟 v).S (𝔟 v).Λ₀ (U v))) ⟨κ, dκ, hκ⟩

end ThetaMeasures.ThetaMap
