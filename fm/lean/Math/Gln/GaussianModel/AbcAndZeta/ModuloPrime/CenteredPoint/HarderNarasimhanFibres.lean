import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.Lattice
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.CenteredPoint.EntropyConeModuloPrime
later_mathlib

open Discrete CatZeroCone EuclideanCone ParabolicBundle RankModule
open scoped NNReal RealInnerProductSpace

namespace ModP.CenteredFamily

variable {K : Type} [Field K] {ι : Type} [Fintype ι] (ν : ι ↪ OnePoint K) {Γ Δ : Type} [Fintype Γ]
  [Fintype Δ] [Nonempty Γ] [Nonempty Δ] {E : SampleSpace → Γ}

section Cone

variable {M : RankModule K} {X : Type*} [CatZeroCone X] [MulAction LocalPerm X]
  [EntropyCone X] [WeightCone K M X]

noncomputable instance :
    WeightCone K M (CenteredFamily X Γ) := .comap (isConeEmbedding_apply (uniformVariable Γ))

theorem harderNarasimhanFibre_apply_of_isCentered [Infinite K] {x : ι → CenteredFamily X Γ}
    {s : OnePoint K} (smul : ∀ (g : LocalPerm) (z : ι → X),
    g • harderNarasimhanFibre ν z s = harderNarasimhanFibre ν (g • z ·) s)
    [∀ E, IsCentered (harderNarasimhanFibre ν (x · E) s)] (hE : Uniform E) :
    harderNarasimhanFibre ν x s E = harderNarasimhanFibre ν (x · E) s := by
  let w := mk (fun E => harderNarasimhanFibre ν (x · E) s)
    fun g _ hE => by simp only [smul, smul_apply_eq_apply_smul _ g hE]
  have eq : harderNarasimhanFibre ν x s = w := harderNarasimhanFibre_eq_of_map_eq_harderNarasimhanFibre_map ν s
    (toFun · (uniformVariable Γ)) (by rfl) (fun _ => rfl) x
    (mk_apply (uniform_uniformVariable Γ))
  rw [eq, mk_apply hE]

end Cone

variable {p : ℕ} [Fact p.Prime] {G : GaussianModel K} [G.IsModP p]
    (x : ι → CenteredFamily G.M.Filtration Γ)
  (s : OnePoint K)

theorem harderNarasimhanFibre_apply (hE : Uniform E) :
    harderNarasimhanFibre ν x s E = harderNarasimhanFibre ν (x · E) s :=
  harderNarasimhanFibre_apply_of_isCentered ν (fun g _ => isSymmetryAction.fibre (.ofLocalPerm g) ..) hE

local notation "h" z:max => harderNarasimhanFibre ν z s

theorem inner_one_harderNarasimhanFibre : ⟪1, h x⟫ = ∑ v, ⟪1, x v⟫ := by
  simp only [inner_comm (1 : CenteredFamily _ Γ)]
  exact inner_one_eq_sum fun E hE u =>
    harderNarasimhanFibre_apply ν x s hE ▸ sum_inner_le_inner_harderNarasimhanFibre ..

variable (z : ι → CenteredFamily G.M.Filtration Δ)

theorem harderNarasimhanFibre_apply_coneAdd {D} (hED : Uniform (pair E D)) :
    (h x) E ∔ (h z) D = h fun v => x v E ∔ z v D := by
  have fibres (t) : ⟪harderNarasimhanFibre ν (x · E) t, harderNarasimhanFibre ν (z · D) t⟫ = 0 := by
    rw [← harderNarasimhanFibre_apply (hE := hED.fst), ← harderNarasimhanFibre_apply (hE := hED.snd)]
    exact inner_eq_zero _ _ hED
  have weights (a b) : ⟪x a E, z b D⟫ = 0 := inner_eq_zero _ _ hED
  calc (h x) E ∔ (h z) D = (h (x · E)) ∔ h (z · D) := by
        rw [harderNarasimhanFibre_apply (hE := hED.fst), harderNarasimhanFibre_apply (hE := hED.snd)]
    _ = h fun v => x v E ∔ z v D :=
        (harderNarasimhanFibre_coneAdd_of_inner_le _ _ fun t => by simp [fibres, weights]).symm

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {x : ι → CenteredFamily G.M.Filtration Γ} {z}

theorem LeAlong.harderNarasimhanFibre {ψ : Δ → Γ} (le : ∀ v, LeAlong ψ (x v) (z v)) :
    LeAlong ψ (h x) (h z) := fun E D hED => by
  simp [harderNarasimhanFibre_apply_coneAdd, hED, hED.shear ψ, (le _).eq hED]

theorem LeAlong.harderNarasimhanFibre_of_embedding {κ : Type} [Fintype κ] (e : κ ↪ ι) {ψ : Δ → Γ}
    {x : κ → CenteredFamily G.M.Filtration Γ} (le : ∀ k, LeAlong ψ (x k) (z (e k))) :
    LeAlong ψ (ParabolicBundle.harderNarasimhanFibre (e.trans ν) x s) (h z) := by
  let x' := Function.extend e x 0
  have zero (v) (off : v ∉ Set.range e) : x' v = 0 := Function.extend_apply' _ _ _ off
  have below (v) : LeAlong ψ (x' v) (z v) := by
    by_cases mem : v ∈ Set.range e
    · obtain ⟨k, rfl⟩ := mem
      simpa only [x', e.injective.extend_apply] using le k
    · exact zero v mem ▸ .zero_left
  simpa only [ParabolicBundle.harderNarasimhanFibre, ← harderNarasimhanFiltration₂_comp_of_eq_zero ν x' e zero, x',
    e.injective.extend_apply] using harderNarasimhanFibre ν s below

theorem LeAlong.harderNarasimhanFibre_right {ψ : Δ → Γ} {u : CenteredFamily G.M.Filtration Γ} (i : ι)
    (le : LeAlong ψ u (z i)) : LeAlong ψ u (h z) := by
  simpa [ParabolicBundle.harderNarasimhanFibre, harderNarasimhanFiltration₂_eq_const_of_forall_ne_eq_zero _ ()] using
    harderNarasimhanFibre_of_embedding ν s (.punit i) fun _ => le

instance [hx : ∀ v, (x v).IsSelfAbsorbing] : (h x).IsSelfAbsorbing where
  le_self := .harderNarasimhanFibre ν s fun v => (hx v).le_self
  exists_le := by
    choose ϱ le using fun v => (hx v).exists_le
    exact ⟨∑ v, ϱ v, by simpa [harderNarasimhanFibre, harderNarasimhanFiltration₂_smul_eq_const_sum_smul] using!
      LeAlong.harderNarasimhanFibre ν s le⟩

end ModP.CenteredFamily
