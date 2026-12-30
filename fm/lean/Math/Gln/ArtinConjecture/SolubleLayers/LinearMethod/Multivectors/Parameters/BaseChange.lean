import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Parameters.BaseChangeEulerRoots
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Parameters.GenericLimitForm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.ArtinFormalism.PlacesOfLimitFields
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.LocalModels
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Par
open Fam hiding Generic decompositionEmbedding₂
variable {p : ℕ} [Fact p.Prime] {B : Base p}

theorem IsPar.eval_eq_zero {K : PField p} [FiniteDimensional ℚ_[p] K] {N π e} {η : Fin N → Kˣ →* ℂ_[p]ˣ} (h : IsPar B π e η) (β : ℂ_[p]ˣ) :
    (π.H B.ι (e⁻¹ • B.v₀)).eval β.1⁻¹ = 0 ↔ ∃ j, Unram (η j) ∧ β = η j (Par.ϖ K) := by
  rw [h.euler (Par.ϖ K) (Par.unif K).lt (Par.unif K).max, root_iff _ (η · _)]; simp

variable [IsIso B] {W : Basic} {L L₁ : LimitField p} [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {π π₁ : ℕ → Z.Form}
  {S₀ S₁ : Set (Place p)} {O O₁ : Coef p} {C : Type} [NormedField C] [NormedAlgebra ℂ_[p] C] [NormedAlgebra (Ultra ℂ_[p]) C]
  {h : IsLim B W L π S₀ O} {h₁ : IsLim B W L₁ π₁ S₁ O₁} {J : Jet h.forms ℂ_[p] C} {J₁ : Jet h₁.forms ℂ_[p] C} {f : ℕ} {a : 𝔾 p} {a' : ℕ → GQ}

namespace Jet.IsOne
variable (one : J.IsOne) (one₁ : J₁.IsOne)
include one

theorem eq_of_pow (gen : Fam.Generic B W L π f) {v : B.PrimesAboveP L} {i j} (hi : ∀ x m, Unram (J.η' x m v i)) (hj : ∀ x m, Unram (J.η' x m v j))
    {u : v.Kˣ} (dv : Par.ord u ∣ f) (e : J.η v i u = J.η v j u) : i = j := by
  obtain ⟨d, α, deg, lim, ap, -⟩ := gen _ (Par.ofSeq_mem (B := B) (J.e v))
  have rt {i} (u : ∀ x m, Unram (J.η' x m v i)) := (root_iff .univ α (J.η v i (Par.ϖ _))).1 <|
    tendsto_nhds_unique_of_eventuallyEq (Par.tendsto_eval deg lim ((one.lim ⟨_, rfl⟩ v i (Par.ϖ _)).inv₀ (Units.ne_zero _))) tendsto_const_nhds
      ((J.par ⟨_, rfl⟩).mono fun m k => ((k v).1.eval_eq_zero _).2 ⟨i, u _ m, rfl⟩)
  have un {i} (k : ∀ x m, Unram (J.η' x m v i)) : Unram (J.η v i) := fun u n => Units.ext <|
    tendsto_nhds_unique ((one.lim ⟨_, rfl⟩ v i u).congr fun m => congrArg Units.val (k _ m u n)) tendsto_const_nhds
  obtain ⟨c, hc⟩ := dv
  replace e := congrArg (· ^ c) e
  simp only [Par.eq_zpow (un hi) u, Par.eq_zpow (un hj) u, ← zpow_mul, ← hc] at e
  obtain ⟨k, -, a⟩ := rt hi
  obtain ⟨l, -, b⟩ := rt hj
  obtain rfl : k = l := by_contra fun n => ap n 0 (by simpa [a, b] using congrArg Units.val e)
  by_contra n
  obtain ⟨u, k⟩ := J.generic v i j n 0
  simp [Par.eq_zpow (un hi) u, Par.eq_zpow (un hj) u, a, b] at k

include one₁

theorem exists_perm (gen : Fam.Generic B W L π f) {v : B.PrimesAboveP L} {w : B.PrimesAboveP L₁} (n : w.Kˣ →* v.Kˣ)
    (nm : ∀ u, Algebra.norm ℚ_[p] (n u : v.K) = Algebra.norm ℚ_[p] (u : w.K))
    (cc : ∀ u, B.comp w.emb (Fam.cen B L₁ π₁) u = B.comp v.emb (Fam.cen B L π) (n u))
    (up : ∀ᶠ m in NatHyperfilter, RootsUp B (π m) (π₁ m) ((J.e v m)⁻¹ • B.v₀) ((J₁.e w m)⁻¹ • B.v₀) f) :
    ∃ σ : Equiv.Perm (Fin W.N), ∀ i u, J₁.η w (σ i) u = J.η v i (n u) := by
  obtain ⟨i, un⟩ := one.unram v
  have x : h.forms.pts := ⟨_, rfl⟩
  have y : h₁.forms.pts := ⟨_, rfl⟩
  have ev : ∀ᶠ m in NatHyperfilter, Par.ord (n (Par.ϖ _)) ∣ f ∧ ∀ j ≠ i, ∃ k, ∀ u, J₁.η' y m w k u = J.η' x m v j (n u) := by
    filter_upwards [up, J.par x, J₁.par y, J.emb.eventually_decompositionEmbedding_mem_iff h.field, J₁.emb.eventually_decompositionEmbedding_mem_iff h₁.field] with m ⟨r, dv, hr, rt⟩ a b c d
    rw [(resDeg_eq_and_deg_artinMap_eq_neg_ord (c v)).1, (resDeg_eq_and_deg_artinMap_eq_neg_ord (d w)).1] at hr
    have o (u) : Par.ord (n u) = r * Par.ord u := mul_left_cancel₀ (Nat.cast_ne_zero.2 (Par.unif v.K).f_pos.ne') (by
      rw [← valuation_norm, nm, valuation_norm, hr, Nat.cast_mul, mul_assoc])
    refine ⟨by simpa [o, Int.natCast_dvd_natCast] using dv, fun j ne => ?_⟩
    obtain ⟨k, hk, e⟩ := ((b w).1.eval_eq_zero (J.η' x m v j (Par.ϖ _) ^ r)).1 (by simpa using rt _ (((a v).1.eval_eq_zero _).2 ⟨j, un x m j ne, rfl⟩))
    exact ⟨k, fun u => by rw [Par.eq_zpow hk, Par.eq_zpow (un x m j ne), ← e, o, zpow_mul, zpow_natCast]⟩
  have ex (j : {j // j ≠ i}) : ∃ k, ∀ u, J₁.η w k u = J.η v j (n u) :=
    (Ultrafilter.eventually_exists_iff.1 (ev.mono fun _ k => k.2 j j.2)).imp fun k e u => Units.ext <|
      tendsto_nhds_unique_of_eventuallyEq (one₁.lim y ..) (one.lim x ..) (e.mono fun _ e => congrArg Units.val (e u))
  choose k hk using ex
  obtain ⟨_, dv, -⟩ := ev.exists
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ k Subtype.val_injective fun j l e => Subtype.ext <|
    one.eq_of_pow gen (un · · j j.2) (un · · l l.2) dv (by rw [← hk, ← hk, e])
  simp only [← hσ, Subtype.forall] at hk
  refine ⟨σ, fun j u => ?_⟩
  obtain ne | rfl := ne_or_eq j i
  · exact hk j ne u
  have := cc u
  rwa [← one.prod, ← one₁.prod, ← Equiv.prod_comp σ, Fintype.prod_eq_mul_prod_compl j, Fintype.prod_eq_mul_prod_compl j,
    Finset.prod_congr rfl fun l (m : l ∈ ({j}ᶜ : Finset _)) => hk l (by simpa using m) u, mul_left_inj] at this

theorem above (gen : Fam.Generic B W L π f) (hL) (e : a⁻¹ * ofSeq p a' ∈ L₁) (cc : Fam.cen B L₁ π₁ = Ch.conj (Fam.cen B L π) a hL)
    (up : ∀ᶠ m in NatHyperfilter, ∀ q, RootsUp B (π m) (π₁ m) (a' m • q) q f) : Above a J.chars J₁.chars := .of_norm hL fun v w n hv nm c => by
  have m := (J.emb.isSetSeq h.field v fun m => ((J₁.e w * a'⁻¹) m)⁻¹ • B.v₀).1 (by
    simp only [Par.place_eq]
    rw [Hecke.ofSeq_inducedPlace, ← B.pr_eq_iff_place_mem_prime, v.prime_of_embedding_eq, ← hv, B.pr_eq_iff_exists_mul]
    exact ⟨1, _, hL _ (mul_mem (J₁.emb w) (L₁.toSubgroup.inv_mem e)), by simp [mul_assoc]⟩)
  obtain ⟨σ, k⟩ := one.exists_perm one₁ gen n nm (cc ▸ c _) ((up.and m).mono fun m k => (k.1 _).of_mem (by simpa [mul_smul] using k.2))
  exact σ.surjective.forall.2 fun i => ⟨i, fun u => congrArg (Units.map _) (k i u)⟩

end Jet.IsOne
end ArtinSoluble.L.Multivectors
