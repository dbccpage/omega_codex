import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.IntegralityCriterion
noncomputable section
open Classical Filter Topology IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace PowerSeriesOnDisc
open LaurentSeriesCauchyProduct
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {wj : M.SpecialFibrePlace} {tj : F} {c : F → ℕ → Ω}
  {K : Type} [NormedCommRing K] (L : Lr 0 ℂ_[l] K)
theorem co_one (n : ℤ) : L.co (1 : K) 0 n = if n = 0 then 1 else 0 := by rw [← map_one L.c, L.cs]
theorem tw_mul (σ : ℂ_[l] ≃+* ℂ_[l]) (hσ : ∀ z, ‖σ z‖ = ‖z‖) {y y' u u' : K} (hy : ∀ n, L.co y' 0 n = σ (L.co y 0 n))
    (hu : ∀ n, L.co u' 0 n = σ (L.co u 0 n)) (n : ℤ) : L.co (y' * u') 0 n = σ (L.co (y * u) 0 n) := by
  have hc : Continuous σ := (AddMonoidHomClass.isometry_of_norm σ hσ).continuous
  have h1 := L.mu y' u' 0 n
  have h2 := (L.mu y u 0 n).map (σ : ℂ_[l] →+ ℂ_[l]) hc
  simp only [hy, hu] at h1
  refine h1.unique ?_
  convert h2 using 1
  all_goals first
    | rfl
    | (funext i; simp [map_mul])
theorem tw_prod (σ : ℂ_[l] ≃+* ℂ_[l]) (hσ : ∀ z, ‖σ z‖ = ‖z‖) : ∀ (m : ℕ) (u u' : Fin m → K),
    (∀ s n, L.co (u' s) 0 n = σ (L.co (u s) 0 n)) → ∀ n, L.co (∏ s, u' s) 0 n = σ (L.co (∏ s, u s) 0 n)
  | 0, u, u', _, n => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, co_one L]
    split_ifs <;> simp
  | m + 1, u, u', h, n => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact tw_mul L σ hσ (h 0) (tw_prod σ hσ m (fun s => u s.succ) (fun s => u' s.succ) (fun s => h s.succ)) n
theorem co_of_gz_map (σ : ℂ_[l] ≃+* ℂ_[l]) (hσ : ∀ z, ‖σ z‖ = ‖z‖) {w : ℂ_[l]} (hw : ‖w‖ < 1) (n : ℤ) :
    L.co (L.of (gz (σ w))) 0 n = σ (L.co (L.of (gz w)) 0 n) := by
  rw [co_of_gz L hw, co_of_gz L (by rw [hσ]; exact hw)]
  unfold gz
  split_ifs <;> simp [map_pow]
section G
variable (hH : IsDiscParameter M k τ wj tj) (hc : D1LocP M k τ wj tj c) {ex : F →+* K} (hex : IsExpansionMap L b M wj tj c ex)
include hH hc hex
theorem ga (a : F) (σ : Au l) (hσ : IsIsometryFixingField k σ) (n : ℤ) : L.co (ex ((τ σ).σ a)) 0 n = σ (L.co (ex a) 0 n) := by
  obtain ⟨m, z, hz, hL, he⟩ := hex.2 a
  choose w hw1 hw2 using fun s => hH.ra.1.cst σ hσ (z s)
  have hwn : ∀ s, ‖b.j (w s)‖ < 1 := fun s => by rw [hw2, hσ.1]; exact hz s
  have hT : (τ σ).σ tj = tj := (hH.fx σ hσ).1
  have hd : (τ σ).σ (∏ s, (tj - algebraMap Ω F (z s))) = ∏ s, (tj - algebraMap Ω F (w s)) := by
    rw [map_prod]
    exact Finset.prod_congr rfl (fun s _ => by rw [map_sub, hT, hw1])
  have hx := hc.ga _ σ hL hσ
  have hsx : (τ σ).σ ((∏ s, (tj - algebraMap Ω F (z s))) * a) = (∏ s, (tj - algebraMap Ω F (w s))) * (τ σ).σ a := by
    rw [map_mul, hd]
  have h1 : ex ((τ σ).σ ((∏ s, (tj - algebraMap Ω F (z s))) * a)) = ph L b c ((τ σ).σ ((∏ s, (tj - algebraMap Ω F (z s))) * a)) :=
    hex.1 _ hx.1
  have h2 : ex (∏ s, (tj - algebraMap Ω F (w s))) = ph L b c (∏ s, (tj - algebraMap Ω F (w s))) := hex.1 _ (dL hc L w)
  have hU := dU L hc w hwn
  have key : ex ((τ σ).σ a) = ph L b c ((τ σ).σ ((∏ s, (tj - algebraMap Ω F (z s))) * a)) * ∏ s, L.of (gz (b.j (w s))) := by
    have h3 : ex ((τ σ).σ ((∏ s, (tj - algebraMap Ω F (z s))) * a)) = ex (∏ s, (tj - algebraMap Ω F (w s))) * ex ((τ σ).σ a) := by
      rw [hsx, map_mul]
    rw [h1, h2] at h3
    rw [h3]
    linear_combination (-(ex ((τ σ).σ a))) * hU
  rw [key, he]
  refine tw_mul L σ hσ.1 (fun n => ?_) (tw_prod L σ hσ.1 m _ _ (fun s n => ?_)) n
  · rw [co_ph_eq_ps_cf L hc hx.1, co_ph_eq_ps_cf L hc hL]
    simp only [ps, cf]
    split_ifs
    · exact hx.2 _
    · simp
  · rw [hw2]
    exact co_of_gz_map L σ hσ.1 (hz s) n
end G
private def supFiniteExtension (a c : FinitePadicSubfield l) : FinitePadicSubfield l := ⟨a.1 ⊔ c.1, by have := a.2; have := c.2; infer_instance⟩
private lemma ub6 : ∀ (m : ℕ) (f : Fin m → FinitePadicSubfield l), ∃ K' : FinitePadicSubfield l, ∀ j, (f j).1 ≤ K'.1
  | 0, _ => ⟨⟨⊥, inferInstance⟩, fun j => j.elim0⟩
  | m + 1, f => by
    obtain ⟨K', hK⟩ := ub6 m (fun j => f j.succ)
    refine ⟨supFiniteExtension K' (f 0), fun j => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · exact le_sup_right
    · exact (hK i).trans le_sup_left
theorem isClosed_finiteExtension (K' : FinitePadicSubfield l) : IsClosed (K'.1 : Set ℂ_[l]) := by
  haveI : FiniteDimensional ℚ_[l] K'.1.toSubalgebra.toSubmodule := K'.2
  exact Submodule.closed_of_finiteDimensional K'.1.toSubalgebra.toSubmodule
theorem hs_mem {ι : Type} {S : IntermediateField ℚ_[l] ℂ_[l]} (hS : IsClosed (S : Set ℂ_[l])) {f : ι → ℂ_[l]} {a : ℂ_[l]}
    (hf : HasSum f a) (h : ∀ i, f i ∈ S) : a ∈ S :=
  IsClosed.mem_of_tendsto hS hf (Eventually.of_forall fun s => S.sum_mem (fun i _ => h i))
theorem co_mul_mem {S : IntermediateField ℚ_[l] ℂ_[l]} (hS : IsClosed (S : Set ℂ_[l])) {y u : K}
    (hy : ∀ n, L.co y 0 n ∈ S) (hu : ∀ n, L.co u 0 n ∈ S) (n : ℤ) : L.co (y * u) 0 n ∈ S :=
  hs_mem hS (L.mu y u 0 n) (fun i => S.mul_mem (hy i) (hu (n - i)))
theorem co_prod_mem {S : IntermediateField ℚ_[l] ℂ_[l]} (hS : IsClosed (S : Set ℂ_[l])) : ∀ (m : ℕ) (u : Fin m → K),
    (∀ s n, L.co (u s) 0 n ∈ S) → ∀ n, L.co (∏ s, u s) 0 n ∈ S
  | 0, u, _, n => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, co_one L]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  | m + 1, u, h, n => by
    rw [Fin.prod_univ_succ]
    exact co_mul_mem L hS (h 0) (co_prod_mem hS m (fun s => u s.succ) (fun s => h s.succ)) n
section F
variable (hc : D1LocP M k τ wj tj c) {ex : F →+* K} (hex : IsExpansionMap L b M wj tj c ex)
include hc hex
theorem fd (a : F) : ∃ k' : FinitePadicSubfield l, ∀ n, L.co (ex a) 0 n ∈ k'.1 := by
  obtain ⟨m, z, hz, hL, he⟩ := hex.2 a
  obtain ⟨k1, hk1⟩ := hc.fd _ hL
  have halg : ∀ s, IsAlgebraic ℚ_[l] (b.j (z s)) := fun s => (b.ok.2.2.2 _).1 ⟨z s, rfl⟩
  let kz : Fin m → FinitePadicSubfield l := fun s => ⟨ℚ_[l]⟮b.j (z s)⟯, adjoin.finiteDimensional (halg s).isIntegral⟩
  obtain ⟨K2, hK2⟩ := ub6 m kz
  let K' := supFiniteExtension k1 K2
  have hcl := isClosed_finiteExtension K'
  refine ⟨K', fun n => ?_⟩
  rw [he]
  refine co_mul_mem L hcl (fun n => ?_) (co_prod_mem L hcl m _ (fun s n => ?_)) n
  · rw [co_ph_eq_ps_cf L hc hL]
    simp only [ps, cf]
    split_ifs
    · exact (le_sup_left : k1.1 ≤ K'.1) (hk1 _)
    · exact K'.1.zero_mem
  · rw [co_of_gz L (hz s)]
    simp only [gz]
    split_ifs
    · have h1 : b.j (z s) ∈ K'.1 := (le_sup_right : K2.1 ≤ K'.1) (hK2 s (mem_adjoin_simple_self ℚ_[l] (b.j (z s))))
      exact pow_mem h1 _
    · exact K'.1.zero_mem
end F
end PowerSeriesOnDisc
end PadicSections.G.LocalCurveModels
