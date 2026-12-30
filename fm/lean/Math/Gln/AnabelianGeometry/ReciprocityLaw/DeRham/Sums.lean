import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Eigenbasis
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Restriction
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.GlobalStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
open Filter Topology Matrix TensorProduct

variable {p : ℕ} [Fact p.Prime] {P : DeRhamRing p}

namespace Sums
variable {L : Type} [Field L] {n N : ℕ} {τ : LocalRep p N} {e : AlgebraicClosure L →+* PadicAlgCl p}
  {r : GaloisGroup L → Matrix (Fin n) (Fin n) (PadicAlgCl p)}
  {J : Matrix (Fin N) (Fin n) (PadicAlgCl p)}

variable (e r τ J) in
def Intertwines : Prop :=
  ∀ (g : LocalGroup p) (σ : GaloisGroup L), (∀ x, e (σ x) = g (e x)) →
    J * r σ = (τ g).map (algebraMap ℚ_[p] (PadicAlgCl p)) * J

theorem Intertwines.mem_span_invariants (hJ : Intertwines τ e r J) (hr : IsDeRhamEverywhere P r)
    (he : ∀ᶠ g : LocalGroup p in 𝓝 1, ∃ σ : GaloisGroup L, ∀ x, e (σ x) = g (e x))
    (f : PadicAlgCl p →ₗ[ℚ_[p]] ℚ_[p]) (v : Fin n → PadicAlgCl p) :
    (Algebra.linearMap ℚ_[p] P.F ∘ₗ f).compLeft (Fin N) (J *ᵥ v) ∈
      Submodule.span P.F (invariants P τ) := by
  let Φ := ((Algebra.linearMap ℚ_[p] P.F ∘ₗ f).compLeft (Fin N) ∘ₗ
    J.mulVecLin.restrictScalars ℚ_[p]).liftBaseChange P.F
  have hΦ (c v i) : Φ (c ⊗ₜ v) i = f ((J *ᵥ v) i) • c := by
    rw [Algebra.smul_def, mul_comm]; rfl
  suffices ⊤ ≤ (Submodule.span P.F (invariants P τ)).comap Φ by
    simpa [Φ] using this (x := 1 ⊗ₜ v) trivial
  rw [← hr e, Submodule.span_le]
  refine fun d hd => Submodule.subset_span (he.mono fun g ⟨σ, hσ⟩ i => ?_)
  conv_rhs => rw [← hd g σ hσ]
  clear hd
  induction d using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, smul_add, Finset.sum_add_distrib, hx, hy]
  | tmul c v =>
    have : (J *ᵥ r σ *ᵥ v) i = ∑ j, τ g i j • (J *ᵥ v) j := by
      rw [mulVec_mulVec, hJ g σ hσ, ← mulVec_mulVec]
      simp only [Algebra.smul_def]; rfl
    simp only [map_tmul, hΦ, LinearMap.restrictScalars_apply, mulVecLin_apply, this, map_sum,
      map_smul, Finset.sum_smul, smul_assoc, AlgEquiv.toLinearMap_apply]

theorem Intertwines.mem_span_weights (hJ : Intertwines τ e r J) {h : Multiset ℤ}
    (hr : HasWeights r e h) {Q : ℤ → Prop} (hQ : ∀ a ∈ h, Q a) (v : Fin n → PadicAlgCl p) :
    algebraMap _ ℂ_[p] ∘ (J *ᵥ v) ∈ Submodule.span ℂ_[p]
      {x | ∃ a, Q a ∧ ∀ᶠ g in 𝓝 1, action τ g x = cyclotomic g ^ (-a) • x} := by
  obtain ⟨x, a, rfl, hx⟩ := hr
  rw [show algebraMap _ ℂ_[p] ∘ (J *ᵥ v) = _ from funext (RingHom.map_mulVec _ J v),
    ← x.sum_repr (_ ∘ v), mulVec_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [mulVec_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨a k, hQ _ (by simp), ?_⟩)
  have hfix : ∀ᶠ g : LocalGroup p in 𝓝 1, ∀ i j, g (J i j) = J i j :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) (J i j)).mem_nhds (Subgroup.one_mem _)
  filter_upwards [hx, hfix] with g ⟨σ, hσ, hx⟩ hfix
  replace hfix (i j) : act g (algebraMap _ _ (J i j)) = algebraMap _ _ (J i j) :=
    (act_coe g _).trans (congrArg _ (hfix i j))
  have : action τ g (J.map (algebraMap _ ℂ_[p]) *ᵥ x k) =
      ((τ g).map (algebraMap ℚ_[p] (PadicAlgCl p)) * J).map (algebraMap (PadicAlgCl p) ℂ_[p]) *ᵥ
        fun i => act g (x k i) := by
    rw [Matrix.map_mul, ← mulVec_mulVec]
    ext i
    simp only [action, mulVec, dotProduct, map_apply, map_sum, map_mul, hfix, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply]
  rw [this, ← hJ g σ hσ, Matrix.map_mul, ← mulVec_mulVec, hx, mulVec_smul, _root_.inv_zpow',
    ← map_zpow₀, algebraMap_smul]

end Sums

open Sums in
theorem sumsAreDeRham (tate : AxSenTate p) (lifting : Lifting P)
    (constituents : ConstituentsAreDeRham P) : SumsAreDeRham P := by
  rintro L _ _ N r ρ A ⟨n, d, s, j, hs, hj⟩ e
  choose hdR h hweights hh using fun i =>
    (constituents L _ _ (s i) (A i) (hs i)).imp_right fun h => h e
  let J (i) := LinearMap.toMatrix' (LinearMap.proj i ∘ₗ j.toLinearMap)
  have hJ (i x) : J i *ᵥ x = j x i := LinearMap.toMatrix'_mulVec _ _
  have hmap (i) : Intertwines (fun g => (localRep ρ e g)⁻¹ᵀ) e (dual (s i)) (J i)ᵀ := fun g σ hσ => by
    dsimp only
    rw [localRep_eq ρ hσ, ← coe_units_inv, ← map_inv, dual, transpose_map, ← transpose_mul,
      ← transpose_mul, transpose_inj, ext_iff_mulVec]
    intro x
    rw [← mulVec_mulVec, ← mulVec_mulVec, hJ, hJ]
    exact (hj _ _ _).symm
  have hsum (k) : ∃ v : ∀ i, Fin (n i) → PadicAlgCl p, ∑ i, (J i)ᵀ *ᵥ v i = Pi.single k 1 := by
    let K (i : Fin r) := LinearMap.toMatrix'
      (j.symm.toLinearMap ∘ₗ LinearMap.single _ (fun i => Fin (n i) → PadicAlgCl p) i)
    have hK (i y) : K i k ⬝ᵥ y = j.symm (Pi.single i y) k :=
      congrFun (LinearMap.toMatrix'_mulVec _ y) k
    refine ⟨fun i => K i k, dotProduct_eq _ _ fun x => ?_⟩
    simp only [sum_dotProduct, mulVec_transpose, ← dotProduct_mulVec, hJ, hK]
    rw [← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]
    simp
  refine isDeRham_of_dual (τ' := fun g => (localRep ρ e g)⁻¹ᵀ) tate lifting (fun g => ?_) ?_ ?_
  · unfold localRep
    split_ifs <;> simp
  · obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ_[p] (one_ne_zero (α := PadicAlgCl p))
    refine (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun _ _)).2 fun k => ?_
    obtain ⟨v, hv⟩ := hsum k
    have := Submodule.sum_mem _ (t := .univ) fun i _ => (hmap i).mem_span_invariants (hdR i)
      (let ⟨_, _, _, h⟩ := hweights i; h.mono fun _ h => h.imp fun _ h => h.1) f (v i)
    rw [← map_sum, hv] at this
    convert this using 1
    ext l
    by_cases hl : l = k <;> simp [hl, hf]
  · refine (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun _ _)).2 fun k => ?_
    obtain ⟨v, hv⟩ := hsum k
    convert Submodule.sum_mem _ (t := .univ) fun i _ =>
      (hmap i).mem_span_weights (hweights i) (hh i) (v i) using 1
    ext l
    simp only [Finset.sum_apply, Function.comp_apply]
    rw [← map_sum, ← Finset.sum_apply, hv]
    by_cases hl : l = k <;> simp [hl]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
