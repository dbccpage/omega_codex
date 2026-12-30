import Mathlib
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
section

open Polynomial

namespace TameTaylorWilesSystems.Tc
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem prim [CharZero K] [Normal K L] (T : Finset L) : ∃ θ : L, IsIntegral K θ ∧
    ∀ t ∈ T, ∃ q : K[X], q.natDegree < (minpoly K θ).natDegree ∧ aeval θ q = t := by
  let K' := IntermediateField.adjoin K (T : Set L)
  have : FiniteDimensional K K' :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K K'
  have hθ : IsIntegral K (α : L) := Algebra.IsIntegral.isIntegral _
  refine ⟨α, hθ, fun t ht => ?_⟩
  have htK : t ∈ K' := IntermediateField.subset_adjoin K _ (by simpa using ht)
  have h1 : (⟨t, htK⟩ : K') ∈ (IntermediateField.adjoin K {α}).toSubalgebra := by
    rw [hα]; trivial
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic α),
    Algebra.adjoin_singleton_eq_range_aeval] at h1
  obtain ⟨p, hp⟩ := h1
  have hp' : aeval (α : L) p = t := by
    have := congrArg (algebraMap K' L) hp
    change algebraMap K' L (aeval α p) = t at this
    rw [← aeval_algebraMap_apply] at this
    exact this
  refine ⟨p %ₘ minpoly K (α : L), natDegree_modByMonic_lt _ (minpoly.monic hθ) (minpoly.ne_one _ _), ?_⟩
  rw [aeval_modByMonic_eq_self_of_root (minpoly.aeval _ _), hp']

theorem conj [Normal K L] {θ β : L} (hθ : IsIntegral K θ) (hβ : aeval β (minpoly K θ) = 0) :
    ∃ τ : L ≃ₐ[K] L, τ β = θ := by
  have : minpoly K θ = minpoly K β :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hθ) hβ (minpoly.monic hθ)
  obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) (E := L)).mp this
  exact ⟨τ, hτ⟩

theorem card_roots [CharZero K] [IsAlgClosed L] {θ : L} (hθ : IsIntegral K θ) :
    Fintype.card ((minpoly K θ).rootSet L) = (minpoly K θ).natDegree :=
  card_rootSet_eq_natDegree (minpoly.irreducible hθ).separable (IsAlgClosed.splits _)
end TameTaylorWilesSystems.Tc
end
section

open Polynomial LocalLiftingRing AutomorphyLiftingStatement CharactersWithLocalConditions IsLocalRing
open scoped TensorProduct

namespace TameTaylorWilesSystems.Tc
variable {l : ℕ} [Fact l.Prime]

theorem mem_integers_iff₃ {E : Cf l} {x : Ql l} : x ∈ OE E ↔ x ∈ E ∧ x ∈ Ol l := by
  simp [OE]

theorem exists_den (E : Cf l) (T : Finset (Ql l)) (hT : ∀ t ∈ T, t ∈ E) :
    ∃ d : OE E, (d : Ql l) ≠ 0 ∧ ∀ t ∈ T, (d : Ql l) * t ∈ OE E := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert t T ht ih =>
    obtain ⟨d, hd0, hd⟩ := ih (fun s hs => hT s (Finset.mem_insert_of_mem hs))
    have htE := hT t (Finset.mem_insert_self _ _)
    obtain ⟨e, he0, he⟩ : ∃ e : OE E, (e : Ql l) ≠ 0 ∧ (e : Ql l) * t ∈ OE E := by
      by_cases h : t ∈ Ol l
      · exact ⟨1, one_ne_zero, by simpa using mem_integers_iff₃.mpr ⟨htE, h⟩⟩
      · have ht0 : t ≠ 0 := fun h0 => h (h0 ▸ zero_mem _)
        refine ⟨⟨t⁻¹, mem_integers_iff₃.mpr ⟨inv_mem htE, ((Ol l).mem_or_inv_mem t).resolve_left h⟩⟩,
          inv_ne_zero ht0, ?_⟩
        simp only [inv_mul_cancel₀ ht0]
        exact one_mem _
    refine ⟨d * e, by push_cast; exact mul_ne_zero hd0 he0, fun s hs => ?_⟩
    rcases Finset.mem_insert.mp hs with rfl | hs
    · have : ((d * e : OE E) : Ql l) * s = d * (e * s) := by push_cast; ring
      rw [this]; exact mul_mem d.2 he
    · have : ((d * e : OE E) : Ql l) * s = e * (d * s) := by push_cast; ring
      rw [this]; exact mul_mem e.2 (hd s hs)

theorem bar_sum {E : Cf l} (R : CompleteNoetherianLocalAlgebra E) (x : PolarisedDeformation.Pt R) (S : Finset (Ql l × R.R)) :
    bar x (S.sum fun i => i.1 ⊗ₜ[OE E] i.2) = S.sum fun i => i.1 * x i.2 := by
  simp [bar, map_sum, Algebra.TensorProduct.lift_tmul]
end TameTaylorWilesSystems.Tc
end
section

open Polynomial LocalLiftingRing AutomorphyLiftingStatement CharactersWithLocalConditions IsLocalRing
open scoped TensorProduct

namespace TameTaylorWilesSystems.Tc
variable {l : ℕ} [Fact l.Prime]

theorem vanishes_on_closure_of_galoisStable (E : Cf l) (R : CompleteNoetherianLocalAlgebra E) (Z : Set (PolarisedDeformation.Pt R))
    (hZ : ∀ x ∈ Z, ∀ τ : Ql l ≃+* Ql l, (∀ e : E, τ e = e) → ∃ x' ∈ Z, ∀ r, x' r = τ (x r))
    (c : Ql l ⊗[OE E] R.R) (hc : ∀ x ∈ Z, bar x c = 0) :
    ∀ x ∈ PolarisedDeformation.V R (PolarisedDeformation.van R Z), bar x c = 0 := by
  classical
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset c
  obtain ⟨θ, hθ, hq⟩ := prim (K := E) (L := Ql l) (S.image Prod.fst)
  choose! q hqd hqa using hq
  let G : PolarisedDeformation.Pt R → (Ql l)[X] := fun x =>
    S.sum fun i => C (x i.2) * (q i.1).map (algebraMap E (Ql l))
  have hfS : ∀ i ∈ S, i.1 ∈ S.image Prod.fst := fun i hi => Finset.mem_image_of_mem _ hi
  have hGθ : ∀ x : PolarisedDeformation.Pt R, (G x).eval θ = bar x (S.sum fun i => i.1 ⊗ₜ[OE E] i.2) := by
    intro x
    rw [bar_sum]
    simp only [G, eval_finset_sum, eval_mul, eval_C, eval_map_algebraMap]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hqa _ (hfS i hi), mul_comm]
  have hpos := minpoly.natDegree_pos hθ
  have hdeg : ∀ x, (G x).natDegree < (minpoly E θ).natDegree := by
    intro x
    have : (G x).natDegree ≤ (minpoly E θ).natDegree - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro i hi
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_map]
      have := hqd _ (hfS i hi); omega
    omega
  have hZG : ∀ x ∈ Z, G x = 0 := by
    intro x hx
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero (G x)
      (f := fun β : (minpoly E θ).rootSet (Ql l) => (β : Ql l)) Subtype.val_injective (fun β => ?_)
      (by rw [card_roots hθ]; exact hdeg x)
    obtain ⟨β, hβ⟩ := β
    have hβ' := (mem_rootSet.mp hβ).2
    obtain ⟨τ, hτ⟩ := conj hθ hβ'
    obtain ⟨x', hx'Z, hx'⟩ := hZ x hx τ.toRingEquiv (fun e => τ.commutes e)
    have h1 := hc x' hx'Z
    rw [bar_sum] at h1
    have h1' : (S.sum fun i => i.1 * τ (x i.2)) = 0 := by
      rw [← h1]; exact Finset.sum_congr rfl fun i _ => by rw [hx']; rfl
    have h2 := congrArg τ.symm h1'
    rw [map_sum, map_zero] at h2
    have hs : τ.symm θ = β := by rw [← hτ, τ.symm_apply_apply]
    simp only [G, eval_finset_sum, eval_mul, eval_C, eval_map_algebraMap]
    rw [← h2]
    refine Finset.sum_congr rfl fun i hi => ?_
    have key : τ.symm i.1 = aeval β (q i.1) := by
      conv_lhs => rw [← hqa _ (hfS i hi)]
      rw [← hs]
      exact (aeval_algHom_apply τ.symm.toAlgHom θ _).symm
    rw [map_mul, τ.symm_apply_apply, key, mul_comm]
  have hcoeff : ∀ (x : PolarisedDeformation.Pt R) m, (G x).coeff m =
      S.sum fun i => x i.2 * algebraMap E (Ql l) ((q i.1).coeff m) := by
    intro x m; simp [G, finset_sum_coeff, coeff_C_mul, coeff_map]
  let T : Finset (Ql l) := (S.image Prod.fst).biUnion fun t =>
    (q t).support.image fun m => algebraMap E (Ql l) ((q t).coeff m)
  obtain ⟨d, hd0, hd⟩ := exists_den E T (by
    intro t ht
    simp only [T, Finset.mem_biUnion, Finset.mem_image] at ht
    obtain ⟨_, _, m, _, rfl⟩ := ht
    exact SetLike.coe_mem _)
  have hmem : ∀ i ∈ S, ∀ m, (d : Ql l) * algebraMap E (Ql l) ((q i.1).coeff m) ∈ OE E := by
    intro i hi m
    by_cases hm : m ∈ (q i.1).support
    · exact hd _ (Finset.mem_biUnion.mpr ⟨i.1, hfS i hi, Finset.mem_image_of_mem _ hm⟩)
    · rw [notMem_support_iff.mp hm, map_zero, mul_zero]; exact zero_mem _
  let cf : Ql l × R.R → ℕ → OE E := fun i m =>
    if h : (d : Ql l) * algebraMap E (Ql l) ((q i.1).coeff m) ∈ OE E then ⟨_, h⟩ else 0
  have hcf : ∀ i ∈ S, ∀ m, (cf i m : Ql l) = d * algebraMap E (Ql l) ((q i.1).coeff m) := by
    intro i hi m; simp only [cf, dif_pos (hmem i hi m)]
  let r : ℕ → R.R := fun m => S.sum fun i => cf i m • i.2
  have hr : ∀ (x : PolarisedDeformation.Pt R) m, x (r m) = d * (G x).coeff m := by
    intro x m
    simp only [r, map_sum, hcoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_smul, Subring.smul_def, smul_eq_mul, hcf i hi m]; ring
  have hvan : ∀ m, r m ∈ PolarisedDeformation.van R Z := by
    intro m
    simp only [PolarisedDeformation.van, Submodule.mem_iInf, RingHom.mem_ker]
    intro x hx
    rw [hr, hZG x hx, coeff_zero, mul_zero]
  intro y hy
  have hGy : G y = 0 := by
    ext m
    have h := hy (hvan m)
    rw [RingHom.mem_ker] at h
    change y (r m) = 0 at h
    rw [hr] at h
    rw [coeff_zero]
    exact (mul_eq_zero.mp h).resolve_left hd0
  rw [← hGθ, hGy, eval_zero]
end TameTaylorWilesSystems.Tc
end
