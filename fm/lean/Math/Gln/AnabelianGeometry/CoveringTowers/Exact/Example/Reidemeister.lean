import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Reidemeister
import Gln.AnabelianGeometry.CoveringTowers.Surface.Lyndon
import Gln.AnabelianGeometry.CoveringTowers.Surface.Relator

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Example

open Function MonoidAlgebra FreeProP Tower.Lefschetz

variable {p g : ℕ} [Fact p.Prime]

section Cocycles

variable {H H' Δ ι : Type} [Group H] [TopologicalSpace H] [Group H'] [TopologicalSpace H'] [Group Δ]
  {φ : H →* Δ}

theorem cocycle_ext {x : ι → H} (hx : TopologicallyGenerates (Set.range x)) {c c' : cocycles p φ}
    (h : ∀ i, c.1 (x i) = c'.1 (x i)) : c = c' := by
  have h₁ (c : cocycles p φ) : c.1 1 = 0 := by simpa [← one_def] using c.2.2 1 1
  let U : Subgroup H :=
    { carrier := {y | c.1 y = c'.1 y}
      one_mem' := by simp [h₁]
      mul_mem' := by simp +contextual [c.2.2, c'.2.2]
      inv_mem' {y} (hy : c.1 y = c'.1 y) := by
        have h : c.1 (y⁻¹ * y) = c'.1 (y⁻¹ * y) := by simp [h₁]
        rwa [c.2.2, c'.2.2, hy, add_left_inj] at h }
  have hU : (U : Set H) = ⋂ δ, {y | (c.1 y).coeff δ = (c'.1 y).coeff δ} :=
    Set.ext fun y => ⟨fun h => Set.mem_iInter.2 fun δ => congr(($h).coeff δ), fun h => by
      change c.1 y = c'.1 y
      ext δ
      exact Set.mem_iInter.1 h δ⟩
  exact Subtype.ext <| funext <| hx.mem (hU ▸ isClosed_iInter fun δ => isClosed_eq (c.2.1 δ) (c'.2.1 δ))
    (Set.range_subset_iff.2 h)

variable (p) (W : OpenNormalSubgroup H)

def toGroupAlgebra : Iwasawa p H →ₐ[ℤ_[p]] (PadicAlgCl p)[H ⧸ W.toSubgroup] :=
  (mapAlgHom _ (Algebra.ofId _ _)).comp (Iwasawa.proj p W)

variable {p}

@[simp]
theorem toGroupAlgebra_of (x : H) : toGroupAlgebra p W (Iwasawa.of p x) = single (x : H ⧸ W.toSubgroup) 1 := by
  simp [toGroupAlgebra]

theorem coeff_toGroupAlgebra (a : Iwasawa p H) (δ : H ⧸ W.toSubgroup) :
    (toGroupAlgebra p W a).coeff δ = algebraMap _ _ ((Iwasawa.proj p W a).coeff δ) := by
  simp [toGroupAlgebra]

theorem augmentation_toGroupAlgebra (a : Iwasawa p H) :
    augmentation (toGroupAlgebra p W a) = algebraMap _ _ (Iwasawa.augmentation p H a) := by
  rw [← Iwasawa.eval_trivial (by simp), Iwasawa.eval_eq_apply_proj (N := W) _ _
    ((augmentation.restrictScalars ℤ_[p]).comp (mapAlgHom _ (Algebra.ofId _ _))) (by simp)]
  rfl

variable [Fintype ι] [DecidableEq ι] (θ : FreeProP p ι →ₜ* H)

def foxCocycle (v : ι → (PadicAlgCl p)[H ⧸ W.toSubgroup]) :
    cocycles p ((QuotientGroup.mk' W.toSubgroup).comp θ.toMonoidHom) := by
  refine ⟨fun u => ∑ i, toGroupAlgebra p W (fox θ u i) * v i, fun δ => ?_, fun u u' => ?_⟩
  · simp only [coeff_sum, Finsupp.finsetSum_apply, coeff_mul_apply_right, coeff_toGroupAlgebra]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun y _ =>
      (((continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val).comp
        ((Iwasawa.continuous_coeff W _).comp ((continuous_apply i).comp (continuous_fox θ)))).mul
          continuous_const
  · simp [fox_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem foxCocycle_apply (v : ι → (PadicAlgCl p)[H ⧸ W.toSubgroup]) (u : FreeProP p ι) :
    (foxCocycle W θ v).1 u = ∑ i, toGroupAlgebra p W (fox θ u i) * v i := rfl

@[simp]
theorem foxCocycle_gen (v : ι → (PadicAlgCl p)[H ⧸ W.toSubgroup]) (i : ι) :
    (foxCocycle W θ v).1 (gen p i) = v i := by
  simp [foxCocycle_apply, Pi.single_apply]

theorem cocycle_apply_eq_sum {ψ : H' →* H ⧸ W.toSubgroup} (c : cocycles p ψ) (f : FreeProP p ι →ₜ* H')
    (hf : ∀ u, ψ (f u) = θ u) (u : FreeProP p ι) :
    c.1 (f u) = ∑ i, toGroupAlgebra p W (fox θ u i) * c.1 (f (gen p i)) :=
  congr($(cocycle_ext (topologicallyGenerates p ι) (c' := foxCocycle W θ fun i => c.1 (f (gen p i)))
    (c := ⟨fun u => c.1 (f u), fun δ => (c.2.1 δ).comp f.continuous, by simp [c.2.2, hf]⟩) (by simp)).1 u)

end Cocycles

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [TotallyDisconnectedSpace E]
  {P N : Subgroup E} [CompactSpace P] {θ : FreeProP p (Fin g ⊕ Fin g) →ₜ* P} (hθ : Surjective θ)
  (hker : θ.toMonoidHom.ker = consequences (relator p g)) (W : OpenNormalSubgroup P)
include hθ hker

theorem isFoxRow : IsFoxRow (QuotientGroup.mk' W.toSubgroup) (fun i => θ (gen p i))
    fun i => toGroupAlgebra p W (fox θ (relator p g) i) := by
  have hr : θ (relator p g) = 1 := hker.ge (mem_consequences _)
  refine ⟨fun c c' h => cocycle_ext ((topologicallyGenerates p _).range_comp θ hθ) (congrFun h),
    fun v => ⟨fun hv => ?_, ?_⟩, fun m => ⟨fun hm => ?_, ?_⟩⟩
  · let c := foxCocycle W θ v
    have hc : FactorsThrough c.1 θ := fun u u' h => by
      obtain ⟨a, ha⟩ := (exists_fox_eq_smul_iff hθ hr (u⁻¹ * u')).2
        (Subgroup.mem_sup_left (hker.le (by simp [h])))
      rw [← mul_inv_cancel_left u u', c.2.2, foxCocycle_apply W θ v (u⁻¹ * u'), ha]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, hv, mul_zero, add_zero]
    refine ⟨⟨extend θ c.1 0, fun δ => ?_, hθ.forall₂.2 fun u u' => ?_⟩, funext fun i => ?_⟩
    · simpa only [(Tower.Profinite.isQuotientMap_of_surjective θ hθ).continuous_iff, comp_def,
        hc.extend_apply] using c.2.1 δ
    · simp only [← map_mul, hc.extend_apply]
      exact c.2.2 u u'
    · exact (hc.extend_apply ..).trans (foxCocycle_gen ..)
  · rintro ⟨c, rfl⟩
    rw [← cocycle_apply_eq_sum W θ c θ fun _ => rfl, hr, ← map_one θ, cocycle_apply_eq_sum W θ c θ fun _ => rfl]
    simp
  · suffices ∃ v : _ → _, ∑ i, toGroupAlgebra p W (fox θ (relator p g) i) * v i = m - augmentation m • 1 by
      rwa [hm, zero_smul, sub_zero] at this
    clear hm
    induction m using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add m m' h h' =>
      obtain ⟨⟨v, hv⟩, v', hv'⟩ := And.intro h h'
      exact ⟨v + v', by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hv, hv', map_add]; module⟩
    | single δ a =>
      obtain ⟨b, hb⟩ := exists_sum_fox_relator_mul hθ (Iwasawa.of_sub_one_mem δ.out)
      refine ⟨fun i => a • toGroupAlgebra p W (b i), ?_⟩
      simp only [mul_smul_comm, ← Finset.smul_sum, ← map_mul, ← map_sum, hb]
      simp [smul_sub]
  · rintro ⟨v, rfl⟩
    simp [augmentation_toGroupAlgebra, Iwasawa.mem_augmentationIdeal.1 (fox_relator_mem θ _)]

theorem homologyTrace_eq_coeff [P.Normal] [N.Normal] (hN : IsOpenIn N P) (hW : W.toSubgroup = N.subgroupOf P)
    (hN' : derived P 1 ≤ N) {e : E} {α : FreeProP p (Fin g ⊕ Fin g) →ₜ* FreeProP p (Fin g ⊕ Fin g)}
    (he : ∀ u, MulAut.conjNormal e (θ u) = θ (α u)) (hr : α (relator p g) = relator p g)
    (hα : ∀ u, (θ (α u / u) : E) ∈ N) (z : P) :
    homologyTrace p N (z * e) = 2 + N.relIndex P *
      algebraMap ℤ_[p] _ ((Iwasawa.proj p W ((Fox.jacobian θ α).trace - 2)).coeff (z : P ⧸ W.toSubgroup)⁻¹) := by
  have := Fintype.ofFinite (P ⧸ W.toSubgroup)
  replace hα (u) : (θ (α u) : P ⧸ W.toSubgroup) = θ u :=
    QuotientGroup.eq_iff_div_mem.2 (hW.ge (map_div θ .. ▸ hα u))
  have hc (x y : P ⧸ W.toSubgroup) : x * y * x⁻¹ = y := by
    obtain ⟨⟨x⟩, ⟨y⟩⟩ := x, y
    exact mul_inv_eq_one.1 ((QuotientGroup.eq_one_iff (x * y * x⁻¹ * y⁻¹)).2
      (hW.ge (hN' (commutator_mem_derived x.2 y.2))))
  have h := lefschetz_formula (N := N) ⟨hN, QuotientGroup.mk'_surjective _, fun x =>
      (QuotientGroup.eq_one_iff x).trans (SetLike.ext_iff.1 hW x)⟩ (isFoxRow hθ hker W) e (.refl _)
    (hθ.forall.2 fun u => by rw [he]; exact hα u) ((Fox.jacobian θ α).map (toGroupAlgebra p W))
    (fun c i => by rw [he]; exact cocycle_apply_eq_sum W θ c θ (fun _ => rfl) _) 1
    (fun j => by simpa [-Fintype.sum_sum_type, foxCocycle_apply, Pi.single_apply, hr, Fox.jacobian] using
      (cocycle_apply_eq_sum W θ (foxCocycle W θ (Pi.single j 1)) α hα (relator p g)).symm) z
  have ht : 1 - ((Fox.jacobian θ α).map (toGroupAlgebra p W)).trace + 1 =
      -toGroupAlgebra p W ((Fox.jacobian θ α).trace - 2) := by
    rw [← one_add_one_eq_two, map_sub, map_add, map_one, AddMonoidHom.map_trace]
    abel
  have hn : N.relIndex P = Fintype.card (P ⧸ W.toSubgroup) := by
    rw [Subgroup.relIndex, ← hW, Subgroup.index, Nat.card_eq_fintype_card]
  simp only [ht, MulEquiv.refl_apply, hc, Finset.sum_const, Finset.card_univ, ← hn, map_one, nsmul_eq_mul,
    coeff_neg, Finsupp.neg_apply, coeff_toGroupAlgebra, QuotientGroup.mk'_apply] at h
  linear_combination -h

end MainClauses.AnabelianReciprocity.Tower.Exact.Example
