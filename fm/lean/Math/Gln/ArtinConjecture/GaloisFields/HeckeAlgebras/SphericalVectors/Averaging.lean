import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeOperators
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SphericalMultiplicityOne₂
open UnitarySimilitudeShimura

variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : Γ →* Module.End ℂ V}

def cnt (U : Subgroup K) [Fintype (K ⧸ U)] (g γ : Γ) : ℤ :=
  ((Finset.univ.filter fun r : K ⧸ U => ((((r.out : K) : Γ) * g : Γ) : Γ ⧸ K) = (γ : Γ ⧸ K)).card : ℤ)

theorem mk_mul (b x : Γ) : (((b * x : Γ)) : Γ ⧸ K) = b • (x : Γ ⧸ K) := rfl

theorem key1 {U : Subgroup K} {g : Γ} (hU : ∀ u : K, u ∈ U → g⁻¹ * (u : Γ) * g ∈ K) (k : K) (r : K ⧸ U) :
    (((((k • r).out : K) : Γ) * g : Γ) : Γ ⧸ K) = (k : Γ) • (((((r.out : K) : Γ) * g : Γ)) : Γ ⧸ K) := by
  have e : k • r = ((k * r.out : K) : K ⧸ U) := by
    conv_lhs => rw [← QuotientGroup.out_eq' r]
    rfl
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U (k * r.out)
  rw [e, hu, ← mk_mul, QuotientGroup.eq]
  have h := inv_mem (hU u u.2)
  have : (((k * r.out * u : K) : Γ) * g)⁻¹ * ((k : Γ) * (((r.out : K) : Γ) * g)) = (g⁻¹ * (u : Γ) * g)⁻¹ := by
    push_cast; group
  rw [this]; exact h

theorem cosetCount_isHeckeFunction {U : Subgroup K} [Fintype (K ⧸ U)] {g : Γ} (hU : ∀ u : K, u ∈ U → g⁻¹ * (u : Γ) * g ∈ K) :
    HFn K (cnt U g) := by
  refine ⟨fun a ha γ => ⟨?_, ?_⟩, ?_⟩
  · let k : K := ⟨a, ha⟩
    unfold cnt
    congr 1
    refine Finset.card_bij' (fun r _ => k⁻¹ • r) (fun r _ => k • r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [key1 hU, hr, ← mk_mul]
      congr 1
      simp [k]
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [key1 hU, hr, ← mk_mul]
    · intro r _; exact smul_inv_smul k r
    · intro r _; exact inv_smul_smul k r
  · unfold cnt
    rw [QuotientGroup.mk_mul_of_mem γ ha]
  · refine (Set.finite_range fun r : K ⧸ U => (((((r.out : K) : Γ) * g : Γ)) : Γ ⧸ K)).subset ?_
    intro δ hδ
    have hδ' : (Finset.univ.filter fun r : K ⧸ U =>
        ((((r.out : K) : Γ) * g : Γ) : Γ ⧸ K) = ((δ.out : Γ) : Γ ⧸ K)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro h; exact hδ (by unfold cnt; rw [h]; simp)
    obtain ⟨r, hr⟩ := hδ'
    rw [Finset.mem_filter, QuotientGroup.out_eq'] at hr
    exact ⟨r, hr.2⟩

theorem hk_cnt_eq_sum {U : Subgroup K} [Fintype (K ⧸ U)] {g : Γ} {y : V} (hy : y ∈ subgroupFixedVectors K ρ) :
    hk K ρ (cnt U g) y = ∑ r : K ⧸ U, ρ (((r.out : K) : Γ) * g) y := by
  set f : K ⧸ U → Γ ⧸ K := fun r => (((((r.out : K) : Γ) * g : Γ)) : Γ ⧸ K) with hf
  have hS : ∀ δ ∉ Finset.univ.image f, cnt U g δ.out = 0 := by
    intro δ hδ
    simp only [cnt, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
      true_implies, QuotientGroup.out_eq']
    intro r hr
    exact hδ (Finset.mem_image.2 ⟨r, Finset.mem_univ _, hr⟩)
  rw [Hk.hk_apply_eq_sum_of_support_subset _ _ hS]
  have e : ∀ r : K ⧸ U, ρ (((r.out : K) : Γ) * g) y = ρ (f r).out y := by
    intro r
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul K (((r.out : K) : Γ) * g)
    rw [hf]; simp only
    rw [ha, Hk.fix_mul hy _ a.2]
  rw [Finset.sum_congr rfl fun r _ => e r]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image f) (g := f)
    (fun r _ => Finset.mem_image_of_mem f (Finset.mem_univ r))]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.1 hr).2], Finset.sum_const]
  simp only [cnt, QuotientGroup.out_eq', natCast_zsmul, hf]

theorem gen (hfin : ∀ g : Γ, (MulAction.orbit K (g : Γ ⧸ K)).Finite) {y z : V}
    (hy : y ∈ subgroupFixedVectors K ρ) (hz : z ∈ subgroupFixedVectors K ρ) (hs : z ∈ Submodule.span ℂ (Set.range fun g => ρ g y)) :
    z ∈ Submodule.span ℂ {u | ∃ φ, HFn K φ ∧ u = hk K ρ φ y} := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hs
  let U : Subgroup K := ⨅ g ∈ c.support, MulAction.stabilizer K (g : Γ ⧸ K)
  have fi : U.FiniteIndex := Subgroup.finiteIndex_iInf' _ fun g _ => ⟨by
    rw [MulAction.index_stabilizer]
    exact (Set.ncard_pos (hfin g)).2 ⟨_, MulAction.mem_orbit_self _⟩ |>.ne'⟩
  have : Finite (K ⧸ U) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (K ⧸ U) := Fintype.ofFinite _
  have hU : ∀ g ∈ c.support, ∀ u : K, u ∈ U → g⁻¹ * (u : Γ) * g ∈ K := by
    intro g hg u hu
    have h1 : u ∈ MulAction.stabilizer K (g : Γ ⧸ K) := (iInf₂_le g hg : U ≤ _) hu
    have h2 : ((((u : Γ) * g : Γ)) : Γ ⧸ K) = (g : Γ ⧸ K) := h1
    have := QuotientGroup.eq.1 h2
    have h3 := inv_mem this
    simpa [mul_assoc] using h3
  set z := c.sum fun g a => a • ρ g y with hzdef
  have e1 : (Fintype.card (K ⧸ U) : ℂ) • z = ∑ r : K ⧸ U, ρ ((r.out : K) : Γ) z := by
    rw [Finset.sum_congr rfl fun r _ => Hk.mem_subgroupFixedVectors₂.1 hz _ (r.out).2, Finset.sum_const, Finset.card_univ,
      Nat.cast_smul_eq_nsmul]
  have e2 : ∑ r : K ⧸ U, ρ ((r.out : K) : Γ) z = ∑ g ∈ c.support, c g • hk K ρ (cnt U g) y := by
    rw [hzdef, Finsupp.sum]
    simp only [map_sum, map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hk_cnt_eq_sum hy, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, Module.End.mul_apply]
  have m : (Fintype.card (K ⧸ U) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have ez : z = (Fintype.card (K ⧸ U) : ℂ)⁻¹ • ∑ g ∈ c.support, c g • hk K ρ (cnt U g) y := by
    rw [← e2, ← e1, smul_smul, inv_mul_cancel₀ m, one_smul]
  rw [ez]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span ⟨cnt U g, cosetCount_isHeckeFunction (hU g hg), rfl⟩

end ArtinGaloisProofs.SphericalMultiplicityOne₂
