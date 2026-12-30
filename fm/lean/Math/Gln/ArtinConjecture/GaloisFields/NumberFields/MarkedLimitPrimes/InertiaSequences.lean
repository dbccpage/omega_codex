import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.LocalGroups
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.MarkedLimitPrimes
open ArtinSoluble Filter Topology

variable {p : ℕ}

theorem mk_pow_mod {U : Subgroup GQ} [U.Normal] {B : ℕ} (hU : U.index ≠ 0) (hB : U.index ≤ B) (g : GQ) (k : ℕ) :
    ((g ^ k : GQ) : GQ ⧸ U) = ((g : GQ ⧸ U)) ^ (k % B.factorial) := by
  have h1 : ((g : GQ ⧸ U)) ^ B.factorial = 1 := by
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero hU) hB
    rw [hc, pow_mul, ← QuotientGroup.mk_pow, (QuotientGroup.eq_one_iff _).2 (U.pow_index_mem g), one_pow]
  rw [QuotientGroup.mk_pow]
  exact pow_eq_pow_mod k h1

theorem inertia_range {v : ℕ → QPlace} (h : (Place.ofSeq p v).IsMoving) {x : 𝔾 p}
    (hx : x ∈ (Place.ofSeq p v).I) : ∃ t : ℕ → GQ, (∀ m, t m ∈ (v m).I) ∧ ofSeq p t = x := by
  choose τ hτ using fun m => (v m).exists_isTameGen
  have hc := Cheb.tameGen_dense h hτ hx
  let F : Filter ℕ := comap (fun k : ℕ => ofSeq p τ ^ k) (𝓝 x)
  have hF : F.NeBot := by
    refine comap_neBot fun s hs => ?_
    obtain ⟨_, hy, ⟨k, rfl⟩⟩ := mem_closure_iff_nhds.1 hc s hs
    exact ⟨k, hy⟩
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of F
  have hU : (𝒰 : Filter ℕ) ≤ F := Ultrafilter.of_le F
  let t : ℕ → GQ := fun m => (𝒰.map fun k : ℕ => τ m ^ k).lim
  have ht : ∀ m, Tendsto (fun k : ℕ => τ m ^ k) 𝒰 (𝓝 (t m)) := fun m => (𝒰.map fun k : ℕ => τ m ^ k).le_nhds_lim
  refine ⟨t, fun m => (v m).isClosed_I.mem_of_tendsto (ht m) (.of_forall fun k => pow_mem (hτ m).1 k), ?_⟩
  have key : ∀ M : GaloisSeq p, x⁻¹ * ofSeq p t ∈ M.field := by
    intro M
    obtain ⟨B, hB⟩ := M.bdd_index
    set L := B.factorial
    have hL : 0 < L := Nat.factorial_pos B
    have hA : ∀ᶠ k in 𝒰, x⁻¹ * ofSeq p τ ^ k ∈ M.field := by
      exact ((tendsto_comap (f := fun k : ℕ => ofSeq p τ ^ k) (x := 𝓝 x)).mono_left hU).eventually
        ((M.field.isOpen.preimage (continuous_const_mul x⁻¹)).mem_nhds (by simp))
    obtain ⟨r, -, hr⟩ : ∃ r ∈ (Finset.range L : Set ℕ), {k : ℕ | k % L = r} ∈ 𝒰 := by
      refine (Ultrafilter.finite_biUnion_mem_iff (Finset.finite_toSet _)).1 ?_
      refine Filter.univ_mem' fun k => ?_
      simp only [Set.mem_iUnion, Finset.coe_range, Set.mem_Iio, exists_prop]
      exact ⟨_, Nat.mod_lt k hL, rfl⟩
    obtain ⟨k0, hk0, hk0r⟩ := (hA.and hr).exists
    have hm : ∀ m, (τ m ^ k0)⁻¹ * t m ∈ M.U m := by
      intro m
      have hU0 := Cheb.index_ne_zero (M.isOpen m)
      have hopen : ∀ᶠ k in 𝒰, (t m)⁻¹ * τ m ^ k ∈ M.U m :=
        ht m (((M.isOpen m).preimage (continuous_const_mul (t m)⁻¹)).mem_nhds (by simp))
      obtain ⟨k1, hk1, hk1r⟩ := (hopen.and hr).exists
      have e1 : ((t m : GQ) : GQ ⧸ M.U m) = ((τ m ^ k1 : GQ) : GQ ⧸ M.U m) := QuotientGroup.eq.2 hk1
      have e2 : ((τ m ^ k1 : GQ) : GQ ⧸ M.U m) = ((τ m ^ k0 : GQ) : GQ ⧸ M.U m) := by
        rw [mk_pow_mod hU0 (hB m), mk_pow_mod hU0 (hB m) _ k0]
        rw [show k1 % L = r from hk1r, show k0 % L = r from hk0r]
      exact QuotientGroup.eq.1 (e2.symm.trans e1.symm)
    have h2 : ofSeq p ((τ ^ k0)⁻¹ * t) ∈ M.field := (M.ofSeq_mem_field _).2 (.of_forall fun m => by simpa using hm m)
    rw [map_mul, map_inv, map_pow] at h2
    simpa [mul_assoc] using mul_mem hk0 h2
  have := Cheb.eq_one_of_mem key
  rw [mul_eq_one_iff_eq_inv] at this
  exact (inv_injective this).symm

end ArtinGaloisProofs.MarkedLimitPrimes
