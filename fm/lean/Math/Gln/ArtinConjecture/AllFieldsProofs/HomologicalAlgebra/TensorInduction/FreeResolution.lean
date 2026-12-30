import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.TensorInduction.Statement
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.TensorInduction.GradedPieces
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.TensorInduction.ContractingHomotopy

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.TensorInducedFreeResolution

open Finsupp

variable {Δ : Type} [Group Δ] {X : ℕ → Type} (ρ : ∀ i : ℕ, Δ →* Equiv.Perm (X i))

def sig (δ : Δ) : Equiv.Perm (Σ i, X i) := Equiv.sigmaCongrRight fun i => ρ i δ

theorem mapDomain_sigma_inclusion (δ : Δ) (i : ℕ) (c : X i →₀ ℤ) :
    mapDomain (sig ρ δ) (jn X i c) = jn X i (mapDomain (ρ i δ) c) := by
  simp only [jn, Finsupp.lmapDomain_apply, ← mapDomain_comp]
  rfl

theorem totalDifferential_mapDomain_sigma {d : ∀ i : ℕ, (X (i + 1) →₀ ℤ) →ₗ[ℤ] (X i →₀ ℤ)}
    (hd : ∀ (i : ℕ) (δ : Δ) (c : X (i + 1) →₀ ℤ),
      d i (mapDomain (ρ (i + 1) δ) c) = mapDomain (ρ i δ) (d i c))
    (δ : Δ) (c : (Σ i, X i) →₀ ℤ) :
    sumDifferential d (mapDomain (sig ρ δ) c) = mapDomain (sig ρ δ) (sumDifferential d c) := by
  have h : sumDifferential d ∘ₗ lmapDomain ℤ ℤ (sig ρ δ) = lmapDomain ℤ ℤ (sig ρ δ) ∘ₗ sumDifferential d :=
    finsupp_linearMap_ext_single_one fun y => by
      obtain ⟨i, x⟩ := y
      rw [← degreeInclusion_single]
      simp only [LinearMap.comp_apply, lmapDomain_apply, mapDomain_sigma_inclusion]
      rcases i with _ | i
      · simp only [gluedDifferential_degree_zero, mapDomain_zero]
      · simp only [gluedDifferential_inclusion_succ, mapDomain_sigma_inclusion, hd]
  exact LinearMap.congr_fun h c

theorem totalAugmentation_mapDomain_sigma {ε : (X 0 →₀ ℤ) →ₗ[ℤ] ℤ}
    (he : ∀ (δ : Δ) (c : X 0 →₀ ℤ), ε (mapDomain (ρ 0 δ) c) = ε c)
    (δ : Δ) (c : (Σ i, X i) →₀ ℤ) : eY ε (mapDomain (sig ρ δ) c) = eY ε c := by
  have h : eY ε ∘ₗ lmapDomain ℤ ℤ (sig ρ δ) = eY ε :=
    finsupp_linearMap_ext_single_one fun y => by
      obtain ⟨i, x⟩ := y
      rw [← degreeInclusion_single]
      simp only [LinearMap.comp_apply, lmapDomain_apply, mapDomain_sigma_inclusion]
      rcases i with _ | i
      · simp only [gluedAugmentation_degree_zero, he]
      · simp only [gluedAugmentation_inclusion_succ]
  exact LinearMap.congr_fun h c

theorem main {Γ : Type} [Group Γ] (S : Subgroup Γ) [S.FiniteIndex] (D : ℕ)
    (hres : ArtinAllFieldsProofs.Dim.HasStabResolution S D (fun H => H = ⊥)) :
    ArtinAllFieldsProofs.Dim.HasSignedResolution Γ (D * S.index) (fun H => Finite H) := by
  obtain ⟨X, ρ, hfree, hlen, d, ε, hd, he, hsur, h0, h1⟩ := hres
  obtain ⟨u, hu⟩ := hsur 1
  obtain ⟨s, hs0, hs⟩ := exists_contraction hu h0 h1
  have hdd : ∀ i c, d i (d (i + 1) c) = 0 := fun i c => by
    rw [← LinearMap.mem_ker, ← h1 i]
    exact ⟨c, rfl⟩
  have hed : ∀ c, ε (d 0 c) = 0 := fun c => by
    rw [← LinearMap.mem_ker, ← h0]
    exact ⟨c, rfl⟩
  let C : Cx (Σ i, X i) := glue d ε u s hdd hed hu hs0 hs
  have : Finite (Γ ⧸ S) := Subgroup.finite_quotient_of_finiteIndex
  let e : (Γ ⧸ S) ≃ Fin S.index := Finite.equivFinOfCardEq rfl
  let r : Fin S.index → Γ := fun q => (e.symm q).out
  have hr : ∀ q, (QuotientGroup.mk (r q) : Γ ⧸ S) = e.symm q := fun q =>
    QuotientGroup.out_eq' (e.symm q)
  let p : Γ →* Equiv.Perm (Fin S.index) :=
    { toFun := fun g => (e.symm.trans (MulAction.toPerm g)).trans e
      map_one' := Equiv.ext fun q => by simp
      map_mul' := fun g g' => Equiv.ext fun q => by simp [mul_smul] }
  have hp : ∀ g q, e.symm (p g q) = g • e.symm q := fun g q => by simp [p]
  have hmem : ∀ g q, (r (p g q))⁻¹ * g * r q ∈ S := fun g q => by
    rw [mul_assoc, ← QuotientGroup.eq, hr, hp, ← hr q]
    rfl
  let c : Γ → Fin S.index → S := fun g q => ⟨_, hmem g q⟩
  have cmul : ∀ g g' q, c (g * g') q = c g (p g' q) * c g' q := fun g g' q => by
    apply Subtype.ext
    change (r (p (g * g') q))⁻¹ * (g * g') * r q =
      (r (p g (p g' q)))⁻¹ * g * r (p g' q) * ((r (p g' q))⁻¹ * g' * r q)
    rw [map_mul, Equiv.Perm.mul_apply]
    group
  have cone : ∀ q, c 1 q = 1 := fun q => by
    apply Subtype.ext
    change (r (p 1 q))⁻¹ * 1 * r q = 1
    rw [map_one, Equiv.Perm.one_apply]
    group
  let T : Mono C Γ S.index :=
    { p := p
      a := fun g q => sig ρ (c g q)
      a_mul := fun g g' q y => by
        obtain ⟨i, x⟩ := y
        simp [sig, cmul]
      a_one := fun q y => by
        obtain ⟨i, x⟩ := y
        simp [sig, cone]
      a_deg := fun g q y => rfl
      a_d := fun g q => totalDifferential_mapDomain_sigma ρ hd _
      a_e := fun g q => totalAugmentation_mapDomain_sigma ρ he _ }
  refine signed_of_mono T (fun f => ?_) (fun f => ?_)
  · calc totalDegree₂ C f ≤ ∑ _q : Fin S.index, D := Finset.sum_le_sum fun q _ => by
          change (f q).1 ≤ D
          by_contra hc
          exact (hlen _ (not_le.1 hc)).false (f q).2
      _ = D * S.index := by simp [mul_comm]
  · refine Set.Finite.of_finite_image (f := fun g => p g) (Set.toFinite _) ?_
    intro g1 hg1 g2 hg2 hpg
    have hg : tw T (g1⁻¹ * g2) f = f := by
      have a1 : tw T g1 f = f := hg1
      have a2 : tw T g2 f = f := hg2
      rw [tw_mul, a2]
      conv_lhs => rw [← a1, ← tw_mul, inv_mul_cancel, tw_one]
    have hp1 : p (g1⁻¹ * g2) = 1 := by
      rw [map_mul, map_inv, show p g1 = p g2 from hpg, inv_mul_cancel]
    have q : Fin S.index := ⟨0, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
    have hq : sig ρ (c (g1⁻¹ * g2) q) (f q) = f q := by
      have hT : T.p (g1⁻¹ * g2) = 1 := hp1
      have h2 := tw_apply T (g1⁻¹ * g2) f q
      rw [hT, Equiv.Perm.one_apply, hg] at h2
      exact h2.symm
    have hst : c (g1⁻¹ * g2) q ∈ ArtinAllFieldsProofs.Dim.stabOf (ρ (f q).1) (f q).2 := by
      change ρ (f q).1 (c (g1⁻¹ * g2) q) (f q).2 = (f q).2
      exact eq_of_heq (Sigma.mk.inj_iff.1 hq).2
    rw [hfree, Subgroup.mem_bot] at hst
    have h3 : (r (p (g1⁻¹ * g2) q))⁻¹ * (g1⁻¹ * g2) * r q = 1 := congrArg Subtype.val hst
    rw [hp1, Equiv.Perm.one_apply] at h3
    have h4 : r q * ((r q)⁻¹ * (g1⁻¹ * g2) * r q) * (r q)⁻¹ = 1 := by simp [h3]
    refine inv_mul_eq_one.1 ?_
    rw [← h4]
    group

end ArtinAllFieldsLemmas.TensorInducedFreeResolution

theorem ArtinAllFieldsProofs.Dim.signedInd_holds : ArtinAllFieldsProofs.Dim.SignedInd := by
  unfold ArtinAllFieldsProofs.Dim.SignedInd
  intro Γ _ S _ D h
  exact ArtinAllFieldsLemmas.TensorInducedFreeResolution.main S D h
