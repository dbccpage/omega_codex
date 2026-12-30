import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.FrobeniusPowers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusDensity.ConstantsBound
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusDensity.FiniteLevel

noncomputable section

namespace PadicSections.G.ArtbDengenKey

open HE PadicSections.G.FiniteConstantSubfields PadicSections.G.GeometricGaloisSubgroup IntermediateField
open scoped Pointwise

theorem isClosed_eval {K : Type} [Field K] (x c : Cl K) : IsClosed {σ : GK K | σ x = c} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro τ hτ
  haveI : FiniteDimensional K K⟮x⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  refine ⟨τ • ((K⟮x⟯.fixingSubgroup : Subgroup (GK K)) : Set (GK K)), ?_,
    K⟮x⟯.fixingSubgroup_isOpen.leftCoset τ, ?_⟩
  · intro ρ hρ
    rw [mem_leftCoset_iff, SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hρ
    have h1 := hρ x (IntermediateField.mem_adjoin_simple_self K x)
    have h2 : ρ x = τ x := by
      have h3 : τ ((τ⁻¹ * ρ) x) = τ x := by rw [h1]
      simpa using h3
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hτ ⊢
    rw [h2]
    exact hτ
  · rw [mem_leftCoset_iff, inv_mul_cancel]
    exact K⟮x⟯.fixingSubgroup.one_mem

theorem isClosed_agree {K : Type} [Field K] (S : Set (Cl K)) (f : Cl K → Cl K) :
    IsClosed {σ : GK K | ∀ x ∈ S, σ x = f x} := by
  have : {σ : GK K | ∀ x ∈ S, σ x = f x} = ⋂ x ∈ S, {σ : GK K | σ x = f x} := by
    ext σ
    simp
  rw [this]
  exact isClosed_biInter fun x _ => isClosed_eval x (f x)


variable {ka K : Type} [Field ka] [Fintype ka] [Field K] [Algebra ka K]

theorem exists_b (M : ℕ) (hM : 1 ≤ M) (g : GK K) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ y ∈ km ka K M, g y = y ^ (Fintype.card ka ^ b) := by
  haveI := finite_constantExtension (ka := ka) (K := K) hM
  obtain ⟨j, hj⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow ka (km ka K M)).2
    ((g.restrictScalars ka).restrictNormal (km ka K M))
  simp only at hj
  refine ⟨j.1 + M, by omega, fun y hy => ?_⟩
  have h1 : g y = y ^ (Fintype.card ka ^ j.1) := by
    have h2 := AlgEquiv.restrictNormal_commutes (g.restrictScalars ka) (km ka K M) ⟨y, hy⟩
    rw [← hj, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] at h2
    exact h2.symm
  rw [pow_add, pow_mul, ← h1]
  exact (mem_constantExtension_iff.mp (map_mem_constantExtension₂ g hy)).symm

theorem key (p : ℕ) (hp : p.Prime) [CharP K p] (f : ℕ) (hf : 1 ≤ f) (hq : Fintype.card ka = p ^ f)
    (hfun : ∀ a : K, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka K))
    (E : IntermediateField K (Cl K)) [FiniteDimensional K E] (g : GK K) :
    ∃ e ∈ PositiveFrobeniusOnConstants K p, ∀ x ∈ E, e x = g x := by
  haveI : CompactSpace (GK K) := PadicSections.G.absoluteGaloisCompact_holds K
  have hM : 1 ≤ (Module.finrank K E).factorial := Nat.factorial_pos _
  obtain ⟨b, hb1, hb⟩ := exists_b (ka := ka) _ hM g
  have hbE : ∀ x ∈ E, ∀ m, 1 ≤ m → x ∈ km ka K m → g x = x ^ (Fintype.card ka ^ b) := by
    intro x hx m hm hxm
    have hxk : x ∈ kSet (K := K) p := (kSet_iff p f hf hq x).mpr ⟨m, hm, hxm⟩
    exact hb x (PadicSections.G.CoefficientPowerBound.bound p hp hfun E hxk hx)
  let t : ℕ → Set (GK K) := fun i =>
    {σ | ∀ x ∈ (E : Set (Cl K)), σ x = g x} ∩
      {σ | ∀ y ∈ ((km ka K (i+1).factorial : IntermediateField ka (Cl K)) : Set (Cl K)),
        σ y = y ^ (Fintype.card ka ^ b)}
  have htcl : ∀ i, IsClosed (t i) := fun i =>
    (isClosed_agree _ _).inter (isClosed_agree _ (fun y => y ^ (Fintype.card ka ^ b)))
  have htd : ∀ i, t (i+1) ⊆ t i := by
    rintro i σ ⟨h1, h2⟩
    refine ⟨h1, fun y hy => h2 y ?_⟩
    have hle := km_le_km_mul (ka := ka) (K := K) (i+1).factorial (i+2)
    rw [show (i+1).factorial * (i+2) = (i+1+1).factorial by rw [Nat.factorial_succ (i+1), Nat.mul_comm]] at hle
    exact hle hy
  have htn : ∀ i, (t i).Nonempty := by
    intro i
    obtain ⟨σ, h1, h2⟩ := PadicSections.G.DensityFiniteLevel.finite_level E g b (Nat.factorial_pos (i+1))
      (fun x hx hxm => hbE x hx _ (Nat.factorial_pos _) hxm)
    exact ⟨σ, h1, h2⟩
  obtain ⟨e, he⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn
    (htcl 0).isCompact htcl
  rw [Set.mem_iInter] at he
  refine ⟨e, ⟨f * b, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
    fun x hx => ?_⟩, (he 0).1⟩
  obtain ⟨m, hm, hxm⟩ := (kSet_iff p f hf hq x).mp hx
  have hle := km_le_km_mul (ka := ka) (K := K) m (m-1).factorial
  rw [Nat.mul_factorial_pred (by omega)] at hle
  have := (he (m-1)).2 x (by rw [show m - 1 + 1 = m by omega]; exact hle hxm)
  rw [this, hq, ← pow_mul]

theorem dense_positiveFrobeniusOnConstants (p : ℕ) (hp : p.Prime) [CharP K p] (f : ℕ) (hf : 1 ≤ f)
    (hq : Fintype.card ka = p ^ f)
    (hfun : ∀ a : K, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka K)) :
    Dense (PositiveFrobeniusOnConstants K p) := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨g, hg⟩
  have hV : (fun σ => g * σ) ⁻¹' U ∈ nhds (1 : GK K) := by
    apply (continuous_const_mul g).continuousAt.preimage_mem_nhds
    rw [mul_one]
    exact hU.mem_nhds hg
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff K (Cl K) _).mp hV
  obtain ⟨e, he, hea⟩ := key (ka := ka) p hp f hf hq hfun E g
  refine ⟨e, ?_, he⟩
  have hmem : g⁻¹ * e ∈ E.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    show g.symm (e x) = x
    rw [hea x hx]
    exact g.symm_apply_apply x
  have := hsub hmem
  simpa using this

end PadicSections.G.ArtbDengenKey
