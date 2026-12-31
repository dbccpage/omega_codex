import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerUnits.Statement

noncomputable section

namespace PadicSections
namespace G
namespace SUnitKummerRepresentation

open Polynomial

theorem exists_pow_char_eq_algebraMap_of_fixed {p : ℕ} (hp : p.Prime) {K : Type} [Field K] [CharP K p] (y : HE.Cl K)
    (hy : ∀ g : HE.GK K, g y = y) : ∃ n : ℕ, ∃ c : K, y ^ (p ^ n) = algebraMap K (HE.Cl K) c := by
  have : Fact p.Prime := ⟨hp⟩
  let Sc := separableClosure K (HE.Cl K)
  have : CharP Sc p := charP_of_injective_algebraMap (algebraMap K Sc).injective p
  have : ExpChar Sc p := ExpChar.prime hp
  obtain ⟨n, z, hz⟩ := IsPurelyInseparable.pow_mem Sc p y
  have hfix : ∀ σ : Sc ≃ₐ[K] Sc, σ z = z := by
    intro σ
    apply (algebraMap Sc (HE.Cl K)).injective
    rw [← σ.liftNormal_commutes (HE.Cl K) z, hz, map_pow, hy]
  have hmem : z ∈ IntermediateField.fixedField (⊥ : IntermediateField K Sc).fixingSubgroup := by
    intro σ; exact hfix σ
  rw [InfiniteGalois.fixedField_fixingSubgroup] at hmem
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
  refine ⟨n, c, ?_⟩
  rw [← hz, ← hc]
  rfl


theorem hilbert90_finite_galois {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (f : Gal(L/K) → L) (hf0 : ∀ σ, f σ ≠ 0) (hc : ∀ σ τ : Gal(L/K), f (σ * τ) = f σ * σ (f τ)) :
    ∃ β : L, β ≠ 0 ∧ ∀ σ : Gal(L/K), f σ = σ β / β := by
  let fu : Gal(L/K) → Lˣ := fun σ => Units.mk0 (f σ) (hf0 σ)
  have hcoc : groupCohomology.IsMulCocycle₁ fu := by
    intro σ τ
    apply Units.ext
    simp only [fu, Units.val_mul, Units.val_mk0, AlgEquiv.smul_units_def, Units.coe_map,
      MonoidHom.coe_coe]
    rw [hc, mul_comm]
  obtain ⟨β, hβ⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units fu hcoc
  refine ⟨β, β.ne_zero, fun σ => ?_⟩
  have h := congrArg Units.val (hβ σ)
  simp only [fu, Units.val_mk0, AlgEquiv.smul_units_def, Units.val_div_eq_div_val, Units.coe_map,
    MonoidHom.coe_coe] at h
  exact h.symm

theorem hilbert90_continuous_crossed_map {p : ℕ} (hp : p.Prime) {K : Type} [Field K] [CharP K p] (M : ℕ) (hM : 0 < M)
    (k : HE.GK K → HE.Cl K) (hk1 : ∀ g, k g ^ M = 1)
    (hN : ∃ N : Subgroup (HE.GK K), IsOpen (N : Set (HE.GK K)) ∧ ∀ g, ∀ h ∈ N, k (g * h) = k g)
    (hcoc : ∀ g h, k (g * h) = k g * g (k h)) :
    ∃ w : HE.Cl K, w ≠ 0 ∧ ∀ g : HE.GK K, k g = g w / w := by
  obtain ⟨N, hNo, hNk⟩ := hN
  obtain ⟨E, hEf, hEn, hEs⟩ := (krullTopology_mem_nhds_one_iff_of_normal K (HE.Cl K) (N : Set (HE.GK K))).1
    (hNo.mem_nhds N.one_mem)
  let P : K[X] := X ^ M - 1
  have hP0 : P ≠ 0 := X_pow_sub_C_ne_zero hM 1
  let Fm : IntermediateField K (HE.Cl K) := IntermediateField.adjoin K (P.rootSet (HE.Cl K))
  haveI : IsSplittingField K Fm P := IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  haveI : Normal K Fm := Normal.of_isSplittingField P
  haveI : FiniteDimensional K Fm := IsSplittingField.finiteDimensional Fm P
  haveI := hEf
  haveI := hEn
  let L0 : IntermediateField K (HE.Cl K) := E ⊔ Fm
  have hmemL : ∀ g, k g ∈ L0 := by
    intro g
    apply (le_sup_right : Fm ≤ L0)
    apply IntermediateField.subset_adjoin
    rw [mem_rootSet]
    refine ⟨hP0, ?_⟩
    simp [P, hk1 g]
  have hk0 : ∀ g, k g ≠ 0 := by
    intro g h0
    have := hk1 g
    rw [h0, zero_pow hM.ne'] at this
    exact zero_ne_one this
  let rH := AlgEquiv.restrictNormalHom (F := K) (K₁ := HE.Cl K) L0
  have hrc : ∀ (G : HE.GK K) (x : L0), ((rH G x : L0) : HE.Cl K) = G x := by
    intro G x
    exact G.restrictNormal_commutes L0 x
  have hwd : ∀ G G' : HE.GK K, rH G = rH G' → k G = k G' := by
    intro G G' hGG
    have hH : G⁻¹ * G' ∈ N := by
      apply hEs
      rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have hx' : x ∈ L0 := (le_sup_left : E ≤ L0) hx
      have h1 := hrc G ⟨x, hx'⟩
      have h2 := hrc G' ⟨x, hx'⟩
      rw [hGG] at h1
      have h3 : G' x = G x := h2.symm.trans h1
      show G.symm (G' x) = x
      rw [h3]; simp
    have := hNk G _ hH
    rw [mul_inv_cancel_left] at this
    exact this.symm
  let lf : (L0 ≃ₐ[K] L0) → HE.GK K := fun σ => σ.liftNormal (HE.Cl K)
  have hres : ∀ σ, rH (lf σ) = σ := fun σ => σ.restrict_liftNormal (HE.Cl K)
  have hcoc2 : ∀ σ τ : Gal(L0/K), (⟨k (lf (σ * τ)), hmemL _⟩ : L0) =
      ⟨k (lf σ), hmemL _⟩ * σ ⟨k (lf τ), hmemL _⟩ := by
    intro σ τ
    apply Subtype.ext
    have e1 : k (lf (σ * τ)) = k (lf σ * lf τ) := by
      apply hwd
      rw [hres, map_mul, hres, hres]
    have e2 : ((σ ⟨k (lf τ), hmemL _⟩ : L0) : HE.Cl K) = lf σ (k (lf τ)) := by
      have h := hrc (lf σ) ⟨k (lf τ), hmemL _⟩
      rwa [hres] at h
    rw [IntermediateField.coe_mul, e2]
    show k (lf (σ * τ)) = k (lf σ) * lf σ (k (lf τ))
    rw [e1, hcoc]
  obtain ⟨β, hβ0, hβ⟩ := hilbert90_finite_galois (K := K) (L := L0) (fun σ => ⟨k (lf σ), hmemL _⟩)
    (fun σ h => hk0 (lf σ) (congrArg Subtype.val h)) hcoc2
  refine ⟨(β : HE.Cl K), fun h => hβ0 (Subtype.ext h), fun g => ?_⟩
  have hb := congrArg Subtype.val (hβ (rH g))
  have e3 : k g = k (lf (rH g)) := hwd _ _ (by rw [hres])
  rw [e3]
  refine hb.trans ?_
  rw [IntermediateField.coe_div, hrc]

theorem hilbertNinetyRootsOfUnity_holds : HilbertNinetyRootsOfUnity := by
  intro p hp ka' K _ _ _ _ _ hK M hM hpM k hk1 hN hcoc
  have hcK : CharP K p := charP_of_injective_algebraMap (algebraMap ka' K).injective p
  obtain ⟨w, hw0, hw⟩ := hilbert90_continuous_crossed_map hp M hM k hk1 hN hcoc
  have hgw : ∀ g : HE.GK K, g w = k g * w := by
    intro g; rw [hw g]; field_simp
  have hfix : ∀ g : HE.GK K, g (w ^ M) = w ^ M := by
    intro g
    rw [map_pow, hgw, mul_pow, hk1, one_mul]
  obtain ⟨n, c, hc⟩ := exists_pow_char_eq_algebraMap_of_fixed hp (w ^ M) hfix
  have hcop : Nat.Coprime (p ^ n) M := Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp).2 hpM)
  haveI : NeZero M := ⟨hM.ne'⟩
  let u := ZMod.unitOfCoprime (p ^ n) hcop
  let b : ℕ := ((u⁻¹ : (ZMod M)ˣ) : ZMod M).val
  have hb : (p ^ n * b) % M = 1 % M := by
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    simp only [b, ZMod.natCast_val, ZMod.cast_id', id]
    have : ((p : ZMod M) ^ n) = (u : ZMod M) := by simp [u]
    rw [this, Units.mul_inv]
  have hred : ∀ z : HE.Cl K, z ^ M = 1 → z ^ (p ^ n * b) = z := by
    intro z hz
    rw [pow_eq_pow_mod _ hz, hb, ← pow_eq_pow_mod _ hz, pow_one]
  have hc0 : c ≠ 0 := by
    intro h
    have h1 := pow_ne_zero (p ^ n) (pow_ne_zero M hw0)
    rw [hc, h, map_zero] at h1
    exact h1 rfl
  have hwe : w ^ (p ^ n * b) ≠ 0 := pow_ne_zero _ hw0
  refine ⟨c ^ b, pow_ne_zero _ hc0, w ^ (p ^ n * b), ?_, ?_⟩
  · rw [map_pow, ← hc, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    ring
  · intro g
    rw [map_pow, hgw, mul_pow, hred _ (hk1 g), mul_div_cancel_right₀ _ hwe]

end SUnitKummerRepresentation
end G
end PadicSections
