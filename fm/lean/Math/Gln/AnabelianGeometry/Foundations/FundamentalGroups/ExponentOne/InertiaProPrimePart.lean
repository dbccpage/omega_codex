import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.RamifiedCharacters
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.ProLPart

noncomputable section

namespace PadicSections
namespace G

variable {K' : Type} [Field K']

def inertiaSubgroupAtValuationSubring (s : ValuationSubring (HE.Cl K')) : Subgroup (HE.GK K') where
  carrier := {g | HE.InertAt g s}
  one_mem' := ⟨fun a => Iff.rfl, fun a _ => by
    show s.valuation ((1 : HE.GK K') a - a) < 1
    rw [AlgEquiv.one_apply, sub_self, map_zero]; exact zero_lt_one⟩
  mul_mem' := by
    intro g h hg hh
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · show g (h a) ∈ s ↔ a ∈ s
      rw [hg.1 (h a), hh.1 a]
    · show s.valuation (g (h a) - a) < 1
      have e : g (h a) - a = (g (h a) - h a) + (h a - a) := by ring
      rw [e]
      exact Valuation.map_add_lt _ (hg.2 (h a) ((hh.1 a).mpr ha)) (hh.2 a ha)
  inv_mem' := by
    intro g hg
    have hgg : ∀ a, g (g⁻¹ a) = a := fun a => by
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · have := hg.1 (g⁻¹ a); rw [hgg] at this; exact this.symm
    · have hb : g⁻¹ a ∈ s := by have := hg.1 (g⁻¹ a); rw [hgg] at this; exact this.mp ha
      have := hg.2 (g⁻¹ a) hb
      rw [hgg] at this
      show s.valuation (g⁻¹ a - a) < 1
      rw [← neg_sub, Valuation.map_neg]; exact this

def geometricGaloisSubgroup₂ (p : ℕ) : Subgroup (HE.GK K') where
  carrier := {g | IsTrivialOnConstants p g}
  one_mem' := fun c _ => AlgEquiv.one_apply c
  mul_mem' := by
    intro g h hg hh c hc
    show g (h c) = c
    rw [hh c hc, hg c hc]
  inv_mem' := by
    intro g hg c hc
    apply g.injective
    show g (g⁻¹ c) = g c
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hg c hc]

theorem isOpen_stabilizer_of_isAlgebraic₂ {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (y : L) : IsOpen (MulAction.stabilizer (L ≃ₐ[K] L) y : Set (L ≃ₐ[K] L)) := by
  haveI : FiniteDimensional K (IntermediateField.adjoin K {y}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have hle : (IntermediateField.adjoin K {y}).fixingSubgroup ≤ MulAction.stabilizer (L ≃ₐ[K] L) y := by
    intro σ hσ
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ y
      (IntermediateField.mem_adjoin_simple_self K y)
  exact Subgroup.isOpen_mono hle (IntermediateField.fixingSubgroup_isOpen _)

theorem isOpen_preimage_eval (a : HE.Cl K') (T : Set (HE.Cl K')) :
    IsOpen ((fun g : HE.GK K' => g a) ⁻¹' T) := by
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(fun h => g⁻¹ * h) ⁻¹' (MulAction.stabilizer (HE.GK K') a : Set (HE.GK K')), ?_, ?_, ?_⟩
  · intro h hh
    have hh' : g⁻¹ (h a) = a := hh
    have : h a = g a := by
      apply (g⁻¹).injective
      rw [hh', ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    show h a ∈ T
    rw [this]; exact hg
  · exact (isOpen_stabilizer_of_isAlgebraic₂ a).preimage (continuous_const.mul continuous_id)
  · show (g⁻¹ * g) • a = a
    rw [inv_mul_cancel, one_smul]

theorem isClosed_preimage_eval (a : HE.Cl K') (T : Set (HE.Cl K')) :
    IsClosed ((fun g : HE.GK K' => g a) ⁻¹' T) := by
  rw [← isOpen_compl_iff, ← Set.preimage_compl]
  exact isOpen_preimage_eval a Tᶜ

theorem proPrimePartMovesRoot_holds : ProPrimePartMovesRoot := by
  intro p _ K' _ th hcont hgeo r hr hrp u hu0 hfix s ta hs hta hgta hmv
  have : Fact r.Prime := ⟨hr⟩
  set C : Set (HE.GK K') :=
    (⋂ a : HE.Cl K', (fun g : HE.GK K' => g a) ⁻¹'
        {b | (b ∈ s ↔ a ∈ s) ∧ (a ∈ s → s.valuation (b - a) < 1)}) ∩
      ⋂ c : HE.Cl K', (fun g : HE.GK K' => g c) ⁻¹' {b | c ∈ HE.kSet (K := K') p → b = c} with hCdef
  have hC : IsClosed C :=
    IsClosed.inter (isClosed_iInter fun a => isClosed_preimage_eval a _)
      (isClosed_iInter fun c => isClosed_preimage_eval c _)
  have hsub : (Subgroup.zpowers ta : Set (HE.GK K')) ⊆ C := by
    intro x hx
    have hxi : x ∈ inertiaSubgroupAtValuationSubring s :=
      (Subgroup.zpowers_le.mpr (show ta ∈ inertiaSubgroupAtValuationSubring s from hta)) hx
    have hxg : x ∈ geometricGaloisSubgroup₂ (K' := K') p :=
      (Subgroup.zpowers_le.mpr (show ta ∈ geometricGaloisSubgroup₂ (K' := K') p from hgta)) hx
    refine ⟨Set.mem_iInter.mpr fun a => ⟨hxi.1 a, hxi.2 a⟩, Set.mem_iInter.mpr fun c hc => hxg c hc⟩
  set N : Subgroup (HE.GK K') := (MulAction.stabilizer (HE.GK (RatFunc (ZMod p))) u).comap th with hNdef
  have hN : IsOpen (N : Set (HE.GK K')) := hcont.isOpen_preimage _ (isOpen_stabilizer_of_isAlgebraic₂ u)
  obtain ⟨z, hzcl, hzpro, k, hk, hkN⟩ := proLPartModOpenSubgroup_holds K' r hr ta N hN
  have hzC : z ∈ C := closure_minimal hsub hC hzcl
  have hzi : HE.InertAt z s :=
    ⟨fun a => (Set.mem_iInter.mp hzC.1 a).1, fun a ha => (Set.mem_iInter.mp hzC.1 a).2 ha⟩
  have hzg : IsTrivialOnConstants p z := fun c hc => (Set.mem_iInter.mp hzC.2 c) hc
  refine ⟨z, hzpro, hzi, hzg, ?_⟩
  have htu : th ta u = (th ta u / u) * u := by field_simp
  set ζ := th ta u / u with hζ
  have hζr : ζ ^ r = 1 := by rw [hζ, div_pow, ← map_pow, hfix ta hgta, div_self (pow_ne_zero _ hu0)]
  have hζ1 : ζ ≠ 1 := by
    intro h; apply hmv; rw [hζ, div_eq_one_iff_eq hu0] at h; exact h
  have hfζ : th ta ζ = ζ :=
    hgeo ta hgta ζ ⟨r - 1, by have := hr.two_le; omega, pow_pow_sub_one_eq_self_of_pow_prime_eq_one p r hr hrp ζ hζr⟩
  have hpow : ∀ j : ℕ, th (ta ^ j) u = ζ ^ j * u := by
    intro j
    induction j with
    | zero => rw [pow_zero, map_one, AlgEquiv.one_apply, pow_zero, one_mul]
    | succ j ih =>
      rw [pow_succ', map_mul, AlgEquiv.mul_apply, ih, map_mul, map_pow, hfζ, htu, pow_succ]
      ring
  have hkN' : th ((ta ^ k)⁻¹ * z) u = u := hkN
  have hzu : th z u = ζ ^ k * u := by
    have e : z = ta ^ k * ((ta ^ k)⁻¹ * z) := (mul_inv_cancel_left _ _).symm
    rw [e, map_mul, AlgEquiv.mul_apply, hkN', hpow]
  intro hzu'
  rw [hzu'] at hzu
  have hk1 : ζ ^ k = 1 := by
    have : ζ ^ k * u = 1 * u := by rw [← hzu, one_mul]
    exact mul_right_cancel₀ hu0 this
  have hord : orderOf ζ = r := orderOf_eq_prime hζr hζ1
  have hdvd : r ∣ k := hord ▸ orderOf_dvd_of_pow_eq_one hk1
  exact hr.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hk.symm hdvd)

end G
end PadicSections
