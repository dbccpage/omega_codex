import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.Lemmas
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.ResidueFields

noncomputable section

namespace PadicSections
namespace G
namespace Nf0DfM

open Polynomial

variable {K : Type} [Field K] [NumberField K]

theorem restrictNormalHom_frobenius_fixes_subfield (L : IntermediateField K (HE.Cl K)) [Normal K L] (M' : IntermediateField K L)
    (u : ValuationSubring (HE.Cl K)) (r : ℕ) (hr : r.Prime)
    (hcardM : Nat.card (IsLocalRing.ResidueField
      (u.comap ((algebraMap L (HE.Cl K)).comp (algebraMap M' L)))) = r)
    (hr0 : u.valuation (r : HE.Cl K) < 1) {ι : Type} [Fintype ι] (bs : Module.Basis ι K M')
    (hb : ∀ i, (((bs i : M') : L) : HE.Cl K) ∈ u ∧ ∀ y : HE.Cl K,
      aeval y (minpoly K (((bs i : M') : L) : HE.Cl K)) = 0 →
      u.valuation ((((bs i : M') : L) : HE.Cl K) - y) < 1 → y = (((bs i : M') : L) : HE.Cl K))
    (g : HE.GK K) (hg : HE.FrobAt g u) :
    ∀ x : M', (AlgEquiv.restrictNormalHom L g) (x : L) = x := by
  set f := (algebraMap L (HE.Cl K)).comp (algebraMap M' L) with hf
  set V := u.comap f
  set q := Nat.card (IsLocalRing.ResidueField (HE.below u))
  have h0 : ((r : ℕ) : IsLocalRing.ResidueField V) = 0 := by
    rw [← map_natCast (IsLocalRing.residue V), IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    show (u.comap f).valuation (r : M') < 1
    rw [Nf0DfC.valuation_comap_lt_one_iff₁₃, map_natCast]
    exact hr0
  have hint := Nf0DfC.res_int _ r hr hcardM h0
  have key : ∀ i, g (((bs i : M') : L) : HE.Cl K) = (((bs i : M') : L) : HE.Cl K) := by
    intro i
    set c := (((bs i : M') : L) : HE.Cl K) with hc
    obtain ⟨hcu, huniq⟩ := hb i
    have hcV : (bs i : M') ∈ V := ValuationSubring.mem_comap.2 hcu
    obtain ⟨n, hn⟩ := hint (IsLocalRing.residue V ⟨bs i, hcV⟩)
    have hn' : IsLocalRing.residue V (n : V) = IsLocalRing.residue V ⟨bs i, hcV⟩ := by
      rw [map_intCast]; exact hn
    rw [Nf0DfC.res_eq_iff] at hn'
    have hcn : u.valuation (c - (n : HE.Cl K)) < 1 := by
      have := (Nf0DfC.valuation_comap_lt_one_iff₁₃ f u _).1 hn'
      rw [Valuation.map_sub_swap]
      simpa [f] using this
    have hnu : ((n : ℤ) : HE.Cl K) ∈ u := intCast_mem u n
    have e1 : u.valuation (g c - c ^ q) < 1 := hg.2 c hcu
    have e2 : u.valuation ((n : HE.Cl K) - (n : HE.Cl K) ^ q) < 1 := by
      have := hg.2 (n : HE.Cl K) hnu
      rwa [map_intCast] at this
    have e3 : u.valuation ((n : HE.Cl K) ^ q - c ^ q) < 1 := by
      refine Nf0DfA.pow_sub_lt u _ _ hnu hcu ?_ q
      rw [Valuation.map_sub_swap]; exact hcn
    have e4 : u.valuation (c - g c) < 1 := by
      have : c - g c = (c - (n : HE.Cl K)) + ((n : HE.Cl K) - (n : HE.Cl K) ^ q) +
          ((n : HE.Cl K) ^ q - c ^ q) - (g c - c ^ q) := by ring
      rw [this]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ e1)
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ hcn e2) e3
    refine huniq (g c) ?_ e4
    show aeval ((g : HE.Cl K →ₐ[K] HE.Cl K) c) (minpoly K c) = 0
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have hbL : ∀ i, (AlgEquiv.restrictNormalHom L g) ((bs i : M') : L) = ((bs i : M') : L) := by
    intro i
    apply (algebraMap L (HE.Cl K)).injective
    change (algebraMap L (HE.Cl K)) ((g.restrictNormal L) ((bs i : M') : L)) = _
    rw [AlgEquiv.restrictNormal_commutes]
    exact key i
  have hlin : ((AlgEquiv.restrictNormalHom L g).toAlgHom.toLinearMap ∘ₗ M'.val.toLinearMap) =
      M'.val.toLinearMap := bs.ext fun i => hbL i
  intro x
  exact LinearMap.congr_fun hlin x

end Nf0DfM
end G
end PadicSections

namespace PadicSections
namespace G
namespace Nf0DfM

variable {K : Type} [Field K]

theorem le_of_restrictNormalHom_frobenius_pow_eq_one (L : IntermediateField K (HE.Cl K)) [Normal K L] (u : ValuationSubring (HE.Cl K))
    (r m : ℕ) (hr : r.Prime)
    (hcardL : Nat.card (IsLocalRing.ResidueField (u.comap (algebraMap L (HE.Cl K)))) = r ^ m)
    (hcardK : Nat.card (IsLocalRing.ResidueField (HE.below u)) = r)
    (g : HE.GK K) (hg : HE.FrobAt g u) (k : ℕ) (hk : 1 ≤ k)
    (hgk : (AlgEquiv.restrictNormalHom L g) ^ k = 1) : m ≤ k := by
  set V := u.comap (algebraMap L (HE.Cl K))
  have hfix : ∀ y : L, (g ^ k) (algebraMap L (HE.Cl K) y) = algebraMap L (HE.Cl K) y := by
    intro y
    have h1 : (AlgEquiv.restrictNormalHom L (g ^ k)) y = y := by rw [map_pow, hgk]; rfl
    rw [← AlgEquiv.restrictNormal_commutes]
    exact congrArg (algebraMap L (HE.Cl K)) h1
  have hz : ∀ z : IsLocalRing.ResidueField V, z ^ (r ^ k) = z := by
    intro z
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective z
    rw [← map_pow, Nf0DfC.res_eq_iff]
    show V.valuation ((y : L) ^ (r ^ k) - y) < 1
    rw [Nf0DfC.valuation_comap_lt_one_iff₁₃, map_sub, map_pow]
    have hy : algebraMap L (HE.Cl K) (y : L) ∈ u := ValuationSubring.mem_comap.1 y.2
    have := Nf0DfA.frob_iter g u hg k _ hy
    rw [hcardK, hfix] at this
    rw [Valuation.map_sub_swap]
    exact this
  have h2 : 2 ≤ r ^ k := hr.two_le.trans (Nat.le_self_pow (by omega) r)
  have := Nf0DfA.card_le_of_pow _ (r ^ k) h2 hz
  rw [hcardL] at this
  exact (Nat.pow_le_pow_iff_right hr.one_lt).1 this

end Nf0DfM
end G
end PadicSections
