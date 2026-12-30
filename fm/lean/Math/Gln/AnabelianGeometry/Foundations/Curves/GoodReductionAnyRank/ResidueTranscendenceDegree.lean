import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionAnyRank.IndependentResidues
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionAnyRank.QuotientValuationRing

noncomputable section

namespace PadicSections
namespace G

open Cardinal

def ZModAlgHomOfRingHom (p : ℕ) {A B : Type} [CommRing A] [CommRing B] [Algebra (ZMod p) A]
    [Algebra (ZMod p) B] (f : A →+* B) : A →ₐ[ZMod p] B :=
  { f with
    commutes' := fun r => RingHom.congr_fun
      (Subsingleton.elim (f.comp (algebraMap (ZMod p) A)) (algebraMap (ZMod p) B)) r }

theorem trdeg_zmod_eq_of_ringEquiv (p : ℕ) {A B : Type} [CommRing A] [CommRing B] [Algebra (ZMod p) A]
    [Algebra (ZMod p) B] (e : A ≃+* B) : Algebra.trdeg (ZMod p) A = Algebra.trdeg (ZMod p) B :=
  (AlgEquiv.ofRingEquiv (f := e) fun r => RingHom.congr_fun
    (Subsingleton.elim (e.toRingHom.comp (algebraMap (ZMod p) A)) (algebraMap (ZMod p) B)) r).trdeg_eq

theorem trdeg_residueField_add_one_le (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
    (R : ValuationSubring K) [Algebra (ZMod p) R] (hR : R ≠ ⊤) :
    Algebra.trdeg (ZMod p) (IsLocalRing.ResidueField R) + 1 ≤ Algebra.trdeg (ZMod p) K := by
  haveI : FaithfulSMul (ZMod p) (IsLocalRing.ResidueField R) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (algebraMap (ZMod p) (IsLocalRing.ResidueField R)).injective
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis (ZMod p) (IsLocalRing.ResidueField R)
  let y : t → R := fun i => (IsLocalRing.residue_surjective i.1).choose
  have hyr : IsScalarTower.toAlgHom (ZMod p) R (IsLocalRing.ResidueField R) ∘ y = ((↑) : t → _) := by
    funext i; exact (IsLocalRing.residue_surjective i.1).choose_spec
  obtain ⟨c, hc⟩ : ∃ c : K, c ∉ R := by
    by_contra hno; push_neg at hno
    exact hR (eq_top_iff.2 fun x _ => hno x)
  have hc0 : c ≠ 0 := fun h => hc (h ▸ R.zero_mem)
  have hci : c⁻¹ ∈ R := (R.mem_or_inv_mem c).resolve_left hc
  let x : R := ⟨c⁻¹, hci⟩
  have hx : x ∈ IsLocalRing.maximalIdeal R := by
    rw [ValuationSubring.valuation_lt_one_iff]
    refine lt_of_le_of_ne ((R.valuation_le_one_iff _).2 hci) fun he => hc ?_
    change R.valuation c⁻¹ = 1 at he
    rw [map_inv₀, inv_eq_one] at he
    exact (R.valuation_le_one_iff c).1 he.le
  have hx0 : x ≠ 0 := fun h => inv_ne_zero hc0 (congrArg Subtype.val h)
  have hind := algebraicIndependent_option_of_residues_key y (by rw [hyr]; exact ht.1) x hx hx0
  have hk := hind.map' (f := ZModAlgHomOfRingHom p R.subtype) Subtype.val_injective
  have hC := hk.cardinalMk_le_trdeg
  rwa [Cardinal.mk_option, ht.cardinalMk_eq_trdeg] at hC

theorem cardinal_lt_of_add_one_le_of_lt_aleph0 {a b : Cardinal} (h : a + 1 ≤ b) (hb : b < ℵ₀) : a < b := by
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.1 hb
  have ha : a < ℵ₀ := lt_of_lt_of_le (lt_of_le_of_lt le_self_add (lt_of_le_of_lt h hb)) le_rfl
  obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.1 ha
  have : m + 1 ≤ n := by exact_mod_cast h
  exact_mod_cast (by omega : m < n)

theorem charP_of_algebra_zmod (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Nontrivial A]
    [Algebra (ZMod p) A] : CharP A p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) A).injective p

theorem trdeg_residueField_lt (p : ℕ) [Fact p.Prime] {K : Type} [Field K] (V V' : ValuationSubring K)
    [Algebra (ZMod p) V] [Algebra (ZMod p) V'] (hle : V ≤ V') (hne : V ≠ V')
    (hfin : Algebra.trdeg (ZMod p) (IsLocalRing.ResidueField V') < ℵ₀) :
    Algebra.trdeg (ZMod p) (IsLocalRing.ResidueField V) <
      Algebra.trdeg (ZMod p) (IsLocalRing.ResidueField V') := by
  haveI : CharP (IsLocalRing.ResidueField V') p := charP_of_algebra_zmod p _
  haveI : CharP (ResidueValuationSubringOfLe V V' hle) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (Subtype.ext (by simp))
  letI : Algebra (ZMod p) (ResidueValuationSubringOfLe V V' hle) := ZMod.algebra _ p
  have hR : ResidueValuationSubringOfLe V V' hle ≠ ⊤ := by
    obtain ⟨z, hz', hz⟩ : ∃ z ∈ V', z ∉ V := by
      by_contra hno; push_neg at hno
      exact hne (le_antisymm hle fun z hz => hno z hz)
    intro htop
    have : IsLocalRing.residue V' ⟨z, hz'⟩ ∈ ResidueValuationSubringOfLe V V' hle := htop ▸ ValuationSubring.mem_top _
    exact hz ((residue_mem_residueValuationSubringOfLe_iff hle _).1 this)
  have h1 := trdeg_residueField_add_one_le p (ResidueValuationSubringOfLe V V' hle) hR
  rw [← trdeg_zmod_eq_of_ringEquiv p (ResidueValuationSubringResidueEquiv hle)] at h1
  exact cardinal_lt_of_add_one_le_of_lt_aleph0 h1 hfin

end G
end PadicSections
