import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.ResiduesOfRoots
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.LiftFixingPlace
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.TowerAutomorphisms
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.CrossRatioLemmas

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroUniqueness

open B CrossRatioConstants CrossRatioResidues CrossRatioPlaceLifts CrossRatioDeckLifts CrossRatioCocycle

def PrimePowerKummerRootsInTower : Prop :=
  ∀ (k' : Type) [Field k'] [IsAlgClosed k'] (l n : ℕ), l.Prime → (l : k') ≠ 0 →
    ∀ a : Fin n → Option k', HR.PtNorm a → 3 ≤ n → ∀ (i : Fin n) (ai : k'), a i = some ai →
    ∀ c₀ : ℕ, ∃ y : HR.MarkedLineTower l a, y ^ (l ^ c₀) = HR.tM l a - HR.cM l a ai

theorem crossRatioKummerRelation_of_roots (h1b : CompatibleLiftUnique) (h1d : StabilizerPlacesCorrespond) (hKT : PrimePowerKummerRootsInTower) : CrossRatioKummerRelation := by
  intro p l n hp hl hpl hn ka K _ _ _ _ _ hK E _ _ _ π c a a' al al' hs hs' c₀ la hQ2
    i m m' ai am am' ai' am_ am'_ him him' hmm' hai ham ham' hai' ham_ ham'_ g hg r r' hr hr'
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have hl0 : ((l : ℕ) : HE.Cl K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (HE.Cl K) p]
    intro h; exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  have hN : 0 < l ^ c₀ := pow_pos hl.pos _
  let gs : HE.Cl K ≃+* HE.Cl K := g.toRingEquiv
  have ha : ∀ j, Option.map gs (a j) = a j := fun j => hs.2.1 g j
  have ha' : ∀ j, Option.map gs (a' j) = a' j := fun j => hs'.2.1 g j
  have fx : ∀ {j : Fin n} {x : HE.Cl K}, a j = some x → gs x = x := fun {j x} h => by
    simpa [h] using ha j
  have fx' : ∀ {j : Fin n} {x : HE.Cl K}, a' j = some x → gs x = x := fun {j x} h => by
    simpa [h] using ha' j
  have h1n : am ≠ ai := fun h => him (hs.1.1 (by rw [hai, ham, h]))
  have h2n : am' ≠ ai := fun h => him' (hs.1.1 (by rw [hai, ham', h]))
  have h1n' : am_ ≠ ai' := fun h => him (hs'.1.1 (by rw [hai', ham_, h]))
  have h2n' : am'_ ≠ ai' := fun h => him' (hs'.1.1 (by rw [hai', ham'_, h]))
  obtain ⟨W1, hW1, W1', hW1', -, hk1⟩ := h1d p l n hp hl hpl hn ka K hK E π c a a' al al' hs hs' m
  obtain ⟨W2, hW2, W2', hW2', -, hk2⟩ := h1d p l n hp hl hpl hn ka K hK E π c a a' al al' hs hs' m'
  rw [ham] at hW1
  rw [ham_] at hW1'
  rw [ham'] at hW2
  rw [ham'_] at hW2'
  obtain ⟨gh1, hf1, hc1, hk1a⟩ := lift_keep hl hl0 gs ha W1 hW1 (fx ham)
  obtain ⟨gh2, hf2, hc2, hk2a⟩ := lift_keep hl hl0 gs ha W2 hW2 (fx ham')
  obtain ⟨gh1', hf1', hc1', hj1, hu1⟩ :=
    h1b p l n hp hl hpl hn ka K hK E π c a a' al al' hs hs' g gh1 hf1 hc1
  obtain ⟨gh2', hf2', hc2', hj2, -⟩ :=
    h1b p l n hp hl hpl hn ka K hK E π c a a' al al' hs hs' g gh2 hf2 hc2
  have hk1' := hk1 g gh1 gh1' hf1 hc1 hf1' hc1' hj1 hk1a
  have hk2' := hk2 g gh2 gh2' hf2 hc2 hf2' hc2' hj2 hk2a
  obtain ⟨de, hde, hD⟩ := exists_tower_automorphism_lift al al' gs gh1 gh2 hf1 hc1 hf2 hc2 gh1' gh2' hf2' hc2' hj2 hu1
  obtain ⟨y, hy⟩ := hKT (HE.Cl K) l n hl hl0 a hs.1 hn i ai hai c₀
  obtain ⟨y', hy'⟩ := hKT (HE.Cl K) l n hl hl0 a' hs'.1 hn i ai' hai' c₀
  have hy0 : y ≠ 0 := by
    intro h0; rw [h0, zero_pow hN.ne'] at hy; exact tM_sub_cM_ne_zero₂ ai hy.symm
  have hy0' : y' ≠ 0 := by
    intro h0; rw [h0, zero_pow hN.ne'] at hy'; exact tM_sub_cM_ne_zero₂ ai' hy'.symm
  obtain ⟨ζ1, hz1⟩ := mult gh1 hf1 gs hc1 (fx hai) hN y hy
  obtain ⟨ζ2, hz2⟩ := mult gh2 hf2 gs hc2 (fx hai) hN y hy
  obtain ⟨ξ1, hx1⟩ := mult gh1' hf1' gs hc1' (fx' hai') hN y' hy'
  obtain ⟨ξ2, hx2⟩ := mult gh2' hf2' gs hc2' (fx' hai') hN y' hy'
  obtain ⟨rh1, hrh1, hg1⟩ := resid W1 hW1 hN y hy gh1 hk1a gs hc1 ζ1 hz1
  obtain ⟨rh2, hrh2, hg2⟩ := resid W2 hW2 hN y hy gh2 hk2a gs hc2 ζ2 hz2
  obtain ⟨rh1', hrh1', hg1'⟩ := resid W1' hW1' hN y' hy' gh1' hk1' gs hc1' ξ1 hx1
  obtain ⟨rh2', hrh2', hg2'⟩ := resid W2' hW2' hN y' hy' gh2' hk2' gs hc2' ξ2 hx2
  have hgr : g r = ζ1 / ζ2 * r := gr p l c₀ hp hl hpl g hg h1n h2n hr hrh1 hrh2 hg1 hg2
  have hgr' : g r' = ξ1 / ξ2 * r' := gr p l c₀ hp hl hpl g hg h1n' h2n' hr' hrh1' hrh2' hg1' hg2'
  have hnz : ∀ {x rh ζ : HE.Cl K}, x ≠ 0 → rh ^ (l ^ c₀) = x → gs rh = ζ * rh → ζ ≠ 0 := by
    intro x rh ζ hx hrh hgz hζ
    rw [hζ, zero_mul] at hgz
    have : rh = 0 := (map_eq_zero_iff gs gs.injective).1 hgz
    rw [this, zero_pow hN.ne'] at hrh
    exact hx hrh.symm
  have hζ2 : ζ2 ≠ 0 := hnz (sub_ne_zero.2 h2n) hrh2 hg2
  have hξ2 : ξ2 ≠ 0 := hnz (sub_ne_zero.2 h2n') hrh2' hg2'
  have hdy : de y = HR.cM l a (ζ1 / ζ2) * y := by
    have h := hde y
    rw [hz2, map_mul, hz1, show de (HR.cM l a ζ2) = HR.cM l a ζ2 from de.commutes _] at h
    have hc0 : HR.cM l a ζ2 ≠ 0 := fun h0 => hζ2 (cM_inj (h0.trans cM_zero.symm))
    apply mul_left_cancel₀ hc0
    rw [h, ← mul_assoc, ← cM_mul, show ζ2 * (ζ1 / ζ2) = ζ1 by field_simp]
  have hDy := hQ2 i ai ai' hai hai' y y' hy hy' de (ζ1 / ζ2) hdy
  have hxi : ξ1 = ξ2 * (ζ1 / ζ2) ^ la := by
    have h := hD y'
    rw [hx2, map_mul, hx1, show (al'.symm (al de)) (HR.cM l a' ξ2) = HR.cM l a' ξ2 from
      (al'.symm (al de)).commutes _, hDy, ← mul_assoc, ← cM_mul] at h
    exact (cM_inj (mul_right_cancel₀ hy0' h)).symm
  rw [hgr', hgr, hxi, mul_pow, mul_div_cancel_left₀ _ hξ2]
  ring

end GenusZeroUniqueness
end G
end PadicSections
