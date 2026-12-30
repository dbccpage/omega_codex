import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.RootCharacter
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.RamifiedInertia
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.UnramifiedInertia
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AdicCharacters.SeparatingCharacters
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AdicCharacters.DiscreteLogarithm

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

theorem inertiaDualCharacter_ker (K : Type) [Field K] (l n : ℕ) [Fact l.Prime] (a : Fin n → Option (HE.Cl K))
    (hl0 : (l : HE.Cl K) ≠ 0) (ha : HR.PtNorm a) (x : Fin n → HR.MarkedLineGaloisGroup l a)
    (hx : ∀ i, ∃ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (HR.ptS a),
      twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) {V | HR.OverPt (a i) V} _ W.1 ∧
      (Subgroup.zpowers (x i)).topologicalClosure = twStab W)
    (c : ℕ) (i : Fin n) (hi2 : i.1 ≠ 2) (ai : HE.Cl K) (hai : a i = some ai) (y : HR.MarkedLineTower l a)
    (hy : y ^ (l ^ (c + 1)) = HR.tM l a - HR.cM l a ai)
    (δ : HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod (l ^ (c + 1)))) (hδc : Continuous δ)
    (hδx : ∀ m : Fin n, m.1 ≠ 2 → δ (x m) = Multiplicative.ofAdd (if i = m then (1 : ZMod (l ^ (c + 1))) else 0))
    (huniq : ∀ χ χ' : HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod (l ^ (c + 1))), Continuous χ → Continuous χ' →
        (∀ m : Fin n, m.1 ≠ 2 → χ (x m) = χ' (x m)) → χ = χ')
    (ρ : HR.MarkedLineGaloisGroup l a) (hρ : ρ y = y) : δ ρ = 1 := by
  have hl : l.Prime := Fact.out
  have : NeZero (l ^ (c + 1)) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hC := towerRootsOfUnityConstant_holds
  have hO := towerStabilizerOpen_holds
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow (pow_ne_zero _ hl.ne_zero), eq_comm, sub_eq_zero] at hy
    unfold HR.tM HR.cM at hy
    have h1 := (algebraMap (RatFunc (HE.Cl K)) (HR.MarkedLineTower l a)).injective hy
    have h2 := congrArg RatFunc.intDegree h1
    rw [RatFunc.intDegree_X, RatFunc.algebraMap_eq_C, RatFunc.intDegree_C] at h2
    exact one_ne_zero h2
  have hfix : ∀ σ : HR.MarkedLineGaloisGroup l a, σ (y ^ (l ^ (c + 1))) = y ^ (l ^ (c + 1)) := by
    intro σ
    rw [hy, map_sub, galois_apply_towerConstant]
    unfold HR.tM
    rw [σ.commutes]
  set la := kummerCharacterUnits hC hl hl0 (c + 1) y hy0 hfix with hla_def
  have hlaF : ∀ σ, ((la σ : (HE.Cl K)ˣ) : HE.Cl K) = kummerRootOfUnity hC hl hl0 (c + 1) y hy0 hfix σ :=
    fun σ => rfl
  have hla : ∀ σ, ((la σ : (HE.Cl K)ˣ) : HE.Cl K) ^ (l ^ (c + 1)) = 1 := fun σ => by
    rw [hlaF]; exact (kummerRootOfUnity_spec hC hl hl0 (c + 1) y hy0 hfix σ).1
  have hfix1 : ∀ σ : HR.MarkedLineGaloisGroup l a, σ y = y → ((la σ : (HE.Cl K)ˣ) : HE.Cl K) = 1 := by
    intro σ hσ
    rw [hlaF]
    apply kummerRootOfUnity_eq
    rw [towerConstant_one, one_mul]; exact hσ
  obtain ⟨Wi, hWio, hWis⟩ := hx i
  obtain ⟨σ, hσW, ζ', hζ', hσy⟩ := inertiaMovesKummerRootPrimitively_holds K l n a hl hl0 ha i ai hai (c + 1) y hy Wi hWio
  have hσcl : σ ∈ (Subgroup.zpowers (x i)).topologicalClosure := hWis ▸ hσW
  have hδxi : δ (x i) = Multiplicative.ofAdd 1 := by rw [hδx i hi2, if_pos rfl]
  have hag := kummerCharacter_eq_pow_on_closure_zpowers hC hO hl hl0 (c + 1) y hy0 hfix (x i) δ hδc hδxi σ hσcl
  have hval : ((la σ : (HE.Cl K)ˣ) : HE.Cl K) = ζ' := by
    rw [hlaF]; exact kummerRootOfUnity_eq hC hl hl0 (c + 1) y hy0 hfix σ ζ' hσy
  have hprim : IsPrimitiveRoot ((la (x i) : (HE.Cl K)ˣ) : HE.Cl K) (l ^ (c + 1)) := by
    refine RootOfUnityDlog.prim_of_pow (hla (x i)) (Multiplicative.toAdd (δ σ)).val ?_
    rw [← Units.val_pow_eq_pow_val, ← hag, hval]
    exact hζ'
  let κ := RootOfUnityDlog.dlog hprim la hla
  have hκ1 : ∀ σ : HR.MarkedLineGaloisGroup l a, σ y = y → κ σ = 1 := by
    intro σ hσ
    have := RootOfUnityDlog.dlog_eq hprim la hla σ 0 (by rw [hfix1 σ hσ, pow_zero])
    rw [this, Nat.cast_zero]; rfl
  have hκo : IsOpen (κ.ker : Set (HR.MarkedLineGaloisGroup l a)) := by
    apply Subgroup.isOpen_of_mem_nhds
    refine Filter.mem_of_superset ((hO K l n a y).mem_nhds (show (1 : HR.MarkedLineGaloisGroup l a) y = y from rfl)) ?_
    intro σ hσ
    exact hκ1 σ hσ
  have hκc : Continuous κ := CharactersSeparateAbelianization.cont_of_open κ κ.ker hκo le_rfl
  have heq : κ = δ := by
    refine huniq κ δ hκc hδc ?_
    intro m hm2
    by_cases hmi : i = m
    · subst hmi
      rw [hδxi]
      have := RootOfUnityDlog.dlog_eq hprim la hla (x i) 1 (by rw [pow_one])
      rw [this, Nat.cast_one]
    · rw [hδx m hm2, if_neg hmi]
      obtain ⟨Wm, hWmo, hWms⟩ := hx m
      have hxm : x m ∈ twStab Wm := by
        rw [← hWms]
        exact Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
      have hfm := inertiaFixesKummerRootOtherPoint_holds K l n a hl hl0 ha i m ai hai (Ne.symm hmi) hm2 (c + 1) y hy Wm hWmo
        (x m) hxm
      rw [hκ1 _ hfm]
      rfl
  rw [← heq]
  exact hκ1 ρ hρ

end GenusZeroPrimeToP
end G
end PadicSections
