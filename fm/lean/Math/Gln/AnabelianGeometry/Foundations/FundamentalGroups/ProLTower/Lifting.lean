import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.FiniteOrbits
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section

namespace PadicSections
namespace G
namespace TowerAutomorphismLift

open B HR AffineCurveCorrespondences ConstantCompositumTower CompositumOrbitFinite Polynomial
open scoped Pointwise

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

theorem pow_iter {c : HE.Cl K} {m : ℕ} (h : c ^ p ^ m = c) (k : ℕ) : c ^ p ^ (m * k) = c := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

def constantsSubfield₂ : Subfield (HE.Cl K) :=
  haveI := charCl (K := K) (p := p)
  { carrier := HE.kSet (K := K) p
    zero_mem' := ⟨1, le_rfl, zero_pow (pow_ne_zero _ hp.out.ne_zero)⟩
    one_mem' := ⟨1, le_rfl, one_pow _⟩
    add_mem' := fun {a b} ⟨m, hm, ha⟩ ⟨k, hk, hb⟩ => ⟨m * k, Nat.one_le_iff_ne_zero.2 (by positivity),
      by rw [add_pow_char_pow, pow_iter ha, Nat.mul_comm m k, pow_iter hb]⟩
    mul_mem' := fun {a b} ⟨m, hm, ha⟩ ⟨k, hk, hb⟩ => ⟨m * k, Nat.one_le_iff_ne_zero.2 (by positivity),
      by rw [mul_pow, pow_iter ha, Nat.mul_comm m k, pow_iter hb]⟩
    neg_mem' := fun {a} ⟨m, hm, ha⟩ => ⟨m, hm, by
      rw [← zero_sub, sub_pow_char_pow, ha, zero_pow (pow_ne_zero _ hp.out.ne_zero)]⟩
    inv_mem' := fun a ⟨m, hm, ha⟩ => ⟨m, hm, by rw [inv_pow, ha]⟩ }

theorem closed_t (c d : HE.Cl K) : IsClosed {g : HE.GK K | g c = d} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro g hg
  have : FiniteDimensional K (IntermediateField.adjoin K {c}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral c)
  refine ⟨g • ((IntermediateField.adjoin K {c}).fixingSubgroup : Set (HE.GK K)), ?_,
    (IntermediateField.fixingSubgroup_isOpen _).leftCoset g, ⟨1, Subgroup.one_mem _, mul_one g⟩⟩
  rintro h ⟨f, hf, rfl⟩ heq
  apply hg
  have hfc : f c = c := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hf c
    (IntermediateField.mem_adjoin_simple_self K c)
  change (g * f) c = d at heq
  rw [AlgEquiv.mul_apply, hfc] at heq
  exact heq

end TowerAutomorphismLift
end G
end PadicSections

namespace PadicSections
namespace G
namespace TowerAutomorphismLift

open B HR AffineCurveCorrespondences ConstantCompositumTower CompositumOrbitFinite Polynomial

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

theorem coeff_kSet (X : Cv K) (ζ : HE.Cl K) (hζ : ζ ∈ HE.kSet (K := K) p) (i : ℕ) :
    algebraMap X.F (HE.Cl K) ((minpoly X.F ζ).coeff i) ∈ HE.kSet (K := K) p := by
  obtain ⟨N, hN, hζN⟩ := hζ
  have hint : IsIntegral X.F ζ := (Algebra.IsIntegral.isIntegral (R := K) ζ).tower_top
  set P := (minpoly X.F ζ).map (algebraMap X.F (HE.Cl K))
  have hq : aeval ζ (Polynomial.X ^ p ^ N - Polynomial.X : X.F[X]) = 0 := by simp [hζN]
  have hdvd := minpoly.dvd X.F ζ hq
  have hroot : ∀ r ∈ P.roots, r ∈ (constantsSubfield₂ (K := K) (p := p)) := by
    intro r hr
    have hP0 : P ≠ 0 := (Polynomial.map_ne_zero (minpoly.ne_zero hint))
    rw [mem_roots hP0, IsRoot, eval_map, ← aeval_def] at hr
    obtain ⟨q, hq'⟩ := hdvd
    have : aeval r (Polynomial.X ^ p ^ N - Polynomial.X : X.F[X]) = 0 := by rw [hq', map_mul, hr, zero_mul]
    simp only [map_sub, map_pow, aeval_X] at this
    exact ⟨N, hN, sub_eq_zero.1 this⟩
  have hmon : P.Monic := (minpoly.monic hint).map _
  have hcoef : ∀ k, P.coeff k ∈ (constantsSubfield₂ (K := K) (p := p)) := by
    intro k
    by_cases hk : k ≤ P.natDegree
    · rw [coeff_eq_esymm_roots_of_card IsAlgClosed.card_roots_eq_natDegree hk, hmon.leadingCoeff, one_mul]
      refine Subfield.mul_mem _ (Subfield.pow_mem _ (Subfield.neg_mem _ (Subfield.one_mem _)) _) ?_
      unfold Multiset.esymm
      refine Subfield.multiset_sum_mem _ _ fun x hx => ?_
      obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hx
      refine Subfield.multiset_prod_mem _ _ fun y hy => hroot y ?_
      exact Multiset.mem_of_le (Multiset.mem_powersetCard.1 hs).1 hy
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hk)]; exact Subfield.zero_mem _
  have := hcoef i
  rwa [coeff_map] at this

theorem frobeniusPowHom_apply (n : ℕ) (x : HE.Cl K) : frobeniusPowHom (K := K) (p := p) n x = x ^ p ^ n := rfl

theorem conj (X : Cv K) (a : ℕ) (hOK : X.IsAdmissibleCurve p a) (ζ : HE.Cl K) (hζ : ζ ∈ HE.kSet (K := K) p) :
    ∃ g : X.G, g.1 ζ = ζ ^ p ^ a := by
  have hAlg : Algebra.IsAlgebraic X.F (HE.Cl K) :=
    ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).tower_top X.F⟩
  haveI : IsAlgClosure X.F (HE.Cl K) := ⟨inferInstance, hAlg⟩
  have hint : IsIntegral X.F ζ := (Algebra.IsIntegral.isIntegral (R := K) ζ).tower_top
  have hfix : ∀ i, (algebraMap X.F (HE.Cl K) ((minpoly X.F ζ).coeff i)) ^ p ^ a =
      algebraMap X.F (HE.Cl K) ((minpoly X.F ζ).coeff i) := fun i =>
    (hOK.2.2.2.1 _ (coeff_kSet X ζ hζ i)).1 (by rw [IntermediateField.algebraMap_apply]; exact SetLike.coe_mem _)
  have hev : aeval (ζ ^ p ^ a) (minpoly X.F ζ) = 0 := by
    have e : aeval (ζ ^ p ^ a) (minpoly X.F ζ) = frobeniusPowHom (K := K) (p := p) a (aeval ζ (minpoly X.F ζ)) := by
      rw [aeval_eq_sum_range, aeval_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, frobeniusPowHom_apply, frobeniusPowHom_apply, hfix i, ← pow_mul, ← pow_mul,
        Nat.mul_comm]
    rw [e, minpoly.aeval, map_zero]
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hint.isAlgebraic hev
  refine ⟨⟨σ.restrictScalars K, ?_⟩, hσ⟩
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact σ.commutes ⟨x, hx⟩

end TowerAutomorphismLift
end G
end PadicSections

namespace PadicSections
namespace G
namespace TowerAutomorphismLift

open B HR AffineCurveCorrespondences ConstantCompositumTower CompositumOrbitFinite Polynomial

theorem pLift : PLift := by
  intro p l _ _ hpl ka K _ _ _ _ _ hK X a hOK
  have : CompactSpace (HE.GK K) := absoluteGaloisCompact_holds K
  have : FiniteDimensional K X.F := hOK.1
  have := charCl (K := K) (p := p)
  have hp1 := (Fact.out : p.Prime).one_lt
  have hcpt : IsCompact (X.G : Set (HE.GK K)) := X.F.fixingSubgroup_isClosed.isCompact
  obtain ⟨g, hgX, hg⟩ := hcpt.inter_iInter_nonempty
    (fun c : HE.kSet (K := K) p => {g : HE.GK K | g c = (c : HE.Cl K) ^ p ^ a}) (fun c => closed_t _ _) (fun u => by
      choose m hm1 hm using (fun c : HE.kSet (K := K) p => c.2)
      set N := ∏ c ∈ u, m c with hNdef
      have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun c _ => by have := hm1 c; omega)
      have hcN : ∀ c ∈ u, (c : HE.Cl K) ^ p ^ N = c := fun c hc => by
        obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m hc
        rw [hNdef, hk]; exact pow_iter (hm c) k
      have hpN : 1 < p ^ N := Nat.one_lt_pow (by omega) hp1
      have hnd : ¬ p ∣ p ^ N - 1 := by
        intro hd
        have h1 : p ∣ p ^ N := dvd_pow_self p (by omega)
        have h2 := Nat.dvd_sub h1 hd
        rw [Nat.sub_sub_self (by omega)] at h2
        exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 h2)
      have : NeZero (((p ^ N - 1 : ℕ)) : HE.Cl K) := ⟨fun h0 => hnd ((CharP.cast_eq_zero_iff (HE.Cl K) p _).1 h0)⟩
      have : NeZero (p ^ N - 1) := ⟨by omega⟩
      obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (HE.Cl K) (p ^ N - 1)
      have hζk : ζ ∈ HE.kSet (K := K) p := ⟨N, hN, by
        have e : p ^ N = (p ^ N - 1) + 1 := by omega
        rw [e, pow_succ, hζ.pow_eq_one, one_mul]⟩
      obtain ⟨g, hg⟩ := conj X a hOK ζ hζk
      refine ⟨g.1, g.2, Set.mem_iInter₂.2 fun c hc => ?_⟩
      change g.1 c = (c : HE.Cl K) ^ p ^ a
      by_cases h0 : (c : HE.Cl K) = 0
      · rw [h0, map_zero, zero_pow (pow_ne_zero _ (by omega))]
      · have h1 : (c : HE.Cl K) ^ (p ^ N - 1) = 1 := by
          have e : (c : HE.Cl K) ^ (p ^ N - 1) * c = 1 * c := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega), hcN c hc, one_mul]
          exact mul_right_cancel₀ h0 e
        obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
        rw [← hi, map_pow, hg, ← pow_mul, ← pow_mul, Nat.mul_comm])
  exact ⟨⟨g, hgX⟩, fun c hc => Set.mem_iInter.1 hg ⟨c, hc⟩⟩

end TowerAutomorphismLift
end G
end PadicSections
