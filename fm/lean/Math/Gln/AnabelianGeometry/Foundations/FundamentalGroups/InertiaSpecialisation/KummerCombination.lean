import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.GroupCriterion
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerOnChains.PrimePowerStatement
import Gln.AnabelianGeometry.Foundations.Curves.KummerChains.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.RootChains
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.LinearValues
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.UnitCombination

noncomputable section

namespace PadicSections
namespace G

open B GenusZeroSpecialisation HR MoebiusChainField ChainFixerTower ChainFixerKummerCharacters KummerCharacterUnitVanishing LinearFactorPlaceValue KummerCharacterDecomposition

theorem inertiaTrivialCharacterDecomposition_of (hKb : ChainFixerCharacterKummerPrimePow) (hCi : NormalisedChainInTower) : InertiaTrivialCharacterDecomposition := by
  classical
  intro k _ p l n a hy i Wb hWb j b ch hch hker
  obtain ⟨hk, hp, hcp, -, hl, hpl, hn, hnorm⟩ := hy
  have := hk
  rcases Nat.eq_zero_or_pos b with hb0 | hb
  · subst hb0
    refine ⟨∅, 0, fun _ => 1, by simp, fun x => ?_⟩
    have : Subsingleton (ZMod (l ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  have hl0 : (l : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  have : NeZero (l ^ b) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have : NeZero ((l ^ b : ℕ) : k) := ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ hl0⟩
  obtain ⟨ze, hze⟩ : ∃ ze : k, IsPrimitiveRoot ze (l ^ b) := by
    obtain ⟨ze, hze⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (l ^ b) k) (by
      rw [Polynomial.degree_cyclotomic]
      exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne (l ^ b)))).ne')
    exact ⟨ze, (Polynomial.isRoot_cyclotomic_iff).mp hze⟩
  let z := j.1.1
  let S := j.1.2
  have hj : Chain l a z S := j.2
  obtain ⟨hzM, -, hinf, hcard, htz, hpl', -⟩ := hCi k l n a hk hl hl0 hn hnorm z S hj
  obtain ⟨s0, hs0S, hs0⟩ := (hpl' Wb).1 ⟨i, hWb⟩
  have hkerO : IsOpen ((ch.ker : Subgroup (ChainFixer l a j)) : Set (ChainFixer l a j)) :=
    hch.isOpen_preimage _ (isOpen_discrete {1})
  obtain ⟨y, s, m, hsS, -, hyN, hys⟩ :=
    hKb k l n a hk hl hl0 hn hnorm z S hj b (l ^ b) hb rfl ze hze ch hkerO
  have hzc : ∀ c : k, z - algebraMap k (AlgebraicClosure (RatFunc k)) c ≠ 0 := by
    intro c hc
    have hzc' : z = algebraMap k _ c := sub_eq_zero.mp hc
    have hle : Subfield.closure (Set.range (algebraMap k (AlgebraicClosure (RatFunc k))) ∪ {z}) ≤
        (algebraMap k (AlgebraicClosure (RatFunc k))).fieldRange := by
      rw [Subfield.closure_le]
      rintro x (⟨c', rfl⟩ | hx)
      · exact ⟨c', rfl⟩
      · rw [Set.mem_singleton_iff.mp hx, hzc']; exact ⟨c, rfl⟩
    obtain ⟨c1, hc1⟩ := hle htz
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) (AlgebraicClosure (RatFunc k))] at hc1
    have := congrArg RatFunc.intDegree ((algebraMap (RatFunc k) _).injective hc1)
    rw [RatFunc.algebraMap_eq_C, RatFunc.intDegree_X, RatFunc.intDegree_C] at this
    exact absurd this (by decide)
  let zM : MarkedLineTower l a := ⟨z, hzM⟩
  have hzcM : ∀ c : k, zM - cM l a c ≠ 0 := by
    intro c h0
    apply hzc c
    have := congrArg Subtype.val h0
    rw [AddSubgroupClass.coe_sub, cM_coe] at this
    exact this
  have hyM : y ^ (l ^ b) = ∏ c ∈ s, (zM - cM l a c) ^ m c := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow, hyN, SubmonoidClass.coe_finsetProd]
    apply Finset.prod_congr rfl
    intro c _
    rw [IntermediateField.coe_pow, AddSubgroupClass.coe_sub, cM_coe,
      IsScalarTower.algebraMap_apply k (RatFunc k) (AlgebraicClosure (RatFunc k))]
  have hy0 : y ≠ 0 := by
    intro h0
    have : ∏ c ∈ s, (zM - cM l a c) ^ m c = 0 := by rw [← hyM, h0, zero_pow (NeZero.ne _)]
    obtain ⟨c, -, hc⟩ := Finset.prod_eq_zero_iff.mp this
    exact hzcM c (pow_eq_zero_iff'.mp hc).1
  have hzfix : ∀ x ∈ ChainFixer l a j, x zM = zM := fun x hx => (mem_fx_iff₃ x zM).1 hx
  have root : ∀ al be, al ∈ S → be ∈ S → al ≠ be → ∃ (w : MarkedLineTower l a) (ix : ChainIndex₂ l a),
      ChainFixer l a ix = fx l a (w : AlgebraicClosure (RatFunc k)) ∧
      (w : AlgebraicClosure (RatFunc k)) ^ (l ^ b) = moebiusCoordinate al be z := by
    intro al be hal hbe hab
    obtain ⟨w, S', hc, hw, -, -⟩ := MoebiusRootChain.rootChain hl.pos hj hal hbe hab (b - 1)
    obtain ⟨hwM, -⟩ := hCi k l n a hk hl hl0 hn hnorm w S' hc
    refine ⟨⟨w, hwM⟩, ⟨(w, S'), hc⟩, rfl, ?_⟩
    rw [Nat.sub_add_cancel hb] at hw
    exact hw
  have pcomm : ∀ (x : MarkedLineTower l a) (u v : ℕ), (x ^ u) ^ v = (x ^ v) ^ u := by
    intro x u v; rw [← pow_mul, ← pow_mul, mul_comm]
  have hvN : ∀ w : MarkedLineTower l a, Wb.1.valuation (w ^ (l ^ b)) = 1 → Wb.1.valuation w = 1 := fun w h =>
    CanonicalGeneratorKummerRoot.val_pow_one Wb w (l ^ b) (NeZero.ne _) (by rw [← map_pow]; exact h)
  cases s0 with
  | some c0 =>
    have h0 : Wb.1.valuation (zM - cM l a c0) < 1 := by rw [← algebraMap_eq_cM]; exact hs0
    have hr : ∀ c, ∃ (w : MarkedLineTower l a) (ix : ChainIndex₂ l a), some c ∈ S →
        ChainFixer l a ix = fx l a (w : AlgebraicClosure (RatFunc k)) ∧ w ^ (l ^ b) = zM - cM l a c := by
      intro c
      by_cases hc : some c ∈ S
      · obtain ⟨w, ix, hix, hw⟩ := root (some c) none hc hinf (by simp)
        refine ⟨w, ix, fun _ => ⟨hix, Subtype.ext ?_⟩⟩
        rw [IntermediateField.coe_pow, hw, AddSubgroupClass.coe_sub, cM_coe]
        rfl
      · exact ⟨1, j, fun h => absurd h hc⟩
    choose g ixg hg using hr
    have gprops : ∀ c, some c ∈ S → g c ≠ 0 ∧
        (∀ x ∈ ChainFixer l a j, x (g c ^ (l ^ b)) = g c ^ (l ^ b)) ∧ ChainFixer l a (ixg c) ≤ ChainFixer l a j := by
      intro c hc
      obtain ⟨hix, hw⟩ := hg c hc
      refine ⟨fun h0' => hzcM c (by rw [← hw, h0', zero_pow (NeZero.ne _)]), fun x hx => by
        rw [hw, map_sub, cM_fix, hzfix x hx], fun x hx => ?_⟩
      rw [hix, mem_fx_iff₃] at hx
      show x ∈ fx l a ((zM : MarkedLineTower l a) : AlgebraicClosure (RatFunc k))
      rw [mem_fx_iff₃, ← sub_add_cancel zM (cM l a c), ← hw, map_add, map_pow, hx, cM_fix]
    refine assemble hze Wb j ch hker y hy0 hys (s.erase c0) m g (g c0)
      (0 * ∑ c ∈ s.erase c0, m c + if c0 ∈ s then m c0 else 0) ?_ ?_ ?_
    · rw [hyM, prod_pow_eq_prod_erase_mul_pow s c0 (fun c => zM - cM l a c) (fun c => g c ^ (l ^ b)) (g c0 ^ (l ^ b)) 0 m
        (fun c hc _ => by simp only [pow_zero, mul_one]; exact (hg c (hsS c hc)).2.symm)
        (fun hc => (hg c0 (hsS c0 hc)).2.symm), mul_pow, ← Finset.prod_pow]
      congr 1
      · exact Finset.prod_congr rfl (fun c _ => pcomm _ _ _)
      · exact pcomm _ _ _
    · intro c hc
      have hcs := Finset.mem_of_mem_erase hc
      have hne := Finset.ne_of_mem_erase hc
      obtain ⟨h1, h2, h3⟩ := gprops c (hsS c hcs)
      refine ⟨h1, hvN _ ?_, h2, ixg c, (hg c (hsS c hcs)).1, h3⟩
      rw [(hg c (hsS c hcs)).2]
      exact val_fin Wb zM h0 hne
    · obtain ⟨h1, h2, h3⟩ := gprops c0 hs0S
      exact ⟨h1, h2, ixg c0, (hg c0 hs0S).1, h3⟩
  | none =>
    have h0 : 1 < Wb.1.valuation zM := hs0
    have hv0 : Wb.1.valuation zM ≠ 0 := ne_of_gt (lt_trans zero_lt_one h0)
    obtain ⟨b1, hb1S, hb1⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < S.ncard) (none : Option k)
    obtain ⟨c1, rfl⟩ := Option.ne_none_iff_exists'.mp hb1
    obtain ⟨u, iu, hiu, hu⟩ := root (some c1) none hb1S hinf (by simp)
    have huM : u ^ (l ^ b) = zM - cM l a c1 := by
      apply Subtype.ext
      rw [IntermediateField.coe_pow, hu, AddSubgroupClass.coe_sub, cM_coe]
      rfl
    have hr : ∀ c, ∃ (w : MarkedLineTower l a) (ix : ChainIndex₂ l a), some c ∈ S → c ≠ c1 →
        ChainFixer l a ix = fx l a (w : AlgebraicClosure (RatFunc k)) ∧
        w ^ (l ^ b) = (zM - cM l a c) / (zM - cM l a c1) := by
      intro c
      by_cases hc : some c ∈ S ∧ c ≠ c1
      · obtain ⟨w, ix, hix, hw⟩ := root (some c) (some c1) hc.1 hb1S (by simp [hc.2])
        refine ⟨w, ix, fun _ _ => ⟨hix, Subtype.ext ?_⟩⟩
        rw [IntermediateField.coe_pow, hw, IntermediateField.coe_div, AddSubgroupClass.coe_sub,
          AddSubgroupClass.coe_sub, cM_coe, cM_coe]
        rfl
      · exact ⟨1, j, fun h h' => absurd ⟨h, h'⟩ hc⟩
    choose g ixg hg using hr
    refine assemble hze Wb j ch hker y hy0 hys (s.erase c1) m g u
      (1 * ∑ c ∈ s.erase c1, m c + if c1 ∈ s then m c1 else 0) ?_ ?_ ?_
    · rw [hyM, prod_pow_eq_prod_erase_mul_pow s c1 (fun c => zM - cM l a c) (fun c => g c ^ (l ^ b)) (u ^ (l ^ b)) 1 m
        (fun c hc hne => by
          simp only [pow_one]
          rw [(hg c (hsS c hc) hne).2, huM, div_mul_cancel₀ _ (hzcM c1)])
        (fun _ => huM.symm), mul_pow, ← Finset.prod_pow]
      congr 1
      · exact Finset.prod_congr rfl (fun c _ => pcomm _ _ _)
      · exact pcomm _ _ _
    · intro c hc
      have hcs := Finset.mem_of_mem_erase hc
      have hne := Finset.ne_of_mem_erase hc
      obtain ⟨hix, hw⟩ := hg c (hsS c hcs) hne
      refine ⟨fun h0' => ?_, hvN _ ?_, fun x hx => ?_, ixg c, hix, fun x hx => ?_⟩
      · rw [h0', zero_pow (NeZero.ne _), eq_comm, div_eq_zero_iff] at hw
        rcases hw with h | h
        · exact hzcM c h
        · exact hzcM c1 h
      · rw [hw, map_div₀, val_inf Wb zM h0, val_inf Wb zM h0, div_self hv0]
      · rw [hw, map_div₀, map_sub, map_sub, cM_fix, cM_fix, hzfix x hx]
      · rw [hix, mem_fx_iff₃] at hx
        show x ∈ fx l a ((zM : MarkedLineTower l a) : AlgebraicClosure (RatFunc k))
        rw [mem_fx_iff₃]
        refine fix_ratio x zM hne (hzcM c1) ?_
        rw [← hw, map_pow, hx]
    · refine ⟨fun h0' => hzcM c1 (by rw [← huM, h0', zero_pow (NeZero.ne _)]), fun x hx => by
        rw [huM, map_sub, cM_fix, hzfix x hx], iu, hiu, fun x hx => ?_⟩
      rw [hiu, mem_fx_iff₃] at hx
      show x ∈ fx l a ((zM : MarkedLineTower l a) : AlgebraicClosure (RatFunc k))
      rw [mem_fx_iff₃, ← sub_add_cancel zM (cM l a c1), ← huM, map_add, map_pow, hx, cM_fix]

end G
end PadicSections
