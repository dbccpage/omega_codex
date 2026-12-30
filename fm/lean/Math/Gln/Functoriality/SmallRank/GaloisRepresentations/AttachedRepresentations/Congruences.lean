import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.LocalGlobalCompatibility
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter IsLocalRing
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation.ka
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {n : ℕ}

lemma frob_split {R R' : Rep n (Ol l)} (hR : IsRep (Gal K) R) (hR' : IsRep (Gal K) R') (B : Finset ℕ) {g : G}
    (hg : g ∈ Gal K) : ∃ P φ, P.IsMaximal ∧ Off B P ∧ Spl K P ∧ IsFrob K P φ ∧ red R φ⁻¹ = red R g ∧
      red R' φ⁻¹ = red R' g := by
  obtain ⟨N, fN, hN⟩ := PolarisedDeformation.th2.sm_red_of_isRep hR
  obtain ⟨N', fN', hN'⟩ := PolarisedDeformation.th2.sm_red_of_isRep hR'
  obtain ⟨M, c1, c2, c3, -⟩ := AutomorphyLiftingStatement.exists_normal' (AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup (inferInstance : FiniteDimensional ℚ K) fN) fN')
  have kpK : kp K ≤ K := inf_le_left
  have : FiniteDimensional ℚ (kp K) := PolarisedDeformation.th2.finiteDimensional_kp₂ inferInstance
  have : NumberField (kp K) := NumberField.mk
  have MK : Gal M ≤ Gal K := Gal_anti (le_sup_left.trans (le_sup_left.trans c2))
  have MN : Gal M ≤ Gal N := Gal_anti (le_sup_right.trans (le_sup_left.trans c2))
  have MN' : Gal M ≤ Gal N' := Gal_anti (le_sup_right.trans c2)
  obtain ⟨P, p1, p2, p3, φ, p4, p5⟩ := cheb (kp K) M c1
    (c3.over (kpK.trans (le_sup_left.trans (le_sup_left.trans c2)))) g⁻¹ (Gal_anti kpK (inv_mem hg))
    (B.filter Nat.Prime) (by simp)
  have hφ : φ ∈ Gal K := by
    have := mul_mem (MK p5) hg
    rw [inv_mul_cancel_right] at this
    exact inv_mem_iff.1 this
  have e : φ⁻¹ = (φ⁻¹ * g⁻¹) * g := by group
  refine ⟨P, φ, p1, fun p a b => p2 p (by simp [a, b]), TotallyRealAndCMFunctoriality.CharacterBounds.split_of WeilDeligneTheory.weil p1 (p3.trans MK) p4 hφ,
    TotallyRealAndCMFunctoriality.CharacterBounds.frob_up WeilDeligneTheory.weil kpK p1 p4 hφ, ?_, ?_⟩
  · rw [e, hR.1.red _ (MK p5) _ hg, hN _ (MK p5) (MN p5), one_mul]
  · rw [e, hR'.1.red _ (MK p5) _ hg, hN' _ (MK p5) (MN' p5), one_mul]

lemma coeff_gen {R : Rep n (Ol l)} {g : G} {ι : Ql l ≃+* ℂ} {H : ℂ[X]}
    (a : (gen R g).val.charpoly.map ι.toRingHom = H) (i : ℕ) :
    ι.symm (H.coeff i) = (((R g).val.charpoly.coeff i : Ol l) : Ql l) := by
  rw [← a, Polynomial.coeff_map]
  change ι.symm (ι _) = _
  rw [RingEquiv.symm_apply_apply]
  change ((R g).val.map (algebraMap (Ol l) (Ql l))).charpoly.coeff i = _
  rw [Matrix.charpoly_map, Polynomial.coeff_map]; rfl

lemma charpoly_residue_eq_of_norm_coeff_sub_lt {X Y : Matrix (Fin n) (Fin n) (Ol l)}
    (h : ∀ i, ‖((X.charpoly.coeff i : Ol l) : Ql l) - (Y.charpoly.coeff i : Ql l)‖ < 1) :
    (X.map (residue (Ol l))).charpoly = (Y.map (residue (Ol l))).charpoly := by
  rw [Matrix.charpoly_map, Matrix.charpoly_map]
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_map, ← sub_eq_zero, ← map_sub, LocalLiftingRing.res_iff]
  push_cast
  exact h i

theorem cong {π π' : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ} {R R' : Rep n (Ol l)} (hn : 0 < n)
    (h : IsAttachedIntegerExponent π ι e R) (he : e = hf n) (h' : IsAttachedIntegerExponent π' ι e R') (c : HasCongruentHeckePolynomials ι π π') :
    (∀ g ∈ Gal K, (red R g).val.charpoly = (red R' g).val.charpoly) ∧
    (Irr (Gal K) (red R) → Iso (Gal K) (red R) (red R')) := by
  subst he
  have cp : ∀ g ∈ Gal K, (red R g).val.charpoly = (red R' g).val.charpoly := fun g hg => by
    obtain ⟨r, B, hB⟩ := h
    obtain ⟨r', B', hB'⟩ := h'
    obtain ⟨B'', hc⟩ := c
    obtain ⟨P, φ, m, o, s, f, e1, e2⟩ := frob_split r r' (B ∪ B' ∪ B'') hg
    have o1 : Off B P := fun p hp => o p (by simp [hp])
    have o2 : Off B' P := fun p hp => o p (by simp [hp])
    have o3 : Off B'' P := fun p hp => o p (by simp [hp])
    rw [← e1, ← e2]
    refine charpoly_residue_eq_of_norm_coeff_sub_lt fun i => ?_
    have := hc P m o3 s i
    rwa [coeff_gen ((hB P m o1).2.2 φ f), coeff_gen ((hB' P m o2).2.2 φ f)] at this
  refine ⟨cp, fun i => ?_⟩
  have tr : ∀ g ∈ Gal K, (red R g).val.trace = (red R' g).val.trace := fun g hg => by
    rw [Matrix.trace_eq_neg_charpoly_nextCoeff, cp g hg, ← Matrix.trace_eq_neg_charpoly_nextCoeff]
  exact brauer_nesbitt hn h.1.1.red h'.1.1.red i
    (irr_of_tr hn h'.1.1.red h.1.1.red i fun g hg => (tr g hg).symm) tr

end PolarisedDeformation.ka
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace PolarisedDeformation

theorem K.«at» (hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (hG : PolarisedDeformation.GaloisRepresentationAtSplitPlace) : K.At :=
  fun _ _ _ _ _ _ _ _ _ hn u h =>
    ⟨fun _ _ π' hK => ka.baseChange_iff_isAttachedIntegerExponent hn h π' hK, fun _ π' e' R' A hm h' => ka.isWeakTensorProduct_iff_attached_tensorRep hn h π' e' R' A hm h',
      fun c θ hθ => ka.tw_clause h c θ hθ, fun R' h' => ka.uniq hn h R' h', fun R' r c u' => ka.att_of_charpoly_eq₂ h R' r c u',
      fun _ u' h' => ka.eq_of_attached_of_strongMultiplicityOne hS hn u u' h h', fun _ _ _ he h' c => ka.cong hn h he h' c,
      fun P₁ rg wl he sp sc nl ss => ka.cmp hG h P₁ rg wl he sp sc nl ss⟩

end PolarisedDeformation
end
