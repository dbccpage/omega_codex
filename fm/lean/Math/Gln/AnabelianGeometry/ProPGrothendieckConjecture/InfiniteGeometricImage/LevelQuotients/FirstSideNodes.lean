import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.FirstSidePoints

noncomputable section
namespace ProPGrothendieck.SO.M
open ProPGrothendieck.SO.C ProPGrothendieck.SO.U Multiplicative MulAction
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
variable {p : ℕ} [Fact p.Prime] {M : MarkedGroupWithDouble p}
theorem a3_of (v1 : U.V1) (a2 : A2) : A3 := by
  intro p _ M E Γ _ _ _ _ _ _ _ _ _ _ j κ π cj ij cπ hk hκ by1 fx inf
  obtain ⟨I, hI⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist M.Y
  obtain ⟨-, -, hi, -, hr, ri, -⟩ := M.dbl
  obtain ⟨E', _, _, _, _, _, _, j', κ', π', m, ⟨-, -, -, -, -, dbl, dec, -⟩, cj', ij', -, -, -, hκ'⟩ := MarkedSurfaceGroups.doubleOfExtension_of_proTwoSections MarkedSurfaceGroups.proTwoSectionsEllipticCurve_holds₄ p M E Γ j κ π (fun _ => 1) cj ij cπ hk hκ by1
  have cκ : Continuous fun z : E × M.Q => κ z.1 z.2 := (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hκ]; fun_prop)
  have cκ' : Continuous fun z : E' × M.Y.Q => κ' z.1 z.2 := (cj'.isClosedEmbedding ij').isInducing.continuous_iff.2 (by simp only [Function.comp_def, hκ']; fun_prop)
  have kj : ∀ d, κ' (j' d) = MulAut.conj d := fun d => MulEquiv.ext fun q => ij' (by simp [hκ'])
  have iG : In M.Y ≤ κ'.range := by rintro _ ⟨d, rfl⟩; exact ⟨j' d, kj d⟩
  have cG : ∀ k ∈ κ'.range, Continuous k := by rintro _ ⟨e, rfl⟩; exact cκ'.comp (.prodMk_right e)
  have gen : κ'.range ≤ (κ'.comp m).range ⊔ In M.Y := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨d, e, rfl⟩ := dec z
    rw [map_mul, kj]
    exact mul_mem (Subgroup.mem_sup_right ⟨d, rfl⟩) (Subgroup.mem_sup_left ⟨e, rfl⟩)
  have nd := fun {y} => firstSide_point_isNode cκ cG iG gen (fun e z => let ⟨_, _, _, _, _, h, _⟩ := dbl e; (h z).1) fx (y := y)
  have fo : ∀ k ∈ κ'.range, ∀ u, HasMultiplier₂ k u → IsOfFinOrder u := by
    rintro _ ⟨z, rfl⟩ u w
    obtain ⟨d, e, rfl⟩ := dec z
    rw [map_mul, kj] at w
    rw [a3_u1 hI w (multiplier_Hm_mul (hasMultiplier_conj_one d) ⟨(dbl e).1, (SurfaceActionWeightCriterion.h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 (MarkedSurfaceGroups.actsOnSecondHomologyBy_of_double_automorphism (dbl e))⟩), one_mul]
    exact .one
  have inf' : (In M.Y).relIndex κ'.range = 0 := by
    rw [MonoidHom.range_eq_map κ, ← Subgroup.relIndex_comap] at inf
    have := Subgroup.relIndex_eq_zero_of_le_left (show (In M.Y).comap (κ'.comp m) ≤ MulAut.conj.range.comap κ from fun e ⟨d, hd⟩ =>
      let ⟨q, _, hq⟩ := (((MarkedSurfaceGroups.proTwoSectionsEllipticCurve_holds₄ p M).2 (κ e) 1).2 _ (dbl e)).2.2.2.1 d hd.symm; ⟨q, hq.symm⟩) inf
    rw [Subgroup.relIndex_comap] at this
    exact Subgroup.relIndex_eq_zero_of_le_right (by rintro _ ⟨e, -, rfl⟩; exact ⟨m e, rfl⟩) this
  obtain ⟨O, a, b, npz⟩ := a2 p M
  have oW : IsOpen (O.toSubgroup.comap M.r : Set M.Y.Q) := O.isOpen'.preimage hr
  generalize hW : O.toSubgroup.comap M.r = W at *
  have iW : ∀ {q}, M.i q ∈ W ↔ q ∈ O.toSubgroup := fun {q} => by rw [← hW, Subgroup.mem_comap, ri]
  have nz : I W (M.i a) (M.i b) ≠ 0 := fun z => npz ((pairing_zero_iff hI oW).2 z)
  have aW : M.i a ∈ W := by_contra fun h => nz (u_off hI oW h _)
  have hl := u_ho hI oW aW
  have n1 : ∀ {q}, I W (M.i a) (M.i q) ≠ 0 → q ≠ 1 := fun h e => h (by rw [e, map_one]; exact u_cm hI oW (Commute.one_right _))
  have a1 : a ≠ 1 := fun e => nz (by rw [e, map_one]; exact u_cm hI oW (Commute.one_left _))
  have key := fun q (h : I W (M.i a) (M.i q) ≠ 0) => v1 p M.Y _ ⟨iG, E', _, _, inferInstance, inferInstance, κ', cκ', rfl⟩ inf' fo W _ _ oW (nd a1) (nd (n1 h)) fun z => h ((pairing_zero_iff hI oW).1 z)
  obtain ⟨-, -, F, vF, aF, -, -⟩ := key b nz
  have key2 : ∀ q, I W (M.i a) (M.i q) ≠ 0 → ∃ g ∈ W, g * M.i q * g⁻¹ ∈ F := fun q h => by
    obtain ⟨g, gW, F', vF', aF', bF', np⟩ := key q h
    exact ⟨g, gW, v2_le hI cG fo vF vF' (fun e => a1 (by simpa [ri] using congrArg M.r e)) aF aF' bF' (fun O' cr => by simpa only [conj_pow] using np O' cr) bF'⟩
  have := a3_fin (M := M) O.isOpen'
  have pick : ∀ f : {f : M.Q → ZMod p // IsZeroExtendedHom O.toSubgroup f}, ∃ z ∈ F, M.r z ∈ O.toSubgroup ∧ (f.1 ≠ 0 → f.1 (M.r z) ≠ 0) := fun ⟨f, hf⟩ => by
    by_cases f0 : f = 0
    · exact ⟨1, one_mem _, by simp, fun h => (h f0).elim⟩
    obtain ⟨c, fc⟩ := Function.ne_iff.1 f0
    have cO : c ∈ O.toSubgroup := by_contra fun h => fc (hf.2.1 _ h)
    have bO : b ∈ O.toSubgroup := iW.1 (by_contra fun h => nz (hl.2.1 _ h))
    obtain ⟨q, qO, lq, fq⟩ : ∃ q ∈ O.toSubgroup, I W (M.i a) (M.i q) ≠ 0 ∧ f q ≠ 0 := by
      by_cases c1 : f b = 0
      · by_cases c2 : I W (M.i a) (M.i c) = 0
        · exact ⟨b * c, mul_mem bO cO, by rwa [map_mul, hl.2.2 _ (iW.2 bO) _ (iW.2 cO), c2, add_zero], by rwa [hf.2.2 _ bO _ cO, c1, zero_add]⟩
        · exact ⟨c, cO, c2, fc⟩
      · exact ⟨b, bO, nz, c1⟩
    obtain ⟨g, gW, gF⟩ := key2 q lq
    have gO : M.r g ∈ O.toSubgroup := by rw [← hW] at gW; exact gW
    exact ⟨_, gF, by simpa [ri] using mul_mem (mul_mem gO qO) (inv_mem gO), fun _ => by simpa [ri, additiveForm_conj_eq hf gO qO] using fq⟩
  choose z zF zO zf using pick
  obtain ⟨S, sG, s1, s2, -⟩ := vF
  have TI : S ⊓ ⨅ f, stabilizer _ (z f) ≤ In M.Y := fun φ hφ => by
    obtain ⟨w, rfl⟩ := sG hφ.1
    obtain ⟨d, e, rfl⟩ := dec w
    have rφ : ∀ y, M.r (κ' (j' d * m e) y) = (MulAut.conj (M.r d) * κ e) (M.r y) := fun y => by
      rw [map_mul, kj]
      simp [a3_rk (dbl e)]
    have k1 : MulAut.conj (M.r d) * κ e = 1 := a3_id O.isOpen' fun y yO => by
      have := a3_fr (K := (MulAut.conj (M.r d) * κ e).toMonoidHom.eqLocus (.id _) ⊓ O.toSubgroup) O.isOpen'
        ((isClosed_eq ((show Continuous fun y => M.r d * y * (M.r d)⁻¹ by fun_prop).comp (cκ.comp (.prodMk_right e))) continuous_id).inter (O.toSubgroup.isClosed_of_isOpen O.isOpen')) inf_le_right
        fun f hf kf => by_contra fun f0 => zf ⟨f, hf⟩ f0 (kf _ ⟨(rφ _).symm.trans (congrArg M.r (Subgroup.mem_iInf.1 hφ.2 ⟨f, hf⟩)), zO _⟩)
      exact (this.ge yO).1
    rw [map_mul, kj, MarkedSurfaceGroups.double_automorphism_unique (dbl e) (eq_inv_of_mul_eq_one_right k1 ▸ (map_inv MulAut.conj (M.r d)) ▸ MarkedSurfaceGroups.double_automorphism_conj (M.r d)⁻¹), ← map_mul]
    exact ⟨_, rfl⟩
  exact relIndex_sup_inner_ne_zero s1 (T := S ⊓ ⨅ f, stabilizer _ (z f)) (by
    rw [Subgroup.inf_relIndex_left]
    exact Subgroup.relIndex_iInf_ne_zero fun f => (v2_or S (z f)).1 ((s2 _).1 (zF f))) (by rw [sup_eq_right.2 TI]; exact inf')
end ProPGrothendieck.SO.M
