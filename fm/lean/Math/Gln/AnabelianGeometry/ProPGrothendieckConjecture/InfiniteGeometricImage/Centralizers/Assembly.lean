import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
theorem commutatorInnerPowerCentral_of_longOrbits (lf : LF) (od : LongOrbits) (nm : FixedRankIndexFormula) (en : FixedRankEqTwiceGenus) : OuterCentraliserStatement := by
  intro p hp Y s t q hs hq ht cm
  obtain ⟨N, -, cr, hN⟩ := exists_lefschetz_ne_zero_near_one (Y := Y) (U := ⊤) isOpen_univ
  have := normal_of_Cr cr
  obtain ⟨a, a0, fa, -⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr cr hs.1)
  obtain ⟨b, b0, fb, -⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr cr ht.1)
  obtain ⟨ps, -, -⟩ := hN _ (continuous_coe_pow hs.1 a) fa
  obtain ⟨pt, -, l0⟩ := hN _ (continuous_coe_pow ht.1 b) fb
  have : (In Y).Normal := ⟨by rintro _ ⟨y, rfl⟩ k; exact ⟨k y, MulEquiv.ext fun z => by simp⟩⟩
  let π := QuotientGroup.mk' (In Y)
  have pi : ∀ k, k ∈ In Y ↔ π k = 1 := fun k => (QuotientGroup.eq_one_iff k).symm
  obtain ⟨z, hz⟩ := (pi (s ^ a * t ^ b * (t ^ b * s ^ a)⁻¹)).2 (by
    rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_pow, map_pow]
    exact Commute.pow_pow (commutatorElement_eq_one_iff_commute.1 ((pi _).1 cm)) a b)
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ‖2 - tr p (t ^ b) ⊤‖⁻¹ (Nat.one_lt_cast.2 hp.1.one_lt : (1 : ℝ) < p)
  have h1 : HasMultiplier₂ (t ^ b) 1 := one_pow (M := ℤ_[p]ˣ) b ▸ hasMultiplier_pow ht b
  obtain ⟨o, y, c⟩ : ∃ o y, Commute (conj o * t ^ b) (conj y * (s ^ a) ^ p ^ M) := by_contra fun w => ((inv_lt_iff_one_lt_mul₀' (norm_pos_iff.2 l0)).1 hM).not_ge (by
    simpa using od p Y _ _ ⊤ ⊤ z trivial 1 trivial M h1 ps isOpen_univ ⟨le_rfl, Subgroup.le_normalizer⟩ (by simp) (by rw [hz]; group) fun o _ y _ c => w ⟨_, y, c⟩)
  have h2 : HasMultiplier₂ (conj o * t ^ b) 1 := one_mul (1 : ℤ_[p]ˣ) ▸ multiplier_Hm_mul (hasMultiplier_conj_one o) h1
  have H := fun T (h : ForallCommutingPairs T) => h p Y _ _ _ (multiplier_Hm_mul (hasMultiplier_conj_one y) (hasMultiplier_pow (hasMultiplier_pow hs a) (p ^ M))) (fun w => hq (((one_mul (_ : ℤ_[p]ˣ) ▸ w :).of_pow (pow_ne_zero M hp.1.ne_zero)).of_pow a0)) h2 c.symm (Pp_conj_mul y (ps.pow _)) (Pp_conj_mul o pt)
  obtain ⟨m, hm⟩ := H _ nm
  have e := (hm ⊤ isOpen_univ).symm.trans (H _ en)
  obtain ⟨n, n0, w⟩ := lf p Y _ h2.1 fun O cO => by
    obtain ⟨h, x, l, sf, B⟩ := exists_surface_generators_dual_basis Y cO.1
    have g := ((SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y O).2 h _ ⟨cO.1, x, fun _ => rfl, sf⟩).1
    let φ := (LinearMap.funLeft ℤ_[p] ℤ_[p] (Subtype.val ∘ x)).domRestrict (Submodule.span _ (PowerFixedForms p (conj o * t ^ b) O))
    have r := φ.range.finrank_quotient_add_finrank
    rw [LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero φ).2 fun v u => Subtype.ext (_root_.funext fun y => (B.z (mem_powerFixedForms_of_mem_span v.2).1 y).trans (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (congrFun u i)))),
      show Module.finrank _ (Submodule.span _ (PowerFixedForms p (conj o * t ^ b) O)) = _ from hm O cO.1, show m = Y.g - 1 by simp at e; omega, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at r
    have : ∀ i, ∃ n ≠ 0, l i ∘ ⇑((conj o * t ^ b) ^ (n : ℕ)) = l i := fun i => by
      obtain ⟨d, d0, u⟩ := Module.finrank_eq_zero_iff.1 (show Module.finrank ℤ_[p] (_ ⧸ φ.range) = 0 by omega) (φ.range.mkQ (l i ∘ Subtype.val ∘ x))
      obtain ⟨v, u⟩ := (Submodule.Quotient.mk_eq_zero _).1 u
      have u : ∀ y, v.1 y = d * l i y := fun y => by
        rw [B.z (mem_powerFixedForms_of_mem_span v.2).1, B.z (B.1 i).1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => (congrArg _ (congrFun u j)).trans (mul_left_comm _ _ _)
      exact (mem_powerFixedForms_of_mem_span v.2).2.imp fun n => And.imp_right fun f => _root_.funext fun y => mul_left_cancel₀ d0 ((u _).symm.trans ((congrFun f y).trans (u y)))
    choose n n0 hn using this
    refine ⟨∏ i, n i, Finset.prod_ne_zero_iff.2 fun i _ => n0 i, fun f u => _root_.funext fun y => (B.2 f u _).trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (B.2 f u y).symm)⟩
    obtain ⟨j, v⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    rw [v, pow_mul]
    exact congrArg (zC p · * _) (congrFun (comp_pow_eq_of_comp_eq (hn i) j) y)
  exact ⟨b * n, mul_ne_zero b0 n0, by rwa [pi, map_pow, map_mul, (pi _).1 ⟨o, rfl⟩, one_mul, ← map_pow, ← pow_mul, ← pi] at w⟩
end ProPGrothendieck.SO.C
