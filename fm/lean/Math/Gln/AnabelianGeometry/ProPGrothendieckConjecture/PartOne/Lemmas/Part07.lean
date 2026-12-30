import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Lemmas.Part09

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L
open PadicSections.B PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open PadicSections.G.ArtinSchreierPicard (OnK IsPrincipalDivisorOf)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
theorem aux_of_secondReductionStatement (mi : SecondReductionStatement₂) : ProPGrothendieck.MotivicMarkedExtensions.T1.Z.FixedClassOrdersAtSpecialPoint := by
  intro p _ F _ _ L v W s cv gw P un
  obtain ⟨κ, _, b, M, ⟨i, W'⟩, nj, hm, hP, hu, vs, -⟩ := exists_model_abs_sub_const_eq_max cv gw P un
  obtain ⟨c, c0, c1, J', hJ⟩ := mi p (Qb p) κ L b M ⟨i, W'⟩
  obtain ⟨S, eS⟩ := cv.1
  have vc := gw.2.1
  refine ⟨c, J' ∪ insert (algebraMap _ L c) (S.subtype (· ∈ L)), c0, by rwa [← nj], ?_⟩
  intro θ σ n a e f fL g gL hθ hJθ θf n0 hV hW
  have s0 : s ≠ 0 := fun o => by rw [o, map_zero] at vs; exact zero_ne_one vs
  have s0' : (⟨s, un.1⟩ : L) ≠ 0 := fun o => s0 (congrArg Subtype.val o)
  have z0 : e • f * g ^ n ≠ 0 := fun o => by
    rw [o, map_zero] at hW
    exact zpow_ne_zero a ((map_ne_zero W.valuation).2 s0) hW.symm
  have e0 : e ≠ 0 := fun o => z0 (by rw [o, zero_smul, zero_mul])
  have f0 : (⟨f, fL⟩ : L) ≠ 0 := fun o => z0 (by rw [show f = 0 from congrArg Subtype.val o, smul_zero, zero_mul])
  have g0 : (⟨g, gL⟩ : L) ≠ 0 := fun o => z0 (by rw [show g = 0 from congrArg Subtype.val o, zero_pow n0, mul_zero])
  obtain ⟨τ, on, hτ⟩ := exists_restrict_aut_of_fix_generators eS θ σ.toRingEquiv hθ fun z o =>
    hJθ ⟨z, eS ▸ subset_adjoin _ _ o⟩ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_subtype.2 o)))
  have σc : σ c = c := (algebraMap (Qb p) F).injective ((hθ c).symm.trans (hJθ (algebraMap _ L c) (Finset.mem_union_right _ (Finset.mem_insert_self _ _))))
  haveI : IsAlgClosed κ := b.ok.1.2.1
  have sc := (hM1 p (Qb p) κ L b M M.t (Or.inl rfl)).2.1
  choose cc hcc using fun i' => sc i' _ f0
  have dE : ∀ i', ∃ E, IsPrincipalDivisorOf (M.red i' (algebraMap _ L (cc i') * ⟨f, fL⟩)) E := fun i' =>
    ((curveLemma_CI1_Base κ (M.Fb i') (M.rd i').1).2.2.1 _ (residueExtendedByZero_ne_zero (R := M.R i') (hcc i'))).imp fun E h => ⟨residueExtendedByZero_ne_zero (hcc i'), h⟩
  choose E hE using dE
  obtain ⟨d, d0, gd, ed⟩ := hJ τ σ.toRingEquiv n ⟨f, fL⟩ on (fun x => by rw [nj, nj]; exact isom_bar σ x)
    (fun z o => Subtype.ext ((hτ z).trans (hJθ z (Finset.mem_union_left _ o)))) n0 (Subtype.ext ((hτ _).trans θf)) (kk_of_forall_valuation_eq_pow (isFunField_of_cv_empty cv) n0 f0 hV)
    (fun w => E w.1 w.2) fun i' => ⟨cc i', E i', hE i', fun _ => rfl⟩
  replace ed : ‖b.j c‖ ^ E i W' = ‖b.j d‖ ^ n := ed
  rw [nj, nj] at ed
  obtain ⟨cg, hcg⟩ := sc i _ g0
  obtain ⟨Eg, hEg⟩ := (curveLemma_CI1_Base κ (M.Fb i) (M.rd i).1).2.2.1 _ (residueExtendedByZero_ne_zero (R := M.R i) hcg)
  have us : (M.V i).valuation (⟨s, un.1⟩ : L) = 1 := (valuation_eq_one_iff_abs_eq_one hm _).2 vs
  have q1 := (valuation_residue_eq_zpow_iff (R := M.R i) hP (hcc i) us _).1 ((hE i).2 W' _ hu)
  have q2 := (valuation_residue_eq_zpow_iff (R := M.R i) hP hcg us _).1 (hEg W' _ hu)
  have tr := valuation_isEquiv_comap_of_mem_iff (e := algebraMap L F) (U := W.comap (algebraMap L F)) (V := W) fun _ => Iff.rfl
  have q3 : (W.comap (algebraMap L F)).valuation (e • ⟨f, fL⟩ * ⟨g, gL⟩ ^ n) = (W.comap (algebraMap L F)).valuation (⟨s, un.1⟩ : L) ^ a := by
    rw [← map_zpow₀]
    refine tr.val_eq.2 ?_
    rw [Valuation.comap_apply, Valuation.comap_apply, map_zpow₀, map_zpow₀]; exact hW
  have l : W.comap (algebraMap L F) ≤ M.V i := fun a o => (hm a).2 (P.1 _ o)
  have u3 : (M.V i).valuation (e • ⟨f, fL⟩ * ⟨g, gL⟩ ^ n : L) = 1 := by
    have := valuation_eq_one_of_le_valuationSubring l (show (W.comap (algebraMap L F)).valuation ((e • ⟨f, fL⟩ * ⟨g, gL⟩ ^ n : L) * ((⟨s, un.1⟩ : L) ^ a)⁻¹) = 1 by
      rw [map_mul, map_inv₀, map_zpow₀, q3, mul_inv_cancel₀ (zpow_ne_zero _ ((map_ne_zero _).2 s0'))])
    rwa [map_mul, map_inv₀, map_zpow₀, us, one_zpow, inv_one, mul_one] at this
  have id : algebraMap _ L (cc i * cg ^ n * e⁻¹) * (e • ⟨f, fL⟩ * ⟨g, gL⟩ ^ n) = (algebraMap _ L (cc i) * ⟨f, fL⟩) * (algebraMap _ L cg * ⟨g, gL⟩) ^ n := by
    rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_inv₀]
    linear_combination (algebraMap _ L (cc i) * algebraMap _ L cg ^ n * ⟨f, fL⟩ * ⟨g, gL⟩ ^ n) * inv_mul_cancel₀ ((map_ne_zero (algebraMap (Qb p) L)).2 e0)
  have uδ := congrArg (M.V i).valuation id
  rw [Valuation.map_mul, u3, mul_one, Valuation.map_mul, hcc i, Valuation.map_pow, hcg, one_pow, mul_one] at uδ
  have nδ : ‖cc i * cg ^ n * e⁻¹‖ = 1 := (vc _).symm.trans ((valuation_eq_one_iff_abs_eq_one hm _).1 uδ)
  have δ0 : cc i * cg ^ n * e⁻¹ ≠ 0 := norm_ne_zero_iff.1 (nδ ▸ one_ne_zero)
  have aδ : (W.comap (algebraMap L F)).valuation (algebraMap _ L (cc i * cg ^ n * e⁻¹)) = 1 :=
    (valuation_eq_one_iff_mem_and_inv_mem₃ _ ((map_ne_zero _).2 δ0)).2 ⟨P.2.2.1 _ nδ.le, by rw [← map_inv₀]; exact P.2.2.1 _ (by rw [norm_inv, nδ, inv_one])⟩
  have ha := congrArg (W.comap (algebraMap L F)).valuation id
  rw [Valuation.map_mul, aδ, one_mul, q3, Valuation.map_mul, q1, Valuation.map_pow, q2, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ ((map_ne_zero _).2 s0')] at ha
  have s1 : (W.comap (algebraMap L F)).valuation (⟨s, un.1⟩ : L) < 1 := by
    rw [valuation_lt_one_iff_inv_notMem _ s0']; exact (valuation_lt_one_iff_inv_notMem W s0).1 un.2.1
  replace ha := zpow_right_injective₀ (zero_lt_iff.2 ((map_ne_zero _).2 s0')) s1.ne ha
  refine ⟨d * c ^ Eg W', by rw [map_mul, map_zpow₀, σc, show σ d = d from gd], ?_⟩
  rw [ha, zpow_add₀ (norm_ne_zero_iff.2 c0), ed, norm_mul, mul_pow, norm_zpow, zpow_mul, zpow_natCast]
end ProPGrothendieck.PlaceModelReduction.L
