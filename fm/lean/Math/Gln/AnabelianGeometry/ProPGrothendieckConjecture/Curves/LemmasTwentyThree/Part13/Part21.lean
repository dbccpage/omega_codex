import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part56
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part40
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part12

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.A.H (mem_of_valuation_lt_one div_mem_of_valuation_le₂ valuation_le_of_div_mem mem_and_inv_mem_of_valuation_eq_one valuation_mul_lt_one_of_lt_one_of_mem₂ algebraMap_mem_of_place valuation_lt_one_iff_value_eq_zero)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
theorem d0_pt (ku : A.P.OrdinaryKummerFormExists) (bf : CuspidalFrameLemma) (p0 : P0) : ForAllRetractedTowers fun p _ Y T v D x ζ _ _ S V t => ∃ W₀ : ValuationSubring T.KK, IsSpecialFibrePoint₂ p v W₀ ∧ PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W₀ (V 0) ∧ ∀ s, IsParameterAt (fx (Qb p) T.af ⊤) W₀ s → v s = 1 →
    (∀ U : OpenSubgroup Y.Q, DistinguishedElements T v ⊆ U → IsParameterAt (fx (Qb p) T.af U) W₀ s) ∧ ∃ (τ : (⊤ : Subgroup Y.Q) →* Multiplicative ℤ_[p]) (m : T.KK), ClassKillsSubgroup t.range τ ∧ (∀ i q (d : (⊤ : Subgroup Y.Q)), d = cu S i q → τ d = 1) ∧
      IsLeadApproximation T v D ζ τ m 1 ∧ v m = 1 ∧ ∃ κ : Qb p, ∃ h ∈ fx (Qb p) T.af ⊤, W₀.valuation (h - 1) < 1 ∧ v (m - κ • (h * D s)) < ‖κ‖ := by
  intro p hp Y T v D x fl na cv xm dx ζ γ r S V z mk t re tk
  obtain ⟨X, A, f, ρ, C, ok, gv, mA, f0, -, sρ, -, eq, lf, pw, lu⟩ := p0 p Y T v D x fl na cv xm dx ζ γ r S V z mk
  have w := (gv.1 0).1
  obtain ⟨W, pt, mW, sz⟩ := pw _ w
  have gd := mk.2.2.2.1
  have fA : ∀ {U : Subgroup Y.Q} {a}, DistinguishedElements T v ⊆ U → a ∈ fx (Qb p) T.af U → v a ≤ 1 → a ∈ A := fun l m o => (mA _).2 ⟨o, fun d q => (tower_mem_fixedField_iff T _ _).1 m d (l q)⟩
  have v1 : ∀ a : A, f a ≠ 0 → v a = 1 := fun a n => ((mA a).1 a.2).1.eq_of_not_lt (mt (f0 a).2 n)
  have iv : ∀ b : A, f b ≠ 0 → ∃ c : A, c.1 = b.1⁻¹ ∧ f c = (f b)⁻¹ := fun b n =>
    ⟨⟨_, (mA _).2 ⟨by rw [map_inv₀, v1 b n, inv_one], fun d q => by rw [map_inv₀, ((mA b).1 b.2).2 d q]⟩⟩, rfl, eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← map_one f]; exact congrArg f (Subtype.ext (inv_mul_cancel₀ fun o => n (by rw [show b = 0 from Subtype.ext o, map_zero]))))⟩
  have dv : ∀ a b : A, f b ≠ 0 → (a.1 / b.1 ∈ W ↔ f a / f b ∈ C 0) := fun a b n => (iv b n).elim fun c o => by rw [div_eq_mul_inv, div_eq_mul_inv, ← o.1, ← o.2, ← map_mul]; exact mW (a * c)
  have lt : ∀ a : A, W.valuation a.1 < 1 ↔ (C 0).valuation (f a) < 1 := fun a => (em (f a = 0)).elim (fun o => iff_of_true (valuation_lt_one_of_point_of_abv_lt_one pt ((f0 a).1 o)) (by simp [o])) fun n => (iv a n).elim fun c o => by
    rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← o.1, ← o.2, mW, or_iff_right n, or_iff_right fun z => by simpa [z] using v1 a n]
  refine ⟨W, pt, sz.2 ⟨1, by rw [map_one, one_smul]⟩, fun s un s1 => ?_⟩
  lift s to A using fA (Set.subset_univ _) un.1 s1.le
  have s0 : f s ≠ 0 := mt (f0 s).1 s1.not_lt
  have fx' : ∀ a : A, a.1 ∈ fx (Qb p) T.af ⊤ → X.IsFixedBySubgroup₆ ⊤ (f a) := fun a m => sρ.forall.2 fun d _ => ((eq a a).1 d ((tower_mem_fixedField_iff T _ _).1 m d trivial).symm).symm
  obtain ⟨⟨_, u⟩, ev, -⟩ := (CurveTowers.S.p1_holds p X ⊤ hp.1 ok).1 _ w
  obtain ⟨a, m, rfl⟩ := (lf _).1 u.2.1
  have pa : X.IsParameterAtPlace (C 0) (f s) := ⟨w, fx' s un.1, (lt s).1 un.2.1, fun b o => (u.2.2.2 b o).trans (valuation_le_of_div_mem ((dv a s s0).1 ((W.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (un.2.2 a m ((lt a).2 u.2.2.1)) zero_le))) s0)⟩
  refine ⟨fun U l => ⟨(tower_mem_fixedField_iff T _ _).2 fun d _ => (tower_mem_fixedField_iff T _ _).1 un.1 d trivial, un.2.1, fun b q o => ?_⟩, ?_⟩
  · lift b to A using fA l q (pt.1 b (mem_of_valuation_lt_one o))
    have := (W.valuation_le_one_iff _).2 ((dv b s s0).2 (div_mem_of_valuation_le₂ (pa.2.2.2 _ ((lt b).1 o))))
    rwa [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 fun z => by simp [z] at s1)] at this
  obtain ⟨μ, lm, n⟩ := (CurveTowers.S.p2_of CurveTowers.S.p1_holds p X ⊤ hp.1 ok).2.2 _ _ pa
  obtain ⟨b, rfl, -, l, -, ld, k⟩ := lu ⟨⊤, Subgroup.normal_top⟩ μ (Set.subset_univ _) ⟨lm.1.imp fun _ u => ⟨fun δ _ => u.1 δ trivial, u.2⟩, fun W _ => lm.2 W⟩
  obtain ⟨b', m', e'⟩ := (lf (f b)).1 (lm.1.elim fun g o δ q => by rw [o.2, smul_div₀', ← ok.2.2.2.2.2.1, o.1 δ q])
  obtain ⟨c, hc⟩ := ev _ (mem_and_inv_mem_of_valuation_eq_one n).1
  obtain ⟨κ', κ, k1, k2⟩ := (lf _).2.1 ⟨c, rfl⟩
  have sm := gd.1.2.2.2.2 s un.1
  obtain ⟨ds, d1⟩ : ∃ ds : A, ds.1 = D s := ⟨⟨_, fA (Set.subset_univ _) sm.1 (by simpa [s1, dx] using sm.2)⟩, rfl⟩
  have d2 := (eq s ds).2 d1
  have c0 : algebraMap _ X.E c ≠ 0 := (map_ne_zero _).2 (mt (valuation_lt_one_iff_value_eq_zero (algebraMap_mem_of_place w) hc).2 n.not_lt)
  have d0 : X.d (f s) ≠ 0 := fun o => by simp [o] at n
  have g0 : f (κ' * ds) ≠ 0 := by rw [map_mul, k2, d2]; exact mul_ne_zero c0 d0
  obtain ⟨g, g1, g2⟩ := iv _ g0
  let t' : (⊤ : Subgroup Y.Q) →* (⊤ : Subgroup Y.Q) := (t.comp (Subgroup.subtype _)).codRestrict _ fun _ => trivial
  have ct : Continuous (l.comp t') := ld.1.comp ((re.2.1.1.comp continuous_subtype_val).subtype_mk _)
  have t1 : ∀ d : (⊤ : Subgroup Y.Q), t d = 1 → l.comp t' d = 1 := fun d o => (congrArg l (Subtype.ext o)).trans l.map_one
  have L := Ld_div_sub na cv z (O := ⊤) gd.1 ld (((ku p Y T v D ζ t x na cv z (mk.1 ▸ re.2.1) (bf p Y T v D x fl na cv xm dx ζ γ r S V z mk).1 (Set.ext_iff.1 tk) gd.1 dx ⊤ _ x 0 ct gd.1).2 1).2 t1 one_pos)
  rw [sub_zero] at L
  refine ⟨_, b, ⟨le_top, L.1, fun d ⟨y, o⟩ => div_eq_one.2 (congrArg l (Subtype.ext (show d.1 = t d.1 by rw [← o, re.2.1.2.1])))⟩, fun i q d o => div_eq_one.2 (((k i q d o).2 (not_not.2 (lm.2 _))).trans (t1 d (o ▸ re.2.2.1 i q)).symm), L, v1 b fun o => by simp [o] at n,
    κ, (b' * g).1, mul_mem m' (by rw [g1, Subring.coe_mul, k1, d1]; exact inv_mem (mul_mem (_root_.algebraMap_mem _ κ) sm.1)), (lt (b' * g - 1)).2 ?_, ?_⟩
  · rw [map_sub, map_mul, map_one, g2, e', map_mul, k2, d2]
    convert valuation_mul_lt_one_of_lt_one_of_mem₂ hc (algebraMap_mem_of_place w c⁻¹) using 2
    rw [map_inv₀]; field_simp
  rw [← cv, Algebra.smul_def, ← k1, v1 κ' (k2 ▸ c0), ← d1]
  refine (f0 (b - κ' * (b' * g * ds))).1 ?_
  rw [mul_left_comm, map_sub, map_mul, map_mul f b', g2, e', inv_mul_cancel_right₀ g0, sub_self]
end ProPGrothendieck.CurveTowers.W
