import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part34
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part26

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N ProPGrothendieck.CurveTowers.U.W Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {v : AbsoluteValue Ω ℝ} {L : LimitField₂ p v} {ι : ℕ → T.KK →ₐ[Qb p] Ω}
theorem exists_derivation_of_towerLimit (A : ℕ → IntermediateField (Qb p) T.KK) (θ : ℕ → Derivation (Qb p) T.KK T.KK) {R : ℝ} {η : ℕ → ℝ} (hη : Tendsto η L.F (nhds 0))
    (h : ∀ᶠ a in L.F, ∀ z ∈ A a, θ a z ∈ A a ∧ v (ι a (θ a z)) ^ p ^ a ≤ R * v (ι a z) ^ p ^ a ∧ v (ι a ((θ a)^[p] z - θ a z)) ^ p ^ a ≤ η a * v (ι a z) ^ p ^ a) :
    ∃ (M : Subfield L.K) (D : Derivation ℤ M M), (∀ m, ‖(D m).1‖ ≤ R * ‖m.1‖ ∧ D^[p] m = D m) ∧ (∀ (f : ℕ → T.KK) k, (∀ᶠ a in L.F, f a ∈ A a) → IsTowerLimit L ι f k → ∃ m : M, m.1 = k ∧ IsTowerLimit L ι (fun a => θ a (f a)) (D m)) ∧
      ∀ (f : ℕ → T.KK) k, (∀ᶠ a in L.F, f a ≠ 0 ∧ f a ∈ A a) → IsTowerLimit L ι (fun a => θ a (f a) / f a) k → ∃ g : M, g.1 = k ∧ (intEndomorphismOfElement D g ^ p) 1 = g := by
  let G (f : ℕ → T.KK) (k : L.K) : Prop := (∀ᶠ a in L.F, f a ∈ A a) ∧ IsTowerLimit L ι f k
  have add {f g k l} (o : G f k) (q : G g l) : G (f + g) (k + l) := ⟨(o.1.and q.1).mono fun a r => add_mem r.1 r.2, o.2.add q.2⟩
  have sub {f g k l} (o : G f k) (q : G g l) : G (f - g) (k - l) := ⟨(o.1.and q.1).mono fun a r => sub_mem r.1 r.2, o.2.sub q.2⟩
  have mul {f g k l} (o : G f k) (q : G g l) : G (f * g) (k * l) := ⟨(o.1.and q.1).mono fun a r => mul_mem r.1 r.2, o.2.mul q.2⟩
  have one : G 1 1 := ⟨.of_forall fun a => one_mem _, .of LimitField₂.hasLimitInField_one⟩
  have zero : G 0 0 := ⟨.of_forall fun a => zero_mem _, .of LimitField₂.hasLimitInField_zero⟩
  have bd {f k} (o : G f k) : ∃ l, G (fun a => θ a (f a)) l ∧ ‖l‖ ≤ R * ‖k‖ := by
    have q := (h.and o.1).mono fun a r => r.1 _ r.2
    have n := (LimitField₂.HasLimitInField.nrm o.2).const_mul R
    obtain ⟨l, hl, -⟩ := LimitField₂.exists_hasLimitInField_norm_le (L := L) (a := fun a => ι a (θ a (f a))) ((q.and (n.eventually (ge_mem_nhds (lt_add_one _)))).mono fun a r => r.1.2.1.trans r.2)
    exact ⟨l, ⟨q.mono fun a r => r.1, hl⟩, le_of_tendsto_of_tendsto hl.nrm n (q.mono fun a r => r.2.1)⟩
  let M : Subfield L.K :=
    { carrier := {k | ∃ f, G f k}
      mul_mem' := fun ⟨_, o⟩ ⟨_, q⟩ => ⟨_, mul o q⟩
      one_mem' := ⟨_, one⟩
      add_mem' := fun ⟨_, o⟩ ⟨_, q⟩ => ⟨_, add o q⟩
      zero_mem' := ⟨_, zero⟩
      neg_mem' := fun ⟨_, o⟩ => ⟨_, zero_sub (_ : L.K) ▸ sub zero o⟩
      inv_mem' := fun k ⟨f, o⟩ => by
        by_cases k0 : k = 0
        · exact ⟨_, by rwa [k0, inv_zero]⟩
        · exact ⟨1 / f, o.1.mono fun a r => div_mem (one_mem _) r, one_div k ▸ one.2.div o.2 k0⟩ }
  choose F hF using fun m : M => m.2
  choose d hd hn using fun m : M => bd (hF m)
  have key {f} {m : M} (o : G f m) : G (fun a => θ a (f a)) (d m) := by
    obtain ⟨l, hl, n⟩ := bd (sub o (hF m))
    rw [sub_self, norm_zero, mul_zero, norm_le_zero_iff] at n
    have := add hl (hd m)
    rw [n, zero_add] at this
    convert this using 1
    ext a; simp
  let D : Derivation ℤ M M := .mk' (AddMonoidHom.mk' (fun m => (⟨d m, _, hd m⟩ : M)) fun m n => Subtype.ext
    ((key (m := m + n) (add (hF m) (hF n))).2.uq (((hd m).2.add (hd n).2).cg (.of_forall fun a => by simp)))).toIntLinearMap fun m n => Subtype.ext
    ((key (m := m * n) (mul (hF m) (hF n))).2.uq ((((hF m).2.mul (hd n).2).add ((hF n).2.mul (hd m).2)).cg (.of_forall fun a => by simp)))
  have key' {f} {m : M} (o : G f m) : G (fun a => θ a (f a)) (D m).1 := key o
  have hn' m : ‖(D m).1‖ ≤ R * ‖m.1‖ := hn m
  clear_value D
  refine ⟨M, D, fun m => ⟨hn' m, Subtype.ext (sub_eq_zero.1 ?_)⟩, fun f k o q => ⟨⟨k, f, o, q⟩, rfl, (key' (m := ⟨k, f, o, q⟩) ⟨o, q⟩).2⟩, fun f k o q => ?_⟩
  · have it n : G (fun a => (θ a)^[n] (F m a)) (D^[n] m).1 := by
      induction n with
      | zero => exact hF m
      | succ n ih => simpa only [Function.iterate_succ_apply'] using key' ih
    refine (sub (it p) (it 1)).2.uq (LimitField₂.hasLimitInField_zero_of_tendsto (squeeze_zero' (.of_forall fun a => by positivity) ((h.and (hF m).1).mono fun a r => (r.1 _ r.2).2.2) ?_))
    simpa using hη.mul (LimitField₂.HasLimitInField.nrm (hF m).2)
  · have o' : G _ k := ⟨(h.and o).mono fun a r => div_mem (r.1 _ r.2.2).1 r.2.2, q⟩
    refine ⟨⟨k, _, o'⟩, rfl, Subtype.ext (sub_eq_zero.1 ?_)⟩
    have it n : G (fun a => (θ a)^[n] (f a) / f a) ((intEndomorphismOfElement D ⟨k, _, o'⟩ ^ n) 1).1 := by
      have cg {f g k} (o : G f k) (e : ∀ᶠ a in L.F, f a = g a) : G g k := ⟨(o.1.and e).mono fun a r => r.2 ▸ r.1, o.2.cg e⟩
      induction n with
      | zero => exact cg one (o.mono fun a r => (div_self r.1).symm)
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, intEndomorphismOfElement_apply]
        refine cg (add (key' ih) (mul o' ih)) (o.mono fun a r => ?_)
        have := r.1
        simp only [Function.iterate_succ_apply', Pi.add_apply, Pi.mul_apply, Derivation.leibniz_div, smul_eq_mul]
        field_simp; ring
    refine (sub (it p) o').2.uq (LimitField₂.hasLimitInField_zero_of_tendsto (squeeze_zero' (.of_forall fun a => by positivity) ((h.and o).mono fun a r => ?_) hη))
    rw [Pi.sub_apply, ← sub_div, map_div₀, map_div₀, div_pow, div_le_iff₀ (pow_pos (v.pos ((map_ne_zero _).2 r.2.1)) _)]
    exact (r.1 _ r.2.2).2.2
theorem isSmoothWithCoordinate_smul {F : Type} [Field F] [Algebra (Qb p) F] {w : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {A s} {c : Qb p} (c0 : c ≠ 0) (h : IsSmoothWithCoordinate w D A s) : IsSmoothWithCoordinate w (c • D) A s :=
  ⟨h.1, h.2.1, h.2.2.1, smul_ne_zero c0 h.2.2.2.1, fun a o => ⟨A.smul_mem (h.2.2.2.2 a o).1, by
    simp only [Derivation.smul_apply, Algebra.smul_def, map_mul, mul_left_comm (w a)]
    exact mul_le_mul_of_nonneg_left (h.2.2.2.2 a o).2 (w.nonneg _)⟩⟩
theorem logForm_eq_deriv_pow_div (e : El T) (α : ℕ → Qb p) (y : ℕ → T.KK) {a} (h : y a ≠ 0) : lf e α y a = ((α a)⁻¹ • e.D) (y a ^ p) / y a ^ p := by
  rw [lf, Derivation.smul_apply, smul_div_assoc, Derivation.leibniz_pow]; congr 1
  rw [nsmul_eq_mul, smul_eq_mul, ← pow_sub_one_mul hp.1.ne_zero (y a)]; field_simp
theorem l6_main (lu : CurveTowers.T.K.SmoothLayersFormModPower) (l1 : W.L1) (uc : N.ConstantsAndShiftsAreRoots) (l2 : L2) (l3 : L3) (tp : W.DerivationPthPower) (ld : V.NormedFieldAuxiliaryLemma) : L6 := by
  intro p hp Ω _ _ _ v p2 na hv Y T t t' e ζ α L ι₀ ab ok hζ hα k ε hε
  obtain ⟨C, F⟩ := exists_limitFieldProperties_of l1 uc l2 p Ω v p2 na hv Y T t t' e ζ α L ι₀ ab ok hζ hα
  obtain ⟨ι, G⟩ := F.ge
  obtain rfl : ε = fun i => uu t t' e α L k (e.E i) := funext fun i => LimitField₂.HasLimitInField.uq (hε i) (F.pt (F.apE k i)).1
  obtain ⟨Gk, C₀, hC₀⟩ := (l2 p Ω v p2 na hv Y T t t' e ζ α L ι₀ ab ok hζ hα).2 ι k G
  obtain ⟨s₀, hs₀⟩ := hα.1
  choose z hz using fun a => ((lu p Y T _ e.D ζ ⊤ s₀ (isNonarchimedean_comp_and_apply_algebraMap na hv ι₀).1 (isNonarchimedean_comp_and_apply_algebraMap na hv ι₀).2 hζ hs₀).2.2.2 (t.comp (⊤ : Subgroup _).subtype) (a + 1) (ab.2.1.comp continuous_subtype_val)).1
  have hl := ((l3 p Ω v p2 na hv Y T t t' e ζ α L ι₀ ab ok hζ hα k z).1 hz).2 ι G
  obtain ⟨hx, -, on, xC⟩ := F.xy G k
  obtain ⟨R, hR⟩ := (Set.toFinite {1, C₀, ‖XX t t' e α L k ι‖, ‖LimitCoordinate t t' e α L k ι‖, ‖uu t t' e α L k (e.E 1)‖, ‖uu t t' e α L k (e.E 2)‖}).bddAbove
  simp only [mem_upperBounds, Set.forall_mem_insert] at hR
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hR
  have q2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.1.two_le
  obtain ⟨M, D, d1, d2, d3⟩ := exists_derivation_of_towerLimit (L := L) (ι := ι) (fun a => fx _ T.af (TowerLevelSubgroup t t' a k)) (fun a => (α a)⁻¹ • e.D) (R := R) (η := fun a => (3 / 4) ^ p ^ a * R ^ (2 * p))
    (by simpa using ((((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).comp (tendsto_pow_atTop_atTop_of_one_lt hp.1.one_lt)).mono_left L.le).mul_const (R ^ (2 * p))))
    ((Gk.2.and (hC₀.and hl)).mono fun a ⟨⟨s, hs⟩, o, q⟩ b hb => by
      have S := isSmoothWithCoordinate_smul (inv_ne_zero (F.a0 a)) hs
      obtain ⟨B, hB⟩ : ∃ B, B = max 1 (v (ι a (((α a)⁻¹ • e.D) s))) := ⟨_, rfl⟩
      have b1 : 1 ≤ B := hB ▸ le_max_left _ _
      have b2 : v (ι a (((α a)⁻¹ • e.D) s)) ≤ B := hB ▸ le_max_right _ _
      have b3 : B ^ p ^ a ≤ R := by
        rcases max_choice 1 (v (ι a (((α a)⁻¹ • e.D) s))) with r | r <;> rw [hB, r]
        · rwa [one_pow]
        · rw [Derivation.smul_apply, map_smul, Algebra.smul_def, map_mul, hv, norm_inv, inv_mul_eq_div]
          exact (o.1 s hs).trans r2
      have u := tp p _ _ _ _ p2 (isNonarchimedean_comp_and_apply_algebraMap na hv (ι a)).1 (isNonarchimedean_comp_and_apply_algebraMap na hv (ι a)).2 s (z a ^ p) (tower_mem_fixedField_iff₂.2 fun d hd => (af_kummer_generator_action hζ (hz a) d).2.1 (mem_lv_iff_pow_dvd.1 hd).1) (3 / 4) B S b1 b2
        ((inv_anti₀ two_pos q2).trans (by norm_num)) (by norm_num) (by
          rw [← logForm_eq_deriv_pow_div e α z (hz a).1]
          refine le_of_sq_le_sq (show v (ι a _) ^ 2 ≤ _ from ?_) (by norm_num)
          nlinarith [sq_nonneg (v (ι a (lf e α z a - 1)))]) b hb
      refine ⟨(S.2.2.2.2 b hb).1, (pow_le_pow_left₀ (v.nonneg _) ((S.2.2.2.2 b hb).2.trans (mul_le_mul_of_nonneg_left b2 (v.nonneg _))) _).trans ?_, (pow_le_pow_left₀ (v.nonneg _) u _).trans ?_⟩
      · rw [mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right b3 (by positivity)
      · rw [mul_pow, mul_pow, ← pow_mul B, mul_comm (2 * p), pow_mul B]
        exact mul_le_mul_of_nonneg_right (by gcongr) (by positivity))
  have hC : ∀ c ∈ C, ∃ m, M.subtype m = c ∧ D m = 0 := fun c h => ((F.mem c).1 h).elim fun f o =>
    (d2 _ c (.of_forall fun a => IntermediateField.algebraMap_mem _ (f a)) (isTowerLimit_algebraMap_iff.2 o)).imp fun m r => ⟨r.1, Subtype.ext (r.2.uq (.of LimitField₂.hasLimitInField_zero))⟩
  obtain ⟨x, x1, x2⟩ := d2 _ _ (.of_forall fun a => (coordinates_mem_fixedField_level ab ok a k).1) hx
  obtain ⟨y, y1, -⟩ := d2 _ _ (.of_forall fun a => (coordinates_mem_fixedField_level ab ok a k).2) (F.xy G k).2.1
  have dx : D x = 2 * y := by
    rw [two_mul]
    refine Subtype.ext (x2.uq (y1.symm ▸ (F.xy G k).2.1 |> fun o : IsTowerLimit L ι (ys t t' e α k) y.1 => (o.add o).cg (.of_forall fun a => ?_)))
    have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective
    simp only [xs, ys, El.y, Pi.add_apply, ← smul_add, add_halves, Derivation.smul_apply, Derivation.map_smul, smul_smul]
    congr 1; ring
  have n2 : (2 : L.K) ≠ 0 := Ring.two_ne_zero (by rwa [ringChar.eq L.K p])
  rw [← x1] at xC r3
  rw [← y1] at r4
  rw [← x1, ← y1] at on
  have c i := (F.ptC (F.apE k i)).1
  refine ⟨isAlgebraic_closure_div_of_iterate_eq (j := M.subtype) ld F.alg hC n2 on xC dx hp.1.one_lt rfl (c 1) (c 2) fun m => (d1 m).2, R ^ p, fun V f u w b ap hf hu hw hb => ?_⟩
  obtain rfl := LimitField₂.HasLimitInField.uq hu (F.pt ap).1
  obtain rfl := LimitField₂.HasLimitInField.uq hw (F.pt ap).2
  obtain ⟨g, g1, g2⟩ := d3 (fun a => f a ^ p) _ (hf.mono fun a r => ⟨pow_ne_zero _ r.1, r.2⟩) (((F.fs G ap).add (hb.2 ι G)).cg (hf.mono fun a r => by rw [add_sub_cancel, logForm_eq_deriv_pow_div e α f r.1]))
  rw [← x1, ← y1] at g1
  have m i : _ ∈ Subfield.closure (Set.range fun i => uu t t' e α L k V - uu t t' e α L k (e.E i)) := Subfield.subset_closure ⟨i, rfl⟩
  have m0 := m 0
  simp only [(F.eE k).1, sub_zero] at m0
  exact isAlgebraic_two_pole_constant_and_near_int (j := M.subtype) ld F.alg hC n2 on xC dx r1 r3 r4 r5 (r6 _ rfl) (fun m => (d1 m).1) (F.onp ap) ((F.mem b).2 hb.1) g1 g2
    (Subfield.closure_le.2 (Set.range_subset_iff.2 fun i => sub_mem (F.ptC ap).1 (c i))) (by simpa using sub_mem m0 (m 1)) (by simpa using sub_mem m0 (m 2)) m0
end ProPGrothendieck.CurveTowers.U.M
namespace ProPGrothendieck.CurveTowers.U
theorem l6_of (lu : T.K.SmoothLayersFormModPower) (_ : W.W2) (_ : W.W3) (_ : W.W5) (_ : W.BestShiftCoordinate) (_ : W.EllipticPeriodsLemma) (_ : W.SizesBecomeSmall) (_ : W.OneStepIsFrobenius) (l1 : W.L1) (uc : N.ConstantsAndShiftsAreRoots) (l2 : M.L2) (l3 : M.L3) (tp : W.DerivationPthPower) (ld : V.NormedFieldAuxiliaryLemma) : M.L6 :=
  M.l6_main lu l1 uc l2 l3 tp ld
end ProPGrothendieck.CurveTowers.U
