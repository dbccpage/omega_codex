import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.TrivialModuleCorrespondence
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.Lattice
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.Group
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.DualThetaLift
open Matrix Ch ArtinAllFields.Cx Lc Topology
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)}
variable {a : GA K n × GA K 1} {y : MatrixRowPair n K} {z : AdelicLatticeSpace p n S × MatrixRowPair n K} {φ : (Fin n → Af K) → R}
attribute [-simp] coe_units_inv
namespace AmalgamCorrespondence

@[local simp] theorem stack_last (y : MatrixRowPair n K) : stack y (.last n) = y.2 := Fin.lastCases_last (motive := fun _ => Fin n → Af K)

@[local simp] theorem stack_cast (y : MatrixRowPair n K) (i : Fin n) : stack y i.castSucc = y.1 i := Fin.lastCases_castSucc (motive := fun _ => Fin n → Af K) i

theorem stack_mul (y : MatrixRowPair n K) (g : Mat K n n) : stack y * g = stack (y.1 * g, y.2 ᵥ* g) :=
  Matrix.ext fun i j => by cases i using Fin.lastCases <;> simp [mul_apply, vecMul, dotProduct]

theorem levi_stack (m : GA K n × GA K 1) (y : MatrixRowPair n K) : (levi m).val * stack y = stack (m.1.val * y.1, m.2.val 0 0 • y.2) :=
  Matrix.ext fun i j => by cases i using Fin.lastCases <;> simp [mul_apply, Fin.sum_univ_castSucc]

theorem smul_stack (e : Af K) (y : MatrixRowPair n K) : e • stack y = stack (e • y.1, e • y.2) := Matrix.ext fun i j => by cases i using Fin.lastCases <;> simp

theorem row_smul (m : Mat K 1 1) (w : Fin n → Af K) : replicateRow (Fin 1) (m 0 0 • w) = m * replicateRow (Fin 1) w :=
  Matrix.ext fun i j => by simp [mul_apply, Subsingleton.elim i 0]

theorem row_iff {w} : IntOff S (a.2⁻¹.val * replicateRow (Fin 1) w * a.1.val) ↔ w ∈ ParabolicAmalgam.latticeOffS S (Blk.ad false a) := by
  rw [← row_smul, ← replicateRow_vecMul, ParabolicAmalgam.mem_latt_iff_inv_mulVec_mem, ← map_inv, Blk.val_ad]
  simp only [IntOff, replicateRow_apply]
  simp [ParabolicAmalgam.idem_mem, smul_vecMul, smul_mulVec, mulVec_transpose]

theorem quotientKernelSection_mk (a₁ : GA K n) : quotientKernelSection X S a φ (a₁, y) = zetaCorrespondence₃ X S a.1 1 (a₁, y.1) * eps p X.P R (X.cls (onS S y.1)) *
    (if IntOff S (a.2⁻¹.val * replicateRow (Fin 1) y.2 * a₁.val) then 1 else 0) * φ (slope S y) := by
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (lat p n S) a₁
  simp only [quotientKernelSection, e, stdTest_off, Units.val_mul, ← Matrix.mul_assoc, intOff_right u.2]

theorem quotientKernelSection_ne (h : quotientKernelSection X S a φ z ≠ 0) : z.2.1 ∈ invOn n S ∧ IntOff S (a.1⁻¹.val * z.2.1 * z.1.out.val) :=
  mem_invOn_of_zsec_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h)))

theorem mv_ofMirror (γ) (g : AmalgamFibre.Aff n K) : (big n R X).mv (Grp.ofMirror (γ, g)) y =
    (X.mvMat (γ, g.m.1) y.1, Kron.pt X.P g.t ᵥ* X.mvMat (γ, g.m.1) y.1 + (X.emb g.m.2).val 0 0 • (y.2 ᵥ* (X.emb γ)⁻¹.val)) := by simp [shift, act_onW]

theorem mirrorLattices_mk (x) (a₁ : GA K n) : mirrorLattices X S true x (a₁, y) = thetaLat X S (.plain (levi (x.v.g, x.u))) (a₁, stack (y.1, y.2 - shift X x.t 0 y.1)) := by
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (lat p n S) a₁
  simp only [mirrorLattices, e]
  exact thetaLat_lat X _ (a₁, _) u.2

theorem mirrorLattices_move (b) (x : AmalgamFibre.AmalgamVertex n K) (γ g) : mirrorLattices X S b (x.move g) ((big n R X).mvPt X S (Grp.ofMirror (γ, g)) z) = X.latAct γ (mirrorLattices X S b x z) := by
  cases b
  · exact zl_smul_eq_latAct (z := (z.1, z.2.1)) (γ, g.m.1) x.v
  obtain ⟨M, y⟩ := z
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective M
  refine (mirrorLattices_mk _ (X.emb γ * a)).trans ?_
  rw [mirrorLattices_mk, latAct_apply, ← thetaLat_move X _ _ _ (levi g.m), emb_levi, levi_stack, stack_mul, mv_ofMirror]
  refine congrArg₂ _ (show _ = Vx.map _ _ _ by ext1 <;> simp [Vx.plain, ← map_mul, Prod.mul_def, show (g.m.1 • x.v).g = g.m.1 * x.v.g from rfl])
    (congrArg (fun w => (_, stack (_, w))) ?_)
  simp [shift, Kron.pt_add, pt_onRat, act_onW, add_vecMul, sub_vecMul, smul_vecMul, smul_sub, Side.mvMat, mul_assoc]

variable (X S) in
def rel : Bool → AmalgamFibre.AmalgamVertex n K → (Fin n → Af K) → Set (GA K n)
  | true, x, w => thetaLat X S (.plain (levi (x.v.g, x.u))) (1, stack (1, w - Kron.pt X.P x.t))
  | false, x, _ => part S (X.emb x.v.g) • (cong p K n : Set (GA K n))

theorem begins (w : Fin n → Af K) : ∃ a, Begins S a (stack (1, w)) :=
  ⟨rad false w, congrArg _ (Matrix.ext fun i j => by cases i using Fin.lastCases <;> simp [one_apply])⟩

variable (lev : IsLev p S)
include lev

theorem idem_smul_eq_idem_smul_onS {y} (h : y ∈ invOn n S) : idem S • y = idem S • (onS S y).val := by simp [val_onS lev h, smul_smul]

theorem slope_iff (h : y.1 ∈ invOn n S) {w} : idem S • slope S y = idem S • w ↔ idem S • y.2 = idem S • (w ᵥ* y.1) := by
  rw [← (vecMul_injective_of_isUnit (onS S y.1).isUnit).eq_iff, ← vecMul_smul w, idem_smul_eq_idem_smul_onS lev h]
  simp [slope, smul_vecMul, vecMul_smul]

theorem slope_mv (h : y.1 ∈ invOn n S) (γ) (g : AmalgamFibre.Aff n K) : idem S • slope S ((big n R X).mv (Grp.ofMirror (γ, g)) y) = idem S • g.mv X (slope S y) := by
  refine (slope_iff lev ((invOn_mul _ _).2 h)).2 ?_
  rw [mv_ofMirror, smul_add, smul_comm (idem S), ← smul_vecMul _ y.2, (slope_iff lev h).1 rfl, smul_vecMul, ← smul_comm (idem S)]
  simp [AmalgamFibre.Aff.mv, act_onW, add_vecMul, smul_vecMul, Side.mvMat, mul_assoc]

theorem row_move {b : GA K n} (h : IntOff S (a.1⁻¹.val * y.1 * b.val)) (γ) {g} (m : g ∈ AmalgamFibre.grp X S a) :
    IntOff S (a.2⁻¹.val * replicateRow (Fin 1) ((big n R X).mv (Grp.ofMirror (γ, g)) y).2 * (X.emb γ * b).val) ↔
      IntOff S (a.2⁻¹.val * replicateRow (Fin 1) y.2 * b.val) := by
  obtain ⟨i, f₁, f₂⟩ := ParabolicAmalgam.grp_iff.1 m
  rw [AmalgamFibre.Fixes] at f₁ f₂
  refine .trans ?_ (((row_iff.2 (ParabolicAmalgam.pt_mem lev.wild i)).mul ((intOff_lat f₁).mul h)).add_iff.trans (intOff_left f₂))
  simp only [mv_ofMirror, replicateRow_add, row_smul, replicateRow_vecMul]
  simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Side.mvMat]
  rw [← Matrix.mul_assoc a.2.val, Units.mul_inv, Matrix.one_mul]

theorem eps_move (h : y.1 ∈ invOn n S) (γ) (g : AmalgamFibre.Aff n K) : eps p X.P R (X.cls (onS S (X.mvMat (γ, g.m.1) y.1))) * eps p X.P R (princ (AmalgamFibre.onW g.m).det) =
    (big n R X).wt (Grp.ofMirror (γ, g)) * eps p X.P R (X.cls (onS S y.1)) := by
  have a (x) : eps p X.P R (part S x) = eps p X.P R x := by simp [eps, part_part, Set.inter_eq_left.2 (X.nonempty.2.1.trans lev.wild)]
  have b (m : GeneralLinearOver K n × GeneralLinearOver K 1) : (AmalgamFibre.onW m).det = m.2.det ^ n * GeneralLinearGroup.det m.1⁻¹ := Units.ext (by simp [AmalgamFibre.onW, -map_inv])
  simp only [Side.mvMat, onS_mul lev h, big_wt, MonoidHom.comp_apply, show Grp.lin (Grp.ofMirror (γ, g)) = AmalgamFibre.onW (γ, g.m.2) from rfl, b, map_mul, map_inv,
    cls_part, X.cls_emb, a]
  exact Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]; abel)

theorem quotientKernelSection_move (hφ : ParabolicAmalgam.IsSchwartzOnS S φ) (γ) (g : AmalgamFibre.grp X S a) :
    quotientKernelSection X S a ((AmalgamFibre.uni X S 1 a .univ).ρ g φ) ((big n R X).mvPt X S (Grp.ofMirror (γ, g.1)) z) = (big n R X).wt (Grp.ofMirror (γ, g.1)) * quotientKernelSection X S a φ z := by
  obtain ⟨M, y⟩ := z
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective M
  have e := zsec_smul_eq_of_fixes (R := R) (z := (b, y.1)) lev isClassFn_one (γ, g.1.m.1) (ParabolicAmalgam.grp_iff.1 g.2).2.1
  simp only [Dat.mvPt, show ((big n R X).q (Grp.ofMirror (γ, g.1))).1 = γ from rfl, MulAction.Quotient.smul_mk, smul_eq_mul] at e ⊢
  rw [quotientKernelSection_mk, quotientKernelSection_mk, show ((big n R X).mv (Grp.ofMirror (γ, g.1)) y).1 = X.mvMat (γ, g.1.m.1) y.1 by rw [mv_ofMirror], e, zsec_mk_eq_ite isClassFn_one]
  by_cases h : y.1 ∈ invOn n S ∧ IntOff S (a.1⁻¹.val * y.1 * b.val)
  swap
  · simp only [if_neg h, zero_mul, mul_zero]
  have s := (hφ.mv X g.1⁻¹).congr (slope_mv (R := R) (X := X) lev h.1 γ g.1)
  have w := congrArg Units.val (eps_move (R := R) (X := X) lev h.1 γ g.1)
  simp only [Units.val_mul] at w
  rw [if_pos h, row_move lev h.2 γ g.2]
  simp only [AmalgamFibre.uni_ρ, s, ParabolicAmalgam.inv_mv, AmalgamFibre.wt, MonoidHom.one_apply, Units.val_one, Pi.one_apply]
  split_ifs
  · linear_combination φ (slope S y) * w
  · simp only [mul_zero, zero_mul]

theorem rel_coset (b) (x : AmalgamFibre.AmalgamVertex n K) (w) : IsCoset p (rel X S b x w) := by
  cases b
  exacts [⟨_, rfl⟩, thetaLat_coset X _ _ lev (begins _)]

theorem rel_eventually (b) (x : AmalgamFibre.AmalgamVertex n K) (w) : ∀ᶠ u in 𝓝 w, rel X S b x u = rel X S b x w := by
  cases b
  · exact .of_forall fun _ => rfl
  have c : Continuous fun w => stack ((1 : Mat K n n), w - Kron.pt X.P x.t) := continuous_matrix fun i j => by
    cases i using Fin.lastCases <;> simp only [stack_last, stack_cast, Pi.sub_apply]
    exacts [(continuous_apply (A := fun _ => Af K) j).sub continuous_const, continuous_const]
  exact (c.tendsto w).eventually (thetaLat_eventually X _ (1, _) lev (begins _))

theorem mirrorLattices_eq (h : z.2.1 ∈ invOn n S) (b x) : mirrorLattices X S b x z = orig S (z.1, z.2.1) • rel X S b x (idem S • slope S z.2) := by
  cases b
  · exact zl_eq_orig_smul lev h _
  have e : idem S • (orig S (z.1, z.2.1))⁻¹.val = idem S • z.2.1 := by rw [idem_smul_eq_idem_smul_onS lev h, ← part_eq_iff]; simp [orig, mix_eq, part_part]
  rw [rel, ← thetaLat_move X _ _ _ 1, mirrorLattices, ← thetaLat_lat X _ _ (u := z.1.out⁻¹ * orig S (z.1, z.2.1)) (Lat.mem.2 (by simp [orig, mix_eq, part_part]))]
  simp only [one_smul, mul_one, mul_inv_cancel_left, map_one, Units.val_one, Matrix.one_mul]
  refine thetaLat_congr X _ (_, _) ?_
  dsimp only
  rw [← Matrix.mul_smul, e, stack_mul, smul_stack, smul_sub, (slope_iff lev h).1 rfl]
  simp [shift, sub_vecMul, smul_vecMul, vecMul_smul, smul_sub, smul_smul]

theorem continuousAt_slope (h : z.2.1 ∈ invOn n S) : ContinuousAt (fun z : AdelicLatticeSpace p n S × MatrixRowPair n K => slope S z.2) z :=
  ContinuousAt.comp (g := fun x : (Fin n → Af K) × GA K n => x.1 ᵥ* x.2⁻¹.val) (f := fun z : AdelicLatticeSpace p n S × MatrixRowPair n K => (z.2.2, onS S z.2.1))
    (continuous_fst.matrix_vecMul (Units.continuous_coe_inv.comp continuous_snd)).continuousAt
    (continuousAt_snd.snd.prodMk (ContinuousAt.comp (f := fun z : AdelicLatticeSpace p n S × MatrixRowPair n K => z.2.1) (continuousAt_onS lev h) continuousAt_snd.fst))

theorem mirrorLattices_eventually (h : z.2.1 ∈ invOn n S) (b x) : ∀ᶠ u in 𝓝 z, mirrorLattices X S b x u = mirrorLattices X S b x z := by
  filter_upwards [((continuousAt_slope lev h).const_smul (idem S)).eventually (rel_eventually (X := X) lev b x _),
    ((continuous_fst.prodMk continuous_snd.fst).tendsto z).eventually (orig_eventually (z := (z.1, z.2.1)) lev h (rel_coset (X := X) lev b x (idem S • slope S z.2))),
    ((open_invOn lev).preimage continuous_snd.fst).mem_nhds h] with u e k m
  rw [mirrorLattices_eq lev m, mirrorLattices_eq lev h]
  exact (congrArg _ e).trans k

theorem mirrorLattices_fin (hφ : ParabolicAmalgam.IsSchwartzOnS S φ) (b) (s : List (AmalgamFibre.AmalgamVertex n K)) :
    ∃ T : Finset _, ∀ z, quotientKernelSection X S a φ z ≠ 0 → ∃ γ, s.map (fun j => X.latAct γ (mirrorLattices X S b j z)) ∈ T := by
  obtain ⟨ψ, h, rfl⟩ := hφ
  refine (fin_tuples X (bdd_finite (schwartzOn_le_bddOn (R := R) h) fun w _ => eventually_map (rel_eventually (X := X) lev b · w) s) ?_).imp fun T t z ne => ?_
  · rintro _ ⟨w, -, rfl⟩
    exact List.forall_mem_map.2 fun _ _ => rel_coset lev ..
  · simpa only [mirrorLattices_eq lev (quotientKernelSection_ne ne).1, List.map_map, Function.comp_def] using t _ ⟨idem S • slope S z.2, right_ne_zero_of_mul ne, rfl⟩ (orig S (z.1, z.2.1))

theorem quotientKernelSection_bdd (hφ : ParabolicAmalgam.IsSchwartzOnS S φ) (b x A) : {z | mirrorLattices X S b x z = A}.indicator (quotientKernelSection X S a φ) ∈ bddOn R ((big n R X).dom p S) := by
  by_cases c : IsCoset p A
  swap
  · refine bdd_mono (zero_mem _) fun z _ => Set.indicator_apply_eq_zero.2 fun e => by_contra fun k => c ?_
    rw [← e, mirrorLattices_eq lev (quotientKernelSection_ne k).1]
    exact (rel_coset lev ..).smul _
  have k {A : Set (GA K n)} (c : IsCoset p A) : IsCompact A := c.elim fun x e => e ▸ isCompact_cong.smul x
  obtain ⟨ψ, h, rfl⟩ := hφ
  have k₀ := (k c).mul ((bdd_finite (schwartzOn_le_bddOn (R := R) h) fun w _ => rel_eventually (X := X) lev b x w).isCompact_sUnion
    (Set.forall_mem_image.2 fun w _ => k (rel_coset lev b x w))).inv
  have k₁ := (ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles (k := K)).matrix.image (f := fun m : Mat K n n => idem S • 1 + idem Sᶜ • (a.1.val * m))
    (continuous_const.add (((continuous_const (y := a.1.val)).matrix_mul continuous_id).const_smul (idem Sᶜ)))
  have c₀ : Continuous fun x : GA K n × MatrixRowPair n K => x.1⁻¹.val := Units.continuous_coe_inv.comp continuous_fst
  refine ⟨(fun x : GA K n × MatrixRowPair n K => ((x.1 : AdelicLatticeSpace p n S), x.2.1 * x.1⁻¹.val, x.2.2 ᵥ* x.1⁻¹.val)) '' _, ?_,
    (k₀.prod (k₁.prod (ParabolicAmalgam.isCompact_latt_inter_preimage (S := S) (A := Blk.ad false (1, a.2)) h.compact))).image
      ((QuotientGroup.continuous_mk.comp continuous_fst).prodMk ((continuous_snd.fst.matrix_mul c₀).prodMk (continuous_snd.snd.matrix_vecMul c₀))),
    fun z => not_imp_comm.1 fun ne' => ?_⟩
  · rintro _ ⟨⟨g, y, w⟩, ⟨-, ⟨m, -, rfl : _ = y⟩, -⟩, rfl⟩
    exact (mem_invOn_and_onS_eq_part (g := g⁻¹) (by simp [add_mul, smul_smul])).1
  obtain ⟨e, ne⟩ := Set.indicator_apply_ne_zero.1 ne'
  obtain ⟨o, i⟩ := quotientKernelSection_ne ne
  have s : ψ (idem S • slope S z.2) ≠ 0 := right_ne_zero_of_mul ne
  have l : (orig S (z.1, z.2.1) : AdelicLatticeSpace p n S) = z.1 := .trans (QuotientGroup.eq.2 (Lat.mem.2 (by simp [orig, mix_eq, part_part]))) (QuotientGroup.out_eq' z.1)
  refine ⟨(orig S (z.1, z.2.1), z.2.1 * (orig S (z.1, z.2.1)).val, z.2.2 ᵥ* (orig S (z.1, z.2.1)).val),
    ⟨?_, ⟨idem Sᶜ • (a.1⁻¹.val * z.2.1 * z.1.out.val), i, mat_ext fun v => ?_⟩, row_iff.1 ?_, subset_tsupport _ ?_⟩, by simp [l]⟩
  · obtain ⟨g, k⟩ := rel_coset (X := X) lev b x (idem S • slope S z.2)
    have m := k.ge ⟨1, one_mem _, mul_one g⟩
    rw [← e, mirrorLattices_eq lev o]
    exact ⟨_, ⟨g, m, rfl⟩, g⁻¹, Set.inv_mem_inv.2 ⟨_, ⟨_, s, rfl⟩, m⟩, mul_inv_cancel_right _ g⟩
  · simp only [Matrix.map_add _ (map_add _), map_idem_smul, Matrix.map_mul, ← val_evalGL]
    by_cases m : v ∈ S
    · simp [m, orig, map_ev_eq_evG_onS lev o m]
    · simp [m, orig, mul_assoc]
  · rw [Function.mem_support, ← z.eta, ← l, quotientKernelSection_mk] at ne
    simpa [replicateRow_vecMul, Matrix.mul_assoc] using (ite_ne_right_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul ne))).1
  · dsimp only
    rwa [← vecMul_smul, (part_eq_iff (y := (onS S z.2.1)⁻¹)).1 (by simp [orig, mix_eq, part_part]), vecMul_smul]

theorem isSch_indicator_quotientKernelSection (nil : IsNilpotent (p : R)) (hφ : ParabolicAmalgam.IsSchwartzOnS S φ) (b b') {s : List (AmalgamFibre.AmalgamVertex n K)} (ne : s ≠ []) (A A') :
    IsSch ((big n R X).dom p S) ({z | s.map (mirrorLattices X S b · z) = A ∧ s.map (mirrorLattices X S b' · z) = A'}.indicator (quotientKernelSection X S a φ)) := by
  refine isSch_of_mem_bddOn_of_eventually_eq (bdd_mono (quotientKernelSection_bdd (a := a) lev hφ b (s.head ne) A.headI) fun z => ?_) fun z (h : z.2.1 ∈ invOn n S) => ?_
  · simp only [Set.indicator_apply_eq_zero]
    rintro k ⟨rfl, -⟩
    exact k (by cases s; exacts [(ne rfl).elim, rfl])
  filter_upwards [eventually_map (mirrorLattices_eventually (X := X) lev h b) s, eventually_map (mirrorLattices_eventually (X := X) lev h b') s,
    (continuousAt_slope lev h).eventually (hφ.smooth.eventually_eq _),
    ((continuous_fst.prodMk continuous_snd.fst).tendsto z).eventually (eventually_zsec_eq (R := R) (X := X) (z := (z.1, z.2.1)) lev isClassFn_one h a.1),
    (continuous_snd.fst.tendsto z).eventually ((continuousAt_onS lev h).eventually (((eps_smooth X.P nil).comp_continuous (continuous_cls X)).eventually_eq _)),
    intOff_eventually (S := S) (f := fun z : AdelicLatticeSpace p n S × MatrixRowPair n K => a.2⁻¹.val * replicateRow (Fin 1) z.2.2 * z.1.out.val)
      ((continuous_const.matrix_mul continuous_snd.snd.matrix_replicateRow).matrix_mul
        ((continuous_of_discreteTopology (f := fun M : AdelicLatticeSpace p n S => M.out.val)).comp continuous_fst)) z] with x e₁ e₂ e₃ e₄ e₅ e₆
  dsimp only [Function.comp] at e₅
  simp only [Set.indicator, Set.mem_setOf_eq, quotientKernelSection, stdTest_off, e₁, e₂, e₃, e₄, e₅, e₆]

end ArtinAllFields.Zeta.DualThetaLift.AmalgamCorrespondence
