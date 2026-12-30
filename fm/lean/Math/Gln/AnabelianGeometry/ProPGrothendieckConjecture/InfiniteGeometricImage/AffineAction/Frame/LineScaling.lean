import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Frame.Matrix
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.DensityBound

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology Module ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C ProPGrothendieck.SO.F MulAut Multiplicative
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {s : MulAut Y.Q} {τ : Multiplicative ℤ_[p] →* MulAut Y.Q} {q u : ℤ_[p]ˣ} (tp : IsInfiniteTwistedPairMultiplier τ s q u)
include tp
theorem small_line_element_of_small_generator (ht : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (τ (ofAdd 1))) (z) : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (τ z) := by
  have ad : ∀ {l}, PadicSimpsonCocycles.NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l → ∀ a b : Y.Q, l (a * b) = l a + l b := fun z a b => by simpa using (z.2.2.2 a trivial b trivial).2
  have on : ∀ {l}, PadicSimpsonCocycles.NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l → l (1 : Y.Q) = 0 := fun z => by simpa using ad z 1 1
  have key : ∀ z : ℤ_[p], ∀ u, ∃ v, ∀ l, PadicSimpsonCocycles.NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l → l (τ (ofAdd z) u) = l u + p * l v := fun z => PadicInt.denseRange_natCast.induction_on z (by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun u => ?_
    convert isClosedMap_fst_of_compactSpace (⋂ l, ⋂ _ : PadicSimpsonCocycles.NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l, {z : ℤ_[p] × Y.Q | l (τ (ofAdd z.1) u) = l u + p * l z.2}) (isClosed_iInter fun l => isClosed_iInter fun z => ?_) using 1
    · ext e; simp
    have cl : Continuous l := continuousOn_univ.1 z.2.1
    exact isClosed_eq (cl.comp (tp.1.comp ((continuous_ofAdd.comp continuous_fst).prodMk continuous_const))) (by fun_prop)) fun n => by
    induction n with
    | zero => exact fun u => ⟨1, fun l z => by simp [on z]⟩
    | succ n i =>
      intro u
      obtain ⟨v, i⟩ := i (τ (ofAdd 1) u)
      obtain ⟨w, -, j⟩ := ht.2.2 u trivial
      exact ⟨w * v, fun l z => by rw [Nat.cast_succ, ofAdd_add, map_mul, MulAut.mul_apply, i l z, j l z, ad z]; ring⟩
  exact ⟨continuous_line_element tp z, fun _ => .rfl, fun u _ => (key z.toAdd u).imp fun v h => ⟨trivial, h⟩⟩
theorem exists_pow_conj_line_eq_inner_mul_scaled (hs : Continuous s) (n : ℕ) (z : ℤ_[p]) : ∃ d, s ^ n * τ (ofAdd z) * (s ^ n)⁻¹ = conj d * τ (ofAdd ((q : ℤ_[p]) ^ n * z)) := by
  have c1 : ∀ z : ℤ_[p], ∃ d, ∀ y, s (τ (ofAdd z) (s⁻¹ y)) = d * τ (ofAdd ((q : ℤ_[p]) * z)) y * d⁻¹ := fun z => PadicInt.denseRange_natCast.induction_on z (by
    convert isClosedMap_fst_of_compactSpace (⋂ y, {w : ℤ_[p] × Y.Q | s (τ (ofAdd w.1) (s⁻¹ y)) = w.2 * τ (ofAdd ((q : ℤ_[p]) * w.1)) y * w.2⁻¹}) (isClosed_iInter fun y => ?_) using 1
    · ext e; simp
    exact isClosed_eq (hs.comp (tp.1.comp ((continuous_ofAdd.comp continuous_fst).prodMk continuous_const)))
      ((continuous_snd.mul (tp.1.comp ((continuous_ofAdd.comp (continuous_const.mul continuous_fst)).prodMk continuous_const))).mul continuous_snd.inv)) fun n => by
    obtain ⟨c, e0⟩ := fr_e0 tp
    obtain ⟨-, d, d1, -⟩ := exists_conj_mul_pow_eq_conj_mul_pow (O := ⊤) (k := τ (ofAdd q.1)) (fun _ => trivial) c n
    rw [← e0, conj_pow, ← map_pow τ, ← map_pow τ, ← ofAdd_nsmul, ← ofAdd_nsmul, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm] at d1
    exact ⟨d, fun y => by simpa using DFunLike.congr_fun d1 y⟩
  induction n generalizing z with
  | zero => exact ⟨1, by simp⟩
  | succ n i =>
    obtain ⟨d, e⟩ := i z
    obtain ⟨d', e'⟩ := c1 ((q : ℤ_[p]) ^ n * z)
    refine ⟨s d * d', MulEquiv.ext fun y => ?_⟩
    have h1 := DFunLike.congr_fun e (s⁻¹ y)
    have h2 := e' y
    simp only [MulAut.mul_apply, conj_apply] at h1
    rw [pow_succ', pow_succ', mul_inv_rev, mul_assoc (q : ℤ_[p])]
    simp only [MulAut.mul_apply, conj_apply, h1, map_mul, map_inv, h2]
    group
theorem hasMultiplier_line_generator_one : HasMultiplier₂ (τ (ofAdd 1)) 1 := by
  obtain ⟨I, pa⟩ := SO.U.exists_isIntersectionPairingFamily intersection_numbers_exist Y
  choose w hw using fun z => SO.U.exists_hasMultiplier_of_continuous pa (continuous_line_element tp z)
  obtain ⟨f, g, cf, cg, o⟩ := FinitelyGeneratedFields.et_ex_one (p := p) Y.sf
  have uq : ∀ {k : MulAut Y.Q} {a b : ℤ_[p]ˣ}, HasMultiplier₂ k a → HasMultiplier₂ k b → a = b := fun h h' => Units.ext (by simpa [o] using (h.2 f g cf cg).symm.trans (h'.2 f g cf cg))
  have h11 : HasMultiplier₂ (1 : MulAut Y.Q) 1 := by simpa using hasMultiplier_conj_one (1 : Y.Q)
  have cX : Continuous fun z : ℤ_[p] => ((w (ofAdd z) : ℤ_[p]) : ℚ_[p]) := continuous_subtype_val.comp (by
    have c1 : ∀ (f : Y.Q →* Multiplicative ℤ_[p]) y, Continuous f → Continuous fun z : ℤ_[p] => (f (τ (ofAdd z) y)).toAdd := fun f y c => continuous_toAdd.comp (c.comp (tp.1.comp (continuous_ofAdd.prodMk continuous_const)))
    refine (continuous_finsetSum Finset.univ fun i _ => ((c1 f (Y.a i) cf).mul (c1 g (Y.b i) cg)).sub ((c1 f (Y.b i) cf).mul (c1 g (Y.a i) cg))).congr fun z => ?_
    have := (hw (ofAdd z)).2 f g cf cg
    rw [o, mul_one] at this
    exact this)
  have hm : ∀ a b : ℤ_[p], w (ofAdd (a + b)) = w (ofAdd a) * w (ofAdd b) := fun a b => uq (hw _) (by rw [ofAdd_add, map_mul]; exact multiplier_Hm_mul (hw _) (hw _))
  have h0 : w (ofAdd 0) = 1 := uq (hw _) (by simpa using h11)
  obtain ⟨c, a⟩ := exists_log_of_one_parameter_group cX (by rw [h0]; simp) fun a b => by rw [hm]; simp
  have lz := isLogarithm_oneParameter_smul cX (by rw [h0]; simp) (fun a b => by rw [hm]; simp) a q
  obtain ⟨u', hu'⟩ := SO.U.exists_hasMultiplier_of_continuous pa (continuous_inv_mulAut_of_t2 tp.2.1.1)
  have uu : u * u' = 1 := uq (multiplier_Hm_mul tp.2.1 hu') (by simpa using h11)
  obtain ⟨d, e0⟩ := fr_e0 tp
  have wq : w (ofAdd 1) = w (ofAdd q.1) := by
    have := uq (multiplier_Hm_mul (multiplier_Hm_mul tp.2.1 (hw (ofAdd 1))) hu') (e0 ▸ multiplier_Hm_mul (hasMultiplier_conj_one d) (hw _))
    rwa [mul_right_comm, uu, one_mul, one_mul] at this
  rw [← wq] at lz
  have c0 : c = 0 := by
    have := tendsto_nhds_unique a lz
    by_contra n
    have e : ((q : ℤ_[p]) : ℚ_[p]) = 1 := by
      have h : (((q : ℤ_[p]) : ℚ_[p]) - 1) * c = 0 := by rw [sub_mul, one_mul, ← smul_eq_mul, ← this, sub_self]
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right n)
    exact tp.2.2.1 (by rw [show q = 1 from Units.ext (Subtype.ext (by simpa using e))]; exact IsOfFinOrder.one)
  obtain ⟨k, sk⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pow_prime_pow_one_of_isLog a)).eventually (ge_mem_nhds (pow_pos (inv_prime_pos_and_le_half (p := p)).1 2))).exists
  have := sub_one_mem_of_log_mem ⊥ sk (isLog_pow a _) (by simp [c0])
  rw [NonUnitalAlgebra.mem_bot, sub_eq_zero] at this
  have e1 : w (ofAdd 1) ^ p ^ k = 1 := Units.ext (Subtype.ext (by simpa using this))
  have := hw (ofAdd 1)
  rwa [SO.U.padicInt_unit_eq_one_of_isOfFinOrder_of_toZMod Y.odd (isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos (Fact.out : p.Prime).pos k, e1⟩) (by
    have := congrArg (fun a : ℤ_[p]ˣ => PadicInt.toZMod a.1) e1
    simpa [ZMod.pow_card_pow] using this)] at this
end ProPGrothendieck.SO.A
