import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Nodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.CornerCocycle

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck Filter Matrix MvPowerSeries TrivSqZeroExt
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n : Type} (w : WordCombination X) (y : X.Q)
def wordDerivation : (X.Q → PS p σ) →ₗ[PS p σ] X.Q → PS p σ := SurfaceGroupOuterActions.M.mkL (ev_ev unipotent_an_holds w).lin.choose
theorem wordDerivation_apply {f} (a : f ∈ evR X σ (evS X)) (I) : wordDerivation w f y I = ev w (f · I) y := congrFun ((ev_ev unipotent_an_holds w).lin.choose_spec _ (a I)).symm y
theorem wordDerivation_mul {f g} (a : f ∈ evR X σ (evS X)) (b : g ∈ evR X σ (evS X)) : f * g ∈ evR X σ (evS X) ∧ wordDerivation w (f * g) y = f y * wordDerivation w g y + wordDerivation w f y * g y := by
  have e : ∀ I, (fun q => (f * g) q I) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal I, (fun q => f q x.1) * fun q => g q x.2 := fun I => funext fun q => by
    rw [Finset.sum_apply]; exact coeff_mul I (f q) (g q)
  refine ⟨fun I => e I ▸ Submodule.sum_mem _ fun x _ => k0_ac_mul (a _) (b _), funext fun I => ?_⟩
  change (ev_ev unipotent_an_holds w).lin.choose (fun q => (f * g) q I) y = coeff I (_ + _)
  rw [e, map_sum, map_add, coeff_mul, coeff_mul, ← Finset.sum_add_distrib, Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← (ev_ev unipotent_an_holds w).lin.choose_spec _ (k0_ac_mul (a _) (b _)), (ev_ev unipotent_an_holds w).mul (a _) (b _) (k0_ac_mul (a _) (b _)), add_comm]
  change _ = _ * wordDerivation w g y x.2 + wordDerivation w f y x.1 * _
  rw [wordDerivation_apply w y a, wordDerivation_apply w y b]; rfl
variable (σ) in
def residueJetSubring : Subring ((X.Q → PS p σ) × ℂ_[p] × DualNumber (PS p σ)) where
  carrier := {x | x.1 ∈ evR X σ (evS X) ∧ (∀ q, (∀ I, ‖coeff I (x.1 q)‖ ≤ 1) ∧ ‖constantCoeff (x.1 q) - x.2.1‖ < 1) ∧ ‖x.2.1‖ ≤ 1 ∧ x.2.2 = inl (x.1 y) + inr (wordDerivation w x.1 y)}
  zero_mem' := by simp
  one_mem' := by
    have a : 1 ∈ evR X σ (evS X) := fun I => by
      have := (evS X).smul_mem ((1 : PS p σ) I) (one_mem_univariateSeriesFunctionSpace 0)
      convert this using 1
      exact funext fun _ => (mul_one _).symm.trans (congrArg _ (coeff_zero_one (σ := Unit) (R := ℂ_[p])).symm)
    refine ⟨a, fun q => ⟨fun I => ?_, by simp⟩, by simp, by simp [show wordDerivation (σ := σ) w 1 y = 0 by simpa using (wordDerivation_mul w y a a).2]⟩
    rw [Prod.fst_one, Pi.one_apply, coeff_one]; split_ifs <;> simp
  add_mem' a b := ⟨add_mem a.1 b.1, fun q => ⟨fun I => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((a.2.1 q).1 I) ((b.2.1 q).1 I)),
    lt_of_eq_of_lt (congrArg _ (by simp; ring)) ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (a.2.1 q).2 (b.2.1 q).2))⟩,
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a.2.2.1 b.2.2.1), by ext1 <;> simp [a.2.2.2, b.2.2.2]⟩
  neg_mem' a := ⟨neg_mem a.1, fun q => ⟨by simpa using (a.2.1 q).1, lt_of_eq_of_lt (by rw [← norm_neg]; congr 1; simp; ring) (a.2.1 q).2⟩, by simpa using a.2.2.1, by simp [a.2.2.2]; abel⟩
  mul_mem' {u v} a b := ⟨(wordDerivation_mul w y a.1 b.1).1, fun q => ⟨fun I => by
      rw [Prod.fst_mul, Pi.mul_apply, coeff_mul]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => (norm_mul_le _ _).trans (mul_le_one₀ ((a.2.1 q).1 _) (norm_nonneg _) ((b.2.1 q).1 _)), by
      rw [show constantCoeff ((u * v).1 q) - (u * v).2.1 = constantCoeff (u.1 q) * (constantCoeff (v.1 q) - v.2.1) + (constantCoeff (u.1 q) - u.2.1) * v.2.1 by simp; ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_) <;> rw [norm_mul]
      exacts [mul_lt_one_of_nonneg_of_lt_one_right ((a.2.1 q).1 0) (norm_nonneg _) (b.2.1 q).2, mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (a.2.1 q).2 b.2.2.1]⟩,
    by simpa using mul_le_one₀ a.2.2.1 (norm_nonneg _) b.2.2.1, by ext1 <;> simp [a.2.2.2, b.2.2.2, (wordDerivation_mul w y a.1 b.1).2, mul_comm]⟩
variable [Fintype n] [DecidableEq n] [Finite σ] [Nonempty n]
theorem trace_word_mul_inv_eq_zero {r : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralFamily₂ r) (k : ∀ ρ : X.Q →* Matrix Unit Unit (PS p σ), IsIntegralFamily₂ ρ → (cw (ev w) ρ y).trace = 0) : (cw (ev w) r y * r y⁻¹).trace = 0 := by
  have m := (integralFamily_mem_evM unipotent_rp_holds f).1
  obtain ⟨A, hA⟩ : ∃ A : Matrix n n ((X.Q → PS p σ) × ℂ_[p] × DualNumber (PS p σ)), ∀ k l, A k l = ((r · k l), (1 : Matrix n n ℂ_[p]) k l, inl (r y k l) + inr (cw (ev w) r y k l)) := ⟨of _, fun _ _ => rfl⟩
  obtain ⟨a, b, -, c⟩ : A.det ∈ residueJetSubring σ w y := det_apply' A ▸ sum_mem fun s _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => hA _ _ ▸
    ⟨m _ _, fun q => ⟨fun I => ((f _ _ I).2 q).1, constCoeff_sub_one_apply (r q) _ _ ▸ ((f _ _ 0).2 q).2⟩, by rw [one_apply]; split_ifs <;> simp, congrArg (fun t : PS p σ => (inl (r y _ _) + inr t : DualNumber (PS p σ))) (funext fun I => (wordDerivation_apply w y (m _ _) I).symm)⟩)
  have e1 : ∀ q, A.det.1 q = (r q).det := fun q => (((Pi.evalRingHom _ q).comp (RingHom.fst _ _)).map_det A).trans (congrArg det (Matrix.ext fun k l => by simp [hA]))
  have e2 : A.det.2.1 = 1 := (((RingHom.fst _ _).comp (RingHom.snd _ _)).map_det A).trans ((congrArg det (Matrix.ext fun k l => by simp [hA])).trans det_one)
  have e3 : A.det.2.2 = ((1 + (DualNumber.eps : DualNumber (PS p σ)) • (inlHom (PS p σ) (PS p σ)).mapMatrix (cw (ev w) r y * r y⁻¹)) * (inlHom (PS p σ) (PS p σ)).mapMatrix (r y)).det :=
    (((RingHom.snd _ _).comp (RingHom.snd _ _)).map_det A).trans (congrArg det (by
      rw [add_mul, one_mul, smul_mul_assoc, ← map_mul, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
      exact Matrix.ext fun k l => by ext1 <;> simp [hA]))
  have z := k ((scalar Unit).toMonoidHom.comp (detMonoidHom.comp r)) fun _ _ I => by
    have s : ∀ q, ((scalar Unit).toMonoidHom.comp (detMonoidHom.comp r)) q () () = A.det.1 q := fun q => by simp [e1]
    simp only [constCoeff_sub_one_apply, s]
    exact ⟨(a I).choose_spec.choose_spec.2.1, fun q => ⟨(b q).1 I, by rw [one_apply_eq]; nth_rw 1 [← e2]; exact (b q).2⟩⟩
  have t : wordDerivation w A.det.1 y = 0 := .trans (funext fun I => (wordDerivation_apply w y a I).trans (by simp [trace, cw, e1]; rfl)) z
  have := congrArg snd (e3.symm.trans c)
  rw [det_mul, det_one_add_smul, ← RingHom.map_det, t, sq, DualNumber.eps_mul_eps] at this
  simpa [show (r y).det ≠ 0 from ((Group.isUnit y).map (detMonoidHom.comp r)).ne_zero, trace, fst_sum, mul_apply] using this
theorem markedLargeOrbits_of_inducedFamilyExtraLine : GoodMarkedFamilyExists → LF → InducedFamilyExtraLine → MarkedLargeOrbits := by
  intro gd lf gv p _ X M O y o j
  obtain ⟨y, rfl⟩ := M.f.surjective y
  obtain h | ⟨i, k⟩ := GK_of_AN_LI_RP_K0_DC unipotent_an_holds unipotent_li_holds unipotent_rp_holds unipotent_k0_holds unipotent_dc_holds p X y
  · refine (h j).imp fun c ⟨u, f, a, b⟩ => ?_
    have s : Continuous M.f.symm := M.con.2.1.continuous_symm_of_equiv_compact_to_t2 (f := M.f.toEquiv)
    refine ⟨fun i => ⟨_, M.auxiliaryFullCondition.2.2.2.1 ⟨_, (u i).2, rfl⟩⟩, fun k => f k ∘ M.f.symm, fun k => ⟨⟨(a k).1.1.comp s, fun l e _ => funext fun z => (A.iteratedDifference_comp_of_equivariant _ _ M.f.symm.map_mul _ l z).trans
      (congrFun ((a k).1.2 _ (by simpa using e) fun _ _ => trivial) _)⟩, fun y z => by simp [(a k).2 (M.f.symm y)]⟩, ?_⟩
    convert b using 2
    exact Matrix.ext fun i k => congrArg (limUnder atTop) (funext fun m => by simp [← map_pow, ← M.auxiliaryFullCondition.2.1])
  obtain ⟨d, m, ρ, D, f, sc, de, d0, tr⟩ := gv p X M ⟨O.toOpenSubgroup.comap M.f.toMonoidHom M.con.2.1, O.isNormal'.comap _⟩ y
    (by rintro z _ ⟨s, rfl⟩ u; exact o (M.f z) _ ⟨s, rfl⟩ (by simpa using u))
  obtain ⟨⟨r, tk⟩, g⟩ := gd p X _ _ ρ f
  obtain ⟨s, D', s0, de', d1, zr⟩ := lf p X _ _ ρ f M r D tk sc de d0
  obtain ⟨s', t, c, s1, cs, e⟩ := ((g M r i (by simp) tk).2 D' de').2 d1
  have a := congrArg trace (e y)
  have b := congrArg (fun Z => trace (Z * r y⁻¹)) (e y)
  simp only [Finsupp.sum, add_mul, Finset.sum_mul, smul_mul_assoc, trace_add, trace_sum, trace_smul, ← map_mul, mul_inv_cancel, map_one, trace_one, Fintype.card_fin, smul_eq_mul] at a b
  rw [Finset.sum_eq_zero fun w u => by rw [k _ _ r w tk.1 (cs w u), mul_zero]] at a
  rw [Finset.sum_eq_zero fun w u => by rw [trace_word_mul_inv_eq_zero w y tk.1 fun _ v => k _ _ _ w v (cs w u), mul_zero]] at b
  have h : (m + 3 : ℕ) * (D' y).trace = (r y).trace * (D' y * r y⁻¹).trace := mul_left_cancel₀ s1 (by linear_combination (m + 3 : ℕ) * a - (r y).trace * b)
  have z : ∀ {U : X.Q → Matrix (Fin (m + 3)) _ (PS p (Fin d ⊕ X.I × Fin (m + 3) × Fin (m + 3)))} {V}, IsRestrictionToZero₂ U V → ∀ q, (U q).map (killCompl .inl).toRingHom = (V q : Matrix _ _ (PS p (Fin d))) := fun z q => Matrix.ext fun k l => funext fun I =>
    (congrArg _ (Finsupp.embDomain_eq_mapDomain _ I)).trans (z q k l I).symm
  have := congrArg (killCompl .inl).toRingHom h
  simp only [map_mul, map_natCast, AddMonoidHom.map_trace, Matrix.map_mul, z zr, z tk.2.1, Pi.smul_apply, smul_mul_assoc, trace_smul, smul_eq_mul] at this
  exact (tr (mul_left_cancel₀ s0 (by linear_combination this))).elim
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
