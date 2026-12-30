import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.MatchingRelations
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.BaseChange.Ascent
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Weil
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.GroundFields.ConstructionFromData
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ThetaMeasures.Desc.Match
open DworkFamily.St ArtinGalois.Aut ArtinGalois.Data NumberField Matrix
open LocalCorrespondence (WD lf LF)
open LocalCorrespondence.LF (deg nrm)

set_option maxHeartbeats 1000000 in
theorem exists_local (K : Fld) [NumberField K] (Q : Ideal Zb) [hQ : Q.IsMaximal] (u : RamanujanSelberg.Pl K) (e : u.asIdeal = Q.under (𝓞 K)) :
    ∃ (i : Qb →+* (lf u).Kb) (θ : (lf u).W →* AbsGaloisRat), RegularReciprocity.St.Over u i ∧ (∀ w, RegularReciprocity.St.IsWeilGroupImage i w (θ w)) ∧
      (∀ w, deg w = 0 → θ w ∈ Ine Q ⊓ Gal K) ∧ ∀ g, IsFrob K Q g → ∃ w, deg w = -1 ∧ θ w = g⁻¹ := by
  obtain rfl : u = (WeilDeligneTheory.ptP K inferInstance Q hQ).v := IsDedekindDomain.HeightOneSpectrum.ext e
  let x := WeilDeligneTheory.ptP K inferInstance Q hQ
  obtain ⟨⟨_, _, _, i, alg, _, θ, eq, dg, _, sm⟩, h, hc⟩ := LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.lf x.v) x (.refl _) ⟨fun _ => rfl, rfl⟩
  dsimp only at h; subst h
  dsimp only at hc; subst hc
  have d : ∀ w, WeilDeligneTheory.IsDeg K Q (θ w : AbsGaloisRat) (deg w) := fun w => dg w ▸ WeilDeligneTheory.isDeg_deg (k := K) (P := Q) (θ w).2
  refine ⟨i, (Subgroup.subtype _).comp θ.toMonoidHom, alg, eq, fun w h => WeilDeligneTheory.isDeg_zero.1 (h ▸ d w), fun g hg => ?_⟩
  have one : WeilDeligneTheory.IsDeg K Q g 1 := ⟨hg.1, 1, 0, by norm_num, fun y => by rw [pow_zero, pow_one, pow_one]; exact hg.2 y⟩
  have m : g⁻¹ ∈ WeilDeligneTheory.WW K Q := inv_mem (Subgroup.subset_closure hg)
  obtain ⟨w, hw⟩ := θ.surjective ⟨g⁻¹, m⟩
  have e' : (θ w : AbsGaloisRat) = g⁻¹ := congrArg Subtype.val hw
  exact ⟨w, ((e' ▸ d w).uniq one.inv), e'⟩

variable {N : Type} [Fintype N] [DecidableEq N]

theorem det_one_sub {M : Matrix N N ℂ} (h : IsNilpotent M) : (1 - M).det = 1 := by
  have e : M.charpoly = Polynomial.X ^ Fintype.card N :=
    sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
  simpa [Matrix.eval_charpoly] using congrArg (Polynomial.eval 1) e

theorem charpoly_add {A M : Matrix N N ℂ} (c : Commute A M) (h : IsNilpotent M) : (A + M).charpoly = A.charpoly := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := {z | A.charpoly.eval z ≠ 0}) (fun z hz => ?_) ?_)
  · have u : IsUnit (Matrix.scalar N z - A) := by
      rw [Matrix.isUnit_iff_isUnit_det]; exact isUnit_iff_ne_zero.2 (by simpa [Matrix.eval_charpoly] using hz)
    obtain ⟨B, hB⟩ := u
    have cB : Commute (B : Matrix N N ℂ) M := hB ▸ (Matrix.scalar_commute z (fun r => mul_comm _ r) M).sub_left c
    have k := det_one_sub (cB.units_inv_left.isNilpotent_mul_left h)
    simp only [Set.mem_ofPred_eq, Matrix.eval_charpoly]
    rw [← sub_sub, ← hB, show (B : Matrix N N ℂ) - M = B * (1 - (B⁻¹ : (Matrix N N ℂ)ˣ) * M) by rw [mul_sub, mul_one, Units.mul_inv_cancel_left],
      det_mul, k, mul_one]
  · exact (Polynomial.finite_setOfPred_isRoot A.charpoly_monic.ne_zero).infinite_compl

theorem exp_eq {A : Type} [Ring A] [Algebra ℚ A] {a : A} (h : IsNilpotent a) : ∃ b, Commute a b ∧ IsUnit b ∧ IsNilpotent.exp a = 1 + a * b := by
  obtain ⟨k, hk⟩ := h
  have h1 : a ^ (k + 2) = 0 := by rw [pow_add, hk, zero_mul]
  have f : ∀ c ∈ Finset.range k, ((c + 1 + 1).factorial : ℚ)⁻¹ • a ^ (c + 1 + 1) = a * (((c + 1 + 1).factorial : ℚ)⁻¹ • a ^ (c + 1)) := fun c _ => by
    rw [mul_smul_comm, ← pow_succ']
  rw [IsNilpotent.exp_eq_sum h1, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_congr rfl f, ← Finset.mul_sum]
  simp only [zero_add, pow_zero, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one]
  set s := ∑ c ∈ Finset.range k, ((c + 1 + 1).factorial : ℚ)⁻¹ • a ^ (c + 1) with hs
  have n : IsNilpotent s := by
    refine Commute.isNilpotent_sum (fun c _ => IsNilpotent.smul (IsNilpotent.pow_succ c ⟨k, hk⟩) _) fun c d _ _ => ?_
    exact ((Commute.pow_pow (Commute.refl a) _ _).smul_left _).smul_right _
  refine ⟨s + 1, (Commute.sum_right _ _ _ fun c _ => ((Commute.refl a).pow_right _).smul_right _).add_right (Commute.one_right _), n.isUnit_add_one, ?_⟩
  rw [mul_add, mul_one, add_comm]

theorem semisimple_exp {A M : Matrix N N ℂ} (ss : Module.End.IsSemisimple (Matrix.mulVecLin A)) (h : IsNilpotent M)
    (e : A * IsNilpotent.exp M = 1) : A = 1 ∧ M = 0 := by
  have e' : A = IsNilpotent.exp (-M) := by
    rw [← mul_one A, ← IsNilpotent.exp_mul_exp_neg_self h, ← mul_assoc, e, one_mul]
  obtain ⟨b, cb, -, eb⟩ := exp_eq h.neg
  have n : IsNilpotent (A - 1) := by rw [e', eb, add_sub_cancel_left]; exact cb.isNilpotent_mul_right h.neg
  have z : A - 1 = 0 := by
    refine Matrix.toLinAlgEquiv'.injective (Eq.trans ?_ (map_zero Matrix.toLinAlgEquiv').symm)
    refine Module.End.eq_zero_of_isNilpotent_isSemisimple (n.map Matrix.toLinAlgEquiv') ?_
    rw [map_sub, map_one, ← map_one (algebraMap ℂ (Module.End ℂ (N → ℂ)))]
    exact (Module.End.isSemisimple_sub_algebraMap_iff).2 ss
  rw [sub_eq_zero] at z
  obtain ⟨b, -, ub, eb⟩ := exp_eq h
  rw [z, one_mul, eb, add_eq_left] at e
  exact ⟨z, ub.mul_left_eq_zero.1 e⟩

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem wd_unr {K : Fld} [NumberField K] (ι : Ql p ≃+* ℂ) (ρ : Rep p n) (Q : Ideal Zb) (hρ : RegularReciprocity.St.UnrAt K Q ρ) {u : RamanujanSelberg.Pl K}
    {i : Qb →+* (lf u).Kb} {θ : (lf u).W →* AbsGaloisRat} (img : ∀ w, RegularReciprocity.St.IsWeilGroupImage i w (θ w)) (ine : ∀ w, deg w = 0 → θ w ∈ Ine Q ⊓ Gal K)
    {V : WD (lf u) n} (h : RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i V 0) :
    V.N = 0 ∧ (∀ w, deg w = 0 → V.ρ w = 1) ∧ ∀ w, deg w = -1 → (ρ (θ w)).val.charpoly.map ι.toRingHom = (V.ρ w).charpoly := by
  obtain ⟨Φ, t, υ, X, dΦ, -, -, ⟨a, da, ta⟩, nil, cV, -, rel⟩ := h
  have nN (c : ℂ) : IsNilpotent (c • V.N) := V.nil.smul c
  have deg0 (w) (dw : deg w = 0) : V.ρ w = 1 ∧ ι (t w) • V.N = 0 := by
    have r := rel 0 w (θ w) dw (by simpa using img w)
    simp only [zpow_zero, one_mul, Units.val_one, mul_one, nrm, mul_zero, Complex.cpow_zero, one_smul, hρ _ (ine w dw)] at r
    rw [Matrix.map_one _ (map_zero ι) (map_one ι), one_mul] at r
    exact semisimple_exp (V.ss w) (nN _) (X.mul_right_inj.1 (by rw [mul_one]; exact r.symm))
  have N0 : V.N = 0 := (smul_eq_zero.1 (deg0 a da).2).resolve_left (by simpa using ta)
  refine ⟨N0, fun w dw => (deg0 w dw).1, fun w dw => ?_⟩
  have dm (x y : (lf u).W) : deg (x * y) = deg x + deg y := rfl
  have r := rel 1 (Φ⁻¹ * w) (θ w) (by
    have := dm Φ (Φ⁻¹ * w); rw [mul_inv_cancel_left] at this; omega) (by rw [zpow_one, mul_inv_cancel_left]; exact img w)
  simp only [zpow_one, mul_inv_cancel_left, nrm, mul_zero, Complex.cpow_zero, one_smul, N0, smul_zero, IsNilpotent.exp_zero, mul_one] at r
  have k : (ρ (θ w)).val.map ι = X.val * (V.ρ w * υ.val) * X⁻¹.val := by rw [← r, mul_assoc, X.mul_inv, mul_one]
  rw [← Matrix.charpoly_map]
  show ((ρ (θ w)).val.map ι).charpoly = _
  rw [k, Matrix.coe_units_inv, Matrix.charpoly_units_conj, show V.ρ w * υ.val = V.ρ w + V.ρ w * (υ.val - 1) by noncomm_ring]
  have c : Commute (V.ρ w) (υ.val - 1) := (cV w).symm.sub_right (Commute.one_right _)
  exact charpoly_add ((Commute.refl _).mul_right c) (c.isNilpotent_mul_left nil)

theorem unrAt_of_same {K : Fld} [NumberField K] {ρ : Rep p n} (hr : IsRep K ρ) {Q Q' : Ideal Zb} (hQ : Q.IsMaximal) (hQ' : Q'.IsMaximal)
    (e : Q'.under (𝓞 K) = Q.under (𝓞 K)) (h : RegularReciprocity.St.UnrAt K Q ρ) : RegularReciprocity.St.UnrAt K Q' ρ := by
  obtain ⟨g, hg, eg⟩ := (ArtinSoluble.R.Construct.samePl_iff (A := K) (w := ⟨Q', hQ'⟩) (v := ⟨Q, hQ⟩)).1 e
  intro s hs
  have m' : s ∈ (⟨Q', hQ'⟩ : ArtinSoluble.QPlace).I := hs.1
  rw [← eg] at m'
  have m : g⁻¹ * s * g ∈ Ine Q := ArtinSoluble.QPlace.mem_I_smul.1 m'
  have mk : g⁻¹ * s * g ∈ Gal K := mul_mem (mul_mem (inv_mem hg) hs.2) hg
  have k : ρ (g * (g⁻¹ * s * g)) = ρ g := by rw [hr.1 g hg _ mk, h _ ⟨m, mk⟩, mul_one]
  rw [show g * (g⁻¹ * s * g) = s * g by group, hr.1 s hs.2 g hg] at k
  exact mul_eq_right.1 k

theorem roots_smul (A : Matrix N N ℂ) {c : ℂ} (hc : c ≠ 0) : (c • A).charpoly.roots = A.charpoly.roots.map (c * ·) := by
  have h : (c • A).charpoly = Polynomial.C (c ^ Fintype.card N) * A.charpoly.comp (Polynomial.C c⁻¹ * Polynomial.X) := by
    refine Polynomial.funext fun z => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Matrix.eval_charpoly, Matrix.eval_charpoly, ← Matrix.det_smul]
    simp [smul_sub, ← Matrix.diagonal_smul, Pi.smul_def, hc]
  rw [h, Polynomial.roots_C_mul _ (pow_ne_zero _ hc)]
  conv_lhs => rw [(IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic]
  rw [Polynomial.multiset_prod_comp, Multiset.map_map]
  induction A.charpoly.roots using Multiset.induction with
  | empty => simp
  | cons z s ih =>
    have e : (Polynomial.X - Polynomial.C z).comp (Polynomial.C c⁻¹ * Polynomial.X) = Polynomial.C c⁻¹ * (Polynomial.X - Polynomial.C (c * z)) := by
      rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub, ← Polynomial.C_mul, inv_mul_cancel_left₀ hc]
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.roots_mul, ih, Function.comp_apply, e,
      Polynomial.roots_C_mul _ (inv_ne_zero hc), Polynomial.roots_X_sub_C, Multiset.map_cons, Multiset.singleton_add]
    refine mul_ne_zero ?_ (Multiset.prod_ne_zero fun m => ?_)
    · rw [Function.comp_apply, e]; exact mul_ne_zero (by simpa using hc) (Polynomial.X_sub_C_ne_zero _)
    · obtain ⟨y, -, hy⟩ := Multiset.mem_map.1 m
      simp [sub_eq_zero] at hy
      simpa [hc] using congrArg (Polynomial.coeff · 1) hy

theorem one_member {x : LF} {d : Fin 1 → ℕ} {U : ∀ j, WD x (d j)} {s : Fin 1 → ℂ} {V : WD x n} (h : LocalCorrespondence.WD.IsSum U s V)
    (N0 : V.N = 0) (unr : ∀ w, deg w = 0 → V.ρ w = 1) :
    (U 0).Unr ∧ ∀ w, deg w = -1 → (V.ρ w).charpoly.roots = ((U 0).ρ w).charpoly.roots.map ((x.q : ℂ) ^ (-s 0) * ·) := by
  obtain ⟨e, j, top, h⟩ := h
  rw [Fin.sum_univ_one] at e
  obtain ⟨hN, hρ⟩ := h 0
  generalize U 0 = W at hN hρ ⊢
  have top' : (j 0).mulVecLin.range = ⊤ := top_unique (top.ge.trans (iSup_le fun i => by rw [Fin.eq_zero i]))
  generalize j 0 = J at hN hρ top'
  generalize d 0 = m at e W J
  subst e
  obtain ⟨J, rfl⟩ : IsUnit J := Matrix.mulVec_surjective_iff_isUnit.1 ((LinearMap.range_eq_top (f := J.mulVecLin)).1 top')
  rw [N0, zero_mul] at hN
  refine ⟨⟨J.mul_right_eq_zero.1 hN.symm, ?_⟩, fun w dw => ?_⟩
  · refine top_unique fun y _ => Submodule.mem_iInf _ |>.2 fun w => Submodule.mem_iInf _ |>.2 fun dw => ?_
    have := hρ w
    rw [unr w dw, one_mul, show nrm (s 0) w = 1 by simp [nrm, dw], one_smul] at this
    have k : W.ρ w = 1 := J.mul_right_inj.1 (by rw [mul_one]; exact this.symm)
    simp [k]
  · have k : V.ρ w = J.val * (nrm (s 0) w • W.ρ w) * J⁻¹.val := by rw [mul_smul_comm, ← hρ, mul_assoc, J.mul_inv, mul_one]
    rw [k, Matrix.coe_units_inv, Matrix.charpoly_units_conj, show nrm (s 0) w = (x.q : ℂ) ^ (-s 0) by simp [nrm, dw], roots_smul]
    refine Complex.cpow_ne_zero_iff.2 (.inl (Nat.cast_ne_zero.2 ?_))
    exact Ideal.absNorm_eq_zero_iff.not.2 x.v.ne_bot

theorem unr_const {x : LF} {V : WD x n} (h : V.Unr) {Φ w : x.W} (e : deg w = deg Φ) : V.ρ w = V.ρ Φ := by
  have d0 : deg (Φ⁻¹ * w) = 0 := by
    have k : deg (Φ * (Φ⁻¹ * w)) = deg Φ + deg (Φ⁻¹ * w) := rfl
    rw [mul_inv_cancel_left] at k; omega
  have k : V.ρ (Φ⁻¹ * w) = 1 := Matrix.ext_iff_mulVec.2 fun y => by
    have m : y ∈ LinearMap.ker (Matrix.mulVecLin (V.ρ (Φ⁻¹ * w) - 1)) :=
      (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (h.2.ge (Submodule.mem_top (x := y))) _) d0
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero] at m
    exact m
  rw [← mul_inv_cancel_left Φ w, map_mul, k, mul_one]

theorem prod_roots {q : ℕ} {P : Polynomial ℂ} (mon : P.Monic) {s : Multiset ℂ} {x : ℝ}
    (e : P.roots = s.map ((q : ℂ) ^ (-(x : ℂ)) * ·)) :
    ((s.map fun z => z * (((q : ℝ) ^ (-x) : ℝ) : ℂ)).map fun z => Polynomial.X - Polynomial.C z).prod = P := by
  rw [show (s.map fun z => z * (((q : ℝ) ^ (-x) : ℝ) : ℂ)) = P.roots by
    rw [e]; refine Multiset.map_congr rfl fun z _ => ?_
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _), mul_comm]; simp]
  exact ((IsAlgClosed.splits P).eq_prod_roots_of_monic mon).symm

end ThetaMeasures.Desc.Match
