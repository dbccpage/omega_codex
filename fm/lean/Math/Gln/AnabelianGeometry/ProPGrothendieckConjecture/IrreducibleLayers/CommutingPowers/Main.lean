import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowers.UniformExponent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowers.ActionAtPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.ChainRule
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row

noncomputable section
namespace ProPGrothendieck.IR
open Matrix Module MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped MvPowerSeries.WithPiTopology
set_option maxHeartbeats 600000 in
theorem smallLayersNoCommutingPowers_of_projective (jb : ProPGrothendieck.IR.ProjectivePGroupCommutingPowers) : ProPGrothendieck.IR.SmallLayersNoCommutingPowers := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf inn con E _ _ _ _ κ M O O' h x χ cκ eG cr _ _ u _ ir
  subst eG
  by_contra! H
  obtain ⟨f1, f2, f3, -⟩ := foxVectorStatement_holds p Q g a b _ hp pp sf inn con O h x χ cr u
  have jm k m := (foxMatrixStatement_of_foxVector foxVectorStatement_holds p Q g a b _ hp pp sf inn con O h x χ cr u k m).1
  obtain ⟨h2, kc, kb⟩ := surfaceFoxMatrixProducts_of foxVectorStatement_holds p Q g a b _ hp pp sf inn con O h x χ cr u
  obtain ⟨k, t, kT, kJ, t0⟩ := (gi_of foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) seriesVanishingAtTorsionPoints_holds p Q g a b _ hp pp sf inn con O h x χ cr u).1 ir
  have ce e : Continuous (κ e) := cκ.comp (.prodMk_right e)
  let r (e : E) (y : O) : O := ⟨κ e y, cr.2 _ (ce e) _ y.2⟩
  have rm a b y : r (a * b) y = r a (r b y) := Subtype.ext (by simp [r])
  have r1 y : r 1 y = y := Subtype.ext (by simp [r])
  have rc y : Continuous (r · y) := (cκ.comp (.prodMk_left y.1)).subtype_mk _
  let N : Subgroup E :=
    { carrier := {e | ∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (r e y) = l y}
      mul_mem' := fun c d l m y => by rw [rm, c l m, d l m]
      one_mem' := fun l _ y => by rw [r1]
      inv_mem' := fun c l m y => by rw [← c l m, ← rm, mul_inv_cancel, r1] }
  have : CompactSpace N := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    change IsClosed {e | ∀ _, _}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun m => isClosed_iInter fun y => isClosed_eq (X := ℤ_[p]) (continuous_toAdd.comp (m.comp (rc y))) continuous_const))
  let s (a : N) : O → O := r (a⁻¹ : N)
  have sT a : s a ∈ HomologyTrivialStabilizer₂ p (cs κ.range) O := ⟨⟨_, ⟨_, ⟨_, rfl⟩, rfl⟩, fun _ => rfl⟩, a⁻¹.2⟩
  have this (i) : ∃ a, s a = k i := by
    obtain ⟨⟨_, ⟨_, ⟨e, rfl⟩, rfl⟩, c⟩, d⟩ := kT i
    have z : r e = k i := funext fun y => Subtype.ext (c y).symm
    exact ⟨⟨e, fun l m y => z ▸ d l m y⟩⁻¹, by simp only [s, inv_inv, z]⟩
  choose e he using this
  simp only [← he] at kJ
  let i₀ : Fin h ⊕ Fin h := .inl ⟨0, by omega⟩
  have X0 : (X i₀ : SurfacePowerSeriesRing p h) ≠ 0 := fun e => one_ne_zero ((coeff_index_single_self_X _).symm.trans (congrArg _ e))
  have rep (K : Type) [Field K] (ev : SurfacePowerSeriesRing p h →+* K) := exists_action_at_point_trace_eq kb jm (κ := s) (funext fun y => by simp [s, r1]) (fun a b => funext fun y => by simp [s, rm]) sT kJ ev (i := i₀)
  obtain ⟨m, m0, co⟩ := commute_pow_uniform_exponent (p := p) jb (2 * h - 2)
  choose J τ δ j using fun a => jm _ (sT a)
  have pt (ev : SurfacePowerSeriesRing p h →+* ℂ_[p]) (cv : Continuous ev) (n : ℕ) (hn : ∀ i, (1 + ev (X i)) ^ p ^ n = 1) (n0 : ev (X i₀) ≠ 0) (d0 : ev t.det ≠ 0) v v' w :
      ev (τ (w * (v ^ m * v' ^ m))) = ev (τ (w * (v' ^ m * v ^ m))) := by
    obtain ⟨_, rk, ρ, sp, ac⟩ := rep _ ev n0 d0
    have : Nontrivial (OrthogonalModSpan (ev ∘ X)) := nontrivial_of_finrank_pos (R := ℂ_[p]) (by omega)
    replace f2 := f2 _ ev cv
    set ψ := ev.toMonoidHom.comp χ
    have cψ : Continuous ψ := cv.comp u.2.2.1
    have ex i : ψ (x i) = 1 + ev (X i) := by simp [ψ, u.2.2.2]
    have pm {c} (m : c ∈ ContinuousTwistedCocycles ψ) : c ∘ x ∈ SymplecticOrthogonal (ev ∘ X) := (mem_symplecticOrthogonal_iff _ _).2 ((f2 _).2 ⟨c, m, rfl⟩)
    have zs a {c} (m : c ∈ ContinuousTwistedCocycles ψ) : c ∘ s a ∈ ContinuousTwistedCocycles ψ := comp_mem_continuousTwistedCocycles₂ (k := s a) (((ce _).comp continuous_subtype_val).subtype_mk _) (fun _ _ => Subtype.ext (map_mul (κ _) _ _)) (fun y => congrArg ev (by
      rw [← inv_mul_cancel_right (s a y) y, map_mul, (kc _).2.1.2 fun l c => by rw [map_mul, (sT a).2 l c, map_inv, mul_inv_cancel], one_mul])) m
    have act a {c} (m : c ∈ ContinuousTwistedCocycles ψ) : ρ a (Submodule.Quotient.mk ⟨_, pm m⟩) = Submodule.Quotient.mk ⟨_, pm (zs a m)⟩ := by
      obtain ⟨w, e1, e2⟩ := (ac a _ _ _ (j a)).1 ⟨_, pm m⟩
      exact e2.trans (congrArg _ (Subtype.ext (e1.trans (funext fun i => ((j a).1 i _ ev cv c m).symm))))
    have su (v : OrthogonalModSpan (ev ∘ X)) : ∃ c, ∃ m : c ∈ ContinuousTwistedCocycles ψ, v = Submodule.Quotient.mk ⟨_, pm m⟩ := by
      obtain ⟨⟨w, m⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      obtain ⟨c, l, rfl⟩ := (f2 w).1 ((mem_symplecticOrthogonal_iff _ _).1 m)
      exact ⟨c, l, rfl⟩
    have tor y : ψ y ^ p ^ n = 1 := by
      obtain ⟨ev', -, e'⟩ := f3 ((TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p]).toMonoidHom.comp (ψ ^ p ^ n)) (TrivSqZeroExt.continuous_inl.comp (cψ.pow _))
      have e' y : klF ev' (χ y) = ψ y ^ p ^ n := congrArg TrivSqZeroExt.fst (DFunLike.congr_fun e' y)
      refine (e' y).symm.trans (kl_one f1 _ (fun i => ?_) y)
      have := e' (x i)
      rwa [ex, hn, u.2.2.2, map_add, map_one, add_eq_left] at this
    have p0 : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    obtain ⟨P, le, cP, va⟩ := H ⟨ψ.ker.map O.subtype, cr.1.isOpenMap_subtype_val _ (ψ.ker.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset
      ((isOpen_lt (cψ.sub continuous_const).norm continuous_const).mem_nhds (show ‖ψ 1 - 1‖ < _ by simpa using p0)) fun y m => eq_of_pow_pow_eq_of_norm_sub_one_lt n m (by simpa using p0) (by rw [tor, one_pow])))⟩
    have lo : P ≤ O := le.trans (Subgroup.map_subtype_le _)
    have lk y : ψ (Subgroup.inclusion lo y) = 1 := by
      obtain ⟨z, c, d⟩ := le y.2
      exact (congrArg ψ (Subtype.ext d.symm)).trans c
    obtain ⟨h', x', χ', u'⟩ := universalStatement_holds p Q g a b _ hp pp sf inn con P cP.1
    obtain ⟨-, kc', -⟩ := surfaceFoxMatrixProducts_of foxVectorStatement_holds p Q g a b _ hp pp sf inn con P h' x' χ' cP u'
    have := P.quotient_finite_of_isOpen cP.1
    have eq (a a' : N) (q : ∀ l : P →* Multiplicative ℤ_[p], Continuous l → ∀ y z z' : P, z = κ (a⁻¹ : N) y → z' = κ (a'⁻¹ : N) y → l z = l z') : ρ a = ρ a' := LinearMap.ext fun v => by
      obtain ⟨c, m, rfl⟩ := su v
      rw [act a m, act a' m, Submodule.Quotient.eq]
      have := coboundary_of_cocycle_pow_eq_zero (mem_Zc_iff_continuous_cocycle.1 (sub_mem (zs a m) (zs a' m))).2 fun y => by
        obtain ⟨n, n0, -, o⟩ := P.exists_pow_mem_of_index_ne_zero P.finiteIndex_of_finite_quotient.1 y
        obtain ⟨l, ho, hl⟩ := exists_extension_of_continuous_additive₂ (f := fun y => c (Subgroup.inclusion lo y)) cP.1 ((mem_Zc_iff_continuous_cocycle.1 m).1.comp (continuous_subtype_val.subtype_mk _)) fun u v => by simp [(mem_Zc_iff_continuous_cocycle.1 m).2, lk]
        let z (a : N) : P := ⟨_, cP.2 _ (ce (a⁻¹ : N)) _ o⟩
        have e1 := (kc' (z a * (z a')⁻¹)).2.2.1 ((kc' _).2.1.2 fun l c => by rw [map_mul, q l c ⟨_, o⟩ (z a) (z a') rfl rfl, map_inv, mul_inv_cancel]) l ho
        have e2 := ho.2.2 _ (z a * (z a')⁻¹).2 _ (z a').2
        rw [e1, zero_add, ← Subgroup.coe_mul, inv_mul_cancel_right, hl, hl] at e2
        exact ⟨n, n0.ne', sub_eq_zero.2 e2⟩
      refine Submodule.mem_span_singleton.2 ⟨(c ∘ s a - c ∘ s a') (x i₀) / ev (X i₀), funext fun i => ?_⟩
      have := this (x i) (x i₀)
      rw [ex, ex, add_sub_cancel_left, add_sub_cancel_left] at this
      exact (div_mul_eq_mul_div ..).trans (div_eq_of_eq_mul n0 this.symm)
    rw [← (ac _ _ _ _ (j _)).2, ← (ac _ _ _ _ (j _)).2]
    simp only [map_mul, map_pow]
    rw [(co _ N ρ rk sp (fun φ v => ?_) (fun a z o => ?_) (fun v v' => ?_) v v').eq]
    · obtain ⟨c, m, rfl⟩ := su v
      obtain ⟨Φ, hΦ⟩ := (φ ∘ₗ Submodule.mkQ _).exists_extend
      exact (Φ.continuous_of_finiteDimensional.comp (continuous_pi fun i => (mem_Zc_iff_continuous_cocycle.1 m).1.comp ((rc (x i)).comp (continuous_subtype_val.comp continuous_inv)))).congr
        fun a => (LinearMap.congr_fun hΦ ⟨_, pm (zs a m)⟩).trans (congrArg φ (act a m).symm)
    · obtain ⟨v, o⟩ := o.exists_hasEigenvector
      have f := isInducedOnOrthogonalQuotient_aeval (ac a _ _ _ (j a)).1 ((J a).map ev).charpoly
      rw [aeval_self_charpoly] at f
      have := End.aeval_apply_of_hasEigenvector (p := ((J a).map ev).charpoly) o
      rw [isInducedOnOrthogonalQuotient_unique f (A' := 0) fun w => ⟨0, by simp, rfl⟩] at this
      refine norm_charpoly_root_sub_one_lt _ (fun i l => ?_) ((smul_eq_zero.1 this.symm).resolve_right o.2)
      have := (cv.tendsto 0).comp (WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (f := (J a - 1) i l) (by
        have : constantCoeff (J a i l) = _ := congrFun (congrFun (j a).2.1 i) l
        rw [Matrix.sub_apply, map_sub, this, one_apply, one_apply]
        split_ifs <;> simp))
      rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
      simpa [Function.comp_def, one_apply, apply_ite ev] using this
    · obtain ⟨n, n0, q⟩ := va _ ⟨_, ⟨(v'⁻¹ : N), rfl⟩, rfl⟩ _ ⟨_, ⟨(v⁻¹ : N), rfl⟩, rfl⟩
      have it e : (κ e)^[n] = κ (e ^ n) := by rw [map_pow]; exact (hom_coe_pow (fun f : MulAut Q => ⇑f) rfl (fun _ _ => rfl) _ _).symm
      refine ⟨n, n0, ?_⟩
      simp only [commute_iff_eq, ← map_pow, ← map_mul]
      exact eq _ _ fun l c y z z' e e' => q l c y z z' (by rw [it, it]; simpa using e) (by rw [it, it]; simpa using e')
  have key v v' w : τ (w * (v ^ m * v' ^ m)) = τ (w * (v' ^ m * v ^ m)) := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 (MvPowerSeries.ext fun d => ?_)).resolve_left (mul_ne_zero X0 t0))
    have := seriesVanishingAtTorsionPoints_holds p _ Unit (fun _ => X i₀ * t.det * (τ (w * (v ^ m * v' ^ m)) - τ (w * (v' ^ m * v ^ m)))) (fun _ => 1) (fun ev c ⟨n, hn⟩ => by
      rw [Fintype.sum_unique, one_mul, map_mul, map_mul, map_sub, mul_eq_zero, mul_eq_zero, sub_eq_zero]
      exact or_iff_not_imp_left.2 fun z => pt ev c n hn (not_or.1 z).1 (not_or.1 z).2 v v' w) d
    rw [Fintype.sum_unique, one_mul] at this
    exact Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective (this.trans (map_zero _).symm))
  let R := MvPowerSeries (Fin h ⊕ Fin h) ℚ_[p]
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  let K := FractionRing R
  let φ : SurfacePowerSeriesRing p h →+* R := MvPowerSeries.map PadicInt.Coe.ringHom
  let ev := (algebraMap R K).comp φ
  have inj : Function.Injective ev := (IsFractionRing.injective R K).comp fun f f' e => MvPowerSeries.ext fun d => Subtype.ext (congrArg (coeff d) e)
  obtain ⟨_, rk, ρ, sp, ac⟩ := rep K ev ((map_ne_zero_iff _ inj).2 X0) ((map_ne_zero_iff _ inj).2 t0)
  have al {W : Type} [AddCommGroup W] [Module K W] (f f' : End K (OrthogonalModSpan (ev ∘ X)) →ₗ[K] W) (q : ∀ a, f (ρ a) = f' (ρ a)) : ∀ A, f A = f' A := LinearMap.congr_fun (LinearMap.ext_on_range sp q)
  have c1 v v' : Commute (ρ v ^ m) (ρ v' ^ m) := sub_eq_zero.1 (eq_zero_of_trace_mul_eq_zero (al (LinearMap.trace _ _ ∘ₗ LinearMap.mulRight K _) 0 fun w => by
    have := congrArg ev (key v v' w)
    rw [← (ac _ _ _ _ (j _)).2, ← (ac _ _ _ _ (j _)).2] at this
    simp only [map_mul, map_pow] at this
    exact (congrArg _ (mul_sub ..)).trans ((map_sub ..).trans (sub_eq_zero.2 this))))
  have c2 v A (c : Commute A (ρ v ^ m)) : Commute A (ρ v) := by
    have d := (ac v _ _ _ (j v)).1
    obtain ⟨q, e⟩ := exists_aeval_pow_eq_self (R := R) (n := Fintype.card (Fin h ⊕ Fin h)) constantCoeff (N := m) (isUnit_iff_constantCoeff.2 (by simpa using m0)) ((J v).map ev) _ ((J v).map φ).charpoly_monic
      (by rw [← Polynomial.aeval_map_algebraMap K, ← charpoly_map]; exact aeval_self_charpoly _) (by
        rw [← charpoly_map, ← charpoly_one, show ((J v).map φ).map constantCoeff = ((J v).map constantCoeff).map PadicInt.Coe.ringHom from rfl, (j v).2.1, Matrix.map_one _ (map_zero _) (map_one _)])
    have f := isInducedOnOrthogonalQuotient_aeval (isInducedOnOrthogonalQuotient_aeval d (.X ^ m)) (q.map (algebraMap R K))
    rw [Polynomial.aeval_X_pow, Polynomial.aeval_X_pow, Polynomial.aeval_map_algebraMap, e] at f
    rw [isInducedOnOrthogonalQuotient_unique d f, Polynomial.aeval_eq_sum_range]
    exact Commute.sum_right _ _ _ fun n _ => (c.pow_right n).smul_right _
  have c3 A B : A * B = B * A := al (LinearMap.mulLeft K A) (LinearMap.mulRight K A) (fun v => al (LinearMap.mulRight K (ρ v)) (LinearMap.mulLeft K (ρ v)) (fun w => (c2 v _ (c2 w _ (c1 v w)).symm).eq) A) B
  let β := finBasisOfFinrankEq K _ rk
  let i : Fin (2 * h - 2) := ⟨0, by omega⟩
  let l : Fin (2 * h - 2) := ⟨1, by omega⟩
  have := congrArg (β.coord i) (LinearMap.congr_fun (c3 ((β.coord i).smulRight (β i)) ((β.coord l).smulRight (β i))) (β l))
  simp [i, l] at this
end ProPGrothendieck.IR
