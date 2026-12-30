import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Hypotheses
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.LayersAndTori
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Enlargement
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Local.LocalGroups
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Twisting
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Evaluation
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Amitsur
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Valuation
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Weights
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.BanachRingSums

noncomputable section
namespace ArtinSoluble.D
open Filter Topology IsLocalRing BoundaryPointRing
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Data D} {L : D.TotallyRealLayer}
  {C : Type} [NormedField C] [NormedAlgebra (Qp p) C] {Z : Zeta Y C} {𝒯 : Torus Y L} {η : L.G →* (Qp p)ˣ}

namespace BoundaryPointRing

instance : IsInt p Y.O := ⟨Y.O_injective, Y.O_range⟩

instance : Nonempty (Y.𝕋 →ₐ[Y.O] Y.O) := ⟨Y.origin, fun a => by simp [ArtinSoluble.R.Family.origin, Y.axis_O]⟩

instance isPrime_𝔓 : Y.𝔓.IsPrime := RingHom.ker_isPrime _

theorem denoms_le : Y.denoms ≤ Y.𝔓.primeCompl := Submonoid.closure_le.2 fun _ h => h.2

theorem norm_point_le_one (x : Y.Pt) (a) : ‖ptC C x a‖ ≤ 1 := by simpa using pt_norm_le x a

theorem pt_gen' (B : P.Boundary p C) (x : Y.Pt) :
    ∃ s : Finset C, (∀ c ∈ s, B.j.IsIntegralElem c) ∧ ∀ a, ptC C x a ∈ Subring.closure (Set.range B.j ∪ s) := by
  classical
  obtain ⟨n, t, h1, h2⟩ := pt_gen x
  refine ⟨.image (fun i => algebraMap _ C (t i)) .univ, Finset.forall_mem_image.2 fun i _ => B.isIntegralElem_of_norm_le (h1 i), fun a => ?_⟩
  obtain ⟨c, hc⟩ := h2 a
  change algebraMap _ C (x a) ∈ _
  simp only [← hc, map_sum, Algebra.smul_def, map_mul]
  exact sum_mem fun i _ => mul_mem (Subring.subset_closure (.inl (B.padicInt_mem _))) (Subring.subset_closure (.inr (by simp)))

theorem norm_twist (ξ) (h : L.IsReal η) (g) : ‖((𝒯.twist ξ * η) g : Qp p)‖ = 1 := by
  have := P.Disc.norm_add_of_lt (a := 1) ((𝒯.norm_twist ξ h g).trans_eq norm_one.symm)
  rwa [add_sub_cancel, norm_one] at this

theorem twist_mul (θ ξ g) : 𝒯.twist (θ * ξ) g = θ (𝒯.π g) * 𝒯.twist ξ g := mul_left_comm _ _ _

theorem mul_mem_X {θ ξ τ} (h : IsOfFinOrder θ) (hξ : ξ ∈ 𝒯.X τ) : θ * ξ ∈ 𝒯.X τ := fun g hg s hs => by
  refine Eq.trans (congrArg (P.wtHom · s) (funext fun t => ?_)) (hξ g hg s hs)
  obtain ⟨n, hn⟩ := exists_pow h
  dsimp only [Function.comp]
  rw [twist_mul, Units.val_mul, P.padicLogarithm_mul₂ (norm_char _ _) (by simpa using norm_twist ξ L.isReal_one _),
    (P.padicLogarithm_eq_zero_iff (norm_char θ _)).2 (isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ n, NeZero.pos _, congrArg Units.val (hn _)⟩), zero_add]

variable (𝒯) in
theorem base_mem (z : P.Roots p) (i) : 𝒯.ξ₀ * 𝒯.ξ z i ∈ 𝒯.X Y.τ₁ := by
  rw [mul_comm]
  refine mul_mem_X (z.isOfFinOrder_θ _ _) fun g hg s hs => (P.wt_congr (Local.isOpen_H L g) fun t ht => ?_).trans (Y.χ₀_wt g hg s hs)
  dsimp only [Function.comp]
  rw [Local.loc_eq L ht, Local.loc_eq D.low (g := g) (s := t) ⟨ht.1, D.K_le_F ht.1⟩]
  exact 𝒯.ξ₀_eq _

variable (𝒯) in
theorem base_steep (z : P.Roots p) : IsSteep fun i => 𝒯.ξ₀ * 𝒯.ξ z i :=
  (isSteep_of (ξ := 𝒯.ξ z) z Fin.val_injective 0 fun _ => coord_θ z _).mul _

instance : NeZero D.f := ⟨by have := D.three_le; omega⟩

variable (Z) in
theorem tendsto_n (j i) : Tendsto (fun t => Z.n (j, i, t)) atTop (P.ofType D.f Z.τ₀ Y.τ₁) :=
  tendsto_inf.2 ⟨tendsto_atTop_mono (fun t => (Nat.le_mul_of_pos_left t (NeZero.pos D.f)).trans (Nat.le_add_left _ _)) tendsto_id,
    by simp [Zeta.n]⟩

theorem sz_takes {φ : ℕ → ℕ → Z.bd.F} {N : ℕ → ℝ} {u : ℕ → ℕ → ℕ → C} (h : ∀ j i, Z.bd.Takes (P.ofType D.f Z.τ₀ Y.τ₁) (φ j i) (u j i))
    (le : ∀ j i, ‖φ j i‖ ≤ N j) (lim : ∀ j, Tendsto (‖φ j ·‖) atTop (𝓝 (N j))) : HasSequenceValuation p (Lim.mk fun t => u t.1 t.2.1 (Z.n t)) N :=
  sz_of le lim (fun j i => (tendsto_of_takes (P.ofType_le _ _ _) (h j i)).comp (tendsto_n Z j i)) fun j i z =>
    ((tendsto_n Z j i).eventually (h j i).2).mono fun t e => e.symm.trans (by
      simpa [norm_le_zero_iff.1 z] using Z.bd.ι_algebraMap (Z.n (j, i, t)) 0)

variable (C) in
theorem sz_val (s : Seq Y) (a) : HasSequenceValuation p (s.val C a : Lim C) (‖s.x · a‖) := by
  have := sz_const p fun j => algebraMap _ C (s.x j a)
  simp only [norm_algebraMap'] at this
  exact this

theorem isUnit_iff {a : Val p C} : IsUnit a ↔ (Val p C).valuation 1 ≤ (Val p C).valuation a := by
  rw [ValuationSubring.valuation_eq_one_iff, map_one, ((Val p C).valuation_le_one a).ge_iff_eq]

variable (C) in
theorem isUnit_val (s : Seq Y) {a} (h : a ∉ Y.𝔓) : IsUnit (s.val C a) :=
  isUnit_iff.2 ((sz_const p fun _ => (1 : C)).le_of_tendsto (sz_val C s a) tendsto_const_nhds (s.unit a h) norm_one.le one_pos)

theorem eq_zero_of_val {s : Seq Y} (hs : s.Generic) {a} (h : s.val C a = 0) : a = 0 := by_contra fun ha => by
  obtain ⟨r, r0, k⟩ := hs.ne_zero a ha
  have : ∀ᶠ t : Idx in U3, algebraMap _ C (s.x t.1 a) = 0 := Lim.mk_eq (b := 0).1 (congrArg Subtype.val h)
  simp only [eventually_tripleUltrafilter_iff, eventually_const, map_eq_zero] at this
  obtain ⟨j, h1, h2⟩ := (k.and this).exists
  exact norm_pos_iff.1 (r0.trans_le h1) h2

theorem residue_eq {a b : Val p C} {c : Qp p} (hc : ‖c - 1‖ < 1) (h : (a : Lim C) = Lim.of C (fun _ => c) * b) :
    residue _ a = residue _ b := by
  let d : Val p C := ⟨Lim.of C ((fun _ => c) - 1), of_mem_val fun _ => by simpa using hc.le⟩
  have e : a - b = d * b := Subtype.ext (by simp [d, h, sub_mul])
  refine Ideal.Quotient.eq.2 (e ▸ Ideal.mul_mem_right _ _ fun hd => ?_)
  have := ((sz_const p fun _ => (1 : C)).le_iff (sz_const p fun _ => algebraMap _ C (c - 1))).1 (isUnit_iff.1 hd) (2 - ‖c - 1‖) (by linarith)
  simp only [eventually_const, norm_one, norm_algebraMap'] at this
  nlinarith

theorem exists_coeff {A R σ : Type} [CommRing A] [CommRing R] [Fintype σ] [DecidableEq σ] [PComplete p A] [PComplete p R] {f : A →+* R}
    {r : Iwasawa A (Multiplicative (σ → ℤ_[p]))} (h : Iwasawa.mapCoeff _ f r ≠ 0) : ∃ m, f ((ser r).coeff m) ≠ 0 := by
  rwa [← map_ne_zero_iff _ ser.injective, ser, Iwasawa.coords_mapCoeff, MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero] at h

instance : CharP (Y.𝕋 ⧸ Y.𝔓) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, ArtinSoluble.R.Family.𝔓, RingHom.mem_ker, map_natCast,
    ← map_natCast (algebraMap (ResidueField Y.O) _), CharP.cast_eq_zero, map_zero])

theorem aeval_notMem {g : L.G} {i} (hg : 𝒯.l i g ≠ 0) {Q : Polynomial Y.𝕋} (hQ : Q.coeff 0 ∉ Y.𝔓) :
    Q.aeval (Iwasawa.of Y.𝕋 (𝒯.π g)) ∉ 𝒯.𝔔 := fun h => by
  obtain ⟨K, _, j, hj⟩ : ∃ (K : Type) (_ : Field K) (j : Y.𝕋 ⧸ Y.𝔓 →+* K), Function.Injective j :=
    ⟨FractionRing (Y.𝕋 ⧸ Y.𝔓), inferInstance, _, IsFractionRing.injective _ _⟩
  have := charP_of_injective_ringHom hj p
  have h := congrArg (Iwasawa.mapCoeff _ j) (RingHom.mem_ker.1 h)
  rw [map_zero, Iwasawa.mapCoeff_mapCoeff, Polynomial.map_aeval_eq_aeval_map (φ := j.comp (Ideal.Quotient.mk _))
    (RingHom.ext fun a => (Iwasawa.mapCoeff_algebraMap _ a).symm), Iwasawa.mapCoeff_of] at h
  refine nonZeroDivisors.ne_zero (Iwasawa.isPrimitive_aeval (fun k => ?_) fun k => hQ ?_).mem_nonZeroDivisors h
  · exact hg (congrArg (·.toAdd i) k.eq_one')
  · have := congrArg (·.coeff 0) k
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, map_eq_zero, RingHom.comp_apply, map_eq_zero_iff j hj,
      Ideal.Quotient.eq_zero_iff_mem] using this

end BoundaryPointRing

theorem Seq.exists_monomial (Y : Data D) : ∃ s : Seq Y, s.Monomial := by
  obtain ⟨z⟩ := P.Roots.nonempty (p := p)
  have fin (j) : IsOfFinOrder (xi z (Fin.val (n := D.d)) j) := z.isOfFinOrder_θ _ _
  choose f f1 f2 using fun j => exists_eval (algebraMap Y.O (Qp p)) (fin j)
  let x (j) : Y.Pt := AlgHom.comp ⟨f j, f1 j⟩ ⟨Y.axis, Y.axis_O⟩
  have le (a) : ‖ptC ℂ_[p] (Algebra.ofId Y.O (Qp p)) a‖ ≤ 1 := (norm_algebraMap' ℂ_[p] _).trans_le (IsInt.norm_le (p := p) a)
  refine ⟨⟨x, fun _ => pt_norm_le _, fun a ha => ?_⟩, fun j => ⟨⟨f j, f1 j⟩,
    (exists_pow (fin j)).imp fun n h g => (congrArg (· ^ _) (f2 j g)).trans (congrArg Units.val (h g)), fun _ => rfl⟩, fun d hd => ?_⟩
  swap
  · obtain ⟨m, h1, h2⟩ := (isSteep_xi z Fin.val_injective).tendsto_map _ le (ser (Y.axis d))
    obtain ⟨k, hk⟩ := exists_coeff (f := .id Y.O) (r := Y.axis d) fun e => hd (by
      simp [ArtinSoluble.R.Family.origin, show Y.axis d = 0 by simpa using e])
    have m0 := (h1 k).trans_lt' (norm_pos_iff.2 (by
      exact (map_ne_zero (algebraMap (Qp p) ℂ_[p])).2 ((map_ne_zero_iff _ Y.O_injective).2 hk)))
    refine ((h2.mono_left Nat.hyperfilter_le_atTop).eventually_const_lt m0).mono fun j h => ?_
    rw [← eval_eq _ _ (f1 j) (f2 j), norm_algebraMap'] at h; exact norm_pos_iff.1 h
  obtain ⟨m, h1, h2⟩ := (isSteep_xi z Fin.val_injective).tendsto_map _ le (ser (Y.axis a))
  obtain ⟨k, hk⟩ := exists_coeff (f := residue Y.O) (r := Y.axis a) ha
  rw [(le _).antisymm (((IsInt.norm_unit (p := p) ((residue_ne_zero_iff_isUnit _).1 hk)).trans (norm_algebraMap' ℂ_[p] _).ge).trans (h1 k))] at h2
  refine (h2.mono_left Nat.hyperfilter_le_atTop).congr fun j => ?_
  rw [← eval_eq _ _ (f1 j) (f2 j), norm_algebraMap']; rfl

theorem Seq.extends (s : Seq Y) : Y.Extends (s.val C) := fun m => isUnit_val C s (denoms_le m.2)

namespace Zeta
variable (Z 𝒯) (s : Seq Y)

theorem crit_mem (t) : Z.crit 𝒯 t ∈ 𝒯.X Y.τ₁ := mul_mem_X (P.Roots.isOfFinOrder_θ _ _ _) (base_mem _ _ _)

theorem exists_bd : ∃ f, Z.IsBd 𝒯 s f := by
  choose g g0 g1 g2 using fun t : Idx => exists_point (s.x t.1) (Z.crit 𝒯 t)
  exact ⟨((Lim.of C).comp (RingHom.pi g)).codRestrict _ fun r => of_mem_val (g0 · r), g, fun t => ⟨RingHom.ext (g1 t), g2 t⟩, fun _ => rfl⟩

variable {Z 𝒯 s} {f : 𝒯.Λ →+* Val p C}

theorem IsBd.coe (h : Z.IsBd 𝒯 s f) (r) : (f r : Lim C) = Lim.mk fun t => P.ev ((ser r).map (ptC C (s.x t.1))) (Z.crit 𝒯 t) := by
  obtain ⟨g, h, e⟩ := h
  exact (e r).trans (congrArg Lim.mk (funext fun t => eval_eq C _ (RingHom.congr_fun (h t).x) (h t).ξ r))

theorem IsBd.of (h : Z.IsBd 𝒯 s f) (a) : (f (Iwasawa.of _ a) : Lim C) = Lim.of C fun t => (Z.crit 𝒯 t a).1 :=
  let ⟨_, h, e⟩ := h; (e _).trans (congrArg _ (funext fun t => (h t).ξ a))

theorem IsBd.eq (h : Z.IsBd 𝒯 s f) : f.comp (algebraMap _ _) = s.val C ∧ 𝒯.U f = Z.U 𝒯 s 1 := by
  have e : f.comp (algebraMap _ _) = s.val C := let ⟨_, h, e⟩ := h
    RingHom.ext fun a => Subtype.ext ((e _).trans (congrArg (Lim.of C) (funext fun t => RingHom.congr_fun (h t).x a)))
  refine ⟨e, congrArg₂ (fun a b => (Y.rep L a).twist b) e (MonoidHom.ext fun g => Units.ext (Subtype.ext ?_))⟩
  have k (a : ℤ_[p]) : (f (algebraMap _ _ a) : Lim C) = Lim.of C fun _ => zq a :=
    (congrArg Subtype.val (RingHom.congr_fun e (algebraMap _ _ a))).trans (congrArg (Lim.of C) (funext fun t => pt_padic (s.x t.1) _ a))
  refine (congrArg₂ (· * ·) (k _) (h.of (𝒯.π g))).trans ?_
  rw [coe_valChar C fun _ _ => (norm_twist _ L.isReal_one _).le, ← map_mul]
  simp only [mul_one]; rfl

theorem IsBd.coeff_le (h : Z.IsBd 𝒯 s f) (r m) : (Val p C).valuation (s.val C ((ser r).coeff m)) ≤ (Val p C).valuation (f r) := by
  classical
  have : IsUltrametricDist C := .of_normedAlgebra (Qp p)
  have H (x : Y.Pt) : ∃ a N, Z.bd.IsTw (Pi.single 𝒯.ell 1) (P.ev ((ser r).map (ptC C x))) a ∧ ‖x ((ser r).coeff m)‖ ≤ N ∧
      (∀ k, ‖a.coeff k‖ ≤ N) ∧ Tendsto (fun i => ‖P.ev a (𝒯.ξ₀ * 𝒯.ξ Z.bd.toRoots i)‖) atTop (𝓝 N) := by
    obtain ⟨u, u1, u2⟩ := pt_gen' Z.bd x
    obtain ⟨a, a1, a2⟩ := Z.bd.exists_tw (Pi.single 𝒯.ell 1) u u1 ((ser r).map (ptC C x)) fun _ => u2 _
    have : IsNoetherianRing (Z.bd.O u) := by
      let _ := Z.bd.wit.toAlgebra
      rw [show Z.bd.O u = _ from (Algebra.adjoin_eq_ring_closure (R := WittVector p Z.bd.T) (algebraMap C Z.bd.F '' u)).symm]
      exact isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨_, u.finite_toSet.image _, rfl⟩)
    obtain ⟨k, k1, k2⟩ := (base_steep 𝒯 Z.bd.toRoots).tendsto_ev (Z.bd.O u).subtype (fun a => Z.bd.norm_O u1 a.2) (a := a)
      fun k => ⟨⟨_, a2 k⟩, rfl⟩
    obtain ⟨o, ho⟩ := exists_max (ptC C x) (norm_point_le_one x) ((ser r).coeff ·)
    refine ⟨a, _, a1, ?_, k1, k2⟩
    rw [← gauss_ev (p := p) k1, gauss_of_isTw _ a1 ho, ← norm_algebraMap' C]
    exact ho m
  choose a N h1 h2 h3 h4 using fun j => H (s.x j)
  rw [h.coe]
  exact (sz_val C s _).le (sz_takes (fun j i => ((h1 j).2 _).imp id (P.ofType_le _ _ _ ·)) (fun j _ => P.Disc.norm_ev_le (h3 j) _) h4 :)
    (fun _ => norm_nonneg _) h2

theorem IsBd.isUnit (h : Z.IsBd 𝒯 s f) {r} (hr : r ∉ 𝒯.𝔔) : IsUnit (f r) :=
  let ⟨m, hm⟩ := exists_coeff (f := Ideal.Quotient.mk Y.𝔓) hr
  isUnit_iff.2 ((isUnit_iff.1 (isUnit_val C s (Ideal.Quotient.eq_zero_iff_mem.not.1 hm))).trans (h.coeff_le r m))

theorem IsBd.injective (h : Z.IsBd 𝒯 s f) (hs : s.Generic) : Function.Injective f :=
  (injective_iff_map_eq_zero _).2 fun r e => (map_eq_zero_iff _ ser.injective).1 (MvPowerSeries.ext fun m =>
    eq_zero_of_val (C := C) hs (by simpa [e] using h.coeff_le r m))

variable (Z 𝒯 s)

theorem isUnit_eval (h : L.IsReal η) {g : L.G} {i} (hg : 𝒯.l i g ≠ 0) (Q : Polynomial Y.Loc) (hQ : Q.coeff 0 = 1) :
    IsUnit (Q.eval₂ (IsLocalization.lift (s.extends (C := C))) (valChar C (fun t => 𝒯.twist (Z.crit 𝒯 t) * η) g : Val p C)) := by
  obtain ⟨f, hf⟩ := Z.exists_bd 𝒯 s
  obtain ⟨b, hb, e⟩ := IsLocalization.integerNormalization_spec Y.denoms Q
  generalize IsLocalization.integerNormalization Y.denoms Q = R at e
  have R0 : R.coeff 0 = b := IsLocalization.injective Y.Loc (denoms_le.trans Y.𝔓.primeCompl_le_nonZeroDivisors) (by
    rw [← Polynomial.coeff_map, e, Polynomial.coeff_smul, hQ, Algebra.algebraMap_eq_smul_one])
  have u := hf.isUnit (aeval_notMem hg (Q := R) (R0 ▸ denoms_le hb))
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hf.eq.1, ← IsLocalization.lift_comp (S := Y.Loc) (s.extends (C := C)),
    ← Polynomial.eval₂_map, e, Algebra.smul_def, Polynomial.eval₂_mul] at u
  refine .of_map (residue _) _ ?_
  rw [Polynomial.hom_eval₂, residue_eq (b := f (Iwasawa.of _ (𝒯.π g))) (𝒯.norm_twist 1 h g), ← Polynomial.hom_eval₂]
  · exact (isUnit_of_mul_isUnit_right u).map _
  rw [coe_valChar C fun _ _ => (norm_twist _ h _).le, hf.of, ← map_mul]
  exact congrArg _ (funext fun t => by simp [Torus.twist]; ring)

theorem isUnit_det (h : L.IsReal η) {g : L.G} {i} (hg : 𝒯.l i g ≠ 0) : IsUnit (1 - Z.U 𝒯 s η g).det ∧
    IsUnit ((valChar C (fun t => 𝒯.twist (Z.crit 𝒯 t) * η) g : Val p C) - 1) := by
  refine ⟨?_, by simpa using (Z.isUnit_eval 𝒯 s h hg (1 - .X) (by simp)).neg⟩
  have := Z.isUnit_eval 𝒯 s h hg (Y.ρ.res L.le g).charpolyRev (by rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev])
  rw [Amitsur.eval₂_charpolyRev] at this
  rw [Zeta.U, Fam.rep, dif_pos s.extends]
  exact this

end Zeta
end ArtinSoluble.D
