import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part31
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part36
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.FreeBasis

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open Filter Topology Multiplicative AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups ProPGrothendieck.CuspidalExtension ProPGrothendieck.SO ProPGrothendieck.SO.M ProPGrothendieck.SO.C ProPGrothendieck.SO.U ProPGrothendieck.SO.FiniteOrbits₃
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
theorem ne_of (uv : IR.UV) (fn : VirtuallySolubleAction.FiniteOrbitOfAllLayers) (ns : ActionNotSoluble) (tl : TL) (iw : IrreducibleOffFinitelyManyWalls) (tz : FirstMarkedMotiveStatement) (sy : SecondMarkedMotiveStatement) (la : CurveAtEachPlace.LA) (k4 : K4) : IrreducibleMotivesCurve.SecondReductionStatement₃ := by
  intro p _ Y k G k0 gd rg K Ω E _ _ _ _ _ _ _ _ X ι α ea eb hα lc mw nx
  have c : Continuous fun z : E × Y.Q => α z.1 z.2 := (X.j.continuous.isClosedEmbedding X.inj).isInducing.continuous_iff.2 
    (((continuous_fst.mul (X.j.continuous.comp continuous_snd)).mul continuous_fst.inv).congr fun z => (hα _ _).symm)
  have i : MulAut.conj.range ≤ α.range := by rintro _ ⟨q, rfl⟩; exact ⟨X.j q, MulEquiv.ext fun y => X.inj (by simp [hα])⟩
  have cP : ∀ s ∈ α.range, Continuous s := by rintro _ ⟨e, rfl⟩; exact c.comp (Continuous.prodMk_right e)
  have as {T} (t : IR.ForallSurfaceGroupAutomorphisms T) : T p Y.Q MulAut.conj.range := t p Y.Q Y.g Y.a Y.b _ Y.odd (proP_surfaceGroup Y) Y.sf le_rfl (by rintro _ ⟨q, rfl⟩; exact ⟨continuous_mulAut_conj₃ q, fun l m _ _ => by simp [om]⟩)
  have nf : ∀ z, FiniteOrbits₃.HasFiniteCyclicOrbit α z → z = 1 := fun z o => by simpa [CuspGroups₄] using nx z (o.mono fun e => Exists.imp fun q a => ⟨_, a, hα e z⟩)
  have ls : ∀ (N : OpenSubgroup Y.Q) v, ∃ O ≤ N, Ba p G O.toSubgroup (O.toSubgroup ⊓ G.D v) α := fun N v => by
    obtain ⟨U, u, H⟩ := tz p Y k G k0 gd rg K Ω E X ι α ea eb hα lc N v
    obtain ⟨O, fk, ir⟩ := tl p Y E α c i nf (ns p Y k G k0 gd rg K Ω E X ι α ea eb hα lc) U
    obtain ⟨l₀, n, c₀, H⟩ := H O fk
    obtain ⟨S, s1, s2⟩ := iw p Y E α c i O ir
    obtain ⟨_, ⟨l₁, c₁, rfl⟩, a⟩ := V.exists_mem_forall_ne_zero_of_add_closed (S := {w : S → ℤ_[p] | ∃ l : O.toSubgroup →* Multiplicative ℤ_[p], Continuous l ∧ w = fun y => (l y.1).toAdd}) ⟨_, l₀, c₀, rfl⟩
      (by rintro _ ⟨l, a, rfl⟩ _ ⟨m, b, rfl⟩; exact ⟨l * m, a.mul b, rfl⟩) fun y => let ⟨l, a, b⟩ := s1 y y.2; ⟨_, ⟨l, a, rfl⟩, b⟩
    obtain ⟨t, t1, t2⟩ := ((eventually_ge_atTop n).and (eventually_all.2 fun y : S => show ∀ᶠ t in atTop, (l₀ y).toAdd + p ^ t * (l₁ y).toAdd ≠ 0 from (eq_or_ne (l₀ y).toAdd 0).elim
      (fun o => .of_forall fun t => by rw [o, zero_add]; exact mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) (a y)) fun o => (V.eventually_not_pow_dvd_of_ne_zero₂ o).mono fun t q w => q ⟨-(l₁ y).toAdd, by linear_combination w⟩)).exists
    obtain ⟨r, r1, r2⟩ := ((eventually_ge_atTop n).and (eventually_all.2 fun y => V.eventually_not_pow_dvd_of_ne_zero₂ (t2 y))).exists
    refine ⟨O, le_trans fk.1 u, l₀ * l₁ ^ p ^ t, r, c₀.mul (c₁.pow _), fun l cl w => ?_⟩
    replace w : ∀ y, (p : ℤ_[p]) ^ r ∣ (l y).toAdd - ((l₀ y).toAdd + p ^ t * (l₁ y).toAdd) := fun y => by simpa using w y
    replace H := H l cl fun y => by convert dvd_add ((pow_dvd_pow _ r1).trans (w y)) ((pow_dvd_pow (p : ℤ_[p]) t1).mul_right (l₁ y).toAdd) using 1; ring
    refine ⟨H.1, fun b b0 => ?_⟩
    rw [← map_add_atTop_eq_nat 1, eventually_map]
    filter_upwards [H.2 b b0, sy p Y k G k0 gd rg K Ω E X ι α ea eb hα lc mw O l (O.toSubgroup ⊓ G.D v) ⟨v, 1, congrArg _ (by ext; simp)⟩ cl H.1, eventually_ge_atTop r] with m y z o θ ψ j h
    refine z b θ ψ j h (s2 ψ (by
      rw [show ⇑ψ = _ from funext fun y => (h y).trans (congrArg _ (ZMod.val_cast_of_lt (PadicInt.appr_lt _ _)).symm)]; exact ((SO.V.isLocallyConstant_toZModPow₇ (m + 1)).comp_continuous cl).comp fun t => θ ^ ZMod.val t) fun x q e => r2 ⟨x, q⟩ ?_) y
    have := (Ideal.mem_span_singleton.1 (PadicInt.appr_spec (m + 1) (l x).toAdd)).add (Nat.cast_pow (α := ℤ_[p]) p _ ▸ Nat.cast_dvd_cast (j.dvd_of_pow_eq_one _ ((h x).symm.trans e)))
    simpa using ((pow_dvd_pow _ (o.trans m.le_succ)).trans this).sub (w x)
  have z1 := (gd.2.1.1 ⟨0, k0⟩).1.1
  obtain ⟨N, hN⟩ := la p Y k G k0 gd rg
  obtain ⟨M, hM⟩ := as fn _ i cP _ ⟨z1, fun U n cr m => by
    obtain ⟨O, o, b⟩ := ls (N ⊓ ⟨U, cr.1⟩) (G.vt ⟨0, k0⟩)
    obtain ⟨r, w⟩ := hN O (o.trans inf_le_left)
    obtain ⟨A, a, w⟩ := w ⟨0, k0⟩
    obtain ⟨h, x, χ, u⟩ := as uv _ O.isOpen
    have le : O.toSubgroup ≤ U := o.trans inf_le_right
    obtain ⟨j, j0, -, t⟩ := O.toSubgroup.exists_pow_mem_of_index_ne_zero (have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen; Subgroup.index_ne_zero_of_finite) (G.c ⟨0, k0⟩ ^ n)
    replace w := w ⟨t, pow_mem (pow_mem (self_mem_cyc₆ _) n) j⟩
    obtain ⟨P, p1, p2, p3⟩ := k4 p Y k G k0 gd rg _ h x χ u r (O.toSubgroup ⊓ G.D (G.vt ⟨0, k0⟩)) ⟨G.vt ⟨0, k0⟩, 1, congrArg _ (by ext; simp)⟩ E α c i b A a _ ⟨w.1, t, w.2⟩
    refine ⟨P, p1, p2, fun s q => ⟨(Ke_of_Cr cr (cP s (p1 q))).2, fun l l' v v' => mul_left_cancel₀ (a := (j * j : ℤ_[p])) (by simpa using j0.ne') ?_⟩⟩
    have := (p3 s q).2 _ _ (Ho_indicator_of_isHom O.isOpen (isHom_of_Ho_of_le v le)) (Ho_indicator_of_isHom O.isOpen (isHom_of_Ho_of_le v' le))
    have t' := ((p3 s q).1 _).2 t
    have m' := ((Ke_of_Cr cr (cP s (p1 q))).2 _).2 m
    simp only [Set.indicator_of_mem (show _ ∈ (O.toSubgroup : Set Y.Q) from t), Set.indicator_of_mem (show _ ∈ (O.toSubgroup : Set Y.Q) from t')] at this
    rw [map_pow s _ j, u_n v m, u_n v' m, u_n v m', u_n v' m'] at this
    simp only [nsmul_eq_mul] at this
    linear_combination this⟩
  exact z1 (nf _ ((isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E)) (P := fun e q => (α e q)⁻¹ * q ∈ M) fun q _ =>
    ((c.inv.mul continuous_snd).tendsto' _ 1 (by simp)).eventually_mem M.mem_nhds_one).mono fun e t => hM _ ⟨e, rfl⟩ fun q => t q trivial))
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
