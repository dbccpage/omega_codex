import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part32
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.FormValues

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology Multiplicative AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups ProPGrothendieck.CuspidalExtension ProPGrothendieck.SO ProPGrothendieck.SO.M ProPGrothendieck.SO.C ProPGrothendieck.SO.U ProPGrothendieck.SO.FiniteOrbits₃
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem nf_of (sh : ShrinkingClaim) (pu : NoWeightTwoQuotient) (s1 : FiniteOrbits₃.S1) (gf : FiniteOrbits₃.GraphOfOrthogonalFamily) (ch : ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω], p ≠ 2 → ∃ s, ¬ IsOfFinOrder (cy p K Ω s)) : CurveAtEachPlace.NoFiniteOrbit := by
  intro p _ Y _ _ _ _ _ K Ω E _ _ _ _ _ _ _ _ X ι α ea eb hα lx _ z fo
  by_contra z1
  have : Pf Y.Q := {}
  have c : Continuous fun z : E × Y.Q => α z.1 z.2 := (X.j.continuous.isClosedEmbedding X.inj).isInducing.continuous_iff.2 
    (((continuous_fst.mul (X.j.continuous.comp continuous_snd)).mul continuous_fst.inv).congr fun z => (hα _ _).symm)
  have i : MulAut.conj.range ≤ α.range := by rintro _ ⟨q, rfl⟩; exact ⟨X.j q, MulEquiv.ext fun y => X.inj (by simp [hα])⟩
  have hm : ∀ e, HasMultiplier₂ (α e) (cy p K Ω (X.π e)) := fun e => ⟨c.comp (Continuous.prodMk_right e), fun l m a b => by
    rw [← ea, ← eb]; exact (X.mark e _ (hα e)).2 ⟨l, a⟩ ⟨m, b⟩ (·.elim0) (·.elim0)⟩
  obtain h | h := s1 p Y E α c i
  · obtain ⟨s, hs⟩ := ch p K Ω Y.odd
    obtain ⟨e, rfl⟩ := X.surj s
    obtain ⟨n, t, n0⟩ := (((mapClusterPt_one_atTop_pow e).frequently h).and_eventually (eventually_gt_atTop 0)).exists
    obtain ⟨l, l', cl, cl', o⟩ := ProPGrothendieck.FinitelyGeneratedFields.et_ex_one (p := p) Y.sf
    exact hs (isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, Units.ext (by simpa [o] using ((hm _).2 l l' cl cl').symm.trans (t.2 l l' cl cl'))⟩)
  obtain ⟨k, G, k0, -, -, -, g2, g3⟩ := gf p Y {z} ⟨z, rfl⟩ (Ne.symm z1) (by rintro _ rfl _ rfl; exact h _ _ fo fo)
  replace g3 := g3 E α c i fun j => let ⟨m, a, u, f, w⟩ := g2 j; (eventually_conjCyc_of_finiteOrbit c m (by simpa [show a = z from u] using z1) w ((finiteOrbit_conj_iff c i f).2 (u ▸ fo))).mono fun e ⟨q, o⟩ => ⟨q, o.le (self_mem_cyc₆ _)⟩
  obtain ⟨-, ε, cε, e1, -⟩ := exists_padicPower (proP_surfaceGroup Y) (G.c ⟨0, k0⟩) 1
  obtain ⟨g, n⟩ := exists_not_commute_conj (g2 ⟨0, k0⟩).1.1
  obtain ⟨V, oV, aV, -, l, l', h1, h2, n⟩ := exists_open_subgroup_independent_forms_of_not_commute n
  obtain ⟨l, h1, n⟩ : ∃ l : Y.Q → ℤ_[p], IsZeroExtendedHom V l ∧ l (G.c ⟨0, k0⟩) ≠ 0 := by_contra fun q => n (by simp only [not_exists, not_and, not_not] at q; rw [q l h1, q l' h2, zero_mul, mul_zero])
  refine n (Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective ((hc_apply_eq_zero_of_conj_eq sh pu X Y.odd lx ⟨ε, cε⟩ ⟨V, oV⟩ ⟨_, aV⟩ e1.symm (g3.mono fun e t => ?_) (fun y => algebraMap ℚ_[p] ℂ_[p] (l y))
    ⟨(continuous_algebraMap _ _).comp (continuous_subtype_val.comp (h1.1.comp continuous_subtype_val)), fun x y => by simp [h1.2.2 _ x.2 _ y.2], ?_⟩).trans (map_zero _).symm)))
  · obtain ⟨I, r, f, -, q⟩ := t _ (hm e)
    obtain ⟨d, -, q⟩ := q (.inl (⟨0, k0⟩, true))
    rw [r] at q
    obtain ⟨g, q⟩ : ∃ g, g⁻¹ * α e (G.c ⟨0, k0⟩) * g = ε (ofAdd (cy p K Ω (X.π e) : ℤ_[p])) := ⟨_, padicPower_unique q ⟨ε, cε, e1, rfl⟩⟩
    exact ⟨g, (hα e _).symm.trans (congrArg _ (by simp [show (⟨ε, cε⟩ : _ →ₜ* _) _ = _ from q.symm, mul_assoc]))⟩
  rintro x ⟨_, rfl | ⟨j, -⟩, m⟩
  · simpa [show x.1 = 1 from m] using h1.2.2 1 V.one_mem 1 V.one_mem
  exact j.elim0
theorem ne_of (uv : IR.UV) (fn : VirtuallySolubleAction.FiniteOrbitOfAllLayers) (ls : MembersOnDeepLayers) (la : LA) (k4 : K4) (nf : CurveAtEachPlace.NoFiniteOrbit) : CurveAtEachPlace.NoEdge₂ := by
  intro p _ Y k G k0 gd rg K Ω E _ _ _ _ _ _ _ _ X ι α ea eb hα lx lc
  have c : Continuous fun z : E × Y.Q => α z.1 z.2 := (X.j.continuous.isClosedEmbedding X.inj).isInducing.continuous_iff.2 
    (((continuous_fst.mul (X.j.continuous.comp continuous_snd)).mul continuous_fst.inv).congr fun z => (hα _ _).symm)
  have i : MulAut.conj.range ≤ α.range := by rintro _ ⟨q, rfl⟩; exact ⟨X.j q, MulEquiv.ext fun y => X.inj (by simp [hα])⟩
  have cP : ∀ s ∈ α.range, Continuous s := by rintro _ ⟨e, rfl⟩; exact c.comp (Continuous.prodMk_right e)
  have as {T} (t : IR.ForallSurfaceGroupAutomorphisms T) : T p Y.Q MulAut.conj.range := t p Y.Q Y.g Y.a Y.b _ Y.odd (proP_surfaceGroup Y) Y.sf le_rfl (by rintro _ ⟨q, rfl⟩; exact ⟨continuous_mulAut_conj₃ q, fun l m _ _ => by simp [om]⟩)
  have z1 := (gd.2.1.1 ⟨0, k0⟩).1.1
  obtain ⟨N, hN⟩ := la p Y k G k0 gd rg
  obtain ⟨M, hM⟩ := as fn _ i cP _ ⟨z1, fun U n cr m => by
    obtain ⟨O, o, b⟩ := ls p Y k G k0 gd rg K Ω E X ι α ea eb hα lx lc (N ⊓ ⟨U, cr.1⟩) (G.vt ⟨0, k0⟩)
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
  exact z1 (nf p Y k G k0 gd rg K Ω E X ι α ea eb hα lx lc _ ((isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E)) (P := fun e q => (α e q)⁻¹ * q ∈ M) fun q _ =>
    ((c.inv.mul continuous_snd).tendsto' _ 1 (by simp)).eventually_mem M.mem_nhds_one).mono fun e t => hM _ ⟨e, rfl⟩ fun q => t q trivial))
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
