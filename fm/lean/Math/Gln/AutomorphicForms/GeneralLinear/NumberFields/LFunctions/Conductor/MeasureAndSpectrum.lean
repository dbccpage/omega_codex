import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.LinearQuotient
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.MapsToGaloisGroup
import Gln.GaussianModel.Foundations.Motives.Conductors.FrobeniusEnergy

open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros QuaternionForms QuaternionForms.Cone QuaternionForms.Translations LanglandsGroupTheory Filter MeasureTheory
open GaussianFoundations.Motives (Qbar GalQ)
open scoped Classical

namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.Local

set_option maxHeartbeats 800000 in
theorem s_cross : St_cross := by
  intro L _ _ _ _ Z S _
  obtain ⟨K, _, α, φ, hφ⟩ := exists_presentsCover S.Θ.cover
  have := hφ.integral
  have H := hφ.hypothesis S.ground.mainTheorems
  obtain ⟨N', r⟩ := Motives.GaloisCurveConstruction.exists_quotient S.E.toCover (Usual.onto S)
  obtain ⟨X, ψ, hψ, eψ⟩ := Sig.exists_extension hφ S.E.toCover
  obtain ⟨X', ψ', hψ', eψ'⟩ := Sig.exists_extension hφ N'
  obtain ⟨i', b', a'⟩ := Sig.exists_inclusion r hψ hψ' fun a => (eψ' a).trans (eψ a).symm
  obtain ⟨L'', _, R, κ, cr, A⟩ := FiniteCoverTheory.Infinity.exists_arithmetic hψ
  obtain ⟨I⟩ := FiniteCoverTheory.Infinity.nonempty_atInfinity H X
  have big (p : Nat.Primes) : ∃ (o : α.Place) (C : o.Completion) (_ : Largest C), o.IsOver (some p) := by
    obtain ⟨-, -, h3, h4, -⟩ := H.localGroups
    obtain ⟨o, ho⟩ := h3 p
    have ov : o.IsOver (some p) := (ho o).2 ⟨1, one_smul _ _⟩
    exact ⟨o, (h4 o).some, (H.largest _ ov).some, ov⟩
  have nb := Usual.isNumbers S r hψ' fun p => let ⟨_, _, T, ov⟩ := big p; ⟨_, (T.localisation X').above.isOver.2 ov⟩
  have loc (p : Nat.Primes) : ∃ (j : LG p →ₜ* Z) (e : Qbar →+* PadicAlgCl p) (o : X.β.Place), o.IsOver (some p) ∧ (∀ g a, e (S.T.galois (j g) a) = g.1 • e a) ∧
      (∀ g, Z.pos (j g) = WeilGroup.deg g.1 * Real.log p) ∧ (∀ g, j g ∈ o.D) ∧
      (∀ (ρ : URep Z) (b : ℝ → ℂ) (M : ℂ → ℂ), IsTerms κ ρ b → FactorOf (WeilGroup.Basic p) (fun x => ρ.char (j x)) M →
        ∀ s : ℂ, 0 < s.re → M s = GaussianFoundations.Statement.factorAt b p s) ∧
      ∀ (Y : Flow) (E : α.Extension Y) (q : Z → Y) (k : Laurent.OpHom E.L X.L), (∀ a, k (E.i a) = X.i a) → (∀ z a, X.β z (k a) = k (E.β (q z) a)) →
        ∃ (o' : E.β.Place) (B : o'.Completion), o'.IsOver (some p) ∧ ∀ f : Y → ENNReal, Measurable f → (∀ x y, f (x * y) = f (y * x)) → f 1 = 0 →
          ∫⁻ y, f y ∂B.measure (some p) = ∫⁻ x, f (q (j x)) ∂WeilGroup.measure p := by
    obtain ⟨o₀, C, T, ov⟩ := big p
    obtain ⟨w, e, hw, hw', he, atPrime⟩ := nb.exists_product T (T.localisation X') ov
    have hp : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
    have hpos (σ) : QuaternionForms.pos σ = WeilGroup.deg (w σ).1 * Real.log p := by
      have e := hw' σ
      simp only [WeilGroup.weilToQuaternion, Shape.u, hw σ] at e
      have n : ((T.Y.rot σ : Lie.S3) : Quaternion ℝ) ≠ 0 := fun z => by simpa [z] using (T.Y.rot σ).2
      have e := congrArg Real.log (smul_left_injective ℝ n e)
      rw [Real.log_rpow hp, Real.log_exp] at e
      linarith
    let l := T.localisation X
    let i := (Cocompact.incl l.o.D).comp l.r
    have ov' : l.o.IsOver (some p) := l.above.isOver.2 ov
    obtain ⟨g, hg⟩ := Sig.conj_localisation (T.localisation X') (l.e.comp i') (fun σ => (Usual.onto S).hom (l.r σ))
      (fun a => (congrArg l.e (b' a)).trans (l.base a)) fun σ a => (l.equivariant σ _).trans (congrArg l.e (a' _ a))
    refine ⟨i.toContinuousMonoidHom.comp (w.symm : _ →ₜ* _), e.comp ((Flow.snd GalQ g)⁻¹ : GalQ).toAlgHom, l.o, ov', fun x a => ?_, fun g => ?_, fun g => (l.r (w.symm g)).2, ?_, ?_⟩
    · have := congrArg (Flow.snd GalQ) (hg (w.symm x))
      rw [map_mul, map_mul, map_inv, he, w.apply_symm_apply] at this
      refine Eq.trans ?_ (PadicAbsoluteGaloisGroup.restrict_apply (e.comp ((Flow.snd GalQ g)⁻¹ : GalQ).toAlgHom) (WeilGroup.gal x.1) a)
      rw [Weil.Numbers.restrict_comp, inv_inv, ← this]; rfl
    · have := (i.pos_map' (w.symm g)).trans (hpos _)
      rwa [w.apply_symm_apply] at this
    · intro ρ b M hb hM s hs
      obtain ⟨D, μ, sp, -, hμ⟩ := A.exists_splits ov' l.B
      have lo := l.local ov T.obeys
      rw [← hμ] at lo
      refine Factors.factor_prime hb sp A.full T.bot lo w hw hpos hM (fun σ => ?_) hs
      show _ = ρ.char (i (w.symm (w σ)))
      rw [w.symm_apply_apply]
    · intro Y E q k base act
      let l' := T.localisation E
      obtain ⟨g, e⟩ := Sig.conj_localisation l' (l.e.comp k) (fun σ => q (l.r σ).1) (fun a => (congrArg l.e (base a)).trans (l.base a))
        fun σ a => (l.equivariant σ _).trans (congrArg l.e (act _ a))
      refine ⟨l'.o, l'.B, l'.above.isOver.2 ov, fun f m c one => (Sig.lintegral_localisation l' T.disc _ m one).trans
        ((lintegral_congr fun σ => ?_).trans (Sig.lintegral_equiv w atPrime fun σ => f (q (l.r σ).1)))⟩
      exact ((congrArg f (e σ)).trans ((c _ _).trans (congrArg f (inv_mul_cancel_left _ _)))).symm
  choose j e o ov je pos_j_eq_deg_mul_log jD jL jκ using loc
  obtain ⟨Sp, cS⟩ := A.crossing
  refine ⟨I.ι, j, κ, Sp, ⟨cS, I.pos_ι, pos_j_eq_deg_mul_log, fun M _ _ _ _ _ f nM => ?_, fun ρ b hb => ⟨fun G hG => ?_, fun p M => jL p ρ b M hb⟩, fun ρ gamma M hg hM => ?_, fun χ irr => ?_⟩, e, je⟩
  · filter_upwards [FiniteCoverTheory.Infinity.ae_slice R cr f nM] with p h1
    obtain ⟨k, θ, θD, θp, c⟩ := A.stabiliser f h1 (ov p)
    refine ⟨fun g d => k _ (jD p g) (by rw [pos_j_eq_deg_mul_log, d]; simp), fun g d => ?_⟩
    have e := k _ (mul_mem (inv_mem θD) (jD p g)) (by rw [Z.pos_mul, Z.pos_inv, pos_j_eq_deg_mul_log, d, θp]; simp)
    rw [map_mul, map_inv, inv_mul_eq_one] at e
    exact e ▸ c
  · obtain ⟨D, μ, sp, -, hμ⟩ := A.exists_splits I.above I.l.B
    have lo := I.l.local I.2 I.T.obeys
    rw [← hμ] at lo
    exact Factors.arch_real hb sp A.full I.T.bot lo I.6 I.image_inertia hG fun σ => by rw [I.ι_w]; rfl
  · obtain ⟨b, hb⟩ := cS.exists_terms ρ
    obtain ⟨M', r, ⟨Q, η, Ξ, h1, h2, h3, h4, h5, h6⟩, -, hM'⟩ := I.equation A H hb hg
    refine ⟨r, Q, η, Ξ, h1, h2, h3, h4, h5, fun s hs => ?_⟩
    obtain ⟨P, hP, e⟩ := h6 s hs
    refine ⟨P, ?_, e⟩
    convert hP using 2 with p
    rw [hM' p s hs, jL p ρ b (M p) hb (hM p) s (by linarith)]
  obtain ⟨Y, linear, q, χ', irr', eχ⟩ := Cross.exists_descent irr
  have lie := FiniteCoverTheory.Linear.lie Y
  obtain ⟨M, rq⟩ := Motives.GaloisCurveConstruction.exists_quotient S.E.toCover (.ofHom q)
  obtain ⟨E, ψq, hq, eq⟩ := Sig.exists_extension hφ M
  obtain ⟨k, base, act⟩ := Sig.exists_inclusion rq hψ hq fun a => (eq a).trans (eψ a).symm
  obtain ⟨_, _, R', κ', cr', A'⟩ := FiniteCoverTheory.Infinity.exists_arithmetic hq
  have U := FiniteCoverTheory.Main.coversHaveVanishingQuadraticPart.out R'
  obtain rfl := FiniteCoverTheory.Infinity.crosses_unique cr' U.crosses fun _ fin => ⟨fin, rfl⟩
  obtain ⟨Sq, gives, int⟩ := U.zeros
  obtain ⟨c, m, D, atom⟩ := Cross.dual (U.explicit gives) irr'
  obtain ⟨⟨𝓔, h1, h2⟩, h3⟩ := cS
  have same (t) : Sp.m χ (t + 0) = Sq.m χ' t := by
    refine Motives.Conductors.multiplicity_pull (.ofHom q) h1 cr' h2 gives h3 int ((eventually_prime (((FiniteCoverTheory.Infinity.ae_slice R cr q.1 lie).and
      (FiniteCoverTheory.Infinity.ae_slice R' cr' (.id Y) lie)).and (eventually_conj M (.id Y) lie))).mono fun p h hp n z => ?_) irr irr' (by simp [eχ]) t
    obtain ⟨⟨a, b⟩, c⟩ := h hp
    obtain ⟨x, hx⟩ := c _ _ ((isFrobenius_frob _ _).restrict ⟨rq.le, q.2, q.3, fun u _ m => rq.act m u⟩) (isFrobenius_frob _ _)
    exact ⟨_, a n z, (b n z).mono fun y => ((isConj_iff.2 ⟨x, hx.symm⟩).pow n).trans⟩
  have one : χ' 1 = χ 1 := by rw [← eχ, map_one]
  refine ⟨c, m, by simpa only [← same, add_zero, one, Sp.6, Sq.6] using D, atom.trans ?_⟩
  choose o' B ov' part using fun p => jκ p Y E q k base act
  obtain ⟨o₀, ov₀⟩ := A'.exists_place none
  have sp := A'.splits (o := fun v => Option.rec o₀ o' v) (Option.rec ov₀ ov') (Option.rec (A'.nonempty_completion o₀).some B)
  obtain ⟨σ, -, rfl⟩ := irr'
  have m0 := Y.measurable_pos (measurableSet_singleton 0)
  set f := (Y.pos ⁻¹' {0}).indicator fun z => ENNReal.ofReal (σ.char 1 - σ.char z).re
  have mf : Measurable f := (Complex.continuous_re.comp (continuous_const.sub σ.continuous_char)).measurable.ennreal_ofReal.indicator m0
  have cf (x y) : f (x * y) = f (y * x) := by
    simp only [f, Set.indicator_apply, Set.mem_preimage, Y.pos_mul, add_comm (Y.pos x), URep.char, map_mul, Matrix.trace_mul_comm (σ.hom x)]
  rw [sp.lintegral_eq mf cf, ← (Option.some_injective _).tsum_eq]
  · refine tsum_congr fun p => (part p f mf cf (by simp [f])).trans ?_
    have lp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne'
    have s : {g : LG p | WeilGroup.deg g.1 = 0} = (fun g => Z.pos (j p g)) ⁻¹' {0} := by ext; simp [pos_j_eq_deg_mul_log, lp]
    rw [mass0, s, ← lintegral_indicator (by exact (Z.measurable_pos.comp (j p).continuous.measurable) (measurableSet_singleton 0))]
    simp only [f, Set.indicator_apply, Set.mem_preimage, q.pos_map, eχ, one, map_one]
  · rintro (_ | p) n
    · exact (n ((lintegral_indicator m0 _).trans (setLIntegral_measure_zero _ _ (sp.null 0)))).elim
    · exact ⟨p, rfl⟩

end GeneralLinearForms.EpsilonFactors₂
