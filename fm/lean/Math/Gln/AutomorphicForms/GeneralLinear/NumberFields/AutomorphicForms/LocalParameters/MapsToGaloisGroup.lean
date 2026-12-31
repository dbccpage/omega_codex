import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.StepStatements
import Gln.GaussianModel.Signature
import Gln.GaussianModel.QuaternionForms.LocalFactors.Statements.LocalTheorems
import Gln.GaussianModel.FiniteCovers.Assembly.ArtinRepresentations
import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Frobenius

open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros QuaternionForms QuaternionForms.Cone QuaternionForms.Translations LanglandsGroupTheory Filter MeasureTheory
open GaussianFoundations.Motives (Qbar GalQ Onto)

noncomputable section
namespace GeneralLinearForms.Local
namespace Usual
variable {L : Lin} [World L] [Sheaves L] [Places L] [Large L] {Z : Flow} (S : FiniteCoverTheory.Stage L Z)

def onto : Onto Z (Flow.prod GalQ) :=
  ⟨((Flow.prodEquiv GalQ).symm : _ →ₜ* _).comp (ContinuousMonoidHom.prod ⟨Z.posHom, Z.continuous_pos⟩ S.T.galois), fun y => by
    obtain ⟨z, hz⟩ := S.T.toFrobenius.5 (Flow.snd _ y)
    refine ⟨Z.real (Flow.pos _ y - Z.pos z) * z, Flow.prod_ext ?_ ?_⟩
    · show Z.pos _ = _
      rw [Z.pos_mul, Z.pos_real, sub_add_cancel]
    · show S.T.galois _ = _
      rw [map_mul, SlidingFunctions.Packets.galois_real, one_mul, hz], fun _ => rfl⟩

theorem isNumbers {M : Cover S.Θ (Flow.prod GalQ)} (r : Motives.GaloisCurveConstruction.Restricts S.E.toCover M (onto S)) {K : Type} [CField K] {α : Translations K Flow.line}
    {X : α.Extension (Flow.prod GalQ)} {ψ : OpsIn X.L L} (hψ : ψ.PresentsCover M X.β) (ov : ∀ p, ∃ o : X.β.Place, o.IsOver (some p)) : X.IsNumbers := by
  intro U _ hU
  have := QuotientGroup.discreteTopology hU
  obtain ⟨_, _, R, κ, cr, A⟩ := FiniteCoverTheory.Infinity.exists_arithmetic hψ
  let f := ContinuousMonoidHom.comp ⟨QuotientGroup.mk' U, QuotientGroup.continuous_mk⟩ (Flow.snd GalQ)
  have nM : Galois.NoSmallSubgroups (GalQ ⧸ U) := Motives.Local.noSmall_discrete
  have h := ((FiniteCoverTheory.Infinity.ae_slice R cr f nM).and (eventually_conj M f nM)).and (FiniteCoverTheory.Join.eventually_galois (.id S.E.toCover) (hU.mem_nhds U.one_mem))
  rw [Extension.Frobenius, ← Nat.cofinite_eq_atTop]
  refine (Set.Finite.image Subtype.val h).subset fun p hp => ?_
  obtain ⟨pp, hp⟩ := Classical.not_imp.1 hp
  refine ⟨⟨p, pp⟩, fun ⟨⟨h1, h2⟩, h3⟩ => hp ?_, rfl⟩
  obtain ⟨o, ho⟩ := ov ⟨p, pp⟩
  obtain ⟨k, θ, θD, θp, c⟩ := A.stabiliser f h1 ho
  obtain ⟨σ, hσ, e⟩ := h3 _ (isFrobenius_frob _ _)
  obtain ⟨x, hx⟩ := h2 _ _ ((isFrobenius_frob _ _).restrict ⟨r.le, (onto S).2, (onto S).3, fun u _ m => r.act m u⟩) (isFrobenius_frob _ _)
  obtain ⟨c, hc⟩ := isConj_iff.1 c
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (c * f x)
  refine ⟨o, ho, k, θ, θD, θp, _, hσ.conj y, Eq.trans ?_ hc⟩
  rw [hx, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hy, QuotientGroup.eq.2 e, map_mul, map_mul, map_inv]
  simp only [mul_assoc, mul_inv_rev]; rfl
end Usual

theorem s_usual : St_usual := by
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
      ∀ (ρ : URep Z) (b : ℝ → ℂ) (M : ℂ → ℂ), IsTerms κ ρ b → FactorOf (WeilGroup.Basic p) (fun x => ρ.char (j x)) M →
        ∀ s : ℂ, 0 < s.re → M s = GaussianFoundations.Statement.factorAt b p s := by
    obtain ⟨o₀, C, T, ov⟩ := big p
    obtain ⟨w, e, hw, hw', he, -⟩ := nb.exists_product T (T.localisation X') ov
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
    refine ⟨i.toContinuousMonoidHom.comp (w.symm : _ →ₜ* _), e.comp ((Flow.snd GalQ g)⁻¹ : GalQ).toAlgHom, l.o, ov', fun x a => ?_, fun g => ?_, fun g => (l.r (w.symm g)).2, ?_⟩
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
  choose j e o ov je pos_j_eq_deg_mul_log jD jL using loc
  refine ⟨I.ι, j, e, je, pos_j_eq_deg_mul_log, fun M _ _ _ _ _ f nM => ?_, fun ρ gamma M hg hM => ?_⟩
  · filter_upwards [FiniteCoverTheory.Infinity.ae_slice R cr f nM] with p h1
    obtain ⟨k, θ, θD, θp, c⟩ := A.stabiliser f h1 (ov p)
    refine ⟨fun g d => k _ (jD p g) (by rw [pos_j_eq_deg_mul_log, d]; simp), fun g d => ?_⟩
    have e := k _ (mul_mem (inv_mem θD) (jD p g)) (by rw [Z.pos_mul, Z.pos_inv, pos_j_eq_deg_mul_log, d, θp]; simp)
    rw [map_mul, map_inv, inv_mul_eq_one] at e
    exact e ▸ c
  · obtain ⟨Sp, c⟩ := A.crossing
    obtain ⟨b, hb⟩ := c.exists_terms ρ
    obtain ⟨M', r, ⟨Q, η, Ξ, h1, h2, h3, h4, h5, h6⟩, -, hM'⟩ := I.equation A H hb hg
    refine ⟨r, Q, η, Ξ, h1, h2, h3, h4, h5, fun s hs => ?_⟩
    obtain ⟨P, hP, e⟩ := h6 s hs
    refine ⟨P, ?_, e⟩
    convert hP using 2 with p
    rw [hM' p s hs, jL p ρ b (M p) hb (hM p) s (by linarith)]

end GeneralLinearForms.Local
