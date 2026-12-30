import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Surface.Curve
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Surface.ShtukaCover
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Surface.HeckeDrinfeldTorsionPoints
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.Defs

namespace ArthurParameters.Spectator.Surface

open PowerSeries Function Cover
open scoped Polynomial

noncomputable section

variable {k R : Type} [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R] {P : Power k}

theorem Power.of_steps [Nontrivial R] {u u' : R} (h : Relation.ReflTransGen P.Step u u') :
    (P.Hermitian u → P.Hermitian u') ∧ Associated (P.param u) (P.param u') ∧ (Polynomial.aeval (R := k) u').toRingHom.IsIntegralElem u := by
  let _ := (Polynomial.aeval (R := k) u').toRingHom.toAlgebra
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨id, .refl _, by simpa using (Polynomial.aeval (R := k) u').toRingHom.isIntegralElem_map (x := .X)⟩
  | head s _ ih => exact ⟨ih.1 ∘ s.hermitian, s.associated.trans ih.2.1, isIntegral_trans (R := k[X]) _ (s.isIntegral (A := integralClosure k[X] R) (u' := ⟨_, ih.2.2⟩))⟩

theorem Level.curveRestriction_comp_W_fixed_and_prim (S : Level P) (g) :
    S.T ((P.lines.poly : k⟦X⟧) ^ P.p) 0 (S.cover.cur g ∘ S.W) = S.cover.cur g ∘ S.W ∧ S.Prim (S.cover.cur g ∘ S.W) := by
  let c : P.lines.LineSeriesProduct →ₐ[k] k⟦X⟧ := (mapAlgHom (Polynomial.aeval 0)).comp (AlgHom.fst ..)
  have h := Level.map c (T_sol g)
  rw [map_pow, show c P.lines.b = _ from curveRestriction_b_eq_poly g, show c P.lines.t = 0 by simp [c, Lines.t, mapAlgHom_apply]] at h
  refine ⟨h, (prim_map constantCoeff h).1 ?_⟩
  convert g.2.2
  ext n
  simpa [ev_W, (sol_spec g n).1] using! S.cover.coeff_curveRestriction g (S.W n) 0

namespace Power

variable (P) (σ : k ≃+* k) (m : ℕ)

abbrev cover : Cover P.lines := (P.level m).cover

instance : Nonempty (P.cover m).G := nonempty_subtype.2 (P.exists_prim m)

def dual : (P.cover m).Dual := (P.level m).nonempty_dual.some

structure IsPoint (x w u : R) : Prop where
  hermitian : P.Hermitian u
  associated : Associated x (P.param u)
  integral : (Polynomial.aeval (R := k) u).toRingHom.IsIntegralElem w

theorem points_on (g) (I : Ideal ((P.cover m).Cut σ)) (e : I = RingHom.ker ((P.cover m).branch σ g)) : ∃ u : Fin m ↪ _, ∀ i,
    P.IsPoint (Ideal.Quotient.mk I ((P.cover m).toCut σ (P.cover m).b ^ P.p)) (Ideal.Quotient.mk I ((P.cover m).toCut σ (P.cover m).w)) (u i) := by
  let Y := P.cover m
  let ψ := (Ideal.Quotient.mk I).comp (Y.toCut σ)
  obtain ⟨φ, inj, hφ⟩ : ∃ φ : _ ⧸ I →+* k⟦X⟧, Injective φ ∧ ∀ f, φ (ψ f) = Y.cur g f := by subst e; exact ⟨_, RingHom.kerLift_injective _, fun _ => rfl⟩
  have := inj.isDomain
  obtain ⟨a, b⟩ := (P.level m).curveRestriction_comp_W_fixed_and_prim g
  have h : (P.level m).T (ψ Y.b ^ P.p) 0 (ψ ∘ (P.level m).W) = ψ ∘ (P.level m).W := funext fun n => inj <| by
    simpa only [Level.T, comp_apply, map_sub, map_mul, map_pow, map_zero, map_intCast, hφ, curveRestriction_b_eq_poly] using congrFun a n
  obtain ⟨u, x, H, s, card, steps⟩ := many h ((Level.prim_map φ h).1 (by simpa only [comp_def, hφ] using b)) fun i => by
    simpa [hφ, P.lines.coeff_zero, P.prime.1.ne_zero, P.lines.poly_ne] using eq_zero_of_isIntegral φ i
  let v := (s.equivFinOfCardEq card).symm
  refine ⟨v.toEmbedding.trans (.subtype _), fun i => ?_⟩
  obtain ⟨a, b, c⟩ := of_steps (steps _ (v i).2)
  refine ⟨a H, by rwa [x] at b, ?_⟩
  obtain ⟨d, n, w⟩ := Y.b_pow
  have w : ψ Y.w = algebraMap k _ (σ d⁻¹) * ψ Y.b ^ (P.lines.κ + 1) := by
    have := congr(Ideal.Quotient.mkₐ k I (σ d⁻¹ • $((Y.toCut_eq_zero σ _).2 w)))
    rw [map_sub, smul_sub, smul_toCut _ _ _ (d • _), σ.symm_apply_apply, inv_smul_smul₀ n, smul_zero, map_zero, map_sub, sub_eq_zero, map_smul, Algebra.smul_def] at this
    exact this.symm
  let _ := (Polynomial.aeval (R := k) (v i).1).toRingHom.toAlgebra
  have c : IsIntegral k[X] u := c
  have b : IsIntegral k[X] (ψ Y.b) := .of_pow P.prime.1.pos (x ▸ c.sub ((c.pow P.q).pow P.q))
  change IsIntegral k[X] (ψ Y.w)
  rw [w, ← Polynomial.aeval_C (v i).1]
  exact .mul isIntegral_algebraMap (b.pow _)

variable {P} in
theorem IsPoint.glue {S : Type} [Fintype S] {I : S → Ideal R} (B : Bijective fun (f : R) s => Ideal.Quotient.mk (I s) f) {x w u : R}
    (h : ∀ s, P.IsPoint (Ideal.Quotient.mk (I s) x) (Ideal.Quotient.mk _ w) (Ideal.Quotient.mk _ u)) : P.IsPoint x w u := by
  choose y hy using fun s => (h s).1
  choose v hv using fun s => (h s).2
  choose f monic hf using fun s => (h s).3
  obtain ⟨y, rfl⟩ := B.2 y
  obtain ⟨a, ha⟩ := B.2 fun s => v s
  obtain ⟨b, hb⟩ := B.2 fun s => ↑(v s)⁻¹
  simp only [funext_iff] at ha hb
  refine ⟨⟨y, B.1 (funext hy)⟩, ⟨.mkOfMulEqOne a b (B.1 (by simp [ha, hb])), B.1 (by simp [ha, hv, param, frob_apply])⟩,
    ∏ s, f s, Polynomial.monic_prod_of_monic _ _ fun s _ => monic s, B.1 (funext fun s => ?_)⟩
  simp only [Polynomial.eval₂_finsetProd, map_prod, map_zero]
  refine Finset.prod_eq_zero (Finset.mem_univ s) (.trans ?_ (hf s))
  rw [Polynomial.hom_eval₂]
  congr 1
  ext <;> simp

theorem exists_curve (H : ∀ (O : Type) [CommRing O] [Algebra k O], (ℤ → Submodule k O) → O → Prop) (h : ∀ C : Curve k P.p P.q (P.q + 1) m, H C.O C.F C.w) :
    H _ ((P.cover m).cutFilt σ).int ((P.cover m).toCut σ (P.cover m).w) := by
  have := P.char
  let Y := P.cover m
  let D := P.dual m
  obtain ⟨τ, τ_one, τ_mul, mem⟩ := D.cut_split σ P.p
  obtain ⟨S, _, ε, complete, ker⟩ := D.components σ P.p
  choose g ker using ker
  have span (s f) : f ∈ Ideal.span {1 - ε s} ↔ ε s * f = 0 := Ideal.mem_span_singleton.trans
    ⟨by rintro ⟨f, rfl⟩; linear_combination -f * (complete.idem s).eq, fun e => ⟨f, by linear_combination e⟩⟩
  choose v hv using fun s => P.points_on σ m (g s) _ (Ideal.ext fun f => (span s f).trans (ker s f))
  have B : Bijective fun (f : Y.Cut σ) s => Ideal.Quotient.mk (.span {1 - ε s}) f := complete.bijective_pi
  choose u e using fun i => B.2 (v · i)
  simp only [funext_iff] at e
  have point (i) := IsPoint.glue B fun s => (e i s).symm ▸ hv s i
  choose y hy using fun i => (point i).1
  obtain ⟨c, steady, eq⟩ := D.cut_steady σ
  exact h
    { O := Y.Cut σ, F := (Y.cutFilt σ).int, w := Y.toCut σ Y.w, τ, τ_one, τ_mul, S, ε, complete, u, y
      one_mem := Filt.one _ 1
      neg := rfl
      finite j := by cases j; exacts [D.cut_fg σ _, Submodule.fg_bot]
      exhaustive := (Y.toCut_surjective σ).forall.2 fun f => let ⟨j, m⟩ := Y.exists_F f; ⟨j, Filt.mem_saturate _ ⟨f, m, rfl⟩⟩
      saturated := D.cut_saturated σ
      large := Filter.eventually_atTop.2 ⟨c, fun j l => by
        lift j to ℕ using by omega
        simp only [Y, ← Nat.cast_succ, Filt.int_nat, eq j (by omega), eq j.succ (by omega)]
        exact steady.2 j (by omega)⟩
      τ_mem j f m := by
        obtain rfl | ⟨n, e⟩ := Filt.mem_int _ m
        · simp
        lift j to ℕ using by have := P.prime.1.pos; nlinarith
        exact mem j f m
      domain := by simp [ker]
      ne_zero s := by simpa using ker s 1
      equation i := (hy i).trans (pow_succ ..).symm
      integral i := by
        obtain ⟨f, monic, z⟩ := (point i).3
        refine ⟨f.map (Polynomial.aeval (⟨u i, Algebra.self_mem_adjoin_singleton k _⟩ : Algebra.adjoin k {u i})).toRingHom, monic.map _, .trans ?_ z⟩
        rw [Polynomial.eval₂_map]
        congr 1
        ext <;> simp
      associated i j := by simpa [param, frob_apply, sq, pow_mul] using ((point i).2.symm.trans (point j).2).neg_neg
      distinct s i j h := (v s).injective (by rw [← e, ← e, Ideal.Quotient.eq, span, mul_sub]; exact sub_eq_zero.2 h) }

end Power

end

end ArthurParameters.Spectator.Surface
