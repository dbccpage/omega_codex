import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CocyclePairs.Equations
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
set_option maxHeartbeats 600000 in
theorem y1_of (f2 : ProPGrothendieck.IR.F2) (f3 : ProPGrothendieck.IR.F3) (rk : ProPGrothendieck.IR.SurfaceRankInPowerSeriesRing) : ProPGrothendieck.IR.Y1 := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf hi hG O h x χ cr u χ₁ χ₂ k1 k2 hχ ir r2 ⟨d, S, d0, hS⟩
  obtain ⟨f1, fz, -, f4⟩ := foxVectorStatement_holds p Q g a b G hp pp sf hi hG O h x χ cr u
  obtain ⟨h2, -, kb⟩ := surfaceFoxMatrixProducts_of foxVectorStatement_holds p Q g a b G hp pp sf hi hG O h x χ cr u
  have jm := fun k m => (foxMatrixStatement_of_foxVector foxVectorStatement_holds p Q g a b G hp pp sf hi hG O h x χ cr u k m).1
  have gr := (gi_of foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) seriesVanishingAtTorsionPoints_holds p Q g a b G hp pp sf hi hG O h x χ cr u).1 ir
  obtain ⟨κ, γ, ii, hκ, dt⟩ := (rk p Q g a b G hp pp sf hi hG O h x χ cr u _ le_rfl).1 r2
  replace f2 := f2 p Q g a b G hp pp sf hi hG O h x χ cr u
  let o : Fin h := ⟨0, by omega⟩
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen u.1).isCompact
  have eq : ∀ (ev : SurfacePowerSeriesRing p h →+* MvPowerSeries ((Fin h ⊕ Fin h) × Bool) ℤ_[p]) (ψ : O →* _), Continuous ev → Continuous ψ → (∀ i, ev (X i) = ψ (x i) - 1) → ev.toMonoidHom.comp χ = ψ :=
    fun ev ψ c d e => MonoidHom.ext (SurfaceGroupOuterActions.M.mk_dense (proP_of_isOpen_subgroup₅ pp u.1) u.2.1 ((ev.toMonoidHom.comp χ).eqLocus ψ) (isClosed_eq (c.comp u.2.2.1) d) (by
      rintro (i | i) <;> exact show ev (χ (x _)) = ψ (x _) by simp [u.2.2.2, e]))
  obtain ⟨e₁, c1, v1⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : Fin h ⊕ Fin h => X (i, true)) (by simp)
  obtain ⟨e₂, c2, v2⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : Fin h ⊕ Fin h => X (i, false)) (by simp)
  obtain ⟨e₃, c3, v3⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : Fin h ⊕ Fin h => (1 + X (i, false)) * (1 + X (i, true)) - 1) (by simp)
  obtain ⟨σ, cs, vs⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun s : (Fin h ⊕ Fin h) × Bool => if s.2 then X s.1 else 0) fun s => by split_ifs <;> simp
  replace vs : ∀ i, σ (X (i, true)) = X i ∧ σ (X (i, false)) = 0 := fun i => ⟨vs _, vs _⟩
  have q3 : ∀ y, e₃ (χ y) = χ₂ y * χ₁ y := DFunLike.congr_fun (eq e₃ (χ₂ * χ₁) c3 (k2.mul k1) fun i => by simp [v3, hχ])
  obtain rfl := eq e₁ χ₁ c1 k1 fun i => by simp [v1, hχ]
  obtain rfl := eq e₂ χ₂ c2 k2 fun i => by simp [v2, hχ]
  obtain ⟨F, _, φ, ι, z, p0, p1, p2, p3, p4, p5⟩ := y1_ring o c1 c3 cs v1 v3 vs
  have s2 : ∀ f, σ (e₂ f) = C (constantCoeff f) := DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := σ.comp e₂) (e' := C.comp constantCoeff) (cs.comp c2) (continuous_C.comp (continuous_constantCoeff _)) fun i => by simp [v2, vs])
  have gz : ∀ f i, ι f * z i = 0 → f = 0 := fun f i e => by simpa using congrFun (p5 (Pi.single i f) (by rwa [show ι ∘ Pi.single i f = Pi.single i (ι f) from funext fun j => by simp [Pi.single_apply, apply_ite ι], single_dotProduct])) i
  have inj : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun f e => gz f (.inl o) (by rw [e, zero_mul])
  have n : (ι ∘ X) (.inl o) ≠ 0 := (map_ne_zero_iff _ inj).2 (surfacePowerSeriesRing_X_ne_zero _)
  have n' : z (.inl o) ≠ 0 := fun e => one_ne_zero (gz 1 _ (by rw [e, mul_zero]))
  have c0 : ∀ y, constantCoeff (χ y) = 1 := fun y => by
    obtain ⟨α, -, e⟩ := f1 y
    simpa [sub_eq_zero, eq_comm (a := (0 : ℤ_[p]))] using congrArg constantCoeff e
  obtain ⟨L₁, l1, l1', l1''⟩ := y1_L o (fun y => (f1 y).imp fun _ => And.left) c1 (fz _ _ c1)
  obtain ⟨L₂, l2, l2', l2''⟩ := y1_L o (fun y => (f1 y).imp fun _ => And.left) c2 (fz _ _ c2)
  obtain ⟨T, hT⟩ := exists_bilinear_baseChange φ ((S.compl₁₂ L₂ L₁).compr₂ (LinearMap.funLeft _ _ x))
  replace hT : ∀ w u, T (φ ∘ w) (φ ∘ u) = φ ∘ S (L₂ w) (L₁ u) ∘ x := hT
  have sg : ∀ i : Fin h ⊕ Fin h, φ ∘ Pi.single i 1 = Pi.single i 1 := fun i => funext fun j => by simp [Pi.single_apply, apply_ite φ]
  have tv : ∀ (v : ContinuousTwistedCocycles (e₂.toMonoidHom.comp χ)) (c : ContinuousTwistedCocycles (e₁.toMonoidHom.comp χ)) W U, φ ∘ v.1 ∘ x = (PowerSeries.X : PowerSeries F) • W → φ ∘ c.1 ∘ x = U →
      T W U = (PowerSeries.C (z (.inl o) * ι (X (.inl o))) : PowerSeries F) • φ ∘ S v c ∘ x := fun v c W U a b => y1_can _ _ (by
    rw [← LinearMap.smul_apply, ← map_smul, ← a, ← b, hT, l1'', l2'']
    funext i
    simp only [map_smul, LinearMap.smul_apply, Function.comp, Pi.smul_apply, smul_eq_mul, map_mul, p1, v2, p2]
    ring)
  have x1 : φ ∘ e₁ ∘ X = (1 : PowerSeries F) • y1C (ι ∘ X) := funext fun i => (p1 _).trans (one_mul _).symm
  have x2 : φ ∘ e₂ ∘ X = (PowerSeries.X : PowerSeries F) • y1C z := funext fun i => (congrArg φ (v2 i)).trans (p2 i)
  have y0 : y1c 0 ((φ.comp e₃) ∘ X) = ι ∘ X := funext fun i => (p3 _).trans (congrArg ι (p4 _).1)
  let N := {z : (O → O) × Matrix _ _ (SurfacePowerSeriesRing p h) // z.1 ∈ HomologyTrivialStabilizer₂ p ((↑) '' (G : Set (MulAut Q))) O ∧ ∃ t δ, IsSurfaceCohomologyMatrix x χ z.1 z.2 t δ}
  have jx : ∀ k : N, k.1.2 *ᵥ X = X ∧ ∃ m, ∀ w, mu X (k.1.2 *ᵥ w) = m * mu X w := fun ⟨⟨k, J⟩, m, _, _, j⟩ => by
    obtain ⟨_, _, _, j'⟩ := jm _ (kb k m k m).1
    exact ⟨((kb k m k m).2 _ _ _ _ _ _ _ _ _ j j j').1, j.2.2.imp fun _ e => e.2.1⟩
  obtain ⟨D, hD⟩ : ∃ D : N → (Fin h ⊕ Fin h → F) →ₗ[F] Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) F, ∀ k w, D k w = k.1.2.map fun f => (firstOrderFlowHom ι ((1 + ι ∘ X) * w) f).snd :=
    ⟨fun k => ∑ i, (LinearMap.proj i ∘ₗ LinearMap.mulLeft F (1 + ι ∘ X)).smulRight (k.1.2.map fun f => ι (CompatibilityTheory.MvPowerSeries.pderiv _ i f)), fun k w => Matrix.ext fun i j => by simp [firstOrderFlowHom_snd, Matrix.sum_apply, -Fintype.sum_sum_type]⟩
  refine (y1_cor (E := LinearMap.mulLeft F (1 + ι ∘ X)) (J := fun k : N => k.1.2.map ι) (D := D) (J₂ := fun k => k.1.2.map (φ.comp e₂)) (J₃ := fun k => k.1.2.map (φ.comp e₃)) (T := T)
    (d := PowerSeries.C (z (.inl o) * ι (X (.inl o))) * (φ d * PowerSeries.X)) n n' y0 (funext fun i => (p4 _).2.trans (firstOrderFlowHom_X_snd ..)) (fun k => Matrix.ext fun i j => (p3 _).trans (congrArg ι (p4 _).1))
    (fun k => hD k z ▸ Matrix.ext fun i j => (p4 _).2) (fun k => funext fun i => (RingHom.map_mulVec _ _ _ i).symm.trans (congrArg _ (congrFun (jx k).1 i)))
    (fun ⟨⟨k, J⟩, _, _, _, j⟩ => Matrix.ext fun i l => (p3 _).trans (by rw [s2, show constantCoeff (J i l) = _ from congrFun₂ j.2.1 i l]; simp [one_apply, apply_ite ι, apply_ite C]))
    (fun k w q => by
      obtain ⟨-, m, j⟩ := jx k
      have := mu_map_mulVec (φ.comp e₂) X _ m j (y1C w)
      rw [show (φ.comp e₂) ∘ X = _ from x2, ← add_zero (_ • _), ← smul_zero (0 : PowerSeries F), mu_add_smul_left₂, mu_add_smul_left₂, show mu (y1C z) (y1C w) = 0 by rw [constVector_eq_C_comp, constVector_eq_C_comp, symplecticForm_comp_ringHom, q, map_zero]] at this
      simpa using this)
    (fun k w q => by obtain ⟨-, m, j⟩ := jx k; rw [mu_map_mulVec ι X _ m j, q, mul_zero]) (span_induced_action_eq_top inj gr jm h2 kb)
    (mul_ne_zero ((map_ne_zero_iff _ PowerSeries.C_injective).2 (mul_ne_zero n' n)) (mul_ne_zero ((map_ne_zero_iff _ p0).2 d0) PowerSeries.X_ne_zero)) (y1_bas n n' ?_)
    ((Pi.basisFun _ _).ext fun j => by rw [Pi.basisFun_apply, ← sg, ← sg j, hT, l2', S.map_zero]; exact funext fun _ => φ.map_zero)
    (LinearMap.congr_fun (f := T.flip _) (g := 0) ((Pi.basisFun _ _).ext fun j => by rw [Pi.basisFun_apply, LinearMap.flip_apply, ← sg, ← sg (.inr o), hT, l1', (S _).map_zero]; exact funext fun _ => φ.map_zero))).elim fun e ⟨l, hl, H⟩ => ?_
  swap
  · have x0 : ∀ i, (1 + X i : SurfacePowerSeriesRing p h) ≠ 0 := fun i e => by simpa using congrArg constantCoeff e
    have k : ∀ j w, mu z w = 0 → ι ∘ (fun i => (1 + X i) * CompatibilityTheory.MvPowerSeries.pderiv (R := ℤ_[p]) i (γ j)) ⬝ᵥ (l w • z + e • w) = 0 := fun j w q => by
      obtain ⟨m, J, t, δ, jj, r⟩ := hκ j
      have H := H w q
      generalize l w • z + e • w = v at H
      simp only [hD] at H
      rw [show LinearMap.mulLeft F (1 + ι ∘ X) v = _ from funext fun i => (firstOrderFlowHom_X_snd ι ((1 + ι ∘ X) * v) i).symm] at H
      obtain ⟨-, j0, μ, -, j1, rfl, j2⟩ := id jj
      have := y1_def (o := o) (firstOrderFlowHom ι ((1 + ι ∘ X) * v)) n H h2 ⟨(κ j, J), m, _, _, jj⟩ (jx _).1 j1 j2 r (isUnit_iff_constantCoeff.2 (by rw [RingHom.map_det, RingHom.mapMatrix_apply, j0, det_one]; exact isUnit_one))
      exact (Finset.sum_congr rfl fun i _ => by simp [mul_right_comm]).trans this
    refine y1_end ι z p5 h2 _ _ (i := ii 0) (j := ii 1) (fun r => dt (mul_left_cancel₀ (mul_ne_zero (x0 (ii 0)) (x0 (ii 1))) ?_)) e l hl fun w q => ⟨k 0 w q, k 1 w q⟩
    simp only [det_fin_two, of_apply]
    linear_combination r
  rintro i j w t rfl rfl
  have av : φ ∘ (L₂ (Pi.single i 1)).1 ∘ x = (PowerSeries.X : PowerSeries F) • y1C (y1P o z (Pi.single i 1)) := by rw [l2, comp_orthogonalizer_single, x2, orthogonalizer_smul_constVector_single]
  have ac : φ ∘ (L₁ (Pi.single j 1)).1 ∘ x = y1C (y1P o (ι ∘ X) (Pi.single j 1)) := by rw [l1, comp_orthogonalizer_single, x1, orthogonalizer_smul_constVector_single, one_smul]
  obtain ⟨b1, b2, b3⟩ := cocycle_pair_equations₂ u c0 fz f2 c1 c2 c3 cs v1 v2 v3 vs q3 p1 p2 p3 (fun f => (p4 f).1) n (S := fun v c => S v c) hS (T := fun v c => T v c) tv av ac (mu_orthogonalizer_eq_zero o (ι ∘ X) (Pi.single j 1))
  refine ⟨b1, b2, fun ⟨⟨k, J⟩, m, _, _, j⟩ => ?_⟩
  obtain ⟨⟨_, ⟨θ, hθ, rfl⟩, hk⟩, hl⟩ := id m
  replace hk : ∀ y, (k y : Q) = θ y := hk
  rw [hD]
  exact b3 k m (continuous_induced_rng.2 (((hG θ hθ).1.comp continuous_subtype_val).congr fun y => (hk y).symm)) (fun y z => Subtype.ext (by simp [hk]))
    (fun y => universal_character_eq_of_padicInt_homs_eq u (fun ψ c e => (f4 _ ψ c e).exists) fun l c => hl l c y) J j.1
end ProPGrothendieck.IR
