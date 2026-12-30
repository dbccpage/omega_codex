import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.KummerTransport

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ac_eps {ε : ℕ → Qb p} (hε : CurveSurfaceGroup.Eps p ε) (σ : padicAbsGaloisGroup p) (m : ℕ) (a : ℤ_[p]) :
    σ (ε m ^ (PadicInt.toZModPow m a).val) = ε m ^ (PadicInt.toZModPow m (chG p σ * a)).val := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h1 := (hε m).1.pow_eq_one
  rw [map_pow, padicCyclotomicChar_bar m _ h1 σ, ← pow_mul, map_mul, ZMod.val_mul, ← pow_eq_pow_mod _ h1]
  rfl

variable {F E J F' E' J' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group E]
  [TopologicalSpace E] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [Group E'] [TopologicalSpace E']
  {C : Cv p F E J} {C' : Cv p F' E' J'}
  {ι : F →* E} {ι' : F' →* E'} {ψ : C.M ≃+* C'.M} {T : Fx C.π ≃+* Fx C'.π} {Θ : E ≃* E'} {φ : F ≃* F'}
  {ε : ℕ → Qb p} {σ : padicAbsGaloisGroup p}

theorem ac_tr (hε : CurveSurfaceGroup.Eps p ε) (hψ : ProPCurveIsomorphisms.Semi p σ ψ) (hL : towerIsoInducesGroupIsos C C' ι ι' ψ T Θ φ) {c : J} {c' : J'}
    (hb : ∀ z : C.M, z ∈ (C.b c).1 ↔ ψ z ∈ (C'.b c').1) {w : F} {w' : F'}
    (hw : ∀ d : F, d ∈ Cyc w ↔ φ d ∈ Cyc w') {O : ValuationSubring (Fx C.π)} (hO : C.IsPlaceWithCyclicStabiliser ι c w O) :
    ∃ O' : ValuationSubring (Fx C'.π), C'.IsPlaceWithCyclicStabiliser ι' c' w' O' ∧ ∀ (s : C.M) (κ : E → ℤ_[p]), C.Kap ε O s κ →
      C'.Kap ε O' (ψ s) fun e' : E' => chG p σ * κ (Θ.symm e') := by
  obtain ⟨O', hT⟩ : ∃ O' : ValuationSubring (Fx C'.π), ∀ z : Fx C.π, z ∈ O ↔ T z ∈ O' :=
    ⟨O.comap (T.symm : Fx C'.π →+* Fx C.π), fun z => by simp⟩
  have hK : ∀ e : E, C.KeepsValuationSubring O e ↔ C'.KeepsValuationSubring O' (Θ e) := fun e => by
    unfold Cv.KeepsValuationSubring
    rw [T.surjective.forall]
    refine forall_congr' fun z => ?_
    rw [← hL.2.1 e z, ← hT, ← hT]
  refine ⟨O', ⟨?_, fun d => ?_⟩, fun s κ ⟨r, h1, h2⟩ => ⟨fun m => T (r m), fun m => ⟨?_, ?_, ?_⟩, fun e he m => ?_⟩⟩
  · ext z
    obtain ⟨z, rfl⟩ := ψ.surjective z
    rw [← hb, ← hO.1, ValuationSubring.mem_comap, ValuationSubring.mem_comap, ← hL.1 z, ← hT]
  · obtain ⟨d, rfl⟩ := φ.surjective d
    rw [← hL.2.2, ← hK, hO.2, hw]
  · exact (map_ne_zero_iff T T.injective).2 (h1 m).1
  · have := (as_lt T hT _).1 (h1 m).2.1
    rwa [map_sub, map_div₀, map_pow, map_one, hL.1 s] at this
  · have := (as_lt T hT _).1 (h1 m).2.2
    rwa [map_sub, map_div₀, map_pow, map_one] at this
  · obtain ⟨e, rfl⟩ := Θ.surjective e
    have := (as_lt T hT _).1 (h2 e ((hK e).2 he) m)
    rw [map_sub, map_div₀, hL.2.1 e, tower_semilinear_of_semilinear_of_over hψ hL.1, ac_eps hε] at this
    simp only [MulEquiv.symm_apply_apply]
    exact this

omit [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace E] in
theorem ac_g_over {pr' : E' →* padicAbsGaloisGroup p} {y' : J' → F'} {h' : ℤ_[p]} {g' : ℕ} (hC' : C'.IsCurveGaloisGroup ε ι' pr' y' h' g')
    (d : F') (o : C.OverT C' ψ T) : C.OverT C' ψ (T.trans (C'.Φ (ι' d))) := fun z => by
  rw [RingEquiv.trans_apply, o z, tower_action_kernel_fixes_base_field hC']

omit [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace E] in
theorem ac_g_semi {pr' : E' →* padicAbsGaloisGroup p} {y' : J' → F'} {h' : ℤ_[p]} {g' : ℕ} (hC' : C'.IsCurveGaloisGroup ε ι' pr' y' h' g')
    (d : F') {σ' : padicAbsGaloisGroup p} (e : σ' = σ) (o : C.SemiT C' σ T) : C.SemiT C' σ' (T.trans (C'.Φ (ι' d))) := fun s => by
  rw [RingEquiv.trans_apply, o s, e]
  exact tower_action_kernel_fixes_base_field hC' _ _

omit [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace E] [TopologicalSpace F'] [IsTopologicalGroup F']
  [TopologicalSpace E']

theorem cj_trans_of_conj (c : E') {γ : E} {γ' : E'} (h1 : C.ConjugatesAction C' T γ (c⁻¹ * γ' * c)) :
    C.ConjugatesAction C' (T.trans (C'.Φ c)) γ γ' := fun z => by
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, h1 z, ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul,
    ← map_mul, mul_assoc c⁻¹, mul_inv_cancel_left]

theorem ac_g_eq {ψ1 : C.M ≃+* C'.M} (o1 : C.OverT C' ψ1 T) (o : C.OverT C' ψ T) : ψ1 = ψ :=
  RingEquiv.ext fun z => (algebraMap C'.M (Fx C'.π)).injective ((o1 z).symm.trans (o z))

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
