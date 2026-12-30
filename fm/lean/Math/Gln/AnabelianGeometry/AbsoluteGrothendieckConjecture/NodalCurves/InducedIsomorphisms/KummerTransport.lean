import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.VertexIsomorphisms

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem as_lt {K K' : Type} [Field K] [Field K'] (T : K ≃+* K') {O : ValuationSubring K} {O' : ValuationSubring K'}
    (h : ∀ z : K, z ∈ O ↔ T z ∈ O') (z : K) : O.valuation z < 1 ↔ O'.valuation (T z) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, h, map_inv₀, map_eq_zero_iff T T.injective]

theorem as_unif {k M M' : Type} [Field k] [Field M] [Field M'] [Algebra k M] [Algebra k M'] (ψ : M ≃+* M')
    {V : Place k M} {V' : Place k M'} (h : ∀ z : M, z ∈ V.1 ↔ ψ z ∈ V'.1) {s : M} (hs : IsUnif V s) :
    IsUnif V' (ψ s) := by
  refine ⟨(map_ne_zero_iff ψ ψ.injective).2 hs.1, (as_lt ψ h s).1 hs.2.1, fun a ha => ?_⟩
  obtain ⟨a, rfl⟩ := ψ.surjective a
  obtain ⟨c, hc⟩ := (V.1.valuation_le_iff _ _).1 (hs.2.2 a ((as_lt ψ h a).2 ha))
  exact (V'.1.valuation_le_iff _ _).2 ⟨⟨ψ c, (h c).1 c.2⟩, by rw [← hc, map_mul]⟩

variable {F E J F' E' J' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group E]
  [TopologicalSpace E] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [Group E'] [TopologicalSpace E']
  {C : Cv p F E J} {C' : Cv p F' E' J'}

def towerIsoInducesGroupIsos (C : Cv p F E J) (C' : Cv p F' E' J') (ι : F →* E) (ι' : F' →* E') (ψ : C.M ≃+* C'.M)
    (T : Fx C.π ≃+* Fx C'.π) (Θ : E ≃* E') (φ : F ≃* F') : Prop :=
  C.OverT C' ψ T ∧ (∀ e : E, C.ConjugatesAction C' T e (Θ e)) ∧ ∀ d : F, Θ (ι d) = ι' (φ d)

variable {ι : F →* E} {ι' : F' →* E'} {ψ : C.M ≃+* C'.M} {T : Fx C.π ≃+* Fx C'.π} {Θ : E ≃* E'} {φ : F ≃* F'}
  {ε : ℕ → Qb p} {pr : E →* padicAbsGaloisGroup p} {pr' : E' →* padicAbsGaloisGroup p} {y : J → F} {y' : J' → F'} {h h' : ℤ_[p]} {g g' : ℕ}

theorem tower_action_kernel_fixes_base_field (hC : C.IsCurveGaloisGroup ε ι pr y h g) (d : F) (z : C.M) :
    C.Φ (ι d) (algebraMap C.M (Fx C.π) z) = algebraMap C.M (Fx C.π) z := by
  obtain ⟨γ, rfl⟩ := hC.2.2.2.1.2.1 d
  exact Subtype.ext ((hC.2.2.2.2.2.2.2.1 γ _).trans (γ.commutes z))

theorem as_adj (hC' : C'.IsCurveGaloisGroup ε ι' pr' y' h' g') (hL : towerIsoInducesGroupIsos C C' ι ι' ψ T Θ φ) (d : F') :
    towerIsoInducesGroupIsos C C' ι ι' ψ (T.trans (C'.Φ (ι' d⁻¹))) (Θ.trans (MulAut.conj (ι' d⁻¹))) (φ.trans (MulAut.conj d⁻¹)) := by
  refine ⟨fun z => ?_, fun e z => ?_, fun a => ?_⟩
  · rw [RingEquiv.trans_apply, hL.1 z, tower_action_kernel_fixes_base_field hC']
  · rw [RingEquiv.trans_apply, RingEquiv.trans_apply, hL.2.1 e z, MulEquiv.trans_apply, MulAut.conj_apply,
      ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel_right]
  · rw [MulEquiv.trans_apply, MulEquiv.trans_apply, MulAut.conj_apply, MulAut.conj_apply, hL.2.2, map_mul, map_mul,
      map_inv ι' d⁻¹]

theorem as_equiv (hC : C.IsCurveGaloisGroup ε ι pr y h g) (hC' : C'.IsCurveGaloisGroup ε ι' pr' y' h' g') {e : E} {e' : E'}
    (h1 : C.OverT C' ψ T) (h2 : C.ConjugatesAction C' T e e') (z : C.M) : ψ (C.a e z) = C'.a e' (ψ z) := by
  apply (algebraMap C'.M (Fx C'.π)).injective
  rw [← h1, ← hC.2.2.2.2.2.2.2.2.1, h2, h1, hC'.2.2.2.2.2.2.2.2.1]

theorem as_par (hC : C.IsCurveGaloisGroup ε ι pr y h g) (hC' : C'.IsCurveGaloisGroup ε ι' pr' y' h' g') (hL : towerIsoInducesGroupIsos C C' ι ι' ψ T Θ φ)
    {c : J} {c' : J'} (hb : ∀ z : C.M, z ∈ (C.b c).1 ↔ ψ z ∈ (C'.b c').1) {s : C.M} (hs : C.Par c s) :
    C'.Par c' (ψ s) := by
  refine ⟨as_unif ψ hb hs.1, fun e => ?_⟩
  obtain ⟨e, rfl⟩ := Θ.surjective e
  rw [← as_equiv hC hC' hL.1 (hL.2.1 e), hs.2]

theorem as_tr (hψ : ProPCurveIsomorphisms.Semi p 1 ψ) (hL : towerIsoInducesGroupIsos C C' ι ι' ψ T Θ φ) {c : J} {c' : J'}
    (hb : ∀ z : C.M, z ∈ (C.b c).1 ↔ ψ z ∈ (C'.b c').1) {w : F} {w' : F'}
    (hw : ∀ d : F, d ∈ Cyc w ↔ φ d ∈ Cyc w') {O : ValuationSubring (Fx C.π)} (hO : C.IsPlaceWithCyclicStabiliser ι c w O) :
    ∃ O' : ValuationSubring (Fx C'.π), C'.IsPlaceWithCyclicStabiliser ι' c' w' O' ∧ (∀ e : E, C.KeepsValuationSubring O e ↔ C'.KeepsValuationSubring O' (Θ e)) ∧
      ∀ (s : C.M) (κ : E → ℤ_[p]), C.Kap ε O s κ →
      C'.Kap ε O' (ψ s) fun e' : E' => κ (Θ.symm e') := by
  obtain ⟨O', hT⟩ : ∃ O' : ValuationSubring (Fx C'.π), ∀ z : Fx C.π, z ∈ O ↔ T z ∈ O' :=
    ⟨O.comap (T.symm : Fx C'.π →+* Fx C.π), fun z => by simp⟩
  have hK : ∀ e : E, C.KeepsValuationSubring O e ↔ C'.KeepsValuationSubring O' (Θ e) := fun e => by
    unfold Cv.KeepsValuationSubring
    rw [T.surjective.forall]
    refine forall_congr' fun z => ?_
    rw [← hL.2.1 e z, ← hT, ← hT]
  refine ⟨O', ⟨?_, fun d => ?_⟩, hK, fun s κ ⟨r, h1, h2⟩ => ⟨fun m => T (r m), fun m => ⟨?_, ?_, ?_⟩, fun e he m => ?_⟩⟩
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
    rw [map_sub, map_div₀, hL.2.1 e, tower_semilinear_of_semilinear_of_over hψ hL.1] at this
    simp only [MulEquiv.symm_apply_apply]
    exact this

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
