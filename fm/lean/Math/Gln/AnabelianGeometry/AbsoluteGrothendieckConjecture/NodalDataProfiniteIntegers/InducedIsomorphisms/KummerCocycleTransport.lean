import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.InducedIsomorphisms.FlagGroupNormalisers

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll MarkedSurfaceExtensionHypotheses Nod Can)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem galois_exists_conj_of_tower_isos_over {F E J F' E' J' : Type} [Group F] [Group E] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F']
    [Group E'] [TopologicalSpace E'] {C : Cv p F E J} {C' : Cv p F' E' J'} {ι' : F' →* E'} {ψ : C.M ≃+* C'.M}
    {T T1 : Fx C.π ≃+* Fx C'.π} {ε : ℕ+ → Qb p} {pr' : E' →* padicAbsGaloisGroup p} {y' : J' → F'} {h' : ProfiniteInt₂} {g' : ℕ}
    (hC' : IsMaximalUnramifiedTower C' ε ι' pr' y' h' g') (h : C.OverT C' ψ T) (h1 : C.OverT C' ψ T1) :
    ∃ c : E', pr' c = 1 ∧ ∀ (e : E) (e1 e2 : E'), C.ConjugatesAction C' T1 e e1 → C.ConjugatesAction C' T e e2 → e1 = c * e2 * c⁻¹ := by
  have hM : ∀ z : C'.M, (T.symm.trans T1) (algebraMap C'.M (Fx C'.π) z) = algebraMap C'.M (Fx C'.π) z := fun z => by
    obtain ⟨z, rfl⟩ := ψ.surjective z
    rw [RingEquiv.trans_apply, ← h, RingEquiv.symm_apply_apply, h1, h]
  obtain ⟨c, hc⟩ := hC'.2.2.2.2.2.2.2.2.2.1 (T.symm.trans T1) fun z _ => hM z
  refine ⟨c, AlgEquiv.ext fun s => ?_, fun e e1 e2 a1 a2 => ?_⟩
  · apply (algebraMap (Qb p) C'.M).injective
    apply (algebraMap C'.M (Fx C'.π)).injective
    rw [← (hC'.2.2.2.2.1 c).1 s]
    exact (hC'.2.2.2.2.2.2.2.2.1 c _).symm.trans (by rw [hc]; exact hM _)
  · rw [eq_mul_inv_iff_mul_eq]
    refine hC'.2.2.2.2.2.1 (RingEquiv.ext fun z => ?_)
    obtain ⟨z, rfl⟩ := T.surjective z
    rw [map_mul, map_mul, RingAut.mul_apply, RingAut.mul_apply, ← a2, hc, RingEquiv.trans_apply,
      RingEquiv.trans_apply, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, a1]

variable {F E J F' E' J' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group E]
  [TopologicalSpace E] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [Group E'] [TopologicalSpace E']
  {C : Cv p F E J} {C' : Cv p F' E' J'}
  {ι : F →* E} {ι' : F' →* E'} {ψ ψ1 : C.M ≃+* C'.M} {T T1 : Fx C.π ≃+* Fx C'.π} {Θ : E ≃* E'} {φ : F ≃* F'}
  {ε : ℕ+ → Qb p} {pr : E →* padicAbsGaloisGroup p} {pr' : E' →* padicAbsGaloisGroup p} {y : J → F} {y' : J' → F'} {h h' : ProfiniteInt₂} {g g' : ℕ}

theorem geometric_tower_act_algebraMap (hC : IsMaximalUnramifiedTower C ε ι pr y h g) (d : F) (z : C.M) :
    C.Φ (ι d) (algebraMap C.M (Fx C.π) z) = algebraMap C.M (Fx C.π) z := by
  obtain ⟨γ, rfl⟩ := hC.2.2.2.1.2.1 d
  exact Subtype.ext ((hC.2.2.2.2.2.2.2.1 γ _).trans (γ.commutes z))

theorem local_iso_trans_conj_inv (hC' : IsMaximalUnramifiedTower C' ε ι' pr' y' h' g') (hL : towerIsoInducesGroupIsos C C' ι ι' ψ T Θ φ) (d : F') :
    towerIsoInducesGroupIsos C C' ι ι' ψ (T.trans (C'.Φ (ι' d⁻¹))) (Θ.trans (MulAut.conj (ι' d⁻¹))) (φ.trans (MulAut.conj d⁻¹)) := by
  refine ⟨fun z => ?_, fun e z => ?_, fun a => ?_⟩
  · rw [RingEquiv.trans_apply, hL.1 z, geometric_tower_act_algebraMap hC']
  · rw [RingEquiv.trans_apply, RingEquiv.trans_apply, hL.2.1 e z, MulEquiv.trans_apply, MulAut.conj_apply,
      ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel_right]
  · rw [MulEquiv.trans_apply, MulEquiv.trans_apply, MulAut.conj_apply, MulAut.conj_apply, hL.2.2, map_mul, map_mul,
      map_inv ι' d⁻¹]

theorem field_iso_equivariant (hC : IsMaximalUnramifiedTower C ε ι pr y h g) (hC' : IsMaximalUnramifiedTower C' ε ι' pr' y' h' g') {e : E} {e' : E'}
    (h1 : C.OverT C' ψ T) (h2 : C.ConjugatesAction C' T e e') (z : C.M) : ψ (C.a e z) = C'.a e' (ψ z) := by
  apply (algebraMap C'.M (Fx C'.π)).injective
  rw [← h1, ← hC.2.2.2.2.2.2.2.2.1, h2, h1, hC'.2.2.2.2.2.2.2.2.1]

theorem fixed_parameter_map (hC : IsMaximalUnramifiedTower C ε ι pr y h g) (hC' : IsMaximalUnramifiedTower C' ε ι' pr' y' h' g') (hL : towerIsoInducesGroupIsos C C' ι ι' ψ T Θ φ)
    {c : J} {c' : J'} (hb : ∀ z : C.M, z ∈ (C.b c).1 ↔ ψ z ∈ (C'.b c').1) {s : C.M} (hs : C.Par c s) :
    C'.Par c' (ψ s) := by
  refine ⟨as_unif ψ hb hs.1, fun e => ?_⟩
  obtain ⟨e, rfl⟩ := Θ.surjective e
  rw [← field_iso_equivariant hC hC' hL.1 (hL.2.1 e), hs.2]

theorem kummerCocycle_transport (hψ : ProPCurveIsomorphisms.Semi p 1 ψ) (hL : towerIsoInducesGroupIsos C C' ι ι' ψ T Θ φ) {c : J} {c' : J'}
    (hb : ∀ z : C.M, z ∈ (C.b c).1 ↔ ψ z ∈ (C'.b c').1) {w : F} {w' : F'}
    (hw : ∀ d : F, d ∈ Cyc w ↔ φ d ∈ Cyc w') {O : ValuationSubring (Fx C.π)} (hO : C.IsPlaceWithCyclicStabiliser ι c w O) :
    ∃ O' : ValuationSubring (Fx C'.π), C'.IsPlaceWithCyclicStabiliser ι' c' w' O' ∧ (∀ e : E, C.KeepsValuationSubring O e ↔ C'.KeepsValuationSubring O' (Θ e)) ∧
      ∀ (s : C.M) (κ : E → ProfiniteInt₂), IsKummerCocycleAt C ε O s κ →
      IsKummerCocycleAt C' ε O' (ψ s) fun e' : E' => κ (Θ.symm e') := by
  obtain ⟨O', hT⟩ : ∃ O' : ValuationSubring (Fx C'.π), ∀ z : Fx C.π, z ∈ O ↔ T z ∈ O' :=
    ⟨O.comap (T.symm : Fx C'.π →+* Fx C.π), fun z => by simp⟩
  have hK : ∀ e : E, C.KeepsValuationSubring O e ↔ C'.KeepsValuationSubring O' (Θ e) := fun e => by
    unfold Cv.KeepsValuationSubring
    rw [T.surjective.forall]
    refine forall_congr' fun z => ?_
    rw [← hL.2.1 e z, ← hT, ← hT]
  refine ⟨O', ⟨?_, fun d => ?_⟩, hK, fun s κ ⟨r, h1, h2⟩ => ⟨fun m => T (r m), fun m => ⟨?_, ?_, fun m' => ?_⟩, fun e he m => ?_⟩⟩
  · ext z
    obtain ⟨z, rfl⟩ := ψ.surjective z
    rw [← hb, ← hO.1, ValuationSubring.mem_comap, ValuationSubring.mem_comap, ← hL.1 z, ← hT]
  · obtain ⟨d, rfl⟩ := φ.surjective d
    rw [← hL.2.2, ← hK, hO.2, hw]
  · exact (map_ne_zero_iff T T.injective).2 (h1 m).1
  · have := (as_lt T hT _).1 (h1 m).2.1
    rwa [map_sub, map_div₀, map_pow, map_one, hL.1 s] at this
  · have := (as_lt T hT _).1 ((h1 m).2.2 m')
    rwa [map_sub, map_div₀, map_pow, map_one] at this
  · obtain ⟨e, rfl⟩ := Θ.surjective e
    have := (as_lt T hT _).1 (h2 e ((hK e).2 he) m)
    rw [map_sub, map_div₀, hL.2.1 e, tower_semilinear_of_semilinear_of_over hψ hL.1] at this
    simp only [MulEquiv.symm_apply_apply]
    exact this

theorem exists_local_iso_trans_conj (hC' : IsMaximalUnramifiedTower C' ε ι' pr' y' h' g') (hL : towerIsoInducesGroupIsos C C' ι ι' ψ T Θ φ) (d : F') :
    ∃ T2 : Fx C.π ≃+* Fx C'.π, towerIsoInducesGroupIsos C C' ι ι' ψ T2 (Θ.trans (MulAut.conj (ι' d))) (φ.trans (MulAut.conj d)) := by
  have := local_iso_trans_conj_inv hC' hL d⁻¹
  rw [inv_inv d] at this
  exact ⟨_, this⟩

theorem act_geometric_mul (hC : IsMaximalUnramifiedTower C ε ι pr y h g) (d : F) (e : E) (z : C.M) : C.a (ι d * e) z = C.a e z := by
  have h3 := hC.2.2.2.2.2.2.2.2.1
  apply (algebraMap C.M (Fx C.π)).injective
  rw [← h3 (ι d * e) z, map_mul, RingAut.mul_apply, h3 e z]
  exact geometric_tower_act_algebraMap hC d _

theorem field_iso_unique_of_tower_unique (hC' : IsMaximalUnramifiedTower C' ε ι' pr' y' h' g') (d : F') (o : C.OverT C' ψ T) (s1 : ProPCurveIsomorphisms.Semi p 1 ψ1)
    (o1 : C.OverT C' ψ1 T1) (c1 : ∀ γ : E, C.ConjugatesAction C' T1 γ (ι' d * Θ γ * (ι' d)⁻¹))
    (u : ∀ T1 : Fx C.π ≃+* Fx C'.π, C.SemiT C' 1 T1 → (∀ γ : E, C.ConjugatesAction C' T1 γ (Θ γ)) → T1 = T) : ψ1 = ψ := by
  have o2 : C.OverT C' ψ1 (T1.trans (C'.Φ (ι' d⁻¹))) := fun z => by
    rw [RingEquiv.trans_apply, o1 z, geometric_tower_act_algebraMap hC']
  have e := u _ (tower_semilinear_of_semilinear_of_over s1 o2) fun γ z => by
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, c1 γ z, ← RingAut.mul_apply, ← RingAut.mul_apply,
      ← map_mul, ← map_mul, map_inv ι', mul_assoc (ι' d), inv_mul_cancel_left]
  refine RingEquiv.ext fun z => (algebraMap C'.M (Fx C'.π)).injective ?_
  rw [← o2, e, o]

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
