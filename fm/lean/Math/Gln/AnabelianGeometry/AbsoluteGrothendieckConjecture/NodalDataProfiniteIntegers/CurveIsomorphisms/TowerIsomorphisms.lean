import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.CurveIsomorphisms.CanonicalGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.CurveIsomorphisms.CuspGroupExponents
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Assembly.ExtensionBijection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.TowerIsomorphisms.AlgebraicClosureIsomorphisms

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsQuotW IsQuotE)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (MarkedSurfaceExtensionHypotheses Nod)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F E J F' E' J' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group E]
  [TopologicalSpace E] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [Group E'] [TopologicalSpace E']
  {C : Cv p F E J} {C' : Cv p F' E' J'} {ι : F →* E} {ι' : F' →* E'} {ψ : C.M ≃+* C'.M} {T : Fx C.π ≃+* Fx C'.π}
  {ε : ℕ+ → Qb p} {pr : E →* padicAbsGaloisGroup p} {pr' : E' →* padicAbsGaloisGroup p} {y : J → F} {y' : J' → F'} {h h' : ProfiniteInt₂} {g g' : ℕ}

theorem galois_and_nonempty_of_maximalUnramifiedTower (hC : IsMaximalUnramifiedTower C ε ι pr y h g) (hH : IsAffineHyperbolicExtension ι pr y g) : CurveGroupIsomorphisms.Gal C ι pr g ∧ C.S.Nonempty := by
  classical
  obtain ⟨a1, a2, a3, a4, a5, m, -, -, -, ev, h1, h3, -⟩ := hH
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, -⟩ := hC
  have hc : C.S.card = m := by
    have : C.S = Finset.univ.image (C.b ∘ ev) := Finset.ext fun V => by
      rw [q3, ev.surjective.exists]; simp
    rw [this, Finset.card_image_of_injective _ (q2.comp ev.injective), Finset.card_univ, Fintype.card_fin]
  exact ⟨⟨q1, q2, q3, hc ▸ h3, ⟨a1, a2, a3, a4, a5⟩, ⟨q4.1, q4.2.1, fun γ => (q4.2.2 γ).2⟩, fun e => (q5 e).1, q6, q7,
    q8, q9⟩, Finset.card_pos.1 (by omega)⟩

theorem canonicalGenerator_semilinear_tower_iso [CompactSpace F'] [T2Space F'] [TotallyDisconnectedSpace F'] (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hC : IsMaximalUnramifiedTower C ε ι pr y h g)
    (hC' : IsMaximalUnramifiedTower C' ε ι' pr' y' h' g') (hi : Function.Injective ι') {σ : padicAbsGaloisGroup p} (hs : ProPCurveIsomorphisms.Semi p σ ψ)
    (hO : C.OverT C' ψ T) {φ : F ≃* F'} (hj : ∀ d : F, C.ConjugatesAction C' T (ι d) (ι' (φ d))) {V : Place (Qb p) C.M}
    {V' : Place (Qb p) C'.M} (hV : ∀ z : C.M, z ∈ V.1 ↔ ψ z ∈ V'.1) {γ : GaM C.M} {γ' : GaM C'.M}
    (h1 : NuA ε V γ) (h2 : NuA ε V' γ') : ∃ s : F', PwA (s * C'.π γ' * s⁻¹) (chA p σ) (φ (C.π γ)) := by
  obtain ⟨Ψ, hΨ, -⟩ := MarkedGraphOfGroups.is_ext (ac := C.Φ.comp ι) (ac' := C'.Φ.comp ι') (φ := φ) hC.2.2.2.2.2.2.2.1
    hC'.2.2.2.2.2.2.2.1 (hC'.2.2.2.2.2.1.comp hi) T hO hj
  obtain ⟨δ, hδ⟩ := MarkedGraphOfGroups.exists_algEquiv_conj hΨ.1 γ
  rw [← hΨ.2 γ δ hδ]
  exact canonicalGenerator_change_rootsOfUnity hC'.2.2.2.1.1 hε (rootSystem_map_eq_pow_profiniteCyclotomicChar hε σ) h2 (canonicalGenerator_transport hΨ.1 hs hV hδ h1)
end

theorem extension_isom_of_curveGroup_isom (hQ : CurveGroupIsomorphisms.IsomOfNoFurtherPExtension p True) (hK : Cusp_Cut p) : ExtensionIsoFromTowers p := by
  intro hp F _ _ _ _ _ _ E _ _ _ _ _ _ J C ι pr y h g F' _ _ _ _ _ _ E' _ _ _ _ _ _ J' C' ι' pr' y' h' g' ε σ Θ φ
    τ u hε hC hH hC' hH' hΘ h1 h2 h3
  obtain ⟨-, -, ψ, T, a1, a2, a3, a4⟩ := hQ hp F E J C ι pr g F' E' J' C' ι' pr' g' σ Θ (galois_and_nonempty_of_maximalUnramifiedTower hC hH).1
    (CurveGroupIsomorphisms.GermsToIsomorphisms.noUnramifiedPQuotient_of_ker_eq_inertiaClosure hC.2.2.2.1.2.2) (galois_and_nonempty_of_maximalUnramifiedTower hC' hH').1 (CurveGroupIsomorphisms.GermsToIsomorphisms.noUnramifiedPQuotient_of_ker_eq_inertiaClosure hC'.2.2.2.1.2.2) (Or.inl trivial) hΘ h2
  obtain ⟨hι, -, -, -, -, m, -, -, -, ev, hm, -⟩ := hH
  obtain ⟨hι', hi', -, -, -, m', α', β', z', ev', -, h3', hM', hy'⟩ := hH'
  have hφ : Continuous φ := (hι'.isClosedEmbedding hi').isInducing.continuous_iff.2 ((hΘ.comp hι).congr h1)
  have key : ∀ c : J, (h : ProfiniteInt₂) * u = h' * chA p σ ∧ ∀ v : C.M, v ∈ (C.b c).1 ↔ ψ v ∈ (C'.b (τ c)).1 := fun c => by
    obtain ⟨c', hb⟩ := a1.2.2.1 c
    obtain ⟨γ, w, n1, n2, n3⟩ := hC.2.2.2.2.2.2.2.2.2.2 c
    obtain ⟨γ', w', n1', n2', n3'⟩ := hC'.2.2.2.2.2.2.2.2.2.2 c'
    obtain ⟨s, k1⟩ := canonicalGenerator_semilinear_tower_iso hε hC hC' hi' a1.1 a2 (φ := φ) (fun d => h1 d ▸ a3 (ι d)) hb n1 n1'
    obtain ⟨f, hf⟩ := h3 c
    obtain ⟨A, B, k2, k3, k4⟩ := exists_isConj_profinitePow_pair φ hφ n2 n3 n2' n3' hf k1
    obtain ⟨j1, e1⟩ := ev'.surjective (τ c)
    obtain ⟨j2, rfl⟩ := ev'.surjective c'
    rw [← e1] at k2 ⊢
    obtain ⟨rfl, k6⟩ := cusp_eq_and_exponent_eq_of_isConj hK hp (y := fun i : Fin m' => y' (ev' i)) hM' h3' hy' (b := h' * profiniteCyclotomicUnit σ) k2 k3 k4
    exact ⟨k6, hb⟩
  exact ⟨(key (ev ⟨0, hm⟩)).1, ψ, T, a1.1, a2, a3, fun c => (key c).2,
    fun T1 k1 k2 => a4 T1 k1 fun d => (h1 d).symm ▸ k2 d⟩

theorem extension_lift_of_curveGroup_lift (hL : CurveGroupIsomorphisms.Lift p (CurveGroupIsomorphisms.kA p)) : CurveIsoLiftsToExtensions p := by
  intro _ F _ _ _ _ _ _ E _ _ _ _ _ _ J C ι pr y h g F' _ _ _ _ _ _ E' _ _ _ _ _ _ J' C' ι' pr' y' g' ε ψ τ hε hC hH
    hC' hH' hr hψ ha hb
  obtain ⟨Θ, a1, a2, a3⟩ := hL F E J C ι pr g F' E' J' C' ι' pr' g' 1 ψ (galois_and_nonempty_of_maximalUnramifiedTower hC hH).1
    hC.2.2.2.1.2.2 (galois_and_nonempty_of_maximalUnramifiedTower hC' hH').1 hC'.2.2.2.1.2.2 (fun s => by rw [hr, one_mul, inv_one, mul_one])
    ⟨hψ, fun e e' h => ha e e' (by rw [h, one_mul, inv_one, mul_one]), fun c => ⟨τ c, hb c⟩,
      fun c' => ⟨τ.symm c', by simpa using hb (τ.symm c')⟩⟩
  obtain ⟨T, t1, t2⟩ := (a3 Θ).2 ⟨1, fun e => by simp⟩
  simp only [one_mul, inv_one, mul_one] at a2
  obtain ⟨hι, hi, -, -, hk, -⟩ := hH
  obtain ⟨hι', hi', -, -, hk', -⟩ := hH'
  obtain ⟨φ, h1⟩ : ∃ φ : F ≃* F', ∀ d : F, Θ (ι d) = ι' (φ d) :=
    ⟨((MonoidHom.ofInjective hi).trans (MarkedGraphOfGroups.as_res Θ ι.range ι'.range fun e => by
      rw [hk, hk', MonoidHom.mem_ker, MonoidHom.mem_ker, a2])).trans (MonoidHom.ofInjective hi').symm, fun d => by
      rw [MulEquiv.trans_apply, MonoidHom.apply_ofInjective_symm]; rfl⟩
  have hφ : Continuous φ := (hι'.isClosedEmbedding hi').isInducing.continuous_iff.2 ((a1.comp hι).congr h1)
  refine ⟨T, Θ, φ, t1, a1, hφ, t2, h1, a2, fun c => ?_⟩
  obtain ⟨γ, w, n1, n2, n3⟩ := hC.2.2.2.2.2.2.2.2.2.2 c
  obtain ⟨γ', w', n1', n2', n3'⟩ := hC'.2.2.2.2.2.2.2.2.2.2 (τ c)
  obtain ⟨s, k1⟩ := canonicalGenerator_semilinear_tower_iso hε hC hC' hi' hψ t1 (φ := φ) (fun d => h1 d ▸ t2 (ι d)) (hb c) n1 n1'
  rw [profiniteCyclotomicChar_one] at k1
  exact isConj_of_isConj_profinitePow_unit (profinitePow_map φ.toMonoidHom hφ n2) n2'
    (((φ.toMonoidHom.map_isConj n3).symm.trans (isConj_iff.2 ⟨s, (eq_of_profinitePow_one k1).symm⟩).symm).trans n3')

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
