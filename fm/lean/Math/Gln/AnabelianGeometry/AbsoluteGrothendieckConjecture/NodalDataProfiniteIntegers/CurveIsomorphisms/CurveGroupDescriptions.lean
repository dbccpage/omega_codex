import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.CurveIsomorphisms.CanonicalGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.RootsOfUnityTheorems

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
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {F E J : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {ι : F →* E} {pr : E →* Γ} {pr0 : E →* padicAbsGaloisGroup p} {n g : ℕ} {y : J → F} {ε : ℕ+ → Qb p} {h : ProfiniteInt₂ˣ}

theorem isMaximalUnramifiedTower_mk {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] {b : J → Place (Qb p) M}
    {S : Finset (Place (Qb p) M)} {ρ : GaM M →* F} {a : Γ →* RingAut M} {ε0 : ℕ+ → Qb p} {Φ : E →* RingAut (Fx ρ)}
    (ev : Fin n ≃ J) (hW : IsQuotW p ι pr (fun j : Fin n => y (ev j)) g M (fun j : Fin n => b (ev j)) S ρ a ε0 Φ)
    (hF : ∀ γ : GaM M, ρ γ = 1 → InAll S γ)
    (hp : ∀ e : E, pr0 e = pr e) (hε : IsCompatiblePrimitiveRootSystem₃ ε) (he : ∀ m : ℕ+, ε m = ε0 m ^ ex h m) :
    IsMaximalUnramifiedTower (⟨M, b, S, ρ, a.comp pr, Φ⟩ : Cv p F E J) ε ι pr0 y h g := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14⟩ := hW
  refine ⟨q1, (Function.Injective.of_comp_iff' b ev.bijective).1 q2, fun V => (q3 V).trans
    (ev.surjective.exists (p := fun c => b c = V)).symm, ⟨q4, q5, fun γ => ⟨hF γ, q6 γ⟩⟩,
    fun e => ⟨hp e ▸ (q7 (pr e)).1, ev.surjective.forall.2 (q7 (pr e)).2⟩, q8, q9, q10, q11,
    fun T hT => q12 T fun z hz => hT z fun e => hz _, ev.surjective.forall.2 fun j => ?_⟩
  obtain ⟨γ0, n1, n2⟩ := q14 j
  obtain ⟨γ, hγ⟩ := CurveGroupType.SurfaceGroupStructure.as_nu_ex hε (b (ev j))
  obtain ⟨s, k1⟩ := canonicalGenerator_change_rootsOfUnity q4 q13 he n1 hγ
  obtain ⟨t, ht⟩ := isConj_iff.1 n2
  have k2 := profinitePow_conj (t * s⁻¹) k1
  rw [show t * s⁻¹ * (s * ρ γ0 * s⁻¹) * (t * s⁻¹)⁻¹ = t * ρ γ0 * t⁻¹ by group, ht] at k2
  exact ⟨γ, _, hγ, k2, isConj_iff.2 ⟨_, rfl⟩⟩

theorem exists_maximalUnramifiedTower_of_quotient (ev : Fin n ≃ J) (hQ : IsQuotE p ι pr (fun j : Fin n => y (ev j)) g True)
    (hp : ∀ e : E, pr0 e = pr e) (hε : IsCompatiblePrimitiveRootSystem₃ ε) :
    ∃ (C : Cv p F E J) (h : ProfiniteInt₂ˣ), IsMaximalUnramifiedTower C ε ι pr0 y h g := by
  obtain ⟨M, _, _, _, _, _, b, S, ρ, a, ε0, Φ, hW, -, hF⟩ := hQ
  obtain ⟨h, he⟩ := exists_unit_rootsOfUnity_eq_pow hW.2.2.2.2.2.2.2.2.2.2.2.2.1 hε
  obtain ⟨b', rfl⟩ : ∃ b' : J → Place (Qb p) M, b = fun j : Fin n => b' (ev j) :=
    ⟨fun c => b (ev.symm c), funext fun j => by simp only [Equiv.symm_apply_apply]⟩
  exact ⟨_, h, isMaximalUnramifiedTower_mk ev hW (hF trivial) hp hε he⟩

theorem isQuotient_of_maximalUnramifiedTower {C : Cv p F E J} (ev : Fin n ≃ J) (hC : IsMaximalUnramifiedTower C ε ι pr0 y h g) (hs : Function.Surjective pr)
    (hp : ∀ e : E, pr0 e = pr e) (hk : ∀ e : E, pr e = 1 → e ∈ ι.range) (hε : IsCompatiblePrimitiveRootSystem₃ ε) :
    IsQuotE p ι pr (fun j : Fin n => y (ev j)) g True := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := hC
  have hle : pr.ker ≤ C.a.ker := fun e he => by
    obtain ⟨d, rfl⟩ := hk e he
    obtain ⟨γ, rfl⟩ := q4.2.1 d
    exact RingEquiv.ext fun z => (algebraMap C.M (Fx C.π)).injective
      ((q9 _ z).symm.trans (Subtype.ext ((q8 γ _).trans (γ.commutes z))))
  obtain ⟨a, ha⟩ : ∃ a : Γ →* RingAut C.M, ∀ e : E, a (pr e) = C.a e :=
    ⟨pr.liftOfSurjective hs ⟨C.a, hle⟩, fun e => pr.liftOfRightInverse_comp_apply _ _ _ e⟩
  have h0 := rootsOfUnity_system_pow_unit hε h⁻¹
  refine ⟨C.M, _, _, inferInstance, _, inferInstance, fun j => C.b (ev j), C.S, C.π, a, _, C.Φ,
    ⟨q1, q2.comp ev.injective, fun V => (q3 V).trans ev.surjective.exists, q4.1, q4.2.1, fun γ => (q4.2.2 γ).2,
      hs.forall.2 fun e => ?_, q6, q7, q8, fun e z => by rw [ha]; exact q9 e z,
      fun T hT => q10 T fun z hz => hT z (hs.forall.2 fun e => by rw [ha]; exact hz e), h0, fun j => ?_⟩,
    fun _ _ _ _ _ _ ht γ => ht γ ((q4.2.2 γ).1 γ.2), fun _ γ => (q4.2.2 γ).1⟩
  · rw [ha, ← hp]
    exact ⟨(q5 e).1, fun c => (q5 e).2 _⟩
  · obtain ⟨γ, w, n1, n2, n3⟩ := q11 (ev j)
    obtain ⟨γ0, hγ⟩ := CurveGroupType.SurfaceGroupStructure.as_nu_ex h0 (C.b (ev j))
    obtain ⟨s, k1⟩ := canonicalGenerator_change_rootsOfUnity q4.1 hε (fun _ => rfl) n1 hγ
    obtain ⟨t, rfl⟩ := isConj_iff.1 n3
    have k2 := profinitePow_conj (t * s⁻¹) k1
    rw [show t * s⁻¹ * (s * C.π γ * s⁻¹) * (t * s⁻¹)⁻¹ = t * C.π γ * t⁻¹ by group] at k2
    exact ⟨γ0, hγ, isConj_iff.2 ⟨_, profinitePow_unique k2 (profinitePow_unit_symm n2)⟩⟩
end

theorem curveIso_loc : Loc_Cut p := by
  classical
  intro _ Γ J X g m ev h ε hΓ hX hm h3 hε
  let S : Finset (Place (Qb p) X.M) := Finset.univ.image fun c : Fin m => X.b (ev c)
  obtain ⟨rfl, hb, ha, ho⟩ := hX
  have hS : CurveGroupType.Lists (fun c : Fin m => X.b (ev c)) S := ⟨hb.comp ev.injective, fun V => by simp [S]⟩
  obtain ⟨B, _, _, _, _, _, _, pr, ρ, Φ, hc, hs, hG, hP⟩ := CurveGroupType.arithmeticGroupExists_holds p Γ X.M m _ S X.a hΓ hS
    ⟨fun σ => ⟨(ha σ).1, fun c => (ha σ).2 _⟩, ho⟩
  have : CompactSpace pr.ker := isCompact_iff_compactSpace.1 (isClosed_eq hc continuous_const).isCompact
  have h0 := rootsOfUnity_system_pow_unit hε h⁻¹
  obtain ⟨α, β, x, hM, -, hx⟩ := CurveGroupType.curveGroupTypeMarked_holds (Qb p) X.M pr.ker m _ S ρ _ (CurveGroupType.SurfaceGroupStructure.as_card p) hS hG h0
  obtain ⟨y, rfl⟩ : ∃ y : J → pr.ker, x = fun j : Fin m => y (ev j) :=
    ⟨fun c => x (ev.symm c), funext fun j => by simp only [Equiv.symm_apply_apply]⟩
  have hW := hP _ _ h0 hx
  exact ⟨B, _, _, ‹_›, ‹_›, ‹_›, ‹_›, pr, ⟨X.M, X.b, S, ρ, X.a.comp pr, Φ⟩, y, α, β, RingEquiv.refl _,
    ⟨isMaximalUnramifiedTower_mk ev hW (fun γ => (hG.2.2 γ).1) (fun _ => rfl) hε fun l => by
      rw [rootSystem_pow_ex_pow_ex hε, Units.inv_mul, rootsOfUnity_pow_exponent_one hε], hΓ, hc, hs, hm, h3, hM, CurveGroupType.branchCycleArgument_holds p Γ B pr X.M _ m _ _ S ρ X.a _ Φ hW⟩,
    fun s => rfl, fun e z => rfl, fun c z => Iff.rfl⟩

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
