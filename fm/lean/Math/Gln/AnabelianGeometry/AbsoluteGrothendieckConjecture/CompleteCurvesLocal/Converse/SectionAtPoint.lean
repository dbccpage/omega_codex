import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.UnramifiedSurfaceGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJets.MetabelianJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.Main

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Cv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.L0 (Qb HasHodgeTateHomology)
open AbsoluteGrothendieck.L1 (IsCurve1)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
  [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem isCurve1_of_section {G : Subgroup (padicAbsGaloisGroup p)} {ρ1 : G →* MulAut F} {s : G →* RingAut (AlgebraicClosure M)}
    {π : GaM M →* F} {S : Finset (Place (Qb p) M)} {ε : ℕ → Qb p} {n : ℕ} {b : Fin n → Place (Qb p) M}
    {O : Fin n → ValuationSubring (AlgebraicClosure M)} {γ : Fin n → GaM M} (hπ : Grp p S π) (hε : Eps p ε)
    (hb : Function.Injective b) (hS : ∀ V : Place (Qb p) M, V ∈ S ↔ ∃ c : Fin n, b c = V)
    (hγ : ∀ c, NuO p ε (b c) (O c) (γ c)) (hs : Sec p M s) (hf : ∀ W ∈ S, Fx p s W) (hj : IsConjugationAction₂ p s π ρ1) :
    IsCurve1 p ρ1 (fun c => π (γ c)) (FunctionFieldAdelesRiemannRoch.gen (Qb p) M) := by
  obtain ⟨a, hsa⟩ := as_restr s hs.2.1
  have hi := (algebraMap M (AlgebraicClosure M)).injective
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, b, S, π, a, ε, rfl, hb, hS,
    hπ.1, hπ.2.1, fun δ => (hπ.2.2 δ).trans (fixesMaxProPUnramifiedOutside_iff₂ S δ).symm, fun z => ?_,
    fun σ => ⟨fun c => hi (by rw [← hsa, hs.1]), fun c z => hf (b c) ((hS _).2 ⟨c, rfl⟩) σ z _ (hsa σ z), s σ,
      hsa σ, hj σ⟩, hε, fun c => ⟨O c, γ c, (hγ c).1.1, (hγ c).1.2, IsConj.refl _, (hγ c).2⟩⟩
  obtain ⟨U, hU, h⟩ := hs.2.2 (algebraMap M (AlgebraicClosure M) z)
  exact ⟨U, hU, fun σ hσ => hi (by rw [← hsa, h σ hσ])⟩

theorem weights_zero_one_of_surjective {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {H0 : Subgroup (padicInertiaSubgroup p)}
    {ρ : H0 →* MulAut F} {ρ' : H0 →* MulAut E} (q : E →* F) (hq : Continuous q) (hs : Function.Surjective q)
    (he : ∀ σ z, q (ρ' σ z) = ρ σ (q z)) (h : OnlyWeightsZeroOne p ρ') : OnlyWeightsZeroOne p ρ := by
  intro V H k φ hV hH hle h0 hφ
  let j : V.comap q → V := fun v => ⟨q v, v.2⟩
  have hj : Continuous j := (hq.comp continuous_subtype_val).subtype_mk _
  refine h (V.comap q) H k (fun v => φ (j v)) (hV.preimage hq) hH hle (fun h1 => h0 (funext fun v => ?_))
    ⟨⟨hφ.1.1.comp hj, fun u v => ?_⟩, fun σ hσ u hu => ?_⟩
  · obtain ⟨z, hz⟩ := hs v
    have hz' : z ∈ V.comap q := show q z ∈ V from hz ▸ v.2
    have := congrFun h1 ⟨z, hz'⟩
    rwa [show j ⟨z, hz'⟩ = v from Subtype.ext hz] at this
  · rw [← hφ.1.2]
    exact congrArg φ (Subtype.ext (map_mul q _ _))
  · rw [← hφ.2 σ hσ (j u) (by rw [← he]; exact hu)]
    exact congrArg φ (Subtype.ext (he σ u))

theorem exists_section_at_point (hp : p ≠ 2) (π : GaM M →* F) (hπ : Grp p (∅ : Finset (Place (Qb p) M)) π)
    (hg : 1 ≤ FunctionFieldAdelesRiemannRoch.gen (Qb p) M) (B : Finset (AlgebraicClosure M)) (G2 : Subgroup (padicAbsGaloisGroup p))
    (hG2 : IsOpen (G2 : Set (padicAbsGaloisGroup p))) :
    ∃ (G3 : Subgroup (padicAbsGaloisGroup p)) (s : G3 →* RingAut (AlgebraicClosure M)) (H3 : Subgroup (padicInertiaSubgroup p))
      (ρ3 : G3 →* MulAut F) (ρ : H3 →* MulAut F), G3 ≤ G2 ∧ Act p ρ3 ρ ∧ Sec p M s ∧
      (∀ σ : G3, ∀ z ∈ B, s σ z = z) ∧ IsConjugationAction₂ p s π ρ3 ∧ UniformWeights.HasHodgeTateMetabelianJets p ρ ∧ OnlyWeightsZeroOne p ρ ∧
      ∃ S : Finset F, (Subgroup.closure (S : Set F)).topologicalClosure = ⊤ := by
  classical
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have := FunctionFieldAdelesRiemannRoch.infinite_places (k := Qb p) (F := M)
  obtain ⟨V⟩ : Nonempty (Place (Qb p) M) := inferInstance
  obtain ⟨⟨ε, hε⟩, ⟨E, _, _, _, _, _, _, π', hπ'⟩, h3⟩ := curveGroupExists_holds p (Qb p) M (AlgebraicClosure M) {V}
  obtain ⟨hP, h4⟩ := h3 E π' hπ'
  obtain ⟨O, hO⟩ := (inertia_image_finite_pGroup_holds p (Qb p) M (AlgebraicClosure M) ε V hε).1
  obtain ⟨γ, hγ⟩ := h4 ε hε V O hO
  obtain ⟨G, s, hG, hle, hs, hf, hB, hsO⟩ := w86_Sec p M (AlgebraicClosure M) {V} B V O G2 hO hG2
  obtain ⟨H0, ρ1, ρ, ha, hj⟩ := w86_Rho p M (AlgebraicClosure M) F π ∅ G s hG hπ hs (by simp)
  obtain ⟨H0', ρ1', ρ', ha', hj'⟩ := w86_Rho p M (AlgebraicClosure M) E π' {V} G s hG hπ' hs hf
  obtain rfl : H0' = H0 := Subgroup.ext fun τ => (ha'.2.2.1 τ).trans (ha.2.2.1 τ).symm
  have hX := isCurve1_of_section (b := fun _ : Fin 1 => V) (O := fun _ => O) (γ := fun _ => γ) hπ' hε
    (fun c c' _ => Subsingleton.elim _ _) (fun W => by simp [eq_comm]) (fun _ => hγ) hs hf hj'
  obtain ⟨α, β, y, -, hc0, hM, -, -, hW, -⟩ := localTheoremConverse_holds₄ p hp G H0' E ρ1' ρ' _ 1 _ 0 (by omega) ha' hX
  obtain ⟨a, hsa⟩ := as_restr s hs.2.1
  have hi := (algebraMap M (AlgebraicClosure M)).injective
  have hcj : ∀ (σ : G) (δ : GaM M), ∃ δ' : GaM M, ∀ z, δ' (s σ z) = s σ (δ z) := fun σ δ =>
    as_conj (M := M) (s σ) (fun z => ⟨(a σ).symm z, by rw [hsa]; simp⟩) δ
  have hA : MagnusFoxCusps.AtCusp p ρ' (y 0) := by
    rw [hc0]
    obtain ⟨e, he1, he2⟩ := (curveGroup_hypotheses_hold p).zp E (π' γ) hP
    refine ⟨e, he1, he2, fun τ => ?_⟩
    let σ : G := ⟨((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (ha.2.2.1 τ).1 τ.2⟩
    obtain ⟨γ', hγ'⟩ := hcj σ γ
    obtain ⟨t, ht, ht1⟩ := surfaceGroup_marking_holds p M (AlgebraicClosure M) E π' ε V O γ γ' σ (a σ) (s σ) e hP hπ'.1 hε
      hγ (fun c => hi (by rw [← hsa, hs.1])) (fun z => hf V (by simp) σ z _ (hsa σ z)) (hsa σ) hγ' he1 he2
    rw [ht1 (hsO σ), one_mul, inv_one, mul_one] at ht
    rw [← ha'.2.2.2 τ σ rfl, ← hj' σ _ _ hγ', ht]
    rfl
  obtain ⟨q, hq, hqπ⟩ := as_lift π' π hπ'.1 hπ'.2.1 hπ.1 fun δ h => (hπ.2.2 δ).2 fun N k1 k2 k3 k4 =>
    (hπ'.2.2 δ).1 h N k1 k2 k3 fun W O' δ' _ h5 => k4 W O' δ' (by simp) h5
  have hqs : Function.Surjective q := fun y => by
    obtain ⟨δ, rfl⟩ := hπ.2.1 y
    exact ⟨π' δ, hqπ δ⟩
  have hqe : ∀ (τ : H0') (w : E), q (ρ' τ w) = ρ τ (q w) := by
    intro τ w
    let σ : G := ⟨((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (ha.2.2.1 τ).1 τ.2⟩
    obtain ⟨δ, rfl⟩ := hπ'.2.1 w
    obtain ⟨δ', hδ'⟩ := hcj σ δ
    rw [← ha'.2.2.2 τ σ rfl, ← ha.2.2.2 τ σ rfl, ← hj' σ δ δ' hδ', hqπ, hqπ]
    exact hj σ _ _ hδ'
  refine ⟨G, s, H0', ρ1, ρ, hle, ha, hs, hB, hj, UniformWeights.Jet.metabelianJets_quotient p H0' E ρ' F ρ q hM.1.2.1 hM.1.2.2.2.2.1 hq hqs hqe
    (SenOperatorOnFunctions.Top.inertiaFrobeniusOutsideFiniteSet_holds p H0' E ρ' _ 1 α β y hM hW 0 hA), weights_zero_one_of_surjective q hq hqs hqe hW, ?_⟩
  obtain ⟨S, hS⟩ := as_fg E hP (freeP_of_markSys hM.2.1)
  refine ⟨S.image q, eq_top_iff.2 fun z _ => ?_⟩
  obtain ⟨z, rfl⟩ := hqs z
  have h1 : (Subgroup.closure (S : Set E)).topologicalClosure ≤
      (Subgroup.closure ((S.image q : Finset F) : Set F)).topologicalClosure.comap q :=
    Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun w hw =>
      Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_image_of_mem q hw))))
      ((Subgroup.isClosed_topologicalClosure _).preimage hq)
  exact h1 (hS ▸ Subgroup.mem_top z)

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.Cv
