import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.SectionAtPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.IntermediateStatements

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

theorem weights_zero_one_of_inner {G1 G : Subgroup (padicAbsGaloisGroup p)} {H0 H3 : Subgroup (padicInertiaSubgroup p)} {ρ1 : G1 →* MulAut F}
    {ρ : H0 →* MulAut F} {ρ3 : G →* MulAut F} {ρ' : H3 →* MulAut F} (ha : Act p ρ1 ρ) (ha' : Act p ρ3 ρ')
    (hG1 : G ≤ G1) (hinn : ∀ σ : G, ∃ u : F, ∀ w : F, ρ3 σ w = u * ρ1 (Subgroup.inclusion hG1 σ) w * u⁻¹)
    (h : OnlyWeightsZeroOne p ρ') : OnlyWeightsZeroOne p ρ := by
  intro V H1 k φ hV hH1 hle h0 hφ
  obtain ⟨H, hHo, hH⟩ := w86_Inn G F (ρ1.comp (Subgroup.inclusion hG1)) ρ3 V
    (ha.2.1.comp (((continuous_inclusion (show (G : Set (padicAbsGaloisGroup p)) ⊆ G1 from hG1)).comp continuous_fst).prodMk
      continuous_snd)) ha'.2.1 hinn hV
  have hHo' : IsOpen ((H.map G.subtype : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) :=
    ha'.1.isOpenMap_subtype_val _ hHo
  refine h V (H1 ⊓ (H.map G.subtype).comap (padicInertiaSubgroup p).subtype) k φ hV
    (hH1.inter (hHo'.preimage continuous_subtype_val)) ?_ h0 ⟨hφ.1, ?_⟩
  · rintro τ ⟨-, σ, -, e⟩
    exact (ha'.2.2.1 τ).2 (by rw [show (τ : padicAbsGaloisGroup p) = σ from e.symm]; exact σ.2)
  · rintro τ ⟨h1, σ, hσ, e⟩ u hu
    obtain ⟨v, hv, hw⟩ := hH σ hσ
    have e1 : ρ' τ u = v * ρ ⟨τ, hle h1⟩ u * v⁻¹ := by
      rw [← ha'.2.2.2 τ σ e, hw, ← ha.2.2.2 ⟨τ, hle h1⟩ (Subgroup.inclusion hG1 σ) e]
      rfl
    have hm : ρ ⟨τ, hle h1⟩ u ∈ V := by
      have := V.mul_mem (V.mul_mem (V.inv_mem hv) hu) hv
      rwa [e1, show v⁻¹ * (v * ρ ⟨τ, hle h1⟩ u * v⁻¹) * v = ρ ⟨τ, hle h1⟩ u by group] at this
    rw [← hφ.2 ⟨τ, hle h1⟩ h1 u hm]
    have e2 : (⟨ρ' τ u, hu⟩ : V) * ⟨v, hv⟩ = ⟨v, hv⟩ * ⟨_, hm⟩ := Subtype.ext (by
      show ρ' τ u * v = v * ρ ⟨τ, hle h1⟩ u
      rw [e1]; group)
    have e3 := congrArg φ e2
    rw [hφ.1.2, hφ.1.2] at e3
    linear_combination e3

theorem proP_and_exists_surfSys (hp : p ≠ 2) (π : GaM M →* F) (hπ : Grp p (∅ : Finset (Place (Qb p) M)) π)
    (hg : 2 ≤ FunctionFieldAdelesRiemannRoch.gen (Qb p) M) : ProP p F ∧
    ∃ a b : Fin (FunctionFieldAdelesRiemannRoch.gen (Qb p) M) → (⊤ : Subgroup F), SurfSys p ⊤ (FunctionFieldAdelesRiemannRoch.gen (Qb p) M) a b := by
  obtain ⟨ε, hε⟩ := (curveGroupExists_holds p (Qb p) M (AlgebraicClosure M) ∅).1
  obtain ⟨hP, α, β, x, -, h', -⟩ := curveGroupMarkedType_holds p hp M (AlgebraicClosure M) F π ∅ ε 0 Fin.elim0 (nil F) hπ hε
    ⟨fun c => c.elim0, fun V => by simp, fun c => c.elim0⟩
  exact ⟨hP, _, _, surfSys_of_pre h' hg⟩

variable (p) in
theorem localTheoremConverse_of_H2 (hH : H2_Cut p) : LocalTheoremConverse p := by
  classical
  intro hp G1 H0 F _ _ _ _ _ _ ρ1 ρ g hg ha hX
  have hG := as_g1 (homologyHodgeTateWeightsLeOne_holds p hp G1 H0 F ρ1 ρ g 0 _ ha hX)
  obtain ⟨k1, k2, -⟩ := as_marked (ext_of_act_of_isCurve1 (curveGroup_hypotheses_hold p) (w86_B p) ha hX)
  have hH2 := fun a b h => hH hp G1 F ρ1 g a b h hX
  obtain ⟨M, _, _, _, _, _, b, S, π, a, ε, rfl, -, hS, hc, hsu, hk, hcont, hσ, hε, -⟩ := hX
  obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun V hV => by
    obtain ⟨c, -⟩ := (hS V).1 hV
    exact c.elim0
  have hπ : Grp p ∅ π := ⟨hc, hsu, fun γ => (hk γ).trans (fixesMaxProPUnramifiedOutside_iff₂ ∅ γ)⟩
  obtain ⟨hP, a0, b0, hab⟩ := proP_and_exists_surfSys hp π hπ hg
  have hchar : CharZero (RatFunc (Qb p)) := algebraRat.charZero _
  obtain ⟨y0, hy0⟩ := Field.exists_primitive_element (RatFunc (Qb p)) M
  obtain ⟨Ux, hUx, hx⟩ := hcont (algebraMap (RatFunc (Qb p)) M RatFunc.X)
  obtain ⟨Uy, hUy, hy'⟩ := hcont y0
  obtain ⟨G, s, H3, ρ3, ρ', hGle, ha', hs, hfx, hj, hM, hW, hfg⟩ := exists_section_at_point hp π hπ (by omega)
    {algebraMap M (AlgebraicClosure M) (algebraMap (RatFunc (Qb p)) M RatFunc.X), algebraMap M (AlgebraicClosure M) y0}
    (G1 ⊓ Ux ⊓ Uy) ((ha.1.inter hUx).inter hUy)
  have hle : G ≤ G1 := fun σ h => (hGle h).1.1
  have hsa : ∀ (σ : G) (z : M), s σ (algebraMap M (AlgebraicClosure M) z) =
      algebraMap M (AlgebraicClosure M) (a (Subgroup.inclusion hle σ) z) := by
    intro σ z
    refine as_ext ((s σ).toRingHom.comp (algebraMap M (AlgebraicClosure M)))
      ((algebraMap M (AlgebraicClosure M)).comp (a (Subgroup.inclusion hle σ)).toRingHom) hy0 (fun c => ?_) ?_ ?_ z
    · exact (hs.1 σ c).trans (congrArg _ ((hσ (Subgroup.inclusion hle σ)).1 c).symm)
    · exact (hfx σ _ (by simp)).trans (congrArg _ (hx (Subgroup.inclusion hle σ) (hGle σ.2).1.2).symm)
    · exact (hfx σ _ (by simp)).trans (congrArg _ (hy' (Subgroup.inclusion hle σ) (hGle σ.2).2).symm)
  have hinn : ∀ τ : G, ∃ u : F, ∀ w : F, ρ3 τ w = u * ρ1 (Subgroup.inclusion hle τ) w * u⁻¹ := by
    intro τ
    obtain ⟨T, hT1, hT2⟩ := (hσ (Subgroup.inclusion hle τ)).2.2
    obtain ⟨δ, hδ⟩ := as_quot T (s τ) _ hT1 (hsa τ)
    refine ⟨π δ, fun w => ?_⟩
    obtain ⟨γ, rfl⟩ := hsu w
    obtain ⟨γ', hγ'⟩ := as_conj (M := M) T (fun z => ⟨(a (Subgroup.inclusion hle τ)).symm z, by rw [hT1]; simp⟩) γ
    rw [← hT2 γ γ' hγ', ← map_inv, ← map_mul, ← map_mul]
    refine (hj τ γ _ fun z => ?_).symm
    rw [← hδ, ← hδ, ← hγ']
    simp
  refine ⟨⟨hp, k1, hP, ⟨_, a0, b0, hab⟩, k2, hG⟩, weights_zero_one_of_inner ha ha' hle hinn hW, (curveGroup_hypotheses_hold p).lang G1 H0 F ρ1 ρ ha hfg hG,
    ⟨G, H3, ρ3, ρ', hle, ha', fun τ τ1 e => ?_, hM⟩, ⟨a0, b0, hab⟩, hH2⟩
  obtain rfl : τ1 = Subgroup.inclusion hle τ := Subtype.ext e.symm
  exact hinn τ

variable (p) in
theorem existsCompleteCurveInstance_of_H2 (hH : H2_Cut p) : ExistsCompleteCurveInstance p := by
  intro hp g hg
  obtain ⟨M, _, _, _, _, _, rfl⟩ := FunctionFieldAdelesRiemannRoch.instEx (k := Qb p) g
  obtain ⟨⟨ε, hε⟩, ⟨F, _, _, _, _, _, _, π, hπ⟩, -⟩ := curveGroupExists_holds p (Qb p) M (AlgebraicClosure M) ∅
  obtain ⟨G, s, H3, ρ3, ρ, -, ha, hs, -, hj, hM, -, -⟩ := exists_section_at_point hp π hπ (by omega) ∅ ⊤ isOpen_univ
  have hX := isCurve1_of_section (b := Fin.elim0) (O := Fin.elim0) (γ := Fin.elim0) hπ hε (fun c => c.elim0)
    (fun V => by simp) (fun c => c.elim0) hs (by simp) hj
  rw [Subsingleton.elim (fun c : Fin 0 => π (Fin.elim0 c)) (nil F)] at hX
  obtain ⟨h1, h2, -, -, ⟨a, b, h3⟩, h4⟩ := localTheoremConverse_of_H2 p hH hp G H3 F ρ3 ρ _ hg ha hX
  exact ⟨G, H3, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ρ3, ρ,
    a, b, h1, h3, ha, h4 a b h3, h2, hM, hX⟩

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.Cv
