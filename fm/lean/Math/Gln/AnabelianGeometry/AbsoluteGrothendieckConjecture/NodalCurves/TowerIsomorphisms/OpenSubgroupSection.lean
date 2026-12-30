import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.TowerIsomorphisms.CanonicalGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.TowerIsomorphisms.CuspGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.Existence

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F E J : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group E] [TopologicalSpace E]
  {C : Cv p F E J} {ι : F →* E} {ε : ℕ → Qb p} {pr : E →* padicAbsGaloisGroup p} {y : J → F} {h : ℤ_[p]} {g : ℕ}

theorem is_acts (hC : C.IsCurveGaloisGroup ε ι pr y h g) : ProPCurveIsomorphisms.Acts C.π (C.Φ.comp ι) := hC.2.2.2.2.2.2.2.1

theorem tower_action_comp_conj (C : Cv p F E J) {e : E} {κ : F ≃* F} (hκ : ∀ d : F, ι (κ d) = e * ι d * e⁻¹) (d : F)
    (z : CrossedProductExtension.Fx C.π) : C.Φ e (C.Φ (ι d) z) = C.Φ (ι (κ d)) (C.Φ e z) := by
  rw [hκ, ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel_right]

theorem is_rho (hC : C.IsCurveGaloisGroup ε ι pr y h g) (hi : Function.Injective ι) (hr : ι.range = pr.ker) (e : E)
    (T : AlgebraicClosure C.M ≃+* AlgebraicClosure C.M) (r : MulAut F)
    (h1 : ∀ z : C.M, T (algebraMap C.M (AlgebraicClosure C.M) z) = algebraMap C.M (AlgebraicClosure C.M) (C.a e z))
    (h2 : ∀ γ γ' : GaM C.M, (∀ z : AlgebraicClosure C.M, γ' (T z) = T (γ z)) → C.π γ' = r (C.π γ)) :
    ∃ e1 : E, pr e1 = pr e ∧ ∀ d : F, ι (r d) = e1 * ι d * e1⁻¹ := by
  obtain ⟨κ, hκ⟩ := is_kap hi hr e
  obtain ⟨Ψ, hΨ, -⟩ := is_ext (ψ := C.a e) (φ := κ) (is_acts hC) (is_acts hC) (hC.2.2.2.2.2.1.comp hi) (C.Φ e)
    (hC.2.2.2.2.2.2.2.2.1 e) (tower_action_comp_conj C hκ)
  obtain ⟨δ, hδ⟩ := as_quot Ψ T _ hΨ.1 h1
  have h3 : pr (ι (C.π δ)) = 1 := by
    rw [← MonoidHom.mem_ker, ← hr]
    exact ⟨_, rfl⟩
  refine ⟨ι (C.π δ) * e, by rw [map_mul, h3, one_mul], fun d => ?_⟩
  obtain ⟨γ, rfl⟩ := hC.2.2.2.1.2.1 d
  obtain ⟨γ', hγ'⟩ := ProPCurveIsomorphisms.ProPIsomorphismAssembly.exists_galois_conj_closureEquiv _ Ψ hΨ.1 γ
  rw [← h2 γ (δ * γ' * δ⁻¹) fun z => by
    rw [← hδ, ← hδ, ← hγ']
    simp]
  rw [map_mul C.π, map_mul C.π, map_inv C.π, hΨ.2 γ γ' hγ', map_mul ι, map_mul ι, map_inv ι, hκ]
  group

theorem exists_open_subgroup_section_curve [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [IsTopologicalGroup E] [CompactSpace E]
    (hI : In p) (hε : Eps p ε) (hC : C.IsCurveGaloisGroup ε ι pr y h g) (hi : Function.Injective ι) (hc : Continuous pr)
    (ho : IsOpen (pr.range : Set (padicAbsGaloisGroup p))) (hr : ι.range = pr.ker) {m : ℕ} (hm : 1 ≤ m) (ev : Fin m ≃ J)
    {x : Fin m → F} (hx : ∀ j : Fin m, ∃ γ : GaM C.M, IsCanonicalGeneratorAt₂ p ε (C.b (ev j)) γ ∧ IsConj (C.π γ) (x j)) :
    ∃ (G1 : Subgroup (padicAbsGaloisGroup p)) (ρ1 : G1 →* MulAut F) (a : G1 →* RingAut C.M),
      IsOpen (G1 : Set (padicAbsGaloisGroup p)) ∧ ProPCurveIsomorphisms.IsCurveW p ρ1 x g C.M (fun j : Fin m => C.b (ev j)) C.S C.π a ε ∧
      ∀ τ : G1, ∃ e : E, pr e = τ ∧ ∀ d : F, ι (ρ1 τ d) = e * ι d * e⁻¹ := by
  classical
  have hchar : CharZero (RatFunc (Qb p)) := algebraRat.charZero _
  obtain ⟨y0, hy0⟩ := Field.exists_primitive_element (RatFunc (Qb p)) C.M
  obtain ⟨U, hU, hUe⟩ := exists_open_subgroup_lifts_fix_pair hc ho C.Φ hC.2.2.2.2.2.2.1
    (algebraMap C.M _ (algebraMap (RatFunc (Qb p)) C.M RatFunc.X)) (algebraMap C.M _ y0)
  obtain ⟨γ0, ⟨O, hO⟩, -⟩ := hx ⟨0, hm⟩
  obtain ⟨G, s, hG, hGle, hs, hf, hfx, -⟩ := hI.sec C.M (AlgebraicClosure C.M) C.S
    {algebraMap C.M (AlgebraicClosure C.M) (algebraMap (RatFunc (Qb p)) C.M RatFunc.X),
      algebraMap C.M (AlgebraicClosure C.M) y0} _ O U hO.1.1 hU
  obtain ⟨a, ha⟩ := as_restr s hs.2.1
  have hπ := hC.2.2.2.1
  obtain ⟨H0, ρ1, ρ, -, hj⟩ := hI.rho C.M (AlgebraicClosure C.M) F C.π C.S G s hG hπ hs hf
  have hj0 := (algebraMap C.M (AlgebraicClosure C.M)).injective
  have hj1 := (algebraMap C.M (CrossedProductExtension.Fx C.π)).injective
  refine ⟨G, ρ1, a, hG, ⟨hC.1, hC.2.1.comp ev.injective, fun V => (hC.2.2.1 V).trans ev.surjective.exists, hπ.1,
    hπ.2.1, fun γ => (hπ.2.2 γ).trans (fixesMaxProPUnramifiedOutside_iff₂ C.S γ).symm, fun z => ?_, fun σ => ⟨fun c => hj0 ?_,
      fun c z => hf _ ((hC.2.2.1 _).2 ⟨_, rfl⟩) σ z _ (ha σ z), s σ, ha σ, hj σ⟩, hε, fun c => ?_⟩, fun τ => ?_⟩
  · obtain ⟨V, hV, h⟩ := hs.2.2 (algebraMap C.M (AlgebraicClosure C.M) z)
    exact ⟨V, hV, fun σ hσ => hj0 (by rw [← ha, h σ hσ])⟩
  · rw [← ha, hs.1]
  · obtain ⟨γ, ⟨O1, h1⟩, h2⟩ := hx c
    exact ⟨O1, γ, h1.1.1, h1.1.2, h2, h1.2⟩
  · obtain ⟨e, he, e1, e2⟩ := hUe τ (hGle τ.2)
    have e3 := hj1 ((hC.2.2.2.2.2.2.2.2.1 e _).symm.trans e1)
    have e4 := hj1 ((hC.2.2.2.2.2.2.2.2.1 e _).symm.trans e2)
    rw [← he]
    refine is_rho hC hi hr e (s τ) (ρ1 τ) (fun z => ?_) (hj τ)
    refine as_ext ((s τ).toRingHom.comp (algebraMap C.M (AlgebraicClosure C.M)))
      ((algebraMap C.M (AlgebraicClosure C.M)).comp (C.a e).toRingHom) hy0 (fun c => ?_) ?_ ?_ z
    · exact (hs.1 τ c).trans (congrArg _ (he ▸ (hC.2.2.2.2.1 e).1 c).symm)
    · exact (hfx τ _ (by simp)).trans (congrArg _ e3.symm)
    · exact (hfx τ _ (by simp)).trans (congrArg _ e4.symm)

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
