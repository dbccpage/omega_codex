import Gln.AnabelianGeometry.ReciprocityLaw.Local.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Duality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.ConverseAndClassification

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem (tp)

namespace BothWeights
variable {p : ℕ} [Fact p.Prime]

theorem exists_pairing_ne_zero {F : Type} [Group F] [TopologicalSpace F] {W : Subgroup F} {g : ℕ}
    (a b : Fin g → W) {S : Set (W → ℂ_[p])} {φ φ' : W → ℂ_[p]} (hφ : φ ∈ Submodule.span ℂ_[p] S)
    (hφ' : φ' ∈ Submodule.span ℂ_[p] S) (h : intersectionFormCp p a b φ φ' ≠ 0) :
    ∃ ψ ∈ S, ∃ ψ' ∈ S, intersectionFormCp p a b ψ ψ' ≠ 0 := by
  obtain ⟨n, c, ψ, hψ⟩ := Submodule.mem_span_set'.1 hφ
  obtain ⟨n', c', ψ', hψ'⟩ := Submodule.mem_span_set'.1 hφ'
  rw [intersectionFormCp_sum_left p a b φ φ' c (fun i => (ψ i).1) fun u => by simp [← hψ]] at h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [intersectionFormCp_sum_right p a b _ φ' c' (fun i => (ψ' i).1) fun u => by simp [← hψ']] at hi
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hi)
  exact ⟨_, (ψ i).2, _, (ψ' j).2, right_ne_zero_of_mul hj⟩

theorem chi_zpow (σ : padicInertiaSubgroup p) (k : ℤ) : AbsoluteGrothendieck.L0.chi p σ.1 ^ k = cyclotomicCharPow p σ k :=
  (map_zpow ((AbsoluteGrothendieck.GaussFieldAbelConverse.zc p).toMonoidHom.comp (Units.coeHom ℤ_[p])) (inertiaCyclotomicChar p σ) k).symm

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g : ℕ} {α β : Fin g → π.ker}

theorem hasForm_top (hp : p ≠ 2) (hB : AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.IsClosedSurfaceGroupExtension₂ p π α β) (hW : AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π)
    (h2 : AbsoluteGrothendieck.CharacterOnH2FromWeights.H2I p π (tp α) (tp β)) : HasForm p π ⊤ 0 ∧ HasForm p π ⊤ 1 := by
  obtain ⟨hΓ, hπ, hs, hg, hP⟩ := hB
  have := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  have hS : AbsoluteGrothendieck.SecondMomentDistributions.SurfSys p ⊤ g (tp α) (tp β) :=
    DeRham.Duality.surfSys p (a := α) (b := β) (c := AbsoluteGrothendieck.NodalSurfaceGroup.nl π.ker) hg
      ⟨hP.1, fun Q _ _ a b c h => by simpa only [funext_iff, Function.comp_apply] using hP.2 Q a b c h⟩
  obtain ⟨l, m, hl, hm, hlm⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.h2_dual_pair p hS
  obtain ⟨ψ, ⟨hψ, k, U, hk, hU, h⟩, ψ', ⟨hψ', k', U', hk', hU', h'⟩, hne⟩ :=
    exists_pairing_ne_zero (tp α) (tp β) (hW ⊤ isOpen_univ _ (u0_h2_isHomC p hl))
      (hW ⊤ isOpen_univ _ (u0_h2_isHomC p hm))
      (by rw [intersectionFormCp_coe, hlm, map_one]; exact one_ne_zero)
  have hsum : -(k + k') + 1 = 0 := by
    obtain ⟨O, hO, h2⟩ := h2
    have hopen : IsOpen (((U ⊓ U').map π).map Γ.subtype : Set (padicAbsGaloisGroup p)) :=
      hΓ.isOpenMap_subtype_val _ <| (MonoidHom.isOpenQuotientMap_of_isQuotientMap
        (hπ.isClosedMap.isQuotientMap hπ hs)).isOpenMap _ (hU.inter hU')
    by_contra hk
    refine hne (tate_eq_zero_of_smul_eq_cyclotomicCharPow_mul (diffQuotientLimitZero_of_ne_two hp) ((O ⊓ ((U ⊓ U').map π).map Γ.subtype).subgroupOf _)
      ((hO.inter hopen).preimage continuous_subtype_val) _ hk _ ?_)
    rintro ⟨σ, hσ⟩ ⟨hσO, _, ⟨e, he, rfl⟩, hσe⟩
    obtain rfl : (π e).1 = σ := hσe
    refine (AbsoluteGrothendieck.CharacterOnH2FromWeights.SecondHomologyWeight.wt_step p isOpen_univ hS (MulAut.conjNormal e) (fun _ => Subgroup.mem_top _) _
      (h2 e hσO hσ) ⟨_, hσ⟩ (k := k) (k' := k') hψ hψ' (fun u => ?_) fun u => ?_).trans ?_
    · rw [← chi_zpow]
      exact (h e he.1 u (MulAut.conjNormal e u.1) rfl).2
    · rw [← chi_zpow]
      exact (h' e he.2 u (MulAut.conjNormal e u.1) rfl).2
    · rw [cyclotomicCharPow, zpow_add_one]
      rfl
  have first (w : ℕ) (hw : k = w) : HasForm p π ⊤ w :=
    ⟨ψ, U, hU, fun h0 => hne (by simp [intersectionFormCp, h0]), hψ, by simpa only [hw, zpow_natCast] using h⟩
  have second (w : ℕ) (hw : k' = w) : HasForm p π ⊤ w :=
    ⟨ψ', U', hU', fun h0 => hne (by simp [intersectionFormCp, h0]), hψ',
      by simpa only [hw, zpow_natCast] using h'⟩
  obtain hk | hk := hk
  · exact ⟨first 0 hk, second 1 (by omega)⟩
  · exact ⟨second 0 (by omega), first 1 hk⟩

theorem hasForm_of_top (hπ : Continuous π) {V : Subgroup π.ker} (hV : IsOpen (V : Set π.ker)) {w : ℕ}
    (h : HasForm p π ⊤ w) : HasForm p π V w := by
  have := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  have := V.quotient_finite_of_isOpen hV
  obtain ⟨ψ, U, hU, h0, hψ, h⟩ := h
  obtain ⟨O, hO, hOV⟩ := hV
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO (hOV.ge V.one_mem)
  let i : V →* (⊤ : Subgroup π.ker) := Subgroup.inclusion le_top
  refine ⟨fun u => ψ (i u), U ⊓ N.toSubgroup, hU.inter N.isOpen, fun hz => h0 (funext fun x => ?_),
    ⟨hψ.1.comp (continuous_subtype_val.subtype_mk _), fun u v => hψ.2 (i u) (i v)⟩,
    fun e he u y hy => ⟨?_, (h e he.1 (i u) y hy).2⟩⟩
  · obtain ⟨n, hn, -, hx⟩ := V.exists_pow_mem_of_index_ne_zero V.index_ne_zero_of_finite x.1
    have hpow : ψ (x ^ n) = n • ψ x :=
      map_pow (MonoidHom.mk' (fun v => Multiplicative.ofAdd (ψ v)) hψ.2) x n
    have hzero : n • ψ x = 0 := hpow.symm.trans (congrFun hz ⟨_, hx⟩)
    simpa [hn.ne'] using hzero
  · have hcomm : (y : E) * (u.1 : E)⁻¹ ∈ N.toSubgroup := by
      simpa only [hy, mul_assoc] using
        N.toSubgroup.mul_mem he.2 (N.isNormal'.conj_mem _ (N.toSubgroup.inv_mem he.2) (u.1 : E))
    exact (V.mul_mem_cancel_right (V.inv_mem u.2)).1 ((Set.ext_iff.1 hOV (y * u.1⁻¹)).1 (hN hcomm))

end BothWeights

open BothWeights in
theorem weightsOfCurves (p : ℕ) [Fact p.Prime] : WeightsOfCurves p := by
  intro hp Γ E _ _ _ _ _ _ π g α β hB h
  obtain ⟨hΓ, hπ, hs, hg, hP⟩ := id hB
  obtain ⟨hW, h2⟩ : AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π ∧ AbsoluteGrothendieck.CharacterOnH2FromWeights.H2I p π (tp α) (tp β) := by
    obtain h | ⟨k, G, h⟩ := h
    · obtain ⟨-, h2, -, hcof⟩ := AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.converse_weight_condition p hp Γ E π g hΓ hπ hs hg h
      refine ⟨AbsoluteGrothendieck.ProfiniteNodalTheorem.levelChainCofinal_holds₅ p Γ E π hπ fun N hN => ?_, ⊤, isOpen_univ, fun e _ _ => h2 α β hP e⟩
      obtain ⟨U, hle, hU, EU, Γ₁, E₁, _, _, _, _, _, _, π₁, Q, q, hQ, hW, -⟩ := hcof N hN
      exact ⟨U, hle, hU, EU, Γ₁, E₁, _, _, ‹_›, ‹_›, ‹_›, ‹_›, π₁, Q, q, hQ, hW⟩
    · obtain ⟨⟨-, hW, h2, -⟩, -⟩ := AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.closedNodalConverse_holds p hp Γ E π g α β k G hB h
      exact ⟨hW, h2⟩
  exact ⟨hW, fun V hV => (hasForm_top hp hB hW h2).imp (hasForm_of_top hπ hV) (hasForm_of_top hπ hV)⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local
