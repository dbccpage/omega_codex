import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Gauge
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.Reduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorKernelDimension.FreeBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusDegreeThree.InverseCuspGenerator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
  AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem top_app_single {I : Type} [Fintype I] [DecidableEq I] (Θ : I → I → ℂ_[p]) (i j : I) :
    infiniteMatrixMulVec p Θ (Pi.single j 1) i = Θ i j := by
  rw [app_eq]; simp [Pi.single_apply]

theorem top_truncateLengthTwo_single {R : ℕ} (w : W0 R 2) :
    truncateLengthTwo (Pi.single (⟨w.1, w.2.trans (by norm_num)⟩ : W0 R 3) (1 : ℂ_[p])) = Pi.single w 1 := by
  funext w'
  simp only [truncateLengthTwo, Pi.single_apply, Subtype.ext_iff]

section
variable {V : Type} [Group V] [TopologicalSpace V] {R : ℕ} {b : Fin R → (⊤ : Subgroup V)}
  {μ : V → List (Fin R) → ℤ_[p]}

def topHom (hμ : IsMagnusSeries₂ p b μ) (i : Fin R) : V →* Multiplicative ℤ_[p] :=
  MonoidHom.mk' (fun v => Multiplicative.ofAdd (μ v [i])) fun u v => by
    rw [← ofAdd_add, hμ.2.2.1]
    simp [wordSeriesMul, Finset.sum_range_succ, hμ.2.1, add_comm]

theorem top_sum_cusps (hμ : IsMagnusSeries₂ p b μ) {g n : ℕ} {α β : Fin g → V} {x : Fin n → V}
    (h : rel α β x = 1) (i : Fin R) : ∑ c, μ (x c) [i] = 0 := by
  have h1 := AbsoluteGrothendieck.MagnusFoxCusps.ExistsTypeProjector.map_surface_relator (topHom p hμ i) α β x
  rw [h, map_one] at h1
  simp only [rel, mul_inv_cancel_comm, mul_inv_cancel, List.prod_ofFn, Finset.prod_const_one,
    one_mul] at h1
  have h2 := congrArg Multiplicative.toAdd h1
  rw [toAdd_prod] at h2
  exact h2.symm
end

theorem cuspSectionDerivativeProperty_of_diagonalisable (hA : TruncatedDerivationWeightOne p) (hS : SectionAtConjugateCusp p) (hC : CentralityStatement p) (hLOG : LogarithmProperties p)
    (hONE : FirstReductionStatement p) (hGN : DerivativeDiagonalisableLengthTwo p) (hEX : EX_Cut p) (hL : DerivativeLeibnizRule p) (hBAS : BasicProperties₂ p) :
    CuspSectionDerivativeProperty p := by
  classical
  intro H V _ _ _ _ _ _ ρ g m α β x e hP μ hμ
  have hB := basis_hypothesis_of_presentation_hypothesis p (AbsoluteGrothendieck.MagnusFoxCusps.ExistsTypeProjector.surface_generators_free_basis p) hP
  obtain ⟨hp, hH, hpro, hM, hAct, hMk, he, he1, heσ, -, -⟩ := id hP
  have h1 := cocycle_const_one p (ρ := ρ) hH
  have hb := hBAS H V ρ _ _ μ hμ
  have hl := hL H V ρ _ _ μ hμ
  have hex := hEX H V ρ _ _ μ hB hμ
  suffices key : ∀ f, Coc p ρ f → ∀ c, TwistActsByCharacterPower p ρ f (x c) → Tr p ρ μ ⊤ f 1 by
    intro f hf c v hat
    have hc2 := cocycle_gauge_transform p hAct v⁻¹ hf
    have h2 := key _ hc2 c (by convert twistActsByCharacterPower_gauge p v⁻¹ hat using 1; group)
    have h3 := trivialSection_gauge p hEX hL hBAS hB hμ v hc2 h2
    have h4 : gg p ρ v (gg p ρ v⁻¹ f) = f := by
      funext σ; simp only [gg, map_inv]; group
    rw [h4] at h3
    intro Θ hΘ
    obtain ⟨u, hu0, hu, -⟩ := h3 Θ hΘ
    exact ⟨u, hu0, hu, trivial⟩
  intro f hf c hat
  by_cases hc : c = Fin.last m
  · subst hc
    have hcu := cuspDifferenceLowersWeight_holds₂ p hp V g (m + 1) α β x hpro hM
    have hinj := (hC V g (m + 1) α β x hpro hM).2 e he (by rw [he1]; exact (hcu.1 _).1)
    refine hONE H V ρ _ _ μ hB hμ e he hinj (top_near_all p hH fun σ => by rw [he1, heσ]) f hf ?_
    obtain ⟨e', he', he1', H1, ho, hle, hm⟩ := hat
    refine ⟨H1, ho, hle, fun σ hσ => ?_⟩
    have h2 := hm σ hσ
    beta_reduce at h2
    rw [heσ, CuspGroups₂.padicInt_hom_ext_one p e' e he' he (by rw [he1, he1'])] at h2
    have hz : e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) ∈ Cyc (x (Fin.last m)) :=
      he1 ▸ CuspGroups₂.padicInt_hom_mem_cyc p e he _
    have hne : e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) ≠ 1 := by
      intro h
      have h3 := hinj (h.trans (map_one e).symm)
      have h4 : inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) = 0 := h3
      simp [inertiaCyclotomicCharVal] at h4
    have h5 := (hcu.2.2 _ _ (f σ) _ hne hz (by rw [h2]; exact hz)).2
    rw [← he1] at h5
    obtain ⟨a, ha⟩ := (CuspDistribution.kap_range p e he _).1 h5
    exact ⟨_, ha⟩
  have hfam : ∀ c', ∃ φ, Coc p ρ φ ∧ TwistActsByCharacterPower p ρ φ (x c') ∧ (c' = Fin.last m → φ = fun _ => 1) ∧
      (c' = c → φ = f) := by
    intro c'
    by_cases h : c' = Fin.last m
    · exact ⟨fun _ => 1, h1, ⟨e, he, by rw [he1, h], top_near_all p hH fun σ => by
        simpa [h] using heσ σ⟩, fun _ => rfl, fun h' => absurd (h'.symm.trans h) hc⟩
    by_cases h' : c' = c
    · exact ⟨f, hf, h' ▸ hat, fun h2 => absurd h2 h, fun _ => rfl⟩
    obtain ⟨φ, -, -, -, -, -, h2, h3⟩ := hS H V ρ _ x hH hpro hAct hMk c' 1
    exact ⟨φ, h2, by simpa using h3, fun h2 => absurd h2 h, fun h2 => absurd h2 h'⟩
  choose φ hφ hφat hφl hφc using hfam
  obtain ⟨Θ, hΘ⟩ := hex 3 _ _ h1 h1
  obtain ⟨Θ2, hΘ2⟩ := hex 2 _ _ h1 h1
  choose Θa hΘa using fun c' => hex 3 _ _ (hφ c') h1
  choose Θb hΘb using fun c' => hex 3 _ _ h1 (hφ c')
  choose Θc hΘc using fun c' => hex 3 _ _ (hφ c') (hφ c')
  choose ξ hξ0 hξ1 hξ using fun c' => hLOG H V ρ _ _ μ hB hμ _ _ (hφat c') _ (hΘc c')
  have ha : ∀ c' u, infiniteMatrixMulVec p (Θa c') u =
      truncMul (infiniteMatrixMulVec p (Θa c') truncOne) u + infiniteMatrixMulVec p Θ u := by
    intro c' u
    have := hl 3 _ _ _ _ _ _ (hΘa c') hΘ (hΘa c') truncOne u
    rwa [truncOne_truncMul, truncOne_truncMul] at this
  have hcc : ∀ c' u, infiniteMatrixMulVec p (Θc c') u =
      infiniteMatrixMulVec p (Θa c') u + truncMul u (infiniteMatrixMulVec p (Θb c') truncOne) := by
    intro c' u
    have := hl 3 _ _ _ _ _ _ (hΘa c') (hΘb c') (hΘc c') u truncOne
    rwa [truncMul_truncOne, truncMul_truncOne] at this
  have hbb : ∀ c', infiniteMatrixMulVec p (Θb c') truncOne = - infiniteMatrixMulVec p (Θa c') truncOne := by
    intro c'
    have h2 := hb.2.2.1 3 _ _ _ (hΘc c') 1 (top_near_all p hH fun σ => by simp)
    rw [magnusTruncation_one p hμ, hcc, truncOne_truncMul] at h2
    exact eq_neg_of_add_eq_zero_right h2
  have htr : Θ2 = fun w w' : W0 (g * 2 + m) 2 =>
      Θ ⟨w.1, w.2.trans (by norm_num)⟩ ⟨w'.1, w'.2.trans (by norm_num)⟩ := by
    funext w w'
    have := congrFun (hb.2.2.2 _ _ Θ Θ2 hΘ hΘ2
      (Pi.single (⟨w'.1, w'.2.trans (by norm_num)⟩ : W0 (g * 2 + m) 3) 1)) w
    rw [top_truncateLengthTwo_single, top_app_single] at this
    exact this.trans (top_app_single p _ _ _)
  obtain ⟨hd, hss⟩ := hGN H V ρ g m α β x e hP μ hμ Θ2 hΘ2
  rw [htr] at hd hss
  obtain ⟨u, hu0, hu⟩ := hA _ m Θ ξ (fun c' => infiniteMatrixMulVec p (Θa c') truncOne)
    (hl 3 _ _ _ _ _ _ hΘ hΘ hΘ)
    (fun i => (top_app_single p Θ _ _).symm.trans (hb.2.1 3 _ _ _ hΘ _)) hd hss
    (fun c' => ⟨hξ0 c', hb.2.1 3 _ _ _ (hΘa c') _, by
      have := hξ c'
      rw [hcc, ha, hbb, truncMul_neg] at this
      rw [← sub_eq_zero, ← sub_eq_zero.2 this]
      abel⟩)
    (by
      have h2 := hb.2.2.1 3 _ _ _ (hΘa (Fin.last m)) 1
        (top_near_all p hH fun σ => by simp [hφl _ rfl])
      rwa [magnusTruncation_one p hμ] at h2)
    (by
      have : (fun (c' : Fin m) (i : Fin (g * 2 + m)) => ξ c'.castSucc ⟨[i], by simp⟩) =
          (Pi.basisFun ℂ_[p] (Fin (g * 2 + m))) ∘ cu g := by
        funext c' i
        rw [hξ1, ← AbsoluteGrothendieck.MagnusFoxCusps.ReducedMagnusExpansion.bs_cu_eq_castSucc (α := α) (β := β) (x := x) c', hμ.2.2.2]
        simp only [wordSeriesOnePlusX, Function.comp, Pi.basisFun_apply, Pi.single_apply]
        by_cases h : i = cu g c' <;> simp [h]
      rw [this]
      exact (Pi.basisFun ℂ_[p] _).linearIndependent.comp _ (Fin.natAdd_injective _ _))
    (fun i => by
      simp only [hξ1, padicIntToComplexPadic]
      rw [← map_sum, top_sum_cusps p hμ hM.2.2.1, map_zero]) c
  intro Θ' hΘ'
  refine ⟨truncateLengthTwo u, hu0, ?_, trivial⟩
  have h3 := hΘa c
  rw [hφc c rfl] at h3
  rw [hb.2.2.2 _ _ _ _ h3 hΘ', ha]
  funext w
  have := hu ⟨w.1, w.2.trans (by norm_num)⟩ w.2
  rw [add_comm] at this
  exact this

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.Top
