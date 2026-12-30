import Gln.AutomorphicForms.GeneralLinear.Proofs.PoincareParseval.OpenSubgroupCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareParseval_b1
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

open GeneralLinearForms.Proofs₂.LocalWhittakerTest GeneralLinearForms.Proofs₂.RamifiedCosetRepresentatives

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.SimpleSupercuspidalTypeExists → PoincareParseval.St_cof → PoincareParseval.St_b1 := by
  intro B Y hc k _ _ _ m D W ⟨n01, n02, n12, hL, hU, hξ⟩ hW hN h1
  have C := B.cmp k m
  have M := B.mat (Ad k) m
  obtain ⟨J₀, χ₀, l0, c0, e0⟩ : ∃ (J₀ : Subgroup (GL (Fin m) (D.u₀.adicCompletion k))) (χ₀ : GL (Fin m) (D.u₀.adicCompletion k) → ℂ), Lo D.u₀ J₀ χ₀ ∧ IsCompact (J₀ : Set (GL (Fin m) (D.u₀.adicCompletion k))) ∧ (2 ≤ m → ∀ u x, InJ D.u₀ D.δ u x → x ∈ J₀ ∧ χ₀ x = ConverseTheoremPreliminaries.chi D.u₀ D.δ D.ϖ u x) := by
    by_cases hm : 2 ≤ m
    · obtain ⟨J, χ, g, T⟩ := Y k m _ _ _ hm hL hU
      exact ⟨J, χ, ⟨fun x hx => (T.mul x hx).2.2, chi_one T, T.top.2.mem_nhds ⟨J.one_mem, chi_one T⟩, T.uni⟩, T.top.1, fun _ u x hx => ⟨(T.mem x).2 ⟨u, hx⟩, T.val u x hx⟩⟩
    · refine ⟨_, _, openSubgroup_integral_aux B _, ?_, fun h => (hm h).elim⟩
      refine (((B.om k m).cpt ‖(1 : EE k)‖).image (C.cont.2.2 D.u₀)).of_isClosed_subset ?_ fun x hx => ⟨finitePlaceEmbedding _ x, om1 B (C.jF _ _).1 fun v => ?_, (C.jF _ _).2.1⟩
      · exact Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_of_mem_nhds _ (maximalCompact_nh B _))
      · by_cases e : v = D.u₀
        · subst e; rwa [(C.jF _ _).2.1]
        · rw [(C.jF _ _).2.2 v e]; exact one_mem _
  have hξ' : IwahoriForms.IsUnitaryCharactersOfLevel D.u₁ D.t D.ξ⁻¹ := ⟨hξ.1, hξ.2.1, fun a x h => by simp [hξ.2.2.1 a x h], fun a x h => by simp [hξ.2.2.2 a x h]⟩
  have l1 := openSubgroup_character_aux (m := m) B hξ'
  have cp := cpG B n01 l0 l1
  set χ : G k m → ℂ := fun x => χ₀ (gv D.u₀ x) * ((∏ a : Fin m, D.ξ⁻¹ a (GeneralLinearForms.Proofs₂.RamifiedCosetRepresentatives.dd (gv D.u₁ x) a) : ℂˣ) : ℂ) with hχ
  set J := OpenLevelSubgroup J₀ (DeepIwahoriSubgroup (B.bas k) (B.cmp k m) D.u₁ D.t hξ'.2.1) with hJ
  set a := loc (UpperUnipotentSubgroup₂ M) J ψf χ with ha
  have ca : Continuous a := by
    refine continuous_iff_continuousAt.2 fun g => ?_
    have : ∀ᶠ h in 𝓝 g, a h = a g := by
      have t : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
        have := (continuous_const_mul g⁻¹).tendsto g
        rwa [inv_mul_cancel] at this
      filter_upwards [t.eventually (nhG B l0 l1)] with h hh
      have := loc_right cp hh.1 g
      rwa [mul_inv_cancel_left, show χ (g⁻¹ * h) = 1 from hh.2, one_mul] at this
    exact tendsto_const_nhds.congr' (this.mono fun _ h => h.symm)
  obtain ⟨-, -, -, c, hc1, hc2⟩ := hc (EE k) m
  obtain ⟨i, hi⟩ := (hc2 {1} isCompact_singleton).exists
  obtain ⟨k1, k2, -, Ω, hΩ, k3⟩ := hc1 i
  obtain ⟨K, hK, hK'⟩ := exists_isCompact_of_components_mem B c0 hΩ
  have rt : ∀ v (x : GL (Fin m) (v.adicCompletion k)) g, finitePlaceEmbedding v x ∈ J → W (jE (glInfiniteComponent (g * finitePlaceEmbedding v x))) * (c i (glInfiniteComponent (g * finitePlaceEmbedding v x)) : ℂ) * a (g * finitePlaceEmbedding v x) =
      χ (finitePlaceEmbedding v x) * (W (jE (glInfiniteComponent g)) * (c i (glInfiniteComponent g) : ℂ) * a g) := fun v x g hx => by
    rw [map_mul, (C.jF _ _).1, mul_one, ha, loc_right cp hx]; ring
  have mem : ∀ v (x : GL (Fin m) (v.adicCompletion k)), v ≠ D.u₀ → x ∈ KO v m → ∀ w ≠ D.u₀, gv w (finitePlaceEmbedding v x) ∈ KO w m := fun v x _ hx w _ => by
    by_cases e : w = v
    · subst e; rwa [(C.jF _ _).2.1]
    · rw [(C.jF _ _).2.2 w e]; exact one_mem _
  refine ⟨fun g => W (jE (glInfiniteComponent g)) * (c i (glInfiniteComponent g) : ℂ) * a g, ⟨((hW.comp (C.cont.2.1.comp C.cont.1)).mul (continuous_ofReal.comp (k1.comp C.cont.1))).mul ca,
    fun y g hy => ?_, ⟨K, hK, fun g hg => ?_⟩, fun hm u x g hx => ?_, fun x hx d hd h y => ?_, fun g hg => ?_, fun κ hκ g => ?_⟩, ?_⟩
  · have hy' : Uni (glInfiniteComponent y) := uni_map M (B.mat _ m) _ hy
    have e : psi (sup 0 y) = psi (infiniteInclusion (pinf (sup 0 y))) * ψf y := by rw [ψf, ← (B.psi k).1, add_sub_cancel]
    show W (jE (glInfiniteComponent (y * g))) * (c i (glInfiniteComponent (y * g)) : ℂ) * a (y * g) = _ * (W _ * _ * a g)
    rw [map_mul, map_mul, hN _ _ (Uni_jE_and_sup_jE_eq_einf B hy').1, k2 _ _ hy', ha, loc_left cp hy, (Uni_jE_and_sup_jE_eq_einf B hy').2, map_one, one_mul, one_mul, e, ← sup_map M pinf]
    simp only [glInfiniteComponent]; ring
  · obtain ⟨y, j, hy, hj, rfl⟩ := loc_ne (right_ne_zero_of_mul hg)
    obtain ⟨z, hz, hz'⟩ := k3 _ (right_ne_zero_of_mul (left_ne_zero_of_mul hg))
    rw [hJ, mem_openLevelSubgroup_iff] at hj
    have hu : Uni (z * glInfiniteComponent y) := (UpperUnipotentSubgroup₂ (B.mat _ m)).mul_mem hz (uni_map M (B.mat _ m) _ hy)
    refine ⟨jE (z * glInfiniteComponent y) * y⁻¹, (UpperUnipotentSubgroup₂ M).mul_mem (Uni_jE_and_sup_jE_eq_einf B hu).1 (inv_mem hy), hK' _ ?_ ?_ fun v hv => ?_⟩
    · simpa [(C.jE _).1, mul_assoc] using hz'
    · simpa [(C.jE _).2, mul_assoc] using hj.1
    · simpa [(C.jE _).2, mul_assoc] using hj.2.2 v hv
  · refine (rt _ x g ((mem_openLevelSubgroup_iff _ _ _).2 ⟨?_, ?_, fun v hv => ?_⟩)).trans ?_
    · rw [(C.jF _ _).2.1]; exact (e0 hm u x hx).1
    · rw [(C.jF _ _).2.2 _ n01.symm]; exact one_mem _
    · rw [(C.jF _ _).2.2 _ hv]; exact one_mem _
    · congr 1
      simp only [hχ]
      rw [(C.jF _ _).2.1, (C.jF _ _).2.2 _ n01.symm, (e0 hm u x hx).2, l1.one, mul_one]
  · refine (rt _ x y ((mem_openLevelSubgroup_iff _ _ _).2 ⟨?_, ?_, mem _ x n01.symm hx⟩)).trans ?_
    · rw [(C.jF _ _).2.2 _ n01]; exact one_mem _
    · rw [(C.jF _ _).2.1]; exact ⟨hx, h⟩
    · congr 1
      simp only [hχ]
      rw [(C.jF _ _).2.1, (C.jF _ _).2.2 _ n01, l0.one, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun a _ => congrArg _ (Units.ext ?_)
      rw [diagonalEntryUnit_val (B.bas k) C (mem_IwS_of_mem_ItS hξ.2.1 ⟨hx, h⟩), hd]
  · obtain ⟨y, j, hy, hj, rfl⟩ := loc_ne (right_ne_zero_of_mul hg)
    rw [hJ, mem_openLevelSubgroup_iff] at hj
    exact ⟨(gv _ y)⁻¹, (UpperUnipotentSubgroup₂ (B.mat _ m)).inv_mem (uni_map M (B.mat _ m) _ hy), by simpa using hj.2.2 _ n02.symm⟩
  · refine (rt _ κ g ((mem_openLevelSubgroup_iff _ _ _).2 ⟨?_, ?_, mem _ κ n02.symm hκ⟩)).trans ?_
    · rw [(C.jF _ _).2.2 _ n02]; exact one_mem _
    · rw [(C.jF _ _).2.2 _ n12]; exact one_mem _
    · simp only [hχ]
      rw [(C.jF _ _).2.2 _ n02, (C.jF _ _).2.2 _ n12, l0.one, l1.one, one_mul, one_mul]
  · have := loc_val cp (one_mem _) (one_mem _)
    rw [mul_one] at this
    show W (jE (glInfiniteComponent 1)) * (c i (glInfiniteComponent 1) : ℂ) * a 1 ≠ 0
    rw [map_one, map_one, hi 1 rfl, ha, this, ψf, sup_one M]
    simp only [hχ]
    rw [MonoidHom.map_one, MonoidHom.map_one, l0.one, l1.one]
    simpa [psi_zero B.psi] using h1

end GeneralLinearForms.Proofs₂.PoincareParseval_b1
