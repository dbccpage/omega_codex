import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.NoPole.TorsionPointDivisibility
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.NoPole.TranslateDivisibility
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.DominationStatements

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.NoPoleWeightFiltration
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule MvPowerSeries
open AbsoluteGrothendieck.T0 (zA PS LeafSeriesFractionField WeightedEulerOperator EulerDerivationFractionField ik sK onL HolomorphicFunctions)
open AbsoluteGrothendieck.LeafAlmostInvariantDescent (CharacterSumFunctions)
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] {R : ℕ}

def shiftedConnectionProduct (T : Fin R → Fin R → PS 1 CC) (la : PS 1 CC) (η : Fin R → PS 1 CC) : ℕ → Fin R → PS 1 CC
  | 0 => fun i => X 0 * η i
  | j + 1 => fun i => WeightedEulerOperator ![1, 0] (shiftedConnectionProduct T la η j i) + ∑ l, T i l * shiftedConnectionProduct T la η j l + la * shiftedConnectionProduct T la η j i -
      ((j : PS 1 CC) + 1) * shiftedConnectionProduct T la η j i

theorem ik_V_eq_sK_pow_mul {T : Fin R → Fin R → PS 1 CC} {la : PS 1 CC} {η : Fin R → PS 1 CC} {zz : ℕ → Fin R → LeafSeriesFractionField 1 CC}
    (h0 : ∀ i, zz 0 i = ik (X 0 * η i))
    (h1 : ∀ j i, sK 1 CC * zz (j + 1) i = EulerDerivationFractionField ![1, 0] (zz j i) + ∑ l, ik (T i l) * zz j l + ik la * zz j i - zz j i)
    (j : ℕ) : ∀ i, ik (shiftedConnectionProduct T la η j i) = sK 1 CC ^ j * zz j i := by
  induction j with
  | zero => intro i; rw [h0, pow_zero, one_mul, shiftedConnectionProduct]
  | succ j ih =>
    intro i
    rw [shiftedConnectionProduct, pow_succ, mul_assoc, h1]
    simp only [map_sub, map_add, map_sum, map_mul, map_natCast, map_one, ← fractionEuler_toFraction, ih]
    rw [fractionEuler_mul, derivation_pow_of_map_self (fractionEuler_mul _) (fractionEuler_sK _ rfl), mul_sub, mul_add, mul_add, Finset.mul_sum,
      Finset.sum_congr rfl fun l _ => mul_left_comm (ik (T i l)) _ _]
    ring

theorem no_pole_implication_holds (p : ℕ) [Fact p.Prime] : Pole_Of p := by
  intro hG h R n act N U T δ ρ lam H CC _ _ _ _ _ io β r hT hr hD r0 l0 zz hS j i i'
  obtain ⟨hio, -, hT⟩ := hT
  have hpos : ∀ i, 0 < r i := fun i => (hr i).1
  obtain ⟨Ξ, S⟩ := Set_exists (β := β) hio (fun i => (hT i).2.1) hpos
  have hn := Set_nn S
  have hβ := Set_add S
  let A := characterSumSubring (A' := Set.univ) r hn hβ trivial fun _ _ _ _ => trivial
  have hA : ∀ {f}, f ∈ A → f ∈ HolomorphicFunctions β r := fun hf => holomorphic_of_mem_characterSumFunctions hf
  have hon : ∀ f ∈ openDiscConvergentSubring p h, onL io β f ∈ A := fun f hf => leafRestriction_mem_characterSumFunctions hio S.lin hpos hf
  have hTH : ∀ i j, T i j ∈ openDiscConvergentSubring p h := fun i j r hr => H.T_hol r hr i j
  have hla : OpenSubgroupModule.lg p lam ∈ openDiscConvergentSubring p h := sum_log_mem_H lam
  have hX : (X 0 : PS 1 CC) ∈ A := X_mem_characterSumFunctions (A' := Set.univ) hn hβ trivial 0
  obtain ⟨V, hV⟩ : ∃ V, V = shiftedConnectionProduct (fun i l => onL io β (T i l)) (onL io β (OpenSubgroupModule.lg p lam))
    fun i => onL io β (zA p (kos p δ r0 l0 i)) := ⟨_, rfl⟩
  have h0 : ∀ i, V 0 i = X 0 * onL io β (zA p (kos p δ r0 l0 i)) := fun i => by rw [hV, shiftedConnectionProduct]
  have h1 : ∀ j i, V (j + 1) i = WeightedEulerOperator ![1, 0] (V j i) + ∑ l, onL io β (T i l) * V j l +
      onL io β (OpenSubgroupModule.lg p lam) * V j i - ((j : PS 1 CC) + 1) * V j i := fun j i => by rw [hV, shiftedConnectionProduct]
  have hz : ∀ i, ik (V j i) = sK 1 CC ^ j * zz j i := hV ▸ ik_V_eq_sK_pow_mul hS.1 hS.2 j
  have hVA : ∀ j i, V j i ∈ A := fun j => by
    induction j with
    | zero => exact fun i => h0 i ▸ A.mul_mem hX (hon _ (zA_mem_H _))
    | succ j ih =>
      intro i
      rw [h1]
      exact A.sub_mem (A.add_mem (A.add_mem
        (euler_mem_characterSumFunctions (A' := Set.univ) hn hβ trivial (fun _ _ _ _ => trivial) _ (ih i))
        (A.sum_mem fun l _ => A.mul_mem (hon _ (hTH i l)) (ih l))) (A.mul_mem (hon _ hla) (ih i)))
        (A.mul_mem (A.add_mem (natCast_mem A j) A.one_mem) (ih i))
  obtain ⟨g, hg, e⟩ := exists_eq_X_pow_mul_of_translates_dvd S hr (Fin.forall_fin_two.mpr ⟨fun _ => le_rfl, hD⟩)
    (f := V j i * onL io β (zA p (ρ 0 i')) - V j i' * onL io β (zA p (ρ 0 i)))
    (A.sub_mem (A.mul_mem (hVA j i) (hon _ (zA_mem_H _))) (A.mul_mem (hVA j i') (hon _ (zA_mem_H _)))) j
    fun χ τ ζ hτ hζ hχ => by
      have hm : ∀ {f g}, f ∈ A → g ∈ A → τ (f * g) = τ f * τ g := fun hf hg => characterTranslation_mul hτ hβ (hA hf) (hA hg)
      have ho : ∀ f ∈ openDiscConvergentSubring p h, τ (onL io β f) = onL io β (L0.shift p ζ f) := Tr_onL S hτ ζ hζ hχ
      rw [map_sub, hm (hVA j i) (hon _ (zA_mem_H _)), hm (hVA j i') (hon _ (zA_mem_H _)), ho _ (zA_mem_H _),
        ho _ (zA_mem_H _)]
      refine X_pow_dvd_wedge_cusp_at_torsion_point hG H hζ (fun i => (hT i).2.2) r0 l0 (fun j i => τ (V j i)) (fun i => ?_) (fun j i => ?_) j i i'
      · rw [h0, hm hX (hon _ (zA_mem_H _)), ho _ (zA_mem_H _), Tr_restr hτ (additiveForm_apply_zero hβ) (gaussLe_X hn 0).1]
      · have e : ∀ x : PS 1 CC, ((j : PS 1 CC) + 1) * x = (j + 1) • x := fun x => by simp [add_mul]
        rw [h1, e, e, map_sub, map_add, map_add, map_sum, map_nsmul, seriesEuler_translation_comm hτ hn _ (hA (hVA j i)),
          hm (hon _ hla) (hVA j i), ho _ hla, OpenSubgroupModule.lg, shift_sum_log hζ,
          Finset.sum_congr rfl fun l _ => by rw [hm (hon _ (hTH i l)) (hVA j l), ho _ (hTH i l)]]
  refine ⟨g, hg, mul_left_cancel₀ (pow_ne_zero j fractionCoord_ne_zero) ?_⟩
  have := congrArg (ik : PS 1 CC →+* LeafSeriesFractionField 1 CC) e
  rw [map_sub, map_mul, map_mul, map_mul, map_pow, hz, hz] at this
  rw [mul_sub, ← mul_assoc, ← mul_assoc]
  exact this

theorem no_pole_holds (p : ℕ) [Fact p.Prime] : Pole_Cut p := no_pole_implication_holds p (LineEigenbases.torsion_point_generation_holds p)

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.NoPoleWeightFiltration
