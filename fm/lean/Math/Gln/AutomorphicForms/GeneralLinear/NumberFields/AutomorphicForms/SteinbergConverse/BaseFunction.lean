import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.ProductFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong)
open GeneralLinearForms.Main.Top Base
open scoped Matrix.Norms.Operator
open Same
namespace BaseFn
variable {k : Type} [Field k] [NumberField k] {n m : ℕ} {S : Finset (Pl k)} {P : G k m → ℂ}
lemma tp_mul_jFin {v : Pl k} (hv : v ∈ S) (P Q : G k m → ℂ) (g x) : tp S P Q (g * finitePlaceEmbedding v x) = P (g * finitePlaceEmbedding v x) * Q (off S g) := by
  rw [tp, map_mul, off_on S subset_rfl (on_jFin S hv x), mul_one]
lemma fixed_placeProduct {v : Pl k} (hv : v ∈ S) {U} (h : Fix v (finitePlaceEmbedding v) U P) (Q) : Fix v (finitePlaceEmbedding v) U (tp S P Q) := fun x hx g => by
  rw [tp_mul_jFin hv, h x hx, tp]
lemma near_jFin {v : Pl k} {x : AdicGeneralLinear v m} (hx : x ∈ KO v m) : Near Set.univ 0 1 (finitePlaceEmbedding v x : G k m) :=
  near_of_on {v} (on_jFin _ (by simp) x) ((mem_integralAtPlacesSubgroup _).2 (by simpa [((adelicAnalysis_aux_three_holds k m).jF v x).2.1] using hx))
lemma whA_baseFunction [AdeleTopologyProperties k] {D : Data k n} {h : n + 1 < m} {ε : ℝ} (X : ConverseChoices D h ε) {τ} (h0 : τ ≠ 0) (h1 : ‖τ‖ ≤ 1) : WhA (X.f τ) :=
  whA_tp (X.loc.fn τ h0 h1).2.2.1 (X.loc.fn τ h0 h1).2.2.2.1 X.seed.2.2.1
end BaseFn
open BaseFn

theorem s_base (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_base k := by
  intro n m h D ε X
  have hm : 0 < m := by omega
  have O := reduction_theory_aux_two k m
  have M := reductionTheory_matrix_holds (Ad k) m
  have M' := reductionTheory_matrix_holds k m
  obtain ⟨Ω, cΩ, hΩ, sup⟩ := X.loc.cpt
  obtain ⟨-, B, -, -, -, -, -, -, -, -, ⟨C, hC⟩, red, -⟩ := reduction_theory_aux_three k m 0
  have hu := (Finset.mem_sdiff.1 D.sets.2.2.1).1
  refine ⟨BoundedEntriesSet₂ C * Ω * BoundedEntriesSet₂ 2, fun τ h0 h1 => ?_⟩
  obtain ⟨c, b, sf, -, rt, od⟩ := X.loc.fn τ h0 h1
  obtain ⟨c', b', -, lev, -, sp, -⟩ := X.seed
  have wh := whA_baseFunction X h0 h1
  refine ⟨⟨c.mul (c'.comp (cont_off _)), fun γ g hγ => ?_, ((O.cpt _).mul cΩ).mul (O.cpt _), fun y g hy => wh y g hy.1, fun g hg => ?_⟩,
    fun g => (norm_mul_le _ _).trans (mul_le_one₀ (b _) (norm_nonneg _) (b' _)), ?_,
    ⟨fun u x g hx => ?_, fun v hv => fixed_placeProduct (D.sets.1 hv) (rt.2.1 v hv) _, fixed_placeProduct hu rt.2.2.1 _, fun v hv a b c => fixed_placeProduct hv (rt.2.2.2 v hv a b c) _⟩,
    fun v hv x hx g => ?_, fun v hv i hi => funext fun g => ?_⟩
  · rw [rat, wh _ _ (uni_map _ ((M'.z0 γ).1.2 hγ)), ((M'.map _ _).2.2.2 γ).2.1, (adelic_analysis_additive_character k).2.2.2.1, one_mul]
  · obtain ⟨y, x, hx, hy, -, e⟩ := sup τ h0 h1 g (left_ne_zero_of_mul hg)
    obtain ⟨-, y', hy', nr⟩ := sp _ (right_ne_zero_of_mul hg)
    obtain ⟨γ, hγ, -⟩ := red (y * (off D.S y)⁻¹ * (off D.S y')⁻¹) ((M.z0 _).2.1.1 (uni_mul (uni_mul hy (uni_inv (uni_off _ hy))) (uni_inv (uni_off _ hy'))))
    refine ⟨γ, (M'.z0 _).1.1 γ.2.1, _, Set.mul_mem_mul (hC hγ) hx, _, mem_boundedSet_two_of_near (near_off D.S nr) ((small X).trans (by norm_num)), ?_⟩
    obtain ⟨⟨o1, o2⟩, -⟩ := hΩ x hx
    refine (adelicAnalysis_aux_three_holds k m).ext _ _ (by simp [infiniteComponent_off, o1]) fun v => ?_
    by_cases hv : v ∈ D.S
    · simp [localComponent_off, hv, e v hv, mul_assoc]
    · simp [localComponent_off, hv, o2 v hv]
  · rintro g ⟨_, ⟨a, ha, x, hx, rfl⟩, o, ho, rfl⟩ hg
    obtain ⟨y, x', -, hy, k0, e⟩ := sup τ h0 h1 _ (left_ne_zero_of_mul hg)
    refine ⟨?_, ?_⟩
    · simp only [map_mul]
      exact mul_mem (mul_mem (O.ko _ _ ha _) (hΩ x hx).2.1) (O.ko _ _ ho _)
    · rw [e _ hu, map_mul, lastRow_unipotent_mul_of_pos hm (show Uni (gv D.u y) from uni_map _ hy)]; exact k0.2
  · exact (tp_mul_jFin (Finset.mem_sdiff.1 D.sets.2.1).1 _ _ g x).trans (by rw [rt.1 u x g hx, mul_assoc]; rfl)
  · rw [ConverseChoices.f, ConverseChoices.f, map_mul, off_jFin _ hv, lev _ _ (near_jFin hx), ← off_jFin D.S hv, sf]
  · have := congrFun (od v hv i hi) g
    show eP v (finitePlaceEmbedding v) i (tp D.S (X.F τ) X.f₀) g = 0
    simp only [eP, tp_mul_jFin (D.sets.1 hv)] at this ⊢
    rw [← finsum_mem_mul, mul_div_right_comm, this]; simp

end GeneralLinearForms.Steinberg
