import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.InertExponentBound
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.InertSemigroup
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.LevelsAndSemigroups
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.UnlinkedPrincipalSeries
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.FixedVectorTrace₂
open UnitaryDescentAscent InertHeckeOperators SimpleTraceFormula SimpleTraceFormula.SmoothConvolutionOperator
section
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {μ : Measure G} [IsTwoSidedHaarMeasure μ] {ρ : Rp G} {K : Subgroup G}
theorem doubleCosetIndicator_eq_sum (t : G) (fin : (dc K t).Finite) (g : G) : doubleCosetIndicator₄ K t g = ∑ c ∈ fin.toFinset, doubleCosetIndicator₄ K 1 (c.out⁻¹ * g) := by
  have e : ∀ c : G ⧸ K, doubleCosetIndicator₄ K 1 (c.out⁻¹ * g) = if c = (g : G ⧸ K) then 1 else 0 := fun c => by
    rw [doubleCosetFun_one_eq_indicator]
    by_cases h : c = (g : G ⧸ K)
    · rw [if_pos h, Set.indicator_of_mem]; · rfl
      show c.out⁻¹ * g ∈ K
      rw [← QuotientGroup.eq, QuotientGroup.out_eq', h]
    · rw [if_neg h, Set.indicator_of_notMem]
      intro m
      exact h (by rw [← QuotientGroup.out_eq' c]; exact QuotientGroup.eq.2 m)
  rw [Finset.sum_congr rfl fun c _ => e c, Finset.sum_ite_eq', doubleCosetIndicator₄]
  refine if_congr (Iff.trans ?_ (Set.Finite.mem_toFinset _).symm) rfl rfl
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, (QuotientGroup.eq.2 (by simpa [mul_assoc] using hb)).symm⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, _, QuotientGroup.eq.1 h.symm, by group⟩
theorem biInvariant_doubleCosetIndicator (t : G) : BiInv K (doubleCosetIndicator₄ K t) := fun k hk x => by
  have a : (∃ a ∈ K, ∃ b ∈ K, k * x = a * t * b) ↔ ∃ a ∈ K, ∃ b ∈ K, x = a * t * b :=
    ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨k⁻¹ * a, mul_mem (inv_mem hk) ha, b, hb, by
      rw [mul_assoc, mul_assoc, ← mul_assoc a, ← e]; group⟩,
     fun ⟨a, ha, b, hb, e⟩ => ⟨k * a, mul_mem hk ha, b, hb, by rw [e]; group⟩⟩
  have b : (∃ a ∈ K, ∃ b ∈ K, x * k = a * t * b) ↔ ∃ a ∈ K, ∃ b ∈ K, x = a * t * b :=
    ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b * k⁻¹, mul_mem hb (inv_mem hk), by
      rw [← mul_assoc, ← e]; group⟩,
     fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b * k, mul_mem hb hk, by rw [e]; group⟩⟩
  simp only [doubleCosetIndicator₄, a, b, and_self]
theorem trace_doubleCosetIndicator_eq (ha : SymplecticTransfer.Admis ρ.π) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (t : G) :
    trR μ ρ (doubleCosetIndicator₄ K t) = μ.real K * trOn (fx ρ K) (hkL ρ K t) := by
  have hJ : Fin' K := fun s => doubleCoset_cosets_finite ho hc s
  have := finiteDimensional_fx_of_admissible ha ho
  have op := fun y => opR_eq_hecke_opR μ ρ ha.1 (hJ t) (f := doubleCosetIndicator₄ K t) (doubleCoset_locConstCompact ho hc) (doubleCosetIndicator_eq_sum t (hJ t)) y
  have lc := (op 0).1
  have mem : ∀ y, opR μ ρ (doubleCosetIndicator₄ K t) y ∈ fx ρ K := fun y => mem_fx_iff₂.2 fun k hk => (op_fix ha.1 lc (biInvariant_doubleCosetIndicator t) hk y).1
  rw [trR, finiteRankTrace_eq_trace_restrict₂ _ (fx ρ K) mem, trOn_res, ← smul_eq_mul, ← map_smul]
  congr 1
  ext ⟨y, hy⟩
  have e := (op y).2
  rw [opR_dcf_eq_smul_of_fixed ha.1 ho hc (mem_fx_iff₂.1 hy)] at e
  rw [hk_eq hJ] at e
  show opR μ ρ (doubleCosetIndicator₄ K t) y = _
  rw [e, map_smul]
  show _ = ((μ.real K : ℂ) • res (fx ρ K) (hkL ρ K t) ⟨y, hy⟩).1
  rw [Submodule.coe_smul, res_val (hkL_stable_fx hJ t)]
end
end UnitaryBaseChange.FixedVectorTrace₂
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent
open SimpleTraceFormula SimpleTraceFormula.SmoothConvolutionOperator FixedVectorTrace₂
theorem iwahoriTraceNonvanishing_holds : IwahoriTraceNonvanishing := by
  intro ht cn E _ _ u N hN ι C π m h1 hex
  obtain ⟨c0, hc0, hm0, hf0⟩ := hex
  by_contra hz
  push Not at hz
  let _ : MeasurableSpace (GLv (Fin N) u) := borel _
  have : BorelSpace (GLv (Fin N) u) := ⟨rfl⟩
  have : LG (GLv (Fin N) u) := locallyCompactGroup_generalLinear
  obtain ⟨μ, uμ⟩ := exists_isTwoSidedHaarMeasure_generalLinear (v := u) (n := N)
  have q0 : (SymplecticTransfer.qv u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_pos₃ u).ne'
  have qc : ∀ x : ℂ, (SymplecticTransfer.qv u : ℂ) ^ x ≠ 0 := fun x => by
    rw [Complex.cpow_def_of_ne_zero q0]; exact Complex.exp_ne_zero _
  have key : ∀ c ∈ C, ∃ Mc : Multiset (Fin N → ℂ), (∀ α ∈ Mc, ∀ i, α i ≠ 0) ∧
      Mc.card = Module.finrank ℂ (fx (π c) (AutomorphicRepresentationsGL.Iw u N)) ∧ ∀ a : Fin N → ℤ, StrictAnti a →
      trOn (fx (π c) (AutomorphicRepresentationsGL.Iw u N)) (hkL (π c) (AutomorphicRepresentationsGL.Iw u N) (SymplecticTransfer.tμ N u a)) =
        (SymplecticTransfer.qv u : ℂ) ^ (∑ i, AutomorphicRepresentationsGL.rhoB N i * a i) * (Mc.map fun α => ∏ i, α i ^ a i).sum := fun c hc => by
    obtain ⟨M, m1, m2, m3, -⟩ := ht E u N μ hN (π c) (h1 c hc).1
    refine ⟨M, fun α hα i => ?_, m2, fun a ha => ?_⟩
    · obtain ⟨z, hz', -⟩ := m1 α hα
      rw [hz']; exact qc _
    · have := m3 a ha
      rw [trace_doubleCosetIndicator_eq (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL u _ (h1 c hc).1.1 (h1 c hc).1.2) Iw.I_open Iw.I_cpt, mul_assoc] at this
      exact mul_left_cancel₀ (vol_ne Iw.I_open Iw.I_cpt) this
  choose! Mc k1 k2 k3 using key
  have fd := finiteDimensional_fx_of_admissible (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL u _ (h1 c0 hc0).1.1 (h1 c0 hc0).1.2) (Iw.I_open (v := u) (n := N))
  obtain ⟨α₀, hα₀⟩ : ∃ α₀, α₀ ∈ Mc c0 := by
    refine Multiset.card_pos_iff_exists_mem.1 ?_
    rw [k2 c0 hc0]
    exact Module.finrank_pos_iff.2 (Submodule.nontrivial_iff_ne_bot.2 hf0)
  let S : Finset (Fin N → ℂ) := C.biUnion fun c => (Mc c).toFinset
  have mS : ∀ c ∈ C, (Mc c).toFinset ⊆ S := fun c hc => Finset.subset_biUnion_of_mem (fun c => (Mc c).toFinset) hc
  let cf : (Unit → Fin N → ℂ) → ℂ := fun A => ∑ c ∈ C, (m c : ℂ) * ((Mc c).count (A ()) : ℂ)
  have inj : Function.Injective fun (α : Fin N → ℂ) (_ : Unit) => α := fun a b h => congrFun h ()
  have V := cn Unit N (S.image fun α _ => α) cf (fun A hA _ i => by
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hA
      obtain ⟨c, hc, h⟩ := Finset.mem_biUnion.1 hα
      exact k1 c hc α (Multiset.mem_toFinset.1 h) i) (fun a ha => by
    have h0 := hz (a ()) (ha ())
    have e : ∀ c ∈ C, (m c : ℂ) * trOn (fx (π c) (AutomorphicRepresentationsGL.Iw u N)) (hkL (π c) (AutomorphicRepresentationsGL.Iw u N) (SymplecticTransfer.tμ N u (a ()))) =
        (SymplecticTransfer.qv u : ℂ) ^ (∑ i, AutomorphicRepresentationsGL.rhoB N i * a () i) * ∑ α ∈ S, (m c : ℂ) * ((Mc c).count α : ℂ) * ∏ i, α i ^ a () i := fun c hc => by
      rw [k3 c hc _ (ha ()), Finset.sum_multiset_map_count, ← Finset.sum_subset (mS c hc) (fun α _ h => by
        simp [Multiset.count_eq_zero_of_notMem (by simpa using h : α ∉ Mc c)]), mul_left_comm, Finset.mul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun α _ => ?_)
      simp [mul_assoc]
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_comm] at h0
    have h1 := (mul_eq_zero.1 h0).resolve_left (qc _)
    rw [Finset.sum_image fun x _ y _ h => inj h]
    simpa [cf, Finset.sum_mul] using h1)
  have z := V (fun _ => α₀) (Finset.mem_image.2 ⟨α₀, Finset.mem_biUnion.2 ⟨c0, hc0, Multiset.mem_toFinset.2 hα₀⟩, rfl⟩)
  have pos : (0 : ℝ) < ∑ c ∈ C, m c * ((Mc c).count α₀ : ℝ) := Finset.sum_pos' (fun c hc =>
    mul_nonneg (h1 c hc).2 (Nat.cast_nonneg _)) ⟨c0, hc0, mul_pos hm0 (Nat.cast_pos.2 (Multiset.count_pos.2 hα₀))⟩
  have : ((∑ c ∈ C, m c * ((Mc c).count α₀ : ℝ) : ℝ) : ℂ) = 0 := by
    push_cast; exact z
  exact pos.ne' (Complex.ofReal_eq_zero.1 this)
end UnitaryBaseChange.UnitaryDescentAscent
end
end
