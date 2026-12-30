import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldEulerCharacteristic.Defs
import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.FiniteImageExtension
import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.CosetSums
import Gln.AnabelianGeometry.Foundations.LFunctions.RankOneTwists.Main
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR BoundedFunctionalLimit PowerSums₂ FiniteImageExtension CosetSums BrauerInductionTensorProduct LocalFrobenius
variable {l p d : ℕ} [Fact l.Prime] {K : Type} [Field K] {H : Subgroup (GK K)} {Z : ValuationSubringSet K}
theorem tendsto_sn_trace_factorial_of_rt {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {B B'} (h : TraceSumsEqPowerSumDifference p H Z f B B') :
    Tendsto (fun N : ℕ => sn p H Z (fun g => (f g).trace) N.factorial) atTop (𝓝 (-(((B.card : ℤ) - B'.card : ℤ) : PadicAlgClosure₃ l))) := by
  have := (tendsto_powerSum_factorial_sub B' (fun b hb => h.1 b (by simp [hb])) 0).sub (tendsto_powerSum_factorial_sub B (fun b hb => h.1 b (by simp [hb])) 0)
  simp only [h.2 _ (Nat.factorial_pos _)]
  simpa [psm] using this
theorem induced_character_one_eq_relIndex {H' : Subgroup (GK K)} [H'.FiniteIndex] {χ : GK K → PadicAlgClosure₃ l} (h : χ 1 = 1) : iy H χ H' 1 = H'.relIndex H := by
  rw [iy_eq_cs_zx_conj, cs_cg (ψ := fun _ => 1) fun x _ => by rw [mul_one, inv_mul_cancel, zx_of_mem H'.one_mem, h], cs_c, nsmul_one]
theorem euler_characteristic_implication : EulerCharacteristicImplication := by
  intro hE _ h1 h2 h3 l p _ ka K _ _ _ hb H Z hH hZ ⟨V, _, hV⟩
  obtain ⟨e1, e2⟩ := hE l p ka K hb H hH
  have := hb.2.2.1
  obtain ⟨s, rfl⟩ := RankOneTwistsMain.up1 V
  obtain ⟨v, -⟩ := FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := ka) (RankOneTwistsMain.nt hV)
  obtain ⟨t, ht⟩ := (FunctionFieldLFunctionRoots.base_holds ka K hb.2.2.2.2).1 v
  refine ⟨eH p H Z (algebraMap K _ t), fun d f B B' hf hw hB => ?_⟩
  have x1 := fun H χ => h1 l p ka K hb v t H Z χ ht
  have x2 := fun H' => h2 l p ka K hb v t H H' Z ht
  generalize algebraMap K (Cl K) t = φ at *
  have ni : ∀ᶠ N : ℕ in atTop, Nice H fun y : GK K → PadicAlgClosure₃ l => sn p H Z y N.factorial + (eH p H Z φ : PadicAlgClosure₃ l) * y 1 := .of_forall fun N =>
    (frobenius_sum_functional_property e1 (fun s hs => (e2 s hs).1) N.factorial_pos).add ((Nice.ev H.one_mem).mul (IsUltrametricDist.norm_intCast_le_one _ _))
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hH).isCompact
  obtain ⟨U, -, ha⟩ := app (G := H) ⟨⟨fun a => f a, hf.1.1⟩, fun a b => hf.1.2 _ a.2 _ b.2⟩ hf.2.1.domRestrict
  have L := BoundedFunctionalLimit.lim ni (y := fun g => (f g).trace) fun e he => ?_
  · have := tendsto_nhds_unique ((tendsto_sn_trace_factorial_of_rt hB).add_const _) L
    simp only [hf.1.1, Matrix.trace_one, Fintype.card_fin] at this
    exact_mod_cast (show (((B.card : ℤ) - B'.card : ℤ) : PadicAlgClosure₃ l) = d * eH p H Z φ by linear_combination -this)
  obtain ⟨m, k, τ, c, N, a1, a2, a3⟩ := ha e he
  choose r r1 r2 r3 using fun i => FiniteImageExtension.ext (Z := Z) hH (τ i) N (a2 i).1 (a2 i).2.1
    fun g hg => a1 g (hf.2.2.2 _ g.2 hg)
  refine ⟨m, c, fun i g => (r i g).trace, fun i => ?_, fun g hg => by have := a3 ⟨g, hg⟩; simp only [← r1] at this; exact this⟩
  have r4 : ∀ g ∈ H, g ∈ InertiaOff₂ Z ∪ WildInertiaOver p Z → r i g = 1 := fun g hg h =>
    (r1 i ⟨g, hg⟩).trans ((a2 i).1 _ (a1 ⟨g, hg⟩ (h.elim (hf.2.2.2 g hg) (hw g hg))))
  obtain ⟨n, W, χ, A, b1, b2⟩ := h3 l p ka K hb H _ (r i) ⟨(r2 i).1, (r2 i).2.1, by simp⟩
  obtain ⟨S, s1, s2, -, s3, s4⟩ := TwistingFormula.ker (r2 i)
  refine BoundedFunctionalLimit.lim ni (y := fun g => (r i g).trace) fun e he =>
    ⟨n, fun j => if j ∈ A then 1 else -1, fun j => iy H (χ j) (W j), fun j => ?_, fun g hg => ?_⟩
  · have b3 := fun g hg => (b1 j).2.2 g (s2 hg) (s3.2 g hg)
    have o : IsOpenGaloisSubgroup₂ (W j) := Subgroup.isOpen_mono (H₁ := S) (fun g hg => (b3 g hg).1) s1
    have := fi o
    have q : IsOpenKernelRepresentation (W j) (InertiaOff₂ Z ∪ WildInertiaOver p Z) (o1 (χ j)) := TwistingFormula.isOpenKernelRepresentation_of_trivial_on ⟨(b1 j).2.1, fun g hg => o1_one.2 (b3 g hg).2⟩
      (fun g hg => (b3 g hg).1) s1 fun g hg h => s4 g ((b1 j).1 hg) (r4 g ((b1 j).1 hg) h)
    obtain ⟨P, P', c1, c2⟩ := x1 _ _ o hZ q
    obtain ⟨c3, c4⟩ := x2 _ o (b1 j).1 hZ fun g hg => ((b1 j).2.2 g hg.1 (r4 g hg.1 hg.2)).1
    have := (tendsto_sn_trace_factorial_of_rt c1).add_const ((eH p H Z φ : PadicAlgClosure₃ l) * (W j).relIndex H)
    simp only [c4 _ _ ⟨q.1, q.2.1, fun g a b => q.2.2 g a (.inl b)⟩ (Nat.factorial_pos _), induced_character_one_eq_relIndex (isMultiplicativeOn_rankOne_iff.1 q.1).1]
    convert this using 2
    · simp [o1]
    · rw [c2, c3]; push_cast; ring
  · rw [b2 g hg, ← Finset.sum_add_sum_compl A, Finset.sum_congr (s₁ := A) (f := fun j => ite _ _ _ * _) rfl fun j h => by rw [if_pos h, one_mul],
      Finset.sum_congr (s₁ := Aᶜ) (f := fun j => ite _ _ _ * _) rfl fun j h => by rw [if_neg (Finset.mem_compl.1 h), neg_one_mul]]
    simpa [sub_eq_add_neg] using he.le
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
