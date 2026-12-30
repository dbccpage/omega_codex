import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.PlaceUnique
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Defectless
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem exists_function_unique_pole (k L : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    (hL : IsFunField k L) (Q : HPlace k L) :
    ∃ a : L, a ∉ Q.1 ∧ ∀ V : HPlace k L, V ≠ Q → a ∈ V.1 := by
  classical
  obtain ⟨inst, hT, hfd⟩ := PadicSections.K.ClTorA_setup hL
  letI := inst
  haveI := hT
  haveI := hfd
  obtain ⟨g, hg⟩ := PadicSections.K.exists_isGenus_of_isFunField k L hL
  have hdeg : Q.deg = 1 := PadicSections.V.CPDeg1_main k L hL Q
  set D : HDiv k L := Finsupp.single Q ((g : ℤ) + 1)
  have hDdeg : D.deg = (g : ℤ) + 1 := by
    simp only [D, HDiv.deg]
    rw [Finsupp.sum_single_index (by simp), hdeg]; simp
  obtain ⟨hfinD, hD⟩ := hg.1 D
  obtain ⟨hfin0, -⟩ := hg.1 0
  have hL0 := CPBase_L0 (k := k) (F := L)
  let S : Submodule k L :=
    { carrier := {f | ∀ V : HPlace k L, V ≠ Q → f ∈ V.1}
      add_mem' := fun ha hb V hV => V.1.add_mem _ _ (ha V hV) (hb V hV)
      zero_mem' := fun V _ => V.1.zero_mem
      smul_mem' := fun c f hf V hV => by
        rw [Algebra.smul_def]; exact V.1.mul_mem _ _ (V.2.1 c) (hf V hV) }
  have hDS : LSp D ≤ S := by
    refine Submodule.span_le.2 (fun f hf V hV => ?_)
    obtain ⟨t, ht⟩ := CPBase_unif V
    have h1 := hf V t ht
    have : D V = 0 := Finsupp.single_eq_of_ne hV
    rw [this, neg_zero, zpow_zero] at h1
    exact (V.1.valuation_le_one_iff f).1 h1
  have hT0 : ∀ f : L, (∀ V : HPlace k L, f ∈ V.1) → f ∈ LSp (0 : HDiv k L) := by
    intro f hf
    refine Submodule.subset_span (fun V t _ => ?_)
    rw [Finsupp.zero_apply, neg_zero, zpow_zero]
    exact (V.1.valuation_le_one_iff f).2 (hf V)
  have hnle : ¬ LSp D ≤ LSp (0 : HDiv k L) := by
    intro hle
    have := Submodule.finrank_mono hle
    rw [hL0] at this
    omega
  obtain ⟨a, haD, ha0⟩ := SetLike.not_le_iff_exists.1 hnle
  refine ⟨a, fun haQ => ha0 (hT0 a (fun V => ?_)), fun V hV => hDS haD V hV⟩
  by_cases hV : V = Q
  · rw [hV]; exact haQ
  · exact hDS haD V hV

theorem reduction_constant_point {k Om : Type} [Field k] [IsAlgClosed k] [Field Om] [Algebra k Om]
    {O : ValuationSubring Om} (hkO : ∀ c : k, algebraMap k Om c ∈ O)
    {L : Type} [Field L] [Algebra k L] [Algebra (IsLocalRing.ResidueField O) L]
    (hres : ∀ (c : k) (h : algebraMap k Om c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) = algebraMap k L c)
    (hL : IsFunField k L) {F : Type} [Field F] [Algebra Om F] [Algebra L F]
    (hc : ∀ c : k, algebraMap Om F (algebraMap k Om c) = algebraMap L F (algebraMap k L c))
    (hli : ∀ (ι : Type) (b : ι → L), LinearIndependent k b →
      LinearIndependent Om (fun i => algebraMap L F (b i)))
    (htop : IntermediateField.adjoin Om (Set.range (algebraMap L F)) = ⊤)
    (G : GoodRed Om O F L) (hG : ∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a)
    (P : HPlace Om F) (Q : HPlace (IsLocalRing.ResidueField O) L)
    (hPQ : P.1.comap (algebraMap L F) = Q.1) : G.RedAt P Q := by
  have hkQ : ∀ c : k, algebraMap k L c ∈ Q.1 := fun c => by
    rw [← hres c (hkO c)]; exact Q.2.1 _
  let Q' : HPlace k L := ⟨Q.1, hkQ, Q.2.2⟩
  obtain ⟨a, haQ, hreg⟩ := exists_function_unique_pole k L hL Q'
  obtain ⟨hfA, hfr⟩ := hG a
  refine ⟨algebraMap L F a, hfA, ?_, ?_⟩
  · intro V' hV'
    by_contra hf
    have hW : ∀ c : k, algebraMap k L c ∈ V'.1.comap (algebraMap L F) := fun c => by
      show algebraMap L F (algebraMap k L c) ∈ V'.1
      rw [← hc]; exact V'.2.1 _
    have hWtop : V'.1.comap (algebraMap L F) ≠ ⊤ := fun h => hf (by
      have ha : a ∈ V'.1.comap (algebraMap L F) := by rw [h]; exact ValuationSubring.mem_top _
      exact ha)
    let W : HPlace k L := ⟨_, hW, hWtop⟩
    by_cases hWQ : W = Q'
    · have e1 : V'.1.comap (algebraMap L F) = Q'.1 := congr_arg Subtype.val hWQ
      have := degreeOnePlaceExtension_uniq hc hli htop Q' (CPDeg1_main k L hL Q') V'.1 P.1 V'.2.1 P.2.1 e1 hPQ
      exact hV' (Subtype.ext this)
    · exact hf (hreg W hWQ)
  · rw [Defs_red_mem G hfA, hfr]; exact haQ

end G
end PadicSections
