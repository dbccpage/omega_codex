import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.Rank
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.NonvanishingForm

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

theorem existsNondegenerateResidueForm_holds : ExistsNondegenerateResidueForm := by
  intro p k F _ _ _ _ _ hp hp2 _ hF r hr
  classical
  have h2 : (2 : k) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : k) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff k p] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h')
  obtain ⟨⟨g, hg⟩, -⟩ := CBaseT_base k F hF
  have : FiniteDimensional k (BoundedPoleForms k F 0) := (holomorphicForms_dim_eq_genus_algClosed k F hF g hg).1
  let KK : KaehlerDifferential k F → Prop := fun x =>
    ∃ h : F, x = dd (k := k) h ∧ FormIn 0 (dd (k := k) h)
  have hKK : ∀ x, KK x → FormIn 0 x := by
    rintro x ⟨h, rfl, hh⟩
    exact hh
  let Good : ℕ → Prop := fun n => ∃ (B : HDiv k F) (u : F), IsReducedEffectiveDivisor B ∧ u ∈ LSp B ∧
    ∃ v : Fin n → KaehlerDifferential k F, (∀ i, KK (v i)) ∧
      (Matrix.of fun i j => MOq r B u (v i) (v j)).det ≠ 0
  have hbound : ∀ n, Good n → n ≤ Module.finrank k (BoundedPoleForms k F 0) := by
    rintro n ⟨B, u, -, -, v, hv, hdet⟩
    have hli : LinearIndependent k v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_contra hne
      push Not at hne
      apply hdet
      rw [← Matrix.exists_vecMul_eq_zero_iff]
      refine ⟨c, fun h0 => ?_, ?_⟩
      · obtain ⟨i, hi⟩ := hne
        exact hi (congrFun h0 i)
      · ext j
        simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
        rw [← MRankB_lin r B u c v (v j), hc]
        simp [MOq]
    let v' : Fin n → BoundedPoleForms k F 0 := fun i => ⟨v i, Submodule.subset_span (hKK _ (hv i))⟩
    have hli' : LinearIndependent k v' := LinearIndependent.of_comp (BoundedPoleForms k F 0).subtype hli
    simpa using hli'.fintype_card_le_finrank
  have h0 : Good 0 := ⟨0, 0, ⟨le_rfl, fun V => by simp⟩, Submodule.zero_mem _, Fin.elim0,
    fun i => i.elim0, by simp⟩
  have hspec := Nat.findGreatest_spec (P := Good) (Nat.zero_le (Module.finrank k (BoundedPoleForms k F 0))) h0
  set n := Nat.findGreatest Good (Module.finrank k (BoundedPoleForms k F 0)) with hn
  obtain ⟨B, u, hB, hu, v, hv, hdet⟩ := hspec
  refine ⟨B, u, hB, hu, fun g' hg0 hgr => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨B', u', hB', hu', hdisj, hq'⟩ := MRankC_P2 hF r hr h2 hgr hg0 B.support
  let w : Fin (n + 1) → KaehlerDifferential k F := Fin.snoc v (dd (k := k) g')
  have hw : ∀ i, KK (w i) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [w, Fin.snoc_last]
      exact ⟨g', rfl, hgr⟩
    · simp only [w, Fin.snoc_castSucc]
      exact hv j
  have hrad : ∀ x, KK x → MOq r B u (dd (k := k) g') x = 0 := by
    rintro x ⟨h, rfl, hh⟩
    exact hcon h hh
  let G0 : Matrix (Fin (n + 1)) (Fin (n + 1)) k := Matrix.of fun i j => MOq r B u (w i) (w j)
  let G1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k := Matrix.of fun i j => MOq r B' u' (w i) (w j)
  have hsub : G0.submatrix Fin.castSucc Fin.castSucc =
      Matrix.of fun i j => MOq r B u (v i) (v j) := by
    ext i j
    simp [G0, w]
  obtain ⟨μ, -, hμ⟩ := exists_det_add_smul_ne_zero G0 G1
    (fun j => by
      simp only [G0, Matrix.of_apply, w, Fin.snoc_last]
      exact hrad _ (hw j))
    (fun i => by
      simp only [G0, Matrix.of_apply]
      rw [MRankB_symm]
      simp only [w, Fin.snoc_last]
      exact hrad _ (hw i))
    (by rw [hsub]; exact hdet)
    (by simpa [G1, w] using hq')
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_eq_mul_self μ
  have hd' : Disjoint B.support B'.support := hdisj
  have hgood : Good (n + 1) := by
    refine ⟨B + B', u + algebraMap k F l * u', ?_, ?_, w, hw, ?_⟩
    · refine ⟨add_nonneg hB.1 hB'.1, fun V => ?_⟩
      by_cases hV : V ∈ B.support
      · have : B' V = 0 := Finsupp.notMem_support_iff.1 (Finset.disjoint_left.1 hd' hV)
        rw [Finsupp.add_apply, this, add_zero]
        exact hB.2 V
      · rw [Finsupp.notMem_support_iff] at hV
        rw [Finsupp.add_apply, hV, zero_add]
        exact hB'.2 V
    · refine Submodule.add_mem _ (riemannRochSpace_mono₄ (le_add_of_nonneg_right hB'.1) hu) ?_
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (riemannRochSpace_mono₄ (le_add_of_nonneg_left hB.1) hu')
    · have e : (Matrix.of fun i j => MOq r (B + B') (u + algebraMap k F l * u') (w i) (w j)) =
          G0 + μ • G1 := by
        ext i j
        simp only [G0, G1, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        rw [residueForm_add_divisor_add_smul r hr hd' hu hu' (hKK _ (hw i)) (hKK _ (hw j)), hl]
      rw [e]
      exact hμ
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self n) (hbound _ hgood) hgood

end G
end PadicSections
