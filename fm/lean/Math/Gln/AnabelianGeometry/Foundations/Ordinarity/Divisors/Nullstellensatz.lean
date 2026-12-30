import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

universe u

namespace PadicSections
namespace O
open PadicSections.B

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem inL_add₄ {D : HDiv k F} {a b : F} (ha : InL D a) (hb : InL D b) :
    InL D (a + b) :=
  fun V t ht => (V.1.valuation.map_add a b).trans (max_le (ha V t ht) (hb V t ht))

theorem inL_neg {D : HDiv k F} {a : F} (ha : InL D a) : InL D (-a) :=
  fun V t ht => by rw [Valuation.map_neg]; exact ha V t ht

theorem inL_zero₂ (D : HDiv k F) : InL D 0 :=
  fun V t ht => by rw [map_zero]; exact zero_le

theorem inL_add_mul₃ {D E : HDiv k F} {a b : F} (ha : InL D a) (hb : InL E b) :
    InL (D + E) (a * b) := fun V t ht => by
  rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ (Voc_unif_ne_zero V ht)]
  exact mul_le_mul' (ha V t ht) (hb V t ht)

theorem zpow_le_zpow_of_le_one_of_le {G : Type*} [LinearOrderedCommGroupWithZero G] {x : G} (hx0 : x ≠ 0)
    (hx1 : x ≤ 1) {a b : ℤ} (hab : a ≤ b) : x ^ b ≤ x ^ a := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  rw [zpow_add₀ hx0, zpow_natCast]
  exact mul_le_of_le_one_right' (pow_le_one' hx1 n)

theorem inL_mono_of_forall_le₃ {D E : HDiv k F} (hDE : ∀ V, D V ≤ E V) {a : F} (ha : InL D a) :
    InL E a := fun V t ht =>
  (ha V t ht).trans (zpow_le_zpow_of_le_one_of_le (Voc_unif_ne_zero V ht) ht.1.le (by have := hDE V; omega))

theorem inL_const (c : k) : InL (0 : HDiv k F) (algebraMap k F c) := fun V t ht => by
  rw [Finsupp.zero_apply, neg_zero, zpow_zero]
  exact (V.1.valuation_le_one_iff _).2 (V.2.1 c)


theorem zsmul_apply_le_zsmul_apply_of_le {S : HDiv k F} (hS : ∀ V, 0 ≤ S V) {n m : ℕ} (h : n ≤ m) (V : HPlace k F) :
    ((n : ℤ) • S) V ≤ ((m : ℤ) • S) V := by
  simp only [Finsupp.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (hS V)

def RegularOffSubring (S : HDiv k F) (hS : ∀ V, 0 ≤ S V) : Subring F where
  carrier := {b | IsRegularOffDivisor S b}
  one_mem' := ⟨0, by
    have := inL_const (k := k) (F := F) 1
    simpa using this⟩
  mul_mem' := by
    rintro a b ⟨n, ha⟩ ⟨m, hb⟩
    refine ⟨n + m, ?_⟩
    have := inL_add_mul₃ ha hb
    rwa [← add_smul, ← Nat.cast_add] at this
  zero_mem' := ⟨0, inL_zero₂ _⟩
  add_mem' := by
    rintro a b ⟨n, ha⟩ ⟨m, hb⟩
    exact ⟨max n m, inL_add₄ (inL_mono_of_forall_le₃ (zsmul_apply_le_zsmul_apply_of_le hS (le_max_left n m)) ha)
      (inL_mono_of_forall_le₃ (zsmul_apply_le_zsmul_apply_of_le hS (le_max_right n m)) hb)⟩
  neg_mem' := by
    rintro a ⟨n, ha⟩
    exact ⟨n, inL_neg ha⟩

theorem algebraMap_mem_regularOffSubring (S : HDiv k F) (hS : ∀ V, 0 ≤ S V) (c : k) :
    algebraMap k F c ∈ RegularOffSubring S hS := ⟨0, by simpa using inL_const (F := F) c⟩

theorem inL_of_mem_lSp {D : HDiv k F} {b : F} (hb : b ∈ LSp D) : InL D b := by
  induction hb using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact inL_zero₂ D
  | add x y _ _ hx hy => exact inL_add₄ hx hy
  | smul c x _ hx =>
    rw [Algebra.smul_def]
    simpa using inL_add_mul₃ (inL_const (F := F) c) hx

theorem exists_inL_single_not_inL_zero [IsAlgClosed k] (hFF : IsFunField k F) (hB : PadicSections.V.CurveBasicProperties.{u})
    {g : ℤ} (hg : IsGenus k F g) (z : HPlace k F) :
    ∃ b : F, InL (Finsupp.single z ((g.toNat + 1 : ℕ) : ℤ)) b ∧ ¬ InL (0 : HDiv k F) b := by
  classical
  obtain ⟨_, _, _, hL0, _, hdeg, _⟩ := hB k F hFF
  set D : HDiv k F := Finsupp.single z ((g.toNat + 1 : ℕ) : ℤ)
  have hDdeg : D.deg = ((g.toNat + 1 : ℕ) : ℤ) := by
    simp only [D, HDiv.deg]
    rw [Finsupp.sum_single_index (by simp), hdeg z]
    simp
  have h1 := (hg.1 D).2
  rw [hDdeg] at h1
  have hle : LSp (0 : HDiv k F) ≤ LSp D := Submodule.span_mono fun b hb =>
    inL_mono_of_forall_le₃ (fun V => by
      simp only [D, Finsupp.zero_apply, Finsupp.single_apply]; split_ifs <;> omega) hb
  have hnot : ¬ LSp D ≤ LSp (0 : HDiv k F) := by
    intro h
    have he : LSp D = LSp (0 : HDiv k F) := le_antisymm h hle
    rw [he, hL0] at h1
    omega
  obtain ⟨b, hbD, hb0⟩ := SetLike.not_le_iff_exists.1 hnot
  exact ⟨b, inL_of_mem_lSp hbD, fun h => hb0 (Submodule.subset_span h)⟩

theorem nullstellensatz_regularOff_of_curveFacts (hB : PadicSections.V.CurveBasicProperties.{u}) (q : ℕ) : RegularFunctionsNullstellensatz.{u} q := by
  intro k F _ _ _ _ _ hq hfin hFF g hg hg2 hgq m S hS 𝓕 h𝓕 hcov
  classical
  let R := RegularOffSubring S hS
  let I : Ideal R := Ideal.span {x : R | (x : F) ∈ 𝓕}
  by_cases h1 : (1 : R) ∈ I
  · obtain ⟨n, c, e, he⟩ := (Submodule.mem_span_set').1 h1
    refine ⟨n, fun j => ((e j : R) : F), fun j => ((c j : R) : F), fun j => (e j).2,
      fun j => (c j).2, ?_⟩
    have := congrArg (fun x : R => (x : F)) he
    simpa [mul_comm] using this
  · exfalso
    have hI : I ≠ ⊤ := fun h => h1 (h ▸ Submodule.mem_top)
    obtain ⟨B, hRB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
    obtain ⟨_, _, _, _, hInf, _, _⟩ := hB k F hFF
    have hmem : ∀ f ∈ 𝓕, B.valuation f < 1 := fun f hf =>
      (ValuationSubring.mem_nonunits_iff B).1 (hIB ⟨⟨f, h𝓕 f hf⟩, Ideal.subset_span hf, rfl⟩)
    obtain ⟨V0, hV0⟩ := Infinite.exists_notMem_finset S.support
    obtain ⟨f0, hf0, hf0v⟩ := hcov V0 (Finsupp.notMem_support_iff.1 hV0)
    have hf00 : f0 ≠ 0 := by rintro rfl; simp at hf0v
    have hBtop : B ≠ ⊤ := by
      rintro rfl
      have h2 : (⊤ : ValuationSubring F).valuation f0⁻¹ ≤ 1 :=
        ((⊤ : ValuationSubring F).valuation_le_one_iff _).2 (ValuationSubring.mem_top _)
      have h3 := hmem f0 hf0
      rw [map_inv₀] at h2
      have h4 : (⊤ : ValuationSubring F).valuation f0 ≠ 0 := by simpa using hf00
      have h5 := one_lt_inv₀ ?_ |>.2 h3
      · exact absurd h2 (not_le.2 h5)
      · exact zero_lt_iff.2 h4
    let z : HPlace k F := ⟨B, fun c => hRB (algebraMap_mem_regularOffSubring S hS c), hBtop⟩
    have hz : S z = 0 := by
      by_contra hne
      have hz1 : 1 ≤ S z := by have := hS z; omega
      obtain ⟨b, hbN, hbnot⟩ := exists_inL_single_not_inL_zero hFF hB hg z
      have hbR : b ∈ R := ⟨g.toNat + 1, inL_mono_of_forall_le₃ (fun V => by
        simp only [Finsupp.single_apply, Finsupp.smul_apply, smul_eq_mul]
        split_ifs with h
        · subst h; nlinarith
        · exact mul_nonneg (by positivity) (hS V)) hbN⟩
      have hbB : b ∈ B := hRB hbR
      apply hbnot
      intro V t ht
      by_cases hV : z = V
      · subst hV
        simpa using (B.valuation_le_one_iff b).2 hbB
      · have := hbN V t ht
        simpa [Finsupp.single_apply, hV] using this
    obtain ⟨f, hf, hfv⟩ := hcov z hz
    exact absurd hfv (ne_of_lt (hmem f hf))

end O
end PadicSections
