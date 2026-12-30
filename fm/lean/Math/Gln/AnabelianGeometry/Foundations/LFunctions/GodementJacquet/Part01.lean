import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspFormsGLn.Part07
import Gln.AnabelianGeometry.Foundations.HarmonicAnalysis.AdelicFourier.Part01
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Unfolding.MirabolicCosets
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem mem_adelicLattice_add_mulVec {M : P ka K → Matrix (Fin k) (Fin k) K} {A E : B.HDiv ka K} {u : PlaceIndexedVector ka K (Fin k)}
    (h : ∀ V t, B.IsUnif V t → ∀ i j, V.1.valuation (M V i j) ≤ V.1.valuation t ^ (-A V)) (hu : InV E u) : InV (A + E) (mv M u) := by
  intro i V t ht
  rw [Finsupp.add_apply, neg_add, zpow_add₀ (B.Voc_unif_ne_zero V ht)]
  exact Valuation.map_sum_le _ fun l _ => by rw [map_mul]; exact mul_le_mul' (h V t ht _ _) (hu l V t ht)

theorem adelic_mulVec_mulVec_inv_cancel (g : Fam ka K k) (u : PlaceIndexedVector ka K (Fin k)) : mv (fun V => (g V).val) (mv (fun V => (g V)⁻¹.val) u) = u := by
  funext i V
  have : (g V).val.mulVec ((g V)⁻¹.val.mulVec fun j => u j V) i = u i V := by
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  exact this

theorem mulVec_inv_zero_mem_adelicLattice (g : Fam ka K k) (E : B.HDiv ka K) : InV E (mv (fun V => (g V)⁻¹.val) (cV 0)) := fun i V t _ => by
  simp [mv, cV]

theorem exists_section_count_eq_one (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {g : Fam ka K k} (hg : IsAdelicFamily g) : ∃ A : B.HDiv ka K, ∀ M D : B.HDiv ka K, A ≤ M → (M + D).deg < 0 → h0 g D = 1 := by
  obtain ⟨A, -, -, h⟩ := exists_divisor_bounding_entries hB hg
  refine ⟨A, fun M D hM hd => Nat.card_eq_one_iff_exists.2 ⟨⟨0, mulVec_inv_zero_mem_adelicLattice _ _⟩, fun y => Subtype.ext (funext fun i => ?_)⟩⟩
  have := mem_adelicLattice_add_mulVec (fun V t ht => (h V t ht).1) y.2
  rw [adelic_mulVec_mulVec_inv_cancel] at this
  have m : y.1 i ∈ B.LSp (M + D) := Submodule.subset_span (boundedAdeles_mono (add_le_add_left hM D) (this i))
  rwa [hB.2.2.1 _ hd] at m

theorem mem_lattice_mulVec_integral_iff {h : Fam ka K k} (hh : ∀ V, h V ∈ Kx k V) (E : B.HDiv ka K) (u : PlaceIndexedVector ka K (Fin k)) :
    InV E (mv (fun V => (h V)⁻¹.val) u) ↔ InV E u := by
  refine ⟨fun H => ?_, fun H => ?_⟩
  · have := mem_adelicLattice_add_mulVec (A := 0) (fun V t _ i j => by simpa using valuation_entry_le_one_of_mem_Kx (hh V) i j) H
    rwa [adelic_mulVec_mulVec_inv_cancel, zero_add] at this
  · have := mem_adelicLattice_add_mulVec (A := 0) (M := fun V => (h V)⁻¹.val) (fun V t _ i j => by
      rw [Finsupp.zero_apply, neg_zero, zpow_zero]; exact valuation_entry_le_one_of_mem_Kx (inv_mem (hh V)) i j) H
    rwa [zero_add] at this

theorem section_count_integral_holds : RiemannRochForAdelicFamily → CuspFormsFiniteSupport → SingularTermsVanish → I0 := by
  intro rr fs sg ka K Om _ _ _ _ gen K0 om ψ k fr N d φ hφ hk
  have := fr.1
  have := fr.2.2.1
  have hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K := FunctionFieldLFunctionRoots.base_holds ka K fr.2.1
  obtain ⟨V⟩ := nonempty_places_of_isFunField fr.2.1 hB
  have hV : (1 : ℤ) ≤ V.deg := by exact_mod_cast (hB.2.2.2.2.2.2.1 V).1
  have hk' : (2 : ℤ) ≤ k := by exact_mod_cast hk
  have hS := fs ka K Om gen K0 om ψ k fr N d
  choose! A hA using fun (g : Fam ka K k) (hg : IsAdelicFamily g) => exists_section_count_eq_one hB (ad_dv_of_ad hg)
  obtain ⟨M, hM⟩ := (hS.image fun c => A (Quot.out c)).bddAbove
  obtain ⟨E, e1, e2⟩ : ∃ E : B.HDiv ka K, (M + (K0 - E)).deg < 0 ∧ k * (E.deg + 1 - gen) - d ≠ 0 := by
    have a : ∀ n : ℤ, B.HDiv.deg (Finsupp.single V n) = n * V.deg := fun n => by simp [B.HDiv.deg]
    have b : ∀ n : ℤ, B.HDiv.deg (M + (K0 - (M + K0 - Finsupp.single V n))) = n * V.deg := fun n => by
      rw [← a]; congr 1; abel
    by_contra! H
    have p := H (M + K0 - Finsupp.single V (-1)) (by rw [b]; omega)
    have q := H (M + K0 - Finsupp.single V (-2)) (by rw [b]; omega)
    have s : ∀ X Y : B.HDiv ka K, (X - Y).deg = X.deg - Y.deg := (B.degHom ka K).map_sub
    rw [s, a] at p q
    nlinarith
  let e : Matrix (Fin k) (Fin 1) K ≃ (Fin k → K) := ⟨fun y i => y i 0, fun y => Matrix.of fun i _ => y i,
    fun y => by ext i j; rw [Subsingleton.elim j 0]; rfl, fun _ => rfl⟩
  let Z : Fam ka K k → Set (Fin k → K) := fun g => {y | InV E (mv (fun V => (g V)⁻¹.val) (cV y))}
  have fin : ∀ g, IsAdelicFamily g → (Z g).Finite := fun g hg => by
    obtain ⟨d', hd, -⟩ := ((adelic_group_properties_holds ka K Om gen K0 om ψ k fr).1 g g hg hg).2.1
    exact Nat.finite_of_card_ne_zero (rr ka K Om gen K0 om ψ k fr g d' E hg hd).1
  have e0 : ∀ y, e y = 0 ↔ y = 0 := fun y => e.apply_eq_iff_eq (y := 0)
  have H := sg ka K Om gen K0 om ψ k fr N d φ 1 (fun y g => if e y ∈ Z g \ {0} then 1 else 0) hφ
    (fun y g h => ⟨fun z => by simp [(e0 y).2 z] at h, (Matrix.rank_le_width y).trans_lt hk⟩) fun g hg =>
      ⟨((fin g hg).preimage e.injective.injOn).subset fun y hy => by
        by_contra c
        exact hy (if_neg fun r => c r.1), fun y y' x h _ hh hy => by
        refine if_congr (and_congr ?_ (not_congr ?_)) rfl rfl
        · refine Iff.trans (iff_of_eq (congrArg (InV E) ?_)) (mem_lattice_mulVec_integral_iff (fun W => (hh W).1) E _)
          funext i W
          have : ((x W * g W * h W)⁻¹.val * y') i 0 = ((h W)⁻¹.val * ((g W)⁻¹.val * y)) i 0 := by
            rw [hy W, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, ← Units.val_mul]
            congr 3
            group
          exact this
        · rw [Set.mem_singleton_iff, Set.mem_singleton_iff, e0, e0, hy V]
          refine ⟨fun z => ?_, fun z => by rw [z, Matrix.mul_zero]⟩
          have := congrArg (fun w => (x V)⁻¹.val * w) z
          simpa only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_zero] using this⟩
  have q1 : (1 : ℚ) < Nat.card ka := by exact_mod_cast Finite.one_lt_card
  have C0 : (((Nat.card ka : ℚ) ^ (k * (E.deg + 1 - gen) - d) - 1 : ℚ) : Om) ≠ 0 := by
    rw [Rat.cast_ne_zero, sub_ne_zero]
    exact fun r => e2 ((zpow_eq_one_iff_right₀ (by positivity) q1.ne').1 r)
  refine (mul_eq_zero.1 (Eq.trans ?_ H)).resolve_left C0
  unfold DegreeClassIntegral
  rw [mul_finsum]
  refine finsum_congr fun c => ?_
  rw [finsum_eq_if, finsum_eq_if, mul_ite, mul_zero]
  refine ite_congr rfl (fun hc => ?_) fun _ => rfl
  beta_reduce
  by_cases z : φ (Quot.out c) = 0
  · simp [z]
  have r := (rr ka K Om gen K0 om ψ k fr _ d E hc.1 hc.2).2.1
  rw [hA _ hc.1 M _ (hM ⟨c, ⟨hc.1, hc.2, φ, hφ, z⟩, rfl⟩) e1, Nat.cast_one, mul_one] at r
  have s : h0 (Quot.out c) E = (Z (Quot.out c) \ {0}).ncard + 1 :=
    (Set.ncard_diff_singleton_add_one (mulVec_inv_zero_mem_adelicLattice _ _) (fin _ hc.1)).symm
  have f := (fin _ hc.1).diff (t := {0})
  rw [← r, s, finsum_comp_equiv e (f := fun y => if y ∈ Z (Quot.out c) \ {0} then (1 : Om) else 0),
    finsum_eq_sum_of_support_subset (s := f.toFinset) _ (fun y hy => by
      by_contra c
      exact hy (if_neg fun r => c (f.mem_toFinset.2 r))),
    Finset.sum_congr rfl fun y hy => if_pos (f.mem_toFinset.1 hy), Set.ncard_eq_toFinset_card _ f]
  simp only [Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring
end PadicSections.G.FunctionFieldLanglands.B2
