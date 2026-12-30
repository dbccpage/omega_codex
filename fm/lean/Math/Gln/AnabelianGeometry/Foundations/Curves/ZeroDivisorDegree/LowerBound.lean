import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.Main
import Gln.AnabelianGeometry.Foundations.Curves.Sieve.Basic
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.EffectiveDivisors
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.DivisorSums
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTower.QuotientsRegularOffPlace
import Gln.AnabelianGeometry.Foundations.FieldTheory.TsenTheorem.NormMain
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.TranscendenceDegree

noncomputable section
open scoped Classical
open Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open PadicSections.B

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def divisorPosPart (D : B.HDiv ka K) : B.HDiv ka K := D.filter (fun x => 0 < D x)

theorem divisorPosPart_apply (D : B.HDiv ka K) (V : B.HPlace ka K) :
    divisorPosPart D V = if 0 < D V then D V else 0 := by
  unfold divisorPosPart; rw [Finsupp.filter_apply]

theorem divisorPosPart_nonneg (D : B.HDiv ka K) (V : B.HPlace ka K) : 0 ≤ divisorPosPart D V := by
  rw [divisorPosPart_apply]; split_ifs with h <;> omega

theorem divisorPosPart_deg (D : B.HDiv ka K) :
    (divisorPosPart D).deg = ∑ x ∈ D.support.filter (fun x => 0 < D x), D x * (x.deg : ℤ) := by
  unfold B.HDiv.deg divisorPosPart
  rw [Finsupp.sum, Finsupp.support_filter]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [Finsupp.filter_apply, if_pos (Finset.mem_filter.1 hx).2]

def placeSubalgebra (V : B.HPlace ka K) : Subalgebra ka K :=
  { V.1.toSubring.toSubsemiring with algebraMap_mem' := V.2.1 }

theorem exists_ne_zero_isIntegral_mul_adjoin (t : K) {z : K}
    (hz : IsIntegral (IntermediateField.adjoin ka ({t} : Set K)) z) :
    ∃ y : Algebra.adjoin ka ({t} : Set K), y ≠ 0 ∧
      IsIntegral (Algebra.adjoin ka ({t} : Set K)) ((y : K) * z) := by
  have h1 : IsAlgebraic (IntermediateField.adjoin ka ({t} : Set K)) z := hz.isAlgebraic
  have h2 : IsAlgebraic (Algebra.adjoin ka ({t} : Set K)) z :=
    (IsFractionRing.isAlgebraic_iff (Algebra.adjoin ka ({t} : Set K))
      (IntermediateField.adjoin ka ({t} : Set K)) K).2 h1
  obtain ⟨y, hy, hi⟩ := h2.exists_integral_multiple
  exact ⟨y, hy, by simpa [Algebra.smul_def] using hi⟩

theorem linearIndependent_pow_of_transcendental_fin {A : Type} [CommRing A] [Algebra ka A] (x : A) (hx : Transcendental ka x)
    (m : ℕ) : LinearIndependent ka (fun i : Fin m => x ^ (i : ℕ)) := by
  have h := (Polynomial.basisMonomials ka).linearIndependent
  have hinj : Function.Injective (Polynomial.aeval (R := ka) x) :=
    (transcendental_iff_injective).1 hx
  have h2 := h.map' (Polynomial.aeval (R := ka) x).toLinearMap (LinearMap.ker_eq_bot.2 hinj)
  have h3 := h2.comp (fun i : Fin m => (i : ℕ)) Fin.val_injective
  have he : (fun i : Fin m => x ^ (i : ℕ)) =
      ((Polynomial.aeval (R := ka) x).toLinearMap ∘ (Polynomial.basisMonomials ka)) ∘
        (fun i : Fin m => (i : ℕ)) := by
    funext i
    simp [Polynomial.coe_basisMonomials]
  rw [he]; exact h3

theorem valuation_inv_eq_unif_zpow_neg (D : B.HDiv ka K) {u : K} (hD : B.IsDivOf ka K u D) (V : B.HPlace ka K) {t : K}
    (ht : B.IsUnif V t) : V.1.valuation u⁻¹ = V.1.valuation t ^ (-(D V)) := by
  rw [map_inv₀, hD V t ht, zpow_neg]

theorem inv_mem_of_divisor_nonpos (D : B.HDiv ka K) {u : K} (hD : B.IsDivOf ka K u D) (V : B.HPlace ka K)
    {t : K} (ht : B.IsUnif V t) (hV : D V ≤ 0) : u⁻¹ ∈ V.1 := by
  rw [← V.1.valuation_le_one_iff, valuation_inv_eq_unif_zpow_neg D hD V ht]
  have h := UltralimitFunctionField.zpow_le_zpow_of_lt_one_of_ge (Voc_unif_ne_zero V ht) ht.1 (m := -(D V)) (n := 0) (by omega)
  rwa [zpow_zero] at h

theorem inL_divisorPosPart_inv (D : B.HDiv ka K) {u : K} (hD : B.IsDivOf ka K u D) :
    B.InL (divisorPosPart D) u⁻¹ := by
  intro V t ht
  rw [valuation_inv_eq_unif_zpow_neg D hD V ht]
  apply UltralimitFunctionField.zpow_le_zpow_of_lt_one_of_ge (Voc_unif_ne_zero V ht) ht.1
  rw [divisorPosPart_apply]; split_ifs <;> omega

theorem exists_inL_smul_divisorPosPart_of_isIntegral (D : B.HDiv ka K) {u : K} (hD : B.IsDivOf ka K u D)
    (hdiv : ∀ f : K, f ≠ 0 → ∃ E : B.HDiv ka K, B.IsDivOf ka K f E) {f : K}
    (hf : IsIntegral (Algebra.adjoin ka ({u⁻¹} : Set K)) f) :
    ∃ N : ℕ, B.InL ((N : ℤ) • divisorPosPart D) f := by
  by_cases hf0 : f = 0
  · exact ⟨0, fun V t _ => by rw [hf0, map_zero]; exact zero_le⟩
  obtain ⟨E, hE⟩ := hdiv f hf0
  refine ⟨∑ V ∈ D.support, (E V).natAbs, fun V t ht => ?_⟩
  have h0 := Voc_unif_ne_zero V ht
  rw [Finsupp.smul_apply, smul_eq_mul, divisorPosPart_apply]
  split_ifs with hpos
  · rw [hE V t ht]
    apply UltralimitFunctionField.zpow_le_zpow_of_lt_one_of_ge h0 ht.1
    have hmem : V ∈ D.support := Finsupp.mem_support_iff.2 (ne_of_gt hpos)
    have hle : (E V).natAbs ≤ ∑ V ∈ D.support, (E V).natAbs :=
      Finset.single_le_sum (f := fun V => (E V).natAbs) (fun _ _ => Nat.zero_le _) hmem
    have h1 : ((E V).natAbs : ℤ) ≤ ((∑ V ∈ D.support, (E V).natAbs : ℕ) : ℤ) := by exact_mod_cast hle
    have h2 : -(E V) ≤ ((E V).natAbs : ℤ) := by omega
    set N : ℤ := ((∑ V ∈ D.support, (E V).natAbs : ℕ) : ℤ)
    have h3 : 0 ≤ N := by positivity
    nlinarith
  · rw [mul_zero, neg_zero, zpow_zero]
    apply (V.1.valuation_le_one_iff _).2
    have hb : u⁻¹ ∈ V.1 := inv_mem_of_divisor_nonpos D hD V ht (by omega)
    apply QuotientRegularOffPlace.memW V.1 ?_ hf
    intro r
    exact (Algebra.adjoin_le (S := placeSubalgebra V) (Set.singleton_subset_iff.2 hb)) r.2

theorem finrank_sections_le_deg_add_one (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {g : ℤ} {K0 : B.HDiv ka K}
    {om : (B.HPlace ka K → K) →ₗ[ka] ka} (hW : FunctionFieldLFunctionRoots.WeilDifferentialData ka K g K0 om) (E : B.HDiv ka K)
    (hE : ∀ V, 0 ≤ E V) : (Module.finrank ka (B.LSp E) : ℤ) ≤ E.deg + 1 := by
  have h1 := hW.2.2.2.2.2.2.2 E
  have h2 := hW.2.2.2.2.2.2.2 0
  have hd0 : (0 : B.HDiv ka K).deg = 0 := by simp [B.HDiv.deg]
  rw [hd0, sub_zero, hB.2.2.2.1] at h2
  have := hB.2.1 K0
  have h3 : Module.finrank ka (B.LSp (K0 - E)) ≤ Module.finrank ka (B.LSp K0) :=
    Submodule.finrank_mono (UltralimitFunctionField.riemannRochSpace_mono_divisor (fun V => by
      rw [Finsupp.sub_apply]; linarith [hE V]))
  have h4 : ((Module.finrank ka (B.LSp (K0 - E)) : ℕ) : ℤ) ≤ (Module.finrank ka (B.LSp K0) : ℤ) := by
    exact_mod_cast h3
  push_cast at h2
  linarith

theorem inL_smul_divisorPosPart_inv_pow (D : B.HDiv ka K) {u : K} (hD : B.IsDivOf ka K u D) (i : ℕ) :
    B.InL ((i : ℤ) • divisorPosPart D) (u⁻¹ ^ i) := by
  induction i with
  | zero => intro V t _; simp
  | succ i ih =>
    have h := RiemannRochSpaceMul.inL_mul ih (inL_divisorPosPart_inv D hD)
    rw [pow_succ]
    convert h using 1
    push_cast; rw [add_smul, one_smul]

theorem adjoin_inv_sub_algebraMap_eq (a : K) (c : ka) :
    IntermediateField.adjoin ka ({(a - algebraMap ka K c)⁻¹} : Set K) =
      IntermediateField.adjoin ka ({a} : Set K) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (sub_mem (IntermediateField.mem_adjoin_simple_self ka a)
      (IntermediateField.algebraMap_mem _ c))
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h1 : a = ((a - algebraMap ka K c)⁻¹)⁻¹ + algebraMap ka K c := by rw [inv_inv]; ring
    have h2 : ((a - algebraMap ka K c)⁻¹)⁻¹ + algebraMap ka K c ∈
        IntermediateField.adjoin ka ({(a - algebraMap ka K c)⁻¹} : Set K) :=
      add_mem (inv_mem (IntermediateField.mem_adjoin_simple_self ka _))
        (IntermediateField.algebraMap_mem _ c)
    rwa [← h1] at h2

theorem transcendental_inv_sub_algebraMap (a : K) (hta : Transcendental ka a) (c : ka) :
    Transcendental ka (a - algebraMap ka K c)⁻¹ := by
  intro h
  apply hta
  have h1 : a = ((a - algebraMap ka K c)⁻¹)⁻¹ + algebraMap ka K c := by rw [inv_inv]; ring
  rw [h1]
  exact h.inv.add (isAlgebraic_algebraMap c)

theorem finrank_adjoin_le_deg_divisorPosPart [Finite ka] (hK : B.IsFunField ka K) (a : K) (hta : Transcendental ka a) (c : ka)
    (D : B.HDiv ka K) (hD : B.IsDivOf ka K (a - algebraMap ka K c) D) :
    (Module.finrank (IntermediateField.adjoin ka ({a} : Set K)) K : ℤ) ≤ (divisorPosPart D).deg := by
  have hB := FunctionFieldLFunctionRoots.base_holds ka K hK
  obtain ⟨g, K0, om, hW⟩ := FunctionFieldLFunctionRoots.weilDifferentialExists_holds FunctionFieldLFunctionRoots.base_holds ka K hK
  have hfdA : FiniteDimensional (IntermediateField.adjoin ka ({a} : Set K)) K :=
    UnramifiedCoverNorm.finiteDimensional_adjoin_simple_of_isAlgebraic ka K a hK.1 (AddLValEmbB.algOver hK a hta)
  rw [← adjoin_inv_sub_algebraMap_eq a c] at hfdA ⊢
  set u := a - algebraMap ka K c with hu
  set b := u⁻¹ with hbdef
  set F := IntermediateField.adjoin ka ({b} : Set K)
  set n := Module.finrank F K
  set P := divisorPosPart D
  set w := Module.finBasis F K
  choose y hy0 hyint using fun j => exists_ne_zero_isIntegral_mul_adjoin (ka := ka) b (IsIntegral.of_finite F (w j : K))
  choose N hN using fun j => exists_inL_smul_divisorPosPart_of_isIntegral D hD hB.2.2.2.2.1 (hyint j)
  set N0 : ℕ := ∑ j, N j
  have hd0 : 0 ≤ P.deg := by
    rw [divisorPosPart_deg]; exact Finset.sum_nonneg (fun x hx => by
      have := (Finset.mem_filter.1 hx).2; positivity)
  have hbF : b ∈ F := IntermediateField.mem_adjoin_simple_self ka b
  have hyF : ∀ j, (y j : K) ∈ F := fun j =>
    IntermediateField.algebra_adjoin_le_adjoin ka ({b} : Set K) (y j).2
  have hyF0 : ∀ j, (⟨(y j : K), hyF j⟩ : F) ≠ 0 := fun j h => hy0 j (by
    apply Subtype.ext; have h2 := congrArg Subtype.val h; simpa using h2)
  have hkey : ∀ m : ℕ, ((m + 1) * n : ℤ) ≤ ((m + N0 : ℕ) : ℤ) * P.deg + 1 := by
    intro m
    set E : B.HDiv ka K := ((m + N0 : ℕ) : ℤ) • P
    have hmem : ∀ p : Fin (m + 1) × Fin n, b ^ (p.1 : ℕ) * ((y p.2 : K) * w p.2) ∈ B.LSp E := by
      intro p
      apply mem_riemannRochSpace_iff_inL₃.2
      have h := RiemannRochSpaceMul.inL_mul (inL_smul_divisorPosPart_inv_pow D hD p.1) (hN p.2)
      refine UltralimitFunctionField.inRiemannRoch_mono_divisor (fun V => ?_) h
      have hP := divisorPosPart_nonneg D V
      have h1 : (p.1 : ℕ) ≤ m := Nat.lt_succ_iff.1 p.1.2
      have h2 : N p.2 ≤ N0 := Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ p.2)
      simp only [E, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      have h3 : ((p.1 : ℕ) : ℤ) + N p.2 ≤ ((m + N0 : ℕ) : ℤ) := by push_cast; omega
      nlinarith
    have hli : LinearIndependent ka (fun p : Fin (m + 1) × Fin n =>
        b ^ (p.1 : ℕ) * ((y p.2 : K) * w p.2)) := by
      have hb1 : LinearIndependent ka (fun i : Fin (m + 1) => (⟨b, hbF⟩ : F) ^ (i : ℕ)) :=
        linearIndependent_pow_of_transcendental_fin _ (by
          intro h; exact transcendental_inv_sub_algebraMap a hta c ((IntermediateField.isAlgebraic_iff).1 h)) _
      have hc1 := w.linearIndependent.units_smul (fun j => Units.mk0 _ (hyF0 j))
      have h := linearIndependent_smul hb1 hc1
      convert h using 1
      funext p
      simp [Algebra.smul_def, Units.smul_def]
    have := hB.2.1 E
    have hli2 : LinearIndependent ka (fun p : Fin (m + 1) × Fin n =>
        (⟨_, hmem p⟩ : B.LSp E)) := LinearIndependent.of_comp (B.LSp E).subtype hli
    have hc := hli2.fintype_card_le_finrank
    simp only [Fintype.card_prod, Fintype.card_fin] at hc
    have hl := finrank_sections_le_deg_add_one hB hW E (fun V => by
      simp only [E, Finsupp.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (divisorPosPart_nonneg D V))
    rw [FunctionFieldLFunctionRoots.divisor_deg_zsmul₄] at hl
    have : (((m + 1) * n : ℕ) : ℤ) ≤ (Module.finrank ka (B.LSp E) : ℤ) := by exact_mod_cast hc
    push_cast at this
    linarith
  by_contra hlt
  push Not at hlt
  have h := hkey (N0 * n + 1)
  push_cast at h
  have hn : (1 : ℤ) ≤ n := by linarith
  have h4 : P.deg ≤ (n : ℤ) - 1 := by linarith
  have h5 : ((N0 : ℤ) * n + 1 + N0) * P.deg ≤ ((N0 : ℤ) * n + 1 + N0) * ((n : ℤ) - 1) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  nlinarith
