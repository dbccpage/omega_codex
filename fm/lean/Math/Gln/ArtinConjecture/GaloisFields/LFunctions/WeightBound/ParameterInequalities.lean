import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightBound.GammaUpperBound
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex Filter Topology Set
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_wt
open ArtinGalois.PW DworkFamily.St ArtinGalois.FieldTowers

theorem mprod_le_pow {α : Type} (M : Multiset α) (f : α → ℝ) (b : ℝ) (hf0 : ∀ x ∈ M, 0 ≤ f x)
    (hb : ∀ x ∈ M, f x ≤ b) : (M.map f).prod ≤ b ^ Multiset.card M := by
  calc (M.map f).prod ≤ (M.map fun _ => b).prod := Multiset.prod_map_le_prod_map₀ f _ hf0 hb
    _ = b ^ Multiset.card M := by rw [Multiset.map_const', Multiset.prod_replicate]

theorem mprod_le_one {α : Type} (M : Multiset α) (f : α → ℝ) (hf0 : ∀ x ∈ M, 0 ≤ f x)
    (hf1 : ∀ x ∈ M, f x ≤ 1) : (M.map f).prod ≤ 1 := by
  have := mprod_le_pow M f 1 hf0 hf1
  rwa [one_pow] at this

theorem mprod_nonneg {α : Type} (M : Multiset α) (f : α → ℝ) (hf0 : ∀ x ∈ M, 0 ≤ f x) : 0 ≤ (M.map f).prod :=
  Multiset.prod_nonneg fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    exact hf0 x hx

theorem prod_map_product_le_prod_map_of_mem (L : Multiset ℤ) (P : Multiset (ℤ × ℂ)) (c : ℤ × ℂ) (hc : c ∈ P) (f : ℤ × ℤ × ℂ → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) : ((L ×ˢ P).map f).prod ≤ (L.map fun l => f (l, c)).prod := by
  have e : (L ×ˢ P) = L.bind fun l => P.map (Prod.mk l) := rfl
  rw [e, Multiset.map_bind, Multiset.prod_bind]
  apply Multiset.prod_map_le_prod_map₀
  · intro l _; exact mprod_nonneg _ _ (fun y _ => hf0 _)
  · intro l _
    rw [Multiset.map_map, ← Multiset.cons_erase hc, Multiset.map_cons, Multiset.prod_cons]
    calc f (l, c) * ((P.erase c).map (f ∘ Prod.mk l)).prod ≤ f (l, c) * 1 :=
          mul_le_mul_of_nonneg_left (mprod_le_one _ _ (fun y _ => hf0 _) (fun y _ => hf1 _)) (hf0 _)
      _ = f (l, c) := mul_one _

theorem prod_le_single_of_le_one {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → ℝ) (i : ι) (h0 : ∀ j, 0 ≤ g j) (h1 : ∀ j, g j ≤ 1) :
    ∏ j, g j ≤ g i := by
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i)]
  calc g i * ∏ j ∈ Finset.univ.erase i, g j ≤ g i * 1 :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun j _ => h0 j) (fun j _ => h1 j)) (h0 i)
    _ = g i := mul_one _

section gam
variable {k : Fld} [NumberField k] [IsCMField k]

def ArchimedeanParameterProduct (P : InfinitePlace k → Multiset (ℤ × ℂ)) : ℝ :=
  ∏ w, ((P w).map fun c => (1 + ‖c.2 + (c.1 : ℂ) / 2‖) * (1 + ‖c.2 - (c.1 : ℂ) / 2‖)).prod
def ParameterMaxNorm (s : ℂ) (c : ℤ × ℂ) : ℝ := max |(c.1 : ℝ)| ‖s + c.2‖

theorem weight_bound (Tw : Tower2 k) : ∃ L : ℕ, ∀ w : InfinitePlace k, ∀ l ∈ Tw.l w.embedding, |(l : ℝ)| ≤ L := by
  refine ⟨∑ w : InfinitePlace k, ((Tw.l w.embedding).map Int.natAbs).sum, fun w l hl => ?_⟩
  have h1 : |(l : ℝ)| = ((l.natAbs : ℕ) : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [h1]
  have h2 : l.natAbs ≤ ((Tw.l w.embedding).map Int.natAbs).sum :=
    Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hl)
  have h3 : ((Tw.l w.embedding).map Int.natAbs).sum ≤ ∑ w : InfinitePlace k, ((Tw.l w.embedding).map Int.natAbs).sum :=
    Finset.single_le_sum (f := fun w : InfinitePlace k => ((Tw.l w.embedding).map Int.natAbs).sum)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
  exact_mod_cast h2.trans h3

theorem s_le_max (S : Multiset (ℤ × ℂ)) (hS : S ≠ 0) (hsum : (S.map Prod.snd).sum = 0) (s : ℂ) (Y : ℝ)
    (hY : ∀ c ∈ S, ‖s + c.2‖ ≤ Y) : ‖s‖ ≤ Y := by
  have e : (S.map fun c => s + c.2).sum = (Multiset.card S : ℂ) * s := by
    rw [Multiset.sum_map_add, hsum, add_zero, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
  have h1 : ‖(S.map fun c => s + c.2).sum‖ ≤ (Multiset.card S : ℝ) * Y := by
    refine (norm_multiset_sum_le _).trans ?_
    rw [Multiset.map_map]
    have := Multiset.sum_map_le_sum_map (fun c : ℤ × ℂ => ‖s + c.2‖) (fun _ => Y) hY
    rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] at this
    exact this
  rw [e, norm_mul, Complex.norm_natCast] at h1
  have hc : (0 : ℝ) < Multiset.card S := by exact_mod_cast Multiset.card_pos.mpr hS
  exact le_of_mul_le_mul_left h1 hc
end gam
end ArtinGaloisProofs.a12_wt
