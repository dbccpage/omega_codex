import Gln.ArtinConjecture.GaloisFields.LFunctions.Insertion.Statement
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LegInsertion
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

lemma mul_finsum' {α : Type*} (s : ℂ) (f : α → ℂ) : s * ∑ᶠ x, f x = ∑ᶠ x, s * f x :=
  mul_finsum f s

lemma mul_finsumP (p : Prop) (s x : ℂ) : s * ∑ᶠ (_ : p), x = ∑ᶠ (_ : p), s * x := by
  rw [finsum_eq_if, finsum_eq_if]; split_ifs <;> simp

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

lemma nu_smul (σ : ℝ) (s : ℂ) (Φ : List (Ptc B) → ℂ) :
    W.nu c i σ (fun cf => s * Φ cf) = s * W.nu c i σ Φ := by
  unfold TowerWithFamilies.nu
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show ∀ x y : ℂ, s * (x * y) = x * (s * y) from fun x y => by ring]
  congr 1
  rw [mul_finsum']
  refine finsum_congr fun π => ?_
  rw [mul_finsumP]
  refine finsum_congr fun _ => ?_
  rw [← integral_const_mul]
  congr 1; funext t; ring

lemma nu_congr (σ : ℝ) {Φ Ψ : List (Ptc B) → ℂ}
    (h : ∀ cf : List (Ptc B), (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = σ ∧ |ξ.2.im| ≤ 3 * W.H c i) → Φ cf = Ψ cf) :
    W.nu c i σ Φ = W.nu c i σ Ψ := by
  unfold TowerWithFamilies.nu
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  refine finsum_congr fun π => finsum_congr fun hπ => ?_
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun t ht => ?_
  congr 1
  apply h
  intro ξ hξ
  obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).1 hξ
  refine ⟨hπ.1 a, by simp, ?_⟩
  have := ht a (Set.mem_univ _)
  simp only [Set.mem_Icc] at this
  simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, zero_add]
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

def OnL (gs : List (Grp B)) : Prop :=
  ∀ g ∈ gs, g.1.re = 4 * W.ι i ∧ ∀ ξ ∈ g.2, W.Pool c i ξ.1 ∧ ξ.2.re = W.ι i ∧ |ξ.2.im| ≤ 3 * W.H c i

lemma aux_congr (e₂ : ℝ) : ∀ (n : ℕ) {Φ Ψ : List (Grp B) → ℂ}, (∀ gs, OnL W c i gs → Φ gs = Ψ gs) →
    aux W c i e₂ n Φ = aux W c i e₂ n Ψ
  | 0, Φ, Ψ, h => h [] (by simp [OnL])
  | n + 1, Φ, Ψ, h => by
    simp only [aux]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    congr 1
    refine nu_congr W c i _ fun cf hcf => aux_congr e₂ n fun gs hgs => h _ ?_
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact ⟨by simp, hcf⟩
    · exact hgs g hg

lemma aux_smul (e₂ : ℝ) (s : ℂ) : ∀ (n : ℕ) (Φ : List (Grp B) → ℂ),
    aux W c i e₂ n (fun gs => s * Φ gs) = s * aux W c i e₂ n Φ
  | 0, Φ => rfl
  | n + 1, Φ => by
    simp only [aux]
    simp_rw [aux_smul e₂ s n, nu_smul]
    simp_rw [mul_left_comm _ s, integral_const_mul]
    ring

end ArtinGaloisProofs.LegInsertion
