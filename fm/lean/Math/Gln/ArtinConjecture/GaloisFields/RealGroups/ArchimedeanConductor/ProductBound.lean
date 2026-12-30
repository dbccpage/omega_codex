import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanConductor.CapelliWordBound
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArchimedeanPolynomial
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AutomorphicHeckeAnalysis.L4
open DworkFamily.St (Fld)
variable {k : Fld} [NumberField k]

theorem one_le_mprod (s : Multiset ℂ) : 1 ≤ (s.map fun z => 1 + ‖z‖).prod := by
  have := Multiset.prod_map_le_prod_map₀ (s := s) (fun _ => (1 : ℝ)) (fun z => 1 + ‖z‖)
    (fun _ _ => zero_le_one) (fun z _ => by simp only [le_add_iff_nonneg_right]; exact norm_nonneg z)
  simpa using this

theorem le_mprod {s : Multiset ℂ} {w : ℂ} (hw : w ∈ s) : 1 + ‖w‖ ≤ (s.map fun z => 1 + ‖z‖).prod := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hw
  rw [Multiset.map_cons, Multiset.prod_cons]
  exact le_mul_of_one_le_right (by positivity) (one_le_mprod t)

theorem fin_single_le {ι : Type} [Fintype ι] (x : ι → ℝ) (h : ∀ i, 1 ≤ x i) (i : ι) : x i ≤ ∏ j, x j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have : (1 : ℝ) ≤ ∏ j ∈ Finset.univ.erase i, x j := by
    calc (1 : ℝ) = ∏ j ∈ Finset.univ.erase i, (1 : ℝ) := by rw [Finset.prod_const_one]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun j _ => h j)
  exact le_mul_of_one_le_right (by linarith [h i]) this

theorem one_le_fprod {ι : Type} (s : Finset ι) (x : ι → ℝ) (h : ∀ i, 1 ≤ x i) : 1 ≤ ∏ j ∈ s, x j := by
  calc (1 : ℝ) = ∏ j ∈ s, (1 : ℝ) := by rw [Finset.prod_const_one]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun j _ => h j)

theorem norm_multiset_sum_le_card_mul (s : Multiset ℂ) (B : ℝ) (h : ∀ w ∈ s, ‖w‖ ≤ B) : ‖s.sum‖ ≤ s.card * B := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have h1 := h a (Multiset.mem_cons_self a s)
    have h2 := ih fun w hw => h w (Multiset.mem_cons_of_mem hw)
    push_cast
    calc ‖a + s.sum‖ ≤ ‖a‖ + ‖s.sum‖ := norm_add_le _ _
      _ ≤ B + s.card * B := add_le_add h1 h2
      _ = _ := by ring

def Aof (g : RamanujanSelberg.Form k) : ℝ := ∏ τ, ((formInfinitesimalCharacter g τ).map fun z => 1 + ‖z‖).prod

theorem one_le_Aof (g : RamanujanSelberg.Form k) : 1 ≤ Aof g := one_le_fprod _ _ fun τ => one_le_mprod _

theorem le_Aof {g : RamanujanSelberg.Form k} {τ : k →+* ℂ} {w : ℂ} (hw : w ∈ formInfinitesimalCharacter g τ) : 1 + ‖w‖ ≤ Aof g :=
  (le_mprod hw).trans (fin_single_le (fun τ => ((formInfinitesimalCharacter g τ).map fun z => 1 + ‖z‖).prod) (fun τ => one_le_mprod _) τ)

theorem card_infinitesimalChar_eq (hT : Tree) (f : RamanujanSelberg.Form k) (hs : ArtinGalois.Aut.Sph f.φ) (τ : k →+* ℂ) : (formInfinitesimalCharacter f τ).card = f.n := by
  obtain ⟨π, hu, hl⟩ := ArtinGaloisProofs.a12_l1d.down_form f
  rw [ArtinGaloisProofs.a12_l1d.infinitesimalChar_eq_of_link hT f hs π hu hl τ, RegularReciprocity.RegularAlgebraicWeight.infCard k f.n π f.pos τ]

theorem d_pos : 0 < Fintype.card (k →+* ℂ) := by
  rw [NumberField.Embeddings.card]
  exact Module.finrank_pos

theorem per_form (hT : Tree) (f g : RamanujanSelberg.Form k) (hf : IsNormalizedForm f) (t : ℝ) (R : ℕ) (hR : f.n ≤ R)
    (h : ∀ τ, formInfinitesimalCharacter g τ = (formInfinitesimalCharacter f τ).map (· + (t : ℂ) * I)) :
    archimedeanConductor f * (1 + |t|) ≤ (2 * Aof g) ^ (R * Fintype.card (k →+* ℂ) + 1) := by
  set d := Fintype.card (k →+* ℂ)
  have hcard : ∀ τ, (formInfinitesimalCharacter f τ).card = f.n := card_infinitesimalChar_eq hT f hf.1
  have hA1 := one_le_Aof g
  have hwA : ∀ τ, ∀ w ∈ formInfinitesimalCharacter g τ, ‖w‖ ≤ Aof g := fun τ w hw => by linarith [le_Aof hw]
  have ht : |t| ≤ Aof g := by
    have hsum : ∑ τ, (formInfinitesimalCharacter g τ).sum = ((f.n * d : ℕ) : ℂ) * ((t : ℂ) * I) := by
      simp only [h, Multiset.sum_map_add, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate,
        nsmul_eq_mul, Finset.sum_add_distrib, hf.2, zero_add, hcard, Finset.sum_const, Finset.card_univ]
      push_cast
      ring
    have hle : ‖∑ τ, (formInfinitesimalCharacter g τ).sum‖ ≤ ((f.n * d : ℕ) : ℝ) * Aof g := by
      calc _ ≤ ∑ τ, ‖(formInfinitesimalCharacter g τ).sum‖ := norm_sum_le _ _
        _ ≤ ∑ τ, ((formInfinitesimalCharacter g τ).card * Aof g) := Finset.sum_le_sum fun τ _ => norm_multiset_sum_le_card_mul _ _ (hwA τ)
        _ = _ := by
          simp only [h, Multiset.card_map, hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          push_cast
          ring
    rw [hsum, norm_mul, Complex.norm_natCast, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs] at hle
    have hpos : (0 : ℝ) < ((f.n * d : ℕ) : ℝ) := by
      have := f.pos
      have := d_pos (k := k)
      positivity
    exact le_of_mul_le_mul_left hle hpos
  have hz : ∀ τ, ∀ z ∈ formInfinitesimalCharacter f τ, 1 + ‖z‖ ≤ 2 * Aof g := fun τ z hz => by
    have hw : z + (t : ℂ) * I ∈ formInfinitesimalCharacter g τ := by
      rw [h τ]
      exact Multiset.mem_map_of_mem _ hz
    have h1 : ‖z‖ ≤ ‖z + (t : ℂ) * I‖ + |t| := by
      have := norm_sub_le (z + (t : ℂ) * I) ((t : ℂ) * I)
      rw [add_sub_cancel_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at this
      exact this
    linarith [le_Aof hw]
  have hcond : archimedeanConductor f ≤ (2 * Aof g) ^ (f.n * d) := by
    unfold archimedeanConductor
    calc _ ≤ ∏ τ, ((formInfinitesimalCharacter f τ).map fun _ => 2 * Aof g).prod :=
          Finset.prod_le_prod₀ (fun τ _ => Multiset.prod_nonneg fun x hx => by
              obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hx
              positivity)
            (fun τ _ => Multiset.prod_map_le_prod_map₀ _ _ (fun z _ => by positivity) (hz τ))
      _ = _ := by
        simp only [Multiset.map_const', Multiset.prod_replicate, hcard, Finset.prod_const, Finset.card_univ]
        rw [← pow_mul]
  have h2A : (1 : ℝ) ≤ 2 * Aof g := by linarith
  calc archimedeanConductor f * (1 + |t|) ≤ (2 * Aof g) ^ (f.n * d) * (2 * Aof g) :=
        mul_le_mul hcond (by linarith) (by positivity) (by positivity)
    _ = (2 * Aof g) ^ (f.n * d + 1) := by rw [pow_succ]
    _ ≤ _ := pow_le_pow_right₀ h2A (Nat.add_le_add_right (Nat.mul_le_mul_right d hR) 1)

theorem prod_bound {m : ℕ} {ι : Type} [Fintype ι] (A : ι → ℝ) (hA : ∀ i, 1 ≤ A i) (e : Fin m → ι)
    (he : Function.Injective e) (y : Fin m → ℝ) (hy0 : ∀ a, 0 ≤ y a) (K R : ℕ)
    (hy : ∀ a, y a ≤ (2 * A (e a)) ^ K) (hm : m ≤ R) : ∏ a, y a ≤ 2 ^ (R * K) * (∏ i, A i) ^ K := by
  have hA0 : ∀ i, 0 ≤ A i := fun i => by linarith [hA i]
  have himg : ∏ a, A (e a) ≤ ∏ i, A i := by
    rw [show ∏ a, A (e a) = ∏ i ∈ Finset.univ.map ⟨e, he⟩, A i from (Finset.prod_map Finset.univ ⟨e, he⟩ A).symm,
      ← Finset.prod_mul_prod_compl (Finset.univ.map ⟨e, he⟩) A]
    exact le_mul_of_one_le_right (Finset.prod_nonneg fun i _ => hA0 i) (one_le_fprod _ _ hA)
  calc ∏ a, y a ≤ ∏ a, (2 * A (e a)) ^ K := Finset.prod_le_prod₀ (fun a _ => hy0 a) (fun a _ => hy a)
    _ = 2 ^ (m * K) * (∏ a, A (e a)) ^ K := by
        simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_pow]
        rw [← pow_mul, mul_comm K m]
    _ ≤ 2 ^ (R * K) * (∏ i, A i) ^ K :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right K hm))
          (pow_le_pow_left₀ (Finset.prod_nonneg fun a _ => hA0 _) himg K)
          (pow_nonneg (Finset.prod_nonneg fun a _ => hA0 _) _) (by positivity)

end ArtinGaloisProofs.ArchimedeanPolynomial
