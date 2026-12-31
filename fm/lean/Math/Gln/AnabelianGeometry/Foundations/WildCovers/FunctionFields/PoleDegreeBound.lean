import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.FunctionFields.PoleLemmas

universe u

namespace PadicSections
namespace Y

open PadicSections.B

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem deg_zero_divisor₂ : HDiv.deg (0 : HDiv k F) = 0 := (degHom k F).map_zero

theorem deg_add_divisor₃ (A B : HDiv k F) : HDiv.deg (A + B) = HDiv.deg A + HDiv.deg B :=
  (degHom k F).map_add A B

theorem divisor_deg_nsmul₆ (m : ℕ) (A : HDiv k F) : HDiv.deg (m • A) = m * HDiv.deg A := by
  show degHom k F (m • A) = m * degHom k F A
  rw [map_nsmul, nsmul_eq_mul]

theorem inL_of_le_of_inL₂ {A A' : HDiv k F} (h : A ≤ A') {f : F} (hf : InL A f) : InL A' f := by
  intro V t ht
  refine le_trans (hf V t ht) (zpow_le_zpow_right_of_le_one₀ ?_ (le_of_lt ht.1) ?_)
  · exact zero_lt_iff.2 (Voc_unif_ne_zero V ht)
  · exact neg_le_neg (h V)

theorem finrank_riemannRochSpace_le_deg_add_one (g : ℤ) (K : HDiv k F)
    (hfd : ∀ E : HDiv k F, FiniteDimensional k (LSp E))
    (hRR : ∀ E : HDiv k F,
      (Module.finrank k (LSp E) : ℤ) - Module.finrank k (LSp (K - E)) = HDiv.deg E + 1 - g)
    (hL0 : Module.finrank k (LSp (0 : HDiv k F)) = 1) (E : HDiv k F) {f : F} (hf0 : f ≠ 0)
    (hf : InL E f) : (Module.finrank k (LSp E) : ℤ) ≤ HDiv.deg E + 1 := by
  have h0 := hRR 0
  rw [hL0, sub_zero, deg_zero_divisor₂] at h0
  have hE := hRR E
  have hmap : ∀ a ∈ LSp (K - E), (LinearMap.mulLeft k f) a ∈ LSp K := by
    intro a ha
    rw [PadicSections.V.CPMove_mem] at ha ⊢
    have := PadicSections.V.CPMove_mul_mem hf ha
    rwa [sub_add_cancel] at this
  let φ := (LinearMap.mulLeft k f).restrict hmap
  have hinj : Function.Injective φ := by
    intro a b hab
    have := congrArg Subtype.val hab
    simp only [φ, LinearMap.restrict_apply, LinearMap.mulLeft_apply] at this
    exact Subtype.ext (mul_left_cancel₀ hf0 this)
  have := hfd K
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have : (Module.finrank k (LSp (K - E)) : ℤ) ≤ Module.finrank k (LSp K) := by exact_mod_cast hle
  push_cast at h0
  linarith

theorem riemannRochSpace_count_of_linearIndependent (g : ℤ) (K : HDiv k F)
    (hfd : ∀ E : HDiv k F, FiniteDimensional k (LSp E))
    (hRR : ∀ E : HDiv k F,
      (Module.finrank k (LSp E) : ℤ) - Module.finrank k (LSp (K - E)) = HDiv.deg E + 1 - g)
    (hL0 : Module.finrank k (LSp (0 : HDiv k F)) = 1)
    (Q : HPlace k F) (hQ : Q.deg = 1)
    (L : IntermediateField k F) (W : Submodule k F) (hWL : ∀ x ∈ W, x ∈ L) [FiniteDimensional k W]
    (r : ℕ) (hr : Module.finrank k W = r + 1) (D' : HDiv k F) (φ : F) (hφ : φ ≠ 0)
    (hW : ∀ x ∈ W, InL D' (x * φ))
    (n : ℕ) (c : Fin n → F) (hc : LinearIndependent L c) (C : HDiv k F) (hC : ∀ j, InL C (c j))
    (j₀ : Fin n) (m : ℕ) :
    ((m * r + 1 : ℕ) : ℤ) * n ≤ HDiv.deg C + m * HDiv.deg D' + 1 := by
  classical
  obtain ⟨A, hAc, hA⟩ := degreeOnePlaceValue_exists Q hQ W
  rw [hr] at hAc
  obtain ⟨B, hBc, hB⟩ := functionFields_lemma5 Q W A r hAc hA m
  choose p hp hvp using hB
  let P : B → F := fun b => p b.1 b.2
  have hPL : ∀ b, P b ∈ L := fun b => functionFields_lemma3 W L hWL m _ (hp b.1 b.2)
  have hP0 : ∀ b, P b ≠ 0 := fun b h => by
    have := hvp b.1 b.2
    simp only [P] at h
    rw [h, map_zero] at this
    exact b.1.ne_zero this.symm
  have hPind : LinearIndependent k P := functionFields_lemma2 Q P hP0 (by
    intro a b hab
    have h1 := hvp a.1 a.2
    have h2 := hvp b.1 b.2
    simp only [P] at hab
    rw [hab, h2] at h1
    exact Subtype.ext (Units.ext h1.symm))
  let PL : B → L := fun b => ⟨P b, hPL b⟩
  have hPLind : LinearIndependent k PL := LinearIndependent.of_comp (L.val.toLinearMap) hPind
  have hprod := linearIndependent_smul hPLind hc
  let y : B × Fin n → F := fun q => φ ^ m * (PL q.1 • c q.2)
  have hyind : LinearIndependent k y := hprod.map' (LinearMap.mulLeft k (φ ^ m))
    (LinearMap.ker_eq_bot.2 (fun a b h => mul_left_cancel₀ (pow_ne_zero m hφ) h))
  have hyE : ∀ q, InL (C + m • D') (y q) := by
    intro q
    have h1 := functionFields_lemma1 W D' φ hW m _ (hp q.1.1 q.1.2)
    have h2 := PadicSections.V.CPMove_mul_mem h1 (hC q.2)
    have e : y q = p q.1.1 q.1.2 * φ ^ m * c q.2 := by
      simp only [y, PL, P, Algebra.smul_def, IntermediateField.algebraMap_apply]; ring
    rw [e]; exact h2
  have hfdE := hfd (C + m • D')
  let y' : B × Fin n → LSp (C + m • D') := fun q => ⟨y q, (PadicSections.V.CPMove_mem _ _).2 (hyE q)⟩
  have hy'ind : LinearIndependent k y' := LinearIndependent.of_comp (LSp _).subtype hyind
  have hcard := hy'ind.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hcard
  have hBn : B.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨b₀, hb₀⟩ := hBn
  have hy0 : y (⟨b₀, hb₀⟩, j₀) ≠ 0 := hyind.ne_zero _
  have hl := finrank_riemannRochSpace_le_deg_add_one g K hfd hRR hL0 _ hy0 (hyE _)
  rw [deg_add_divisor₃, divisor_deg_nsmul₆] at hl
  have h3 : (m * r + 1) * n ≤ B.card * n := Nat.mul_le_mul_right n hBc
  have h4 : (((m * r + 1) * n : ℕ) : ℤ) ≤ Module.finrank k (LSp (C + m • D')) := by
    exact_mod_cast le_trans h3 hcard
  push_cast at h4 ⊢
  linarith

theorem pole_degree_finrank_bound (g : ℤ) (K : HDiv k F)
    (hfd : ∀ E : HDiv k F, FiniteDimensional k (LSp E))
    (hRR : ∀ E : HDiv k F,
      (Module.finrank k (LSp E) : ℤ) - Module.finrank k (LSp (K - E)) = HDiv.deg E + 1 - g)
    (hL0 : Module.finrank k (LSp (0 : HDiv k F)) = 1)
    (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (Q : HPlace k F) (hQ : Q.deg = 1)
    (L : IntermediateField k F) (W : Submodule k F) (hWL : ∀ x ∈ W, x ∈ L) [FiniteDimensional k W]
    (r : ℕ) (hr : Module.finrank k W = r + 1) (D' : HDiv k F) (φ : F) (hφ : φ ≠ 0)
    (hW : ∀ x ∈ W, InL D' (x * φ))
    (n : ℕ) (hn : 1 ≤ n) (c : Fin n → F) (hc : LinearIndependent L c) :
    (n : ℤ) * r ≤ HDiv.deg D' := by
  classical
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  choose Dj hDj using fun j => hdiv (c j) (hc.ne_zero j)
  set C : HDiv k F := Finset.univ.sup' hne (fun j => -Dj j) with hCdef
  have hC : ∀ j, InL C (c j) := by
    intro j
    apply inL_of_le_of_inL₂ (Finset.le_sup' (fun j => -Dj j) (Finset.mem_univ j))
    intro V t ht
    rw [hDj j V t ht, Finsupp.neg_apply, neg_neg]
  by_contra hlt
  push Not at hlt
  have h := riemannRochSpace_count_of_linearIndependent g K hfd hRR hL0 Q hQ L W hWL r hr D' φ hφ hW n c hc C hC ⟨0, hn⟩
    ((HDiv.deg C).natAbs + 1)
  push_cast at h
  have hM : HDiv.deg C ≤ |HDiv.deg C| := le_abs_self _
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hlt' : HDiv.deg D' + 1 ≤ (n : ℤ) * r := hlt
  have hM0 : (0 : ℤ) ≤ |HDiv.deg C| + 1 := by positivity
  have := mul_le_mul_of_nonneg_left hlt' hM0
  nlinarith

end Y
end PadicSections
