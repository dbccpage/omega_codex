import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.SurfaceProPGroup.PadicApproximation
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.SurfaceProPGroup.PencilConstantsStatement
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.SurfaceProPGroup.ConjugationGeneratorsStatement

set_option linter.unusedSectionVars false

open Matrix

namespace PadicSections
namespace B
namespace DeviationSymbols

section Der
variable {p : ℕ} [Fact p.Prime] {w r : ℕ}

noncomputable def mkDer (Λ : WeightedWordData p w) (der : Matrix Λ.E Λ.E ℤ → WordCombination₃ Λ.E →+ WordCombination₃ Λ.E)
    (der_single : ∀ M a, der M (Finsupp.single [a] 1) = ∑ b, Finsupp.single [b] (M b a))
    (der_mem_fil : ∀ M n, ∀ f ∈ Fil p Λ.wt n, der M f ∈ Fil p Λ.wt n)
    (der_homog : ∀ M d f, Homog d f → Homog d (der M f))
    (der_add_matrix : ∀ M M' f, der (M + M') f = der M f + der M' f)
    (der_smul_matrix : ∀ (c : ℤ) M f, der (c • M) f = c • der M f)
    (hwt : ∀ a, Λ.wt a = w) (A0 A1 : Matrix Λ.E Λ.E ℤ) : WordDerivationPair Λ r where
  A := ![A0, A1]
  A_wt := fun _ e e' _ => by rw [hwt, hwt]
  der := fun k => der (![A0, A1] k)
  der_T := fun k e => der_single _ e
  der_fil := fun k n f hf => der_mem_fil _ n f hf
  der_hom := fun k d f hf => der_homog _ d f hf
  der_cong := by
    intro a ha n f hf
    choose N hN using ha
    have hM : a 0 • A0 + a 1 • A1 = (p : ℤ) ^ r • Matrix.of N := by
      ext e e'
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      simpa using hN e e'
    have e1 : a 0 • der (![A0, A1] 0) f + a 1 • der (![A0, A1] 1) f =
        (p : ℤ) ^ r • der (Matrix.of N) f := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← der_smul_matrix, ← der_smul_matrix, ← der_add_matrix, hM, der_smul_matrix]
    rw [e1]
    exact (weightOfMultiple_holds p Λ.wt n r _).2 (der_mem_fil _ n f hf)

theorem mkDer_D (Λ : WeightedWordData p w) (der : Matrix Λ.E Λ.E ℤ → WordCombination₃ Λ.E →+ WordCombination₃ Λ.E)
    (der_single : ∀ M a, der M (Finsupp.single [a] 1) = ∑ b, Finsupp.single [b] (M b a))
    (der_mem_fil : ∀ M n, ∀ f ∈ Fil p Λ.wt n, der M f ∈ Fil p Λ.wt n)
    (der_homog : ∀ M d f, Homog d f → Homog d (der M f))
    (der_add_matrix : ∀ M M' f, der (M + M') f = der M f + der M' f)
    (der_smul_matrix : ∀ (c : ℤ) M f, der (c • M) f = c • der M f)
    (hwt : ∀ a, Λ.wt a = w) (A0 A1 : Matrix Λ.E Λ.E ℤ) (v j : ℕ) (u : Fin 3 → ℤ)
    (a : Fin 2 → ℤ) (f : WordCombination₃ Λ.E) :
    (mkDer (r := r) Λ der der_single der_mem_fil der_homog der_add_matrix der_smul_matrix hwt A0 A1).D v j u a f =
      LeadingPartOperator der v j (a 0 • A0 + a 1 • A1) u f := by
  unfold WordDerivationPair.D LeadingPartOperator mkDer
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, der_add_matrix, der_smul_matrix]

theorem mkDer_A (Λ : WeightedWordData p w) (der : Matrix Λ.E Λ.E ℤ → WordCombination₃ Λ.E →+ WordCombination₃ Λ.E)
    (der_single : ∀ M a, der M (Finsupp.single [a] 1) = ∑ b, Finsupp.single [b] (M b a))
    (der_mem_fil : ∀ M n, ∀ f ∈ Fil p Λ.wt n, der M f ∈ Fil p Λ.wt n)
    (der_homog : ∀ M d f, Homog d f → Homog d (der M f))
    (der_add_matrix : ∀ M M' f, der (M + M') f = der M f + der M' f)
    (der_smul_matrix : ∀ (c : ℤ) M f, der (c • M) f = c • der M f)
    (hwt : ∀ a, Λ.wt a = w) (A0 A1 : Matrix Λ.E Λ.E ℤ) (k : Fin 2) :
    (mkDer (r := r) Λ der der_single der_mem_fil der_homog der_add_matrix der_smul_matrix hwt A0 A1).A k = ![A0, A1] k :=
  rfl

end Der

section Cong
variable {p : ℕ} [Fact p.Prime]

theorem padicInt_dvd_mul_sub_mul {q X X' Y Y' : ℤ_[p]} (h1 : q ∣ X - X') (h2 : q ∣ Y - Y') :
    q ∣ X * Y - X' * Y' := by
  have : X * Y - X' * Y' = X * (Y - Y') + (X - X') * Y' := by ring
  rw [this]
  exact dvd_add (h2.mul_left _) (h1.mul_right _)

end Cong

section Const
variable {p : ℕ} [Fact p.Prime] {w r : ℕ}

theorem Au_pi_single {E : Type} (x : Fin 3 → E) (A : Matrix E E ℤ) (k : Fin 3) (e : E) :
    LetterImage x A (Pi.single k 1) e = A e (x k) := by
  simp [LetterImage, Pi.single_apply]

theorem mk_const (Λ : WeightedWordData p w) (der : Matrix Λ.E Λ.E ℤ → WordCombination₃ Λ.E →+ WordCombination₃ Λ.E)
    (der_single : ∀ M a, der M (Finsupp.single [a] 1) = ∑ b, Finsupp.single [b] (M b a))
    (der_mem_fil : ∀ M n, ∀ f ∈ Fil p Λ.wt n, der M f ∈ Fil p Λ.wt n)
    (der_homog : ∀ M d f, Homog d f → Homog d (der M f))
    (der_add_matrix : ∀ M M' f, der (M + M') f = der M f + der M' f)
    (der_smul_matrix : ∀ (c : ℤ) M f, der (c • M) f = c • der M f)
    (hwt : ∀ a, Λ.wt a = w) {ι : Type} [Fintype ι] (κ : (ι → ℤ_[p]) ≃ₗ[ℤ_[p]] (Λ.E → ℤ_[p]))
    (e' : Fin 3 → (ι → ℤ_[p])) (hκe : ∀ k, κ (e' k) = Pi.single (Λ.x k) 1)
    (A : Fin 2 → Matrix ι ι ℤ_[p]) (i s : ℕ)
    (hi : ∀ c : Fin 3 → ℤ_[p], (∃ k, IsUnit (c k)) →
      ∃ b, ¬ (p : ℤ_[p]) ^ (i + 1) ∣ (A 0 *ᵥ ∑ k, c k • e' k) b)
    (hs : ∀ k, ∃ b b', ¬ (p : ℤ_[p]) ^ (s + 1) ∣
      ((A 0 *ᵥ e' k) b * (A 1 *ᵥ e' k) b' - (A 0 *ᵥ e' k) b' * (A 1 *ᵥ e' k) b))
    (A0i A1i : Matrix Λ.E Λ.E ℤ)
    (hA0 : ∀ b a, (p : ℤ_[p]) ^ r ∣ κ (A 0 *ᵥ κ.symm (Pi.single a 1)) b - A0i b a)
    (hA1 : ∀ b a, (p : ℤ_[p]) ^ r ∣ κ (A 1 *ᵥ κ.symm (Pi.single a 1)) b - A1i b a)
    (hr : i + 1 ≤ r) (hrs : s + 1 ≤ r) :
    CConst (mkDer (r := r) Λ der der_single der_mem_fil der_homog der_add_matrix der_smul_matrix hwt A0i
      ((p : ℤ) ^ (i + 1) • A1i)) i (i + 1 + s) := by
  have hκs : ∀ k, κ.symm (Pi.single (Λ.x k) 1) = e' k := fun k => by
    rw [← hκe k, κ.symm_apply_apply]
  have hA0' : ∀ e k, (p : ℤ_[p]) ^ r ∣ κ (A 0 *ᵥ e' k) e - A0i e (Λ.x k) := fun e k => by
    have := hA0 e (Λ.x k); rwa [hκs] at this
  have hA1' : ∀ e k, (p : ℤ_[p]) ^ r ∣ κ (A 1 *ᵥ e' k) e - A1i e (Λ.x k) := fun e k => by
    have := hA1 e (Λ.x k); rwa [hκs] at this
  have hD0 : (mkDer (r := r) Λ der der_single der_mem_fil der_homog der_add_matrix der_smul_matrix hwt A0i
      ((p : ℤ) ^ (i + 1) • A1i)).A 0 = A0i := rfl
  have hD1 : (mkDer (r := r) Λ der der_single der_mem_fil der_homog der_add_matrix der_smul_matrix hwt A0i
      ((p : ℤ) ^ (i + 1) • A1i)).A 1 = (p : ℤ) ^ (i + 1) • A1i := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro u ⟨k, hk⟩
    obtain ⟨b, hb⟩ := hi (fun k => (u k : ℤ_[p])) ⟨k, isUnit_of_int hk⟩
    by_contra hall
    push Not at hall
    apply hb
    refine dvd_of_kappa κ (i + 1) _ (fun e => ?_) b
    have hexp : κ (A 0 *ᵥ ∑ k, (u k : ℤ_[p]) • e' k) e =
        ∑ k, (u k : ℤ_[p]) * κ (A 0 *ᵥ e' k) e := by
      simp [Matrix.mulVec_sum, Matrix.mulVec_smul, map_sum, map_smul, Finset.sum_apply]
    have h1 := (padicInt_pow_dvd_intCast_iff (p := p) (i + 1) _).2 (hall e)
    rw [hD0] at h1
    simp only [LetterImage, Int.cast_sum, Int.cast_mul] at h1
    have e2 : ∑ k, (u k : ℤ_[p]) * κ (A 0 *ᵥ e' k) e =
        ∑ k, (u k : ℤ_[p]) * (κ (A 0 *ᵥ e' k) e - A0i e (Λ.x k)) +
          ∑ k, (u k : ℤ_[p]) * (A0i e (Λ.x k) : ℤ_[p]) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_); ring
    rw [hexp, e2]
    refine dvd_add (Finset.dvd_sum (fun k _ => ?_)) h1
    exact ((pow_dvd_pow _ hr).trans (hA0' e k)).mul_left _
  · intro e e'
    rw [hD1]
    exact ⟨A1i e e', by simp [Matrix.smul_apply]⟩
  · intro k
    obtain ⟨b, b', hbb⟩ := hs k
    by_contra hall
    push Not at hall
    apply hbb
    refine wedge_of_kappa κ (s + 1) (A 0 *ᵥ e' k) (A 1 *ᵥ e' k) (fun e₁ e₂ => ?_) b b'
    have h := hall e₁ e₂
    rw [hD0, hD1, Au_pi_single, Au_pi_single, Au_pi_single, Au_pi_single] at h
    simp only [Matrix.smul_apply, smul_eq_mul] at h
    have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have e3 : A0i e₁ (Λ.x k) * ((p : ℤ) ^ (i + 1) * A1i e₂ (Λ.x k)) -
        A0i e₂ (Λ.x k) * ((p : ℤ) ^ (i + 1) * A1i e₁ (Λ.x k)) = (p : ℤ) ^ (i + 1) *
          (A0i e₁ (Λ.x k) * A1i e₂ (Λ.x k) - A0i e₂ (Λ.x k) * A1i e₁ (Λ.x k)) := by ring
    rw [e3, show i + 1 + s + 1 = (i + 1) + (s + 1) by omega, pow_add] at h
    have h2 := (padicInt_pow_dvd_intCast_iff (p := p) (s + 1) _).2 ((mul_dvd_mul_iff_left (pow_ne_zero _ hp)).1 h)
    push_cast at h2
    have h3 : (p : ℤ_[p]) ^ r ∣ κ (A 0 *ᵥ e' k) e₁ * κ (A 1 *ᵥ e' k) e₂ -
        κ (A 0 *ᵥ e' k) e₂ * κ (A 1 *ᵥ e' k) e₁ - ((A0i e₁ (Λ.x k) : ℤ_[p]) *
          (A1i e₂ (Λ.x k) : ℤ_[p]) - (A0i e₂ (Λ.x k) : ℤ_[p]) * (A1i e₁ (Λ.x k) : ℤ_[p])) := by
      have := dvd_sub (padicInt_dvd_mul_sub_mul (hA0' e₁ k) (hA1' e₂ k)) (padicInt_dvd_mul_sub_mul (hA0' e₂ k) (hA1' e₁ k))
      convert this using 1; ring
    have := dvd_add ((pow_dvd_pow _ hrs).trans h3) h2
    convert this using 1; ring

end Const

structure GeneratorWordData {p : ℕ} [Fact p.Prime] {w r : ℕ} (Λ : WeightedWordData p w) {F : Type} [Group F]
    [TopologicalSpace F] (Φ : WordSymbolFiltration Λ r F) (v j : ℕ) where
  gen : Λ.E → F
  der : Matrix Λ.E Λ.E ℤ → WordCombination₃ Λ.E →+ WordCombination₃ Λ.E
  hsgen : ∀ a, Φ.sg w (gen a) = Finsupp.single [a] 1
  der_single : ∀ M a, der M (Finsupp.single [a] 1) = ∑ b, Finsupp.single [b] (M b a)
  der_mem_fil : ∀ M n, ∀ f ∈ Fil p Λ.wt n, der M f ∈ Fil p Λ.wt n
  der_homog : ∀ M d f, Homog d f → Homog d (der M f)
  der_add_matrix : ∀ M M' f, der (M + M') f = der M f + der M' f
  der_smul_matrix : ∀ (c : ℤ) M f, der (c • M) f = c • der M f
  hwt : ∀ a, Λ.wt a = w
  hact : ActCl Φ gen der
  hr : r ≤ v
  hv : v = w + j

section Grp
variable {p : ℕ} [Fact p.Prime] {w r : ℕ} {Λ : WeightedWordData p w} {F : Type} [Group F]
  [TopologicalSpace F] {Φ : WordSymbolFiltration Λ r F} {v j : ℕ} (D : GeneratorWordData Λ Φ v j)
  {Γ : Type} [Group Γ] (α : Γ →* MulAut F) (hαc : ∀ γ, Continuous (α γ))
  (A0 A1 : Matrix Λ.E Λ.E ℤ)

def Mx (a : Fin 2 → ℤ) : Matrix Λ.E Λ.E ℤ := a 0 • A0 + a 1 • A1

theorem pencilMatrix_add (a b : Fin 2 → ℤ) : Mx A0 A1 (a + b) = Mx A0 A1 a + Mx A0 A1 b := by
  simp only [Mx, Pi.add_apply, add_smul]; abel

theorem pencilMatrix_neg (a : Fin 2 → ℤ) : Mx A0 A1 (-a) = - Mx A0 A1 a := by
  simp only [Mx, Pi.neg_apply, neg_smul]; abel

theorem pencilMatrix_zero : Mx A0 A1 0 = 0 := by simp [Mx]

def mkG : Subgroup Γ where
  carrier := {γ | ∃ (u : Fin 3 → ℤ) (a : Fin 2 → ℤ), HasLeadingPart Φ D.gen D.der v j (α γ) u (Mx A0 A1 a)}
  mul_mem' := by
    rintro γ₁ γ₂ ⟨u₁, a₁, H₁⟩ ⟨u₂, a₂, H₂⟩
    refine ⟨u₁ + u₂, a₁ + a₂, ?_⟩
    rw [map_mul, pencilMatrix_add]
    exact QP_mul_add Φ D.gen D.der D.hsgen D.der_mem_fil D.der_add_matrix D.hact D.hr D.hv (hαc γ₁) H₁ H₂
  one_mem' := by
    refine ⟨0, 0, ?_⟩
    rw [pencilMatrix_zero]
    exact QP_zero_of_deviation_mem Φ D.gen D.der D.der_smul_matrix (fun a => by simp)
  inv_mem' := by
    rintro γ ⟨u, a, H⟩
    refine ⟨-u, -a, ?_⟩
    rw [map_inv, pencilMatrix_neg]
    exact QP_inv_neg Φ D.gen D.der D.hsgen D.der_mem_fil D.der_smul_matrix D.hact D.hr D.hv (hαc γ) H

theorem mem_mkG_of_acts_trivially {γ : Γ} (h : ∀ f, f⁻¹ * α γ f ∈ Φ.S (w + v + r)) :
    γ ∈ mkG D α hαc A0 A1 :=
  ⟨0, 0, by rw [pencilMatrix_zero]; exact QP_zero_of_deviation_mem Φ D.gen D.der D.der_smul_matrix (fun a => h _)⟩

end Grp

section Act
variable {p : ℕ} [Fact p.Prime] {w r : ℕ} {Λ : WeightedWordData p w} {F : Type} [Group F]
  [TopologicalSpace F] {Φ : WordSymbolFiltration Λ r F} {v j : ℕ} (D : GeneratorWordData Λ Φ v j)
  {Γ : Type} [Group Γ] (α : Γ →* MulAut F) (hαc : ∀ γ, Continuous (α γ))
  (A0 A1 : Matrix Λ.E Λ.E ℤ)

noncomputable def uG (g : mkG D α hαc A0 A1) : Fin 3 → ℤ := Classical.choose g.2

noncomputable def aG (g : mkG D α hαc A0 A1) : Fin 2 → ℤ := Classical.choose (Classical.choose_spec g.2)

theorem QP_action_uG_Mx (g : mkG D α hαc A0 A1) :
    HasLeadingPart Φ D.gen D.der v j (α g) (uG D α hαc A0 A1 g) (Mx A0 A1 (aG D α hαc A0 A1 g)) :=
  Classical.choose_spec (Classical.choose_spec g.2)

theorem Mx_apply_eq_sum (a : Fin 2 → ℤ) (e e' : Λ.E) :
    Mx A0 A1 a e e' = ∑ k, a k * ![A0, A1] k e e' := by
  simp only [Mx, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]

noncomputable def mkAct (honto : ∀ (u₀ : Fin 3 → ℤ) (a₀ : Fin 2 → ℤ), ∃ γ : Γ, ∃ a : Fin 2 → ℤ,
      HasLeadingPart Φ D.gen D.der v j (α γ) u₀ (Mx A0 A1 a) ∧
      ∀ e e', (p : ℤ) ^ r ∣ ∑ k, (a k - a₀ k) * ![A0, A1] k e e') :
    PencilAction Φ (mkDer Λ D.der D.der_single D.der_mem_fil D.der_homog D.der_add_matrix D.der_smul_matrix D.hwt A0 A1) v j
      (mkG D α hαc A0 A1) (α.comp (mkG D α hαc A0 A1).subtype) where
  u := uG D α hαc A0 A1
  a := aG D α hαc A0 A1
  u_mul := by
    intro g h k
    have H := QP_mul_add Φ D.gen D.der D.hsgen D.der_mem_fil D.der_add_matrix D.hact D.hr D.hv (hαc g)
      (QP_action_uG_Mx D α hαc A0 A1 g) (QP_action_uG_Mx D α hαc A0 A1 h)
    have H' := QP_action_uG_Mx D α hαc A0 A1 (g * h)
    rw [Subgroup.coe_mul, map_mul] at H'
    have := (QP_unique_mod_prime_pow Φ D.gen D.der D.hwt D.der_single D.der_add_matrix D.der_smul_matrix D.hv H' H).1 k
    simpa [sub_sub] using this
  a_mul := by
    intro g h e e'
    have H := QP_mul_add Φ D.gen D.der D.hsgen D.der_mem_fil D.der_add_matrix D.hact D.hr D.hv (hαc g)
      (QP_action_uG_Mx D α hαc A0 A1 g) (QP_action_uG_Mx D α hαc A0 A1 h)
    have H' := QP_action_uG_Mx D α hαc A0 A1 (g * h)
    rw [Subgroup.coe_mul, map_mul] at H'
    rw [← pencilMatrix_add] at H
    have := (QP_unique_mod_prime_pow Φ D.gen D.der D.hwt D.der_single D.der_add_matrix D.der_smul_matrix D.hv H' H).2 e e'
    rw [Mx_apply_eq_sum, Mx_apply_eq_sum, ← Finset.sum_sub_distrib] at this
    refine this.trans (dvd_of_eq (Finset.sum_congr rfl (fun k _ => ?_)))
    rw [mkDer_A]
    simp only [Pi.add_apply]
    ring
  onto := by
    intro u₀ a₀
    obtain ⟨γ, a, H, ha⟩ := honto u₀ a₀
    have hγ : γ ∈ mkG D α hαc A0 A1 := ⟨u₀, a, H⟩
    have hu := QP_unique_mod_prime_pow Φ D.gen D.der D.hwt D.der_single D.der_add_matrix D.der_smul_matrix D.hv
      (QP_action_uG_Mx D α hαc A0 A1 ⟨γ, hγ⟩) H
    refine ⟨⟨γ, hγ⟩, fun k => hu.1 k, fun e e' => ?_⟩
    have h2 := hu.2 e e'
    rw [Mx_apply_eq_sum, Mx_apply_eq_sum, ← Finset.sum_sub_distrib] at h2
    have := dvd_add h2 (ha e e')
    rw [← Finset.sum_add_distrib] at this
    refine this.trans (dvd_of_eq (Finset.sum_congr rfl (fun k _ => ?_)))
    rw [mkDer_A]
    ring
  act := by
    intro g m hm f hf
    have := D.hact (α g) (hαc g) v j (uG D α hαc A0 A1 g) (Mx A0 A1 (aG D α hαc A0 A1 g)) D.hr
      (by rw [D.hv]) (QP_action_uG_Mx D α hαc A0 A1 g) m hm f hf
    rw [mkDer_D]
    exact this

end Act

end DeviationSymbols
end B
end PadicSections
