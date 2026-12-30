import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.SurfaceProPGroup.SurfaceWordStatements
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.LeadingPartWeightBound

set_option linter.unusedSectionVars false

namespace PadicSections
namespace B
namespace DeviationSymbols

section Sym
variable {p : ℕ} [Fact p.Prime] {w r : ℕ} {Λ : WeightedWordData p w} {F : Type} [Group F]
  (Φ : WordSymbolFiltration Λ r F)

theorem mem_w (f : F) : f ∈ Φ.S w := by rw [Φ.top]; exact Subgroup.mem_top _

theorem sg_mem_Fil_of_mem_deeper_level {m m' : ℕ} (hm : w ≤ m) (hm' : m + r ≤ m') {y : F} (hy : y ∈ Φ.S m') :
    Φ.sg m y ∈ Fil p Λ.wt (m + r) :=
  (Φ.auxiliary_compat m (m + r) hm (Nat.le_add_right m r) le_rfl y (Φ.anti (by omega) hy)).2
    (Φ.anti hm' hy)

theorem symbol_one_mem_fil {m : ℕ} (hm : w ≤ m) : Φ.sg m 1 ∈ Fil p Λ.wt (m + r) :=
  sg_mem_Fil_of_mem_deeper_level Φ hm le_rfl (Subgroup.one_mem _)

theorem symbol_inv_add_mem_fil {m : ℕ} (hm : w ≤ m) {y : F} (hy : y ∈ Φ.S m) :
    Φ.sg m y⁻¹ + Φ.sg m y ∈ Fil p Λ.wt (m + r) := by
  have h := Φ.symbolMul m hm y hy y⁻¹ (inv_mem hy)
  rw [mul_inv_cancel] at h
  have := AddSubgroup.sub_mem _ (symbol_one_mem_fil Φ hm) h
  convert this using 1; abel

theorem sg_sub_sg_add_mem_Fil {a : ℕ} (ha : w ≤ a) : ∀ t : ℕ, ∀ y ∈ Φ.S (a + t),
    Φ.sg a y - Φ.sg (a + t) y ∈ Fil p Λ.wt (a + r) := by
  intro t
  induction t with
  | zero => intro y _; simp
  | succ t ih =>
    intro y hy
    have h1 := ih y (Φ.anti (by omega) hy)
    have h2 := Φ.succ_relation (a + t) (by omega) y hy
    have h3 := LeadingPartWeight.Fil_anti p Λ.wt (show a + r ≤ a + t + r by omega) h2
    have := AddSubgroup.add_mem _ h1 h3
    rw [← Nat.add_assoc]
    convert this using 1; abel

end Sym

section D
variable {p : ℕ} [Fact p.Prime] {w : ℕ} {Λ : WeightedWordData p w}

noncomputable def LeadingPartOperator (der : Matrix Λ.E Λ.E ℤ → WordCombination₃ Λ.E →+ WordCombination₃ Λ.E) (v j : ℕ)
    (M : Matrix Λ.E Λ.E ℤ) (u : Fin 3 → ℤ) (f : WordCombination₃ Λ.E) : WordCombination₃ Λ.E :=
  (p : ℤ) ^ v • der M f + (p : ℤ) ^ j • wordBracket₂ Λ.x u f

variable (der : Matrix Λ.E Λ.E ℤ → WordCombination₃ Λ.E →+ WordCombination₃ Λ.E)

theorem adw_add_right (x : Fin 3 → Λ.E) (u : Fin 3 → ℤ) (f g : WordCombination₃ Λ.E) :
    wordBracket₂ x u (f + g) = wordBracket₂ x u f + wordBracket₂ x u g := by
  rw [← LeadingPartWeight.adWordHom_apply, map_add]; rfl

theorem adw_sub_right (x : Fin 3 → Λ.E) (u : Fin 3 → ℤ) (f g : WordCombination₃ Λ.E) :
    wordBracket₂ x u (f - g) = wordBracket₂ x u f - wordBracket₂ x u g := by
  rw [← LeadingPartWeight.adWordHom_apply, map_sub]; rfl

theorem adWord_add_vector (x : Fin 3 → Λ.E) (u u' : Fin 3 → ℤ) (f : WordCombination₃ Λ.E) :
    wordBracket₂ x (u + u') f = wordBracket₂ x u f + wordBracket₂ x u' f := by
  simp only [wordBracket₂, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem adWord_neg_vector (x : Fin 3 → Λ.E) (u : Fin 3 → ℤ) (f : WordCombination₃ Λ.E) :
    wordBracket₂ x (-u) f = - wordBracket₂ x u f := by
  simp only [wordBracket₂, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem adw_zero_vector (x : Fin 3 → Λ.E) (f : WordCombination₃ Λ.E) : wordBracket₂ x 0 f = 0 := by
  simp [wordBracket₂]

theorem Dx_sub_right (v j : ℕ) (M : Matrix Λ.E Λ.E ℤ) (u : Fin 3 → ℤ) (f g : WordCombination₃ Λ.E) :
    LeadingPartOperator der v j M u (f - g) = LeadingPartOperator der v j M u f - LeadingPartOperator der v j M u g := by
  simp only [LeadingPartOperator, map_sub, adw_sub_right, smul_sub]; abel

theorem Dx_add_matrix_add_vector (hadd : ∀ M M' f, der (M + M') f = der M f + der M' f) (v j : ℕ)
    (M M' : Matrix Λ.E Λ.E ℤ) (u u' : Fin 3 → ℤ) (f : WordCombination₃ Λ.E) :
    LeadingPartOperator der v j (M + M') (u + u') f = LeadingPartOperator der v j M u f + LeadingPartOperator der v j M' u' f := by
  simp only [LeadingPartOperator, hadd, adWord_add_vector, smul_add]; abel

theorem der_neg (hsmul : ∀ (c : ℤ) M f, der (c • M) f = c • der M f) (M : Matrix Λ.E Λ.E ℤ)
    (f : WordCombination₃ Λ.E) : der (-M) f = - der M f := by
  have := hsmul (-1) M f
  rwa [neg_one_smul, neg_one_smul] at this

theorem der_zero (hsmul : ∀ (c : ℤ) M f, der (c • M) f = c • der M f) (f : WordCombination₃ Λ.E) :
    der 0 f = 0 := by
  have := hsmul 0 0 f
  rwa [zero_smul, zero_smul] at this

theorem Dx_neg_matrix_neg_vector (hsmul : ∀ (c : ℤ) M f, der (c • M) f = c • der M f) (v j : ℕ)
    (M : Matrix Λ.E Λ.E ℤ) (u : Fin 3 → ℤ) (f : WordCombination₃ Λ.E) :
    LeadingPartOperator der v j (-M) (-u) f = - LeadingPartOperator der v j M u f := by
  simp only [LeadingPartOperator, der_neg der hsmul, adWord_neg_vector, smul_neg]; abel

theorem Dx_zero_matrix_zero_vector (hsmul : ∀ (c : ℤ) M f, der (c • M) f = c • der M f) (v j : ℕ)
    (f : WordCombination₃ Λ.E) : LeadingPartOperator der v j 0 0 f = 0 := by
  simp [LeadingPartOperator, der_zero der hsmul, adw_zero_vector]

theorem Dx_mem_Fil_add (hfil : ∀ M n, ∀ f ∈ Fil p Λ.wt n, der M f ∈ Fil p Λ.wt n) {v j : ℕ}
    (hv : v = w + j) (M : Matrix Λ.E Λ.E ℤ) (u : Fin 3 → ℤ) {n : ℕ} {f : WordCombination₃ Λ.E}
    (hf : f ∈ Fil p Λ.wt n) : LeadingPartOperator der v j M u f ∈ Fil p Λ.wt (n + v) := by
  refine AddSubgroup.add_mem _ ((weightOfMultiple_holds p Λ.wt n v _).2 (hfil M n f hf)) ?_
  have h := (weightOfMultiple_holds p Λ.wt (n + w) j _).2 (weightOfBracket_holds p w Λ u n f hf)
  rwa [show n + w + j = n + v by omega] at h

end D


section QPs
variable {p : ℕ} [Fact p.Prime] {w r : ℕ} {Λ : WeightedWordData p w} {F : Type} [Group F]
  (Φ : WordSymbolFiltration Λ r F) (gen : Λ.E → F) (der : Matrix Λ.E Λ.E ℤ → WordCombination₃ Λ.E →+ WordCombination₃ Λ.E)

def HasLeadingPart (v j : ℕ) (φ : MulAut F) (u : Fin 3 → ℤ) (M : Matrix Λ.E Λ.E ℤ) : Prop :=
  ∀ a, (gen a)⁻¹ * φ (gen a) ∈ Φ.S (w + v) ∧
    Φ.sg (w + v) ((gen a)⁻¹ * φ (gen a)) - LeadingPartOperator der v j M u (Finsupp.single [a] 1) ∈
      Fil p Λ.wt (w + v + r)

def ActCl [TopologicalSpace F] : Prop :=
  ∀ φ : MulAut F, Continuous φ → ∀ (v j : ℕ) (u : Fin 3 → ℤ) (M : Matrix Λ.E Λ.E ℤ),
    r ≤ v → v ≤ w + j → HasLeadingPart Φ gen der v j φ u M →
    ∀ m, w ≤ m → ∀ f ∈ Φ.S m, f⁻¹ * φ f ∈ Φ.S (m + v) ∧
      Φ.sg (m + v) (f⁻¹ * φ f) - LeadingPartOperator der v j M u (Φ.sg m f) ∈ Fil p Λ.wt (m + v + r)

theorem QP_mul_add [TopologicalSpace F] (hgen : ∀ a, Φ.sg w (gen a) = Finsupp.single [a] 1)
    (hfil : ∀ M n, ∀ f ∈ Fil p Λ.wt n, der M f ∈ Fil p Λ.wt n)
    (hadd : ∀ M M' f, der (M + M') f = der M f + der M' f) (hact : ActCl Φ gen der)
    {v j : ℕ} (hr : r ≤ v) (hv : v = w + j) {φ₁ φ₂ : MulAut F} (hc₁ : Continuous φ₁)
    {u₁ u₂ : Fin 3 → ℤ} {M₁ M₂ : Matrix Λ.E Λ.E ℤ} (H1 : HasLeadingPart Φ gen der v j φ₁ u₁ M₁)
    (H2 : HasLeadingPart Φ gen der v j φ₂ u₂ M₂) : HasLeadingPart Φ gen der v j (φ₁ * φ₂) (u₁ + u₂) (M₁ + M₂) := by
  intro a
  obtain ⟨h2m, h2s⟩ := H2 a
  obtain ⟨h1m, h1s⟩ := hact φ₁ hc₁ v j u₁ M₁ hr (by omega) H1 w le_rfl (φ₂ (gen a))
    (mem_w Φ _)
  have heq : (gen a)⁻¹ * (φ₁ * φ₂) (gen a) =
      ((gen a)⁻¹ * φ₂ (gen a)) * ((φ₂ (gen a))⁻¹ * φ₁ (φ₂ (gen a))) := by
    simp [MulAut.mul_apply, mul_assoc]
  rw [heq]
  refine ⟨mul_mem h2m h1m, ?_⟩
  have e1 := Φ.symbolMul (w + v) (by omega) _ h2m _ h1m
  have hx : φ₂ (gen a) = gen a * ((gen a)⁻¹ * φ₂ (gen a)) := by group
  have e2 := Φ.symbolMul w le_rfl (gen a) (mem_w Φ _) _ (Φ.anti (by omega) h2m)
  rw [← hx, hgen a] at e2
  have e3 := sg_mem_Fil_of_mem_deeper_level Φ le_rfl (show w + r ≤ w + v by omega) h2m
  have e4 : Φ.sg w (φ₂ (gen a)) - Finsupp.single [a] 1 ∈ Fil p Λ.wt (w + r) := by
    have := AddSubgroup.add_mem _ e2 e3
    convert this using 1; abel
  have e5 := Dx_mem_Fil_add der hfil hv M₁ u₁ e4
  rw [Dx_sub_right, show w + r + v = w + v + r by omega] at e5
  have := AddSubgroup.add_mem _ (AddSubgroup.add_mem _ (AddSubgroup.add_mem _ e1 h2s) h1s) e5
  rw [Dx_add_matrix_add_vector der hadd]
  convert this using 1; abel

theorem QP_inv_neg [TopologicalSpace F] (hgen : ∀ a, Φ.sg w (gen a) = Finsupp.single [a] 1)
    (hfil : ∀ M n, ∀ f ∈ Fil p Λ.wt n, der M f ∈ Fil p Λ.wt n)
    (hsmul : ∀ (c : ℤ) M f, der (c • M) f = c • der M f) (hact : ActCl Φ gen der)
    {v j : ℕ} (hr : r ≤ v) (hv : v = w + j) {φ : MulAut F} (hc : Continuous φ)
    {u : Fin 3 → ℤ} {M : Matrix Λ.E Λ.E ℤ} (H : HasLeadingPart Φ gen der v j φ u M) :
    HasLeadingPart Φ gen der v j φ⁻¹ (-u) (-M) := by
  intro a
  obtain ⟨hm, hs⟩ := hact φ hc v j u M hr (by omega) H w le_rfl (φ⁻¹ (gen a)) (mem_w Φ _)
  have hφ : φ (φ⁻¹ (gen a)) = gen a := by
    rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply]
  rw [hφ] at hm hs
  have heq : (gen a)⁻¹ * φ⁻¹ (gen a) = ((φ⁻¹ (gen a))⁻¹ * gen a)⁻¹ := by group
  rw [heq]
  refine ⟨inv_mem hm, ?_⟩
  have e1 := symbol_inv_add_mem_fil Φ (show w ≤ w + v by omega) hm
  have hx : φ⁻¹ (gen a) = gen a * ((φ⁻¹ (gen a))⁻¹ * gen a)⁻¹ := by group
  have e2 := Φ.symbolMul w le_rfl (gen a) (mem_w Φ _) _ (Φ.anti (by omega) (inv_mem hm))
  rw [← hx, hgen a] at e2
  have e3 := sg_mem_Fil_of_mem_deeper_level Φ le_rfl (show w + r ≤ w + v by omega) (inv_mem hm)
  have e4 : Φ.sg w (φ⁻¹ (gen a)) - Finsupp.single [a] 1 ∈ Fil p Λ.wt (w + r) := by
    have := AddSubgroup.add_mem _ e2 e3
    convert this using 1; abel
  have e5 := Dx_mem_Fil_add der hfil hv M u e4
  rw [Dx_sub_right, show w + r + v = w + v + r by omega] at e5
  rw [Dx_neg_matrix_neg_vector der hsmul]
  have := AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ e1 hs) e5
  convert this using 1; abel

theorem QP_zero_of_deviation_mem (hsmul : ∀ (c : ℤ) M f, der (c • M) f = c • der M f) {v j : ℕ}
    {φ : MulAut F} (H : ∀ a, (gen a)⁻¹ * φ (gen a) ∈ Φ.S (w + v + r)) :
    HasLeadingPart Φ gen der v j φ 0 0 := by
  intro a
  refine ⟨Φ.anti (by omega) (H a), ?_⟩
  rw [Dx_zero_matrix_zero_vector der hsmul, sub_zero]
  exact sg_mem_Fil_of_mem_deeper_level Φ (by omega) le_rfl (H a)

end QPs

section Uniq
variable {p : ℕ} [Fact p.Prime] {w r : ℕ} {Λ : WeightedWordData p w} {F : Type} [Group F]
  (Φ : WordSymbolFiltration Λ r F) (gen : Λ.E → F) (der : Matrix Λ.E Λ.E ℤ → WordCombination₃ Λ.E →+ WordCombination₃ Λ.E)

theorem wordBracket_single_apply (u : Fin 3 → ℤ) (a : Λ.E) (l : List Λ.E) :
    wordBracket₂ Λ.x u (Finsupp.single [a] 1) l =
      ∑ k, u k * ((if [Λ.x k, a] = l then 1 else 0) - (if [a, Λ.x k] = l then 1 else 0)) := by
  simp [wordBracket₂, Finsupp.mapDomain_single, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem der_single_apply (der_single : ∀ M a, der M (Finsupp.single [a] 1) = ∑ b, Finsupp.single [b] (M b a))
    (M : Matrix Λ.E Λ.E ℤ) (a : Λ.E) (l : List Λ.E) :
    der M (Finsupp.single [a] 1) l = ∑ b, if [b] = l then M b a else 0 := by
  rw [der_single, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

theorem Dx_single_apply_singleton (der_single : ∀ M a, der M (Finsupp.single [a] 1) = ∑ b, Finsupp.single [b] (M b a))
    (v j : ℕ) (M : Matrix Λ.E Λ.E ℤ) (u : Fin 3 → ℤ) (a b : Λ.E) :
    LeadingPartOperator der v j M u (Finsupp.single [a] 1) [b] = (p : ℤ) ^ v * M b a := by
  simp only [LeadingPartOperator, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, der_single_apply der der_single,
    wordBracket_single_apply]
  simp

theorem Dx_single_apply_pair (der_single : ∀ M a, der M (Finsupp.single [a] 1) = ∑ b, Finsupp.single [b] (M b a))
    (v j : ℕ) (M : Matrix Λ.E Λ.E ℤ) (u : Fin 3 → ℤ) (k k' : Fin 3) (hk : k' ≠ k) :
    LeadingPartOperator der v j M u (Finsupp.single [Λ.x k'] 1) [Λ.x k, Λ.x k'] = (p : ℤ) ^ j * u k := by
  simp only [LeadingPartOperator, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, der_single_apply der der_single,
    wordBracket_single_apply]
  have hx := Λ.x_inj
  simp only [List.cons.injEq, and_true]
  rw [Finset.sum_eq_single k]
  · simp [hx.eq_iff, hk]
  · intro b _ hb
    simp [hx.eq_iff, hb]
    intro h; exact absurd h hk
  · simp

theorem QP_unique_mod_prime_pow (hwt : ∀ a, Λ.wt a = w)
    (der_single : ∀ M a, der M (Finsupp.single [a] 1) = ∑ b, Finsupp.single [b] (M b a))
    (hadd : ∀ M M' f, der (M + M') f = der M f + der M' f)
    (hsmul : ∀ (c : ℤ) M f, der (c • M) f = c • der M f)
    {v j : ℕ} (hv : v = w + j) {φ : MulAut F} {u u' : Fin 3 → ℤ} {M M' : Matrix Λ.E Λ.E ℤ}
    (H : HasLeadingPart Φ gen der v j φ u M) (H' : HasLeadingPart Φ gen der v j φ u' M') :
    (∀ k, (p : ℤ) ^ r ∣ u k - u' k) ∧ ∀ b a, (p : ℤ) ^ r ∣ M b a - M' b a := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hd : ∀ a, LeadingPartOperator der v j (M + -M') (u + -u') (Finsupp.single [a] 1) ∈
      Fil p Λ.wt (w + v + r) := by
    intro a
    rw [Dx_add_matrix_add_vector der hadd, Dx_neg_matrix_neg_vector der hsmul]
    have := AddSubgroup.sub_mem _ (H' a).2 (H a).2
    convert this using 1; abel
  constructor
  · intro k
    obtain ⟨k', hk'⟩ : ∃ k' : Fin 3, k' ≠ k := ⟨k + 1, by fin_cases k <;> decide⟩
    have h := (memFil p Λ.wt _ _).1 (hd (Λ.x k')) [Λ.x k, Λ.x k']
    rw [Dx_single_apply_pair der der_single v j _ _ k k' hk'] at h
    have hw2 : wordWeight Λ.wt [Λ.x k, Λ.x k'] = w + w := by simp [wordWeight, hwt]
    rw [hw2, show w + v + r - (w + w) = j + r by omega, pow_add] at h
    have := (mul_dvd_mul_iff_left (pow_ne_zero j hp)).1 h
    simpa [sub_eq_add_neg] using this
  · intro b a
    have h := (memFil p Λ.wt _ _).1 (hd a) [b]
    rw [Dx_single_apply_singleton der der_single, LeadingPartWeight.wordWeight_singleton, hwt, show w + v + r - w = v + r by omega,
      pow_add] at h
    have := (mul_dvd_mul_iff_left (pow_ne_zero v hp)).1 h
    simpa [sub_eq_add_neg] using this

end Uniq

end DeviationSymbols
end B
end PadicSections
