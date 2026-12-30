import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.BracketWeights
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.BracketStrictness


namespace PadicSections
namespace B
namespace HomogeneousParts

variable {E : Type}

theorem fil_anti (p : ℕ) (wt : E → ℕ) {n n' : ℕ} (h : n ≤ n') : Fil p wt n' ≤ Fil p wt n := by
  intro f hf
  rw [memFil] at hf ⊢
  intro l
  exact (pow_dvd_pow _ (by omega)).trans (hf l)

theorem prj_apply (d : ℕ) (f : WordCombination₃ E) (l : List E) :
    prj d f l = if l.length = d then f l else 0 := by
  simp [prj, Finsupp.filter_apply]

theorem prj_fil (p : ℕ) (wt : E → ℕ) (n d : ℕ) (f : WordCombination₃ E) (hf : f ∈ Fil p wt n) :
    prj d f ∈ Fil p wt n := by
  rw [memFil] at hf ⊢
  intro l
  rw [prj_apply]
  split_ifs
  · exact hf l
  · exact dvd_zero _

theorem fil_of_prj (p : ℕ) (wt : E → ℕ) (n : ℕ) (f : WordCombination₃ E)
    (h : ∀ d, prj d f ∈ Fil p wt n) : f ∈ Fil p wt n := by
  rw [memFil]
  intro l
  have h1 := (memFil p wt n _).1 (h l.length) l
  rwa [prj_apply, if_pos rfl] at h1

noncomputable def lengthProjHom (d : ℕ) : WordCombination₃ E →+ WordCombination₃ E where
  toFun := prj d
  map_zero' := by ext l; simp [prj_apply]
  map_add' := fun f g => by
    ext l; simp only [prj_apply, Finsupp.add_apply]; split_ifs <;> simp

theorem lengthProjHom_apply (d : ℕ) (f : WordCombination₃ E) : lengthProjHom d f = prj d f := rfl

theorem homog_iff {R : Type} [Zero R] (d : ℕ) (f : List E →₀ R) :
    Homog d f ↔ ∀ l, f l ≠ 0 → l.length = d := by
  simp [Homog, Finsupp.mem_support_iff]

theorem prj_homog (d e : ℕ) (f : WordCombination₃ E) (hf : Homog e f) :
    prj d f = if e = d then f else 0 := by
  rw [homog_iff] at hf
  ext l
  rw [prj_apply]
  by_cases h1 : l.length = d <;> by_cases h2 : e = d
  · simp [h1, h2]
  · rw [if_pos h1, if_neg h2, Finsupp.coe_zero, Pi.zero_apply]
    by_contra hc; exact h2 ((hf l hc).symm.trans h1)
  · rw [if_neg h1, if_pos h2]
    by_contra hc; exact h1 ((hf l (Ne.symm hc)).trans h2)
  · simp [h1, h2]

theorem homog_single (l : List E) (c : ℤ) : Homog l.length (Finsupp.single l c) := by
  classical
  rw [homog_iff]
  intro l' h
  rw [Finsupp.single_apply] at h
  split_ifs at h with h'
  · rw [h']
  · exact absurd rfl h

theorem prj_comm (φ : WordCombination₃ E →+ WordCombination₃ E) (s : ℕ) (hφ : ∀ e g, Homog e g → Homog (e + s) (φ g))
    (d : ℕ) (f : WordCombination₃ E) : prj (d + s) (φ f) = φ (prj d f) := by
  have key : (lengthProjHom (d + s)).comp φ = φ.comp (lengthProjHom d) := by
    refine Finsupp.addHom_ext fun l c => ?_
    simp only [AddMonoidHom.comp_apply, lengthProjHom_apply]
    have h1 := homog_single l c
    rw [prj_homog d _ _ h1, prj_homog (d + s) _ _ (hφ _ _ h1)]
    by_cases h : l.length = d
    · simp [h]
    · rw [if_neg h, if_neg (by omega), map_zero]
  exact DFunLike.congr_fun key f

section Adw
variable [DecidableEq E]

noncomputable def adWordAddMonoidHom (x : Fin 3 → E) (u : Fin 3 → ℤ) : WordCombination₃ E →+ WordCombination₃ E :=
  AddMonoidHom.mk' (wordBracket₂ x u) (fun f g => by
    ext l
    simp only [BracketStrictness.adWord_apply, Finsupp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring)

theorem adWordAddMonoidHom_apply (x : Fin 3 → E) (u : Fin 3 → ℤ) (f : WordCombination₃ E) : adWordAddMonoidHom x u f = wordBracket₂ x u f := rfl

theorem adWord_homog (x : Fin 3 → E) (u : Fin 3 → ℤ) (e : ℕ) (g : WordCombination₃ E)
    (hg : Homog e g) : Homog (e + 1) (wordBracket₂ x u g) := by
  rw [homog_iff] at hg ⊢
  intro l hl
  rw [BracketStrictness.adWord_apply] at hl
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
  by_cases h1 : l.head? = some (x k)
  · by_cases h0 : g l.tail = 0
    · by_cases h2 : l.getLast? = some (x k)
      · have h3 : g l.dropLast ≠ 0 := by intro h3; apply hk; simp [h1, h2, h0, h3]
        rw [(BracketStrictness.wordWeight_eq_dropLast_add (fun _ => 0) h2).2, hg _ h3]
      · exfalso; apply hk; simp [h1, h2, h0]
    · rw [(BracketStrictness.wordWeight_eq_add_tail (fun _ => 0) h1).2, hg _ h0]
  · by_cases h2 : l.getLast? = some (x k)
    · have h3 : g l.dropLast ≠ 0 := by intro h3; apply hk; simp [h1, h2, h3]
      rw [(BracketStrictness.wordWeight_eq_dropLast_add (fun _ => 0) h2).2, hg _ h3]
    · exfalso; apply hk; simp [h1, h2]

theorem adWord_vec_self (x : Fin 3 → E) (u : Fin 3 → ℤ) : wordBracket₂ x u (vec x u) = 0 := by
  unfold wordBracket₂ vec
  simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single,
    List.cons_append, List.nil_append, smul_sub, Finset.smul_sum, Finsupp.smul_single,
    smul_eq_mul, Finset.sum_sub_distrib]
  rw [sub_eq_zero, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm]

theorem vec_homog (x : Fin 3 → E) (u : Fin 3 → ℤ) : Homog 1 (vec x u) := by
  rw [homog_iff]
  intro l hl
  simp only [vec, Finsupp.finsetSum_apply] at hl
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
  rw [Finsupp.single_apply] at hk
  split_ifs at hk with h
  · rw [← h]; rfl
  · exact absurd rfl hk

theorem vec_apply_x (x : Fin 3 → E) (hx : Function.Injective x) (u : Fin 3 → ℤ) (k : Fin 3) :
    vec x u [x k] = u k := by
  simp only [vec, Finsupp.finsetSum_apply, Finsupp.single_apply, List.cons.injEq, and_true,
    hx.eq_iff]
  simp

theorem adWord_sub_smul (x : Fin 3 → E) (u : Fin 3 → ℤ) (f g : WordCombination₃ E) (μ : ℤ) :
    wordBracket₂ x u (f - μ • g) = wordBracket₂ x u f - μ • wordBracket₂ x u g := by
  rw [← adWordAddMonoidHom_apply, map_sub, map_zsmul]; rfl

end Adw

section Lin
variable {p w₁ r : ℕ} [Fact p.Prime] {Λ : WeightedWordData p w₁} (δ : WordDerivationPair Λ r) {v j : ℕ}

theorem D_fil (hv : v = w₁ + j) (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (n : ℕ) (f : WordCombination₃ Λ.E)
    (hf : f ∈ Fil p Λ.wt n) : δ.D v j u a f ∈ Fil p Λ.wt (n + v) := by
  unfold WordDerivationPair.D
  refine add_mem ((weightOfMultiple_holds p Λ.wt n v _).2
    (add_mem (zsmul_mem_fil p Λ.wt n _ _ (δ.der_fil 0 n f hf))
      (zsmul_mem_fil p Λ.wt n _ _ (δ.der_fil 1 n f hf)))) ?_
  have h1 := (weightOfMultiple_holds p Λ.wt (n + w₁) j _).2 (weightOfBracket_holds p w₁ Λ u n f hf)
  rwa [show n + w₁ + j = n + v by omega] at h1

theorem D_sub_smul (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (f g : WordCombination₃ Λ.E) (μ : ℤ) :
    δ.D v j u a (f - μ • g) = δ.D v j u a f - μ • δ.D v j u a g := by
  unfold WordDerivationPair.D
  rw [adWord_sub_smul, map_sub, map_sub, map_zsmul, map_zsmul]
  module

theorem D_sub (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (f g : WordCombination₃ Λ.E) :
    δ.D v j u a (f - g) = δ.D v j u a f - δ.D v j u a g := by
  simpa using D_sub_smul δ u a f g 1

theorem D_small (hv : v = w₁ + j) (w' : Fin 3 → ℤ) (b : Fin 2 → ℤ)
    (hw : ∀ k, (p : ℤ) ^ r ∣ w' k)
    (hb : ∀ e e', (p : ℤ) ^ r ∣ b 0 * δ.A 0 e e' + b 1 * δ.A 1 e e') (n : ℕ) (f : WordCombination₃ Λ.E)
    (hf : f ∈ Fil p Λ.wt n) : δ.D v j w' b f ∈ Fil p Λ.wt (n + v + r) := by
  unfold WordDerivationPair.D
  refine add_mem ?_ ?_
  · have h1 := (weightOfMultiple_holds p Λ.wt (n + r) v _).2 (δ.der_cong b hb n f hf)
    rwa [show n + r + v = n + v + r by omega] at h1
  · choose w hw' using hw
    have e : wordBracket₂ Λ.x w' f = (p : ℤ) ^ r • wordBracket₂ Λ.x w f := by
      unfold wordBracket₂
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hw' k, mul_smul]
    rw [e]
    have h1 := (weightOfMultiple_holds p Λ.wt (n + w₁) r _).2 (weightOfBracket_holds p w₁ Λ w n f hf)
    have h2 := (weightOfMultiple_holds p Λ.wt (n + w₁ + r) j _).2 h1
    rwa [show n + w₁ + r + j = n + v + r by omega] at h2

theorem D_lin (u u' u'' : Fin 3 → ℤ) (a a' a'' : Fin 2 → ℤ) (f : WordCombination₃ Λ.E) :
    δ.D v j u a f - (δ.D v j u' a' f + δ.D v j u'' a'' f) =
      δ.D v j (u - u' - u'') (a - a' - a'') f := by
  unfold WordDerivationPair.D wordBracket₂
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  module

theorem prj_D (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (d : ℕ) (f : WordCombination₃ Λ.E) :
    prj (d + 1) (δ.D v j u a f) = (p : ℤ) ^ v • (a 0 • δ.der 0 (prj (d + 1) f) +
      a 1 • δ.der 1 (prj (d + 1) f)) + (p : ℤ) ^ j • wordBracket₂ Λ.x u (prj d f) := by
  have h0 : ∀ k, prj (d + 1) (δ.der k f) = δ.der k (prj (d + 1) f) := fun k => by
    simpa using prj_comm (δ.der k) 0 (fun e g hg => by simpa using δ.der_hom k e g hg) (d + 1) f
  have h1 : prj (d + 1) (wordBracket₂ Λ.x u f) = wordBracket₂ Λ.x u (prj d f) :=
    prj_comm (adWordAddMonoidHom Λ.x u) 1 (fun e g hg => adWord_homog Λ.x u e g hg) d f
  unfold WordDerivationPair.D
  rw [← lengthProjHom_apply, map_add, map_zsmul, map_zsmul, map_add, map_zsmul, map_zsmul, lengthProjHom_apply,
    lengthProjHom_apply, lengthProjHom_apply, h0, h0, h1]

theorem prj_D_vec (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (d : ℕ) (hd : 2 ≤ d) :
    prj d (δ.D v j u a (vec Λ.x u)) = 0 := by
  unfold WordDerivationPair.D
  rw [adWord_vec_self, smul_zero, add_zero, ← lengthProjHom_apply, map_zsmul, map_add, map_zsmul, map_zsmul,
    lengthProjHom_apply, lengthProjHom_apply, prj_homog d 1 _ (δ.der_hom 0 1 _ (vec_homog _ _)),
    prj_homog d 1 _ (δ.der_hom 1 1 _ (vec_homog _ _))]
  simp [show (1 : ℕ) ≠ d by omega]

end Lin

section Peel
variable {p w₁ r : ℕ} [Fact p.Prime] {Λ : WeightedWordData p w₁} (δ : WordDerivationPair Λ r) {v j : ℕ}

theorem coef_x_fil (n : ℕ) (f : WordCombination₃ Λ.E) (hf : f ∈ Fil p Λ.wt n) (k : Fin 3) :
    (p : ℤ) ^ (n - w₁) ∣ f [Λ.x k] := by
  have h := (memFil p Λ.wt n f).1 hf [Λ.x k]
  simpa [wordWeight, Λ.x_wt] using h

theorem vec_mem_P (u : Fin 3 → ℤ) : vec Λ.x u ∈ Λ.P :=
  AddSubgroup.sum_mem _ fun k _ => Λ.P_T _ _

theorem vec_fil (u : Fin 3 → ℤ) : vec Λ.x u ∈ Fil p Λ.wt w₁ := by
  refine AddSubgroup.sum_mem _ fun k _ => ?_
  rw [memFil]
  intro l
  rw [Finsupp.single_apply]
  split_ifs with h
  · subst h; simp [wordWeight, Λ.x_wt]
  · exact dvd_zero _

theorem smul_vec_fil (u : Fin 3 → ℤ) (m : ℕ) (hm : w₁ ≤ m) (μ : ℤ)
    (hμ : (p : ℤ) ^ (m - w₁) ∣ μ) : μ • vec Λ.x u ∈ Fil p Λ.wt m := by
  obtain ⟨t, rfl⟩ := hμ
  rw [mul_smul]
  have h := (weightOfMultiple_holds p Λ.wt w₁ (m - w₁) _).2 (zsmul_mem_fil p Λ.wt w₁ t _ (vec_fil u))
  rwa [Nat.add_sub_cancel' hm] at h

theorem peel_K (hv : v = w₁ + j) (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (m : ℕ) (y : WordCombination₃ Λ.E)
    (hD : ∀ d, 2 ≤ d → prj d (δ.D v j u a y) ∈ Fil p Λ.wt (m + v + 1)) (d : ℕ) (hd : 1 ≤ d)
    (h : prj (d + 1) y ∈ Fil p Λ.wt (m + 1)) : wordBracket₂ Λ.x u (prj d y) ∈ Fil p Λ.wt (m + w₁ + 1) := by
  have h1 := hD (d + 1) (by omega)
  rw [prj_D] at h1
  have h2 : (p : ℤ) ^ v • (a 0 • δ.der 0 (prj (d + 1) y) + a 1 • δ.der 1 (prj (d + 1) y)) ∈
      Fil p Λ.wt (m + v + 1) := by
    have h3 := (weightOfMultiple_holds p Λ.wt (m + 1) v _).2
      (add_mem (zsmul_mem_fil p Λ.wt _ (a 0) _ (δ.der_fil 0 _ _ h)) (zsmul_mem_fil p Λ.wt _ (a 1) _ (δ.der_fil 1 _ _ h)))
    rwa [show m + 1 + v = m + v + 1 by omega] at h3
  have h4 := sub_mem h1 h2
  rw [add_sub_cancel_left, show m + v + 1 = m + w₁ + 1 + j by omega] at h4
  exact (weightOfMultiple_holds p Λ.wt _ j _).1 h4

end Peel

section Peel2
variable {p w₁ r : ℕ} [Fact p.Prime] {Λ : WeightedWordData p w₁} (δ : WordDerivationPair Λ r) {v j : ℕ}

theorem peel (hv : v = w₁ + j) (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (k : Fin 3)
    (hk : ¬ (p : ℤ) ∣ u k) (m : ℕ) (hm : w₁ ≤ m) (y : WordCombination₃ Λ.E) (hyP : y ∈ Λ.P)
    (hyF : y ∈ Fil p Λ.wt m)
    (hD : ∀ d, 2 ≤ d → prj d (δ.D v j u a y) ∈ Fil p Λ.wt (m + v + 1)) :
    ∃ μ : ℤ, (p : ℤ) ^ (m - w₁) ∣ μ ∧ y - μ • vec Λ.x u ∈ Fil p Λ.wt (m + 1) := by
  have K := peel_K δ hv u a m y hD
  have strict : ∀ d, 2 ≤ d → prj (d + 1) y ∈ Fil p Λ.wt (m + 1) →
      prj d y ∈ Fil p Λ.wt (m + 1) := by
    intro d hd h
    refine bracketStrictness_holds p w₁ Λ u k hk m (prj d y) (Λ.P_deg y hyP d) ?_
      (prj_fil _ _ _ _ _ hyF) (K d (by omega) h)
    rw [prj_apply, if_neg (by simp only [List.length_singleton]; omega)]
    exact dvd_zero _
  have big : ∀ d, y.support.sup List.length + 1 ≤ d → prj d y = 0 := by
    intro d hd
    ext l
    rw [prj_apply]
    split_ifs with h
    · by_contra hc
      have h5 : l.length ≤ y.support.sup List.length :=
        Finset.le_sup (f := List.length) (Finsupp.mem_support_iff.2 hc)
      omega
    · rfl
  have down : ∀ t d, 2 ≤ d → y.support.sup List.length + 1 ≤ d + t →
      prj d y ∈ Fil p Λ.wt (m + 1) := by
    intro t
    induction t with
    | zero => intro d _ h; rw [big d (by omega)]; exact zero_mem _
    | succ t ih =>
      intro d hd h
      by_cases h' : y.support.sup List.length + 1 ≤ d + t
      · exact ih d hd h'
      · exact strict d hd (ih (d + 1) (by omega) (by omega))
  have h2 : ∀ d, 2 ≤ d → prj d y ∈ Fil p Λ.wt (m + 1) :=
    fun d hd => down (y.support.sup List.length + 1) d hd (by omega)
  have h0 : prj 0 y = 0 := by
    ext l
    rw [prj_apply]
    split_ifs with h
    · rw [List.length_eq_zero_iff.1 h]; exact Λ.P_nil y hyP
    · rfl
  have hK1 := K 1 le_rfl (h2 2 le_rfl)
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  obtain ⟨α', β, hαβ⟩ : IsCoprime (p : ℤ) (u k) := (Prime.coprime_iff_not_dvd hpr).2 hk
  have hcd : (p : ℤ) ^ (m - w₁) ∣ y [Λ.x k] := coef_x_fil m y hyF k
  refine ⟨y [Λ.x k] * β, dvd_mul_of_dvd_left hcd _, ?_⟩
  have hzP : prj 1 y - (y [Λ.x k] * β) • vec Λ.x u ∈ Λ.P :=
    sub_mem (Λ.P_deg y hyP 1) (AddSubgroup.zsmul_mem _ (vec_mem_P u) _)
  have hzF : prj 1 y - (y [Λ.x k] * β) • vec Λ.x u ∈ Fil p Λ.wt m :=
    sub_mem (prj_fil _ _ _ _ _ hyF) (smul_vec_fil u m hm _ (dvd_mul_of_dvd_left hcd _))
  have hzc : (p : ℤ) ^ (m + 1 - w₁) ∣ (prj 1 y - (y [Λ.x k] * β) • vec Λ.x u) [Λ.x k] := by
    have e : (prj 1 y - (y [Λ.x k] * β) • vec Λ.x u) [Λ.x k] = y [Λ.x k] * α' * p := by
      rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, vec_apply_x _ Λ.x_inj, prj_apply,
        if_pos List.length_singleton]
      linear_combination (-(y [Λ.x k])) * hαβ
    rw [e, show m + 1 - w₁ = (m - w₁) + 1 by omega, pow_succ]
    exact mul_dvd_mul (dvd_mul_of_dvd_left hcd _) dvd_rfl
  have hzad : wordBracket₂ Λ.x u (prj 1 y - (y [Λ.x k] * β) • vec Λ.x u) ∈ Fil p Λ.wt (m + w₁ + 1) := by
    rw [adWord_sub_smul, adWord_vec_self, smul_zero, sub_zero]; exact hK1
  have hz1 := bracketStrictness_holds p w₁ Λ u k hk m _ hzP hzc hzF hzad
  refine fil_of_prj _ _ _ _ fun d => ?_
  rw [← lengthProjHom_apply, map_sub, map_zsmul, lengthProjHom_apply, lengthProjHom_apply, prj_homog d 1 _ (vec_homog _ _)]
  rcases Nat.lt_or_ge d 2 with hd | hd
  · interval_cases d
    · rw [h0, if_neg (by omega)]; simp
    · rw [if_pos rfl]; exact hz1
  · rw [if_neg (by omega), smul_zero, sub_zero]; exact h2 d hd

end Peel2

end HomogeneousParts
end B
end PadicSections
