import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingExistence.ThetaBounded
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingExistence.PadicComplexField

noncomputable section
open Classical

namespace PadicSections.G.ResiduesGaloisFixed
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate PadicSections.G.ThetaNormBound

variable {l : ℕ} [Fact l.Prime]

theorem padicComplex_norm_sum_le₃ {ι : Type} (s : Finset ι) (f : ι → ℂ_[l]) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem pow_sub_le (x x' : ℂ_[l]) (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) (i : ℕ) : ‖x' ^ i - x ^ i‖ ≤ ‖x' - x‖ := by
  rw [← Commute.geom_sum₂_mul (Commute.all x' x) i, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  apply padicComplex_norm_sum_le₃ _ _ 1 zero_le_one
  intro j _
  rw [norm_mul, norm_pow, norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hx') (by positivity) (pow_le_one₀ (norm_nonneg _) hx)

theorem norm_l_lt : ‖(l : ℂ_[l])‖ < 1 := by
  rw [(PadicSections.G.PadicComplexField.big l).2.2.2]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)

theorem root_eq (q f : ℕ) (hf : 0 < f) (hq : q = l ^ f) (x x' : ℂ_[l]) (hx : x ^ q = x) (hx' : x' ^ q = x')
    (h1 : ‖x‖ ≤ 1) (h1' : ‖x'‖ ≤ 1) (hd : ‖x - x'‖ < 1) : x = x' := by
  by_contra hne
  have hq1 : 1 ≤ q := by rw [hq]; exact Nat.one_le_pow _ _ (Fact.out : l.Prime).pos
  set S := ∑ i ∈ Finset.range q, x' ^ i * x ^ (q - 1 - i) with hS
  have hS1 : S = 1 := by
    have e := Commute.geom_sum₂_mul (Commute.all x' x) q
    rw [hx, hx'] at e
    have : (S - 1) * (x' - x) = 0 := by rw [sub_mul, e, one_mul, sub_self]
    have hne' : x' - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne')
  have hD : ‖S - (q : ℂ_[l]) * x ^ (q - 1)‖ ≤ ‖x' - x‖ := by
    have : S - (q : ℂ_[l]) * x ^ (q - 1) = ∑ i ∈ Finset.range q, (x' ^ i * x ^ (q - 1 - i) - x ^ (q - 1)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [this]
    apply padicComplex_norm_sum_le₃ _ _ _ (norm_nonneg _)
    intro i hi
    have hi' : i ≤ q - 1 := by have := Finset.mem_range.mp hi; omega
    have : x' ^ i * x ^ (q - 1 - i) - x ^ (q - 1) = x ^ (q - 1 - i) * (x' ^ i - x ^ i) := by
      rw [show q - 1 = (q - 1 - i) + i by omega, pow_add]; simp only [Nat.add_sub_cancel]; ring
    rw [this, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h1)).trans
      (pow_sub_le x x' h1 h1' i)
  have hqn : ‖(q : ℂ_[l]) * x ^ (q - 1)‖ < 1 := by
    have hqq : ‖(q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ f := by rw [hq]; push_cast; rw [norm_pow]
    rw [norm_mul, hqq, norm_pow]
    calc ‖(l : ℂ_[l])‖ ^ f * ‖x‖ ^ (q - 1) ≤ ‖(l : ℂ_[l])‖ ^ f :=
          mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) h1)
      _ < 1 := pow_lt_one₀ (norm_nonneg _) norm_l_lt hf.ne'
  have hd' : ‖x' - x‖ < 1 := by rw [norm_sub_rev]; exact hd
  have : ‖(1 : ℂ_[l])‖ < 1 := by
    rw [← hS1, show S = (S - (q : ℂ_[l]) * x ^ (q - 1)) + (q : ℂ_[l]) * x ^ (q - 1) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hD.trans_lt hd') hqn)
  simp at this

end PadicSections.G.ResiduesGaloisFixed

namespace PadicSections.G.ResiduesGaloisFixed
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate PadicSections.G.ThetaNormBound

variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]}
  {θ₀ : WittVector l O →+* ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1} {q : ℕ} {R0 : Type} [CommRing R0]
  {al : k.1 →+* R0} {A : Subring R0} {pr : A →+* O} {te : O →* A} {θ : R0 →+* ℂ_[l]}

theorem residue_constant_pow_eq_self (hS : IsStrictRingLocalization sh ϖ q al A pr te θ) (hU : IsUniformizerWithResiduePower k ϖ q) (c : k.1) (h : al c ∈ A) :
    (pr ⟨al c, h⟩) ^ q = pr ⟨al c, h⟩ := by
  have hc1 : ‖(c : ℂ_[l])‖ ≤ 1 := by
    have := (hS.str.2.1 ⟨al c, h⟩).1; rwa [show ((⟨al c, h⟩ : A) : R0) = al c from rfl, (hS.cst c).1] at this
  set d : k.1 := c ^ q - c with hdd
  have hdc : (d : ℂ_[l]) = (c : ℂ_[l]) ^ q - c := by rw [hdd]; push_cast; rfl
  have hd1 : ‖(d : ℂ_[l])‖ < 1 := by rw [hdc]; exact (hU.2.2.2 c c.2).2 hc1
  have hd2 : ‖(d : ℂ_[l])‖ ≤ ‖(ϖ : ℂ_[l])‖ := (hU.2.2.2 d d.2).1 hd1
  set e : k.1 := d / ϖ with hee
  have he1 : ‖(e : ℂ_[l])‖ ≤ 1 := by
    rw [hee]; push_cast; rw [norm_div]; exact div_le_one_of_le₀ hd2 (norm_nonneg _)
  have he : al e ∈ A := (hS.cst e).2 he1
  have key : (⟨al c, h⟩ : A) ^ q - ⟨al c, h⟩ = πA hS hU * ⟨al e, he⟩ := by
    apply Subtype.ext
    simp only [SubmonoidClass.coe_pow, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, πA]
    rw [← map_pow, ← map_sub, ← map_mul, hee, mul_div_cancel₀ _ hU.1]
  have h0 : pr (πA hS hU) = 0 := (ker_iff hS hU _).mpr dvd_rfl
  have := congrArg pr key
  rw [map_sub, map_pow, map_mul, h0, zero_mul] at this
  exact sub_eq_zero.mp this

theorem pow_inj (hT : IsTiltOf O sh θ₀) (n : ℕ) : Function.Injective fun a : B => a ^ l ^ n := by
  induction n with
  | zero => intro a b h; simpa using h
  | succ n ih =>
    intro a b h
    simp only [pow_succ, pow_mul] at h
    exact ih (hT.perf.1 h)

theorem fix_of (hT : IsTiltOf O sh θ₀) (f : ℕ) (y : B) (hy : y ^ (l ^ (f + 1)) = y) (g : B ≃+* B)
    (hg : ∀ e : ℕ, sh (g (y ^ e)) = sh (y ^ e)) : g y = y := by
  have hyq : ∀ n : ℕ, y ^ ((l ^ (f + 1)) ^ n) = y := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, ih, hy]
  have hyq' : ∀ e n : ℕ, (y ^ e) ^ ((l ^ (f + 1)) ^ n) = y ^ e := by
    intro e n; rw [← pow_mul, mul_comm, pow_mul, hyq]
  let ξ : ℕ → ℂ_[l] := fun n => sh (y ^ (l ^ (n * f)))
  have e1 : ∀ n : ℕ, (y ^ (l ^ (n * f))) ^ (l ^ n) = y := by
    intro n
    rw [← pow_mul, ← pow_add, show n * f + n = (f + 1) * n by ring, pow_mul, hyq]
  have hξ : ∀ n, ξ (n + 1) ^ l = ξ n := by
    intro n
    simp only [ξ, ← map_pow]
    congr 1
    rw [← pow_mul, ← pow_succ, show (n + 1) * f + 1 = n * f + (f + 1) by ring, pow_add, pow_mul]
    have := hyq' (l ^ (n * f)) 1
    rw [pow_one] at this
    exact this
  obtain ⟨a, _, huniq⟩ := hT.sys ξ hξ
  have P1 : ∀ n (b : B), b ^ l ^ n = y → sh b = ξ n := by
    intro n b hb
    have : b = y ^ (l ^ (n * f)) := pow_inj hT n (by simp only; rw [hb, e1])
    rw [this]
  have P2 : ∀ n (b : B), b ^ l ^ n = g y → sh b = ξ n := by
    intro n b hb
    have : b = g (y ^ (l ^ (n * f))) := pow_inj hT n (by simp only; rw [hb, ← map_pow, e1])
    rw [this, hg]
  rw [huniq _ P2, huniq _ P1]

theorem fix_σ (hS : IsStrictRingLocalization sh ϖ q al A pr te θ) (hT : IsTiltOf O sh θ₀) (hU : IsUniformizerWithResiduePower k ϖ q) (σ : Au l) (hσ : IsIsometryFixingField k σ)
    (g : B ≃+* B) (hg : ∀ b, sh (g b) = σ (sh b)) (c : k.1) (h : al c ∈ A) :
    g (pr ⟨al c, h⟩ : B) = pr ⟨al c, h⟩ := by
  obtain ⟨f1, hf1, hq⟩ := hU.2.2.1
  obtain ⟨f, rfl⟩ : ∃ f, f1 = f + 1 := ⟨f1 - 1, by omega⟩
  set b := pr ⟨al c, h⟩ with hb
  have hyq : (b : B) ^ q = b := by
    have := congrArg Subtype.val (residue_constant_pow_eq_self hS hU c h); simpa using this
  set x := sh (b : B)
  have hx : x ^ q = x := by simp only [x]; rw [← map_pow, hyq]
  have hxc : ‖x - c‖ < 1 := by
    have hk : pr (⟨al c, h⟩ - te b) = 0 := by rw [map_sub, (hS.str.1 _).1, sub_self]
    obtain ⟨a', ha'⟩ := (ker_iff hS hU _).mp hk
    have := congrArg (fun z : A => θ z) ha'
    simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, map_sub, map_mul, πA, (hS.cst _).1,
      (hS.str.1 _).2] at this
    rw [norm_sub_rev, this, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hS.str.2.1 a').1) hU.2.1
  have hσc : σ (c : ℂ_[l]) = c := hσ.2 _ c.2
  have hx' : (σ x) ^ q = σ x := by rw [← map_pow, hx]
  have hx1 : ‖x‖ ≤ 1 := sh_le hT b
  have hxx : ‖x - σ x‖ < 1 := by
    have : x - σ x = (x - c) + σ (c - x) := by rw [map_sub, hσc]; ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hxc ?_)
    rw [hσ.1, norm_sub_rev]; exact hxc
  have heq : x = σ x := root_eq q (f + 1) (by omega) hq x (σ x) hx hx' hx1 (by rw [hσ.1]; exact hx1) hxx
  apply fix_of hT f (b : B) (by rw [← hq]; exact hyq) g
  intro e
  rw [hg, map_pow, map_pow, ← heq]

end PadicSections.G.ResiduesGaloisFixed
