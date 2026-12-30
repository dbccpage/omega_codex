import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.CharacterCounting
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Gln.Functoriality.SmallRank.Curves.MoretBailly.CongruentUnits
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.Statements.DiagonalCurves.EntireLFunctions
import Gln.Functoriality.SmallRank.Statements.DiagonalCurves.Automorphy
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Main
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.AutomorphicInduction
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
section
open Polynomial NumberField IntermediateField
noncomputable section
namespace DiagonalCurves.JacobiSumHeckeCharacter

lemma ext_aut {α β : ℂ} (hα : IsIntegral ℚ α) (hβ : aeval β (minpoly ℚ α) = 0) : ∃ ρ : ℂ ≃+* ℂ, ρ α = β := by
  have : FiniteDimensional ℚ ℚ⟮α⟯ := adjoin.finiteDimensional hα
  have : NumberField ℚ⟮α⟯ := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have hm : β ∈ (minpoly ℚ α).aroots ℂ := mem_aroots.2 ⟨minpoly.ne_zero hα, hβ⟩
  set φ : ℚ⟮α⟯ →ₐ[ℚ] ℂ := (algHomAdjoinIntegralEquiv ℚ hα).symm ⟨β, hm⟩ with hφd
  have hφ : φ (AdjoinSimple.gen ℚ α) = β := algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hα _
  obtain ⟨ρ, hρ⟩ := CellEstimates.HeckeCongruences.exists_aut ((algebraMap ℚ⟮α⟯ ℂ).comp (algebraMap (𝓞 ℚ⟮α⟯) ℚ⟮α⟯))
    ((φ : ℚ⟮α⟯ →+* ℂ).comp (algebraMap (𝓞 ℚ⟮α⟯) ℚ⟮α⟯))
  obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 ℚ⟮α⟯) (AdjoinSimple.gen ℚ α)
  refine ⟨ρ, ?_⟩
  have h1 : α = algebraMap ℚ⟮α⟯ ℂ (AdjoinSimple.gen ℚ α) := rfl
  have h2 : ρ (algebraMap ℚ⟮α⟯ ℂ (AdjoinSimple.gen ℚ α)) = φ (AdjoinSimple.gen ℚ α) := by
    rw [← hab, map_div₀, map_div₀, map_div₀]
    exact congrArg₂ (· / ·) (hρ a) (hρ b)
  rw [← hφ]; exact h2

lemma norm_coeff {p : ℕ} [Fact p.Prime] (s : Multiset (PadicAlgClosureField p)) (h : ∀ r ∈ s, ‖r‖ ≤ 1) (n : ℕ) :
    ‖((s.map fun r => X - C r).prod).coeff n‖ ≤ 1 := by
  induction s using Multiset.induction_on generalizing n with
  | empty => simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]; split_ifs <;> simp
  | cons r s ih =>
    have ih' := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.prod_cons]
    have hr := h r (Multiset.mem_cons_self _ _)
    cases n with
    | zero =>
      rw [mul_coeff_zero]; simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, norm_mul, norm_neg]
      exact mul_le_one₀ hr (norm_nonneg _) (ih' 0)
    | succ n =>
      rw [coeff_X_sub_C_mul]
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ih' n) ?_)
      rw [norm_neg, norm_mul]; exact mul_le_one₀ hr (norm_nonneg _) (ih' _)

lemma int_of_norm {c : ℚ} (h : ∀ (p : ℕ) [Fact p.Prime], ‖(c : ℚ_[p])‖ ≤ 1) : c.den = 1 := by
  by_contra hd
  have : Fact c.den.minFac.Prime := ⟨Nat.minFac_prime hd⟩
  set p := c.den.minFac
  have hpd : p ∣ c.den := Nat.minFac_dvd _
  have hN : ∀ k : ℤ, ‖(k : ℚ_[p])‖ < 1 ↔ (p : ℤ) ∣ k := fun k => by
    rw [← PadicInt.norm_int_lt_one_iff_dvd, ← PadicInt.padic_norm_e_of_padicInt]; simp
  have h1 : ‖((c.den : ℤ) : ℚ_[p])‖ < 1 := (hN _).2 (by exact_mod_cast hpd)
  have h2 : ((c.num : ℤ) : ℚ_[p]) = (c : ℚ_[p]) * ((c.den : ℤ) : ℚ_[p]) := by
    have := Rat.mul_den_eq_num c
    exact_mod_cast congrArg (fun x : ℚ => (x : ℚ_[p])) this.symm
  have h3 : ‖((c.num : ℤ) : ℚ_[p])‖ < 1 := by
    rw [h2, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (h p)).trans_lt h1
  have h4 : (p : ℤ) ∣ c.num := (hN _).1 h3
  have h5 : p ∣ c.num.natAbs := Int.natCast_dvd.1 h4
  exact Nat.not_coprime_of_dvd_of_dvd (Fact.out : p.Prime).one_lt h5 hpd c.reduced

lemma isIntegral_int_of_padic_norm_le_one {α : ℂ} (hα : IsIntegral ℚ α)
    (h : ∀ (p : ℕ) [Fact p.Prime] (jj : ℂ ≃+* PadicAlgClosureField p), ‖jj α‖ ≤ 1) : IsIntegral ℤ α := by
  set f := minpoly ℚ α with hf
  have hm := minpoly.monic hα
  have hc : ∀ n (p : ℕ) [Fact p.Prime], ‖((f.coeff n : ℚ) : ℚ_[p])‖ ≤ 1 := by
    intro n p _
    obtain ⟨j0⟩ := CellEstimates.HeckeCongruences.exists_iota p
    set P := f.map (algebraMap ℚ (PadicAlgClosureField p)) with hP
    have hs : P.Splits := IsAlgClosed.splits P
    have hroots : ∀ r ∈ P.roots, ‖r‖ ≤ 1 := by
      intro r hr
      have hr0 : aeval r f = 0 := by
        have := (mem_roots'.1 hr).2
        rwa [IsRoot, hP, eval_map_algebraMap] at this
      have h1 : aeval (j0 r) f = 0 := by
        have := Polynomial.aeval_algHom_apply (j0 : PadicAlgClosureField p →+* ℂ).toRatAlgHom r f
        rw [hr0, map_zero] at this
        exact this
      obtain ⟨ρ, hρ⟩ := ext_aut hα h1
      have := h p (ρ.trans j0.symm)
      simpa [hρ] using this
    have h2 := norm_coeff P.roots hroots n
    rw [← hs.eq_prod_roots_of_monic (hm.map _), hP, coeff_map] at h2
    have h3 : algebraMap ℚ (PadicAlgClosureField p) (f.coeff n) = algebraMap ℚ_[p] (PadicAlgClosureField p) ((f.coeff n : ℚ) : ℚ_[p]) := by simp
    rw [h3] at h2
    exact (PadicAlgCl.norm_extends p _).symm.trans_le h2
  have hl : f ∈ lifts (algebraMap ℤ ℚ) := (lifts_iff_coeff_lifts _).2 fun n => ⟨(f.coeff n).num, by
    have h1 := int_of_norm (fun p _ => hc n p)
    have := Rat.den_eq_one_iff (f.coeff n) |>.1 h1
    simpa using this⟩
  obtain ⟨g, hg, -, hgm⟩ := lifts_and_natDegree_eq_and_monic hl hm
  refine ⟨g, hgm, ?_⟩
  have := minpoly.aeval ℚ α
  rw [← hf, ← hg, aeval_def, eval₂_map] at this
  rwa [← IsScalarTower.algebraMap_eq ℤ ℚ ℂ] at this

lemma norm_eq_one_of_conj_norm_le_one {x : ℂ} (hx : IsIntegral ℤ x) (h0 : x ≠ 0) (h : ∀ ρ : ℂ ≃+* ℂ, ‖ρ x‖ ≤ 1) : ‖x‖ = 1 := by
  have hα : IsIntegral ℚ x := hx.tower_top
  have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hα
  have : NumberField ℚ⟮x⟯ := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  set y := AdjoinSimple.gen ℚ x with hyd
  have hyx : algebraMap ℚ⟮x⟯ ℂ y = x := rfl
  have hy : IsIntegral ℤ y := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ⟮x⟯ ℂ).injective).1 (by rwa [hyx])
  have hy0 : y ≠ 0 := fun e => h0 (by rw [← hyx, e, map_zero])
  obtain ⟨n, hn, hp⟩ := Embeddings.pow_eq_one_of_norm_le_one ℚ⟮x⟯ ℂ hy0 hy fun φ => by
    obtain ⟨ρ, hρ⟩ := CellEstimates.HeckeCongruences.exists_aut ((algebraMap ℚ⟮x⟯ ℂ).comp (algebraMap (𝓞 ℚ⟮x⟯) ℚ⟮x⟯))
      (φ.comp (algebraMap (𝓞 ℚ⟮x⟯) ℚ⟮x⟯))
    have h2 : ρ x = φ y := hρ ⟨y, hy⟩
    rw [← h2]; exact h ρ
  have : x ^ n = 1 := by rw [← hyx, ← map_pow, hp, map_one]
  exact Complex.norm_eq_one_of_pow_eq_one this hn.ne'

lemma mean_eq {α : Type} (S : Finset α) (z : α → ℂ) (hz : ∀ a ∈ S, ‖z a‖ = 1) (B : ℂ)
    (hB : B * S.card = ∑ a ∈ S, z a) (hn : ‖B‖ = 1) : ∀ a ∈ S, z a = B := by
  have hnz : ∀ a ∈ S, Complex.normSq (z a) = 1 := fun a ha => by
    rw [Complex.normSq_eq_norm_sq, hz a ha]; norm_num
  have hnB : Complex.normSq B = 1 := by rw [Complex.normSq_eq_norm_sq, hn]; norm_num
  have hs : ∑ a ∈ S, Complex.normSq (z a - B) = 0 := by
    have h1 : ∀ a ∈ S, Complex.normSq (z a - B) = 2 - 2 * (z a * (starRingEnd ℂ) B).re := fun a ha => by
      rw [Complex.normSq_sub, hnz a ha, hnB]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul, ← hB]
    have h2 : B * (S.card : ℂ) * (starRingEnd ℂ) B = (S.card : ℂ) * (Complex.normSq B : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self]; ring
    rw [h2, hnB]; simp; ring
  intro a ha
  have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Complex.normSq_nonneg _).1 hs a ha
  exact sub_eq_zero.1 (Complex.normSq_eq_zero.1 this)
end DiagonalCurves.JacobiSumHeckeCharacter
end
end
section
open Finset
noncomputable section
namespace DiagonalCurves.JacobiSumHeckeCharacter

def DoubleFourierCoefficient (e : ℕ) (F : ℕ → ℕ → ℂ) (ξ η : ℂ) : ℂ :=
  (∑ a ∈ range e ×ˢ range e, F a.1 a.2 * ξ ^ a.1 * η ^ a.2) / (e : ℂ) ^ 2

def TT (e : ℕ) (F : ℕ → ℕ → ℂ) : Prop := ∀ ξ η : ℂ, ξ ^ e = 1 → η ^ e = 1 → IsIntegral ℤ (DoubleFourierCoefficient e F ξ η)

lemma TT.add {e : ℕ} {F G} (hF : TT e F) (hG : TT e G) : TT e (F + G) := fun ξ η h1 h2 => by
  have : DoubleFourierCoefficient e (F + G) ξ η = DoubleFourierCoefficient e F ξ η + DoubleFourierCoefficient e G ξ η := by
    simp only [DoubleFourierCoefficient, ← add_div, ← sum_add_distrib, Pi.add_apply, add_mul]
  rw [this]; exact (hF ξ η h1 h2).add (hG ξ η h1 h2)

lemma TT.neg {e : ℕ} {F} (hF : TT e F) : TT e (-F) := fun ξ η h1 h2 => by
  have : DoubleFourierCoefficient e (-F) ξ η = -DoubleFourierCoefficient e F ξ η := by
    simp only [DoubleFourierCoefficient, ← neg_div, ← sum_neg_distrib, Pi.neg_apply, neg_mul]
  rw [this]; exact (hF ξ η h1 h2).neg

lemma TT.zero {e : ℕ} : TT e 0 := fun ξ η _ _ => by
  have : DoubleFourierCoefficient e 0 ξ η = 0 := by simp [DoubleFourierCoefficient]
  rw [this]; exact isIntegral_zero

def MultiplierSubring₃ (e : ℕ) : Subring (ℕ → ℕ → ℂ) where
  carrier := {G | ∀ F, TT e F → TT e (G * F)}
  mul_mem' := fun {a b} ha hb F hF => by rw [mul_assoc]; exact ha _ (hb _ hF)
  one_mem' := fun F hF => by rwa [one_mul]
  add_mem' := fun {a b} ha hb F hF => by rw [add_mul]; exact (ha _ hF).add (hb _ hF)
  zero_mem' := fun F _ => by rw [zero_mul]; exact TT.zero
  neg_mem' := fun {a} ha F hF => by rw [neg_mul]; exact (ha _ hF).neg

lemma mon_mem {e : ℕ} {α β : ℂ} (hα : α ^ e = 1) (hβ : β ^ e = 1) : (fun i j => α ^ i * β ^ j) ∈ MultiplierSubring₃ e := fun F hF ξ η h1 h2 => by
  have : DoubleFourierCoefficient e ((fun i j => α ^ i * β ^ j) * F) ξ η = DoubleFourierCoefficient e F (α * ξ) (β * η) := by
    simp only [DoubleFourierCoefficient, Pi.mul_apply, mul_pow]
    congr 1; refine sum_congr rfl fun a _ => ?_
    ring
  rw [this]; exact hF _ _ (by rw [mul_pow, hα, h1, one_mul]) (by rw [mul_pow, hβ, h2, one_mul])

lemma geom_int {e : ℕ} (he : 0 < e) {ξ : ℂ} (h : ξ ^ e = 1) : IsIntegral ℤ ((∑ i ∈ range e, ξ ^ i) / (e : ℂ)) := by
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  by_cases h1 : ξ = 1
  · simp [h1, he']; exact isIntegral_one
  · have : ∑ i ∈ range e, ξ ^ i = 0 := by
      have := mul_geom_sum ξ e
      rw [h, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h1)
    rw [this, zero_div]; exact isIntegral_zero

lemma one_TT {e : ℕ} (he : 0 < e) : TT e 1 := fun ξ η h1 h2 => by
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have : DoubleFourierCoefficient e 1 ξ η = ((∑ i ∈ range e, ξ ^ i) / (e : ℂ)) * ((∑ i ∈ range e, η ^ i) / (e : ℂ)) := by
    simp only [DoubleFourierCoefficient, Pi.one_apply, one_mul, sum_product, div_mul_div_comm, sum_mul_sum, sq]
  rw [this]; exact (geom_int he h1).mul (geom_int he h2)

lemma root_int {e : ℕ} (he : 0 < e) {ξ : ℂ} (h : ξ ^ e = 1) : IsIntegral ℤ ξ :=
  IsIntegral.of_pow he (h ▸ isIntegral_one)

lemma sum_root {e : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ e) {i : ℕ} (hi : i < e) :
    ∑ u ∈ range e, (ζ ^ u) ^ i = if i = 0 then (e : ℂ) else 0 := by
  split_ifs with h0
  · simp [h0]
  · have h1 : ζ ^ i ≠ 1 := hζ.pow_ne_one_of_pos_of_lt h0 hi
    have := mul_geom_sum (ζ ^ i) e
    rw [← pow_mul, mul_comm i e, pow_mul, hζ.pow_eq_one, one_pow, sub_self] at this
    have h2 := (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h1)
    rw [← h2]; exact sum_congr rfl fun u _ => pow_right_comm _ _ _

theorem fin_step {e : ℕ} (he : 3 ≤ e) (Ψ ε : ℕ → ℕ → ℂ) (hΨ : Ψ ∈ MultiplierSubring₃ e)
    (h1 : ∀ i < e, ∀ j < e, IsIntegral ℤ ((Ψ i j - ε i j) / (e : ℂ) ^ 2))
    (h2 : ∀ ρ : ℂ ≃+* ℂ, ∀ i < e, ∀ j < e, ‖ρ (ε i j)‖ = 1)
    (h3 : ∀ i, 0 < i → i < e → ε i 0 = 1) (h4 : ∀ j, 0 < j → j < e → ε 0 j = 1) :
    ∀ i < e, ∀ j < e, ε i j = 1 := by
  have he0 : 0 < e := by omega
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he0.ne'
  have hT : TT e Ψ := by simpa using hΨ 1 (one_TT he0)
  have hint : ∀ ξ η : ℂ, ξ ^ e = 1 → η ^ e = 1 → IsIntegral ℤ (DoubleFourierCoefficient e ε ξ η) := fun ξ η a b => by
    have : DoubleFourierCoefficient e ε ξ η = DoubleFourierCoefficient e Ψ ξ η - ∑ a ∈ range e ×ˢ range e, (Ψ a.1 a.2 - ε a.1 a.2) / (e : ℂ) ^ 2 * ξ ^ a.1 * η ^ a.2 := by
      simp only [DoubleFourierCoefficient]
      rw [sum_div, sum_div, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      field_simp; ring
    rw [this]
    refine (hT ξ η a b).sub (IsIntegral.sum _ fun c hc => ?_)
    have hc' := mem_product.1 hc
    exact ((h1 _ (mem_range.1 hc'.1) _ (mem_range.1 hc'.2)).mul ((root_int he0 a).pow _)).mul ((root_int he0 b).pow _)
  have hnr : ∀ (ρ : ℂ ≃+* ℂ) (ξ : ℂ), ξ ^ e = 1 → ‖ρ ξ‖ = 1 := fun ρ ξ h =>
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, h, map_one]) he0.ne'
  have hle : ∀ (ρ : ℂ ≃+* ℂ) (ξ η : ℂ), ξ ^ e = 1 → η ^ e = 1 → ‖ρ (DoubleFourierCoefficient e ε ξ η)‖ ≤ 1 := fun ρ ξ η a b => by
    simp only [DoubleFourierCoefficient, map_div₀, map_sum, map_mul, map_pow, map_natCast, norm_div, norm_pow, Complex.norm_natCast]
    rw [div_le_one (by positivity)]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ c ∈ range e ×ˢ range e, ‖ρ (ε c.1 c.2) * ρ ξ ^ c.1 * ρ η ^ c.2‖ = 1 := fun c hc => by
      have hc' := mem_product.1 hc
      rw [norm_mul, norm_mul, norm_pow, norm_pow, hnr ρ ξ a, hnr ρ η b, h2 ρ _ (mem_range.1 hc'.1) _ (mem_range.1 hc'.2)]
      simp
    rw [sum_congr rfl this]; simp [sq]
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ e := ⟨_, Complex.isPrimitiveRoot_exp e he0.ne'⟩
  have hroot : ∀ u : ℕ, (ζ ^ u) ^ e = 1 := fun u => by rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  have hsum : ∑ u ∈ range e, ∑ v ∈ range e, DoubleFourierCoefficient e ε (ζ ^ u) (ζ ^ v) = ε 0 0 := by
    have : ∀ u v, DoubleFourierCoefficient e ε (ζ ^ u) (ζ ^ v) = ∑ a ∈ range e ×ˢ range e, ε a.1 a.2 / (e : ℂ) ^ 2 * ((ζ ^ u) ^ a.1 * (ζ ^ v) ^ a.2) := fun u v => by
      simp only [DoubleFourierCoefficient]; rw [sum_div]; refine sum_congr rfl fun a _ => ?_
      field_simp
    simp only [this]
    rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
    have h5 : ∀ a ∈ range e ×ˢ range e, ∑ u ∈ range e, ∑ v ∈ range e, ε a.1 a.2 / (e : ℂ) ^ 2 * ((ζ ^ u) ^ a.1 * (ζ ^ v) ^ a.2) =
        ε a.1 a.2 / (e : ℂ) ^ 2 * ((if a.1 = 0 then (e : ℂ) else 0) * (if a.2 = 0 then (e : ℂ) else 0)) := fun a ha => by
      have ha' := mem_product.1 ha
      rw [← sum_root hζ (mem_range.1 ha'.1), ← sum_root hζ (mem_range.1 ha'.2), sum_mul_sum, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]
    rw [sum_congr rfl h5, sum_eq_single (0, 0)]
    · simp; field_simp
    · rintro ⟨a, b⟩ - hab
      by_cases ha : a = 0
      · have hb : b ≠ 0 := fun hb => hab (by simp [ha, hb])
        simp [hb]
      · simp [ha]
    · intro h; exact absurd (mem_product.2 ⟨mem_range.2 he0, mem_range.2 he0⟩) h
  have h00 : ε 0 0 ≠ 0 := fun h => by
    have := h2 (RingEquiv.refl ℂ) 0 he0 0 he0
    simp [h] at this
  obtain ⟨ξ, η, hξ, hη, hB⟩ : ∃ ξ η : ℂ, ξ ^ e = 1 ∧ η ^ e = 1 ∧ DoubleFourierCoefficient e ε ξ η ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h00 (by rw [← hsum]; exact sum_eq_zero fun u _ => sum_eq_zero fun v _ => hc _ _ (hroot u) (hroot v))
  have hB1 : ‖DoubleFourierCoefficient e ε ξ η‖ = 1 := norm_eq_one_of_conj_norm_le_one (hint ξ η hξ hη) hB fun ρ => hle ρ ξ η hξ hη
  have hall := mean_eq (range e ×ˢ range e) (fun a => ε a.1 a.2 * ξ ^ a.1 * η ^ a.2) (fun c hc => by
      have hc' := mem_product.1 hc
      have := h2 (RingEquiv.refl ℂ) _ (mem_range.1 hc'.1) _ (mem_range.1 hc'.2)
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_eq_one_of_pow_eq_one hξ he0.ne',
        Complex.norm_eq_one_of_pow_eq_one hη he0.ne']
      simpa using this) (DoubleFourierCoefficient e ε ξ η) (by
      simp only [DoubleFourierCoefficient, card_product, card_range]; push_cast; field_simp) hB1
  have hv : ∀ i < e, ∀ j < e, ε i j * ξ ^ i * η ^ j = DoubleFourierCoefficient e ε ξ η := fun i hi j hj =>
    hall (i, j) (mem_product.2 ⟨mem_range.2 hi, mem_range.2 hj⟩)
  have hξ0 : ξ ≠ 0 := fun h => by simp [h, he0.ne'] at hξ
  have hη0 : η ≠ 0 := fun h => by simp [h, he0.ne'] at hη
  have a1 := hv 1 (by omega) 0 he0
  have a2 := hv 2 (by omega) 0 he0
  have b1 := hv 0 he0 1 (by omega)
  have b2 := hv 0 he0 2 (by omega)
  rw [h3 1 (by omega) (by omega)] at a1
  rw [h3 2 (by omega) (by omega)] at a2
  rw [h4 1 (by omega) (by omega)] at b1
  rw [h4 2 (by omega) (by omega)] at b2
  simp only [pow_zero, mul_one, one_mul, pow_one] at a1 a2 b1 b2
  have x1 : ξ = 1 := by
    have : ξ * ξ = ξ * 1 := by rw [mul_one, ← sq, a2, ← a1]
    exact mul_left_cancel₀ hξ0 this
  have y1 : η = 1 := by
    have : η * η = η * 1 := by rw [mul_one, ← sq, b2, ← b1]
    exact mul_left_cancel₀ hη0 this
  intro i hi j hj
  have := hv i hi j hj
  rw [← a1, x1, y1] at this
  simpa using this
end DiagonalCurves.JacobiSumHeckeCharacter
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace DiagonalCurves.JacobiSumHeckeCharacter

lemma pe {G : Type*} [Monoid G] {x : G} {e : ℕ} (h : orderOf x = e) : x ^ e = 1 := by
  subst h; exact pow_orderOf_eq_one x

lemma de {G : Type*} [Monoid G] {x : G} {e a : ℕ} (h : orderOf x = e) (hp : x ^ a = 1) : e ∣ a := by
  subst h; exact orderOf_dvd_of_pow_eq_one hp

section gen
variable {k : Type} [Field k] [Fintype k]

lemma jac_abs (ψ φ : MulChar k ℂ) (h1 : ψ ≠ 1) (h2 : φ ≠ 1) (h3 : ψ * φ ≠ 1) :
    ‖jacobiSum ψ φ‖ ^ 2 = (Fintype.card k : ℝ) := by
  have hc : ringChar ℂ ≠ ringChar k := by
    rw [ringChar.eq_zero]; exact (CharP.ringChar_ne_zero_of_finite k).symm
  have h4 := jacobiSum_mul_jacobiSum_inv hc h1 h2 h3
  have h5 : jacobiSum ψ⁻¹ φ⁻¹ = (starRingEnd ℂ) (jacobiSum ψ φ) := by
    simp only [jacobiSum, map_sum, map_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← MulChar.star_apply', ← MulChar.star_apply']; rfl
  rw [h5, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h4
  exact_mod_cast h4

lemma jac_rho (ρ : ℂ ≃+* ℂ) (χ : MulChar k ℂ) {e i j : ℕ} (ho : orderOf χ = e) (hi : ¬ e ∣ i) (hj : ¬ e ∣ j)
    (hij : ¬ e ∣ i + j) : ‖ρ (jacobiSum (χ ^ i) (χ ^ j))‖ ^ 2 = (Fintype.card k : ℝ) := by
  have hne : ∀ a, ¬ e ∣ a → (χ ^ a).ringHomComp (ρ : ℂ →+* ℂ) ≠ 1 := fun a ha => by
    rw [MulChar.ringHomComp_ne_one_iff ρ.injective]
    exact fun h => ha (de ho h)
  have := jacobiSum_ringHomComp (χ ^ i) (χ ^ j) (ρ : ℂ →+* ℂ)
  have h2 : ρ (jacobiSum (χ ^ i) (χ ^ j)) = jacobiSum ((χ ^ i).ringHomComp (ρ : ℂ →+* ℂ)) ((χ ^ j).ringHomComp (ρ : ℂ →+* ℂ)) := this.symm
  rw [h2]
  refine jac_abs _ _ (hne i hi) (hne j hj) ?_
  rw [← MulChar.ringHomComp_mul, ← pow_add]; exact hne _ hij

lemma jac_mem {e : ℕ} (χ : MulChar k ℂ) (h : χ ^ e = 1) : (fun i j => jacobiSum (χ ^ i) (χ ^ j)) ∈ MultiplierSubring₃ e := by
  have : (fun i j => jacobiSum (χ ^ i) (χ ^ j)) = ∑ y : k, fun i j => (χ ^ i) y * (χ ^ j) (1 - y) := by
    funext i j; simp [jacobiSum, Finset.sum_apply]
  rw [this]
  refine sum_mem fun y _ => ?_
  by_cases h0 : y = 0
  · have : (fun i j => (χ ^ i) y * (χ ^ j) (1 - y)) = 0 := by funext i j; simp [h0, MulChar.map_zero]
    rw [this]; exact zero_mem _
  by_cases h1 : 1 - y = 0
  · have : (fun i j => (χ ^ i) y * (χ ^ j) (1 - y)) = 0 := by funext i j; simp [h1, MulChar.map_zero]
    rw [this]; exact zero_mem _
  have hu : ∀ z : k, z ≠ 0 → (∀ n, (χ ^ n) z = χ z ^ n) ∧ χ z ^ e = 1 := fun z hz => by
    have h2 : ∀ n, (χ ^ n) z = χ z ^ n := fun n => MulChar.pow_apply_coe χ n (Units.mk0 z hz)
    refine ⟨h2, ?_⟩
    rw [← h2, h]; exact MulChar.one_apply (isUnit_iff_ne_zero.2 hz)
  have : (fun i j => (χ ^ i) y * (χ ^ j) (1 - y)) = fun i j => χ y ^ i * χ (1 - y) ^ j := by
    funext i j; rw [(hu y h0).1, (hu _ h1).1]
  rw [this]
  exact mon_mem (hu y h0).2 (hu _ h1).2

end gen

variable {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {e : ℕ}

lemma card_q (D : Sym K ι e) (w : RamanujanSelberg.Pl K) : (letI := D.fin w; Fintype.card (𝓞 K ⧸ w.asIdeal)) = Ideal.absNorm w.asIdeal := by
  letI := D.fin w
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]

lemma J_rho (D : Sym K ι e) (ρ : ℂ ≃+* ℂ) {w : RamanujanSelberg.Pl K} (ho : orderOf (D.χ w) = e) {i j : ℕ} (hi : ¬ e ∣ i)
    (hj : ¬ e ∣ j) (hij : ¬ e ∣ i + j) : ‖ρ (D.J i j w)‖ ^ 2 = (Ideal.absNorm w.asIdeal : ℝ) := by
  have hmax : w.asIdeal.IsMaximal := w.isPrime.isMaximal w.ne_bot
  letI := Ideal.Quotient.field w.asIdeal
  letI := D.fin w
  have hJ : D.J i j w = -jacobiSum (D.χ w ^ i) (D.χ w ^ j) := rfl
  rw [hJ, map_neg, norm_neg, jac_rho ρ _ ho hi hj hij, ← card_q D w]

lemma J_mem (D : Sym K ι e) {w : RamanujanSelberg.Pl K} (ho : orderOf (D.χ w) = e) : (fun i j => D.J i j w) ∈ MultiplierSubring₃ e := by
  have hmax : w.asIdeal.IsMaximal := w.isPrime.isMaximal w.ne_bot
  letI := Ideal.Quotient.field w.asIdeal
  letI := D.fin w
  exact neg_mem (jac_mem (D.χ w) (pe ho))

lemma J_i0 (D : Sym K ι e) {w : RamanujanSelberg.Pl K} (ho : orderOf (D.χ w) = e) {i : ℕ} (hi : ¬ e ∣ i) : D.J i 0 w = 1 := by
  have hmax : w.asIdeal.IsMaximal := w.isPrime.isMaximal w.ne_bot
  letI := Ideal.Quotient.field w.asIdeal
  letI := D.fin w
  have hJ : D.J i 0 w = -jacobiSum (D.χ w ^ i) (D.χ w ^ 0) := rfl
  rw [hJ, pow_zero, jacobiSum_comm, jacobiSum_one_nontrivial (fun h => hi (de ho h)), neg_neg]

lemma J_0j (D : Sym K ι e) {w : RamanujanSelberg.Pl K} (ho : orderOf (D.χ w) = e) {j : ℕ} (hj : ¬ e ∣ j) : D.J 0 j w = 1 := by
  have hmax : w.asIdeal.IsMaximal := w.isPrime.isMaximal w.ne_bot
  letI := Ideal.Quotient.field w.asIdeal
  letI := D.fin w
  have hJ : D.J 0 j w = -jacobiSum (D.χ w ^ 0) (D.χ w ^ j) := rfl
  rw [hJ, pow_zero, jacobiSum_one_nontrivial (fun h => hj (de ho h)), neg_neg]

lemma J_00 (D : Sym K ι e) (w : RamanujanSelberg.Pl K) : D.J 0 0 w = 2 - (Ideal.absNorm w.asIdeal : ℂ) := by
  have hmax : w.asIdeal.IsMaximal := w.isPrime.isMaximal w.ne_bot
  letI := Ideal.Quotient.field w.asIdeal
  letI := D.fin w
  have hJ : D.J 0 0 w = -jacobiSum (D.χ w ^ 0) (D.χ w ^ 0) := rfl
  rw [hJ, pow_zero, jacobiSum_one_one, ← card_q D w]; ring

lemma J_inv (D : Sym K ι e) {w : RamanujanSelberg.Pl K} (ho : orderOf (D.χ w) = e) {i j : ℕ} (hi : ¬ e ∣ i) (hij : i + j = e) :
    D.J i j w ^ 2 = 1 := by
  have hmax : w.asIdeal.IsMaximal := w.isPrime.isMaximal w.ne_bot
  letI := Ideal.Quotient.field w.asIdeal
  letI := D.fin w
  have hJ : D.J i j w = -jacobiSum (D.χ w ^ i) (D.χ w ^ j) := rfl
  have h1 : D.χ w ^ j = (D.χ w ^ i)⁻¹ := eq_inv_of_mul_eq_one_right (by
    rw [← pow_add, hij]; exact pe ho)
  rw [hJ, h1, jacobiSum_nontrivial_inv (fun h => hi (de ho h)), neg_neg, sq, ← map_mul]
  simp
end DiagonalCurves.JacobiSumHeckeCharacter
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace DiagonalCurves.JacobiSumHeckeCharacter

lemma ty_add_ty_eq_one_of_coprime {e i j a b : ℕ} (he : 0 < e) (ha : a.Coprime e) (hab : e ∣ a + b) (hi : ¬ e ∣ i) (hj : ¬ e ∣ j)
    (hij : ¬ e ∣ i + j) : ty e i j a + ty e i j b = 1 := by
  have hz : ∀ c, ¬ e ∣ c → (a * c) % e ≠ 0 := fun c hc h =>
    hc (ha.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h))
  have hs : ∀ c, ¬ e ∣ c → (a * c) % e + (b * c) % e = e := fun c hc => by
    have h1 : e ∣ a * c + b * c := by rw [← Nat.add_mul]; exact hab.mul_right c
    have h2 : e ∣ (a * c) % e + (b * c) % e := by
      rw [Nat.dvd_iff_mod_eq_zero, ← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd h1
    have h3 := hz c hc
    have h4 := Nat.mod_lt (a * c) he
    have h5 := Nat.mod_lt (b * c) he
    exact Nat.eq_of_dvd_of_lt_two_mul (by omega) h2 (by omega)
  have hne : (a * i) % e + (a * j) % e ≠ e := fun h => by
    have h1 : e ∣ a * i + a * j := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h]; simp
    rw [← Nat.mul_add] at h1
    exact hij (ha.symm.dvd_of_dvd_mul_left h1)
  have h1 := hs i hi
  have h2 := hs j hj
  unfold ty
  split_ifs <;> omega

variable {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {e : ℕ}

lemma t_cop (D : Sym K ι e) (he0 : 0 < e) {t : (K →+* ℂ) → ℕ} (ht : ∀ τ, ι D.ζ = τ D.ζ ^ t τ) (τ : K →+* ℂ) :
    (t τ).Coprime e := by
  have h1 : IsPrimitiveRoot (τ D.ζ) e :=
    D.prim.map_of_injective (f := τ.comp (algebraMap (𝓞 K) K)) (τ.injective.comp RingOfIntegers.coe_injective)
  have h2 : IsPrimitiveRoot (ι D.ζ) e :=
    D.prim.map_of_injective (f := ι.comp (algebraMap (𝓞 K) K)) (ι.injective.comp RingOfIntegers.coe_injective)
  rw [ht τ] at h2
  exact (h1.pow_iff_coprime he0 _).1 h2

theorem R_norm (D : Sym K ι e) (he0 : 0 < e) {t : (K →+* ℂ) → ℕ} (ht : ∀ τ, ι D.ζ = τ D.ζ ^ t τ) (ρ : ℂ ≃+* ℂ)
    (x : 𝓞 K) {i j : ℕ} (hi : ¬ e ∣ i) (hj : ¬ e ∣ j) (hij : ¬ e ∣ i + j) :
    ‖ρ (∏ τ : K →+* ℂ, τ x ^ ty e i j (t τ))‖ ^ 2 = ∏ τ : K →+* ℂ, ‖τ x‖ := by
  let E : (K →+* ℂ) ≃ (K →+* ℂ) :=
    { toFun := fun τ => (ρ : ℂ →+* ℂ).comp τ
      invFun := fun τ => (ρ.symm : ℂ →+* ℂ).comp τ
      left_inv := fun τ => by ext; simp
      right_inv := fun τ => by ext; simp }
  let C : (K →+* ℂ) ≃ (K →+* ℂ) :=
    { toFun := ComplexEmbedding.conjugate
      invFun := ComplexEmbedding.conjugate
      left_inv := fun τ => by ext y; simp [ComplexEmbedding.conjugate_coe_eq]
      right_inv := fun τ => by ext y; simp [ComplexEmbedding.conjugate_coe_eq] }
  set b : (K →+* ℂ) → ℕ := fun τ => ty e i j (t (E.symm τ)) with hbd
  have h1 : ‖ρ (∏ τ : K →+* ℂ, τ x ^ ty e i j (t τ))‖ = ∏ τ : K →+* ℂ, ‖τ x‖ ^ b τ := by
    rw [map_prod, norm_prod, ← Equiv.prod_comp E (fun τ => ‖τ x‖ ^ b τ)]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [map_pow, norm_pow]
    simp only [hbd, Equiv.symm_apply_apply]
    rfl
  have hC : ∀ τ : K →+* ℂ, ‖C τ x‖ = ‖τ x‖ := fun τ => by
    show ‖ComplexEmbedding.conjugate τ x‖ = _
    rw [ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj]
  have h2 : ∏ τ : K →+* ℂ, ‖τ x‖ ^ b τ = ∏ τ : K →+* ℂ, ‖τ x‖ ^ b (C τ) := by
    rw [← Equiv.prod_comp C (fun τ => ‖τ x‖ ^ b τ)]
    exact Finset.prod_congr rfl fun τ _ => by rw [hC]
  have hdiv : ∀ τ, e ∣ t (E.symm τ) + t (E.symm (C τ)) := fun τ => by
    have hb : IsPrimitiveRoot (E.symm τ D.ζ) e :=
      D.prim.map_of_injective (f := (E.symm τ).comp (algebraMap (𝓞 K) K))
        ((E.symm τ).injective.comp RingOfIntegers.coe_injective)
    have hc : ‖τ D.ζ‖ = 1 := by
      have h3 : (τ D.ζ) ^ e = 1 := by
        rw [← map_pow, ← map_pow, D.prim.pow_eq_one, map_one, map_one]
      exact Complex.norm_eq_one_of_pow_eq_one h3 he0.ne'
    have h4 : E.symm (C τ) D.ζ = (E.symm τ D.ζ)⁻¹ := by
      show ρ.symm (ComplexEmbedding.conjugate τ D.ζ) = (ρ.symm (τ D.ζ))⁻¹
      rw [ComplexEmbedding.conjugate_coe_eq, ← Complex.inv_eq_conj hc, map_inv₀]
    have h5 : (E.symm τ D.ζ) ^ (t (E.symm τ) + t (E.symm (C τ))) = 1 := by
      have h6 := ht (E.symm τ)
      have h7 := ht (E.symm (C τ))
      rw [h4, inv_pow, h6] at h7
      rw [pow_add]
      have h8 : (E.symm τ D.ζ) ^ t (E.symm (C τ)) ≠ 0 := pow_ne_zero _ (hb.ne_zero he0.ne')
      rw [h7]; field_simp
    exact hb.dvd_of_pow_eq_one _ h5
  have hb : ∀ τ, b τ + b (C τ) = 1 := fun τ =>
    ty_add_ty_eq_one_of_coprime he0 (t_cop D he0 ht _) (hdiv τ) hi hj hij
  rw [sq, h1]
  nth_rewrite 2 [h2]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun τ _ => by rw [← pow_add, hb, pow_one]

lemma abs_fact {x : 𝓞 K} (hx : x ≠ 0) :
    ∏ τ : K →+* ℂ, ‖τ x‖ = ∏ w ∈ WW hx, (Ideal.absNorm w.asIdeal : ℝ) ^ placeOrder₃ w x := by
  have h := congrArg Ideal.absNorm (span_fact hx)
  rw [map_prod, Ideal.absNorm_span_singleton] at h
  rw [← norm_prod, emb_prod, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, h]
  push_cast
  exact Finset.prod_congr rfl fun w _ => by rw [map_pow]; push_cast; rfl

def CongruentOneModSq (e : ℕ) : Submonoid ℂ where
  carrier := {z | IsIntegral ℤ z ∧ IsIntegral ℤ ((z - 1) / (e : ℂ) ^ 2)}
  one_mem' := ⟨isIntegral_one, by simpa using isIntegral_zero⟩
  mul_mem' := fun {a b} ha hb => ⟨ha.1.mul hb.1, by
    have : (a * b - 1) / (e : ℂ) ^ 2 = a * ((b - 1) / (e : ℂ) ^ 2) + (a - 1) / (e : ℂ) ^ 2 := by ring
    rw [this]; exact (ha.1.mul hb.2).add ha.2⟩

lemma x_mem (he0 : 0 < e) (τ : K →+* ℂ) {x : 𝓞 K} (h : (e : 𝓞 K) ^ 2 ∣ x - 1) : τ x ∈ CongruentOneModSq e := by
  obtain ⟨y, hy⟩ := h
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he0.ne'
  have h1 : τ x = 1 + (e : ℂ) ^ 2 * τ y := by
    have : x = 1 + (e : 𝓞 K) ^ 2 * y := by rw [← hy]; ring
    rw [this]; simp
  have hy' : IsIntegral ℤ (τ y) :=
    map_isIntegral_int (τ.comp (algebraMap (𝓞 K) K)) (Algebra.IsIntegral.isIntegral y)
  refine ⟨by rw [h1]; exact isIntegral_one.add ((IsIntegral.pow (by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (e : ℤ))) 2).mul hy'), ?_⟩
  have : (τ x - 1) / (e : ℂ) ^ 2 = τ y := by rw [h1]; field_simp; ring
  rwa [this]

lemma norm_cong (he0 : 0 < e) {x : 𝓞 K} (h : (e : 𝓞 K) ^ 2 ∣ x - 1) : (e : ℤ) ^ 2 ∣ Algebra.norm ℤ x - 1 := by
  have h1 : ∏ τ : K →+* ℂ, τ x ∈ CongruentOneModSq e := prod_mem fun τ _ => x_mem he0 τ h
  rw [emb_prod] at h1
  have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he0.ne'
  have h2 : algebraMap ℚ ℂ (((Algebra.norm ℤ x : ℤ) - 1 : ℚ) / (e : ℚ) ^ 2) = (((Algebra.norm ℤ x : ℤ) : ℂ) - 1) / (e : ℂ) ^ 2 := by
    simp
  have h3 := h1.2
  rw [← h2, CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective] at h3
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h3
  refine ⟨y, ?_⟩
  have h4 : (((Algebra.norm ℤ x : ℤ) - 1 : ℤ) : ℚ) = (((e : ℤ) ^ 2 * y : ℤ) : ℚ) := by
    push_cast
    have : (y : ℚ) = (((Algebra.norm ℤ x : ℤ) - 1 : ℚ) / (e : ℚ) ^ 2) := by simpa using hy
    rw [this]; field_simp
  exact_mod_cast h4

theorem cong00 (D : Sym K ι e) (he0 : 0 < e) {x : 𝓞 K} (hx : x ≠ 0) (h : (e : 𝓞 K) ^ 2 ∣ x - 1)
    (hq : ∀ w ∈ WW hx, e ∣ Ideal.absNorm w.asIdeal - 1 ∧ 1 ≤ Ideal.absNorm w.asIdeal) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (e : ℤ) ^ 2 ∣ (∏ w ∈ WW hx, (2 - (Ideal.absNorm w.asIdeal : ℤ)) ^ placeOrder₃ w x) - s := by
  set N := Algebra.norm ℤ x with hN
  have hN0 : N ≠ 0 := by
    rw [hN]; exact Algebra.norm_ne_zero_iff.2 hx
  set A := ∏ w ∈ WW hx, (2 - (Ideal.absNorm w.asIdeal : ℤ)) ^ placeOrder₃ w x with hA
  have hf := congrArg Ideal.absNorm (span_fact hx)
  rw [map_prod, Ideal.absNorm_span_singleton] at hf
  have hQ : (|N| : ℤ) = ∏ w ∈ WW hx, (Ideal.absNorm w.asIdeal : ℤ) ^ placeOrder₃ w x := by
    rw [Int.abs_eq_natAbs, hf]; push_cast
    exact Finset.prod_congr rfl fun w _ => by rw [map_pow]; push_cast; rfl
  have h1 : A * |N| ≡ 1 [ZMOD (e : ℤ) ^ 2] := by
    rw [hQ, hA, ← Finset.prod_mul_distrib]
    refine Finset.prod_induction _ (fun z => z ≡ 1 [ZMOD (e : ℤ) ^ 2]) (fun a b ha hb => by simpa using ha.mul hb) rfl fun w hw => ?_
    rw [← mul_pow]
    obtain ⟨⟨c, hc⟩, h2⟩ := hq w hw
    have h3 : (Ideal.absNorm w.asIdeal : ℤ) = 1 + e * c := by
      have : Ideal.absNorm w.asIdeal = 1 + e * c := by omega
      rw [this]; push_cast; ring
    have h4 : (2 - (Ideal.absNorm w.asIdeal : ℤ)) * (Ideal.absNorm w.asIdeal : ℤ) ≡ 1 [ZMOD (e : ℤ) ^ 2] := by
      rw [h3]; apply Int.ModEq.symm; rw [Int.modEq_iff_dvd]; exact ⟨-(c : ℤ) ^ 2, by ring⟩
    simpa using h4.pow (placeOrder₃ w x)
  have h2 : N ≡ 1 [ZMOD (e : ℤ) ^ 2] := by
    apply Int.ModEq.symm; rw [Int.modEq_iff_dvd]; exact norm_cong he0 h
  refine ⟨N.sign, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hN0 with h3 | h3
    · right; exact Int.sign_eq_neg_one_of_neg h3
    · left; exact Int.sign_eq_one_of_pos h3
  · have hs2 : N.sign * N.sign = 1 := by
      rcases lt_or_gt_of_ne hN0 with h3 | h3
      · rw [Int.sign_eq_neg_one_of_neg h3]; norm_num
      · rw [Int.sign_eq_one_of_pos h3]; norm_num
    have h3 : |N| = N.sign * N := by rw [Int.sign_mul_self_eq_abs]
    rw [h3] at h1
    have h4 : A * N.sign ≡ 1 [ZMOD (e : ℤ) ^ 2] := by
      have := h1.trans (Int.ModEq.refl 1)
      have h5 : A * (N.sign * N) ≡ A * (N.sign * 1) [ZMOD (e : ℤ) ^ 2] := (h2.mul_left _).mul_left _
      simpa using h5.symm.trans h1
    have h5 : A ≡ N.sign [ZMOD (e : ℤ) ^ 2] := by
      have := h4.mul_right N.sign
      rwa [mul_assoc, hs2, mul_one, one_mul] at this
    exact (Int.ModEq.symm h5).dvd
end DiagonalCurves.JacobiSumHeckeCharacter
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace DiagonalCurves

namespace JacobiSumHeckeCharacter
variable {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {e : ℕ}

lemma pm {G : Type*} [Monoid G] {x : G} {e : ℕ} (h : orderOf x = e) (a : ℕ) : x ^ (a % e) = x ^ a := by
  subst h; exact pow_mod_orderOf x a

lemma J_mod (D : Sym K ι e) {w : RamanujanSelberg.Pl K} (ho : orderOf (D.χ w) = e) (i j : ℕ) : D.J (i % e) (j % e) w = D.J i j w := by
  have h1 : ∀ a, D.χ w ^ (a % e) = D.χ w ^ a := fun a => pm ho a
  simp only [Sym.J, h1]

lemma ty_mod_mod_eq (e i j a : ℕ) : ty e (i % e) (j % e) a = ty e i j a := by
  simp only [ty, Nat.mul_mod_mod]

lemma nd {e a b : ℕ} (ha : 0 < a) (hae : a < e) (hb : 0 < b) (hbe : b < e) (hab : a + b ≠ e) :
    ¬ e ∣ a ∧ ¬ e ∣ b ∧ ¬ e ∣ a + b :=
  ⟨Nat.not_dvd_of_pos_of_lt ha hae, Nat.not_dvd_of_pos_of_lt hb hbe, fun h =>
    hab (Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega))⟩

lemma Psi_rho (D : Sym K ι e) (ρ : ℂ ≃+* ℂ) {x : 𝓞 K} (hx : x ≠ 0) (ho : ∀ w ∈ WW hx, orderOf (D.χ w) = e) {i j : ℕ}
    (hi : ¬ e ∣ i) (hj : ¬ e ∣ j) (hij : ¬ e ∣ i + j) :
    ‖ρ (∏ w ∈ WW hx, D.J i j w ^ placeOrder₃ w x)‖ ^ 2 = ∏ τ : K →+* ℂ, ‖τ x‖ := by
  rw [abs_fact hx, map_prod, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [map_pow, norm_pow, pow_right_comm, J_rho D ρ (ho w hw) hi hj hij]
end JacobiSumHeckeCharacter

open JacobiSumHeckeCharacter in
theorem weil (hS : T.StickelbergerTeichmuller) (hY : T.PowerResidueSymbolExists) : T.WeilJacobiSumHeckeChar := by
  intro K _ _ ι e D i j t x he0 hi hj hij ht hx0 hxe2
  have he3 : 3 ≤ e := by
    by_contra hc
    have : e = 1 ∨ e = 2 := by omega
    rcases this with rfl | rfl
    · exact hi (one_dvd _)
    · omega
  have hxw : ∀ w ∈ WW hx0, (e : 𝓞 K) ∉ w.asIdeal := fun w hw he => by
    have h1 : x ∈ w.asIdeal := (mem_placesDividing hx0).1 hw
    have h2 : x - 1 ∈ w.asIdeal := by
      obtain ⟨y, hy⟩ := hxe2
      rw [hy]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ he 2 two_pos)
    have h3 : (1 : 𝓞 K) ∈ w.asIdeal := by simpa using sub_mem h1 h2
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h3)
  have hord : ∀ w ∈ WW hx0, orderOf (D.χ w) = e := fun w hw => (order_chi hY D he0 w (hxw w hw)).1
  have hdq : ∀ w ∈ WW hx0, e ∣ Ideal.absNorm w.asIdeal - 1 ∧ 1 ≤ Ideal.absNorm w.asIdeal := fun w hw =>
    ⟨(order_chi hY D he0 w (hxw w hw)).2, Nat.pos_of_ne_zero (fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))⟩
  set Ψ : ℕ → ℕ → ℂ := fun a b => ∏ w ∈ WW hx0, D.J a b w ^ placeOrder₃ w x with hΨd
  set R : ℕ → ℕ → ℂ := fun a b => ∏ τ : K →+* ℂ, τ x ^ ty e a b (t τ) with hRd
  have hx1 : (x : K) ≠ 0 := fun h => hx0 (RingOfIntegers.coe_injective (by simpa using h))
  have hR0 : ∀ a b, R a b ≠ 0 := fun a b =>
    Finset.prod_ne_zero_iff.2 fun τ _ => pow_ne_zero _ ((map_ne_zero τ).2 hx1)
  have hRm : ∀ a b, R a b ∈ CongruentOneModSq e := fun a b => prod_mem fun τ _ => pow_mem (x_mem he0 τ hxe2) _
  have hfin : ∏ᶠ w, D.J i j w ^ placeOrder₃ w x = Ψ i j := finprod_eq_prod_of_mulSupport_subset _ fun w hw => by
    by_contra hc
    have hxn : x ∉ w.asIdeal := fun h => hc (by simpa [mem_placesDividing] using h)
    exact hw (by simp [ord_zero hxn])
  obtain ⟨s, hs, hsd⟩ := cong00 D he0 hx0 hxe2 hdq
  let ε : ℕ → ℕ → ℂ := fun a b => if a = 0 ∧ b = 0 then (s : ℂ) else if a = 0 ∨ b = 0 then 1 else
    if a + b = e then Ψ a b else Ψ a b / R a b
  have hε1 : ∀ a, 0 < a → ε a 0 = 1 := fun a ha => by simp [ε, ha.ne']
  have hε2 : ∀ b, 0 < b → ε 0 b = 1 := fun b hb => by simp [ε, hb.ne']
  have hε3 : ∀ a b, 0 < a → 0 < b → a + b = e → ε a b = Ψ a b := fun a b ha hb h => by simp [ε, ha.ne', hb.ne', h]
  have hε4 : ∀ a b, 0 < a → 0 < b → a + b ≠ e → ε a b = Ψ a b / R a b := fun a b ha hb h => by simp [ε, ha.ne', hb.ne', h]
  have hε0 : ε 0 0 = (s : ℂ) := by simp [ε]
  have hU : Ψ ∈ MultiplierSubring₃ e := by
    have : Ψ = ∏ w ∈ WW hx0, (fun a b => D.J a b w) ^ placeOrder₃ w x := by
      funext a b; simp [hΨd, Finset.prod_apply, Pi.pow_apply]
    rw [this]
    exact prod_mem fun w hw => pow_mem (J_mem D (hord w hw)) _
  have hΨ1 : ∀ a, 0 < a → a < e → Ψ a 0 = 1 := fun a ha hae =>
    Finset.prod_eq_one fun w hw => by rw [J_i0 D (hord w hw) (Nat.not_dvd_of_pos_of_lt ha hae), one_pow]
  have hΨ2 : ∀ b, 0 < b → b < e → Ψ 0 b = 1 := fun b hb hbe =>
    Finset.prod_eq_one fun w hw => by rw [J_0j D (hord w hw) (Nat.not_dvd_of_pos_of_lt hb hbe), one_pow]
  have hΨ0 : Ψ 0 0 = ((∏ w ∈ WW hx0, (2 - (Ideal.absNorm w.asIdeal : ℤ)) ^ placeOrder₃ w x : ℤ) : ℂ) := by
    simp only [hΨd, J_00]; push_cast; rfl
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he0.ne'
  have h1 : ∀ a < e, ∀ b < e, IsIntegral ℤ ((Ψ a b - ε a b) / (e : ℂ) ^ 2) := fun a hae b hbe => by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · obtain ⟨c, hc⟩ := hsd
        have : (Ψ 0 0 - ε 0 0) / (e : ℂ) ^ 2 = (c : ℂ) := by
          rw [hε0, hΨ0]
          have := congrArg (fun z : ℤ => (z : ℂ)) hc
          push_cast at this
          push_cast
          rw [this]; field_simp
        rw [this]
        simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := c)
      · rw [hε2 b hb, hΨ2 b hb hbe]; simpa using isIntegral_zero
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · rw [hε1 a ha, hΨ1 a ha hae]; simpa using isIntegral_zero
      · by_cases hab : a + b = e
        · rw [hε3 a b ha hb hab]; simpa using isIntegral_zero
        · obtain ⟨n1, n2, n3⟩ := nd ha hae hb hbe hab
          rw [hε4 a b ha hb hab]
          have hΨi : IsIntegral ℤ (Ψ a b) := IsIntegral.prod _ fun w _ => (J_int D a b w).pow _
          have hεi : IsIntegral ℤ (Ψ a b / R a b) := isIntegral_int_of_padic_norm_le_one
            (by rw [div_eq_mul_inv]; exact hΨi.tower_top.mul (hRm a b).1.tower_top.inv) fun p _ jj => by
            rw [map_div₀, norm_div]
            have hpos : 0 < ‖jj (R a b)‖ := norm_pos_iff.2 ((map_ne_zero jj).2 (hR0 a b))
            rw [div_le_one hpos]
            exact eps_le hS hY D he0 jj t ht hx0 hxw n1 n2 n3
          have : (Ψ a b - Ψ a b / R a b) / (e : ℂ) ^ 2 = (Ψ a b / R a b) * ((R a b - 1) / (e : ℂ) ^ 2) := by
            have := hR0 a b
            field_simp
          rw [this]; exact hεi.mul (hRm a b).2
  have h2 : ∀ ρ : ℂ ≃+* ℂ, ∀ a < e, ∀ b < e, ‖ρ (ε a b)‖ = 1 := fun ρ a hae b hbe => by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · rw [hε0]; rcases hs with rfl | rfl <;> simp
      · rw [hε2 b hb]; simp
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · rw [hε1 a ha]; simp
      · by_cases hab : a + b = e
        · rw [hε3 a b ha hb hab, map_prod, norm_prod]
          refine Finset.prod_eq_one fun w hw => ?_
          have h3 := J_inv D (hord w hw) (Nat.not_dvd_of_pos_of_lt ha hae) hab
          have h4 : ρ (D.J a b w) ^ 2 = 1 := by rw [← map_pow, h3, map_one]
          rw [map_pow, norm_pow, Complex.norm_eq_one_of_pow_eq_one h4 two_ne_zero, one_pow]
        · obtain ⟨n1, n2, n3⟩ := nd ha hae hb hbe hab
          rw [hε4 a b ha hb hab, map_div₀, norm_div]
          have h3 := Psi_rho D ρ hx0 hord n1 n2 n3
          have h4 := R_norm D he0 ht ρ x n1 n2 n3
          have h5 : ‖ρ (Ψ a b)‖ = ‖ρ (R a b)‖ :=
            (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (h3.trans h4.symm)
          rw [h5]
          exact div_self (norm_ne_zero_iff.2 ((map_ne_zero ρ).2 (hR0 a b)))
  have hfs := fin_step he3 Ψ ε hU h1 h2 (fun a ha _ => hε1 a ha) (fun b hb _ => hε2 b hb)
  have hie : i % e < e := Nat.mod_lt _ he0
  have hje : j % e < e := Nat.mod_lt _ he0
  have hi' : 0 < i % e := Nat.pos_of_ne_zero fun h => hi (Nat.dvd_of_mod_eq_zero h)
  have hj' : 0 < j % e := Nat.pos_of_ne_zero fun h => hj (Nat.dvd_of_mod_eq_zero h)
  have hij' : i % e + j % e ≠ e := fun h => hij (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h]; simp))
  have hend := hfs _ hie _ hje
  rw [hε4 _ _ hi' hj' hij', div_eq_one_iff_eq (hR0 _ _)] at hend
  rw [hfin]
  have e1 : Ψ (i % e) (j % e) = Ψ i j := Finset.prod_congr rfl fun w hw => by rw [J_mod D (hord w hw)]
  have e2 : R (i % e) (j % e) = R i j := Finset.prod_congr rfl fun τ _ => by rw [ty_mod_mod_eq]
  rw [← e1, hend, e2]
end DiagonalCurves
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MoretBaillyTheory.HeckeCharacterFromIdealChar
open AutomorphicRepresentationsGL TotallyRealModularity.Ch
variable {K : Type} [Field K] [NumberField K]

theorem hm {μ : Hecke K} {v : RamanujanSelberg.Pl K} (u : μ.Unr v) :
    HeckeM (μ.cusp.loc v) (fun _ => (μ.loc v (SymplecticTransfer.unif v) : ℂ)) :=
  ((LocalCoefficients.BaseChangeRankOne.one_loc μ v).hecke (Hecke.loc_cont μ v) _).2 ⟨u, rfl⟩

theorem hf_unramified {η : Hecke K} {v : RamanujanSelberg.Pl K} (u : η.Unr v) : (hf η).Unr v := fun x hx => by
  rw [hf, LocalCoefficients.Lift.mul_loc, u x hx, one_mul, Hecke.loc_apply]
  apply Units.ext
  simp [Hecke.abs, Hecke.mk', AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, hx]

theorem hf_unif (η : Hecke K) (v : RamanujanSelberg.Pl K) :
    ((hf η).loc v (SymplecticTransfer.unif v) : ℂ) = η.loc v (SymplecticTransfer.unif v) / √(RamanujanSelberg.q v) := by
  have q0 : (0 : ℝ) < SymplecticTransfer.qv v := SymplecticTransfer.residueCard_pos₃ _
  rw [hf, LocalCoefficients.Lift.mul_loc, Units.val_mul, Hecke.loc_apply (Hecke.abs K (1 / 2))]
  have e : (((Hecke.abs K (1 / 2)).χ (localIdeleEmbedding₂ v (SymplecticTransfer.unif _)) : ℂˣ) : ℂ) =
      ((abI (localIdeleEmbedding₂ v (SymplecticTransfer.unif v)) : ℝ) : ℂ) ^ (1 / 2 : ℂ) := rfl
  rw [e, ideleNorm_localIdeleInclusion, SymplecticTransfer.norm_unif, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp, ← Complex.ofReal_cpow (by positivity),
    ← Real.sqrt_eq_rpow, Real.sqrt_inv, Complex.ofReal_inv]
  rfl

theorem not_dual_hf_one {η : Hecke K} {a : (K →+* ℂ) → ℤ} (h : LocalCoefficients.Alg η a) (hp : ∀ τ, a τ + a (conjugation₂ τ) = 1) (t : ℝ) :
    ¬ RankinSelbergTheory.Du (hf η).cusp (Hecke.one K).cusp t := by
  rintro ⟨_, e⟩
  have e' : (Hecke.one K).cusp.twAbs (t * Complex.I) = (hf η).cusp.dual := e
  rw [Cusp.twAbs_eq, Hecke.cusp_tw, LocalCoefficients.Lift.cusp_dual] at e'
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have f := congrArg (fun χ : Hecke K => (χ.χ (iE φ (-1)) : ℂ)) (Hecke.hecke_cusp_injective e')
  have f1 : (((Hecke.one K).hmul (Hecke.abs K (t * Complex.I))).χ (iE φ (-1)) : ℂ) = 1 := by
    show (1 : ℂ) * ((abI (iE φ (-1)) : ℝ) : ℂ) ^ (t * Complex.I) = 1
    simp [abI_iE_eq_norm_sq]
  have f2 : (((hf η).pow (-1)).χ (iE φ (-1)) : ℂ) = -1 := by
    have : (((hf η).pow (-1)).χ (iE φ (-1)) : ℂ) = ((hf η).χ (iE φ (-1)) : ℂ)⁻¹ := by simp [Hecke.pow]
    have o : Odd (a (conjugation₂ φ) - a φ) := ⟨-a φ, by have := hp φ; omega⟩
    rw [this, hf_apply_iE h hp]
    simp [chC, o.neg_one_zpow]
  beta_reduce at f
  rw [f1, f2] at f
  norm_num at f
end MoretBaillyTheory.HeckeCharacterFromIdealChar

open AutomorphicRepresentationsGL TotallyRealModularity.Ch MoretBaillyTheory.HeckeCharacterFromIdealChar in
theorem MoretBaillyTheory.jacobi_sum_heckeCharacter_holds : DiagonalCurves.T.HeckeCharacterFromIdealValues := by
  intro K _ _ M β ν hM hν h
  obtain ⟨η, al, hη⟩ := exists_eta hM h
  have hp : ∀ τ : K →+* ℂ, (ν τ : ℤ) + ν (conjugation₂ τ) = 1 := fun τ => by exact_mod_cast hν τ
  have un : (hf η).cusp.Unitary := Hecke.unitary_of _ (hf_norm al hp)
  have hk : ∀ w : RamanujanSelberg.Pl K, M ∉ w.asIdeal → HeckeM ((hf η).cusp.loc w) fun _ => β w / √(RamanujanSelberg.q w) := fun w hw => by
    have := hm (HeckeCharacterFromIdealChar.hf_unramified (hη w hw).1)
    rwa [HeckeCharacterFromIdealChar.hf_unif, (hη w hw).2] at this
  refine ⟨?_, fun N hN hMN => ?_⟩
  · obtain ⟨f, f1, f2, f3⟩ := RamanujanSelberg.up K ⟨⟨1, (hf η).cusp⟩, one_pos, un⟩
    refine ⟨f, f1, fun w hw => ?_, fun τ => ?_⟩
    · have := f2 w (hk w hw).1
      rwa [(RamanujanSelberg.satakeLocalComponentProperties_holds K 1 _ w).2.2.2 _ (hk w hw)] at this
    · have := f3 τ
      rw [LocalCoefficients.Lift.inf_eq_pz_parE, Hecke.embeddingParam_cusp_eq LocalCoefficients.locInf (hf η) τ _ 0 (hf_apply_iE al hp τ)] at this
      convert this using 1
      have e : (ν τ : ℂ) + ν (conjugation₂ τ) = 1 := by exact_mod_cast hν τ
      simp only [pz, Multiset.map_singleton]
      congr 1
      push_cast
      linear_combination -e / 2
  · let S := (fin_mem hN).toFinset
    have mS : ∀ v, v ∉ S ↔ N ∉ v.asIdeal := fun v => by simp [S]
    have o : ∀ v, HeckeM ((Hecke.one K).cusp.loc v) fun _ => 1 := fun v => by
      have := hm (μ := Hecke.one K) (v := v) fun u _ => by rw [Hecke.loc_apply]; rfl
      rwa [Hecke.loc_apply] at this
    obtain ⟨L, dL, -, hL, -⟩ := (RankinSelbergTheory.Main.part K 1 1 (hf η).cusp (Hecke.one K).cusp S (fun w _ => β w / √(RamanujanSelberg.q w))
      (fun _ _ => 1) one_pos one_pos un (Hecke.unitary_of _ (by simp [Hecke.one]))
      (fun v hv => hk v fun c => (mS v).1 hv (hMN v c)) (fun v _ => o v)).1 (not_dual_hf_one al hp)
    refine ⟨fun s => L (s - 1 / 2), dL.comp (differentiable_id.sub_const _), fun s hs => ?_⟩
    have h1 : 1 < (s - 1 / 2).re := by norm_num; linarith
    refine ((Equiv.subtypeEquivRight mS).hasProd_iff).1 ?_
    convert hL _ h1 using 1
    funext v
    have q0 : (0 : ℝ) < RamanujanSelberg.q v.1 := SymplecticTransfer.residueCard_pos₃ v.1
    have q1 : (RamanujanSelberg.q v.1 : ℂ) ≠ 0 := by exact_mod_cast q0.ne'
    have s0 : ((√(RamanujanSelberg.q v.1) : ℝ) : ℂ) = (RamanujanSelberg.q v.1 : ℂ) ^ (1 / 2 : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp, ← Complex.ofReal_cpow q0.le, ← Real.sqrt_eq_rpow]
    have s1 : (RamanujanSelberg.q v.1 : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by simp [q1]
    simp only [RankinSelbergTheory.eul, Fin.prod_univ_one, mul_one, Function.comp]
    show (1 - β v.1 * (RamanujanSelberg.q v.1 : ℂ) ^ (-s))⁻¹ = (1 - β v.1 / √(RamanujanSelberg.q v.1) * (RamanujanSelberg.q v.1 : ℂ) ^ (-(s - 1 / 2)))⁻¹
    rw [show -(s - 1 / 2) = 1 / 2 + -s by ring, Complex.cpow_add _ _ q1, s0, ← mul_assoc, div_mul_cancel₀ _ s1]
end
end
section
theorem DiagonalCurves.main : DiagonalCurves.Main :=
  DiagonalCurves.main_of RamanujanSelberg.main DiagonalCurves.cnt (DiagonalCurves.sym DiagonalCurves.hd) (DiagonalCurves.weil DiagonalCurves.stk (DiagonalCurves.sym DiagonalCurves.hd)) MoretBaillyTheory.PowerResidueRayClass.projectionDatum MoretBaillyTheory.jacobi_sum_heckeCharacter_holds
end
section
open NumberField IsDedekindDomain Complex
noncomputable section
namespace DiagonalCurves
namespace DiagonalCurvePointCount
variable {F : Type} [Field F] [NumberField F]

theorem genus_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    2 * DiagonalCurveAutomorphy.genus m n + Nat.gcd m n = (m - 1) * (n - 1) + 1 := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hd : Even (Nat.gcd (m + 1) (n + 1)) ↔ Even (m + 1) ∧ Even (n + 1) := by
    simp only [even_iff_two_dvd, Nat.dvd_gcd_iff]
  have hp : Even (m * n + 1 + Nat.gcd (m + 1) (n + 1)) := by
    rw [Nat.even_add, hd]; simp only [Nat.even_add_one, Nat.even_mul]; tauto
  have hle : Nat.gcd (m + 1) (n + 1) ≤ m * n + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp
    · have := Nat.gcd_le_left (n + 1) (Nat.succ_pos m)
      nlinarith
  obtain ⟨c, hc⟩ := hp
  simp only [DiagonalCurveAutomorphy.genus, Nat.add_sub_cancel]
  omega

theorem nsmul_pair (g : ℕ) (x y : ℂ) :
    g • ({x, y} : Multiset ℂ) = Multiset.replicate g x + Multiset.replicate g y := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [succ_nsmul, ih, Multiset.replicate_succ, Multiset.replicate_succ]
    ext z; simp [Multiset.count_cons, Multiset.count_singleton, Multiset.insert_eq_cons]; ring

theorem card_sat (S : RamanujanSelberg.RealIsobaricSum F) (v : RamanujanSelberg.Pl F) (a : Multiset ℂ) (h : S.HasIsobaricSatakeParameters v a) :
    a.card = S.rank := by
  obtain ⟨b, hb, rfl⟩ := h
  simp only [RamanujanSelberg.RealIsobaricSum.rank, Multiset.card_sum, Multiset.card_map]
  exact Finset.sum_congr rfl fun i _ => (hb i).1

theorem q_pos (v : RamanujanSelberg.Pl F) : 0 < RamanujanSelberg.q v := by
  unfold RamanujanSelberg.q
  exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)

theorem count {m n : ℕ} {a b : 𝓞 F} {v : RamanujanSelberg.Pl F} {A : Multiset ℂ} (hR : Roots m n a b v A)
    (E : Type) [Field E] [Finite E] [Algebra (DiagonalCurveAutomorphy.Res v) E] :
    (DiagonalCurveAutomorphy.points m n a b v E : ℂ) = 1 + (Nat.card E : ℂ) -
      ((A.map fun z : ℂ => (√(RamanujanSelberg.q v) : ℂ) * z).map (· ^ Module.finrank (DiagonalCurveAutomorphy.Res v) E)).sum := by
  haveI := v.isMaximal
  letI : Field (DiagonalCurveAutomorphy.Res v) := Ideal.Quotient.field v.asIdeal
  haveI : Module.Finite (DiagonalCurveAutomorphy.Res v) E := Module.Finite.of_finite
  have hr : 0 < Module.finrank (DiagonalCurveAutomorphy.Res v) E := Module.finrank_pos
  let φ : 𝓞 F →+* E := (algebraMap (DiagonalCurveAutomorphy.Res v) E).comp (Ideal.Quotient.mk v.asIdeal)
  have hk : RingHom.ker φ = v.asIdeal := by
    ext x
    simp only [φ, RingHom.mem_ker, RingHom.comp_apply]
    rw [map_eq_zero_iff _ (algebraMap (DiagonalCurveAutomorphy.Res v) E).injective, Ideal.Quotient.eq_zero_iff_mem]
  have hc : Nat.card E = Ideal.absNorm v.asIdeal ^ Module.finrank (DiagonalCurveAutomorphy.Res v) E := by
    rw [Module.natCard_eq_pow_finrank (K := DiagonalCurveAutomorphy.Res v), Ideal.absNorm_apply,
      Submodule.cardQuot_apply]
  have key := hR E φ _ hr hk hc
  have hp : DiagonalCurveAutomorphy.points m n a b v E = projectiveDiagonalCurvePointCount m n (φ a) (φ b) := rfl
  rw [hp, key, hc, Multiset.map_map]
  simp only [RamanujanSelberg.q, Function.comp_def]
  push_cast
  ring

end DiagonalCurvePointCount

theorem diagonalCurveAutomorphy_of_main (h : DiagonalCurves.Main) : DiagonalCurveAutomorphy.Main := by
  intro F _ _ _ m n a b hm hn ha hb
  obtain ⟨S, α, hrk, hU, hInf, hv, L, hL, hP⟩ :=
    h F m n (DiagonalCurveAutomorphy.genus m n) a b hm hn ha hb (DiagonalCurvePointCount.genus_eq hm hn)
  refine ⟨S, fun v => (α v).map fun z : ℂ => (√(RamanujanSelberg.q v) : ℂ) * z, hrk, hU, ?_, ?_, L, hL, ?_⟩
  · intro τ
    rw [← DiagonalCurvePointCount.nsmul_pair]
    exact hInf τ
  · intro v hg
    obtain ⟨hS, hR⟩ := hv v hg
    refine ⟨⟨?_, fun E _ _ _ => DiagonalCurvePointCount.count hR E⟩, ?_⟩
    · rw [Multiset.card_map, DiagonalCurvePointCount.card_sat S v _ hS, hrk]
    · have h0 : (√(RamanujanSelberg.q v) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 (DiagonalCurvePointCount.q_pos v)).ne'
      rw [Multiset.map_map]
      convert hS using 1
      conv_rhs => rw [← Multiset.map_id (α v)]
      exact Multiset.map_congr rfl fun z _ => by simp [h0]
  · intro s hs
    have he : (fun v : {v : RamanujanSelberg.Pl F // DiagonalCurveAutomorphy.Good m n a b v} => DiagonalCurveAutomorphy.eulerFactor v.1
        ((α v.1).map fun z : ℂ => (√(RamanujanSelberg.q v.1) : ℂ) * z) s) =
        fun v : {v : RamanujanSelberg.Pl F // m * n * a * b ∉ v.asIdeal} =>
        ((α v.1).map fun z : ℂ => (1 - √(RamanujanSelberg.q v.1) * z * (RamanujanSelberg.q v.1 : ℂ) ^ (-s))⁻¹).prod := by
      funext v
      simp only [DiagonalCurveAutomorphy.eulerFactor, Multiset.map_map, Function.comp_def]
    rw [he]
    exact hP s hs

end DiagonalCurves
end
end
section
namespace EllipticTateModule
theorem setup : TotallyRealModularity.Setup := setup_coh LocalLanglandsCorrespondence.Top.coh
theorem main : CMEllipticCurveModularHasseWeil ∧ CMEllipticCurveModularity.Main ∧ DiagonalCurves.Main ∧ DiagonalCurveAutomorphy.Main := ⟨mainCM, ellipticElementFullDegree_main_holds, DiagonalCurves.main, DiagonalCurves.diagonalCurveAutomorphy_of_main DiagonalCurves.main⟩
end EllipticTateModule
end
