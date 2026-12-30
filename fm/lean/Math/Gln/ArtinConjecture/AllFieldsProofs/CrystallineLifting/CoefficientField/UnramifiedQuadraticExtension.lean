import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UnramifiedQuadraticGenerator
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def O1 : Subring (PadicAlgCl p) where
  carrier := {x | ‖x‖ ≤ 1}
  one_mem' := by simp
  zero_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *
    exact (PadicAlgCl.isNonarchimedean p a b).trans (max_le ha hb)
  neg_mem' := fun {a} ha => by simpa using ha

variable (p) in
def M1 : Ideal (O1 p) where
  carrier := {x | ‖(x : PadicAlgCl p)‖ < 1}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at *
    exact (PadicAlgCl.isNonarchimedean p _ _).trans_lt (max_lt ha hb)
  smul_mem' := fun c {a} ha => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, norm_mul] at *
    calc ‖(c : PadicAlgCl p)‖ * ‖(a : PadicAlgCl p)‖ ≤ 1 * ‖(a : PadicAlgCl p)‖ :=
          mul_le_mul_of_nonneg_right c.2 (norm_nonneg _)
      _ < 1 := by simpa using ha

theorem mem_M1 {x : O1 p} : x ∈ M1 p ↔ ‖(x : PadicAlgCl p)‖ < 1 := Iff.rfl

instance M1_prime : (M1 p).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro h
    have := mem_M1.mp ((Ideal.eq_top_iff_one _).mp h)
    simp at this
  · intro a b hab
    rw [mem_M1, Subring.coe_mul, norm_mul] at hab
    rw [mem_M1, mem_M1]
    by_contra h
    push Not at h
    have : (1 : ℝ) ≤ ‖(a : PadicAlgCl p)‖ * ‖(b : PadicAlgCl p)‖ := one_le_mul_of_one_le_of_one_le h.1 h.2
    linarith

theorem charP_k : CharP (O1 p ⧸ M1 p) p := by
  refine (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr ?_
  rw [← map_natCast (Ideal.Quotient.mk (M1 p)), Ideal.Quotient.eq_zero_iff_mem, mem_M1]
  have h : ‖(algebraMap ℚ_[p] (PadicAlgCl p)) (p : ℚ_[p])‖ = ‖(p : ℚ_[p])‖ := norm_algebraMap' _ _
  rw [map_natCast] at h
  rw [Subring.coe_natCast, h, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem norm_gal (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : PadicAlgCl p) : ‖σ x‖ = ‖x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq p, ← PadicAlgCl.spectralNorm_eq p]
  exact (spectralNorm_eq_of_equiv σ x).symm

theorem quad_cover {k : Type*} [CommRing k] [IsDomain k] [CharP k p] (hp2 : p ≠ 2) (t : ZMod p)
    (ht : ¬ IsSquare t) (r : k) (hr : r ^ 2 = ZMod.castHom dvd_rfl k t) (x : k) (hx : x ^ (p ^ 2) = x) :
    ∃ a b : ℕ, x = (a : k) + b * r := by
  classical
  have hp : p.Prime := Fact.out
  set c := ZMod.castHom (dvd_refl p) k with hc
  have ht0 : t ≠ 0 := fun h => ht (h ▸ IsSquare.zero)
  have hodd : p = 2 * (p / 2) + 1 := by
    have := hp.eq_two_or_odd.resolve_left hp2
    omega
  have hct : t ^ (p / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p ht0 with h | h
    · exact absurd ((ZMod.euler_criterion p ht0).mpr h) ht
    · exact h
  have hrp : r ^ p = -r := by
    calc r ^ p = (r ^ 2) ^ (p / 2) * r := by rw [← pow_mul, ← pow_succ, ← hodd]
      _ = -r := by rw [hr, ← map_pow, hct, map_neg, map_one]; ring
  have hcp : ∀ a : ZMod p, c a ^ p = c a := fun a => by rw [← map_pow, ZMod.pow_card]
  let F : ZMod p × ZMod p → k := fun q => c q.1 + c q.2 * r
  have hF1 : ∀ q, F q ^ p = c q.1 - c q.2 * r := fun q => by
    simp only [F]
    rw [add_pow_char, mul_pow, hcp, hcp, hrp]; ring
  have hF2 : ∀ q, F q ^ (p ^ 2) = F q := fun q => by
    rw [pow_two, pow_mul, hF1, sub_pow_char, mul_pow, hcp, hcp, hrp]
    simp only [F]; ring
  have hinj : Function.Injective F := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [F] at h
    have h' : c (b - b') * r = c (a' - a) := by rw [map_sub, map_sub]; linear_combination h
    by_cases hb : b - b' = 0
    · rw [hb, map_zero, zero_mul] at h'
      have := c.injective (h'.symm.trans (map_zero c).symm)
      rw [sub_eq_zero] at hb this
      rw [hb, this]
    · exfalso
      apply ht
      refine ⟨(a' - a) / (b - b'), c.injective ?_⟩
      have hr' : r = c ((a' - a) / (b - b')) := by
        have hcb : c (b - b') ≠ 0 := fun h0 => hb (c.injective (h0.trans (map_zero c).symm))
        apply mul_left_cancel₀ hcb
        rw [h', ← map_mul, mul_div_cancel₀ _ hb]
      rw [map_mul, ← hr', ← sq, hr]
  let P : Polynomial k := Polynomial.X ^ (p ^ 2) - Polynomial.X
  have hdeg : P.natDegree = p ^ 2 := by
    have h1 : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.one_lt
    show (Polynomial.X ^ (p ^ 2) - Polynomial.X : Polynomial k).natDegree = p ^ 2
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [h1]
  have hP0 : P ≠ 0 := fun h => by
    rw [h, Polynomial.natDegree_zero] at hdeg
    exact (pow_ne_zero 2 hp.ne_zero) hdeg.symm
  have hcard : (Finset.univ.image F).card = p ^ 2 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
  have hsub : Finset.univ.image F ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    simp [P, hF2]
  have heq : Finset.univ.image F = P.roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [hcard]
    exact ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)).trans_eq hdeg
  have hxm : x ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    simp [P, hx]
  rw [← heq] at hxm
  obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.mp hxm
  refine ⟨a.val, b.val, ?_⟩
  have hv : ∀ u : ZMod p, c u = (u.val : k) := fun u => by
    conv_lhs => rw [← ZMod.natCast_zmod_val u]
    rw [map_natCast]
  simp only [F, hv]

theorem root_mem (hp2 : p ≠ 2) (d : ℕ) (hd : ¬ IsSquare (-(d : ZMod p))) (r : PadicAlgCl p) (hr : r ^ 2 = -(d : PadicAlgCl p))
    (x : PadicAlgCl p) (hx : x ^ (p ^ 2 - 1) = 1) : x ∈ IntermediateField.adjoin ℚ_[p] {r} := by
  have hp : p.Prime := Fact.out
  have hn : p ^ 2 - 1 + 1 = p ^ 2 := by
    have := hp.pos
    have : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ this
    omega
  have hn0 : p ^ 2 - 1 ≠ 0 := by
    have := hp.two_le
    have : 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left this 2
    omega
  have hx1 : ‖x‖ = 1 := by
    have h : ‖x‖ ^ (p ^ 2 - 1) = 1 := by rw [← norm_pow, hx, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn0).mp h
  have hr1 : ‖r‖ ≤ 1 := by
    have h : ‖r‖ ^ 2 ≤ 1 := by
      rw [← norm_pow, hr, norm_neg]
      exact (natCast_mem (O1 p) d : ‖(d : PadicAlgCl p)‖ ≤ 1)
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have : CharP (O1 p ⧸ M1 p) p := charP_k
  let xo : O1 p := ⟨x, hx1.le⟩
  let ro : O1 p := ⟨r, hr1⟩
  let π := Ideal.Quotient.mk (M1 p)
  have hro : ro ^ 2 = -(d : O1 p) := Subtype.ext (by simpa [ro] using hr)
  have hxo : xo ^ (p ^ 2) = xo := Subtype.ext (by
    show x ^ (p ^ 2) = x
    rw [← hn, pow_succ, hx, one_mul])
  have hπr : π ro ^ 2 = ZMod.castHom dvd_rfl (O1 p ⧸ M1 p) (-(d : ZMod p)) := by
    rw [← map_pow, hro, map_neg, map_neg, map_natCast, map_natCast]
  obtain ⟨a, b, hab⟩ := quad_cover hp2 _ hd (π ro) hπr (π xo) (by rw [← map_pow, hxo])
  set y : PadicAlgCl p := (a : PadicAlgCl p) + b * r with hy
  have hnear : ‖x - y‖ < 1 := by
    have h : π (xo - ((a : O1 p) + b * ro)) = 0 := by simp [hab]
    have h' := mem_M1.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    simpa [xo, ro, hy] using h'
  set L := IntermediateField.adjoin ℚ_[p] {r} with hL
  rw [← InfiniteGalois.fixedField_fixingSubgroup L]
  intro σ
  show σ.1 x = x
  have hσr : σ.1 r = r := σ.2 ⟨r, IntermediateField.mem_adjoin_simple_self ℚ_[p] r⟩
  have hσy : σ.1 y = y := by simp [hy, hσr]
  have hclose : ‖σ.1 x - x‖ < 1 := by
    have h1 : ‖σ.1 x - y‖ < 1 := by rw [← hσy, ← map_sub, norm_gal]; exact hnear
    calc ‖σ.1 x - x‖ = ‖(σ.1 x - y) + (y - x)‖ := by rw [sub_add_sub_cancel]
      _ ≤ max ‖σ.1 x - y‖ ‖y - x‖ := PadicAlgCl.isNonarchimedean p _ _
      _ < 1 := max_lt h1 (by rw [norm_sub_rev]; exact hnear)
  by_contra hne
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx1
  set z : PadicAlgCl p := σ.1 x / x with hz
  have hz1 : ‖z‖ = 1 := by rw [hz, norm_div, norm_gal, hx1, div_one]
  have hzn : z ^ (p ^ 2 - 1) = 1 := by rw [hz, div_pow, ← map_pow, hx, map_one, div_one]
  have hzne : z ≠ 1 := fun h => hne ((div_eq_one_iff_eq hx0).mp h)
  have hsum : ∑ i ∈ Finset.range (p ^ 2 - 1), z ^ i = 0 := by rw [geom_sum_eq hzne, hzn, sub_self, zero_div]
  let zo : O1 p := ⟨z, hz1.le⟩
  have hπz : π zo = 1 := by
    rw [← map_one π, Ideal.Quotient.eq, mem_M1]
    show ‖z - 1‖ < 1
    rw [hz, div_sub_one hx0, norm_div, hx1, div_one]
    exact hclose
  have hsum' : π (∑ i ∈ Finset.range (p ^ 2 - 1), zo ^ i) = 0 := by
    have : (∑ i ∈ Finset.range (p ^ 2 - 1), zo ^ i) = 0 := Subtype.ext (by push_cast; exact hsum)
    rw [this, map_zero]
  rw [map_sum] at hsum'
  simp only [map_pow, hπz, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum'
  have hdvd := (CharP.cast_eq_zero_iff (O1 p ⧸ M1 p) p _).mp hsum'
  have hdvd' : p ∣ p ^ 2 - 1 + 1 := by rw [hn]; exact dvd_pow_self p two_ne_zero
  exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right hdvd).mp hdvd'))

end ArtinAllFieldsProofs.UnramifiedQuadraticGenerator
