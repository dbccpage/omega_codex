import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.IndexCongruence.CliffordTorus
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.IndexCongruence.LensSpaces
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.IndexCongruence.CyclotomicAlgebra
namespace ArtinAllFields.ComplexKTheory
open ArtinAllFields.Tr TensorProduct IndexCongruence Multiplicative Polynomial

theorem IndexCongruence.chr_surj {m : ℕ} [NeZero m] (t : ℂ) (h : t ^ m = 1) : ∃ j : ZMod m, ZMod.stdAddChar j = t := by
  obtain ⟨j, -, rfl⟩ := (Complex.isPrimitiveRoot_exp m (NeZero.ne m)).eq_pow_of_pow_eq_one h
  exact ⟨j • ((1 : ℤ) : ZMod m), by rw [AddChar.map_nsmul_eq_pow, ZMod.stdAddChar_coe]; simp⟩

theorem IndexCongruence.exists_pow {p n : ℕ} [Fact p.Prime] (χ : Cyc p n →* ℂ) (hχ : IsPrimitiveRoot (χ (.ofAdd 1)) p) :
    ∃ r k : ℕ, χ = ZMod.stdAddChar.toMonoidHom ^ r ∧ χ ^ k = ZMod.stdAddChar.toMonoidHom ^ p ^ n := by
  have hx (f g : Cyc p n →* ℂ) (h : f (ofAdd 1) = g (ofAdd 1)) : f = g := MonoidHom.ext fun x => by
    rw [show x = ofAdd 1 ^ x.toAdd.val by simp [← ofAdd_nsmul], map_pow, map_pow, h]
  have h1 (f : Cyc p n →* ℂ) : f (ofAdd 1) ^ p ^ (n + 1) = 1 := by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero, map_one]
  obtain ⟨r, hr⟩ := chr_surj _ (h1 χ)
  obtain ⟨k, -, hk⟩ := hχ.eq_pow_of_pow_eq_one ((pow_mul _ (p ^ n) p).symm.trans (h1 ZMod.stdAddChar.toMonoidHom))
  exact ⟨r.val, k, hx _ _ (by simp [← AddChar.map_nsmul_eq_pow, hr]), hx _ _ hk⟩

theorem index_congr {p n : ℕ} [Fact p.Prime] (hp : p ≠ 2) {Γ : Type} [Group Γ] (L : Lifts p n Γ) (Θ : CharClass p Γ)
    (χ : Cyc p n →* ℂ) (hχ : IsPrimitiveRoot (χ (.ofAdd 1)) p) (c : ℕ → ℤ_[p])
    (h : ∀ i, ∃ d : ℕ, ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (z : Cocycle (Cyc p n) Y),
      p ^ d • (Θ.val (z.map (L.s i)) - c i ⊗ₜ[ℤ] (z.line χ - 1)) = 0) :
    (p : ℤ_[p]) ^ (n / 2) ∣ c 0 - c (p ^ n) := by
  choose d hd using h
  obtain ⟨r, k, rfl, hk⟩ := exists_pow χ hχ
  obtain ⟨Λ, hΛ, hτ⟩ := exists_lattice L
  refine congr_padic hp c ((Finset.range (p ^ (n + 1))).sup d) fun b => ?_
  obtain ⟨M, hM⟩ := exists_order p n (b + 1)
  obtain ⟨J, _, hJ⟩ := lens_bound (κ := chr (1 : ZMod (p ^ (n + 1)))) (m := p ^ (n + 1)) (fun t ht => by
    obtain ⟨j, hj⟩ := chr_surj (m := p ^ (n + 1)) t (congrArg Subtype.val ht)
    exact ⟨ofAdd (-j), Circle.ext (by simp [chr_apply, hj, AddChar.map_neg_eq_inv])⟩) M
  have fr := lens_frame (chr (1 : ZMod (p ^ (n + 1)))) J
  have free (g h : Cyc p n) w (e : (lens (chr 1) J).act g w = (lens (chr 1) J).act h w) : g = h := by
    have : (chr 1 g : ℂ) = chr 1 h := smul_left_injective ℂ w.ne_zero (congrArg Subtype.val e)
    simpa [chr_apply, ZMod.injective_stdAddChar.eq_iff] using this
  generalize lens (chr (1 : ZMod (p ^ (n + 1)))) J = a at *
  have has : a.Has (chr 1) := ⟨_, _, _, fr⟩
  obtain ⟨A, _, _, _, ι, σ, hσ, hι, hA⟩ := exists_tube a has
  obtain ⟨Z, hZ⟩ := exists_cover a free ι σ hσ hι hΛ
  have hn : IsNilpotent (a.line (chr 1) - 1) := ⟨_, fr.line ▸ ln_sub_one_pow_card_eq_zero _⟩
  have hq : a.line (chr 1) ^ p ^ (n + 1) = 1 := by
    rw [← (has.pow _).2, ← chr_natCast, ZMod.natCast_self, ← Act.line_one]
    congr 1; ext; simp [chr_apply]
  generalize a.line (chr 1) = q at *
  have lp (z : Cocycle (Cyc p n) a.Orb) χ (j : ℕ) : z.line (χ ^ j) = z.line χ ^ j :=
    map_pow (MonoidHom.mk ⟨z.line, z.line_one⟩ z.line_mul) χ j
  replace hZ := fun i (hi : i < p ^ (n + 1)) => hZ i (L.s i) (by rw [hτ, ZMod.val_cast_of_lt hi, L.gen])
  obtain ⟨u, hu⟩ : q ^ r - 1 ∣ q ^ p ^ n - 1 := by
    obtain ⟨z, -, hz⟩ := hZ 0 (NeZero.pos _)
    rw [← hz, ← lp, ← lp, ← hk, lp _ _ k]
    exact sub_one_dvd_pow_sub_one _ _
  obtain ⟨l, ρ, hρ⟩ : ∃ (l : ℤ_[p] →+* PadicKTheory p a.Orb) (ρ : K a.Orb →+* PadicKTheory p a.Orb), ∀ x y, x ⊗ₜ[ℤ] y = l x * ρ y :=
    ⟨Algebra.TensorProduct.includeLeftRingHom, Algebra.TensorProduct.includeRight.toRingHom, by simp⟩
  obtain ⟨f, hf⟩ : ∃ f : (PadicKTheory p a.Orb)[X], ∀ i : ℕ,
      f.eval (ρ (q ^ i)) = ρ (∏ j ∈ Finset.range (p ^ (n + 1) / 2), (q ^ (j + 1) - 1)) * padicPullback p (σ i) (Θ.val Z) := by
    induction Θ.val Z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨f, hf⟩ := hx
      obtain ⟨g, hg⟩ := hy
      exact ⟨f + g, fun i => by rw [eval_add, hf, hg, map_add, mul_add]⟩
    | tmul x y =>
      obtain ⟨f, hf⟩ := hA y
      refine ⟨C (l x) * f.map ρ, fun i => ?_⟩
      rw [eval_C_mul, eval_map_apply, hf, map_mul, mul_left_comm, ← hρ]; rfl
  refine ⟨PadicKTheory p a.Orb, inferInstance, l, ρ q, C (ρ u) * f, by simpa using hn.map ρ, by simpa using congrArg ρ hq, ?_, fun i hi => ?_⟩
  · have := one_tmul_ne_zero (p := p) (x := (p : K a.Orb) ^ b * (q ^ p ^ n - 1)) fun j hj => by
      obtain ⟨g, hg⟩ := hJ (C (j * p ^ b) * (X ^ p ^ n - 1)) (by simpa [mul_assoc] using hj)
      have := hM _ _ hg
      rwa [pow_succ', mul_dvd_mul_iff_right (NeZero.ne _)] at this
    simpa [hρ] using this
  obtain ⟨z, h₁, h₂⟩ := hZ i hi
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := d) (Finset.mem_range.2 hi))
  have h₃ := hd i _ z
  rw [lp, h₂, ← Θ.natural _ _ _ h₁, hρ, nsmul_eq_mul] at h₃
  replace hu := congrArg ρ hu
  simp only [map_prod, map_mul, map_sub, map_pow, map_one, Nat.cast_pow] at hf hu h₃
  rw [eval_C_mul, hf, hu, ht]
  linear_combination ρ u * (∏ j ∈ Finset.range (p ^ (n + 1) / 2), (ρ q ^ (j + 1) - 1)) * (p : PadicKTheory p a.Orb) ^ t * h₃

end ArtinAllFields.ComplexKTheory
