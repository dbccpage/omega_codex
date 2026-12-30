import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.BiquadraticMap
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.FourTermRelation

open Complex Matrix
namespace MumfordTateTateForms.LG.LevelRing
namespace C
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} (Φ : Raw K₀ n g)

theorem fractionVector_eq_complexify_real {N : ℕ} (m : Fin n → ℤ) : rq N m = rc (rr N m) := by funext i; simp [rq, rc, rr]

noncomputable def fc (y : Fin n → ℂ) (x : Fin (g + g) → ℂ) : ℂ := exp (-((Φ.η y *ᵥ x) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P y *ᵥ x)))
theorem Ψ_eq (i x y) : Φ.Ψ i x y 0 = fc Φ y x * Φ.θ i y (Φ.P y *ᵥ x) := by simp [Raw.Ψ, fc]
theorem factor_parallelogram (y x x') : fc Φ y (x + x') * fc Φ y (x - x') = fc Φ y x ^ 2 * fc Φ y x' ^ 2 := by
  simp only [fc, pow_two, ← exp_add]
  congr 1
  simp only [mulVec_add, mulVec_sub, dotProduct_smul, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, smul_eq_mul]
  ring
theorem Ψ_zero (i y) : Φ.Ψ i 0 y 0 = Φ.θ i y 0 := by simp [Raw.Ψ]
end C

theorem apartRow_of (hS : Stk) : ApartRow := by
  intro K₀ n g Φ Z c₀ l hZ hB ⟨⟨c, r, hc⟩, _, hadd⟩ m hm
  have hF := (hS.facts g).toFacts
  choose D hC using hadd
  obtain ⟨β, hβ⟩ := hZ.th
  obtain ⟨odd, b0, ⟨b', hb⟩, -⟩ := hB.b_dvd
  have l0 : (l : ℝ) ≠ 0 := by exact_mod_cast odd.pos.ne'
  set A := Algebra.adjoin Φ.Reg {f | ∃ m i, f = Φ.Y l m i}
  let ρ : A →+* Φ.T → ℂ := Pi.ringHom fun τ => (Pi.evalRingHom _ τ.1).comp A.val.toRingHom
  let φ : Φ.T → ρ.range →+* ℂ := fun τ => (Pi.evalRingHom _ τ).comp ρ.range.subtype
  have hφ : ∀ x, (∀ τ, φ τ x = 0) → x = 0 := fun x h => Subtype.ext (funext h)
  have ext : ∀ x y, (∀ τ, φ τ x = φ τ y) → x = y := fun x y h => Subtype.ext (funext h)
  let R : Φ.Reg → ρ.range := fun f => ρ.rangeRestrict (algebraMap _ A f)
  let Y : ℤ → Φ.ι → ρ.range := fun k i => ρ.rangeRestrict ⟨Φ.Y l (k • m) i, Algebra.subset_adjoin ⟨_, _, rfl⟩⟩
  have hR : ∀ τ f, φ τ (R f) = f.1 τ := fun _ _ => rfl
  have pt : ∀ k : ℤ, rq l (8 • k • m) = rc ((8 * k / l : ℝ) • zr m) := fun k => by
    funext i; simp [rq, rc, zr]; ring
  have hY : ∀ τ k i, φ τ (Y k i) = Φ.Ψ i (rc ((8 * k / l : ℝ) • zr m)) τ 0 := fun τ k i => by rw [← pt]; rfl
  have hY0 : ∀ τ i, φ τ (Y 0 i) = Φ.θ i τ 0 := fun τ i => by
    rw [hY, ← C.Ψ_zero]; congr 1; funext i; simp [rc]
  have hY1 : ∀ τ i, φ τ (Y 1 i) = Φ.Y l m i τ := fun τ i => by rw [hY, ← pt, one_smul]; rfl
  have sur : ∀ x, ∃ f ∈ A, ∀ τ, φ τ x = f τ := fun ⟨_, f, rfl⟩ => ⟨f.1, f.2, fun _ => rfl⟩
  clear_value Y R φ
  refine (C.apart φ hφ (fun i s => ∑ j, R (r j) * R (D i j s)) Y (fun j => R (r j)) l odd ?_ ?_ ?_ ?_ ?_).elim fun u hu => ?_
  rotate_right
  · choose f hf e using sur
    refine ⟨fun s => f (u s), fun s => hf _, fun y hy => ?_⟩
    simpa only [map_sum, map_mul, map_sub, hY0, hY1, e (u _), map_one] using congrArg (φ ⟨y, hy⟩) hu
  · let v : IntegersAwayFrom₂ K₀ Φ.b := ⟨_, Subring.subset_closure (Set.mem_insert _ _)⟩
    refine IsUnit.of_mul_eq_one (2 * b' * R (algebraMap _ _ v)) (ext _ _ fun τ => ?_)
    have : (algebraMap _ Φ.Reg v).1 τ = (Φ.b : ℂ)⁻¹ := rfl
    have b1 : (Φ.b : ℂ) ≠ 0 := by exact_mod_cast b0
    simp only [map_mul, hR, this, map_natCast, map_ofNat, map_one]
    field_simp
    rw [hb]; push_cast; ring
  · refine ext _ _ fun τ => ?_
    simp only [dotProduct, map_sum, map_mul, hR, hY0, map_one, (hc τ τ.2).1]
    exact (hc τ τ.2).2
  · refine fun k k' i => ext _ _ fun τ => ?_
    have e1 : rc ((8 * (k + k' : ℤ) / l : ℝ) • zr m) = rc ((8 * k / l : ℝ) • zr m) + rc ((8 * k' / l : ℝ) • zr m) := by
      funext i; simp [rc]; ring
    have e2 : rc ((8 * (k - k' : ℤ) / l : ℝ) • zr m) = rc ((8 * k / l : ℝ) • zr m) - rc ((8 * k' / l : ℝ) • zr m) := by
      funext i; simp [rc]; ring
    simp only [dotProduct, C.bq, map_sum, map_mul, hR, hY, e1, e2, Finset.mul_sum, Finset.sum_mul]
    generalize rc ((8 * k / l : ℝ) • zr m) = x
    generalize rc ((8 * k' / l : ℝ) • zr m) = x'
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e := hC i j τ τ.2 (Φ.P τ *ᵥ x) (Φ.P τ *ᵥ x')
    simp only [C.Ψ_eq, mulVec_add, mulVec_sub]
    rw [mul_left_comm, mul_mul_mul_comm, e, C.factor_parallelogram, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  · refine fun k j => funext fun i => ext _ _ fun τ => ?_
    obtain ⟨ν, -, h⟩ := hβ τ τ.2
    have e2 : zr (4 • (2 * j) • m) = (8 * j : ℝ) • zr m := by funext i; simp [zr]; ring
    have e1 : (8 * (k + l * j : ℤ) / l : ℝ) • zr m = (8 * k / l : ℝ) • zr m + zr (4 • (2 * j) • m) := by
      rw [e2, ← add_smul]; congr 1; push_cast; field_simp
    have e3 : zr m ⬝ᵥ StandardAlternatingMatrix₂ ℝ g *ᵥ zr m = 0 := symplecticForm_self₄ _
    rw [hY, hY, h, h, e1, B.per4 hF (hZ.sieg τ τ.2).1, e2]
    simp [RealAlternatingForm, mulVec_smul, e3, expTwoPiI_zero]
  · intro τ
    by_contra! z
    obtain ⟨ν, n0, h⟩ := hβ τ τ.2
    have s := (hZ.sieg τ τ.2).1
    simp only [map_sub, map_mul, hY, h, Prod.forall] at z
    obtain ⟨o, ho⟩ := B.exists_thetaChar_ne_zero hF s ((8 * (0 : ℤ) / l : ℝ) • zr m)
    obtain ⟨w, hw⟩ := hF.inj _ s ((8 * (1 : ℤ) / l : ℝ) • zr m) ((8 * (0 : ℤ) / l : ℝ) • zr m)
      (X0 (Z τ) o ((8 * (1 : ℤ) / l : ℝ) • zr m) / X0 (Z τ) o ((8 * (0 : ℤ) / l : ℝ) • zr m)) fun b => by
        have := z (β.symm b) (β.symm o)
        simp only [Equiv.apply_symm_apply] at this
        change X0 (Z τ) b _ = _ * X0 (Z τ) b _
        rw [div_mul_eq_mul_div, eq_div_iff ho]
        exact mul_left_cancel₀ (mul_ne_zero n0 n0) (by linear_combination this)
    refine hm fun a => ?_
    have e := congrFun hw a
    simp only [zr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e
    have e' : 2 ^ 3 * m a = l * w a := by
      have : (2 ^ 3 * m a : ℝ) = l * w a := by rw [← e]; push_cast; field_simp; ring
      exact_mod_cast this
    have co : IsCoprime (l : ℤ) (2 ^ 3) := (Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_right.2 odd)).pow_right
    exact co.dvd_of_dvd_mul_left ⟨_, e'⟩

end MumfordTateTateForms.LG.LevelRing
