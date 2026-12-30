import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverOverTilt.Main
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section F
variable {S : Type} [Field S] {l : ℕ} [Fact l.Prime] [CharP S l]

theorem eq_of_pow_prime_sq_eq {u v : S} (h : u ^ l ^ 2 = v ^ l ^ 2) : u = v := by
  have : (u - v) ^ l ^ 2 = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff (pow_pos (Fact.out : l.Prime).pos 2).ne' |>.1 this)

end F

section N
variable {S : Type} [NormedField S] [IsAlgClosed S] {l : ℕ} [Fact l.Prime] [CharP S l]

theorem exists_legendre_root_tower {t : S} (htq : t ^ l ^ 2 = t) (h2 : (2 : S) ≠ 0) (h0 : t ≠ 0) (h1 : t ≠ 1) {x₀ : S}
    (hx : 1 < ‖x₀‖) : ∃ xs ys : ℕ → S, xs 0 = x₀ ∧ (∀ n, ys n ^ 2 = xs n * (xs n - 1) * (xs n - t)) ∧
      (∀ n, xs (n + 1) ^ l ^ 2 = xs n ∧ ys (n + 1) ^ l ^ 2 = ys n) ∧ ∀ n, 1 < ‖xs n‖ := by
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_pow_nat_eq (x₀ * (x₀ - 1) * (x₀ - t)) two_pos
  have hr : ∀ w : S, ∃ v : S, v ^ l ^ 2 = w := fun w => IsAlgClosed.exists_pow_nat_eq w (pow_pos (Fact.out : l.Prime).pos 2)
  choose rt hrt using hr
  let seq : ℕ → S × S := fun n => Nat.rec (x₀, y₀) (fun _ p => (rt p.1, rt p.2)) n
  refine ⟨fun n => (seq n).1, fun n => (seq n).2, rfl, fun n => ?_, fun n => ⟨hrt _, hrt _⟩, fun n => ?_⟩
  · induction n with
    | zero => exact hy₀
    | succ n ih =>
      show (rt (seq n).2) ^ 2 = rt (seq n).1 * (rt (seq n).1 - 1) * (rt (seq n).1 - t)
      apply eq_of_pow_prime_sq_eq (l := l)
      rw [← pow_mul, mul_comm, pow_mul, hrt, ih, mul_pow, mul_pow, sub_pow_char_pow, sub_pow_char_pow, hrt, htq,
        one_pow]
  · induction n with
    | zero => exact hx
    | succ n ih =>
      show 1 < ‖rt (seq n).1‖
      by_contra hc
      push Not at hc
      have : ‖(seq n).1‖ ≤ 1 := by
        rw [← hrt (seq n).1, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc
      exact absurd ih (not_lt.2 this)

end N

theorem norm_algebraMap_eq_one_and_norm_sub_one {l : ℕ} [Fact l.Prime] {κ B : Type} [Field κ] [NormedField B] [Algebra κ B] [CharP κ l]
    {a : κ} (hS : a ^ l ^ 2 = a) (hOk : IsLegendreParameter a) :
    ‖algebraMap κ B a‖ = 1 ∧ ‖algebraMap κ B a - 1‖ = 1 := by
  refine ⟨norm_algebraMap_eq_one_of_pow_sq_eq_self a hOk.2.1 hS, ?_⟩
  have := norm_algebraMap_eq_one_of_pow_sq_eq_self (B := B) (a - 1) (sub_ne_zero.2 hOk.2.2) (by rw [sub_pow_char_pow, hS, one_pow])
  simpa using this

theorem exists_ne_zero_of_tiltedEllipticCover (hM0 : M0) {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ B : Type} [NormedCommRing R]
    [Field Ω] [Field κ] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}
    {E : El P b a ε} (Y : TiltedEllipticCover E B) : ∃ z : E.toSv.Z, z ≠ 0 := by
  obtain ⟨hch, -, -⟩ := residue_field_alg_closure_of hM0 l Ω κ b
  obtain ⟨hl2, hS, -, -, -, -, -⟩ := E.ok
  obtain ⟨⟨hUl, hBac, -, -, -⟩, hiv1, hiv2⟩ := Y.tt.1
  have _u : IsUltrametricDist B := hUl.1
  have _c : CharP B l := charP_of_injective_algebraMap (algebraMap κ B).injective l
  obtain ⟨ht1, ht2⟩ := norm_algebraMap_eq_one_and_norm_sub_one (B := B) hS.2.1 hS.1
  have h2n : ‖(2 : B)‖ = 1 := norm_two_eq_one_of_charP hl2
  have h20 : (2 : B) ≠ 0 := fun h => by rw [h, norm_zero] at h2n; exact zero_ne_one h2n
  have ht0 : algebraMap κ B a ≠ 0 := fun h => by rw [h, norm_zero] at ht1; exact zero_ne_one ht1
  have ht1' : algebraMap κ B a ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at ht2; exact zero_ne_one ht2
  have htq : (algebraMap κ B a) ^ l ^ 2 = algebraMap κ B a := by rw [← map_pow, hS.2.1]
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hx0 : 1 < ‖Y.fl ((l : ℂ_[l])⁻¹)‖ := by
    rw [← (hiv1 _).1, hiv2, norm_inv, ← map_natCast (algebraMap ℚ_[l] ℂ_[l]), norm_algebraMap', Padic.norm_p, inv_inv]
    exact hl1
  obtain ⟨xs, ys, -, hcurve, hroot, norms_le_uniformBound⟩ := exists_legendre_root_tower htq h20 ht0 ht1' hx0
  let Q : ℕ → Pt (algebraMap κ B a) := fun n =>
    WeierstrassCurve.Affine.Point.some _ _ (legendre_nonsingular_of_equation₂ h20 ht0 ht1' (hcurve n))
  have hQ : ∀ n, HasAffineCoordinates₂ (Q n) (xs n) (ys n) := fun n => ⟨_, rfl⟩
  have hεl : ∀ n, ((ε : ℤ) * l) • Q (n + 1) = Q n := fun n => by
    have := hS.2.2 B (Q (n + 1)) _ _ (hQ (n + 1))
    rw [(hroot n).1, (hroot n).2] at this
    exact point_eq_of_coords_eq₂ this (hQ n)
  let y : ℕ → Pt (algebraMap κ B a) := fun n => ((ε : ℤ) ^ n) • Q n
  have hsy : y ∈ CompatibleDivisionSequences l (Pt (algebraMap κ B a)) := by
    rw [mem_compatibleSystems_iff]; intro n
    show l • (((ε : ℤ) ^ (n + 1)) • Q (n + 1)) = ((ε : ℤ) ^ n) • Q n
    rw [← hεl n, ← natCast_zsmul, smul_smul, smul_smul]
    congr 1
    rw [pow_succ]; ring
  have heb : ∀ n, y n ∈ NearOriginSubgroup (algebraMap κ B a) 1 := fun n =>
    zsmul_mem (mem_nearOriginSubgroup_of_one_lt_norm₂ ht1.le zero_le_one (hQ n) (norms_le_uniformBound n) (by rw [one_pow, one_mul]; exact (norms_le_uniformBound n).le)) _
  obtain ⟨z, hz⟩ := AddMonoidHom.mem_range.1 ((Y.be.2.1 y).2 ⟨hsy, heb⟩)
  refine ⟨z, fun h0 => ?_⟩
  rw [h0, map_zero] at hz
  have := congrFun hz 0
  simp only [y, pow_zero, one_smul] at this
  exact point_ne_zero_of_coordinates (hQ 0) this.symm
end PadicSections.G.LocalCurveModels
