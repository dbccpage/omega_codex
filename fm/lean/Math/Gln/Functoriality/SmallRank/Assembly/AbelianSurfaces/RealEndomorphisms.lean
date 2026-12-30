import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Localization.Integer
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.SystemDefs
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.Assembly.AbelianSurfaces.PotentiallyAbelian
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.QuadraticEndomorphism
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.IdelicHilbertNinety
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.Oddness
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.OrdinaryPieces
import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.OrdinaryFontaineMazur
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.RankTwoSystems
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.SystemMemberProperties
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.GroupObjectPullback
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Main
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.QuasiProjective
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.Main
section
open Matrix Module
namespace AbelianSurfaceModularity.VanishingTernaryForm
variable {F : Type} [Field F] [CharZero F]

theorem fix_dim (c : Matrix (Fin 4) (Fin 4) F) (hc : c * c = 1) (ht : c.trace = 0) :
    ∃ W : Submodule F (Fin 4 → F), finrank F W = 2 ∧ ∀ w, w ∈ W ↔ c *ᵥ w = w := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  set e : Matrix (Fin 4) (Fin 4) F := (2⁻¹ : F) • (1 + c) with he
  have hee : e * e = e := by
    simp only [he, smul_mul_smul_comm, mul_add, add_mul, one_mul, mul_one, hc]
    rw [show (1 + c + (c + 1) : Matrix (Fin 4) (Fin 4) F) = (2 : F) • (1 + c) by
      rw [two_smul]; abel, smul_smul]
    congr 1; field_simp
  have hT : IsIdempotentElem (toLin' e) := by
    change toLin' e * toLin' e = toLin' e
    rw [Module.End.mul_eq_comp, ← toLin'_mul, hee]
  have hp := LinearMap.IsIdempotentElem.isProj_range _ hT
  have htr : ((finrank F (LinearMap.range (toLin' e)) : ℕ) : F) = 2 := by
    rw [← hp.trace, trace_toLin'_eq]
    simp only [he, trace_smul, trace_add, ht, trace_one, add_zero, Fintype.card_fin, smul_eq_mul]
    norm_num
  refine ⟨LinearMap.range (toLin' e), Nat.cast_injective (R := F) (by simpa using htr),
    fun w => ⟨?_, fun h => LinearMap.mem_range.2 ⟨w, ?_⟩⟩⟩
  · rintro ⟨u, rfl⟩
    simp only [toLin'_apply, mulVec_mulVec]
    congr 1
    simp only [he, mul_smul_comm, mul_add, mul_one, hc]
    rw [add_comm]
  · simp only [toLin'_apply, he, smul_mulVec, add_mulVec, one_mulVec, h]
    rw [← two_smul F w, smul_smul]; simp [h2]

theorem dep (I J c : Matrix (Fin 4) (Fin 4) F) (a b : F) (hIJ : I * J = -(J * I)) (hI : I * I = (-a) • 1)
    (hJ : J * J = (-b) • 1) (hIc : I * c = c * I) (hJc : J * c = c * J) (hc : c * c = 1) (ht : c.trace = 0) :
    ∃ x y z : F, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 2 + a * y ^ 2 + b * z ^ 2 = 0 := by
  obtain ⟨W, hW, hm⟩ := fix_dim c hc ht
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : W)
  have hv0' : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  have st : ∀ A : Matrix (Fin 4) (Fin 4) F, A * c = c * A → A *ᵥ v ∈ W := fun A hA => by
    rw [hm, mulVec_mulVec, ← hA, ← mulVec_mulVec, (hm v).1 hv]
  have hnl : ¬ LinearIndependent F ![(⟨v, hv⟩ : W), ⟨I *ᵥ v, st I hIc⟩, ⟨J *ᵥ v, st J hJc⟩] := fun h => by
    have := h.fintype_card_le_finrank
    simp [hW] at this
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hnl
  have hg' : g 0 • v + g 1 • (I *ᵥ v) + g 2 • (J *ᵥ v) = 0 := by
    simpa [Fin.sum_univ_three] using congrArg Subtype.val hg
  set x := g 0
  set y := g 1
  set z := g 2
  refine ⟨x, y, z, ?_, ?_⟩
  · fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  have hid : (x • (1 : Matrix (Fin 4) (Fin 4) F) - (y • I + z • J)) * (x • 1 + (y • I + z • J)) =
      (x ^ 2 + a * y ^ 2 + b * z ^ 2) • 1 := by
    have hJI : J * I = -(I * J) := by rw [hIJ, neg_neg]
    simp only [sub_mul, mul_add, add_mul, smul_mul_smul_comm, one_mul, mul_one, hI, hJ, hJI, smul_neg,
      smul_smul, add_smul, neg_smul]
    module
  have h0 : (x • (1 : Matrix (Fin 4) (Fin 4) F) + (y • I + z • J)) *ᵥ v = 0 := by
    simp only [add_mulVec, smul_mulVec, one_mulVec]; rw [← add_assoc]; exact hg'
  have h1 := congrArg (fun w => (x • (1 : Matrix (Fin 4) (Fin 4) F) - (y • I + z • J)) *ᵥ w) h0
  simp only [mulVec_mulVec, hid, smul_mulVec, one_mulVec, mulVec_zero] at h1
  exact (smul_eq_zero.1 h1).resolve_right hv0'
end AbelianSurfaceModularity.VanishingTernaryForm
end
section
namespace AbelianSurfaceModularity.VanishingTernaryForm
variable {p : ℕ} [Fact p.Prime]

theorem dvd_of_zmod (x : ℤ_[p]) (h : (p : ZMod (p ^ 2)) * PadicInt.toZModPow 2 x = 0) : (p : ℤ_[p]) ∣ x := by
  have h1 : (p : ℤ_[p]) * x ∈ RingHom.ker (PadicInt.toZModPow (p := p) 2) := by
    rw [RingHom.mem_ker]; simpa using h
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h1
  obtain ⟨t, ht⟩ := h1
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  exact ⟨t, mul_left_cancel₀ hp (by rw [ht]; ring)⟩

def Red (p d : ℕ) : Prop := ∀ a b c : ZMod (p ^ 2), a ^ 2 + b ^ 2 + (d : ZMod (p ^ 2)) * c ^ 2 = 0 →
  (p : ZMod (p ^ 2)) * a = 0 ∧ (p : ZMod (p ^ 2)) * b = 0 ∧ (p : ZMod (p ^ 2)) * c = 0

theorem descent {d : ℕ} (h : Red p d) (k : ℕ) : ∀ a b c : ℤ_[p], a ^ 2 + b ^ 2 + (d : ℤ_[p]) * c ^ 2 = 0 →
    (p : ℤ_[p]) ^ k ∣ a ∧ (p : ℤ_[p]) ^ k ∣ b ∧ (p : ℤ_[p]) ^ k ∣ c := by
  induction k with
  | zero => intro a b c _; simp
  | succ k ih =>
    intro a b c e
    have e' := congrArg (PadicInt.toZModPow (p := p) 2) e
    simp only [map_add, map_mul, map_pow, map_natCast, map_zero] at e'
    obtain ⟨h1, h2, h3⟩ := h _ _ _ e'
    obtain ⟨a', rfl⟩ := dvd_of_zmod a h1
    obtain ⟨b', rfl⟩ := dvd_of_zmod b h2
    obtain ⟨c', rfl⟩ := dvd_of_zmod c h3
    have hp : (p : ℤ_[p]) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    have e2 : a' ^ 2 + b' ^ 2 + (d : ℤ_[p]) * c' ^ 2 = 0 :=
      (mul_eq_zero.1 (show (p : ℤ_[p]) ^ 2 * _ = 0 by rw [← e]; ring)).resolve_left hp
    obtain ⟨u1, u2, u3⟩ := ih _ _ _ e2
    rw [pow_succ']
    exact ⟨mul_dvd_mul_left _ u1, mul_dvd_mul_left _ u2, mul_dvd_mul_left _ u3⟩

theorem eq_zero_of_dvd (x : ℤ_[p]) (h : ∀ k : ℕ, (p : ℤ_[p]) ^ k ∣ x) : x = 0 := by
  by_contra hx
  have := (PadicInt.mem_span_pow_iff_le_valuation x hx (x.valuation + 1)).1
    (Ideal.mem_span_singleton.2 (h _))
  omega

theorem aniso {d : ℕ} (h : Red p d) (a b c : ℚ_[p]) (e : a ^ 2 + b ^ 2 + (d : ℚ_[p]) * c ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p]) ![a, b, c]
  obtain ⟨a', ha⟩ := ht 0
  obtain ⟨b', hb⟩ := ht 1
  obtain ⟨c', hc⟩ := ht 2
  have ht0 : algebraMap ℤ_[p] ℚ_[p] (t : ℤ_[p]) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[p] ℚ_[p])).2 (nonZeroDivisors.coe_ne_zero t)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Algebra.smul_def] at ha hb hc
  have e1 : a' ^ 2 + b' ^ 2 + (d : ℤ_[p]) * c' ^ 2 = 0 := by
    apply IsFractionRing.injective ℤ_[p] ℚ_[p]
    simp only [map_add, map_mul, map_pow, map_natCast, map_zero, ha, hb, hc]
    linear_combination (algebraMap ℤ_[p] ℚ_[p] (t : ℤ_[p])) ^ 2 * e
  have z : ∀ (x : ℚ_[p]) (x' : ℤ_[p]), algebraMap ℤ_[p] ℚ_[p] x' = algebraMap ℤ_[p] ℚ_[p] t * x →
      (∀ k : ℕ, (p : ℤ_[p]) ^ k ∣ x') → x = 0 := fun x x' hx hd => by
    rw [eq_zero_of_dvd x' hd, map_zero] at hx
    exact (mul_eq_zero.1 hx.symm).resolve_left ht0
  exact ⟨z a a' ha fun k => (descent h k _ _ _ e1).1, z b b' hb fun k => (descent h k _ _ _ e1).2.1,
    z c c' hc fun k => (descent h k _ _ _ e1).2.2⟩

theorem red2 : Red 2 1 := by
  change ∀ a b c : ZMod 4, a ^ 2 + b ^ 2 + ((1 : ℕ) : ZMod 4) * c ^ 2 = 0 →
    ((2 : ℕ) : ZMod 4) * a = 0 ∧ ((2 : ℕ) : ZMod 4) * b = 0 ∧ ((2 : ℕ) : ZMod 4) * c = 0
  decide

theorem red3 : Red 3 3 := by
  change ∀ a b c : ZMod 9, a ^ 2 + b ^ 2 + ((3 : ℕ) : ZMod 9) * c ^ 2 = 0 →
    ((3 : ℕ) : ZMod 9) * a = 0 ∧ ((3 : ℕ) : ZMod 9) * b = 0 ∧ ((3 : ℕ) : ZMod 9) * c = 0
  decide +kernel
end AbelianSurfaceModularity.VanishingTernaryForm
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
namespace AbelianSurfaceModularity.VanishingTernaryForm

theorem core (p : ℕ) [Fact p.Prime] (d : ℕ) (h : Red p d) (I J c : SquareMatrix₄ 4 ℤ_[p]) (m n : ℤ) (hm : m ≠ 0)
    (hn : n ≠ 0) (hIJ : I * J = -(J * I)) (hI : I * I = ((-m ^ 2 : ℤ) : SquareMatrix₄ 4 ℤ_[p]))
    (hJ : J * J = ((-((d : ℤ) * n ^ 2) : ℤ) : SquareMatrix₄ 4 ℤ_[p])) (hIc : I * c = c * I) (hJc : J * c = c * J)
    (hc : c * c = 1) (ht : c.trace = 0) : False := by
  let f := (PadicInt.Coe.ringHom (p := p)).mapMatrix (m := Fin 4)
  have sc : ∀ k : ℤ, f (k : SquareMatrix₄ 4 ℤ_[p]) = (k : ℚ_[p]) • (1 : SquareMatrix₄ 4 ℚ_[p]) := fun k => by
    rw [map_intCast, Int.cast_smul_eq_zsmul, zsmul_one]
  have htr : (f c).trace = 0 := by
    have : (f c).trace = PadicInt.Coe.ringHom (p := p) c.trace := by simp [Matrix.trace, f, map_sum]
    rw [this, ht, map_zero]
  obtain ⟨x, y, z, hne, e⟩ := dep (f I) (f J) (f c) ((m : ℚ_[p]) ^ 2) ((d : ℚ_[p]) * (n : ℚ_[p]) ^ 2)
    (by rw [← map_mul, hIJ, map_neg, map_mul])
    (by rw [← map_mul, hI, sc]; push_cast; rfl)
    (by rw [← map_mul, hJ, sc]; push_cast; rfl)
    (by rw [← map_mul, hIc, map_mul]) (by rw [← map_mul, hJc, map_mul])
    (by rw [← map_mul, hc, map_one]) htr
  obtain ⟨h1, h2, h3⟩ := aniso h x ((m : ℚ_[p]) * y) ((n : ℚ_[p]) * z) (by linear_combination e)
  have hm' : (m : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.2 hm
  have hn' : (n : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.2 hn
  have h2' := (mul_eq_zero.1 h2).resolve_left hm'
  have h3' := (mul_eq_zero.1 h3).resolve_left hn'
  simp [h1, h2', h3'] at hne
end AbelianSurfaceModularity.VanishingTernaryForm

theorem AbelianSurfaceModularity.IsIntegralPureCoefficients.loc : AbelianSurfaceModularity.IsIntegralPureCoefficients.LocalQuaternionPairCondition := by
  intro p _ I J c m n hm hn hIJ hI hJ hIc hJc hc ht
  rcases hJ with ⟨rfl, hJ⟩ | ⟨rfl, hJ⟩
  · exact AbelianSurfaceModularity.VanishingTernaryForm.core 2 1 AbelianSurfaceModularity.VanishingTernaryForm.red2 I J c m n hm hn hIJ hI (by rw [hJ]; norm_num) hIc hJc hc ht
  · exact AbelianSurfaceModularity.VanishingTernaryForm.core 3 3 AbelianSurfaceModularity.VanishingTernaryForm.red3 I J c m n hm hn hIJ hI (by rw [hJ]; norm_num) hIc hJc hc ht

end
section
open scoped Matrix Kronecker
noncomputable section
namespace AbelianSurfaceModularity.TraceFreeAnticommuting
open AbelianSurfaceModularity.IsIntegralPureCoefficients
variable {K Γ : Type} [Field K] [Group Γ]

lemma ch (x : SquareMatrix₄ 2 K) : x * x = x.trace • x - x.det • (1 : SquareMatrix₄ 2 K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

lemma sq0 {x : SquareMatrix₄ 2 K} (h : x.trace = 0) : x * x = (-x.det) • (1 : SquareMatrix₄ 2 K) := by
  rw [ch, h, zero_smul, zero_sub, neg_smul]

lemma traceless_anticomm {x y : SquareMatrix₄ 2 K} (hx : x.trace = 0) (hy : y.trace = 0) :
    x * y + y * x = (x * y).trace • (1 : SquareMatrix₄ 2 K) := by
  have a : x 1 1 = - x 0 0 := by
    rw [Matrix.trace_fin_two] at hx; linear_combination hx
  have b : y 1 1 = - y 0 0 := by
    rw [Matrix.trace_fin_two] at hy; linear_combination hy
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, a, b] <;> ring

lemma tr_inv {x y : SquareMatrix₄ 2 K} (h : y * x = 1) : y.trace * x.det = x.trace := by
  have e : x = x.trace • (1 : SquareMatrix₄ 2 K) - x.det • y := by
    calc x = y * (x * x) := by rw [← mul_assoc, h, one_mul]
      _ = _ := by rw [ch, mul_sub, mul_smul_comm, mul_smul_comm, h, mul_one]
  have := congrArg Matrix.trace e
  simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at this
  push_cast at this
  linear_combination this

lemma matrix_two_intCast_eq_smul_one (b : ℤ) : (b : SquareMatrix₄ 2 K) = (b : K) • (1 : SquareMatrix₄ 2 K) := by
  rw [Int.cast_smul_eq_zsmul, zsmul_one]

lemma rr (r : Γ →* GL (Fin 2) K) (g : Γ) : (r g).val * (r g⁻¹).val = 1 := by
  rw [map_inv]; simp

lemma rl (r : Γ →* GL (Fin 2) K) (g : Γ) : (r g⁻¹).val * (r g).val = 1 := by
  rw [map_inv]; simp

lemma rmul (r : Γ →* GL (Fin 2) K) (g h : Γ) : (r (g * h)).val = (r g).val * (r h).val := by simp

lemma rep_gl2_det_ne_zero (r : Γ →* GL (Fin 2) K) (g : Γ) : (r g).val.det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (rr r g)
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

lemma gl_two_rep_val_ne_zero (r : Γ →* GL (Fin 2) K) (g : Γ) : (r g).val ≠ 0 := by
  intro h
  apply rep_gl2_det_ne_zero r g
  rw [h]; simp

lemma cj_mul_val_eq_val_mul (r : Γ →* GL (Fin 2) K) (g : Γ) (x : SquareMatrix₄ 2 K) : cj r g x * (r g).val = (r g).val * x := by
  rw [cj, mul_assoc, rl, mul_one]

lemma conjAction_eq_neg_of_anticommute {r : Γ →* GL (Fin 2) K} {g : Γ} {t : SquareMatrix₄ 2 K} (h : (r g).val * t = -(t * (r g).val)) :
    cj r g t = -t := by
  rw [cj, h, neg_mul, mul_assoc, rr, mul_one]

lemma conjAction_eq_self_of_commute {r : Γ →* GL (Fin 2) K} {g : Γ} {t : SquareMatrix₄ 2 K} (h : (r g).val * t = t * (r g).val) :
    cj r g t = t := by
  rw [cj, h, mul_assoc, rr, mul_one]

lemma conjAction_neg (r : Γ →* GL (Fin 2) K) (g : Γ) (t : SquareMatrix₄ 2 K) : cj r g (-t) = -cj r g t := by
  simp [cj]

lemma conjAction_mul_apply (r : Γ →* GL (Fin 2) K) (g h : Γ) (t : SquareMatrix₄ 2 K) : cj r (g * h) t = cj r g (cj r h t) := by
  simp only [cj, mul_inv_rev, rmul, mul_assoc]

lemma cj_mul_eq_cj_mul_cj (r : Γ →* GL (Fin 2) K) (g : Γ) (x y : SquareMatrix₄ 2 K) : cj r g (x * y) = cj r g x * cj r g y := by
  simp only [cj]
  calc _ = (r g).val * x * (((r g⁻¹).val * (r g).val) * y * (r g⁻¹).val) := by
        rw [rl, one_mul]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

lemma trace_conjAction₂ (r : Γ →* GL (Fin 2) K) (g : Γ) (x : SquareMatrix₄ 2 K) : (cj r g x).trace = x.trace := by
  rw [cj, Matrix.trace_mul_comm, ← mul_assoc, rl, one_mul]

lemma eq_smul_of_traceless_commute {x u : SquareMatrix₄ 2 K} {b : K} (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hx : x.trace = 0) (hu : u.trace = 0)
    (hc : x * u = u * x) (hs : u * u = b • (1 : SquareMatrix₄ 2 K)) :
    x = ((x * u).trace / (2 * b)) • u := by
  have a := traceless_anticomm hx hu
  rw [← hc] at a
  have e : (2 * b) • x = (x * u).trace • u := by
    calc (2 * b) • x = (2 : K) • (x * (u * u)) := by
          rw [hs, mul_smul_comm, mul_one, smul_smul]
      _ = (x * u + x * u) * u := by rw [two_smul, add_mul, mul_assoc]
      _ = _ := by rw [a, smul_mul_assoc, one_mul]
  rw [div_eq_mul_inv, mul_comm, mul_smul, ← e, smul_smul, inv_mul_cancel₀ (mul_ne_zero h2 hb), one_smul]

lemma pow_nil (a : K) {N : SquareMatrix₄ 2 K} (hN : N * N = 0) (k : ℕ) :
    (a • (1 : SquareMatrix₄ 2 K) + N) ^ (k + 1) = (a ^ (k + 1)) • (1 : SquareMatrix₄ 2 K) + (((k : K) + 1) * a ^ k) • N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hN, smul_zero, add_zero]
    push_cast
    module

lemma scal_of_pow [CharZero K] {x : SquareMatrix₄ 2 K} (hd : x.det ≠ 0) (k : ℕ) {ν : K}
    (hk : x ^ (k + 1) = ν • (1 : SquareMatrix₄ 2 K)) (hN : (x - (x.trace / 2) • (1 : SquareMatrix₄ 2 K)) * (x - (x.trace / 2) • (1 : SquareMatrix₄ 2 K)) = 0) :
    ∃ a : K, x = a • (1 : SquareMatrix₄ 2 K) := by
  set a := x.trace / 2 with ha
  set N := x - a • (1 : SquareMatrix₄ 2 K) with hNd
  have hx : x = a • (1 : SquareMatrix₄ 2 K) + N := by rw [hNd]; abel
  have hNt : N.trace = 0 := by
    simp only [hNd, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, ha]
    push_cast; ring
  have a0 : a ≠ 0 := by
    intro h
    have : x = N := by rw [hx, h]; simp
    apply hd
    have h2 := congrArg Matrix.det hN
    rw [← this, Matrix.det_mul] at h2
    simpa using h2
  have p := pow_nil a hN k
  rw [← hx, hk] at p
  have c0 : ((k : K) + 1) * a ^ k ≠ 0 := mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k) (pow_ne_zero _ a0)
  have t := congrArg Matrix.trace p
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, hNt, Fintype.card_fin, smul_eq_mul, mul_zero, add_zero] at t
  push_cast at t
  have e : ν = a ^ (k + 1) := by
    have : (2 : K) * (ν - a ^ (k + 1)) = 0 := by linear_combination t
    have := (mul_eq_zero.1 this).resolve_left two_ne_zero
    linear_combination this
  rw [e] at p
  have : (((k : K) + 1) * a ^ k) • N = 0 := by simpa using p.symm
  have N0 := (smul_eq_zero.1 this).resolve_left c0
  exact ⟨a, by rw [hx, N0, add_zero]⟩

lemma coord {u t v : SquareMatrix₄ 2 K} {b b' : K} (hu : u.trace = 0) (ht : t.trace = 0) (hv : v.trace = 0)
    (a1 : u * t = -(t * u)) (a2 : v * t = -(t * v)) (su : u * u = b • (1 : SquareMatrix₄ 2 K)) (st : t * t = b' • (1 : SquareMatrix₄ 2 K)) :
    (2 * b * b') • v = ((v * u).trace * b') • u - (v * (t * u)).trace • (t * u) := by
  have w0 : (t * u).trace = 0 := by
    have := traceless_anticomm ht hu
    rw [a1, add_neg_cancel] at this
    have := congrFun (congrFun this 0) 0
    simpa using this.symm
  have hA := traceless_anticomm hv hu
  have hB := traceless_anticomm hv w0
  have e1 : (v * u).trace • u = b • v + u * v * u := by
    calc _ = ((v * u).trace • (1 : SquareMatrix₄ 2 K)) * u := by rw [smul_mul_assoc, one_mul]
      _ = v * (u * u) + u * v * u := by rw [← hA, add_mul, mul_assoc v]
      _ = _ := by rw [su, mul_smul_comm, mul_one]
  have ww : t * u * (t * u) = (-(b' * b)) • (1 : SquareMatrix₄ 2 K) := by
    calc _ = t * (u * t) * u := by simp only [mul_assoc]
      _ = -((t * t) * (u * u)) := by rw [a1]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = _ := by rw [st, su, smul_mul_smul_comm, one_mul, neg_smul]
  have wvw : t * u * v * (t * u) = b' • (u * v * u) := by
    calc _ = t * u * (v * t) * u := by simp only [mul_assoc]
      _ = -(t * (u * t) * v * u) := by rw [a2]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = (t * t) * (u * v * u) := by rw [a1]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = _ := by rw [st, smul_mul_assoc, one_mul]
  have e2 : (v * (t * u)).trace • (t * u) = (-(b' * b)) • v + b' • (u * v * u) := by
    calc _ = ((v * (t * u)).trace • (1 : SquareMatrix₄ 2 K)) * (t * u) := by rw [smul_mul_assoc, one_mul]
      _ = v * (t * u * (t * u)) + t * u * v * (t * u) := by rw [← hB, add_mul, mul_assoc v]
      _ = _ := by rw [ww, wvw, mul_smul_comm, mul_one]
  rw [mul_comm (v * u).trace, mul_smul b' (v * u).trace u, e1, e2]
  module
end AbelianSurfaceModularity.TraceFreeAnticommuting
end
end
section
open scoped Matrix Kronecker
noncomputable section
namespace AbelianSurfaceModularity.TraceFreeAnticommuting
open AbelianSurfaceModularity.IsIntegralPureCoefficients
variable {K Γ : Type} [Field K] [Group Γ]

lemma scalar_of_kronecker_eq_one {A B : SquareMatrix₄ 2 K} (h : A ⊗ₖ B = 1) : (∃ α : K, A = α • (1 : SquareMatrix₄ 2 K)) ∧ A 0 0 * B 0 0 = 1 := by
  have e : ∀ i j k l, A i j * B k l = (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) (i, k) (j, l) :=
    fun i j k l => by rw [← h]; rfl
  have e00 := e 0 0 0 0
  have e01 := e 0 1 0 0
  have e10 := e 1 0 0 0
  have e11 := e 1 1 0 0
  simp at e00 e01 e10 e11
  have hB : B 0 0 ≠ 0 := right_ne_zero_of_mul_eq_one e00
  have e01' := e01.resolve_right hB
  have e10' := e10.resolve_right hB
  have e11' : A 1 1 = A 0 0 := mul_right_cancel₀ hB (e11.trans e00.symm)
  refine ⟨⟨A 0 0, ?_⟩, e00⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e01', e10', e11']

lemma trace_eq_zero_of_sq_scalar_of_not_scalar {x : SquareMatrix₄ 2 K} {α : K} (h : x * x = α • (1 : SquareMatrix₄ 2 K)) (hs : ¬ ∃ μ : K, x = μ • (1 : SquareMatrix₄ 2 K)) :
    x.trace = 0 := by
  by_contra ht
  apply hs
  refine ⟨(x.trace)⁻¹ * (α + x.det), ?_⟩
  have e : x.trace • x = (α + x.det) • (1 : SquareMatrix₄ 2 K) := by
    have := ch x
    rw [h] at this
    rw [add_smul, this]; abel
  rw [mul_smul, ← e, smul_smul, inv_mul_cancel₀ ht, one_smul]

def ph (r w : Γ →* GL (Fin 2) K) (e : Γ →* Kˣ) : Γ →* Kˣ :=
  (Matrix.GeneralLinearGroup.det.comp r) * (Matrix.GeneralLinearGroup.det.comp w) * e⁻¹

lemma detProductCharacter_mul_eq (r w : Γ →* GL (Fin 2) K) (e : Γ →* Kˣ) (g : Γ) :
    ((ph r w e g : Kˣ) : K) * e g = (r g).val.det * (w g).val.det := by
  simp [ph, mul_assoc]

lemma trace_mul_trace_eq_zero_of_dual [CharZero K] {r w : Γ →* GL (Fin 2) K} {e : Γ →* Kˣ} {g : Γ}
    (h1 : (r g).val.trace * (w g).val.trace = e g * ((r g⁻¹).val.trace * (w g⁻¹).val.trace))
    (hp : ((ph r w e g : Kˣ) : K) = -1) : (r g).val.trace * (w g).val.trace = 0 := by
  have p := detProductCharacter_mul_eq r w e g
  rw [hp] at p
  have a := tr_inv (rl r g)
  have b := tr_inv (rl w g)
  rw [← a, ← b] at h1 ⊢
  have : (2 : K) * ((r g⁻¹).val.trace * (r g).val.det * ((w g⁻¹).val.trace * (w g).val.det)) = 0 := by
    linear_combination h1 - (r g⁻¹).val.trace * (w g⁻¹).val.trace * p
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

theorem dl0 : DL := by
  intro K Γ _ _ _ _ r w e c u b h1 h2 h3 h4 ec b0 su tu cu tz
  by_cases hs : ∃ μ : K, (r c).val = μ • (1 : SquareMatrix₄ 2 K)
  · exact Or.inl hs
  right
  have bK : (b : K) ≠ 0 := by exact_mod_cast b0
  have su' : u * u = (b : K) • (1 : SquareMatrix₄ 2 K) := by rw [su, matrix_two_intCast_eq_smul_one]
  have hk : ((r c).val * (r c).val) ⊗ₖ ((w c).val * (w c).val) = 1 := by
    rw [← rmul, ← rmul]; exact h4
  obtain ⟨⟨α, hα⟩, k00⟩ := scalar_of_kronecker_eq_one hk
  have tx := trace_eq_zero_of_sq_scalar_of_not_scalar hα hs
  have hcom : (r c).val * u = u * (r c).val := by
    have := cj_mul_val_eq_val_mul r c u
    rw [cu] at this
    exact this.symm
  have hx := eq_smul_of_traceless_commute two_ne_zero bK tx tu hcom su'
  have T0 : ((r c).val * u).trace ≠ 0 := by
    intro h
    rw [h, zero_div, zero_smul] at hx
    exact gl_two_rep_val_ne_zero r c hx
  have ty : (w c).val.trace = 0 := by
    rw [Matrix.trace_mul_comm] at tz
    exact (mul_eq_zero.1 tz).resolve_left T0
  have dd : (r c).val.det * (w c).val.det = 1 := by
    rw [sq0 tx, sq0 ty] at k00
    simpa using k00
  have ec' : (e c : K) = -1 := by simp [ec]
  have pc : ((ph r w e c : Kˣ) : K) = -1 := by
    have := detProductCharacter_mul_eq r w e c
    rw [dd, ec'] at this
    linear_combination -this
  have p2 : ∀ g, ((ph r w e g : Kˣ) : K) ^ 2 = 1 := by
    intro g
    have d := h2 g
    rw [Matrix.det_kronecker] at d
    simp only [Fintype.card_fin] at d
    have p := detProductCharacter_mul_eq r w e g
    have e0 : (e g : K) ^ 2 ≠ 0 := pow_ne_zero _ (e g).ne_zero
    apply mul_right_cancel₀ e0
    rw [one_mul, ← mul_pow, p, mul_pow, d]
  have hm : ∀ g, g ∉ (ph r w e).ker → ((ph r w e g : Kˣ) : K) = -1 := by
    intro g hg
    exact (mul_self_eq_one_iff.1 (by rw [← sq]; exact p2 g)).resolve_left
      (fun h => hg (MonoidHom.mem_ker.2 (Units.ext (by simpa using h))))
  refine ⟨(ph r w e).ker, ((r c).val * u).trace / (2 * b), fun h => ?_, hx, fun g hg => ⟨?_, ?_⟩⟩
  · rw [MonoidHom.mem_ker.1 h, Units.val_one] at pc
    have : (2 : K) = 0 := by linear_combination pc
    exact two_ne_zero this
  · by_contra ht
    apply gl_two_rep_val_ne_zero w g
    apply h3
    intro h hr hd
    have ph1 : ((ph r w e h : Kˣ) : K) = 1 := by
      have := detProductCharacter_mul_eq r w e h
      rw [hr, hd, Units.val_one, Matrix.det_one, one_mul] at this
      exact mul_right_cancel₀ (e h).ne_zero (by rw [this, one_mul])
    have q : ((ph r w e (g * h) : Kˣ) : K) = -1 := by
      rw [map_mul, Units.val_mul, ph1, hm g hg, mul_one]
    have := trace_mul_trace_eq_zero_of_dual (h1 (g * h)) q
    rw [rmul r, rmul w, hr, Units.val_one, mul_one] at this
    exact (mul_eq_zero.1 this).resolve_left ht
  · exact MonoidHom.mem_ker.2 (Units.ext (by
      rw [map_mul, Units.val_mul, hm g hg, pc, Units.val_one]; ring))
end AbelianSurfaceModularity.TraceFreeAnticommuting
end
end
section
open scoped Matrix Kronecker
noncomputable section
namespace AbelianSurfaceModularity.TraceFreeAnticommuting
open AbelianSurfaceModularity.IsIntegralPureCoefficients
variable {K Γ : Type} [Field K] [Group Γ]

lemma gm_left {r : Γ →* GL (Fin 2) K} {u : SquareMatrix₄ 2 K} {b : K} (b0 : b ≠ 0) (su : u * u = b • (1 : SquareMatrix₄ 2 K))
    {Γ' : Subgroup Γ} {c : Γ} {μ : K} (hc : (r c).val = μ • u)
    (hG : ∀ g, g ∉ Γ' → (r g).val.trace = 0 ∧ g * c ∈ Γ')
    (hs : ∀ γ ∈ Γ', ∃ ν : K, (r γ).val = ν • (1 : SquareMatrix₄ 2 K)) (g : Γ) : cj r g u = u := by
  apply conjAction_eq_self_of_commute
  by_cases hg : g ∈ Γ'
  · obtain ⟨ν, e⟩ := hs g hg
    rw [e]; simp
  · obtain ⟨ν, e⟩ := hs _ (hG g hg).2
    rw [rmul, hc] at e
    have μ0 : μ ≠ 0 := by
      rintro rfl
      apply gl_two_rep_val_ne_zero r c
      rw [hc, zero_smul]
    have h : (μ * b) • (r g).val = ν • u := by
      calc _ = (r g).val * (μ • u) * u := by
            rw [mul_assoc, smul_mul_assoc, su, mul_smul_comm, mul_smul_comm, mul_one, smul_smul]
        _ = _ := by rw [e, smul_mul_assoc, one_mul]
    apply smul_right_injective _ (mul_ne_zero μ0 b0)
    show (μ * b) • _ = (μ * b) • _
    rw [← smul_mul_assoc, ← mul_smul_comm, h, smul_mul_assoc, mul_smul_comm]

lemma axis_sq [CharZero K] {Λ : Subring (SquareMatrix₄ 2 K)} (tr : ∀ x ∈ Λ, ∃ n : ℤ, 2 * x.trace = n) {t : SquareMatrix₄ 2 K} (h : t ∈ Λ)
    (ht : t.trace = 0) : ∃ b' : ℤ, (t + t) * (t + t) = (b' : K) • (1 : SquareMatrix₄ 2 K) ∧ ((b' : K) = 0 → t * t = 0) := by
  obtain ⟨n, hn⟩ := tr _ (Λ.mul_mem h h)
  have s := sq0 ht
  have e : (n : K) = 4 * (-t.det) := by
    rw [← hn, s]; simp; ring
  refine ⟨n, ?_, fun h0 => ?_⟩
  · rw [e]
    have : (t + t) * (t + t) = (4 : K) • (t * t) := by
      simp only [add_mul, mul_add]; module
    rw [this, s, smul_smul]
  · rw [h0] at e
    have : -t.det = 0 := (mul_eq_zero.1 e.symm).resolve_left (by norm_num)
    rw [s, this, zero_smul]

lemma mul_self_ne_zero_of_nonscalar [CharZero K] {x : SquareMatrix₄ 2 K} (hd : x.det ≠ 0) (k : ℕ) {ν : K} (hk : x ^ (k + 1) = ν • (1 : SquareMatrix₄ 2 K))
    (hs : ¬ ∃ a : K, x = a • (1 : SquareMatrix₄ 2 K)) {t : SquareMatrix₄ 2 K} {n : ℤ} (hn : 2 * x.trace = n)
    (ht : t = (4 : K) • x - (n : K) • (1 : SquareMatrix₄ 2 K)) : t * t ≠ 0 := by
  intro h
  apply hs
  have e : t = (4 : K) • (x - (x.trace / 2) • (1 : SquareMatrix₄ 2 K)) := by
    rw [ht, ← hn]; module
  rw [e, smul_mul_smul_comm] at h
  exact scal_of_pow hd k hk ((smul_eq_zero.1 h).resolve_left (by norm_num))

lemma anti {x d t : SquareMatrix₄ 2 K} {n : K} (hx : x.trace = 0) (hd : (x * d).trace = 0) (tt : t.trace = 0)
    (ht : t = (8 : K) • d - n • (1 : SquareMatrix₄ 2 K)) : x * t = -(t * x) := by
  have h0 : (x * t).trace = 0 := by
    rw [ht, mul_sub, mul_smul_comm, mul_smul_comm, mul_one]
    simp [Matrix.trace_sub, Matrix.trace_smul, hx, hd]
  have a := traceless_anticomm hx tt
  rw [h0, zero_smul] at a
  exact eq_neg_of_add_eq_zero_left a

theorem gm0 : LiftedOrderStructure := by
  intro K Γ _ _ _ _ r Λ u b D L Γ' c μ hc hr hG
  obtain ⟨⟨H, hN, hF, hH⟩, stab, tr, mem, ne, sq, tr0⟩ := D
  have bK : (b : K) ≠ 0 := by exact_mod_cast ne
  have su : u * u = (b : K) • (1 : SquareMatrix₄ 2 K) := by rw [sq, matrix_two_intCast_eq_smul_one]
  by_cases hs : ∀ γ ∈ Γ', ∃ ν : K, (r γ).val = ν • (1 : SquareMatrix₄ 2 K)
  · exact Or.inl (gm_left bK su hr hG hs)
  right
  push Not at hs
  obtain ⟨γ, hγ, hns⟩ := hs
  obtain ⟨μ', m0, hd⟩ := L γ
  obtain ⟨n, hn⟩ := tr _ hd
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := H))
  obtain ⟨ν, hν⟩ := hH _ (Subgroup.pow_index_mem H γ)
  rw [hk, map_pow, Units.val_pow_eq_pow_val] at hν
  set d := μ' • (r γ).val with dd
  have d0 : d.det ≠ 0 := by
    rw [dd, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ m0) (rep_gl2_det_ne_zero r γ)
  have dk : d ^ (k + 1) = (μ' ^ (k + 1) * ν) • (1 : SquareMatrix₄ 2 K) := by
    rw [dd, smul_pow, ← Nat.succ_eq_add_one, hν, smul_smul]
  have dns : ¬ ∃ a : K, d = a • (1 : SquareMatrix₄ 2 K) := by
    rintro ⟨a, e⟩
    apply hns (μ'⁻¹ * a)
    rw [mul_smul, ← e, dd, smul_smul, inv_mul_cancel₀ m0, one_smul]
  set t0 : SquareMatrix₄ 2 K := ((4 : ℤ) : SquareMatrix₄ 2 K) * d - (n : SquareMatrix₄ 2 K) with t0d
  have t0e : t0 = (4 : K) • d - (n : K) • (1 : SquareMatrix₄ 2 K) := by
    rw [t0d, matrix_two_intCast_eq_smul_one 4, matrix_two_intCast_eq_smul_one n, smul_mul_assoc, one_mul]; norm_num
  have t0Λ : t0 ∈ Λ := Λ.sub_mem (Λ.mul_mem (intCast_mem Λ 4) hd) (intCast_mem Λ n)
  have t0t : t0.trace = 0 := by
    rw [t0e, ← hn]; simp [Matrix.trace_sub, Matrix.trace_smul]; ring
  obtain ⟨b', st, hb'⟩ := axis_sq tr t0Λ t0t
  have b'0 : (b' : K) ≠ 0 := fun h => mul_self_ne_zero_of_nonscalar d0 k dk dns hn t0e (hb' h)
  set t := t0 + t0 with td
  have tΛ : t ∈ Λ := Λ.add_mem t0Λ t0Λ
  have tt : t.trace = 0 := by rw [td, Matrix.trace_add, t0t, add_zero]
  have te : t = (8 : K) • d - ((2 : K) * n) • (1 : SquareMatrix₄ 2 K) := by rw [td, t0e]; module
  have an : ∀ g, g ∉ Γ' → (r g).val * t = -(t * (r g).val) := by
    intro g hg
    refine anti (hG g hg).1 ?_ tt te
    have : g * γ ∉ Γ' := fun h => hg (by simpa using Γ'.mul_mem h (Γ'.inv_mem hγ))
    have h := (hG _ this).1
    rw [rmul] at h
    rw [dd, mul_smul_comm, Matrix.trace_smul, h, smul_zero]
  have ut : u * t = -(t * u) := by
    have h := an c hc
    rw [hr] at h
    have μ0 : μ ≠ 0 := by
      rintro rfl
      apply gl_two_rep_val_ne_zero r c
      rw [hr, zero_smul]
    apply smul_right_injective _ μ0
    show μ • _ = μ • _
    rw [smul_neg, ← smul_mul_assoc, h, mul_smul_comm]
  refine ⟨t, ⟨tΛ, tt, ⟨b', ?_, ?_⟩, fun g => ?_⟩, conjAction_eq_neg_of_anticommute (an c hc), ut, fun g hg => ?_⟩
  · exact fun h => b'0 (by rw [h]; simp)
  · rw [st, matrix_two_intCast_eq_smul_one]
  · by_cases h : g ∈ Γ'
    · left
      have h' : g * c⁻¹ ∉ Γ' := fun h' => hc (by simpa using Γ'.mul_mem (Γ'.inv_mem h') h)
      have e : g = (g * c⁻¹) * c := by group
      rw [e, conjAction_mul_apply, conjAction_eq_neg_of_anticommute (an c hc), conjAction_neg, conjAction_eq_neg_of_anticommute (an _ h'), neg_neg]
    · exact Or.inr (conjAction_eq_neg_of_anticommute (an g h))
  · have vΛ := stab g u mem
    obtain ⟨n1, h1⟩ := tr _ (Λ.mul_mem vΛ mem)
    obtain ⟨n2, h2⟩ := tr _ (Λ.mul_mem vΛ (Λ.mul_mem tΛ mem))
    have tv : (cj r g u).trace = 0 := by rw [trace_conjAction₂, tr0]
    have a2 : cj r g u * t = -(t * cj r g u) := by
      have := congrArg (cj r g) ut
      rwa [conjAction_neg, cj_mul_eq_cj_mul_cj, cj_mul_eq_cj_mul_cj, hg] at this
    have co := coord tr0 tt tv ut a2 su st
    have b'z : b' ≠ 0 := fun h => b'0 (by rw [h]; simp)
    refine ⟨4 * b * b', n1 * b', -n2, mul_ne_zero (mul_ne_zero (by norm_num) ne) b'z, ?_⟩
    rw [← Int.cast_smul_eq_zsmul K, ← Int.cast_smul_eq_zsmul K, ← Int.cast_smul_eq_zsmul K]
    push_cast
    rw [← h1, ← h2]
    linear_combination (norm := module) (2 : K) • co
end AbelianSurfaceModularity.TraceFreeAnticommuting
end
end
section
theorem AbelianSurfaceModularity.IsIntegralPureCoefficients.gm : AbelianSurfaceModularity.IsIntegralPureCoefficients.LiftedOrderStructure := AbelianSurfaceModularity.TraceFreeAnticommuting.gm0
theorem AbelianSurfaceModularity.IsIntegralPureCoefficients.dl : AbelianSurfaceModularity.IsIntegralPureCoefficients.DL := AbelianSurfaceModularity.TraceFreeAnticommuting.dl0
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement AbelianSurfaceModularity.IsIntegralPureCoefficients
open scoped Matrix
noncomputable section
namespace AbelianSurfaceModularity.QuaternionOrderCases
variable {K Γ : Type} [Field K] [Group Γ]
variable {r : Γ →* GL (Fin 2) K} {Λ : Subring (SquareMatrix₄ 2 K)} {u : SquareMatrix₄ 2 K} {b : ℤ} {x : SquareMatrix₄ 2 K}

theorem conjAction_add (g : Γ) (x y : SquareMatrix₄ 2 K) : cj r g (x + y) = cj r g x + cj r g y := by
  simp [cj, mul_add, add_mul]

theorem det_smul_rep_ne_zero {g : Γ} {μ : K} (hμ : μ ≠ 0) : (μ • (r g).val).det ≠ 0 := by
  have : IsUnit (r g).val.det := (Matrix.isUnit_iff_isUnit_det _).mp (r g).isUnit
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hμ) this.ne_zero

theorem trace_zero_or_scalar [CharZero K] (D : Dat r Λ u b) (h : ∀ d, InD r Λ d → d = 1 ∨ d = -1) (hx : x ∈ Λ)
    {g : Γ} {μ : K} (hμ : μ ≠ 0) (hxg : x = μ • (r g).val) : x.trace = 0 ∨ ∃ c : K, x = c • (1 : SquareMatrix₄ 2 K) := by
  have hδ : x.det ≠ 0 := hxg ▸ det_smul_rep_ne_zero hμ
  obtain ⟨n1, h1⟩ := D.tr x hx
  obtain ⟨n2, h2⟩ := D.tr (x * x) (Λ.mul_mem hx hx)
  have hc := ch x
  have h3 : (x * x).trace = x.trace ^ 2 - 2 * x.det := by
    rw [hc, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
    simp
    ring
  have h8 : 8 * x.det = ((n1 ^ 2 - 2 * n2 : ℤ) : K) := by
    push_cast
    rw [← h1, ← h2, h3]
    ring
  have hN : n1 ^ 2 - 2 * n2 ≠ 0 := by
    intro h0
    rw [h0] at h8
    simp at h8
    exact hδ h8
  have hxx : x * x = (μ * μ) • (r (g * g)).val := by
    rw [hxg, smul_mul_smul_comm, map_mul, Units.val_mul]
  have he : InD r Λ (x.det⁻¹ • (x * x)) := by
    refine ⟨?_, ⟨_, hN, ?_⟩, g * g, x.det⁻¹ * (μ * μ), ?_⟩
    · rw [Matrix.det_smul, Matrix.det_mul]
      simp
      field_simp
    · have : (n1 ^ 2 - 2 * n2) • (x.det⁻¹ • (x * x)) = (8 : ℤ) • (x * x) := by
        rw [← Int.cast_smul_eq_zsmul K, ← Int.cast_smul_eq_zsmul K, smul_smul, ← h8]
        congr 1
        push_cast
        field_simp
      rw [this]
      exact Λ.zsmul_mem (Λ.mul_mem hx hx) _
    · rw [hxx, smul_smul]
  by_cases ht : x.trace = 0
  · exact Or.inl ht
  right
  rcases h _ he with h4 | h4
  · have xx : x * x = x.det • (1 : SquareMatrix₄ 2 K) := by
      rw [← h4, smul_smul, mul_inv_cancel₀ hδ, one_smul]
    rw [xx] at hc
    have h5 : x.trace • x = (2 * x.det) • (1 : SquareMatrix₄ 2 K) := by
      rw [two_mul, add_smul]
      exact sub_eq_iff_eq_add.mp hc.symm
    refine ⟨2 * x.det / x.trace, ?_⟩
    calc x = x.trace⁻¹ • (x.trace • x) := (inv_smul_smul₀ ht x).symm
      _ = _ := by
        rw [h5, smul_smul]
        congr 1
        field_simp
  · exfalso
    have xx : x * x = -(x.det • (1 : SquareMatrix₄ 2 K)) := by
      rw [← smul_neg, ← h4, smul_smul, mul_inv_cancel₀ hδ, one_smul]
    rw [xx] at hc
    have h5 : x.trace • x = 0 := by
      have := sub_eq_iff_eq_add.mp hc.symm
      rw [this]
      simp
    rcases smul_eq_zero.mp h5 with h6 | h6
    · exact ht h6
    · exact hδ (by rw [h6]; simp)

theorem trace_eq_zero_or_scalar [CharZero K] (D : Dat r Λ u b) (hL : Lift r Λ) (h : ∀ d, InD r Λ d → d = 1 ∨ d = -1) (g : Γ) :
    (r g).val.trace = 0 ∨ ∃ c : K, (r g).val = c • (1 : SquareMatrix₄ 2 K) := by
  obtain ⟨μ, hμ, hm⟩ := hL g
  rcases trace_zero_or_scalar D h hm hμ rfl with h1 | ⟨c, h1⟩
  · left
    rw [Matrix.trace_smul] at h1
    exact (smul_eq_zero.mp h1).resolve_left hμ
  · exact Or.inr ⟨μ⁻¹ * c, by rw [mul_smul, ← h1, inv_smul_smul₀ hμ]⟩

theorem caseC [CharZero K] (D : Dat r Λ u b) (hL : Lift r Λ) (h : ∀ d, InD r Λ d → d = 1 ∨ d = -1) :
    ∃ t, IsStableAxis r Λ t := by
  by_cases hs : ∀ g, ∃ c : K, (r g).val = c • (1 : SquareMatrix₄ 2 K)
  · refine ⟨u, D.mem, D.tr0, ⟨b, D.ne, D.sq⟩, fun g => Or.inl (conjAction_of_commute ?_)⟩
    obtain ⟨c, hc⟩ := hs g
    rw [hc]
    simp
  obtain ⟨g0, hg0⟩ := not_forall.mp hs
  have t0 := (trace_eq_zero_or_scalar D hL h g0).resolve_right hg0
  obtain ⟨μ, hμ, hd⟩ := hL g0
  obtain ⟨d, hdd⟩ : ∃ d, d = μ • (r g0).val := ⟨_, rfl⟩
  rw [← hdd] at hd
  have td : d.trace = 0 := by rw [hdd, Matrix.trace_smul, t0, smul_zero]
  have hdet : d.det ≠ 0 := hdd ▸ det_smul_rep_ne_zero hμ
  have hd2 : d * d = -(d.det • (1 : SquareMatrix₄ 2 K)) := by
    have := ch d
    rw [td] at this
    simpa using this
  obtain ⟨n2, h2⟩ := D.tr (d * d) (Λ.mul_mem hd hd)
  have h3 : (n2 : K) = -(4 * d.det) := by
    rw [← h2, hd2, Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_one]
    simp
    ring
  have hn2 : n2 ≠ 0 := by
    rintro rfl
    simp at h3
    exact hdet h3
  have key : ∀ g, cj r g d = d ∨ cj r g d = -d := by
    intro g
    rcases trace_eq_zero_or_scalar D hL h g with h1 | ⟨c, h1⟩
    swap
    · exact Or.inl (conjAction_of_commute (by rw [h1]; simp))
    rcases trace_eq_zero_or_scalar D hL h (g * g0) with h4 | ⟨c, h4⟩
    · right
      apply conjAction_of_anticommute
      have hp := pol (r g).val d h1 td
      have : ((r g).val * d).trace = 0 := by
        rw [hdd, mul_smul_comm, Matrix.trace_smul, ← Units.val_mul, ← map_mul, h4, smul_zero]
      rw [this, zero_smul] at hp
      exact eq_neg_of_add_eq_zero_left hp
    · left
      apply conjAction_of_commute
      have e1 : (r g).val * d = (μ * c) • (1 : SquareMatrix₄ 2 K) := by
        rw [hdd, mul_smul_comm, ← Units.val_mul, ← map_mul, h4, smul_smul]
      have e2 : (r g).val * (d * d) = (μ * c) • d := by
        rw [← mul_assoc, e1, smul_mul_assoc, one_mul]
      rw [hd2, mul_neg, mul_smul_comm, mul_one] at e2
      have e3 : (r g).val = (d.det⁻¹ * -(μ * c)) • d := by
        rw [mul_smul, neg_smul, ← e2, neg_neg, inv_smul_smul₀ hdet]
      rw [e3, smul_mul_assoc, mul_smul_comm]
  refine ⟨d + d, Λ.add_mem hd hd, by rw [Matrix.trace_add, td, add_zero], ⟨n2, hn2, ?_⟩, fun g => ?_⟩
  · have : (d + d) * (d + d) = (4 : K) • (d * d) := by
      simp only [add_mul, mul_add]
      module
    rw [this, hd2, intCast_eq_smul_one, h3, smul_neg, smul_smul, neg_smul]
  · rcases key g with h1 | h1
    · left; rw [conjAction_add, h1]
    · right; rw [conjAction_add, h1, neg_add]
end AbelianSurfaceModularity.QuaternionOrderCases
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement AbelianSurfaceModularity.IsIntegralPureCoefficients AbelianSurfaceModularity.QuaternionOrderCases
open scoped Matrix

theorem AbelianSurfaceModularity.IsIntegralPureCoefficients.hq : AbelianSurfaceModularity.IsIntegralPureCoefficients.QuaternionAlternative := by
  intro K Γ _ _ _ _ r Λ u b D hL
  by_cases h0 : ∃ d, InD r Λ d ∧ d.trace = 0
  · obtain ⟨i, hi, ti⟩ := h0
    exact caseA D hi ti
  left
  have h0' : ∀ d, InD r Λ d → d.trace ≠ 0 := fun d hd ht => h0 ⟨d, hd, ht⟩
  by_cases h1 : ∃ (w : SquareMatrix₄ 2 K) (τ : ℤ), InD r Λ w ∧ w.trace = τ ∧ (τ = 1 ∨ τ = -1)
  · obtain ⟨w, τ, hw, ht, hτ⟩ := h1
    exact caseB D hw ht hτ h0'
  refine caseC D hL fun d hd => ?_
  obtain ⟨n, hn, hc⟩ := hd.small D
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact absurd (by simpa using hn) (h0' d hd)
  · exact absurd ⟨d, 1, hd, hn, Or.inl rfl⟩ h1
  · exact absurd ⟨d, -1, hd, hn, Or.inr rfl⟩ h1
  · exact Or.inl (hd.two D (by simpa using hn))
  · exact Or.inr (hd.eq_neg_one_of_trace_eq_neg_two D (by simpa using hn))

end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open EllipticTateModule (ez IsComplexConjugation₄)
open scoped Matrix Kronecker
noncomputable section
namespace AbelianSurfaceModularity
namespace IsIntegralPureCoefficients
variable {l : ℕ} [Fact l.Prime]
lemma zi : Function.Injective (zq l) := (algebraMap ℚ_[l] (Ql l)).injective.comp Subtype.val_injective
lemma trm (x : SquareMatrix₄ 4 ℤ_[l]) : (x.map (zq l)).trace = zq l x.trace := by simp [Matrix.trace]
lemma exists_int_trace_endomorphism {S : Sys} (h : S.SystemConsequences) (x : S.E) : ∃ n : ℤ, ∀ (p : ℕ) [Fact p.Prime], (S.τ p x).trace = n := by
  obtain ⟨f, hf⟩ := h.chp x
  exact ⟨-f.coeff 3, fun p _ => by rw [Matrix.trace_eq_neg_charpoly_coeff, hf]; simp⟩
lemma cc_sq {c : G} (h : IsComplexConjugation₄ c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := h
  exact AlgEquiv.ext fun z => φ.injective (by rw [AlgEquiv.mul_apply, hφ, hφ]; simp)
end IsIntegralPureCoefficients
open IsIntegralPureCoefficients
theorem cl (hP : T.EndomorphismActionPieces) (hO : T.PieceOddDeterminant) (hBJ : StableAxisAlternative) (hLF : LF) (hGM : LiftedOrderStructure) (hHQ : QuaternionAlternative) (hDL : DL) (hL : LocalQuaternionPairCondition) (h1 : RankTwoPiecesComparison)
    (h2 : TensorFactorization) (hG : GaloisNonPotentiallyAbelianStructure) : T.CliffordStep := by
  intro S l _ c u b h _ hc hu cu hA
  by_cases al : ∀ g, S.a g u = u ∨ S.a g u = -u
  · exact .inl ⟨u, b, c, hu, hc, cu, al⟩
  obtain ⟨g₀, hg⟩ := not_forall.1 al
  obtain ⟨N, β, s, s', hn, hf, Nu, hβ, ⟨j, ji, ju, jr⟩, ⟨j', ji', ju', jr'⟩, sp, sp'⟩ := hG S l u b h hu hA
  obtain ⟨⟨f, -, am, -⟩, -⟩ := hP S h
  let τ : S.E →+* SquareMatrix₄ 4 (Ql l) := (zq l).mapMatrix.comp (S.τ l)
  have inj : Function.Injective τ := (Matrix.map_injective zi).comp (h.inj l)
  let ρ₀ (p : ℕ) [Fact p.Prime] : G →* GL (Fin 4) ℤ_[p] := .mk' (S.ρ p) fun a b => h.hom p a trivial b trivial
  let ρ : G →* GL (Fin 4) (Ql l) := (Matrix.GeneralLinearGroup.map (zq l)).comp (ρ₀ l)
  let e : G →* (Ql l)ˣ := (Units.map (zq l).toMonoidHom).comp (.mk' (ez l) EllipticTateModule.ComplexConjugationCMFields.padicCyclotomic_mul₂)
  have rv : ∀ g, (ρ g).val = (zq l).mapMatrix (S.ρ l g).val := fun _ => rfl
  have eqv : ∀ g x, τ (S.a g x) * (ρ g).val = (ρ g).val * τ x := fun g x => by
    have := congrArg (zq l).mapMatrix (h.eqv l g x)
    rwa [map_mul, map_mul] at this
  have tt : ∀ x, (τ x).trace = zq l (S.τ l x).trace := fun x => trm _
  have u0 : (τ u).trace = 0 := by rw [tt, hu.2.2, map_zero]
  have cm : ∀ x, (∀ k ∈ Gal N, S.a k x = x) → ∀ k ∈ Gal N, τ x * (ρ k).val = (ρ k).val * τ x := fun x hx k hk => by
    rw [← eqv, hx k hk]
  have b0 : β ≠ 0 := fun z => hu.1 (by rw [z] at hβ; exact_mod_cast (by simpa using hβ.symm : (b : Ql l) = 0))
  have key := h1 (Ql l) G (Gal N) (fun g => (ρ g).val) _ _ j j' (τ u) (τ (S.a g₀ u)) β b0 ji ji' ju ju' jr jr' sp
    (cm _ fun k hk => by
      have := hn.conj_mem k hk g₀⁻¹
      rw [← am, show k * g₀ = g₀ * (g₀⁻¹ * k * g₀⁻¹⁻¹) by group, am, Nu _ this])
    (by obtain ⟨f, hf⟩ := f g₀
        rw [← map_mul, hf, ← map_mul, hu.2.1, hβ, map_intCast, map_intCast, Int.cast_smul_eq_zsmul]; simp)
    (by rw [(Units.eq_mul_inv_iff_mul_eq (ρ g₀)).2 (eqv g₀ u), Matrix.trace_mul_cycle]; simpa using u0)
  rcases key with k | k | ⟨Φ, hΦ, hH⟩
  · exact (hg (.inl (inj k))).elim
  · exact (hg (.inr (inj (by rw [k, map_neg])))).elim
  obtain ⟨q1, q2, q3⟩ := h2 (Ql l) G (Gal N) ρ _ Φ hn sp hH
  obtain ⟨y, hy⟩ := q1 _ (cm u Nu)
  have det : ∀ g, (ρ g).val.det = (e g : Ql l) ^ 2 := fun g => by
    rw [rv, ← RingHom.map_det, h.det, map_pow]; rfl
  have sq : ∀ t, IsIntegralPureCoefficients.HasIntegerSquareTraceZero τ t → ∃ b, S.IsTraceZeroSquareRoot t b := by
    rintro t ⟨⟨b, hb, q⟩, t0⟩
    obtain ⟨n, hn⟩ := exists_int_trace_endomorphism h t
    have : n = 0 := by rw [tt, hn] at t0; simpa using t0
    exact ⟨b, hb, q, fun p _ => by rw [hn, this]; simp⟩
  rcases mid hBJ hLF hGM hHQ hDL τ S.a e (Gal N) s c u b y inj eqv hΦ
    (fun x => (exists_int_trace_endomorphism h x).imp fun n hn => by rw [tt, hn, map_intCast]) hn hf hH q2 q3
    (fun g => by
      have := congrArg (zq l) (h.dual l g)
      rwa [map_mul, ← trm, ← trm] at this) det
    (sp' fun k hk => by
      have := det k
      rw [hH k hk, (hΦ _).2, Matrix.det_kronecker] at this
      show _ = (e k : Ql l) ^ 2
      simpa using this)
    (cc_sq hc) (Units.ext (by show zq l (ez l c : ℤ_[l]) = _; rw [EllipticTateModule.ComplexConjugationCMFields.ez_eq_neg_one_of_Cc hc]; simp)) hy hu.1 hu.2.1 u0 cu
    (by have := congrArg (zq l) (hO S u b c h hu hc cu l)
        rwa [← trm, Matrix.map_mul, map_zero] at this) with
    ⟨t, q, ct, g⟩ | ⟨t, q, ct, ut, g, r⟩ | ⟨I, J, m, n, hm, hn, p1, p2, p3, cI, cJ⟩
  · obtain ⟨b', q⟩ := sq t q
    exact .inl ⟨t, b', c, q, hc, ct, g⟩
  · obtain ⟨b', q⟩ := sq t q
    exact .inr ⟨t, b', u, b, c, q, hu, hc, ct, cu, ut, g, r⟩
  have fin : ∀ (p : ℕ) [Fact p.Prime], (p = 2 ∧ J * J = ((-n ^ 2 : ℤ) : S.E) ∨
      p = 3 ∧ J * J = ((-3 * n ^ 2 : ℤ) : S.E)) → False := fun p _ hp => by
    refine hL p (S.τ p I) (S.τ p J) (S.ρ p c).val m n hm hn (by rw [← map_mul, p1, map_neg, map_mul])
      (by rw [← map_mul, p2, map_intCast]) (hp.imp (.imp_right fun q => ?_) (.imp_right fun q => ?_))
      (by rw [← h.eqv, cI]) (by rw [← h.eqv, cJ]) ?_ (h.cc p c hc)
    · rw [← map_mul, q, map_intCast]
    · rw [← map_mul, q, map_intCast]
    · have := congrArg Units.val (map_mul (ρ₀ p) c c)
      rw [cc_sq hc, map_one] at this
      exact this.symm
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (p3.elim (fun q => fin 2 (.inl ⟨rfl, q⟩)) fun q => fin 3 (.inr ⟨rfl, q⟩)).elim
end AbelianSurfaceModularity
end
end
section
namespace AbelianSurfaceModularity.L
theorem det : T.WeightTwoCharIsCyclotomic := AbelianSurfaceModularity.det wt unramifiedAtLFiniteOrder_holds
theorem odd : T.PieceOddDeterminant := AbelianSurfaceModularity.odd endomorphismActionPieces_holds det ordinaryDistinguishedPrimes_holds ord
theorem cl : T.CliffordStep := AbelianSurfaceModularity.cl endomorphismActionPieces_holds odd IsIntegralPureCoefficients.bj IsIntegralPureCoefficients.lf IsIntegralPureCoefficients.gm IsIntegralPureCoefficients.hq IsIntegralPureCoefficients.dl IsIntegralPureCoefficients.loc IsIntegralPureCoefficients.st1 IsIntegralPureCoefficients.st2 (IsIntegralPureCoefficients.gal endomorphismActionPieces_holds jh)
theorem gl2 (O : TotallyRealModularity.OrdBox) : T.GL2 := AbelianSurfaceModularity.gl2 big (ordinaryFontaineMazurDescent_of_rankTwo TotallyRealModularity.fontaineMazur_ordinary_unramified TotallyRealModularity.shapeO O) mw unramifiedAtLFiniteOrder_holds pac
theorem i4 (O : TotallyRealModularity.OrdBox) : T.I4 := AbelianSurfaceModularity.i4 ok2 (traceFreePartSquare_of_pieces (noCharacterOverRealField_of wt unramifiedAtLFiniteOrder_holds ord) endomorphismActionPieces_holds ordinaryDistinguishedPrimes_holds) cl
  (beta endomorphismActionPieces_holds odd det (pord endomorphismActionPieces_holds) (gl2 O) ordinaryDistinguishedPrimes_holds ord pa jh modularSumInduction_holds)
  (gamma endomorphismActionPieces_holds odd det (pord endomorphismActionPieces_holds) (gl2 O) ordinaryDistinguishedPrimes_holds ord pa mt (SystemCharacterData.eta endomorphismActionPieces_holds h90) (SystemCharacterData.ind m1 modularSumInduction_holds) SystemCharacterData.coefficientIntegralityPurity_holds₂) ordinaryDistinguishedPrimes_holds ord pa
end AbelianSurfaceModularity.L
end
section
namespace AbelianSurfaceModularity
theorem i4T : T.I4 := L.i4 TotallyRealModularity.FontaineLaffaille.ordBox
theorem s4 : RealEndomorphismSurfaceModularity := e4 L.sys L.groupObjectToAbelianVariety_holds L.nilpotentGivesRealProjector_holds bas i4T
theorem s3B : AbelianSurfaceDefinitions.S3 := abelianSurface_definitions_statement_of_internal s3
theorem s4B : AbelianSurfaceDefinitions.S4 := realEndomorphismSurfaceModularity_imp s4
end AbelianSurfaceModularity
end
section
theorem AbelianSurfaceModularity.main : AbelianSurfaceModularity.Main := AbelianSurfaceModularity.main_of AbelianSurfaceModularity.i4T
end
