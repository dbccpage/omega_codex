import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreFamily.TorsionCoordinateDivides
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreFamily.KleinForms

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {t : ℂ} {s : Fin 4 → ℂ → ℂ} {P η : Fin 2 → ℂ}

theorem partialDeriv_fin_one {g : ℂ → ℂ} (hg : Differentiable ℂ g) (k : Fin 1) : pd k (fun z => g (z 0)) = fun z => deriv g (z 0) := by
  funext z
  have := ((hg (z 0)).hasDerivAt.comp_hasFDerivAt z (hasFDerivAt_apply (𝕜 := ℂ) 0 z)).fderiv
  rw [pd, show (fun z : Fin 1 → ℂ => g (z 0)) = g ∘ fun z => z 0 from rfl, this, Subsingleton.elim k 0]
  simp

def fiL (P : Fin 2 → ℂ) (l : ℕ) (m : Fin 2 → ℤ) : ℂ := ((8 * m 0 : ℤ) * P 0 + (8 * m 1 : ℤ) * P 1) / l
def fiW (s : Fin 4 → ℂ → ℂ) (z e : ℂ) (j : ℕ) (i : Fin 4) : ℂ := exp (-(j ^ 2 * (e * z / 2))) * s i (j * z)
theorem raw_Y_nsmul_eq (F : SigFam) (l : ℕ) (m : Fin 2 → ℤ) (j : ℕ) (i τ) :
    (F.raw l).Y l (j • m) i τ = fiW (F.s τ) (fiL (F.P τ) l m) (fiL (F.η τ) l m) j i := by
  simp only [Raw.Y, Raw.Ψ, SigFam.raw, fiW, fiL]
  congr 2 <;> simp [mulVec, dotProduct, rq, Fin.sum_univ_succ] <;> ring

namespace IsSig
variable (h : IsSig t s P η)
include h
theorem W_add (z e j k i i') : fiW s z e (j + 2 * k) i * fiW s z e j i' = fiT t (fiW s z e (j + k)) (fiW s z e k) i i' := by
  have a := h.add i i' ((j + k : ℕ) * z) (k * z)
  rw [show ((j + k : ℕ) : ℂ) * z + k * z = (j + 2 * k : ℕ) * z by push_cast; ring,
    show ((j + k : ℕ) : ℂ) * z - k * z = j * z by push_cast; ring] at a
  have x : exp (-(((j + 2 * k : ℕ) : ℂ) ^ 2 * (e * z / 2))) * exp (-(j ^ 2 * (e * z / 2))) =
      (exp (-(((j + k : ℕ) : ℂ) ^ 2 * (e * z / 2))) * exp (-(k ^ 2 * (e * z / 2)))) ^ 2 := by
    rw [pow_two (_ * _)]; simp only [← exp_add]; congr 1; push_cast; ring
  simp only [fiT, sigmaMonomial, fiW] at a ⊢
  rw [mul_mul_mul_comm, x, a]; ring
theorem W_per {l : ℕ} (hl : l ≠ 0) (m j i) : fiW s (fiL P l m) (fiL η l m) (j + l) i = fiW s (fiL P l m) (fiL η l m) j i := by
  obtain ⟨ε, -, e1, e⟩ := h.lat i (8 * m 0) (8 * m 1)
  have k : ∀ P : Fin 2 → ℂ, ((8 * m 0 : ℤ) * P 0 + (8 * m 1 : ℤ) * P 1) = l * fiL P l m := fun P => by
    rw [fiL, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hl)]
  simp only [k, e1 (by omega) (by omega), one_mul] at e
  simp only [fiW, Nat.cast_add, add_mul, e, ← mul_assoc, ← exp_add]
  congr 2; ring
theorem W_ne {l : ℕ} (hl : l.Prime) (ho : Odd l) {m : Fin 2 → ℤ} (hm : ¬∀ a, (l : ℤ) ∣ m a) {j} (hj : ¬l ∣ j) (e) :
    fiW s (fiL P l m) e j 0 ≠ 0 := by
  refine mul_ne_zero (exp_ne_zero _) fun k => hm ?_
  have l0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  obtain ⟨a, b, ha, hb⟩ := h.zeroR (a := j * (8 * m 0) / l) (b := j * (8 * m 1) / l) (by rw [← k, fiL]; congr 1; push_cast; ring)
  have key : ∀ x a : ℤ, (j * (8 * x) / l : ℝ) = a → (l : ℤ) ∣ x := fun x a ha => by
    have p := Nat.prime_iff_prime_int.1 hl
    have : (l : ℤ) ∣ j * (2 ^ 3 * x) := ⟨a, by rw [div_eq_iff l0, mul_comm (a : ℝ)] at ha; exact_mod_cast ha⟩
    refine ((p.dvd_or_dvd ((p.dvd_or_dvd this).resolve_left (by exact_mod_cast hj))).resolve_left fun d => ?_)
    have : l ∣ 2 := by exact_mod_cast p.dvd_of_dvd_pow d
    rw [(Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 this] at ho
    exact absurd ho (by decide)
  exact Fin.forall_fin_two.2 ⟨key _ _ ha, key _ _ hb⟩
end IsSig

theorem sigma_fibre : SigmaFibreStatement := by
  intro F l hl ho mv
  have l0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  let ev : (Fin 1 → ℂ) → (F.raw l).Reg →+* ℂ := fun y => (Pi.evalRingHom _ y).comp (F.raw l).Reg.val.toRingHom
  let τ : (F.raw l).Reg := ⟨fun y => F.y y 0, Algebra.subset_adjoin (.inr (.inr ⟨0, rfl⟩))⟩
  let u : (F.raw l).Reg := ⟨_, Algebra.subset_adjoin (.inr (.inl rfl))⟩
  let β : (F.raw l).Reg := algebraMap (IntegersAwayFrom₂ BaseSubfield₂ (F.raw l).b) _ ⟨_, Subring.subset_closure (.inl rfl)⟩
  have hβ : ∀ y, ev y β = ((2 * l : ℕ) : ℂ)⁻¹ := fun y => rfl
  have sg : ∀ y ∈ F.T, IsSig (ev y τ) (F.s y) (F.P y) (F.η y) := F.sig
  have hd : ∀ y, MvPolynomial.aeval ((F.raw l).y y) (F.raw l).d = F.y y 0 * (1 - F.y y 0) := fun y => by
    have k : ∀ v : Fin 1 → ℂ, MvPolynomial.aeval v (.X 0 * (1 - .X 0) : MvPolynomial (Fin 1) (IntegersAwayFrom₂ BaseSubfield₂ (2 * l))) = v 0 * (1 - v 0) := by simp
    exact k _
  have d0 : ∀ y ∈ F.T, F.y y 0 * (1 - F.y y 0) ≠ 0 := fun y hy =>
    mul_ne_zero (F.sig y hy).ne.1 (sub_ne_zero.2 (F.sig y hy).ne.2.symm)
  refine ⟨⟨ho, mul_ne_zero two_ne_zero hl.ne_zero, dvd_rfl⟩, ⟨mv.dom.1, mv.dom.2, fun y hy => hd y ▸ d0 y hy⟩, mv.chart, mv.an,
    ⟨.X, 0, .C (F.raw l).d, Polynomial.monic_X, by simp, fun y _ => by rw [Polynomial.eval₂_X]; rfl⟩, fun y hy => ?_,
    ⟨![0, 1, 1, 1], ![0, 1, 0, 0], fun y hy => ⟨fun i => ?_, ?_⟩⟩, fun i => ?_, fun i j => ?_, fun k i j => ?_, fun k k' i => ?_,
    mv.conn, mv.heat, fun m hm => ?_⟩
  · have ht : F.y y 0 ∈ (F.raw l).fld y :=
      le_sup_right (a := BaseSubfield₂) (IntermediateField.subset_adjoin _ _ (.inr ⟨0, rfl⟩))
    refine (F.sig y hy).klein _ ht (fun i j => ?_) ((F.sig y hy).riemannTheta₂ _ ht) fun i => ?_
    · obtain ⟨c, hc⟩ := exists_sigma_addition_formula (⟨_, ht⟩ : (F.raw l).fld y) i j
      exact ⟨c, hc (algebraMap _ ℂ) (F.sig y hy)⟩
    · obtain ⟨c, hc⟩ := exists_sigma_pow_four_eq_sum_double (⟨_, ht⟩ : (F.raw l).fld y) ⟨_, inv_mem (mul_mem ht (sub_mem (one_mem _) ht))⟩ 2⁻¹ i
      exact ⟨c, hc (algebraMap _ ℂ) (F.sig y hy) (inv_mul_cancel₀ (d0 y hy)) (by rw [map_inv₀, map_ofNat]; norm_num)⟩
  · have h := F.sig y hy
    change Fin 4 at i
    fin_cases i
    exacts [h.s00, h.o1, h.o2, h.o3]
  · exact (Fin.sum_univ_four _).trans (by simp)
  · obtain ⟨c, hc⟩ := exists_sigma_pow_four_eq_sum_double τ u (l * β) i
    refine ⟨c, fun y hy z => hc (ev y) (sg y hy) ?_ ?_ (z 0)⟩
    · exact (congrArg (fun x => x⁻¹ * _) (hd y)).trans (inv_mul_cancel₀ (d0 y hy))
    · rw [map_mul, hβ, map_natCast]; push_cast; field_simp
  · obtain ⟨c, hc⟩ := exists_sigma_addition_formula τ i j
    exact ⟨c, fun y hy z w => hc (ev y) (sg y hy) (z 0) (w 0)⟩
  · obtain ⟨c, hc⟩ := exists_wronskian_eq_quadratic τ i j
    refine ⟨c, fun y hy z => Eq.trans ?_ (hc (ev y) (sg y hy) (z 0))⟩
    change pd k (fun z => F.s y i (z 0)) z * _ - _ * pd k (fun z => F.s y j (z 0)) z = _
    erw [partialDeriv_fin_one ((sg y hy).an i), partialDeriv_fin_one ((sg y hy).an j)]; rfl
  · obtain ⟨c, hc⟩ := exists_hessian_eq_quadratic τ i
    refine ⟨c, fun y hy z => Eq.trans ?_ (hc (ev y) (sg y hy) (z 0))⟩
    change _ * pd k (pd k' fun z => F.s y i (z 0)) z - pd k (fun z => F.s y i (z 0)) z * pd k' (fun z => F.s y i (z 0)) z = _
    erw [partialDeriv_fin_one ((sg y hy).an i) k', partialDeriv_fin_one ((sg y hy).an i).deriv, partialDeriv_fin_one ((sg y hy).an i) k]; rfl
  · classical
    set A := Algebra.adjoin (F.raw l).Reg {f | ∃ m i, f = (F.raw l).Y l m i}
    let res : A →+* (F.T → ℂ) := Pi.ringHom fun y => (Pi.evalRingHom _ y.1).comp A.val.toRingHom
    let w : ℕ → Fin 4 → res.range := fun j i => ⟨fun y => fiW (F.s y) (fiL (F.P y) l m) (fiL (F.η y) l m) j i,
      ⟨_, Algebra.subset_adjoin ⟨j • m, i, rfl⟩⟩, funext fun y => raw_Y_nsmul_eq F l m j i y⟩
    let τ' : res.range := ⟨fun y => F.y y 0, algebraMap _ _ τ, rfl⟩
    let e : F.T → res.range →+* ℂ := fun y => (Pi.evalRingHom _ y).comp res.range.subtype
    have ex : ∀ {a b : res.range}, (∀ y, e y a = e y b) → a = b := fun h => Subtype.ext (funext h)
    have ew : ∀ y j i, e y (w j i) = fiW (F.s y) (fiL (F.P y) l m) (fiL (F.η y) l m) j i := fun _ _ _ => rfl
    have et : ∀ y, e y τ' = F.y y 0 := fun _ => rfl
    obtain ⟨⟨_, g, rfl⟩, hg⟩ := torsion_coordinate_dvd τ' w l hl ho
      (fun j k i i' => ex fun y => by simpa only [fiT, sigmaMonomial, map_mul, map_add, map_sigmaCoefficientMatrix, ew, et] using (F.sig y y.2).W_add _ _ j k i i')
      (funext fun i => ex fun y => by
        have h := F.sig y y.2
        rw [ew]; fin_cases i <;> simp [fiW, h.s00, h.o1, h.o2, h.o3])
      (fun j => funext fun i => ex fun y => (F.sig y y.2).W_per hl.ne_zero m j i)
      (fun j => ex fun y => by simp only [map_sub, map_pow, ew, fiW, mul_pow, (F.sig y y.2).q1]; ring)
      (fun j => ex fun y => by simp only [map_sub, map_pow, map_mul, ew, et, fiW, mul_pow, (F.sig y y.2).q2]; ring)
      (fun j hj a b h => ex fun y => mul_left_cancel₀ ((F.sig y y.2).W_ne hl ho hm hj _) (by simpa only [map_mul, ew] using congrArg (e y) h))
    refine ⟨fun p : Fin 4 × Fin 4 => if p = (0, 1) then ((2 * β) • g : A).1 else 0, fun p => ?_, fun y hy => ?_⟩
    · dsimp only
      split_ifs
      exacts [Subtype.prop _, zero_mem _]
    · have k : (l : ℂ) = fiW (F.s y) (fiL (F.P y) l m) (fiL (F.η y) l m) 1 0 * g.1 y := congrArg (e ⟨y, hy⟩) hg
      have k' : (F.raw l).Y l m (0 : Fin 4) y = _ := (congrArg (fun m => (F.raw l).Y l m (0 : Fin 4) y) (one_smul ℕ m)).symm.trans (raw_Y_nsmul_eq F l m 1 (0 : Fin 4) y)
      refine (Finset.sum_eq_single ((0, 1) : Fin 4 × Fin 4) (fun b _ hb => mul_eq_zero_of_left (congrFun (if_neg hb) y) _)
        (fun h => absurd (Finset.mem_univ _) h)).trans ?_
      change ev y (2 * β) * g.1 y * ((F.raw l).Y l m (0 : Fin 4) y * F.s y 1 0 - _ * F.s y 0 0) = 1
      rw [k', map_mul, hβ, map_ofNat, (sg y hy).o1, (sg y hy).s00]
      push_cast; field_simp
      linear_combination -k

end MumfordTateTateForms.LG
