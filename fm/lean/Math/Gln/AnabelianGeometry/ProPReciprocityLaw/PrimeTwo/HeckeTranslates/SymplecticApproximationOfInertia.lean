import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.PoincareRecurrence.CubicThetaContraction
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Profinite
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Inertia
import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Theta

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Hecke
open Filter Matrix ProP.Family ProP.Family.Varieties ProP.Family.Varieties.Profinite Motives.Adelic
open ProP.Count (Mat IsInertial)
open ProP.Reduction.Fock (toReal)
open Forms.Siegel.Galois (Congr Scales ofInt ofInt_mul congr_ofInt toPadic cyclotomic residue)
open AbelianUniformBounds (ProfiniteIntegerRing)

variable {g M N : ℕ} {Ω Ω' : Mat g ℂ} {ι : ℂ ≃+* ℂ_[2]} {τ : ℂ ≃+* ℂ} {u : Mat (g + g) ProfiniteIntegerRing}

namespace Markings

theorem congr_mul {n R : Type} [CommRing R] {A B : Matrix n n R} (h : M.Coprime N) (hM : Congr M A B)
    (hN : Congr N A B) : Congr (M * N) A B := fun i j => by
  simpa using (h.cast (R := R)).mul_dvd (hM i j) (hN i j)

theorem exists_eq_of_congr {A B : Mat g ℤ} (h : Congr N A B) : ∃ K, A = B + N • K := by
  choose K hK using h
  exact ⟨of K, Matrix.ext fun i j => eq_add_of_sub_eq' (hK i j)⟩

theorem toPadic_cyclotomic_eq_one (hτ : IsInertial ι τ) {l : ℕ} [Fact l.Prime] (hl : Odd l) :
    toPadic l (cyclotomic τ) = 1 := by
  refine PadicInt.ext_of_toZModPow.1 fun a => ?_
  have h0 := (hl.pow (n := a)).pos.ne'
  have hζ := isPrimitiveRoot_e h0
  have := (map_eq_pow h0 ((PadicInt.toZModPow a).comp (toPadic l)) τ hζ.1).symm.trans
    ((inertial_apply_of_pow_eq_one hτ hl.pow.not_two_dvd_nat hζ.1).trans (pow_one _).symm)
  rw [(hζ.isOfFinOrder h0).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at this
  simpa using this

open Forms.Siegel Approximation in
theorem exists_congr {n : Type} [Fintype n] [DecidableEq n] {u : Matrix (n ⊕ n) (n ⊕ n) ProfiniteIntegerRing}
    (hu : ∀ (l : ℕ) [Fact l.Prime], Odd l → Scales 1 (u.map (toPadic l))) (hN : Odd N) (hM : N.Coprime M) :
    ∃ γ, Scales 1 γ ∧ Congr N u (ofInt ProfiniteIntegerRing γ) ∧ Congr M 1 (ofInt ProfiniteIntegerRing γ) := by
  induction N using Nat.recOnPosPrimePosCoprime generalizing M with
  | zero => simp at hN
  | one => exact ⟨1, by simp [Scales], by simp [Congr], by simp [Congr.refl]⟩
  | coprime a b _ _ hab iha ihb =>
    obtain ⟨γ, s, h, k⟩ := iha (Nat.Odd.of_mul_left hN) (hab.mul_right hM.coprime_mul_right)
    obtain ⟨γ', s', h', k'⟩ := ihb (Nat.Odd.of_mul_right hN) (hab.symm.mul_right hM.coprime_mul_left)
    refine ⟨γ * γ', by simpa using s.mul s', congr_mul hab ?_ ?_, ?_⟩ <;> rw [ofInt_mul]
    · simpa using h.mul (k'.of_dvd (dvd_mul_right ..))
    · simpa using (k.of_dvd (dvd_mul_right ..)).mul h'
    · simpa using (k.of_dvd (dvd_mul_left ..)).mul (k'.of_dvd (dvd_mul_left ..))
  | prime_pow l a hl ha =>
    have := Fact.mk hl
    let Γ : Submonoid (Matrix (n ⊕ n) (n ⊕ n) ℤ) :=
      { carrier := {γ | Congr M 1 γ}
        one_mem' := Congr.refl _
        mul_mem' h k := by simpa using Congr.mul h k }
    have dense := mem_closure_of_transvection_mem (Γ := isometries n ℤ ⊓ Γ) (d := M) (u := u.map (toPadic l))
      (by simpa [PadicInt.isUnit_iff] using (Nat.coprime_pow_left_iff ha ..).1 hM)
      (fun c v => ⟨transvection_mem _ v, fun i j => by
        simp only [Approximation.transvection, Matrix.add_apply, Matrix.smul_apply]
        simp [mul_assoc]⟩)
      fun y z => by simpa using hu l ((Nat.odd_pow_iff ha.ne').1 hN) y z
    obtain ⟨_, ⟨X, hX⟩, γ, hγ, rfl⟩ := mem_closure_iff_nhds.1 dense _
      (Approximation.eventually_congr (c := l ^ a) (by simp [hl.ne_zero]) _)
    refine ⟨γ, fun y z => by simpa using hγ.1 y z, Congr.symm fun i j =>
      ConjugateTorus.dvd_of_dvd_toPadic ⟨X i j, ?_⟩, by simpa using congr_ofInt.2 hγ.2⟩
    simpa [sub_eq_iff_eq_add'] using congrFun₂ hX i j

theorem theta_add (hN : N ≠ 0) (m k : Fin (g + g) → ℤ) :
    theta Ω (fun i => (m i + (2 * N ^ 2 : ℕ) * k i : ℤ) / N) = theta Ω fun i => m i / N := by
  have := ProP.Reduction.theta_add_intCast Ω (fun i => m i / N) fun i => 2 * N * k i
  rw [Complex.exp_eq_one_iff.2 ⟨m ⬝ᵥ riemannForm ℤ g *ᵥ k -
    ∑ i, 2 * N ^ 2 * k (Fin.castAdd g i) * k (Fin.natAdd g i), ?_⟩, one_mul] at this
  · exact Eq.trans (congrArg _ (by ext; simp [field])) this
  rw [← Motives.Subvarieties.riemannForm_map ℝ]
  simp only [dotProduct, mulVec, map_apply, Function.comp_apply]
  push_cast
  simp only [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  exact congrArg₂ _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by field_simp)
    (Finset.sum_congr rfl fun _ _ => by ring)

theorem map_theta (h' : IsPeriodMatrix Ω') (hu : IsMatrix τ Ω Ω' u) {c : ℂ} (hc : τ ∘ null Ω = c • null Ω')
    (hN : N ≠ 0) {γ} (hγ : Congr (2 * N ^ 2) u (ofInt ProfiniteIntegerRing γ)) (m : Fin (g + g) → ℤ) :
    τ (theta Ω fun i => m i / N) = c * theta Ω' fun i => (γ *ᵥ m) i / N := by
  obtain ⟨U, hU, κ, H⟩ := hu.level (2 * N ^ 2) (by positivity)
  obtain rfl : c = κ := smul_left_injective ℂ (null_ne_zero h') <| hc.symm.trans <| by
    simpa [null, ← Pi.zero_def] using H 0
  obtain ⟨k, hk⟩ := (congr_ofInt.1 (hU.symm.trans hγ)).mulVec m
  have e (m : Fin (g + g) → ℤ) i : (((2 * N) • m) i : ℝ) / (2 * N ^ 2 : ℕ) = m i / N := by simp [field]
  have := congrFun (H ((2 * N) • m)) 0
  simp only [mulVec_smul, e, hk] at this
  simpa only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, coord_apply_zero, theta_add hN] using this

theorem exists_symplectic_sequence_tendsto_inertia (hτ : IsInertial ι τ) (hu : IsMatrix τ Ω Ω' u) : ∃ γ : ℕ → Mat (g + g) ℤ,
    (∀ j, IsOddSymplectic (γ j) 1) ∧ (∀ k, ∀ᶠ j in atTop, Congr (2 ^ k) 1 (ofInt ProfiniteIntegerRing (γ j))) ∧
      ∀ N, Odd N → ∀ᶠ j in atTop, Congr N u (ofInt ProfiniteIntegerRing (γ j)) := by
  have odd j : Odd (∏ i ∈ Finset.range j, (2 * i + 1)) :=
    Finset.prod_induction _ _ (fun _ _ => Odd.mul) odd_one (by simp)
  choose γ s h k using fun j => exists_congr (u := ofForms.symm u)
    (fun l _ hl => toPadic_cyclotomic_eq_one hτ hl ▸ hu.forms.scales.map (toPadic l)) (odd j)
    ((odd j).coprime_two_right.pow_right (j + 5))
  replace k j := congr_ofForms (k j)
  simp only [map_one] at k
  refine ⟨fun j => ofForms (γ j), fun j => ⟨odd_one, by simpa using scales_iff_riemannForm.1 (s j),
    exists_eq_of_congr (congr_ofInt.1 ?_)⟩, fun a => ?_, ?_⟩
  · simpa using (k j).symm.of_dvd (pow_dvd_pow 2 le_add_self)
  · exact (eventually_ge_atTop a).mono fun j hj => (k j).of_dvd (pow_dvd_pow _ (by omega))
  rintro _ ⟨a, rfl⟩
  filter_upwards [eventually_gt_atTop a] with j hj
  simpa using (congr_ofForms (h j)).of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hj))

end Markings

variable (ι) in
open Markings in
theorem markingsExist : MarkingsExist ι := by
  intro g Ω Ω' τ h h' hτ conj
  obtain ⟨u, hu⟩ := exists_isMatrix h h' conj
  obtain ⟨c, hc⟩ := conj.2
  obtain ⟨γ, hγ, two, odd⟩ := exists_symplectic_sequence_tendsto_inertia hτ hu
  refine ⟨γ, c, hγ, fun N h0 => ?_, fun l hl t hl2 ht a => ?_, fun x hx => ?_⟩
  · obtain ⟨k, N, hN, rfl⟩ := Nat.exists_eq_two_pow_mul_odd h0
    obtain ⟨j₀, H⟩ := ((two k).and (odd N hN)).exists_forall_of_atTop
    exact ⟨j₀, fun j hj => exists_eq_of_congr <| congr_ofInt.1 <| congr_mul (hN.coprime_two_left.pow_left k)
      ((H j hj).1.symm.trans (H j₀ le_rfl).1) ((H j hj).2.symm.trans (H j₀ le_rfl).2)⟩
  · obtain rfl := isTateMatrix_unique hl2 h h' ht (hu.isTateMatrix l)
    filter_upwards [odd (l ^ a) (hl.out.odd_of_ne_two hl2).pow] with j hj
    ext i k
    have := hj.map ((PadicInt.toZModPow a).comp (toPadic l)) i k
    rw [ZMod.natCast_self] at this
    simpa [sub_eq_zero] using this
  obtain ⟨N, hN, hx⟩ := ThetaPoincareRecurrence₂.exists_mem_division (x := x) hx
  obtain ⟨m, rfl⟩ := ThetaPoincareRecurrence₂.mem_division.1 hx
  have four : Congr 4 u 1 := fun i j => (Forms.Siegel.Galois.dvd_sub_iff 4).2 <|
    (congrFun₂ (hu.map_four conj (residue 4)) i j).trans (congrFun₂ (map_one (residue 4).mapMatrix) i j).symm
  filter_upwards [two 1, odd (N ^ 2) hN.pow] with j h₂ hj
  convert map_theta h' hu hc hN.pos.ne'
    (congr_mul hN.pow.coprime_two_left ((four.of_dvd (by decide)).trans h₂) hj) m <;>
    simp [toReal, mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

end MainClauses.AnabelianReciprocity.ProP.Two.Hecke
