import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.ObstructionAnnihilation
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.Newton
noncomputable section
namespace ArtinAllFields.Gal.Framed
open ArtinSoluble Polynomial
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {O : Type} [CommRing O]

theorem finite_of_tors {M : Type} [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M] {a : ℕ}
    (h : ∀ x : M, p ^ a • x = 0) : Finite M := by
  obtain ⟨k, s, hs⟩ := Module.Finite.exists_fin (R := ℤ_[p]) (M := M)
  refine .of_surjective (fun c : Fin k → ZMod (p ^ a) => ∑ i, (c i).val • s i) fun x => ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hs.ge (Submodule.mem_top (x := x)))
  exact ⟨fun i => PadicInt.toZModPow a (c i), Finset.sum_congr rfl fun i _ => by rw [← pmul_eq h, pmul_eq_smul ⟨a, h⟩]⟩

abbrev red (s : O) : O →+* O ⧸ Ideal.span {s} := Ideal.Quotient.mk _

theorem red_eq_zero {s : O} {f : O[X]} : mapRingHom (red s) f = 0 ↔ Polynomial.C s ∣ f := by
  simp [C_dvd_iff_dvd_coeff, Polynomial.ext_iff, Ideal.Quotient.eq_zero_iff_dvd]

theorem red_C (s : O) (y : Mat n O) : (mapRingHom (red s)).mapMatrix (y.map Polynomial.C) = (y.map (red s)).map Polynomial.C := by
  ext1; simp

variable [IsDomain O] [IsDiscreteValuationRing O] {r : MatRep F.G (Fin (n + 1)) O} {S : F.Lev} (hr : r.IsRep O S.set)
include hr

theorem smooth_reduction_comp {s : O} (hs : s ≠ 0) : IsLocallyConstantOfLevel S.set ((red s).mapMatrix.toMonoidHom.comp r) := by
  obtain ⟨k, hk⟩ := exists_maximalIdeal_pow_eq_of_principal O inferInstance (Ideal.span {s}) (by simpa)
  refine smooth_of_trivial_on_inertiaOff _ ((MatRep.cont_iff.1 hr.cont k).mono fun g h => ?_) fun g hg => by rw [MonoidHom.comp_apply, hr.unr g hg, map_one]
  have : (red s).mapMatrix (r g - 1) = 0 := Matrix.ext fun i j => Ideal.Quotient.eq_zero_iff_mem.2 (hk ▸ h i j)
  rwa [map_sub, map_one, sub_eq_zero] at this

variable [CharZero O]

theorem exists_level [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {c : ℕ}
    (hs : ∀ y : Mat n O, (p : O) ^ c • y ∈ Submodule.span O (r '' {g | F.ε g = 1})) {𝒮 : Set F.Prime} (h𝒮 : IsFrobeniusDense 𝒮) (m : ℕ) :
    ∃ T, S ≤ T ∧ (∀ w ∈ T.primes \ S.primes, w ∈ 𝒮 ∧ Fresh w S) ∧
      Solv S T (fun g => (r g).map (red ((p : O) ^ m))) (p ^ (F.q + 3 * c)) := by
  have s0 : (p : O) ^ m ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have tors : ∀ x : O ⧸ Ideal.span {(p : O) ^ m}, p ^ m • x = 0 := fun x => by
    rw [nsmul_eq_mul, ← map_natCast (red _), Nat.cast_pow, Ideal.Quotient.mk_singleton_self, zero_mul]
  have := finite_of_tors tors
  refine exists_solv (smooth_reduction_comp hr s0) tors (b := red _ ((p : O) ^ c)) (fun y => ?_) ?_ h𝒮
  · obtain ⟨y, rfl⟩ : ∃ z, (red ((p : O) ^ m)).mapMatrix z = y := ⟨y.map Quotient.out, Matrix.ext fun _ _ => Quotient.out_eq _⟩
    rw [← red_smul]
    refine Submodule.span_induction (p := fun z _ => (red ((p : O) ^ m)).mapMatrix z ∈ _) ?_ ?_ ?_ ?_ (hs y)
    · rintro _ ⟨g, hg, rfl⟩; exact Submodule.subset_span ⟨g, hg, rfl⟩
    · rw [map_zero]; exact zero_mem _
    · intro _ _ _ _ a b; rw [map_add]; exact add_mem a b
    · intro _ _ _ a; rw [red_smul]; exact Submodule.smul_mem _ _ a
  · obtain ⟨k, -, hk⟩ := F.q_spec
    have : F.q * (p ^ c) ^ 3 ∣ p ^ (F.q + 3 * c) := by
      rw [pow_add _ F.q, pow_mul', hk]
      exact mul_dvd_mul_right (pow_dvd_pow _ (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le) _
    simpa using Nat.cast_dvd_cast (α := O ⧸ Ideal.span {(p : O) ^ m}) this

theorem exists_approx {T : F.Lev} (le : S ≤ T) (fresh : ∀ w ∈ T.primes \ S.primes, Fresh w S) {a e : ℕ} (he : a < e)
    (solv : Solv S T (fun g => (r g).map (red ((p : O) ^ (a + 1)))) (p ^ a)) {j₀ : F.Prime → Mat n O[X]}
    (hj : ∀ v ∈ S.primes, IsUnit (j₀ v) ∧ ∀ g ∈ Dec v, ∀ i l,
      (p : O[X]) ^ (e + a) * X ∣ ((r g).map Polynomial.C * j₀ v - j₀ v * (r g).map Polynomial.C) i l) (m : ℕ) :
    ∃ x j η, Approx S T (fun g => (r g).map Polynomial.C) j₀ ((p : O[X]) ^ e * X) ((p : O[X]) ^ (e + a + m) * X) x j η := by
  let r' : F.G →* Mat n O[X] := (Polynomial.C : O →+* O[X]).mapMatrix.toMonoidHom.comp r
  induction m with
  | zero =>
    refine ⟨fun g => (r g).map Polynomial.C, fun v => j₀ v, 0, (IsLocallyConstantOfLevel.const 0).congr fun _ => sub_self _, fun g h => ⟨0, by simp⟩,
      fun v g hg => dividesMatrix_iff.2 ((hj v v.2).2 g hg), fun w => ⟨0, ?_⟩, fun _ => ⟨0, by simp⟩, fun _ => ⟨0, by simp⟩, by simp⟩
    simp [hr.unr _ ⟨_, mt S.mem_primes.2 (fresh _ w.2).notMem, tau_mem_I (fresh _ w.2).deep⟩]
  | succ m ih =>
    obtain ⟨x, j, η, H⟩ := ih
    have ker : ∀ k f, mapRingHom (red ((p : O) ^ k)) f = 0 ↔ (p : O[X]) ^ k ∣ f := fun (k : ℕ) f => by
      rw [red_eq_zero, map_pow, map_natCast]
    rw [show (p : O[X]) ^ (e + a + m) * X = ((p ^ a : ℕ) : O[X]) * ((p : O[X]) ^ (e + m) * X) by push_cast; ring] at H
    rw [show (p : O[X]) ^ (e + a + (m + 1)) * X = (p : O[X]) ^ (a + 1) * ((p : O[X]) ^ (e + m) * X) by ring]
    refine Approx.step (r := r') (φ := mapRingHom (red ((p : O) ^ (a + 1)))) H (map_surjective _ Ideal.Quotient.mk_surjective)
      (fun f => (ker _ f).1) ((ker _ _).2 ((pow_dvd_pow _ he).mul_right _)) (mul_dvd_mul_right (pow_dvd_pow _ le_self_add) _)
      (mapRingHom (red ((p : O) ^ (e + a + m + (a + 1)))))
      ((((smooth_reduction_comp hr (pow_ne_zero _ (NeZero.ne _))).mono le).comp (·.map Polynomial.C)).congr fun g => red_C _ _) (fun f h => ?_)
      (fun v hv => (hj v hv).1) (fun w hw => tau_comm (fresh w hw).deep) ?_
    · obtain ⟨g, hg⟩ := (ker _ _).1 h
      have := (ker (a + 1) (X * f)).2 ⟨g, mul_left_cancel₀ (pow_ne_zero (e + a + m) (NeZero.ne (p : O[X])))
        (by push_cast at hg; linear_combination hg)⟩
      rwa [map_mul, coe_mapRingHom, map_X, monic_X.mul_right_eq_zero_iff] at this
    · exact (congrArg (Solv S T · _) (funext fun g => red_C _ (r g))).mpr solv.poly

end ArtinAllFields.Gal.Framed
