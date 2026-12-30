import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.InductionStep
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Solvable
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinAllFields.EF.MC.FlagPathCongruence
open ArtinSoluble Gal Gal.Framed Filter IsLocalRing ArtinSoluble.CA Polynomial
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {R B : Type} [CommRing R] [CommRing B]

theorem red_iff {s a b : B} : red s a = red s b ↔ s ∣ a - b := Ideal.Quotient.eq.trans Ideal.mem_span_singleton
theorem dvdMatrix_sub_iff_reduction_eq {s : B} {x y : Mat n B} : DividesMatrix s (x - y) ↔ (red s).mapMatrix x = (red s).mapMatrix y :=
  dividesMatrix_iff.trans ((forall₂_congr fun _ _ => red_iff.symm).trans Matrix.ext_iff)
theorem dvdMatrix_map {s : R} {y : Mat n R} (h : DividesMatrix s y) (f : R →+* B) : DividesMatrix (f s) (f.mapMatrix y) := h.elim fun _ e => ⟨_, e ▸ red_smul f _ _⟩

abbrev ser : R[X] →+* PowerSeries R := coeToPowerSeries.ringHom
abbrev val : R[X] →+* R := evalRingHom (-1)
theorem val_C (y : Mat n R) : val.mapMatrix (C.mapMatrix y) = y := by ext; simp
variable (p) in
def HasVal (f : PowerSeries R) (a : R) : Prop := ∀ m : ℕ, ∃ q, val q = a ∧ (p : PowerSeries R) ^ m ∣ f - ser q

variable [IsCNL R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
scoped instance completeNoetherianLocal_powerSeries : IsCNL (PowerSeries R) := { isAdicComplete := isAdicComplete_mvPowerSeries Unit }
variable (p R) in
theorem rad_p : (Ideal.span {(p : R)}).radical = maximalIdeal R := by
  simpa [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span] using radical_map_maximalIdeal (f := algebraMap ℤ_[p] R) (IsIntegral.of_finite _)
theorem p_mem : (p : R) ∈ maximalIdeal R := (rad_p p R).le (Ideal.le_radical (Ideal.mem_span_singleton_self _))
theorem p_mem_series : (p : PowerSeries R) ∈ maximalIdeal _ := fun u => p_mem (p := p) (R := R) (by simpa using u.map PowerSeries.constantCoeff)
theorem nil_max (f : R →+* B) {a : ℕ} (h : (p : B) ^ a = 0) : ∃ k : ℕ, (maximalIdeal R).map f ^ k = ⊥ := by
  obtain ⟨k, l⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (rad_p p R).ge (IsNoetherian.noetherian _)
  refine ⟨k * a, ?_⟩
  rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, pow_mul]
  exact (Ideal.pow_right_mono l a).trans (by simpa [Ideal.span_singleton_pow])
theorem red_p (a : ℕ) : (p : B ⧸ Ideal.span {(p : B) ^ a}) ^ a = 0 := by
  rw [← map_natCast (red _), ← map_pow, Ideal.Quotient.mk_singleton_self]

theorem newton (flat : (p : R) ∈ nonZeroDivisors R) {S : F.Lev} (r : F.G →* Mat n R) (unr : ∀ g ∈ inertiaOff F.G S.set, r g = 1)
    (sr : ∀ k : ℕ, IsLocallyConstantOfLevel S.set fun g => (red ((p : R[X]) ^ k)).mapMatrix (C.mapMatrix (r g))) {Y : Set (Mat n R)} {c e a : ℕ}
    (ha : a = 2 * (F.q + 3 * c) + 1) (he : a < e) (sp : ∀ y, (p : R) ^ c • y ∈ Submodule.span R Y) (x₀ : F.G → Mat n R[X]) (j₀ : S.primes → Mat n R[X])
    (sm : IsLocallyConstantOfLevel S.set fun g => x₀ g - C.mapMatrix (r g)) (vx : ∀ g, val.mapMatrix (x₀ g) = r g) (vj : ∀ v, val.mapMatrix (j₀ v) = 1)
    (mul : ∀ g h, DividesMatrix ((p : R[X]) ^ (e + a)) (x₀ g * x₀ h - x₀ (g * h)))
    (fr : ∀ v : S.primes, ∀ g ∈ Dec v.1, DividesMatrix ((p : R[X]) ^ (e + a)) (x₀ g * j₀ v - j₀ v * C.mapMatrix (r g)))
    (im : ∀ y ∈ Y, ∃ g, F.ε g = 1 ∧ DividesMatrix ((p : R[X]) ^ (e + a)) (x₀ g - C.mapMatrix y))
    (mx : ∀ g i k, x₀ g i k - C (r g i k) ∈ (maximalIdeal R).map C) (uj : ∀ v, IsUnit ((red ((p : R[X]) ^ (e + a))).mapMatrix (j₀ v))) :
    ∃ (T : F.Lev) (x : F.G → Mat n (PowerSeries R)), (∀ g h, x (g * h) = x g * x h) ∧ (∀ m : ℕ, IsLocallyConstantOfLevel T.set fun g => (red ((p : PowerSeries R) ^ m)).mapMatrix (x g)) ∧
      (∀ g, DividesMatrix ((p : PowerSeries R) ^ e) (x g - ser.mapMatrix (x₀ g))) ∧ (∀ g i, HasVal p ((x g - 1).charpoly.coeff i) ((r g - 1).charpoly.coeff i)) ∧
      (∀ v : S.primes, ∃ j, DividesMatrix ((p : PowerSeries R) ^ e) (j - ser.mapMatrix (j₀ v)) ∧ ∀ g ∈ Dec v.1, x g * j = j * ser.mapMatrix (C.mapMatrix (r g))) ∧
      ∀ w ∈ T.primes \ S.primes, Deep w ∧ ∃ η : Fin (n + 1) → PowerSeries R, x (tau w) - 1 = ∑ i, η i • (x (frob w) - 1) ^ i.1 ∧
        ∀ i, (p : PowerSeries R) ^ e ∣ η i ∧ HasVal p (η i) 0 := by
  obtain ⟨B, _, φ, surj, ker⟩ : ∃ (B : Type) (_ : CommRing B) (φ : R[X] →+* B), Function.Surjective φ ∧ ∀ f, φ f = 0 ↔ (p : R[X]) ^ (a + 1) ∣ f :=
    ⟨_, _, red _, Ideal.Quotient.mk_surjective, Ideal.Quotient.eq_zero_iff_dvd _⟩
  let _ := (φ.comp C).toAlgebra
  have tors : (p : B) ^ e = 0 := by simpa using (ker _).2 (pow_dvd_pow _ he)
  have z : φ ((p : R[X]) ^ (e + a)) = 0 := by simp [pow_add, tors]
  let ψ := Ideal.Quotient.lift (Ideal.span {(p : R[X]) ^ (e + a)}) φ fun _ h => (Ideal.span_singleton_le_iff_mem (RingHom.ker φ)).2 z h
  have nil (g i k) : IsNilpotent (φ (x₀ g i k - C (r g i k))) := (nil_max (φ.comp C) tors).imp fun _ h =>
    h.le (Ideal.pow_mem_pow (Ideal.map_map C φ ▸ Ideal.mem_map_of_mem φ (mx g i k)) _)
  have ρm (g h) : φ.mapMatrix (x₀ (g * h)) = φ.mapMatrix (x₀ g) * φ.mapMatrix (x₀ h) := by rw [← (mul g h).red z, map_mul]
  have u1 : IsUnit (φ.mapMatrix (x₀ 1)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have : (Ideal.Quotient.mk (nilradical B)).mapMatrix (φ.mapMatrix (x₀ 1 - C.mapMatrix (r 1))) = 0 := Matrix.ext fun i k => Ideal.Quotient.eq_zero_iff_mem.2 (nil 1 i k)
    simp only [map_sub, map_one, sub_eq_zero] at this
    have : (φ.mapMatrix (x₀ 1)).det - 1 ∈ nilradical B := Ideal.Quotient.eq.1 (by rw [RingHom.map_det, this]; simp)
    simpa using IsNilpotent.isUnit_add_one this
  let ρ : F.G →* Mat n B := ⟨⟨fun g => φ.mapMatrix (x₀ g), u1.mul_left_cancel (by rw [← ρm, mul_one, mul_one])⟩, ρm⟩
  obtain ⟨T, le, fresh, solv⟩ := solv_ring (R := R) (S := S) (ρ := ρ) (c := c) tors
    ((sm.comp₂ (sr (e + a)) fun x y => φ.mapMatrix x + ψ.mapMatrix y).congr fun g => by rw [map_sub]; exact (sub_add_cancel _ _).symm)
    (fun g i k => by simpa [ρ, RingHom.algebraMap_toAlgebra] using (integral_of_nil (nil g i k)).add (isIntegral_algebraMap (x := r g i k))) fun i k => by
      have := Submodule.apply_mem_span_image_of_mem_span (Algebra.ofId R B).mapMatrix.toLinearMap (sp (.single i k 1))
      rw [Matrix.smul_single, AlgHom.toLinearMap_apply, AlgHom.mapMatrix_apply, Matrix.map_single, smul_eq_mul, mul_one, map_pow, map_natCast] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨y, m, rfl⟩
      exact (im y m).imp fun g h => ⟨h.1, h.2.red z⟩
  obtain ⟨s, hs, cancel⟩ : ∃ s : R[X], (∀ f, s ∣ f ↔ val f = 0) ∧ ∀ (k : ℕ) f, (p : R[X]) ^ k ∣ s * f → (p : R[X]) ^ k ∣ f :=
    ⟨X - C (-1), fun _ => dvd_iff_isRoot, fun k f h => by
      rw [← map_natCast C, ← map_pow, ← red_eq_zero] at h ⊢
      rwa [map_mul, coe_mapRingHom, ((monic_X_sub_C _).map _).mul_right_eq_zero_iff] at h⟩
  have both {y : Mat n R[X]} (h : DividesMatrix ((p : R[X]) ^ (e + a)) y) (v : val.mapMatrix y = 0) : DividesMatrix ((p ^ a : ℕ) * ((p : R[X]) ^ 0 * ((p : R[X]) ^ e * s))) y :=
    dividesMatrix_iff.2 fun i k => by
      obtain ⟨f, hf⟩ := (hs (y i k)).2 (congrFun₂ v i k)
      obtain ⟨f, rfl⟩ := cancel _ _ (hf ▸ dividesMatrix_iff.1 h i k)
      exact ⟨f, by rw [hf]; push_cast; ring⟩
  have := isAdicComplete_of_le (M := PowerSeries R) ((Ideal.span_singleton_le_iff_mem _).2 (p_mem_series (p := p) (R := R))) (Submodule.fg_span_singleton _)
  let r' : F.G →* Mat n R[X] := (C : R →+* R[X]).mapMatrix.toMonoidHom.comp r
  obtain ⟨x, j, η, H⟩ := exists_limit (p := p) (s := (p : R[X]) ^ e * s) ser (fun m x j η => App S T r' φ ρ ((p ^ a : ℕ) * ((p : R[X]) ^ m * ((p : R[X]) ^ e * s))) x j η ∧
    (∀ g, DividesMatrix ((p : R[X]) ^ e * s) (x g - x₀ g)) ∧ (∀ v, DividesMatrix ((p : R[X]) ^ e * s) (j v - j₀ v)) ∧ ∀ w i, (p : R[X]) ^ e * s ∣ η w i) (by
      refine ⟨x₀, j₀, 0, ⟨sm.mono le, fun g h => both (mul g h) (by simp only [map_sub, map_mul, vx, sub_self]),
        fun v g h => both (fr v g h) (by simp only [map_sub, map_mul, vx, vj, show val.mapMatrix (r' g) = r g from val_C _, mul_one, one_mul, sub_self]), fun w => ?_, fun _ => rfl,
        fun v => (uj v).map ψ.mapMatrix, by simp⟩, fun _ => ⟨0, by simp⟩, fun _ => ⟨0, by simp⟩, by simp⟩
      have m : tau w.1 ∈ inertiaOff F.G S.set := ⟨_, mt S.mem_primes.2 (fresh _ w.2).notMem, tau_mem_I (fresh _ w.2).deep⟩
      have : x₀ (tau w.1) = x₀ 1 := by simpa only [one_mul, unr _ m, map_one, sub_left_inj] using sm.unr m 1
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero, this]
      refine both (.idem (dividesMatrix_iff.2 fun i k => (dvd_pow_self _ a.succ_ne_zero).trans ((ker _).1 ?_)) (by simpa using mul 1 1)) (by simp only [map_sub, map_one, vx, sub_self])
      exact congrFun₂ (show φ.mapMatrix (x₀ 1 - 1) = 0 by rw [map_sub, map_one, sub_eq_zero]; exact ρ.map_one) i k) (by
      rintro m x j η ⟨H, nx, nj, nη⟩
      obtain ⟨x', j', η', H'⟩ := H.step surj (fun f => (ker f).1) (by simp [tors]) _ ((sr (a + m + e + (a + 1))).mono le) (fun f h => by
        obtain ⟨g, hg⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 h
        have : (p : R[X]) ∈ nonZeroDivisors _ := Polynomial.mem_nonzeroDivisors_of_coeff_mem 0 (by simpa using flat)
        exact (ker f).2 (cancel _ _ ⟨g, (mul_cancel_left_mem_nonZeroDivisors (pow_mem this (a + m + e))).1 (by push_cast at hg; linear_combination hg)⟩))
        (fun w hw => tau_comm (fresh w hw).deep) (ha ▸ solv)
      have near {y y'} (z : Mat n R[X]) (h : DividesMatrix ((p : R[X]) ^ e * s) (y - y')) : DividesMatrix ((p : R[X]) ^ e * s) (y - ((p : R[X]) ^ m * ((p : R[X]) ^ e * s)) • z - y') :=
        h.elim fun a h => ⟨a - (p : R[X]) ^ m • z, by linear_combination (norm := module) h⟩
      exact ⟨x', j', η', by convert H' using 1; push_cast; ring, fun g => near _ (nx g), fun g => near _ (nj g), fun w i => (nη w i).add ((dvd_mul_left _ _).mul_right _)⟩)
  choose x' j' η' H ex ej eη using H
  simp only [dvdMatrix_sub_iff_reduction_eq] at ex ej
  have ext {x y : Mat n (PowerSeries R)} (h : ∀ m : ℕ, (red ((p : PowerSeries R) ^ m)).mapMatrix x = (red _).mapMatrix y) : x = y :=
    Matrix.ext fun i k => sub_eq_zero.1 (eq_zero_of_mem_pow (.span {(p : PowerSeries R)}) fun m => by
      rw [Ideal.span_singleton_pow]; exact Ideal.Quotient.eq.1 (congrFun₂ (h m) i k))
  have cg {m : ℕ} {u} {x y : Mat n R[X]} (h : DividesMatrix ((p : R[X]) ^ m * u) (x - y)) :
      (red ((p : PowerSeries R) ^ m)).mapMatrix (ser.mapMatrix x) = (red _).mapMatrix (ser.mapMatrix y) :=
    dvdMatrix_sub_iff_reduction_eq.1 (by simpa only [map_pow, map_natCast, map_sub] using dvdMatrix_map (h.of_dvd (dvd_mul_right _ _)) ser)
  have v0 : val ((p : R[X]) ^ e * s) = 0 := (hs _).1 (dvd_mul_left _ _)
  refine ⟨T, x, fun g h => ext fun m => ?_, fun m => ?_, fun g => dvdMatrix_sub_iff_reduction_eq.2 ((ex e g).trans (cg ((H e).2.1 g))), fun g i m => ⟨(x' m g - 1).charpoly.coeff i, ?_⟩,
    fun v => ⟨j v, dvdMatrix_sub_iff_reduction_eq.2 ((ej e v).trans (cg ((H e).2.2.1 v))), fun g hg => ext fun m => ?_⟩, fun w hw => ⟨(fresh w hw).deep, η ⟨w, hw⟩, ext fun m => ?_, fun i =>
      ⟨?_, fun m => ⟨_, (hs _).1 (dvd_of_mul_left_dvd ((H m).2.2.2 _ i)), eη m _ i⟩⟩⟩⟩
  · simpa only [map_mul, ex] using (cg (((H m).1.mul g h).of_dvd (dvd_mul_left _ _))).symm
  · refine ((H m).1.sm.comp₂ ((sr m).mono le) fun x y => (red _).mapMatrix x + y).imp fun _ h u hu g => ?_
    simp only [ex]
    refine cg (u := 1) ?_
    rw [mul_one, dvdMatrix_sub_iff_reduction_eq]
    simpa only [show ∀ g, r' g = C.mapMatrix (r g) from fun _ => rfl, map_sub, sub_add_cancel] using h u hu g
  · simp only [← red_iff, ← coeff_map, ← Matrix.charpoly_map, ← RingHom.mapMatrix_apply, map_sub, map_one, ex, ((H m).2.1 g).red v0, vx, and_self]
  · simpa only [map_mul, ex, ej, show r' g = C.mapMatrix (r g) from rfl] using cg (((H m).1.frame v g hg).of_dvd (dvd_mul_left _ _))
  · simpa only [map_sub, map_one, map_sum, red_smul, map_pow, ex, red_iff.2 (eη m _ _)] using cg (((H m).1.chart ⟨w, hw⟩).of_dvd (dvd_mul_left _ _))
  · exact (dvd_sub_left (by simpa only [map_pow, map_natCast] using _root_.map_dvd ser (dvd_of_mul_right_dvd ((H e).2.2.2 ⟨w, hw⟩ i)))).1 (eη e _ i)

end ArtinAllFields.EF.MC.FlagPathCongruence
