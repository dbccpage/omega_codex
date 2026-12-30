import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.SaturationSplitting

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R r n : ℕ}

theorem matrix_ext_of_mulVec {S : Type} [CommRing S] {a b : ℕ} {M N : Matrix (Fin a) (Fin b) S} (h : ∀ v, M *ᵥ v = N *ᵥ v) :
    M = N := by
  ext i j
  simpa using congrFun (h (Pi.single j 1)) i

structure r1_Q (N : Submodule (PowerSeries CC) (Fin R → PowerSeries CC))
    (A : Matrix (Fin r) (Fin R) (PowerSeries CC)) (B : Matrix (Fin R) (Fin r) (PowerSeries CC)) : Prop where
  one : A * B = 1
  ker : ∀ v, A *ᵥ v = 0 ↔ v ∈ N

def quotientThetaMatrix (A : Matrix (Fin r) (Fin R) (PowerSeries CC)) (B : Matrix (Fin R) (Fin r) (PowerSeries CC))
    (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) : Matrix (Fin r) (Fin r) (PowerSeries CC) :=
  A * (B.map (fun f => X * derivative (R := CC) f) + T * B)

variable {N : Submodule (PowerSeries CC) (Fin R → PowerSeries CC)}
  {A : Matrix (Fin r) (Fin R) (PowerSeries CC)} {B : Matrix (Fin R) (Fin r) (PowerSeries CC)}
  {T : Matrix (Fin R) (Fin R) (PowerSeries CC)}

theorem r1_Q.ab (H : r1_Q N A B) (u : Fin r → PowerSeries CC) : A *ᵥ (B *ᵥ u) = u := by
  rw [mulVec_mulVec, H.one, one_mulVec]

theorem r1_Q.sub (H : r1_Q N A B) (v : Fin R → PowerSeries CC) : v - B *ᵥ (A *ᵥ v) ∈ N :=
  (H.ker _).1 (by rw [mulVec_sub, H.ab, sub_self])

theorem r1_Q.congr (H : r1_Q N A B) {v v' : Fin R → PowerSeries CC} (h : v - v' ∈ N) : A *ᵥ v = A *ᵥ v' := by
  rw [← sub_eq_zero, ← mulVec_sub, H.ker]; exact h

theorem r1_Q.bar (H : r1_Q N A B) {Y : Matrix (Fin R) (Fin R) (PowerSeries CC)} (hY : ∀ v ∈ N, Y *ᵥ v ∈ N)
    (v : Fin R → PowerSeries CC) : (A * Y * B) *ᵥ (A *ᵥ v) = A *ᵥ (Y *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  exact (H.congr (by rw [← mulVec_sub]; exact hY _ (H.sub v))).symm

theorem r1_Q.mul (H : r1_Q N A B) {Y : Matrix (Fin R) (Fin R) (PowerSeries CC)} (hY : ∀ v ∈ N, Y *ᵥ v ∈ N)
    (Z : Matrix (Fin R) (Fin R) (PowerSeries CC)) : A * Y * B * (A * Z * B) = A * (Y * Z) * B :=
  matrix_ext_of_mulVec fun u => by
    rw [← mulVec_mulVec, ← mulVec_mulVec u (A * Z), ← mulVec_mulVec _ A Z, H.bar hY]
    simp only [← mulVec_mulVec]

theorem r1_Q.pow (H : r1_Q N A B) {Y : Matrix (Fin R) (Fin R) (PowerSeries CC)} (hY : ∀ v ∈ N, Y *ᵥ v ∈ N)
    (q : ℕ) : (A * Y * B) ^ q = A * Y ^ q * B := by
  induction q with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, H.one]
  | succ q ih => rw [pow_succ', ih, H.mul hY, ← pow_succ']

theorem r1_Q.dot (H : r1_Q N A B) {δ : Fin R → PowerSeries CC} (hδ : ∀ v ∈ N, δ ⬝ᵥ v = 0)
    (v : Fin R → PowerSeries CC) : (δ ᵥ* B) ⬝ᵥ (A *ᵥ v) = δ ⬝ᵥ v := by
  have h := hδ _ (H.sub v)
  rw [dotProduct_sub, sub_eq_zero] at h
  rw [← dotProduct_mulVec, h]

theorem r1_Q.mul_smul_sub_vecMulVec_mul (H : r1_Q N A B) (c : PowerSeries CC) (Y : Matrix (Fin R) (Fin R) (PowerSeries CC))
    (m δ : Fin R → PowerSeries CC) :
    A * (c • Y - vecMulVec m δ) * B = c • (A * Y * B) - vecMulVec (A *ᵥ m) (δ ᵥ* B) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul]

theorem r1_Th_sub (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (v w : Fin R → PowerSeries CC) :
    ThetaConnection T (v - w) = ThetaConnection T v - ThetaConnection T w := by
  rw [eq_sub_iff_add_eq, ← thetaOperator_add, sub_add_cancel]

theorem r1_Q.th (H : r1_Q N A B) (hT : ∀ v ∈ N, ThetaConnection T v ∈ N) (v : Fin R → PowerSeries CC) :
    ThetaConnection (quotientThetaMatrix A B T) (A *ᵥ v) = A *ᵥ ThetaConnection T v := by
  have h1 : ∀ u : Fin r → PowerSeries CC, ThetaConnection T (B *ᵥ u) = B *ᵥ (fun i => X * derivative (R := CC) (u i)) +
      (B.map (fun f => X * derivative (R := CC) f) + T * B) *ᵥ u := fun u => by
    funext i
    rw [add_mulVec, ← mulVec_mulVec]
    simp only [ThetaConnection, Pi.add_apply]
    rw [← add_assoc]
    congr 1
    simp only [mulVec, dotProduct, map_sum, Derivation.leibniz, map_apply, Finset.mul_sum, smul_eq_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 := hT _ (H.sub v)
  rw [r1_Th_sub] at h2
  rw [H.congr h2, h1, mulVec_add, H.ab, mulVec_mulVec]
  rfl

theorem r1_c0_mulVec {a b : ℕ} (Y : Matrix (Fin a) (Fin b) (PowerSeries CC)) (v : Fin b → PowerSeries CC) :
    (fun i => constantCoeff ((Y *ᵥ v) i)) = Y.map constantCoeff *ᵥ fun i => constantCoeff (v i) := by
  funext i
  simp [mulVec, dotProduct]

theorem r1_c0_Th (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (v : Fin R → PowerSeries CC) :
    (fun i => constantCoeff (ThetaConnection T v i)) = T.map constantCoeff *ᵥ fun i => constantCoeff (v i) := by
  rw [← r1_c0_mulVec]
  funext i
  simp [ThetaConnection]

theorem r1_Q.idem (H : r1_Q N A B) (hT : ∀ v ∈ N, ThetaConnection T v ∈ N)
    (h0 : T.map constantCoeff * T.map constantCoeff = T.map constantCoeff) :
    (quotientThetaMatrix A B T).map constantCoeff * (quotientThetaMatrix A B T).map constantCoeff = (quotientThetaMatrix A B T).map constantCoeff :=
  matrix_ext_of_mulVec fun u => by
    have e : u = fun i => constantCoeff ((A *ᵥ (B *ᵥ fun j => (C (u j) : PowerSeries CC))) i) := by
      rw [H.ab]; simp
    rw [e, ← mulVec_mulVec, ← r1_c0_Th, ← r1_c0_Th, H.th hT, H.th hT, r1_c0_mulVec, r1_c0_mulVec, r1_c0_Th, r1_c0_Th,
      mulVec_mulVec _ (T.map constantCoeff), h0]

variable {w : Fin n → Fin R → PowerSeries CC} {y : Fin n → CC}

theorem r1_sat_Th (hw : ∀ i r, ThetaConnection T (w i) r = (1 + C (y i) * X) * w i r) :
    ∀ v ∈ powerSeriesSaturation (Submodule.span (PowerSeries CC) (Set.range w)),
      ThetaConnection T v ∈ powerSeriesSaturation (Submodule.span (PowerSeries CC) (Set.range w)) := fun v hv => by
  have h := Submodule.add_mem _ (sat_E hw 1 0 hv) hv
  simpa [quotientEigenDefect, eigenDefectOperator] using h

theorem r1_sat_lin {M : Type} [AddCommGroup M] [Module (PowerSeries CC) M]
    (f : (Fin R → PowerSeries CC) →ₗ[PowerSeries CC] M) (K : Submodule (PowerSeries CC) M) (hf : ∀ i, f (w i) ∈ K)
    {v : Fin R → PowerSeries CC} (hv : v ∈ powerSeriesSaturation (Submodule.span (PowerSeries CC) (Set.range w))) :
    ∃ c : PowerSeries CC, c ≠ 0 ∧ c • f v ∈ K := by
  obtain ⟨c, hc, h⟩ := hv
  refine ⟨c, hc, ?_⟩
  rw [← map_smul]
  exact (Submodule.span_le (p := K.comap f)).2 (by rintro _ ⟨i, rfl⟩; exact hf i) h

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
