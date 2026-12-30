import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.HeckeSumIntegral
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.ShintaniFormula
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_satake
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}

set_option synthInstance.maxHeartbeats 400000 in
instance (priority := high) pKa (v : Pl F) (n : ℕ) : IsProbabilityMeasure (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ) :=
  haarN_univ_prob
instance (priority := high) fKa (v : Pl F) (n : ℕ) : IsFiniteMeasure (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ) :=
  ⟨(pKa v n).measure_univ ▸ ENNReal.one_lt_top⟩

theorem reps_congr {H : Type} [Group H] {K : Subgroup H} {g g' a b : H} (ha : a ∈ K) (hb : b ∈ K)
    (e : g' = a * g * b) {J : Finset H} (h : DefiniteUnitaryGroup.IsReps K g J) : DefiniteUnitaryGroup.IsReps K g' J := by
  refine ⟨fun j hj => ?_, fun u hu w hw => ?_⟩
  · obtain ⟨u, hu, w, hw, rfl⟩ := h.1 j hj
    exact ⟨u * a⁻¹, mul_mem hu (inv_mem ha), b⁻¹ * w, mul_mem (inv_mem hb) hw, by rw [e]; group⟩
  · have := h.2 (u * a) (mul_mem hu ha) (b * w) (mul_mem hb hw)
    have e2 : u * g' * w = u * a * g * (b * w) := by rw [e]; group
    rw [e2]; exact this

theorem card_ne {H : Type} [Group H] {K : Subgroup H} {g : H} {J : Finset H} (h : DefiniteUnitaryGroup.IsReps K g J) :
    J.card ≠ 0 := by
  obtain ⟨j, ⟨hj, -⟩, -⟩ := h.2 1 (one_mem _) 1 (one_mem _)
  exact Finset.card_ne_zero.2 ⟨j, hj⟩

theorem ex_reps (g : GL (Fin n) (Fv F v)) : ∃ J, DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin n)) g J := by
  have ek : TameTaylorWilesSystems.Kx v n = RamanujanSelberg.KO v n := by
    rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]
    refine le_antisymm ?_ ?_
    · intro g hg
      have := ((TameTaylorWilesSystems.finIdx F v n (fun _ => 0) (fun _ => 0) 1).2.1 g).1 hg
      exact SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun a b => Valued.toNormedField.norm_le_one_iff.2 (this.1 a b).1,
        fun a b => Valued.toNormedField.norm_le_one_iff.2 (this.1 a b).2⟩
    · intro g hg
      obtain ⟨a, b⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hg
      exact ((TameTaylorWilesSystems.finIdx F v n (fun _ => 0) (fun _ => 0) 1).2.1 g).2 ⟨fun x y =>
        ⟨Valued.toNormedField.norm_le_one_iff.1 (a x y), Valued.toNormedField.norm_le_one_iff.1 (b x y)⟩,
        fun _ _ h => absurd h (lt_irrefl 0)⟩
  have hfin := (TameTaylorWilesSystems.finIdx F v n (fun _ => 0) (fun _ => 0) g).1
  rw [show TameTaylorWilesSystems.Par v (fun _ : Fin n => 0) = RamanujanSelberg.KO v n from ek, RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hfin
  exact RamanujanSelberg.HeckeCosetSatake.reps hfin (one_mem _) (one_mem _) (by group)

def avg (Φ : GL (Fin n) (Fv F v) → ℂ) (g : GL (Fin n) (Fv F v)) : ℂ :=
  ∫ k : IntegralGLSubgroup v (Fin n), Φ (k.1 * g) ∂normalizedHaar _ Set.univ

def IsRightIntegralInvariant₃ (Φ : GL (Fin n) (Fv F v) → ℂ) : Prop := ∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin n), Φ (g * k) = Φ g

theorem fib' {Φ : GL (Fin n) (Fv F v) → ℂ} (hΦ : IsRightIntegralInvariant₃ Φ) {g : GL (Fin n) (Fv F v)} {J} (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin n)) g J) :
    ∑ x ∈ J, Φ x = (J.card : ℂ) * avg Φ g := UnitarySimilitudeShimura.HeckePolynomialTransfer.fib hJ Φ hΦ

theorem integ {Φ : GL (Fin n) (Fv F v) → ℂ} (hΦ : IsRightIntegralInvariant₃ Φ) (a : GL (Fin n) (Fv F v)) :
    Integrable (fun k : IntegralGLSubgroup v (Fin n) => Φ (k.1 * a)) (normalizedHaar _ Set.univ) := by
  have := UnitarySimilitudeShimura.HeckePolynomialTransfer.compactSpace_integralGL₃ (v := v) (n := n)
  obtain ⟨J, hJ⟩ := ex_reps a
  have e : (fun k : IntegralGLSubgroup v (Fin n) => Φ (k.1 * a)) =
      fun k => ∑ x ∈ J, (UnitarySimilitudeShimura.HeckePolynomialTransfer.IntegralCosetCell a x).indicator (fun _ => Φ x) k := by
    funext k
    obtain ⟨x, ⟨hx, h1⟩, h2⟩ := hJ.2 k.1 k.2 1 (one_mem _)
    rw [mul_one] at h1
    rw [sum_eq_single x (fun y hy ne => Set.indicator_of_notMem (fun (h : _ ∈ _) => ne
      (h2 y ⟨hy, by simpa [UnitarySimilitudeShimura.HeckePolynomialTransfer.IntegralCosetCell] using h⟩)) _) (fun h => (h hx).elim),
      Set.indicator_of_mem (show k ∈ UnitarySimilitudeShimura.HeckePolynomialTransfer.IntegralCosetCell a x from h1)]
    rw [show (k : GL (Fin n) (Fv F v)) * a = x * (x⁻¹ * (k * a)) by group, hΦ _ _ h1]
  rw [e]
  exact integrable_finsetSum _ fun x _ => (integrable_const _).indicator (UnitarySimilitudeShimura.HeckePolynomialTransfer.isOpen_XC a x).measurableSet

theorem avg_right {Φ : GL (Fin n) (Fv F v) → ℂ} (hΦ : IsRightIntegralInvariant₃ Φ) (g : GL (Fin n) (Fv F v)) {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) :
    avg Φ (g * k) = avg Φ g := by
  unfold avg
  congr 1; funext x
  rw [← mul_assoc, hΦ _ _ hk]

theorem avg_left {Φ : GL (Fin n) (Fv F v) → ℂ} (hΦ : IsRightIntegralInvariant₃ Φ) (g : GL (Fin n) (Fv F v)) {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) :
    avg Φ (k * g) = avg Φ g := by
  obtain ⟨J, hJ⟩ := ex_reps g
  have hJ' : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin n)) (k * g) J := reps_congr hk (one_mem _) (by group) hJ
  have e := (fib' hΦ hJ).symm.trans (fib' hΦ hJ')
  have c0 : (J.card : ℂ) ≠ 0 := by exact_mod_cast card_ne hJ
  exact (mul_left_cancel₀ c0 e).symm

theorem avg_one {Φ : GL (Fin n) (Fv F v) → ℂ} (hΦ : IsRightIntegralInvariant₃ Φ) : avg Φ 1 = Φ 1 := by
  have := UnitarySimilitudeShimura.HeckePolynomialTransfer.compactSpace_integralGL₃ (v := v) (n := n)
  unfold avg
  have e : (fun k : IntegralGLSubgroup v (Fin n) => Φ (k.1 * 1)) = fun _ => Φ 1 := funext fun k => by
    rw [mul_one, ← one_mul k.1, hΦ _ _ k.2]
  rw [e, integral_const]; simp

theorem avg_sum {Φ : GL (Fin n) (Fv F v) → ℂ} (hΦ : IsRightIntegralInvariant₃ Φ) (g : GL (Fin n) (Fv F v)) (J : Finset (GL (Fin n) (Fv F v))) :
    ∑ x ∈ J, avg Φ (g * x) = avg (fun y => ∑ x ∈ J, Φ (y * x)) g := by
  unfold avg
  rw [← integral_finsetSum _ fun x _ => integ hΦ (g * x)]
  congr 1; funext k
  refine sum_congr rfl fun x _ => by rw [mul_assoc]

def IsHeckeEigenfunction₂ (c : ℕ → ℂ) (Φ : GL (Fin n) (Fv F v) → ℂ) : Prop := IsRightIntegralInvariant₃ Φ ∧ ∀ r ≤ n, ∀ J,
  DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin n)) (tμ n v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n r))) J → ∀ y, ∑ x ∈ J, Φ (y * x) = c r * Φ y

theorem card_mul_integral_average_eq_eigenvalue_mul {c : ℕ → ℂ} {Φ : GL (Fin n) (Fv F v) → ℂ} (h : IsHeckeEigenfunction₂ c Φ) {r : ℕ} (hr : r ≤ n) {J}
    (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin n)) (tμ n v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n r))) J) (g : GL (Fin n) (Fv F v)) :
    (J.card : ℂ) * ∫ k : IntegralGLSubgroup v (Fin n), avg Φ (g * (k.1 * tμ n v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n r)))) ∂normalizedHaar _ Set.univ =
      c r * avg Φ g := by
  have e1 := UnitarySimilitudeShimura.HeckePolynomialTransfer.fib hJ (fun y => avg Φ (g * y)) fun y k hk => by rw [← mul_assoc, avg_right h.1 _ hk]
  rw [← e1, avg_sum h.1]
  have e2 : (fun y => ∑ x ∈ J, Φ (y * x)) = fun y => c r * Φ y := funext fun y => h.2 r hr J hJ y
  rw [e2]; unfold avg; rw [← integral_const_mul]

end ArtinGaloisProofs.a12_satake
