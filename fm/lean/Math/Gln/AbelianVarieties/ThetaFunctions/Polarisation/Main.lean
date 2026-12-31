import Gln.AbelianVarieties.ThetaFunctions.AlgebraicTheta.Part01
import Gln.AbelianVarieties.ThetaFunctions.AlgebraicTheta.RiemannRelations
import Gln.AbelianVarieties.ThetaFunctions.Polarisation.Defs
import Gln.AbelianVarieties.ThetaFunctions.Exponential.EtaleChart
import Gln.AbelianVarieties.ThetaFunctions.ThetaSeries.TorsionValues

namespace TorusPolarisation.T

open CategoryTheory AlgebraicGeometry Matrix Five AnalyticThetaSeries.K ThetaAlgebraization Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : Fld} {e : Qb →+* ℂ} {B : AbVar M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ ThetaGeometricPoints.AdditiveValuedPoints B (e.comp (algebraMap M Qb))} {σ : RingAut ℂ}

theorem mem_Ln_iff_exists_lat {x : V (Fin g)} : x ∈ StandardLattice₂ g ↔ ∃ l, x = lat l := by
  refine ⟨fun h => ?_, fun ⟨l, h⟩ => AddSubgroup.subset_closure ⟨l, h.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x h => exact h.imp fun _ => Eq.symm
  | zero => exact ⟨0, by ext <;> simp [lat]⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨m, rfl⟩ := b
    exact ⟨l + m, by ext <;> simp [lat]⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [lat]⟩

def ratToRealAddHom (g : ℕ) : RationalVectorPair (Fin g) →+ V (Fin g) := AddMonoidHom.mk' re fun a b => by ext <;> simp [re]

theorem nsmul_re_mem_Ln_iff {n : ℕ} {a : RationalVectorPair (Fin g)} : n • re a ∈ StandardLattice₂ g ↔ n • a ∈ IntegralVectors₂ _ := by
  rw [WAll.re_lat, ← mem_Ln_iff_exists_lat]
  exact iff_of_eq (congrArg _ (map_nsmul (ratToRealAddHom g) n a).symm)

theorem re_mem_realLattice_iff {a : RationalVectorPair (Fin g)} : re a ∈ StandardLattice₂ g ↔ a ∈ IntegralVectors₂ _ := by simpa using nsmul_re_mem_Ln_iff (n := 1)

theorem exists_re_eq_of_nsmul_mem_standardLattice {n : ℕ} (hn : n ≠ 0) {x : V (Fin g)} (h : n • x ∈ StandardLattice₂ g) : ∃ a, re a = x := by
  obtain ⟨l, hl⟩ := mem_Ln_iff_exists_lat.1 h
  exact WAll.re_rat ⟨n, l, hn, by rw [Nat.cast_smul_eq_nsmul, hl]⟩

theorem exists_rat_restriction_of_mapsTo_lattice {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : ∀ l ∈ StandardLattice₂ g, U l ∈ StandardLattice₂ g) :
    ∃ U' : RationalVectorPair (Fin g) →ₗ[ℚ] RationalVectorPair (Fin g), (∀ a, re (U' a) = U (re a)) ∧ ∀ l ∈ IntegralVectors₂ _, U' l ∈ IntegralVectors₂ _ := by
  choose f hf using fun a : RationalVectorPair (Fin g) => show ∃ b, ratToRealAddHom g b = U (ratToRealAddHom g a) by
    obtain ⟨m, m0, hm⟩ := WAll.exists_den a
    exact exists_re_eq_of_nsmul_mem_standardLattice m0 (map_nsmul U m _ ▸ h _ (nsmul_re_mem_Ln_iff.2 hm))
  refine ⟨(AddMonoidHom.mk' f fun a b => WAll.re_inj (show ratToRealAddHom g _ = ratToRealAddHom g _ by
    simp only [map_add, hf])).toRatLinearMap, hf, fun l hl => re_mem_realLattice_iff.1 ?_⟩
  exact (congrArg (· ∈ StandardLattice₂ g) (hf l)).mpr (h _ (re_mem_realLattice_iff.2 hl))

open WAll in
theorem theta_re_map_eq_of_sub_mem_lattice (h : InSiegelHalfSpace₂ Ω) {n : ℕ} (hn : n ≠ 0) {U : RationalVectorPair (Fin g) →ₗ[ℚ] RationalVectorPair (Fin g)}
    (hU : ∀ a, (2 * n ^ 2) • a ∈ IntegralVectors₂ _ → U a - a ∈ IntegralVectors₂ _) {a : RationalVectorPair (Fin g)} (ha : n • a ∈ IntegralVectors₂ _) :
    ThetaSeriesValue Ω (re (U a)) = ThetaSeriesValue Ω (re a) := by
  have n0 : ((2 * n : ℕ) : ℚ) ≠ 0 := by positivity
  obtain ⟨b, rfl⟩ : ∃ b, a = (2 * n) • b := ⟨((2 * n : ℕ) : ℚ)⁻¹ • a, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ n0]⟩
  have hμ := hU b (by rwa [smul_smul, show n * (2 * n) = 2 * n ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := exists_int_sy_and_dotProduct ha hμ
  have := (thetaRelations_theta_re h one_ne_zero).per ((2 * n) • b) _ (nsmul_mem hμ (2 * n))
  rw [smul_sub, add_sub_cancel, ← smul_sub, ← map_nsmul] at this
  rw [this]
  generalize (2 * n) • b = a at e1
  generalize U b - b = l at e1 e2
  have : ((2 * n) • l).1 ⬝ᵥ ((2 * n) • l).2 + sy a ((2 * n) • l) = 2 * (2 * n ^ 2 * t + s) := by
    rw [← e1, ← e2]
    simp only [sy, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [this, ThetaTorsionValues.ex_congr (t := 0) (2 * n ^ 2 * t + s) (by push_cast; ring), ThetaTorsionValues.ex_zero, one_mul]

end TorusPolarisation.T
