import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Irreducibility.Part01
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalSupport.EigenvalueSplitting
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspFormsGLn.Part08
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2

theorem diagonalization_implication_holds : DiagOf := by
  intro _ cl _ ka K Om _ _ _ _ gen K0 om ψ k fr sq N φ hsq c1
  cases k with
  | zero =>
    refine ⟨1, fun _ => φ, fun _ _ => 0, fun g _ => by simp, fun _ => ⟨c1, fun V _ => ⟨rfl, fun n t ht g _ => ?_⟩⟩⟩
    have s : Subsingleton (GL (Fin 0) K) := ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩
    have s' : Subsingleton (GL (Fin 0) K ⧸ Kx 0 V) := Quot.Subsingleton
    rw [finsum_eq_single _ ((1 : GL (Fin 0) K) : GL (Fin 0) K ⧸ Kx 0 V) fun c hc => (hc (Subsingleton.elim _ _)).elim,
      Subsingleton.elim (g * _) g, Matrix.det_isEmpty, map_one]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [FunctionFieldLFunctionRoots.hC]
    · have : (1 : _) ≠ V.1.valuation t ^ n := (pow_lt_one₀ zero_le ht.1 hn).ne'
      simp [FunctionFieldLFunctionRoots.hC, this, PowerSeries.coeff_one, hn]
  | succ k =>
    have := fr.1
    have := fr.2.2.1
    have := FunctionFieldLFunctionRoots.infPl_holds ka K fr.2.1
    obtain ⟨V₀⟩ : Nonempty (P ka K) := inferInstance
    have dV := one_le_deg_place_of_frame cuspFormsGLn_auxiliary_holds fr V₀
    obtain ⟨p, hp⟩ := exists_units_isUnif fr V₀
    obtain ⟨M, hM, eM⟩ := c1.2.2.2.1
    have cz : ∀ n, (CentralElementAtPlace V₀ p n : Fam ka K (k + 1)) ∈ Subgroup.center _ := fun n => Subgroup.mem_center_iff.2 fun g => (centralElementAtPlace_mul_comm _ _ _ _).symm
    have ez : (CentralElementAtPlace V₀ p (1 * M) : Fam ka K (k + 1)) = CentralElementAtPlace V₀ p 1 ^ M := by
      rw [CentralElementAtPlace, CentralElementAtPlace, zpow_mul, zpow_natCast, map_pow, Pi.mulSingle_pow]
    have az := isAdelicFamily_centralElementAtPlace (k := k + 1) V₀ p
    have dz : IsDeg (CentralElementAtPlace V₀ p (1 * M) : Fam ka K (k + 1)) ((M * (k + 1) * V₀.deg : ℕ) : ℤ) := by
      convert isDeg_centralElementAtPlace (k := k + 1) V₀ _ hp (1 * M) using 1
      push_cast; ring
    obtain ⟨n, f, f', A, E, -, -, sp, pr⟩ := cl ka K Om gen K0 om ψ k fr sq _ _ _ hsq c1.1
      (Nat.mul_pos (Nat.mul_pos hM k.succ_pos) dV) (az _) (cz _) dz
    obtain ⟨c, hc⟩ := sp φ (isC0_of_isFiniteOrderCuspForm c1) fun g hg => ez ▸ eM g _ hg (az _) (cz _)
    refine ⟨n, fun i g => c i * f i g, A, hc, fun i => ?_⟩
    obtain ⟨⟨a0, a1, a2, ⟨M', hM', a3⟩, a4⟩, -, -, ei⟩ := pr i
    refine ⟨⟨a0, fun g hg γ => congrArg _ (a1 g hg γ), fun g h hg hh => congrArg _ (a2 g h hg hh),
      ⟨M', hM', fun g z hg hz hz' => congrArg _ (a3 g z hg hz hz')⟩, fun j h0 hj g hg => ?_⟩,
      fun V hV => ⟨(ei V hV).1.1, fun m t ht g hg => ?_⟩⟩
    · obtain ⟨D₀, hD⟩ := a4 j h0 hj g hg
      exact ⟨D₀, fun D h R hR nu hn => by rw [← Finset.mul_sum, hD D h R hR nu hn, mul_zero]⟩
    · refine (zg_eq_mul_zg_of_eq_mul (φ := fun g => c i * f i g) (φ' := f i) (fun _ _ => rfl) hg).trans ?_
      exact (congrArg _ ((ei V hV).1.2 m t ht g hg)).trans (mul_left_comm _ _ _)
end PadicSections.G.FunctionFieldLanglands.B2
