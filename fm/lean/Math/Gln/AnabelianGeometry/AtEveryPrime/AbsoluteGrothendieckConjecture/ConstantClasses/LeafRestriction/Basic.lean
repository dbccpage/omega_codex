import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LeafRestriction.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ComponentNormOperations
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LeafRestriction.GroupLikeElements

namespace AbsoluteGrothendieck.ConstantClassPlane.Rho
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z)

theorem gaussVariable_mem_gaussField_atEveryPrime (i : Fin (M.d + 1 + M.e)) : s.G.θ i ∈ s.G.FF := by
  rw [← SetLike.mem_coe, s.G.FF_eq]
  exact subset_closure (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))

theorem levelSubstScalar_mem_gaussField_atEveryPrime (n : ℕ) (i : Fin s.S.g) : levelSubstScalarAtEveryPrime s n i ∈ s.G.FF := by
  have hv : ∀ l, s.S.vr' l ∈ s.G.FF := fun l => s.hF ▸ s.S.C_le_F' (s.S.K'_le_C (s.S.vr'_mem l))
  refine Fin.cases ?_ (fun l => ?_) i
  · rw [levelSubstScalarAtEveryPrime, Fin.cons_zero]
    exact mul_mem (pow_mem (natCast_mem _ _) _) (gaussVariable_mem_gaussField_atEveryPrime s _)
  · rw [levelSubstScalarAtEveryPrime, Fin.cons_succ]
    exact mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (hv l)) (gaussVariable_mem_gaussField_atEveryPrime s _)

theorem norm_levelSubstScalar_mul_atEveryPrime (n : ℕ) : ‖levelSubstScalarAtEveryPrime s n 0‖ * ((p : ℝ) ^ n * ‖s.S.vr‖) = s.S.rad 0 ∧
    ∀ l : Fin s.S.e, ‖levelSubstScalarAtEveryPrime s n l.succ‖ * (p : ℝ) ^ n = s.S.rad l.succ := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  constructor
  · rw [levelSubstScalarAtEveryPrime, Fin.cons_zero, norm_mul, norm_pow, s.G.norm_p, firstGaussVariable₂AtEveryPrime, norm_gaussVariable_eq_one₃_atEveryPrime, W4Base.rad, Fin.cons_zero, inv_pow]
    field_simp
  · intro l
    rw [levelSubstScalarAtEveryPrime, Fin.cons_succ, norm_mul, norm_mul, norm_pow, s.G.norm_p, transverseGaussVariableAtEveryPrime, norm_gaussVariable_eq_one₃_atEveryPrime, W4Base.rad, Fin.cons_succ, inv_pow]
    field_simp

theorem sum_mem_and_gn_sum_le_atEveryPrime {h : ℕ} (D : PBAtEveryPrime p h) (n : ℕ) {ι : Type} (t : Finset ι) (u : ι → IteratedPowerSeries D.K) {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ i ∈ t, D.A n ⊤ (u i) ∧ D.gn n (u i) ≤ c) : D.A n ⊤ (∑ i ∈ t, u i) ∧ D.gn n (∑ i ∈ t, u i) ≤ c := by
  classical
  obtain ⟨Sb, hSb⟩ := D.A_ring n (F' := ⊤) le_top
  induction t using Finset.induction_on with
  | empty =>
    have h0 := (hSb 0).1 Sb.zero_mem
    rw [Finset.sum_empty, (D.componentNorm_eq_zero_iff h0).2 rfl]
    exact ⟨h0, hc⟩
  | insert a t ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hu i (Finset.mem_insert_of_mem hi)
    obtain ⟨h3, h4⟩ := hu a (Finset.mem_insert_self a t)
    rw [Finset.sum_insert ha]
    exact ⟨(hSb _).1 (Sb.add_mem ((hSb _).2 h3) ((hSb _).2 h1)), (D.componentNorm_add_le_max h3 h1).trans (max_le h4 h2)⟩
variable (H : Subgroup s.Γ) (bp : s.BaseProperties₂ H)

theorem levelLeafSeriesToPlane_convergent_atEveryPrime (n : ℕ) {f : s.S.PS} (hf : f ∈ s.S.PolydiscTateAlgebra ⊤) :
    T2 ((s.pb H bp).r n) ((s.pb H bp).ρ n) (levelLeafSeriesToPlaneAtEveryPrime s n f) ∧ (s.pb H bp).ga n (levelLeafSeriesToPlaneAtEveryPrime s n f) ≤ s.S.gauss f ∧
    (f ∈ s.S.PolydiscTateAlgebra s.G.FF → (s.pb H bp).IsConvergentOverSubfield n (levelLeafSeriesToPlaneAtEveryPrime s n f)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h := leafSeriesToPlane_convergent_and_gaussNorm_le (levelSubstScalarAtEveryPrime s n) (mul_pos (pow_pos hp n) (norm_pos_iff.2 s.S.baseElementNeZero))
    (pow_pos hp n) (norm_levelSubstScalar_mul_atEveryPrime s n).1 (norm_levelSubstScalar_mul_atEveryPrime s n).2 hf.1
  refine ⟨h.1, h.2, fun hF => ⟨h.1, leafSeriesToPlane_coeff_mem s.S s.G.FF (levelSubstScalarAtEveryPrime s n) (levelSubstScalar_mem_gaussField_atEveryPrime s n) f hF.2⟩⟩

theorem rho_A_atEveryPrime (n : ℕ) {x : s.S.Ainf} : (x ∈ s.S.A n ⊤ → (s.pb H bp).A n ⊤ (rhoAtEveryPrime s n x)) ∧
    (x ∈ s.S.A n s.G.FF → (s.pb H bp).A n s.G.FF (rhoAtEveryPrime s n x)) := by
  have key : ∀ F' : Subfield s.G.CC, s.G.FF ≤ F' → x ∈ s.S.A n F' → (s.pb H bp).A n F' (rhoAtEveryPrime s n x) := by
    intro F' hF hx
    obtain ⟨Sb, hSb⟩ := (s.pb H bp).A_ring n (F' := F') hF
    have hle : s.S.A n F' ≤ Sb.comap (rhoAtEveryPrime s n) := by
      refine Subring.closure_le.2 ?_
      rintro _ ⟨a, ha, f, hf, rfl⟩
      obtain ⟨b, rfl⟩ := exists_eq_scaledLatticeVector_atEveryPrime s ha
      show rhoAtEveryPrime s n _ ∈ Sb
      rw [rho_mono_scaledLatticeVector_atEveryPrime]
      refine Sb.mul_mem ((hSb _).2 ((s.pb H bp).bracket_mem_levelRing n F' b)) ((hSb _).2 ((s.pb H bp).A_T2 n ?_ ?_))
      · exact (levelLeafSeriesToPlane_convergent_atEveryPrime s H bp n (f := f) ⟨hf.1, fun _ => Subfield.mem_top _⟩).1
      · exact leafSeriesToPlane_coeff_mem s.S F' (levelSubstScalarAtEveryPrime s n) (fun i => hF (levelSubstScalar_mem_gaussField_atEveryPrime s n i)) f hf.2
    exact (hSb _).1 (hle hx)
  exact ⟨key ⊤ le_top, key _ le_rfl⟩

theorem rho_norm_atEveryPrime : ∃ n0 : ℕ, ∀ n, n0 ≤ n → ∀ x ∈ s.S.A n ⊤,
    (s.pb H bp).gn n (rhoAtEveryPrime s n x) ≤ s.S.qnorm x ∧ (s.pb H bp).sp n (rhoAtEveryPrime s n x) ≤ s.S.snorm x := by
  classical
  obtain ⟨n0, h0⟩ := s.hN.T_sub
  have key : ∀ n, n0 ≤ n → ∀ x ∈ s.S.A n ⊤, (s.pb H bp).gn n (rhoAtEveryPrime s n x) ≤ s.S.qnorm x := by
    intro n hn x hx
    obtain ⟨⟨y0, hy0⟩, h2⟩ := psi_A s.S (levelSubstScalarAtEveryPrime s n) (n := n) (fun t ht => s.S.lat_mono hn (h0 ht)) x hx
    haveI : Nonempty {y : AddMonoidAlgebra s.S.PS (padicRationalSpace p s.S.h) //
        (∀ a, y.coeff a ∈ s.S.PolydiscTateAlgebra ⊤) ∧ Ideal.Quotient.mk _ y = x} := ⟨⟨y0, hy0⟩⟩
    refine le_ciInf fun y => ?_
    show (s.pb H bp).gn n (leafRingToPlane s.S (levelSubstScalarAtEveryPrime s n) x) ≤ _
    rw [← h2 y.1 y.2.2, latticeTruncationToPlane_eq_sum]
    refine (sum_mem_and_gn_sum_le_atEveryPrime (s.pb H bp) n _ _ (repNorm_nonneg s.S y.1) fun a _ => ?_).2
    split_ifs with ha
    · obtain ⟨b, rfl⟩ := exists_eq_scaledLatticeVector_atEveryPrime s ha
      obtain ⟨h3, h4, -⟩ := levelLeafSeriesToPlane_convergent_atEveryPrime s H bp n (y.2.1 (scaledLatticeVector₄AtEveryPrime s n b))
      have hA := (s.pb H bp).A_T2 n (F' := ⊤) h3 (fun _ _ => Subfield.mem_top _)
      refine ⟨(rho_A_atEveryPrime s H bp n).1 (Subring.subset_closure ⟨_, ha, _, y.2.1 _, rfl⟩), ?_⟩
      have h5 := rho_mono_scaledLatticeVector_atEveryPrime s n b (y.1.coeff (scaledLatticeVector₄AtEveryPrime s n b))
      have h6 := (s.pb H bp).componentNorm_bracket_mul (n := n) b hA
      have h7 := ((s.pb H bp).componentNorm_eq_and_mul h3 hA).1
      show (s.pb H bp).gn n (rhoAtEveryPrime s n _) ≤ _
      rw [h5]
      exact (h6.trans h7).le.trans (h4.trans (gauss_le_repNorm s.S y.1 _))
    · exact (sum_mem_and_gn_sum_le_atEveryPrime (s.pb H bp) n (∅ : Finset ℕ) (fun _ => 0) (repNorm_nonneg s.S y.1) (by simp))
  refine ⟨n0, fun n hn x hx => ⟨key n hn x hx, ?_⟩⟩
  refine ciInf_mono ⟨0, ?_⟩ fun k => ?_
  · rintro _ ⟨k, rfl⟩
    exact Real.rpow_nonneg ((s.pb H bp).componentNorm_nonneg_and_spectralNorm_nonneg n _).1 _
  · refine Real.rpow_le_rpow ((s.pb H bp).componentNorm_nonneg_and_spectralNorm_nonneg n _).1 ?_ (by positivity)
    have h := key n hn _ (pow_mem hx (k + 1))
    rw [map_pow] at h
    exact h

end

end AbsoluteGrothendieck.ConstantClassPlane.Rho
