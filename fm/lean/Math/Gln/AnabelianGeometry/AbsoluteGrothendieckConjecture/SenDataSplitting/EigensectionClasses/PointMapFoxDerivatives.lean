import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.AdaptedBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.ArithmeticFormsBasic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.BasisImages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.CrossedMapUniqueness

namespace AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_le_norm_sum_gaussVariable_mul {g : ℕ} (G : GaussField₂ p g) (a : Fin g → ℂ_[p]) (j : Fin g) : ‖a j‖ ≤ ‖∑ l, G.θ l * G.io (a l)‖ := by
  classical
  let c : Fin g → G.C' := fun l => ⟨G.io (a l), (G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩⟩
  let P : MvPolynomial (Fin g) G.C' := ∑ l, MvPolynomial.monomial (Finsupp.single l 1) (c l)
  have h1 : MvPolynomial.eval₂ G.C'.subtype G.θ P = ∑ l, G.θ l * G.io (a l) := by
    simp [P, c, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, mul_comm]
  have h2 : P.coeff (Finsupp.single j 1) = c j := by
    simp [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finsupp.single_left_inj]
  rw [← h1, G.gauss, ← G.io_norm]
  by_cases h0 : c j = 0
  · rw [show G.io (a j) = 0 from congrArg Subtype.val h0, norm_zero]
    exact NNReal.coe_nonneg _
  · have h3 := Finset.le_sup (f := fun m => ‖((P.coeff m : G.C') : G.CC)‖₊)
      (MvPolynomial.mem_support_iff.mpr (h2 ▸ h0 : P.coeff (Finsupp.single j 1) ≠ 0))
    rw [h2] at h3
    exact_mod_cast h3

theorem continuous_and_exists_norm_lower_bound {CC : Type} [NontriviallyNormedField CC] {h : ℕ} {io : ℂ_[p] →+* CC} (hio : ∀ a, ‖io a‖ = ‖a‖)
    {β : (Fin h → ℤ_[p]) → CC} (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1))
    (hi : ∀ a, β a = 0 → a = 0) : Continuous β ∧ ∃ c : ℝ, 0 < c ∧ ∀ a, c * ‖a‖ ≤ ‖β a‖ := by
  have hn : ∀ t, ‖(io.comp (GaussFieldAbelConverse.zc p)) t‖ = ‖t‖ := fun t => by rw [RingHom.comp_apply, hio, GaussFieldAbelConverse.GaloisRestriction.norm_zc₂]
  have hz : Continuous (io.comp (GaussFieldAbelConverse.zc p)) := (AddMonoidHomClass.isometry_of_norm _ hn).continuous
  have hs : ∀ (t : ℤ_[p]) a, β (t • a) = io (GaussFieldAbelConverse.zc p t) * β a := fun t a => by
    rw [hβ (t • a), hβ a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
  have hc : Continuous β := by
    rw [show β = _ from funext hβ]
    exact continuous_finset_sum _ fun i _ => (hz.comp (continuous_apply i)).mul continuous_const
  refine ⟨hc, ?_⟩
  have hK : IsCompact {a : Fin h → ℤ_[p] | ‖a‖ = 1} := (isClosed_eq continuous_norm continuous_const).isCompact
  obtain ⟨c, c0, hcc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ a : Fin h → ℤ_[p], ‖a‖ = 1 → c ≤ ‖β a‖ := by
    rcases Set.eq_empty_or_nonempty {a : Fin h → ℤ_[p] | ‖a‖ = 1} with e | e
    · exact ⟨1, one_pos, fun a ha => absurd (show a ∈ {a : Fin h → ℤ_[p] | ‖a‖ = 1} from ha) (e ▸ Set.notMem_empty a)⟩
    · obtain ⟨a0, h0, h1⟩ := hK.exists_isMinOn e hc.norm.continuousOn
      refine ⟨‖β a0‖, norm_pos_iff.mpr fun h2 => ?_, fun a ha => h1 ha⟩
      rw [hi a0 h2] at h0
      simp at h0
  refine ⟨c, c0, fun a => ?_⟩
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨i, hi0⟩ : ∃ i, a i ≠ 0 := Function.ne_iff.mp ha
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖a i‖) ⟨i, Finset.mem_univ i⟩
  have j0 : 0 < ‖a j‖ := (norm_pos_iff.mpr hi0).trans_le (hj i (Finset.mem_univ i))
  have j1 : ((a j : ℤ_[p]) : ℚ_[p]) ≠ 0 := norm_pos_iff.mp j0
  let a' : Fin h → ℤ_[p] := fun l => ⟨(a l : ℚ_[p]) / a j, by
    rw [norm_div]
    exact (div_le_one j0).mpr (hj l (Finset.mem_univ l))⟩
  have e : a = a j • a' := funext fun l => Subtype.ext (by
    show (a l : ℚ_[p]) = a j * ((a l : ℚ_[p]) / a j)
    field_simp)
  have n1 : ‖a‖ = ‖a j‖ := le_antisymm ((pi_norm_le_iff_of_nonneg j0.le).mpr fun l => hj l (Finset.mem_univ l))
    (norm_le_pi_norm a j)
  have n2 : ‖a'‖ = 1 := le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun l => (a' l).2) (by
    have : a' j = 1 := Subtype.ext (div_self j1)
    simpa [this] using norm_le_pi_norm a' j)
  have n3 : ‖β a‖ = ‖a j‖ * ‖β a'‖ := by
    conv_lhs => rw [e, hs, norm_mul, hio, GaussFieldAbelConverse.GaloisRestriction.norm_zc₂]
  rw [n1, n3, mul_comm]
  exact mul_le_mul_of_nonneg_left (hcc a' n2) j0.le

variable {X : Ctx p} {M : Mod X}

theorem form_eq_sum_form_single {h : ℕ} (c : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) :
    form c a = ∑ i, GaussFieldAbelConverse.zc p (a i) * form c (Pi.single i 1) := by
  classical
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [form, Pi.single_apply, apply_ite]

theorem point_beta_eq_sum_single₃ (z : Pt M) (a : M.B) : z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1) := by
  simp only [Pt.β, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [form_eq_sum_form_single, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring

theorem pointMap_io_mem_FF {g : ℕ} (G : GaussField₂ p g) (a : ℂ_[p]) : G.io a ∈ G.FF := by
  rw [← SetLike.mem_coe, G.FF_eq]
  exact subset_closure (Subfield.subset_closure (Or.inl ((G.memIffMemRangeEmbedding _).mpr ⟨a, rfl⟩)))

theorem theta_mem_baseField {g : ℕ} (G : GaussField₂ p g) (k : Fin g) : G.θ k ∈ G.FF := by
  rw [← SetLike.mem_coe, G.FF_eq]
  exact subset_closure (Subfield.subset_closure (Or.inr ⟨k, rfl⟩))

theorem point_beta_mem_baseField (z : Pt M) (a : M.B) : z.β a ∈ z.G.FF :=
  z.G.FF.sum_mem fun j _ => z.G.FF.mul_mem (theta_mem_baseField z.G j) (pointMap_io_mem_FF z.G _)

theorem dZ_foxDerivative_eq_th_sub_one {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {h R : ℕ} {b : Fin R → V}
    (hb : IsFreeProPBasis p V R b) {ab : F → Fin h → ℤ_[p]} (hab : ∀ i, IsHom p V fun y => ab y i)
    {D : F → Fin R → padicIntMvPowerSeries p h} (h1 : ∀ v ∈ V, ∀ y ∈ V, D (v * y) = D v + th p (ab v) • D y)
    (h2 : ∀ r, D (b r : F) = Pi.single r 1)
    (h3 : ∀ (k : ℕ) (i : Fin R), IsLocallyConstant fun y : V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D (y : F) i))
    (v : V) : dZ p (fun r => ab (b r)) (D v) = th p (ab v) - 1 := by
  classical
  refine OpenGroupFoxCalculus.crossedMap_ext_of_basis hb (a := fun v : V => ab v) (fun v w => OpenGroupFoxCalculus.abelianCoords_mul hab v.2 w.2)
    (fun k => OpenGroupFoxCalculus.isLocallyConstant_pi_fin (f := fun v : V => fun j => PadicInt.toZModPow k (ab (v : F) j))
      fun j => (AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.isLocallyConstant_toZModPow₃ k).comp_continuous (hab j).1.domRestrict)
    (E1 := fun v => dZ p (fun r => ab (b r)) (D v)) (E2 := fun v => th p (ab v) - 1) (fun v w => ?_)
    (fun v w => ?_) (fun k => ?_) (fun k => ?_) (fun r => ?_) v
  · simp only [dZ, Subgroup.coe_mul, h1 v v.2 w w.2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  · simp only [Subgroup.coe_mul, OpenGroupFoxCalculus.abelianCoords_mul hab v.2 w.2, OpenGroupFoxCalculus.binomialMonomial_add]
    ring
  · have := (OpenGroupFoxCalculus.isLocallyConstant_pi_fin (f := fun y : V => fun i => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D (y : F) i))
      (h3 k)).comp fun q => ∑ r, q r * Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (th p (ab (b r)) - 1)
    simpa [dZ, Function.comp_def] using this
  · simpa [Function.comp_def] using (OpenGroupFoxCalculus.isLocallyConstant_mk_binomialMonomial hab k).comp fun q => q - 1
  · simp [dZ, h2, Pi.single_apply]

end
end AbsoluteGrothendieck.W71.Ch
