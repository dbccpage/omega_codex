import Gln.Functoriality.SmallRank.PadicGroups.UnitaryGeneric.RankinSelbergHolomorphy
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.AdelicData
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.ShalikaGenericity
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Ms
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.StrongMultiplicityOne₂ LocalHarmonicAnalysis.GelfandKazhdan
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer (rt IntegralGLSubgroup UniT supA)
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K} {π : Cusp K (Fin n)} {ρ : Rp (GLv (Fin n) v)}
theorem un_of_unitary_of_isLoc (hu : π.Unitary) (h : π.IsLoc v ρ) : Un ρ.π := by
  have hA := heckeAbs
  obtain ⟨g, j, j0, j1, j2⟩ := h
  have inj := Loc.inj_of g.2 j0 fun g y z => by rw [j2, z]; rfl
  obtain ⟨-, μ, D, hμ, hD, hσ, -⟩ := π.2
  obtain ⟨s, s0, hs⟩ := hu
  have := SymplecticTransfer.locallyCompactSpace_closed_subgroup (isClosed_normOneSubgroup₂ (K := K) (ι := Fin n) hA)
  have : BorelSpace (G1 K (Fin n)) := ⟨rfl⟩
  have := normOneSubgroup_isMulRightInvariant hA μ
  have c2 := fun y => hσ.1 (show res1 (j y) ∈ π.1.map res1 from ⟨_, j1 y, rfl⟩)
  have it : ∀ a b, Integrable (fun x : G1 K (Fin n) => star (j a x) * j b x) (μ.restrict D) :=
    fun a b => (c2 a).2.2.1.star.integrable_mul (q := 2) (c2 b).2.2.1
  have sq : ∀ a, ∫ x in D, star (j a (x : G1 K (Fin n))) * j a x ∂μ = (∫ x in D, ‖j a (x : G1 K (Fin n))‖ ^ 2 ∂μ : ℝ) :=
    fun a => by rw [← integral_complex_ofReal]; simp [Complex.conj_mul']
  refine ⟨LinearMap.mk₂'ₛₗ _ _ (fun a b => ∫ x in D, star (j a x) * j b x ∂μ)
    (fun a b c => by simpa [add_mul] using integral_add (it a c) (it b c))
    (fun a b c => by simp [← integral_const_mul, mul_assoc])
    (fun a b c => by simpa [mul_add] using integral_add (it a b) (it a c))
    (fun a b c => by simp [← integral_const_mul, mul_left_comm]), ⟨fun a b => ?_, fun a => ?_⟩, fun a z => ?_,
    fun h a b => ?_⟩ <;> simp only [LinearMap.mk₂'ₛₗ_apply] at *
  · rw [← integral_conj]; simp [mul_comm]
  · rw [sq, Complex.ofReal_re]; positivity
  · have z1 : res1 (j a) = 0 := by
      refine SymplecticTransfer.WhittakerL2Bounds.zero_of_norm hD (c2 a).1 (c2 a).2.1 ?_
      have i2 : Integrable (fun x : G1 K (Fin n) => ‖j a x‖ ^ 2) (μ.restrict D) := by
        simpa [pow_two] using (it a a).norm
      rw [sq, Complex.ofReal_eq_zero, integral_eq_zero_iff_of_nonneg (fun _ => by positivity) i2] at z
      refine (lintegral_congr_ae (z.mono fun x hx => ?_)).trans lintegral_zero
      have : j a x = 0 := by simpa using hx
      simp [res1, this]
    refine inj (funext fun g => ?_)
    rw [eq_splitCentre_mul_normOnePart hA g, aa, hs _ (j1 a), show j a _ = 0 from congrFun z1 _]; simp
  · rw [← SymplecticTransfer.WhittakerL2Bounds.setIntegral_fundamentalDomain_mul_right hD (f := fun x : G1 K (Fin n) => star (j a x) * j b x) (fun γ hγ g =>
      congrArg₂ _ (congrArg star ((c2 a).2.1 γ hγ g)) ((c2 b).2.1 γ hγ g)) (pr hA (finitePlaceEmbeddingGL v h))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have e1 : x.1 * finitePlaceEmbeddingGL v h = aa (tau (finitePlaceEmbeddingGL v h)) * (x * pr hA (finitePlaceEmbeddingGL v h)).1 := by
      rw [Subgroup.coe_mul, ← mul_assoc, ← mul_splitCentre_comm, mul_assoc, ← eq_splitCentre_mul_normOnePart]
    simp only [j2, rt, e1, aa, hs _ (j1 _), star_mul']
    rw [mul_mul_mul_comm, Complex.star_def, Complex.conj_mul', Complex.norm_exp]
    simp [s0]
theorem loc_gen (hn : 0 < n) (h : π.IsLoc v ρ) : Generic ρ (psi v) := by
  obtain ⟨g, j, j0, j1, j2⟩ := h
  obtain ⟨⟨s, hs⟩, μ, D, hμ, hD, hσ, -⟩ := π.2
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have c2 := fun φ (h : φ ∈ π.1) => hσ.1 (show res1 φ ∈ π.1.map res1 from ⟨_, h, rfl⟩)
  have au : ∀ φ ∈ π.1, Aut (res1 φ) := fun φ h => ⟨(c2 φ h).1, fun γ => (c2 φ h).2.1 _ (mem_ΓL.2 ⟨γ, rfl⟩)⟩
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 j0
  obtain ⟨a, ha⟩ : ∃ a, AdelicPartialWhittaker (χK K) 1 (res1 (j y)) a ≠ 0 := by
    by_contra! c
    have z := W_inj psK (au _ (j1 y)) (cuspidal_of_mem_cuspidal_L2 (c2 _ (j1 y))) hn (funext c)
    refine hy (funext fun g => ?_)
    rw [← adelicScalar_mul_normOneProj g, hs _ (j1 y), show j y _ = 0 from congrFun z _]; simp
  let b : GA K (Fin n) := a.1 * (finitePlaceEmbeddingGL v (cp v a.1.2))⁻¹
  have m : ∀ y, rt b (j y) ∈ π.1 := fun y => π.rinv b _ (j1 y)
  have it : ∀ y, IntegrableOn (fun u : AdelicColumnRadical n K 1 => res1 (rt b (j y)) (u.1 * 1) *
      starRingEnd ℂ (χK K (sA u.1))) (ColumnRadicalFundamentalDomain n K 1) (νV n K 1) := fun y => (qV 1).integrableOn
    (((au _ (m y)).1.comp (by fun_prop)).mul
      (Complex.continuous_conj.comp (χK_cont.comp (sA_cont.comp continuous_subtype_val))))
  have e : ∀ (x : G1 K (Fin n)) φ, AdelicPartialWhittaker (χK K) 1 (res1 (rt x.1 φ)) 1 = AdelicPartialWhittaker (χK K) 1 (res1 φ) x := fun x φ => by
    simp [AdelicPartialWhittaker, res1, rt]
  let Λ : ρ.Y →ₗ[ℂ] ℂ :=
    { toFun := fun y => AdelicPartialWhittaker (χK K) 1 (res1 (rt b (j y))) 1
      map_add' := fun x y => by
        refine Eq.trans ?_ (integral_add (it x) (it y))
        simp [AdelicPartialWhittaker, res1, rt, add_mul]
      map_smul' := fun c x => by simp [AdelicPartialWhittaker, res1, rt, mul_assoc, integral_const_mul] }
  have hΛ : ∀ y, Λ y = AdelicPartialWhittaker (χK K) 1 (res1 (rt b (j y))) 1 := fun _ => rfl
  refine Red.gen_iff.2 ⟨Λ, fun z => ha ?_, fun u hu y => ?_⟩
  · have := LinearMap.congr_fun z (ρ.π (cp v a.1.2) y)
    rwa [hΛ, j2, ← rightTranslate_mul_eq, inv_mul_cancel_right, e] at this
  · let U : G1 K (Fin n) := ⟨finitePlaceEmbeddingGL v u, AutomorphicRepresentationsGL.mem_normOneSubgroup.2 (by
      rw [adelicDet_finiteEmbedding, Loc.ideleNorm_localEmbedding, GeneralLinearGroup.val_det_apply, hu.det, norm_one])⟩
    have c : ∀ w a b, ev w ((finitePlaceEmbeddingGL v u).2.val a b) = (cp w (finitePlaceEmbeddingGL v u).2).val a b := fun _ _ _ => rfl
    obtain ⟨u1, u2⟩ := uni (g := finitePlaceEmbeddingGL v u) ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩ fun a b l => ext_ev fun w => by
      rw [c, ← Matrix.map_apply (f := ev w), Matrix.map_one _ (map_zero _) (map_one _)]
      by_cases e : w = v
      · subst e; rw [cp_jF_snd]; exact hu _ _ l
      · rw [localComponent_finiteEmbedding_of_ne₂ e]; rfl
    rw [show NumberFieldFlath.pjH (finitePlaceEmbeddingGL v u) = U from normOneProj_coe U] at u1 u2
    have cm : b * finitePlaceEmbeddingGL v u = U.1 * b := Prod.ext (by simp [U, finiteEmbedding_fst]) (gl_ext fun w => by
      by_cases e : w = v
      · subst e; simp [b, U, cp_jF_snd]
      · simp [U, localComponent_finiteEmbedding_of_ne₂ e])
    rw [hΛ, hΛ, j2, ← rightTranslate_mul_eq, cm, rightTranslate_mul_eq, e, ← mul_one U, W_V psK (au _ (m y)) u1, u2, ← finiteAdelicChar_update,
      show upd v 0 (supA u.val) = supA (finitePlaceEmbeddingGL v u).2.val from ext_ev fun w => by
        rw [← SymplecticTransfer.superdiagonalSum_map₂, show (finitePlaceEmbeddingGL v u).2.val.map (ev w) = (cp w (finitePlaceEmbeddingGL v u).2).val from rfl]
        by_cases e : w = v
        · subst e; rw [cp_jF_snd, ev_update_self]
        · rw [localComponent_finiteEmbedding_of_ne₂ e, ev_update_ne e]; simp]
    simp [finiteEmbedding_fst, genericUnipotentCharacter]
end LocalHarmonicAnalysis.Ms
