import Gln.Functoriality.SmallRank.PadicGroups.UnitaryGeneric.CuspidalComponents
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.AdelicProductDensity
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.StrongMultiplicityOne₂ LocalHarmonicAnalysis.GelfandKazhdan
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer (rt IntegralGLSubgroup UniT supA)
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K} {π : Cusp K (Fin n)} {ρ : Rp (GLv (Fin n) v)}
theorem supA_one_eq_zero {A : Type} [CommRing A] : supA (1 : Matrix (Fin n) (Fin n) A) = 0 := by
  unfold supA
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · exact Matrix.one_apply_ne h.1.ne
  · rfl
theorem pjH_jF_mem_and_sA_of_unitriangular {u : GL (Fin n) (Fv K v)} (hu : UniT u) : LocalHarmonicAnalysis.NumberFieldFlath.pjH (finitePlaceEmbeddingGL v u) ∈ AdelicColumnRadical n K 1 ∧
    sA (LocalHarmonicAnalysis.NumberFieldFlath.pjH (finitePlaceEmbeddingGL v u)) = (0, upd v 0 (supA u.val)) := by
  set g := finitePlaceEmbeddingGL (ι := Fin n) v u
  have c : ∀ w a b, ev w (g.2.val a b) = (cp w g.2).val a b := fun _ _ _ => rfl
  have h2 : UniT g.2 := fun a b l => ext_ev fun w => by
    rw [c, ← Matrix.map_apply (f := ev w), Matrix.map_one _ (map_zero _) (map_one _)]
    by_cases e : w = v
    · subst e; rw [cp_jF_snd]; exact hu _ _ l
    · rw [localComponent_finiteEmbedding_of_ne₂ e]; rfl
  have h1 : IsArchimedeanUnitriangular g.1 := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  refine ⟨(uni h1 h2).1, ?_⟩
  have u' : UniT (LocalHarmonicAnalysis.FlathNumberField.jG g) := fun a b l => LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => (h1.1 w a b l).trans (by simp [one_apply, apply_ite (LocalHarmonicAnalysis.FlathNumberField.eR w)]))
    (fun w => (h1.2 w a b l).trans (by simp [one_apply, apply_ite (LocalHarmonicAnalysis.FlathNumberField.eC w)]))
    ((h2 a b l).trans (by simp [one_apply, apply_ite Prod.snd]))
  have e : jH (LocalHarmonicAnalysis.NumberFieldFlath.pjH g) = LocalHarmonicAnalysis.FlathNumberField.jG g := by
    have := AutomorphicRepresentationsGL.normOneProj_coe (mk1 _ u'.det)
    rw [show (mk1 _ u'.det).1 = g from LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self g] at this
    exact (congrArg jH this).trans (jH_mk1_eq_self _ _)
  rw [sA, e]
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_
  · exact (show (supA (LocalHarmonicAnalysis.FlathNumberField.jG g).val).1.1 w = _ from (SymplecticTransfer.superdiagonalSum_map₂ (LocalHarmonicAnalysis.FlathNumberField.eR w) _).symm).trans supA_one_eq_zero
  · exact (show (supA (LocalHarmonicAnalysis.FlathNumberField.jG g).val).1.2 w = _ from (SymplecticTransfer.superdiagonalSum_map₂ (LocalHarmonicAnalysis.FlathNumberField.eC w) _).symm).trans supA_one_eq_zero
  · refine (show (supA (LocalHarmonicAnalysis.FlathNumberField.jG g).val).2 = _ from (SymplecticTransfer.superdiagonalSum_map₂ (RingHom.snd (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) _).symm).trans ?_
    change supA g.2.val = upd v 0 (supA u.val)
    refine ext_ev fun w => ?_
    rw [← SymplecticTransfer.superdiagonalSum_map₂, show g.2.val.map (ev w) = (cp w g.2).val from rfl]
    by_cases e : w = v
    · subst e; rw [cp_jF_snd, ev_update_self]
    · rw [localComponent_finiteEmbedding_of_ne₂ e, ev_update_ne e]; simp [supA_one_eq_zero]
theorem gen_chi (hn : 0 < n) {χ : AddChar (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K) ℂ} (hχ : IsNondegenerateAdeleCharacter χ) {ψv : AddChar (Fv K v) Circle}
    (hv : ∀ x, χ (0, upd v 0 x) = ψv x) (h : π.IsLoc v ρ) : Generic ρ ψv := by
  obtain ⟨g, j, j0, j1, j2⟩ := h
  obtain ⟨⟨s, hs⟩, μ, D, hμ, hD, hσ, -⟩ := π.2
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have c2 := fun φ (h : φ ∈ π.1) => hσ.1 (show res1 φ ∈ π.1.map res1 from ⟨_, h, rfl⟩)
  have au : ∀ φ ∈ π.1, Aut (res1 φ) := fun φ h => ⟨(c2 φ h).1, fun γ => (c2 φ h).2.1 _ (mem_ΓL.2 ⟨γ, rfl⟩)⟩
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 j0
  obtain ⟨a, ha⟩ : ∃ a, AdelicPartialWhittaker χ 1 (res1 (j y)) a ≠ 0 := by
    by_contra! c
    have z := W_inj hχ (au _ (j1 y)) (cuspidal_of_mem_cuspidal_L2 (c2 _ (j1 y))) hn (funext c)
    refine hy (funext fun g => ?_)
    rw [← adelicScalar_mul_normOneProj g, hs _ (j1 y), show j y _ = 0 from congrFun z _]; simp
  let b : GA K (Fin n) := a.1 * (finitePlaceEmbeddingGL v (cp v a.1.2))⁻¹
  have m : ∀ y, rt b (j y) ∈ π.1 := fun y => π.rinv b _ (j1 y)
  have it : ∀ y, IntegrableOn (fun u : AdelicColumnRadical n K 1 => res1 (rt b (j y)) (u.1 * 1) *
      starRingEnd ℂ (χ (sA u.1))) (ColumnRadicalFundamentalDomain n K 1) (νV n K 1) := fun y => (qV 1).integrableOn
    (((au _ (m y)).1.comp (by fun_prop)).mul
      (Complex.continuous_conj.comp (hχ.cont.comp (sA_cont.comp continuous_subtype_val))))
  have e : ∀ (x : G1 K (Fin n)) φ, AdelicPartialWhittaker χ 1 (res1 (rt x.1 φ)) 1 = AdelicPartialWhittaker χ 1 (res1 φ) x := fun x φ => by
    simp [AdelicPartialWhittaker, res1, rt]
  let Λ : ρ.Y →ₗ[ℂ] ℂ :=
    { toFun := fun y => AdelicPartialWhittaker χ 1 (res1 (rt b (j y))) 1
      map_add' := fun x y => by
        refine Eq.trans ?_ (integral_add (it x) (it y))
        simp [AdelicPartialWhittaker, res1, rt, add_mul]
      map_smul' := fun c x => by simp [AdelicPartialWhittaker, res1, rt, mul_assoc, integral_const_mul] }
  have hΛ : ∀ y, Λ y = AdelicPartialWhittaker χ 1 (res1 (rt b (j y))) 1 := fun _ => rfl
  refine Red.gen_iff.2 ⟨Λ, fun z => ha ?_, fun u hu y => ?_⟩
  · have := LinearMap.congr_fun z (ρ.π (cp v a.1.2) y)
    rwa [hΛ, j2, ← rightTranslate_mul_eq, inv_mul_cancel_right, e] at this
  · let U : G1 K (Fin n) := ⟨finitePlaceEmbeddingGL v u, AutomorphicRepresentationsGL.mem_normOneSubgroup.2 (by
      rw [adelicDet_finiteEmbedding, Loc.ideleNorm_localEmbedding, GeneralLinearGroup.val_det_apply, hu.det, norm_one])⟩
    obtain ⟨u1, u2⟩ := pjH_jF_mem_and_sA_of_unitriangular (K := K) hu
    rw [show LocalHarmonicAnalysis.NumberFieldFlath.pjH (finitePlaceEmbeddingGL v u) = U from normOneProj_coe U] at u1 u2
    have cm : b * finitePlaceEmbeddingGL v u = U.1 * b := Prod.ext (by simp [U, finiteEmbedding_fst]) (gl_ext fun w => by
      by_cases e : w = v
      · subst e; simp [b, U, cp_jF_snd]
      · simp [U, localComponent_finiteEmbedding_of_ne₂ e])
    rw [hΛ, hΛ, j2, ← rightTranslate_mul_eq, cm, rightTranslate_mul_eq, e, ← mul_one U, W_V hχ (au _ (m y)) u1, u2, hv]
end UnitaryWhittaker.AdelicProductDensity
