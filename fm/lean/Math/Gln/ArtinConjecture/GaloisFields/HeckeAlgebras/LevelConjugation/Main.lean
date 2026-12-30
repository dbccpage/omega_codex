import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LevelConjugation.OperatorInvariance
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Matrix Filter Topology NumberField
open scoped Classical
namespace ArtinGaloisProofs.StandardLevelReduction
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open ArtinSoluble.L.Op
open ArtinSoluble.Z.K (cob)

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem norm_det_eq_one_of_mem_maximalCompact₄ {w : RamanujanSelberg.Pl K} {k : GL (Fin N) (w.adicCompletion K)} (hk : k ∈ RamanujanSelberg.KO w N) :
    ‖k.val.det‖ = 1 :=
  SymplecticTransfer.norm_det_integralGLSubgroup ((SetLike.ext_iff.1 RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL _).1 hk)

theorem adet_mul_conj_mul_of_mem_KO (a d v v' : FiniteAdelicGeneralLinear₂ K N) (hv : ∀ w, cpt w v ∈ RamanujanSelberg.KO w N) (hv' : ∀ w, cpt w v' ∈ RamanujanSelberg.KO w N) :
    adet (v * (a⁻¹ * d * a) * v') = adet d := by
  refine finprod_congr fun w => ?_
  simp only [map_mul, Units.val_mul, Matrix.det_mul, norm_mul, norm_det_eq_one_of_mem_maximalCompact₄ (hv w), norm_det_eq_one_of_mem_maximalCompact₄ (hv' w),
    one_mul, mul_one]
  rw [mul_right_comm, ← norm_mul, ← Matrix.det_mul, ← Units.val_mul, map_inv, inv_mul_cancel, Units.val_one,
    Matrix.det_one, norm_one, one_mul]

theorem phi_conj (a : FiniteAdelicGeneralLinear₂ K N) {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {φ : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) → ℂ}
    (hφ : ∀ u ∈ U, ∀ x, φ (x * u.val) = φ x ∧ φ (u.val * x) = φ x) {d v v' : FiniteAdelicGeneralLinear₂ K N}
    (hv : v ∈ cj a U) (hv' : v' ∈ cj a U) :
    φ (matrixConj a (v * (a⁻¹ * d * a) * v').val) = φ d.val := by
  show φ (a.val * (v * (a⁻¹ * d * a) * v').val * (a⁻¹).val) = _
  rw [← Units.val_mul, ← Units.val_mul,
    show a * (v * (a⁻¹ * d * a) * v') * a⁻¹ = (a * v * a⁻¹) * d * (a * v' * a⁻¹) by group,
    Units.val_mul, (hφ _ ((mem_conjLevel_iff a U).1 hv') _).1, Units.val_mul, (hφ _ ((mem_conjLevel_iff a U).1 hv) _).2]

theorem inner_sum (a : FiniteAdelicGeneralLinear₂ K N) {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {δ : Type} [Fintype δ] [DecidableEq δ]
    {V : GL (Fin N) K →* Matrix δ δ ℂ} {η : AdelicCochain K N ℂ δ} (hη : IsComplexCochain V U η)
    (d : DoubleCoset.Quotient (U : Set (FiniteAdelicGeneralLinear₂ K N)) U) :
    (trI a fun t b => ∑ᶠ (x : FiniteAdelicGeneralLinear₂ K N ⧸ cj a U)
        (_ : DoubleCoset.mk (cj a U) (cj a U) x.out = dEquiv a U d), tr a η t (b * x.out)) =
      fun t b => ∑ᶠ (x : FiniteAdelicGeneralLinear₂ K N ⧸ U) (_ : DoubleCoset.mk U U x.out = d), η t (b * x.out) := by
  funext t b
  show ∑ᶠ (x : FiniteAdelicGeneralLinear₂ K N ⧸ cj a U) (_ : DoubleCoset.mk (cj a U) (cj a U) x.out = dEquiv a U d),
    η t (b * a * x.out * a⁻¹) = _
  rw [← finsum_comp_equiv (qEquiv a U)]
  refine finsum_congr fun x => ?_
  obtain ⟨v, hv, e⟩ := qEquiv_out a U x
  have e1 : DoubleCoset.mk (cj a U) (cj a U) (qEquiv a U x).out = dEquiv a U (DoubleCoset.mk U U x.out) := by
    rw [dEquiv_mk, e]
    refine ((CompatibilityTheory.DoubleCoset.eq (cj a U) (cj a U) _ _).2 ⟨1, one_mem _, v, hv, ?_⟩).symm
    rw [one_mul]
  rw [e1, e, show b * a * (a⁻¹ * x.out * a * v) * a⁻¹ = b * x.out * (a * v * a⁻¹) by group,
    hη.right _ ((mem_conjLevel_iff a U).1 hv), (dEquiv a U).apply_eq_iff_eq]

end ArtinGaloisProofs.StandardLevelReduction

open ArtinGaloisProofs.StandardLevelReduction ArtinSoluble.L.Op in
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂) in
theorem ArtinGalois.HeckeEigenStandardLevel.rightTrans_holds : ArtinGalois.HeckeEigenStandardLevel.RightTrans := by
  unfold ArtinGalois.HeckeEigenStandardLevel.RightTrans
  intro hconj K _ _ N 𝔣 hN hf hstd E _ _ e Φ hΦ
  obtain ⟨ε, hε⟩ := hstd E e Φ hΦ
  refine ⟨ε, fun 𝒱 k hk U hU φ hloc hcs hinv hdet c β hc hβ hcc hsp hth hβ0 f η hw hη ξ hξ => ?_⟩
  obtain ⟨a, ha⟩ := hconj K N U hU.isOpen hU.compact
  have hstdV : ∀ v ∈ cj a U, ∀ w : RamanujanSelberg.Pl K, cpt w v ∈ RamanujanSelberg.KO w N := by
    intro v hv w
    have h := ha _ ((mem_conjLevel_iff a U).1 hv) w
    rwa [show a⁻¹ * (a * v * a⁻¹) * a = v by group] at h
  let φ' : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) → ℂ := fun x => φ (matrixConj a x)
  have hinv' : ∀ v ∈ cj a U, ∀ x, φ' (x * v.val) = φ' x ∧ φ' (v.val * x) = φ' x := by
    intro v hv x
    constructor
    · show φ (a.val * (x * v.val) * (a⁻¹).val) = φ (a.val * x * (a⁻¹).val)
      rw [← (hinv _ ((mem_conjLevel_iff a U).1 hv) (a.val * x * (a⁻¹).val)).1]
      simp [Units.val_mul, mul_assoc]
    · show φ (a.val * (v.val * x) * (a⁻¹).val) = φ (a.val * x * (a⁻¹).val)
      rw [← (hinv _ ((mem_conjLevel_iff a U).1 hv) (a.val * x * (a⁻¹).val)).2]
      simp [Units.val_mul, mul_assoc]
  have hdet' : ∀ x, x.det = 0 → φ' x = 0 := fun x hx => hdet _ (by
    show (a.val * x * (a⁻¹).val).det = 0
    simp [Matrix.det_mul, hx])
  let c' : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d) := fun t b b' => c t (b * a⁻¹) (b' * a⁻¹)
  let β' : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d) := fun t b b' => β t (b * a⁻¹) (b' * a⁻¹)
  have hcc' : ArtinSoluble.Z.K.cob c' = 0 := by
    funext t b b'
    show ArtinSoluble.Z.K.cob (fun t b b' => c t (b * a⁻¹) (b' * a⁻¹)) t b b' = 0
    rw [ArtinSoluble.Z.K.cob_apply, ArtinSoluble.Z.K.cob_apply, ← ArtinSoluble.Z.K.cob_apply, ← ArtinSoluble.Z.K.cob_apply, hcc]
    rfl
  have hsp' : ∀ t, ¬ Spans (t.map Prod.snd) → c' t = 0 := fun t ht => by
    funext b b'
    show c t (b * a⁻¹) (b' * a⁻¹) = 0
    rw [hsp t ht]; rfl
  have hth' : ∀ t, t.length = top K N → c' t = theta e Φ 𝒱 k φ' t + ArtinSoluble.Z.K.cob β' t := by
    intro t ht
    funext b b'
    show c t (b * a⁻¹) (b' * a⁻¹) = theta e Φ 𝒱 k φ' t b b' + ArtinSoluble.Z.K.cob (fun t b b' => β t (b * a⁻¹) (b' * a⁻¹)) t b b'
    rw [hth t ht, ArtinSoluble.Z.K.cob_apply, ArtinSoluble.Z.K.cob_apply, ← ArtinSoluble.Z.K.cob_apply, ← ArtinSoluble.Z.K.cob_apply]
    show theta e Φ 𝒱 k φ t (b * a⁻¹) (b' * a⁻¹) + _ = _
    congr 1
    have hl : (fun l : GL (Fin N) K => φ ((b * a⁻¹)⁻¹ * iK K N l * (b' * a⁻¹)).val) =
        fun l => φ' (b⁻¹ * iK K N l * b').val := by
      funext l
      show _ = φ (a.val * (b⁻¹ * iK K N l * b').val * (a⁻¹).val)
      rw [← Units.val_mul, ← Units.val_mul,
        show a * (b⁻¹ * iK K N l * b') * a⁻¹ = (b * a⁻¹)⁻¹ * iK K N l * (b' * a⁻¹) by group]
    unfold theta
    rw [hl]
  have hβ0' : β' [] = 0 := by funext b b'; show β [] (b * a⁻¹) (b' * a⁻¹) = 0; rw [hβ0]; rfl
  obtain ⟨F, r, hF, hsum, hval⟩ := hε 𝒱 k hk (cj a U) (isNeat_conj_level a hU) hstdV φ'
    (hloc.comp_continuous (matrixConj a).continuous) (hcs.comp_homeomorph (matrixConj a)) hinv' hdet'
    c' β' (isAbsoluteCochain_conjLevel hc) (isAbsoluteCochain_conjLevel hβ) hcc' hsp' hth' hβ0' f (tr a η) hw (class_tr hU.isOpen hη)
    (ξ.comp (trI a)) (fun θ hθ => by rw [LinearMap.comp_apply, ← coboundary_transportInv]; exact hξ _ (isCochain_transportInv hθ))
  refine ⟨F, r, hF, fun s hs => ?_, ?_⟩
  · have h := hsum s hs
    rw [← (dEquiv a U).hasSum_iff] at h
    refine h.congr_fun fun d => ?_
    simp only [Function.comp_apply, LinearMap.comp_apply]
    obtain ⟨v, hv, v', hv', hd⟩ := dEquiv_out a U d
    rw [inner_sum a hη.mem d, hd, adet_mul_conj_mul_of_mem_KO a _ _ _ (hstdV v hv) (hstdV v' hv')]
    show _ = _ * φ (matrixConj a _) * _
    rw [phi_conj a hinv hv hv']
  · rw [← hval]
    exact (cap_shift hf a hU hc hcc hsp hη.mem hη.closed hη.deg ξ hξ).symm
