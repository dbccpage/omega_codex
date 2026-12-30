import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.GammaProductStatement
import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.UnramifiedZeta
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.TensorDualSum
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.DualTwistLFactor
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.AutZ
variable {x : LF} {n : ℕ}

theorem detOn_conj (f : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (A B : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ a, f (A.mulVecLin a) = B.mulVecLin (f a)) (S : Submodule ℂ (Fin n → ℂ)) :
    detOn A S = detOn B (S.map f.toLinearMap) := by
  have e : (∀ a ∈ S, A.mulVecLin a ∈ S) ↔
      ∀ a ∈ S.map f.toLinearMap, B.mulVecLin a ∈ S.map f.toLinearMap := by
    constructor
    · rintro hA _ ⟨a, ha, rfl⟩
      exact ⟨_, hA a ha, h a⟩
    · intro hB a ha
      obtain ⟨b, hb, he⟩ := hB _ ⟨a, ha, rfl⟩
      have : b = A.mulVecLin a := f.injective (he.trans (h a).symm)
      exact this ▸ hb
  unfold detOn
  by_cases hA : ∀ a ∈ S, A.mulVecLin a ∈ S
  · rw [dif_pos hA, dif_pos (e.1 hA), ← LinearMap.det_conj _ (f.submoduleMap S)]
    refine congrArg LinearMap.det (LinearMap.ext fun b => Subtype.ext ?_)
    show f (A.mulVecLin ((f.submoduleMap S).symm b : S)) = B.mulVecLin b
    rw [h]
    congr 1
    exact f.apply_symm_apply _
  · rw [dif_neg hA, dif_neg (mt e.2 hA)]

theorem iso_of_dual (L : LL) {σ τ τ' : Irr x n} (h : σ.IsDual τ) (h' : σ.IsDual τ') : τ.Iso τ' :=
  (L.h.2.2.inj x n τ τ').2 (ArtinGaloisProofs.LocalParameterResInd.dual_uniq (L.h.2.2.dual x n σ τ h) (L.h.2.2.dual x n σ τ' h'))

theorem exists_ne (σ : Irr x n) : ∃ a : σ.V, a ≠ 0 := by
  by_contra h
  push Not at h
  have := σ.irr
  have : Subsingleton σ.V := ⟨fun a b => (h a).trans (h b).symm⟩
  exact absurd (bot_ne_top (α := Subrepresentation σ.π)) (fun hne => hne (Subrepresentation.ext (Subsingleton.elim _ _)))

def Bar (σ : Irr x n) : Type := σ.V

instance (σ : Irr x n) : AddCommGroup (Bar σ) := σ.addCommGroup₂

instance (σ : Irr x n) : Module ℂ (Bar σ) := Module.compHom σ.V (starRingEnd ℂ)

def conjugateRepresentation (σ : Irr x n) : Representation ℂ (x.G n) (Bar σ) where
  toFun g :=
    { toFun := fun a => σ.π g a
      map_add' := (σ.π g).map_add
      map_smul' := fun c a => (σ.π g).map_smul (conj c) a }
  map_one' := LinearMap.ext fun a => LinearMap.congr_fun (map_one σ.π) a
  map_mul' g h := LinearMap.ext fun a => LinearMap.congr_fun (map_mul σ.π g h) a

def conjugateIrreducible (σ : Irr x n) : Irr x n where
  V := Bar σ
  π := conjugateRepresentation σ
  smooth := σ.smooth
  irr := by
    let e : Subrepresentation σ.π ≃o Subrepresentation (conjugateRepresentation σ) :=
      { toFun := fun W => ⟨{ carrier := (W.toSubmodule : Set σ.V)
                             add_mem' := W.toSubmodule.add_mem
                             zero_mem' := W.toSubmodule.zero_mem
                             smul_mem' := fun c a ha => W.toSubmodule.smul_mem (conj c) ha },
            fun g a ha => W.apply_mem_toSubmodule g ha⟩
        invFun := fun W => ⟨{ carrier := (W.toSubmodule : Set (Bar σ))
                              add_mem' := W.toSubmodule.add_mem
                              zero_mem' := W.toSubmodule.zero_mem
                              smul_mem' := fun c a ha => by
                                have := W.toSubmodule.smul_mem (conj c) (x := (a : Bar σ)) ha
                                change (conj (conj c) • (a : σ.V)) ∈ _ at this
                                rwa [Complex.conj_conj] at this },
            fun g a ha => W.apply_mem_toSubmodule g ha⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have := σ.irr
    exact (e.isSimpleOrder_iff).1 this

theorem dual_props (L : LL) {σ τ : Irr x n} {B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ} (hU : ArtinGalois.TDbl.Unitary σ) (hG : σ.Generic)
    (hI : ArtinGalois.TDbl.IsInvariantPairing σ τ B) (hB : B ≠ 0) : ArtinGalois.TDbl.Unitary τ ∧ τ.Generic := by
  obtain ⟨h, hsym, hpos, hinv⟩ := hU
  let hb : σ.V →ₗ[ℂ] (conjugateIrreducible σ).V →ₗ[ℂ] ℂ :=
    { toFun := fun u =>
        { toFun := fun v => h (v : σ.V) u
          map_add' := fun v w => LinearMap.congr_fun (h.map_add (v : σ.V) (w : σ.V)) u
          map_smul' := fun c v => (LinearMap.congr_fun (h.map_smulₛₗ (conj c) (v : σ.V)) u).trans (by
            rw [Complex.conj_conj]; rfl) }
      map_add' := fun u w => LinearMap.ext fun v => (h (v : σ.V)).map_add u w
      map_smul' := fun c u => LinearMap.ext fun v => (h (v : σ.V)).map_smul c u }
  obtain ⟨a, ha⟩ := exists_ne σ
  have hd : σ.IsDual (conjugateIrreducible σ) := ⟨hb, fun h0 => by
      have h1 : h a a = 0 := LinearMap.congr_fun (LinearMap.congr_fun h0 a) (a : Bar σ)
      have := hpos a ha
      simp [h1] at this,
    fun g u v => hinv g (v : σ.V) u⟩
  obtain ⟨e, he⟩ := iso_of_dual L ⟨B, hB, hI⟩ hd
  let f : τ.V → σ.V := fun b => e b
  have f0 : ∀ b, b ≠ 0 → f b ≠ 0 := fun b hb hf => hb (e.map_eq_zero_iff.1 hf)
  have add_pow_frobenius : ∀ b b', f (b + b') = f b + f b' := fun b b' => e.map_add b b'
  have fsm : ∀ (c : ℂ) b, f (c • b) = conj c • f b := fun c b => e.map_smul c b
  have fπ : ∀ g b, f (τ.π g b) = σ.π g (f b) := fun g b => by
    have := he g b
    simp only [MonoidHom.one_apply, Units.val_one, one_smul] at this
    exact this.symm
  constructor
  · refine ⟨LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun u v => conj (h (f u) (f v))) ?_ ?_ ?_ ?_, ?_, ?_, ?_⟩
    · intro u u' v; simp [add_pow_frobenius]
    · intro c u v; simp [fsm, LinearMap.map_smulₛₗ]
    · intro u v v'; simp [add_pow_frobenius]
    · intro c u v; simp [fsm]
    · intro u v
      simp only [LinearMap.mk₂'ₛₗ_apply]
      rw [hsym (f u) (f v)]
      rfl
    · intro u hu
      simp only [LinearMap.mk₂'ₛₗ_apply, Complex.conj_re]
      exact hpos _ (f0 u hu)
    · intro g u v
      simp only [LinearMap.mk₂'ₛₗ_apply, fπ, hinv]
  · intro ψ hc hne
    have hne' : ψ⁻¹ ≠ 1 := fun he' => hne (inv_eq_one.1 he')
    have hc' : Continuous (ψ⁻¹ : AddChar x.K Circle) := by
      show Continuous fun a : x.K => ψ (-a)
      exact hc.comp continuous_neg
    obtain ⟨W, ⟨Λ, b₀, hΛ, rfl⟩, hW⟩ := hG ψ⁻¹ hc' hne'
    let Λ' : τ.V →ₗ[ℂ] ℂ :=
      { toFun := fun b => conj (Λ (f b))
        map_add' := fun b b' => by simp [add_pow_frobenius]
        map_smul' := fun c b => by simp [fsm] }
    refine ⟨fun g => Λ' (τ.π g (e.symm (b₀ : Bar σ))), ⟨Λ', e.symm (b₀ : Bar σ), fun u h1 h2 b => ?_, rfl⟩, fun h0 => hW (funext fun g => ?_)⟩
    · show conj (Λ (f (τ.π u b))) = _ * conj (Λ (f b))
      rw [fπ, hΛ u h1 h2, map_mul]
      congr 1
      rw [AddChar.inv_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.conj_conj]
    · have := congrFun h0 g
      simp only [Pi.zero_apply] at this ⊢
      change conj (Λ (f (τ.π g (e.symm (b₀ : Bar σ))))) = 0 at this
      rw [fπ, show f (e.symm (b₀ : Bar σ)) = b₀ from e.apply_symm_apply _] at this
      simpa using this

theorem pair_inv {σ τ ρ : Irr x n} {B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ} {χ' : x.Kˣ →* ℂˣ}
    (hI : ArtinGalois.TDbl.IsInvariantPairing σ τ B) (e : σ.V ≃ₗ[ℂ] ρ.V)
    (he : ∀ g u, ρ.π g (e u) = (χ' (GeneralLinearGroup.det g) : ℂ) • e (σ.π g u)) (g : x.G n) (u : ρ.V) (v : τ.V) :
    B (e.symm (ρ.π g u)) ((((χ' (GeneralLinearGroup.det g))⁻¹ : ℂˣ) : ℂ) • τ.π g v) = B (e.symm u) v := by
  have h1 : e.symm (ρ.π g u) = (χ' (GeneralLinearGroup.det g) : ℂ) • σ.π g (e.symm u) := by
    conv_lhs => rw [← e.apply_symm_apply u, he, map_smul, e.symm_apply_apply]
  rw [h1, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  exact (Units.inv_mul_cancel_left _ _).trans (hI g (e.symm u) v)

theorem twist_dual (L : LL) {σ τ ρ ρ₁ ρ' : Irr x n} {B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ} {ν χ' : x.Kˣ →* ℂˣ}
    (hI : ArtinGalois.TDbl.IsInvariantPairing σ τ B) (hB : B ≠ 0) (hu : ∀ t : x.Kˣ, ‖(t : x.K)‖ = 1 → χ' t = 1)
    (hT : σ.IsDetCharacterTwist χ' ρ) (hD : ArtinGalois.TDbl.DualAbs ρ ρ₁ ρ' ν) : τ.IsDetCharacterTwist (ν * χ'⁻¹) ρ' := by
  obtain ⟨e, he⟩ := hT
  obtain ⟨h1, -, e2, he2⟩ := hD
  let c : x.G n →* ℂˣ := (χ'.comp GeneralLinearGroup.det)⁻¹
  have hc : ∀ g : x.G n, ‖g.val.det‖ = 1 → c g = 1 := fun g hg => by
    show (χ' (GeneralLinearGroup.det g))⁻¹ = 1
    rw [hu (GeneralLinearGroup.det g) hg, inv_one]
  let τ' := ArtinGaloisProofs.UnramifiedTwistZeta.twI τ c hc
  let B' : ρ.V →ₗ[ℂ] τ'.V →ₗ[ℂ] ℂ := B.comp e.symm.toLinearMap
  have hd : ρ.IsDual τ' := ⟨B', fun h0 => hB (LinearMap.ext fun u => by
      have h2 : B (e.symm (e u)) = 0 := LinearMap.congr_fun h0 (e u)
      rwa [e.symm_apply_apply] at h2), fun g u v => pair_inv hI e he g u v⟩
  obtain ⟨e1, he1⟩ := iso_of_dual L hd h1
  let E : τ.V ≃ₗ[ℂ] ρ₁.V := e1
  have hE : ∀ g (u : τ.V), ρ₁.π g (E u) = (((χ' (GeneralLinearGroup.det g))⁻¹ : ℂˣ) : ℂ) • E (τ.π g u) := fun g u => by
    refine (he1 g u).trans ?_
    show ((1 : ℂˣ) : ℂ) • E ((((χ' (GeneralLinearGroup.det g))⁻¹ : ℂˣ) : ℂ) • τ.π g u) = _
    rw [Units.val_one, one_smul, map_smul]
  refine ⟨E.trans e2, fun g u => ?_⟩
  show ρ'.π g (e2 (E u)) = _
  rw [he2, hE, map_smul, smul_smul]
  rfl

theorem inverseLFactor_one_eq_twist_zero (L : LL) {ρ₁ ρ' : Irr x n} {ν : x.Kˣ →* ℂˣ} (hν : ∀ t, (ν t : ℂ) = (‖(t : x.K)‖ : ℂ))
    (hT : ρ₁.IsDetCharacterTwist ν ρ') (Φ : x.W) (hΦ : deg Φ = -1) :
    (L.r x n ρ₁).WeilDeligneLFactorInv Φ 1 = (L.r x n ρ').WeilDeligneLFactorInv Φ 0 := by
  have hc : Continuous ν := ArtinGaloisProofs.UnramifiedTwistZeta.cont_unr ν fun t ht => Units.ext (by rw [hν, ht]; simp)
  obtain ⟨X, hN, hρ⟩ := L.h.2.2.tw x n ρ₁ ρ' ν hc hT
  set V := L.r x n ρ₁
  set U := L.r x n ρ'
  have ha : ∀ w, (ν (L.a x w) : ℂ) = (x.q : ℂ) ^ deg w := fun w => by
    rw [hν, (L.h.1 x).2.1 w]; push_cast; rfl
  let f : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofLinear X.val.mulVecLin (X⁻¹).val.mulVecLin
    (LinearMap.ext fun a => by simp [Matrix.mulVec_mulVec])
    (LinearMap.ext fun a => by simp [Matrix.mulVec_mulVec])
  have hf : ∀ a, f a = X.val *ᵥ a := fun a => rfl
  have cρ : ∀ w a, U.ρ w *ᵥ f a = ((x.q : ℂ) ^ deg w) • f (V.ρ w *ᵥ a) := fun w a => by
    rw [hf, hf, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hρ, ha, Matrix.smul_mulVec]
  have cN : ∀ a, f (V.N *ᵥ a) = U.N *ᵥ f a := fun a => by
    rw [hf, hf, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hN]
  have e1 : U.inv = V.inv.map f.toLinearMap := by
    ext a
    obtain ⟨b, rfl⟩ := f.surjective a
    rw [Submodule.mem_map_equiv, f.symm_apply_apply]
    simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero]
    exact forall₂_congr fun w hw => by rw [cρ, hw, zpow_zero, one_smul, f.injective.eq_iff]
  have e2 : U.inertiaInvariantsKerMonodromy = V.inertiaInvariantsKerMonodromy.map f.toLinearMap := by
    ext a
    obtain ⟨b, rfl⟩ := f.surjective a
    rw [Submodule.mem_map_equiv, f.symm_apply_apply]
    simp only [WD.inertiaInvariantsKerMonodromy, Submodule.mem_inf, e1, Submodule.mem_map_equiv, f.symm_apply_apply, LinearMap.mem_ker,
      Matrix.mulVecLin_apply, ← cN, f.map_eq_zero_iff]
  show detOn _ V.inertiaInvariantsKerMonodromy = detOn _ U.inertiaInvariantsKerMonodromy
  rw [e2]
  refine detOn_conj f _ _ (fun a => ?_) _
  show f ((1 - (x.q : ℂ) ^ (-(1 : ℂ)) • V.ρ Φ) *ᵥ a) = (1 - (x.q : ℂ) ^ (-(0 : ℂ)) • U.ρ Φ) *ᵥ f a
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    map_sub, map_smul, cρ, hΦ, neg_zero, Complex.cpow_zero, one_smul, Complex.cpow_neg, Complex.cpow_one, _root_.zpow_neg_one]

end ArtinGaloisProofs.DualTwistLFactor
