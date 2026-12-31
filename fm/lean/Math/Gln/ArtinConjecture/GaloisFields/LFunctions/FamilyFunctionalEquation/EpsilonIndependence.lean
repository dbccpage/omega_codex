import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyFunctionalEquation.Statement
set_option autoImplicit false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open NumberField
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TensorFunctionalEquation
def StandardAdditiveCharacterUnique : Prop := ∀ (k : Type) [Field k] [NumberField k] (D D' : ∀ v : RamanujanSelberg.Pl k, LocalCorrespondence.Ms (LocalCorrespondence.lf v)),
  ArtinGalois.Par.StdPsi D → ArtinGalois.Par.StdPsi D' → ∀ v, (D v).ψ = (D' v).ψ
end ArtinGaloisProofs.TensorFunctionalEquation

namespace ArtinGaloisProofs.TensorFunctionalEquation
open LocalCorrespondence LocalCorrespondence.LF Matrix
variable {x : LocalCorrespondence.LF} {m n : ℕ}

theorem detOn_congr {A B : Mat n} {T : Submodule ℂ (Fin n → ℂ)} (h : ∀ v ∈ T, A.mulVecLin v = B.mulVecLin v) :
    detOn A T = detOn B T := by
  unfold detOn
  by_cases hA : ∀ v ∈ T, A.mulVecLin v ∈ T
  · have hB : ∀ v ∈ T, B.mulVecLin v ∈ T := fun v hv => h v hv ▸ hA v hv
    rw [dif_pos hA, dif_pos hB]
    congr 1
    ext v
    exact congrFun (h v v.2) _
  · rw [dif_neg hA, dif_neg (fun hB => hA fun v hv => (h v hv).symm ▸ hB v hv)]

theorem eps_phi (ε : EpsilonFactorFunction) (V : WD x n) {Φ Φ' : x.W} (h : deg Φ = -1) (h' : deg Φ' = -1) (ψ : AddChar x.K Circle)
    (s : ℂ) : V.eps ε Φ ψ s = V.eps ε Φ' ψ s := by
  have h0 : deg (Φ'⁻¹ * Φ) = 0 := by simp [deg] at h h' ⊢; omega
  have key : ∀ v ∈ V.inv, V.ρ Φ *ᵥ v = V.ρ Φ' *ᵥ v := by
    intro v hv
    simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hv
    conv_lhs => rw [show Φ = Φ' * (Φ'⁻¹ * Φ) by group, map_mul, ← Matrix.mulVec_mulVec, hv _ h0]
  unfold LocalCorrespondence.WD.eps
  rw [detOn_congr (T := V.inv) (B := -(x.q : ℂ) ^ (-s) • V.ρ Φ') (fun v hv => by simp [Matrix.smul_mulVec, key v hv]),
    detOn_congr (T := V.inertiaInvariantsKerMonodromy) (B := -(x.q : ℂ) ^ (-s) • V.ρ Φ') (fun v hv => by simp [Matrix.smul_mulVec, key v hv.1])]

theorem detOn_conj (f : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (A B : Mat n)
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

theorem iso_eps {V U : WD x n} (h : V.Iso U) (Φ : x.W) (ε : LocalCorrespondence.EpsilonFactorFunction) (ψ : AddChar x.K Circle) (s : ℂ) :
    V.eps ε Φ ψ s = U.eps ε Φ ψ s := by
  obtain ⟨X, hN, hρ⟩ := h
  let f : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofLinear X.val.mulVecLin (X⁻¹).val.mulVecLin
    (LinearMap.ext fun a => by simp [Matrix.mulVec_mulVec])
    (LinearMap.ext fun a => by simp [Matrix.mulVec_mulVec])
  have hf : ∀ a, f a = X.val *ᵥ a := fun a => rfl
  have cρ : ∀ w a, f (V.ρ w *ᵥ a) = U.ρ w *ᵥ f a := fun w a => by
    rw [hf, hf, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hρ]
  have cN : ∀ a, f (V.N *ᵥ a) = U.N *ᵥ f a := fun a => by
    rw [hf, hf, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hN]
  have e1 : U.inv = V.inv.map f.toLinearMap := by
    ext a
    obtain ⟨b, rfl⟩ := f.surjective a
    rw [Submodule.mem_map_equiv, f.symm_apply_apply]
    simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero, ← cρ, f.injective.eq_iff]
  have e2 : U.inertiaInvariantsKerMonodromy = V.inertiaInvariantsKerMonodromy.map f.toLinearMap := by
    ext a
    obtain ⟨b, rfl⟩ := f.surjective a
    rw [Submodule.mem_map_equiv, f.symm_apply_apply]
    simp only [WD.inertiaInvariantsKerMonodromy, Submodule.mem_inf, e1, Submodule.mem_map_equiv, f.symm_apply_apply, LinearMap.mem_ker,
      Matrix.mulVecLin_apply, ← cN, f.map_eq_zero_iff]
  have c : ∀ (t : ℂ) a, f ((t • V.ρ Φ).mulVecLin a) = (t • U.ρ Φ).mulVecLin (f a) := fun t a => by
    show f ((t • V.ρ Φ) *ᵥ a) = (t • U.ρ Φ) *ᵥ f a
    simp only [Matrix.smul_mulVec, map_smul, cρ]
  have ht : V.tr = U.tr := by
    funext w
    show (V.ρ w).trace = (U.ρ w).trace
    rw [← Matrix.trace_units_conj X (V.ρ w), ← hρ w, mul_assoc, Units.mul_inv, mul_one]
  rw [WD.eps, WD.eps, ht, e1, e2, detOn_conj f _ _ (c _), detOn_conj f _ _ (c _)]

theorem q_ne (x : LF) : (x.q : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 fun e => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
theorem deg_mul' (a b : x.W) : deg (a * b) = deg a + deg b := rfl
theorem deg_one' : deg (1 : x.W) = 0 := rfl
theorem nrm_mul (s : ℂ) (a b : x.W) : nrm s (a * b) = nrm s a * nrm s b := by
  unfold nrm
  rw [deg_mul', ← Complex.cpow_add _ _ (q_ne x)]
  congr 1
  push_cast
  ring
theorem nrm_one (s : ℂ) : nrm s (1 : x.W) = 1 := by simp [nrm, deg_one']
def twH (ρ : x.W →* Mat n) (s : ℂ) : x.W →* Mat n where
  toFun w := nrm s w • ρ w
  map_one' := by simp [nrm_one]
  map_mul' a b := by rw [map_mul, nrm_mul, smul_mul_smul_comm]
def weilDegreeHom₉ (x : LF) : x.W →* Multiplicative ℤ := (MonoidHom.snd _ _).comp x.W.subtype
theorem open_deg (x : LF) : IsOpen (((weilDegreeHom₉ x).ker : Subgroup x.W) : Set x.W) := by
  have : Continuous (weilDegreeHom₉ x) := continuous_snd.comp continuous_subtype_val
  have h := (isOpen_discrete ({1} : Set (Multiplicative ℤ))).preimage this
  convert h using 1
  ext w
  exact MonoidHom.mem_ker
theorem open_tw (ρ : x.W →* Mat n) (s : ℂ) (h : IsOpen {w | ρ w = 1}) : IsOpen {w | twH ρ s w = 1} := by
  have h0 : IsOpen ((ρ.ker ⊓ (weilDegreeHom₉ x).ker : Subgroup x.W) : Set x.W) := by
    rw [Subgroup.coe_inf]
    exact IsOpen.inter h (open_deg x)
  have h1 : (ρ.ker ⊓ (weilDegreeHom₉ x).ker : Subgroup x.W) ≤ (twH ρ s).ker := by
    intro w hw
    have a : ρ w = 1 := hw.1
    have b : deg w = 0 := congrArg Multiplicative.toAdd hw.2
    show nrm s w • ρ w = 1
    simp [a, nrm, b]
  exact Subgroup.isOpen_mono h1 h0
def twistWeilDeligne₃ (V : WD x n) (s : ℂ) : WD x n where
  ρ := twH V.ρ s
  N := V.N
  smooth := open_tw _ _ V.smooth
  nil := V.nil
  rel w := by
    show (nrm s w • V.ρ w) * V.N = nrm 1 w • (V.N * (nrm s w • V.ρ w))
    rw [smul_mul_assoc, V.rel w, mul_smul_comm, smul_comm]
  ss w := by
    show Module.End.IsSemisimple (nrm s w • V.ρ w).mulVecLin
    have : (nrm s w • V.ρ w).mulVecLin = nrm s w • (V.ρ w).mulVecLin := by
      ext1; simp
    rw [this]
    exact Module.End.IsSemisimple_smul _ (V.ss w)
theorem tr_tw (V : WD x n) (s : ℂ) : (twistWeilDeligne₃ V s).tr = V.tr * nrm s := by
  funext w
  show (nrm s w • V.ρ w).trace = (V.ρ w).trace * nrm s w
  rw [Matrix.trace_smul, smul_eq_mul, mul_comm]

theorem eps_eps (hllc : LocalCorrespondence.LLC) {a a' : LocalCorrespondence.ArtinMapFamily} {ε ε' : LocalCorrespondence.EpsilonFactorFunction} {r r' : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (hL' : LocalCorrespondence.IsLocalLanglandsData a' ε' r') (V : WD x n) (Φ : x.W) (D : LocalCorrespondence.Ms x) (s : ℂ) : V.eps ε Φ D.ψ s = V.eps ε' Φ D.ψ s := by
  have ha : a' = a := hllc.2.2.2.1 a' a hL'.1 hL.1
  subst ha
  have h := hllc.2.2.2.2.1 a' ε ε' hL.1 hL.2.1 hL'.2.1 x D n (twistWeilDeligne₃ V s)
  rw [tr_tw] at h
  unfold LocalCorrespondence.WD.eps
  rw [h]

theorem iso_refl' (V : WD x n) : V.Iso V := ⟨1, by simp, fun w => by simp⟩
theorem iso_trans' {V U T : WD x n} (h : V.Iso U) (h' : U.Iso T) : V.Iso T :=
  (ArtinGaloisProofs.LocalParameterResInd.iso_iff _ _).2 (((ArtinGaloisProofs.LocalParameterResInd.iso_iff _ _).1 h).trans ((ArtinGaloisProofs.LocalParameterResInd.iso_iff _ _).1 h'))
theorem iso_symm' {V U : WD x n} (h : V.Iso U) : U.Iso V :=
  (ArtinGaloisProofs.LocalParameterResInd.iso_iff _ _).2 ((ArtinGaloisProofs.LocalParameterResInd.iso_iff _ _).1 h).symm

theorem cast_key {n1 n2 n3 : ℕ} (e1 : n1 = n2) (e2 : n1 = n3) (A : WD x n2) (B : WD x n3) (P Q : WD x n1 → Prop)
    (H1 : ∀ V, P V ↔ (e1 ▸ V).Iso A) (H2 : ∀ V, Q V ↔ (e2 ▸ V).Iso B) (hPQ : ∀ V, P V → Q V) :
    ((e1.symm.trans e2) ▸ A).Iso B := by
  subst e1; subst e2; exact (H2 A).1 (hPQ A ((H1 A).2 (iso_refl' A)))

theorem tensor_iso_of_iso {n n' m' l l' : ℕ} {m : ℕ} (V : WD x n) (W : WD x n') (V' : WD x m) (W' : WD x m') (U : WD x l)
    (U' : WD x l') (en : n = n') (em : m = m') (hV : (en ▸ V).Iso W) (hV' : (em ▸ V').Iso W')
    (hT : V.IsTensorProductWD V' U) (hT' : W.IsTensorProductWD W' U') : ∃ el : l = l', (el ▸ U).Iso U' := by
  subst en; subst em
  have el : l = l' := hT.1.trans hT'.1.symm
  subst el
  refine ⟨rfl, ?_⟩
  have h1 : W.IsTensorProductWD V' U := ArtinGaloisProofs.LocalParameterResInd.isTensor_congr hV (iso_refl' U) hT
  have h2 : W'.IsTensorProductWD W U := ArtinGaloisProofs.LocalParameterResInd.isTensor_congr hV' (iso_refl' U) (ArtinGaloisProofs.LocalParameterResInd.isTensor_symm₂ h1)
  exact ArtinGaloisProofs.LocalParameterResInd.isTensor_unique₂ (ArtinGaloisProofs.LocalParameterResInd.isTensor_symm₂ h2) hT'

theorem eps_cast {l l' : ℕ} (el : l = l') (U : WD x l) (ε : LocalCorrespondence.EpsilonFactorFunction) (Φ : x.W) (ψ : AddChar x.K Circle) (s : ℂ) :
    (el ▸ U : WD x l').eps ε Φ ψ s = U.eps ε Φ ψ s := by
  subst el; rfl

theorem par_iso (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hllc : LocalCorrespondence.LLC) {k : Type} [Field k] [NumberField k] {a a' : LocalCorrespondence.ArtinMapFamily}
    {ε ε' : LocalCorrespondence.EpsilonFactorFunction} {r r' : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hL' : LocalCorrespondence.IsLocalLanglandsData a' ε' r') (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ)
    {φ φ' : ArtinGalois.Par.Fam k} (h1 : ArtinGalois.Par.OfForm r f φ) (h2 : ArtinGalois.Par.OfForm r' f φ') (v : RamanujanSelberg.Pl k) :
    ∃ e : φ.n = φ'.n, (e ▸ φ.fin v).Iso (φ'.fin v) := by
  obtain ⟨e1, H1⟩ := (hT.compF a ε r hL k f hf).2.2 φ h1
  obtain ⟨e2, H2⟩ := (hT.compF a' ε' r' hL' k f hf).2.2 φ' h2
  refine ⟨e1.symm.trans e2, cast_key e1 e2 (φ.fin v) (φ'.fin v) _ _ (H1 v) (H2 v) fun V hV => ?_⟩
  obtain ⟨σ, hσ, hi⟩ := hV
  exact ⟨σ, hσ, iso_trans' (iso_symm' (hllc.2.2.2.2.2.1 a ε r a' ε' r' hL hL' _ _ σ)) hi⟩

theorem epsIndep_of (hU : ArtinGaloisProofs.TensorFunctionalEquation.StandardAdditiveCharacterUnique) : ArtinGaloisProofs.TensorFunctionalEquation.EpsIndep := by
  intro hP k _ _ f g hf hg a ε r φ ψ η D Φ a' ε' r' φ' ψ' η' D' Φ' hL h1 h2 h3 hD hΦ hL' h1' h2' h3' hD' hΦ' s
  have hllc : LocalCorrespondence.LLC := hP.1.llc
  apply finprod_congr
  intro v
  obtain ⟨eφ, iφ⟩ := par_iso hP.1 hllc hL hL' f hf h1 h1' v
  obtain ⟨eψ, iψ⟩ := par_iso hP.1 hllc hL hL' g hg h2 h2' v
  obtain ⟨eη, iη⟩ := tensor_iso_of_iso _ _ _ _ _ _ eφ eψ iφ iψ (h3.1 v) (h3'.1 v)
  rw [hU k D D' hD hD' v, eps_eps hllc hL hL', eps_phi ε' _ (hΦ v) (hΦ' v), ← eps_cast eη, iso_eps iη]

end ArtinGaloisProofs.TensorFunctionalEquation
