import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.Realisation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ActionAndMeasure
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z4phi
open ArtinGalois.Z ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

abbrev IsCMType₃ (Φ : Finset (K →+* ℂ)) : Prop := ∀ σ, σ ∈ Φ ↔ (starRingEnd ℂ).comp σ ∉ Φ

section types
variable {Φ Ψ : Finset (K →+* ℂ)} (h : IsCMType₃ Φ) (h' : IsCMType₃ Ψ)

theorem conj_comp_conj_comp (σ : K →+* ℂ) : (starRingEnd ℂ).comp ((starRingEnd ℂ).comp σ) = σ :=
  RingHom.ext fun x => Complex.conj_conj _

def tau (s : Ψ) : Φ :=
  if m : s.1 ∈ Φ then ⟨s.1, m⟩
  else ⟨(starRingEnd ℂ).comp s.1, by_contra fun k => m ((h s.1).2 k)⟩

theorem tau_mem (h' : IsCMType₃ Ψ) (s : Ψ) : (tau h s).1 ∈ Ψ ↔ s.1 ∈ Φ := by
  unfold tau
  split
  next m => simp [m, s.2]
  next m => simp [m, (h' s.1).1 s.2]

theorem tau_tau (s : Ψ) : tau h' (tau h s) = s := by
  apply Subtype.ext
  by_cases m : s.1 ∈ Φ
  · have hm := (tau_mem h h' s).2 m
    simp only [tau, dif_pos m, dif_pos hm]
    simp [s.2]
  · have k := (h' s.1).1 s.2
    simp only [tau, dif_neg m]
    simp [k, conj_comp_conj_comp]

def tauEquiv₂ : Ψ ≃ Φ := ⟨tau h, tau h', tau_tau h h', tau_tau h' h⟩

def ec (p : Ψ × Fin N × Fin N) : Φ × Fin N × Fin N :=
  if p.1.1 ∈ Φ then (tau h p.1, p.2.1, p.2.2) else (tau h p.1, p.2.2, p.2.1)

theorem conjIndex_conjIndex (p : Ψ × Fin N × Fin N) : ec h' (ec h p) = p := by
  obtain ⟨s, a, b⟩ := p
  by_cases m : s.1 ∈ Φ
  · simp [ec, m, tau_mem h h' s, tau_tau h h' s]
  · simp [ec, m, tau_mem h h' s, tau_tau h h' s]

def ecE : Ψ × Fin N × Fin N ≃ Φ × Fin N × Fin N := ⟨ec h, ec h', conjIndex_conjIndex h h', conjIndex_conjIndex h' h⟩

def sgn {d d' : ℕ} (o : Fin d ≃ Φ × Fin N × Fin N) (o' : Fin d' ≃ Ψ × Fin N × Fin N) : ℤˣ :=
  Equiv.Perm.sign ((o'.trans ((ecE h h').trans o.symm)).trans
    (finCongr (Fin.equiv_iff_eq.1 ⟨o'.trans ((ecE h h').trans o.symm)⟩).symm))

def cj (Φ : Finset (K →+* ℂ)) (s : Ψ) : ℂ →+* ℂ := if s.1 ∈ Φ then RingHom.id ℂ else starRingEnd ℂ

theorem conjOrId_re (s : Ψ) (z : ℂ) : (cj Φ s z).re = z.re := by unfold cj; split <;> simp

theorem conjOrId_star (s : Ψ) (z : ℂ) : cj Φ s (star z) = star (cj Φ s z) := by unfold cj; split <;> simp

theorem conjOrId_comp_tau (s : Ψ) : (cj Φ s).comp (tau h s).1 = s.1 := by
  by_cases m : s.1 ∈ Φ
  · simp [cj, tau, m]
  · simp [cj, tau, m, conj_comp_conj_comp]

end types

variable (X Y : Setup K N)

def phi : X.H ≃ₗ[ℝ] Y.H where
  toFun x s a b := x (ec X.typ (s, a, b)).1 (ec X.typ (s, a, b)).2.1 (ec X.typ (s, a, b)).2.2
  invFun x s a b := x (ec Y.typ (s, a, b)).1 (ec Y.typ (s, a, b)).2.1 (ec Y.typ (s, a, b)).2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by funext s a b; simp [conjIndex_conjIndex Y.typ X.typ]
  right_inv x := by funext s a b; simp [conjIndex_conjIndex X.typ Y.typ]

theorem phi_symm (x : Y.H) : (phi X Y).symm x = phi Y X x := rfl

theorem phi_phi (x : X.H) : phi Y X (phi X Y x) = x := (phi X Y).symm_apply_apply x

theorem phi_cont : Continuous (phi X Y) := (phi X Y).toLinearMap.continuous_of_finiteDimensional

theorem hm_phi_eq_map_conj (x : X.H) (s : Y.Φ) : hm (phi X Y x s) = (hm (x (tau X.typ s))).map (cj X.Φ s) := by
  have e : phi X Y x s = fun a b => if s.1 ∈ X.Φ then x (tau X.typ s) a b else x (tau X.typ s) b a := by
    funext a b; by_cases m : s.1 ∈ X.Φ <;> simp [phi, ec, m]
  rw [e]
  by_cases m : s.1 ∈ X.Φ
  · simp [cj, m]
  · ext a b
    apply Complex.ext <;> simp [hm, cj, m, map_ofNat] <;> ring

theorem phi_cone' {x : X.H} (hx : x ∈ X.cone) : phi X Y x ∈ Y.cone := fun s => by
  rw [hm_phi_eq_map_conj]
  by_cases m : s.1 ∈ X.Φ
  · simpa [cj, m] using hx (tau X.typ s)
  · have e : (hm (x (tau X.typ s))).map (cj X.Φ s) = (hm (x (tau X.typ s)))ᵀ := by
      ext a b
      have := congrFun (congrFun (ArtinGaloisProofs.z6quo.isHermitian_hm₂ (x (tau X.typ s))) b) a
      simpa [cj, m] using this
    rw [e]; exact (hx _).transpose

theorem phi_cone (x : X.H) : phi X Y x ∈ Y.cone ↔ x ∈ X.cone :=
  ⟨fun h => phi_phi X Y x ▸ phi_cone' Y X h, phi_cone' X Y⟩

theorem detProduct_phi_eq (x : X.H) : Y.detProduct₂ (phi X Y x) = X.detProduct₂ x := by
  unfold Setup.detProduct₂
  refine Fintype.prod_equiv (tauEquiv₂ X.typ Y.typ) _ _ fun s => ?_
  rw [hm_phi_eq_map_conj, ← RingHom.mapMatrix_apply, ← RingHom.map_det, conjOrId_re]
  rfl

theorem emb_map (g : Matrix (Fin N) (Fin N) K) (s : Y.Φ) :
    (g.map (tau X.typ s).1).map (cj X.Φ s) = g.map s.1 := by
  ext a b; exact RingHom.congr_fun (conjOrId_comp_tau X.typ s) (g a b)

theorem phi_act (g : GL (Fin N) K) (x : X.H) : phi X Y (X.act g x) = Y.act g (phi X Y x) := by
  funext s
  rw [← ArtinGaloisProofs.z6quo.realCoords_hermitianMatrix (phi X Y (X.act g x) s), ← ArtinGaloisProofs.z6quo.realCoords_hermitianMatrix (Y.act g (phi X Y x) s)]
  congr 1
  rw [hm_phi_eq_map_conj, ArtinGaloisProofs.z6quo.hermitianMatrix_act₄, ArtinGaloisProofs.z6quo.hermitianMatrix_act₄, hm_phi_eq_map_conj, Matrix.map_mul, Matrix.map_mul,
    emb_map X Y, conjTranspose_map (f := cj X.Φ s) (fun z => conjOrId_star s z), emb_map X Y]

theorem vectorLength_phi_eq (x : X.H) (v : Fin N → K) : Y.columnLength (phi X Y x) v = X.columnLength x v := by
  unfold Setup.columnLength
  refine Fintype.sum_equiv (tauEquiv₂ X.typ Y.typ) _ _ fun s => ?_
  show _ = (star (fun i => (tau X.typ s).1 (v i)) ⬝ᵥ
    ((hm (x (tau X.typ s)))⁻¹ *ᵥ fun i => (tau X.typ s).1 (v i))).re
  refine Eq.trans ?_ (conjOrId_re (Φ := X.Φ) s _)
  rw [RingHom.map_dotProduct]
  congr 2
  · funext i
    simp only [Pi.star_apply, Function.comp_apply, conjOrId_star]
    exact congrArg star (RingHom.congr_fun (conjOrId_comp_tau X.typ s) (v i)).symm
  · funext i
    rw [Function.comp_apply, RingHom.map_mulVec, hm_phi_eq_map_conj]
    congr 1
    · rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv']
      ext a b
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_inv₀]
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_adjugate]
      rfl
    · funext j; exact (RingHom.congr_fun (conjOrId_comp_tau X.typ s) (v j)).symm

theorem card_Φ : Fintype.card Y.Φ = Fintype.card X.Φ := Fintype.card_congr (tauEquiv₂ X.typ Y.typ)

section level
variable (hU : X.U = Y.U)

def cosetTransportOfEq (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U := Subgroup.quotientEquivOfEq hU a

theorem out_quotientEquivOfEq {G : Type} [Group G] {H H' : Subgroup G} (h : H = H') (a : G ⧸ H) :
    (Subgroup.quotientEquivOfEq h a).out = a.out := by
  subst h
  congr 1
  induction a using QuotientGroup.induction_on with
  | _ g => rfl

theorem out_qu_eq (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : (cosetTransportOfEq X Y hU a).out = a.out := out_quotientEquivOfEq hU a

theorem qu_quotient_mk (a : FiniteAdelicGeneralLinear₂ K N) : cosetTransportOfEq X Y hU (QuotientGroup.mk a) = QuotientGroup.mk a := rfl

theorem qu_smul_comm (g : FiniteAdelicGeneralLinear₂ K N) (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : cosetTransportOfEq X Y hU (g • a) = g • cosetTransportOfEq X Y hU a := by
  induction a using QuotientGroup.induction_on with
  | _ a => rfl

theorem qu_symm_qu (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : cosetTransportOfEq Y X hU.symm (cosetTransportOfEq X Y hU a) = a := by
  induction a using QuotientGroup.induction_on with
  | _ a => rfl

def wz (z : X.Z) : Y.Z := (phi X Y z.1, cosetTransportOfEq X Y hU z.2)

theorem wz_symm_wz (z : X.Z) : wz Y X hU.symm (wz X Y hU z) = z :=
  Prod.ext (phi_phi X Y z.1) (qu_symm_qu X Y hU z.2)

theorem wz_vact_comm (g : GL (Fin N) K) (z : X.Z) : wz X Y hU (X.vertexAction₂ g z) = Y.vertexAction₂ g (wz X Y hU z) :=
  Prod.ext (phi_act X Y g z.1) (qu_smul_comm X Y hU _ z.2)

theorem m_wz_eq (z : X.Z) : Y.m (wz X Y hU z) = X.m z := by
  simp only [Setup.m, wz, out_qu_eq, detProduct_phi_eq]

theorem scaleFreeLength_wz (z : X.Z) (v : Fin N → K) : Y.scaleFreeLength (wz X Y hU z) v = X.scaleFreeLength z v := by
  simp only [Setup.scaleFreeLength, m_wz_eq, card_Φ X Y]
  simp only [wz, vectorLength_phi_eq]

theorem short_wz_iff (c : ℝ) (z : X.Z) : Y.Short c (wz X Y hU z) ↔ X.Short c z := by
  simp only [Setup.Short, scaleFreeLength_wz]
  simp only [wz, out_qu_eq]

theorem bdc_image_wz (c : ℝ) (s : Finset X.Z) (h : X.Bdc c s) : Y.Bdc c (s.image (wz X Y hU)) := by
  obtain ⟨a, ha, v, hv, hl, hy⟩ := h
  refine ⟨a, ?_, v, hv, hl, ?_⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    show cosetTransportOfEq X Y hU w.2 = _
    rw [ha w hw, qu_quotient_mk]
  · intro y hy'
    have e : ((s.image (wz X Y hU)).image Prod.fst : Set Y.H) =
        (phi X Y).toLinearMap '' (s.image Prod.fst : Set X.H) := by
      simp only [Finset.coe_image, Set.image_image]
      rfl
    rw [e, ← LinearMap.image_convexHull] at hy'
    obtain ⟨y, hy₁, rfl⟩ := hy'
    have := hy y hy₁
    rw [← scaleFreeLength_wz X Y hU (y, QuotientGroup.mk a) v] at this
    exact this

end level
end ArtinGaloisProofs.z4phi
