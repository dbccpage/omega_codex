import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.PluckerVectors.LocalFreeness
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.PluckerVectors.PureVectors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.ModelDeterminant
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.AbsolutelyIrreducible
noncomputable section
namespace ArtinSoluble.L.Rep.Vec
open Matrix Lines IsLocalRing
variable {p : ℕ} {K : LimitField p} {A A' R R' k k' ν ι κ : Type} [CommRing A] [CommRing R] [Algebra A R] [CommRing A'] [CommRing R']
  [Algebra A' R'] [Field k] [Algebra A k] [Field k'] [Algebra A' k'] [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {S T Z : Set (Place p)} {Q : ι → Marked p} {W W' : MatRep K.toSubgroup ν R} {ℓ ℓ' : ι → ν → R} {r n : ℕ} {w : Place p}
  {P : Matrix ν ν R}

theorem det_eq (M : GModel A W T Z κ) (c) : M.det c = (fromRows M.B (of fun k => row (fun g => M.u (M.z, g • M.z)) (c k))).det := rfl

theorem det_congr (hZ : IsStable K Z) (M : GModel A W T Z κ) {c c' : κ → Chain K R ν}
    (H : ∀ (E : Type) [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower A R E], ∀ h ∈ W.Z1 A T E, ∀ k, val R h (c k - c' k) = 0) :
    M.det c = M.det c' := by
  have := H _ _ (IsSymbol.cocycle ((M.presents _).mapsTo (RowCoker.rel M.B)) (fun g => hZ g g.2) M.mem)
  simp only [val_moduleMulVec] at this
  obtain ⟨U, hU⟩ := DetForm.exists_eq_mul (B := M.B) (A := of fun k => row (fun g => M.u (M.z, g • M.z)) (c k - c' k)) (funext this)
  rw [det_eq M c', ← DetForm.det_add_mul _ _ U, ← hU, det_eq]
  congr 2; ext; simp

theorem det_smul (M : GModel A W T Z κ) (t : κ → R) (c : κ → Chain K R ν) : (M.det fun k => t k • c k) = (∏ k, t k) * M.det c := by
  rw [show ∏ k, t k = ∏ k, Sum.elim (1 : Fin M.n → R) t k by simp, det_eq, det_eq, ← det_mul_column]
  congr 1; ext (i | i) j <;> simp

theorem exists_num_alt (M : GModel A W T Z (κ ⊕ ι)) (Q ℓ J) : ∃ Y : Chain K R ν [⋀^κ]→ₗ[R] R, ∀ c, Y c = M.num Q ℓ c J := by
  obtain ⟨Y, hY⟩ := exists_alt (fun i j => M.B i j) fun i =>
    row (K := K) (fun g => M.u (M.z, g • M.z)) (.single (inK _ (if i ∈ J then (Q i).φ else (Q i).τ)) (ℓ i))
  refine ⟨Y.compLinearMap (row fun g => M.u (M.z, g • M.z)), fun c => (hY _).trans (congrArg detRowAlternating ?_)⟩
  ext (i | i | i) j <;> rfl

theorem num_sum (M : GModel A W T Z (Fin r ⊕ ι)) (e : Fin n → Chain K R ν) (a : Matrix (Fin r) (Fin n) R) :
    (M.num Q ℓ fun i => ∑ t, a i t • e t) = ∑ I, plucker₂ a I • M.num Q ℓ (e ∘ I) := funext fun J => by
  obtain ⟨Y, hY⟩ := exists_num_alt M Q ℓ J
  simp only [Finset.sum_apply, Pi.smul_apply, ← hY, alt_sum]

theorem indep_mem {κ : Type} [DecidableEq κ] {e : κ → Chain K R ν} (h : Indep A W e) (i) : e i ∈ cycles W :=
  h.elim fun _ h => Submodule.subset_span ⟨_, h.1 i⟩

theorem isCycle_map {c} (h : IsCycle W w c) (φ : (ν → R) →+ ν → R') {W' : MatRep K.toSubgroup ν R'} (e : ∀ g a, φ (a ᵥ* W g) = φ a ᵥ* W' g) :
    IsCycle W' w (c.mapRange φ φ.map_zero) :=
  ⟨fun g hg => h.mem g (Finsupp.support_mapRange hg), by
    rw [Finsupp.sum_mapRange_index (by simp)]
    simpa only [map_finsuppSum, vecMul_sub, vecMul_one, map_sub, e, map_zero] using congrArg φ h.zero⟩

theorem isCycle_ringHom {c} (h : IsCycle W w c) (f : R →+* R') : IsCycle (W.map f) w (Chain.map f c) :=
  isCycle_map h (f.toAddMonoidHom.compLeft ν) fun _ _ => funext (f.map_vecMul _ _)

theorem line_unique {φ : Matrix ν ν R} {l l'} (h : IsLineMat 1 φ l 0 0) (h' : IsLineMat 1 φ l' 0 0) : ∃ t : R, IsUnit t ∧ l' = t • l := by
  obtain ⟨e, he, u⟩ := h.exists_unit
  obtain ⟨e', he', -⟩ := h'.exists_unit
  have : l' = (l' ⬝ᵥ e) • l := vecMul_injective_of_isUnit u (by
    simp [vecMul_add, vecMul_sub, smul_vecMul, h.vecMul_φ, h'.vecMul_φ, vecMul_vecMulVec, he])
  rw [this, smul_dotProduct] at he'
  exact ⟨_, .of_mul_eq_one _ he', this⟩

theorem inv_map {W : MatRep K.toSubgroup ν k} (f : k →+* k') (h : localInv W.lin w = ⊥) : localInv (W.map f).lin w = ⊥ := by
  algebraize [f]
  refine bot_unique fun x hx => funext fun i => (Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_
  refine congrFun (h.le (x := fun i => φ (x i)) fun g hg => funext fun i => ?_) i
  exact (map_matVec φ (W g) x i).symm.trans (congrArg φ (congrFun (hx g hg) i))

theorem inv_conj (hP : IsUnit P) (e : ∀ g, W' g * P = P * W g) (h : localInv W'.lin w = ⊥) : localInv W.lin w = ⊥ :=
  bot_unique fun x hx => mulVec_injective_of_isUnit hP (Eq.trans (h.le fun g hg => by
    rw [MatRep.lin_apply, mulVec_mulVec, e, ← mulVec_mulVec]; exact congrArg _ (hx g hg)) (mulVec_zero _).symm)

theorem conj_symm {P : (Matrix ν ν R)ˣ} (e : ∀ g, W' g * P.1 = P.1 * W g) (g) : W g * P⁻¹.1 = P⁻¹.1 * W' g :=
  (SemiconjBy.units_inv_symm_left (e g).symm).symm

theorem irreducible {W : MatRep K.toSubgroup ν k} (h : Submodule.span k (Set.range W) = ⊤) (f : k →+* R) : (Det.of (W.map f)).Irreducible := by
  have : (Det.of W).Irreducible := fun m hm =>
    (Det.irreducibleAt_of_span (r := W) (G₀ := ⊤) (Det.map_of W (.id k)) (by simpa)).mono le_rfl (m.eq_bot_of_prime.trans_le bot_le)
  exact Det.map_of W f ▸ this.map f

def mulR (P : Matrix ν ν R) : Chain K R ν →ₗ[R] Chain K R ν := Finsupp.mapRange.linearMap P.vecMulLinear

theorem mulR_mem (e : ∀ g, W' g * P = P * W g) {c} (h : c ∈ cycles W') : mulR P c ∈ cycles W :=
  (show cycles W' ≤ (cycles W).comap (mulR P) from Submodule.span_le.2 fun _ ⟨v, hv, h⟩ =>
    Submodule.subset_span ⟨v, hv, isCycle_map h P.vecMulLinear.toAddMonoidHom (by simp [e])⟩) h

theorem exists_conj (hP : IsUnit P) (e : ∀ g, W' g * P = P * W g) (M : GModel A W T Z κ) :
    ∃ M' : GModel A W' T Z κ, ∀ c, M'.det c = M.det fun k => mulR P (c k) := by
  obtain ⟨P, rfl⟩ := hP
  refine ⟨⟨M.z, M.mem, M.n, M.B, fun t => P.1 * M.u t, fun E _ _ _ _ => ?_⟩, fun c => ?_⟩
  · have key {W W' : MatRep K.toSubgroup ν R} {P : Matrix ν ν R} (e : ∀ g, W' g * P = P * W g) :
        Set.MapsTo (fun (b : Place p × Place p → ν → E) t => mvec P (b t)) (W.H1 A T Z E) (W'.H1 A T Z E) := fun b hb =>
      IsSymbol.map hb ((matVecLin E P).restrictScalars A) (by simp [← matVec_mul, e])
    simp only [matVec_mul]
    refine (Set.InvOn.bijOn ⟨fun _ _ => ?_, fun _ _ => ?_⟩ (key e) (key (conj_symm e))).comp (M.presents E) <;>
      simp only [← matVec_mul, Units.inv_mul, Units.mul_inv, matVec_one]
  · simp [GModel.det, mulR, Finsupp.sum_mapRange_index]

theorem stable_tame (h : IsLevel K S) : IsStable K (S \ pPlaces p) := fun g hg w hw =>
  ⟨h.stable g hg w hw.1, fun a => hw.2 (by simpa using (isLevel_pPlaces K.toSubgroup).stable _ (inv_mem hg) _ a)⟩

variable [Fact p.Prime]

theorem forms_conj_le (hS : IsLevel K S) (hP : IsUnit P) (e : ∀ g, W' g * P = P * W g) (hℓ : ∀ i, IsLineMat 1 (W (inK K (Q i).φ)) (ℓ i) 0 0)
    (hℓ' : ∀ i, IsLineMat 1 (W' (inK K (Q i).φ)) (ℓ' i) 0 0) : forms A W S Q ℓ ⊆ forms A W' S Q ℓ' := by
  rintro _ ⟨M, c, hc, rfl⟩
  obtain ⟨M₁, h1⟩ := exists_conj hP e M
  obtain ⟨P, rfl⟩ := hP
  have := fun i => (hℓ' i).conj P.mul_inv
  simp only [mul_assoc, e, Units.inv_mul_cancel_left, mul_one, Units.inv_mul] at this
  choose t ut ht using fun i => line_unique (this i) (hℓ i)
  obtain ⟨M₂, h2⟩ := PluckerModels.exists_mul (stable_tame hS) M₁ (v := ∏ k, Sum.elim (1 : Fin (half K ν) → R) t k)
    (by simpa [IsUnit.prod_univ_iff] using ut)
  refine ⟨M₂, _, fun k => mulR_mem (conj_symm e) (hc k), funext fun J => ?_⟩
  rw [GModel.num, GModel.num, h2, h1, ← det_smul]
  congr 1
  funext i
  cases i
  · ext1; simp [mulR, -coe_units_inv]
  · simp [mulR, ht]

theorem forms_conj (hS : IsLevel K S) (hP : IsUnit P) (e : ∀ g, W' g * P = P * W g) (hℓ : ∀ i, IsLineMat 1 (W (inK K (Q i).φ)) (ℓ i) 0 0)
    (hℓ' : ∀ i, IsLineMat 1 (W' (inK K (Q i).φ)) (ℓ' i) 0 0) : forms A W' S Q ℓ' = forms A W S Q ℓ :=
  (forms_conj_le hS hP.unit⁻¹.isUnit (conj_symm (P := hP.unit) e) hℓ' hℓ).antisymm (forms_conj_le hS hP e hℓ hℓ')

theorem regular_conj (h : Regular A W S) (hP : IsUnit P) (e : ∀ g, W' g * P = P * W g) : Regular A W' S := by
  obtain ⟨P, rfl⟩ := hP
  let φ := LinearMap.mulLeftRight R (P.1, P⁻¹.1)
  have E (g) : φ (W g) = W' g := Units.mul_inv_eq_iff_eq_mul P |>.2 (e g).symm
  refine { h with
    rep := ⟨h.rep.p_mem, fun i j => ?_, fun g hg => P.isUnit.mul_right_cancel (by simp [e, h.rep.unr g hg])⟩
    spans := ?_
    inv := fun w hw => ⟨inv_conj P⁻¹.isUnit (conj_symm e) (h.inv w hw).1,
      inv_conj ((isUnit_transpose _).2 P.isUnit) (fun g => ?_) (h.inv w hw).2⟩ }
  · exact (((h.rep.cont.isCont.map (φ.restrictScalars A)).congr E).apply i).apply j
  · rw [← show φ ∘ W = W' from funext E, Set.range_comp, Submodule.span_image, h.spans]
    exact top_unique fun x _ => ⟨P⁻¹.1 * x * P.1, trivial, by simp [φ, mul_assoc, -coe_units_inv]⟩
  · simp only [MatRep.tate_apply, Matrix.smul_mul, Matrix.mul_smul, ← transpose_mul, e]

variable [CA.IsCNL A] [CA.IsCNL A'] (j : A →+* A') [IsLocalHom j]

theorem isRep_map (h : W.IsRep A S) (f : R →+* R') (hf : ∀ a, f (algebraMap A R a) = algebraMap A' R' (j a)) :
    (W.map f).IsRep A' S ∧ (W.map f).tate A' = (W.tate A).map f := by
  algebraize [j, f, f.comp (algebraMap A R)]
  have : IsScalarTower A A' R' := .of_algebraMap_eq hf
  have : IsLocalHom (algebraMap A A') := ‹IsLocalHom j›
  exact ⟨(h.base R').extend A', ((h.base R').tate_extend A').trans (MatRep.tate_base R')⟩

theorem regular_map {W : MatRep K.toSubgroup ν k} (h : Regular A W S) (f : k →+* k')
    (hf : ∀ a, f (algebraMap A k a) = algebraMap A' k' (j a)) : Regular A' (W.map f) S :=
  have a := isRep_map j h.rep f hf
  ⟨h.odd, h.complex, h.level, h.tame, a.1, (irreducible h.spans f).span_eq_top,
    fun w hw => ⟨inv_map f (h.inv w hw).1, a.2 ▸ inv_map f (h.inv w hw).2⟩⟩

end ArtinSoluble.L.Rep.Vec
