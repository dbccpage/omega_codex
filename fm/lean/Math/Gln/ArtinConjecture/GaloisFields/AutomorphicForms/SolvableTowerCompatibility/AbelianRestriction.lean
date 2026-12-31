import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.UnramifiedComparison
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.RanksAndTraces
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.AbelianParameterLocalExtension
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.EL
open LocalCorrespondence (lf WD)

section loc
variable {x : LocalCorrespondence.LF}

theorem tr_cast {n m : ℕ} (h : n = m) (V : WD x n) : (h ▸ V : WD x m).tr = V.tr := by subst h; rfl

theorem abel_cast {n m : ℕ} (h : n = m) (V : WD x n) : Abel (h ▸ V : WD x m) ↔ Abel V := by
  subst h; rfl

theorem conj_eq {n : ℕ} (X : GL (Fin n) ℂ) {A B : LocalCorrespondence.Mat n} (h : A * X.val = X.val * B) :
    A = X.val * B * (X⁻¹).val := by
  calc A = A * X.val * (X⁻¹).val := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    _ = X.val * B * (X⁻¹).val := by rw [h]

theorem conj_inv {n : ℕ} (X : GL (Fin n) ℂ) {A B : LocalCorrespondence.Mat n} (h : A * X.val = X.val * B) :
    B * (X⁻¹).val = (X⁻¹).val * A := by
  rw [conj_eq X h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

theorem trace_conj {n : ℕ} (X : GL (Fin n) ℂ) (A : LocalCorrespondence.Mat n) : (X.val * A * (X⁻¹).val).trace = A.trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

theorem iso_tr {n : ℕ} {V U : WD x n} (h : V.Iso U) : V.tr = U.tr := by
  obtain ⟨X, -, hX⟩ := h
  funext w
  simp only [WD.tr, conj_eq X (hX w), trace_conj]

theorem tr_one {n : ℕ} (V : WD x n) : V.tr 1 = n := by
  simp [WD.tr, map_one, Matrix.trace_one]

theorem rank_of_tr {n m : ℕ} {V : WD x n} {U : WD x m} (h : V.tr = U.tr) : n = m := by
  have := congrFun h 1
  rw [tr_one, tr_one] at this
  exact_mod_cast this

theorem ker_conj {n : ℕ} (X : GL (Fin n) ℂ) {A B : LocalCorrespondence.Mat n} (h : A * X.val = X.val * B) (y : Fin n → ℂ) :
    B *ᵥ ((X⁻¹).val *ᵥ y) = 0 ↔ A *ᵥ y = 0 := by
  rw [Matrix.mulVec_mulVec, conj_inv X h, ← Matrix.mulVec_mulVec]
  constructor
  · intro h0
    have := congrArg (fun z => X.val *ᵥ z) h0
    simpa [Matrix.mulVec_mulVec, Units.mul_inv] using this
  · intro h0; rw [h0, Matrix.mulVec_zero]

theorem mult_of_tr (ha : WDa) {n m : ℕ} (V : WD x n) (U : WD x m) (h : V.tr = U.tr) (μ : x.W →* ℂˣ) :
    mult V μ = mult U μ := by
  obtain ⟨hm, g, hg⟩ := (ha x).1 n m V U h
  subst hm
  let e : (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ) := LinearEquiv.ofLinear g.val.mulVecLin (g⁻¹).val.mulVecLin
    (LinearMap.ext fun y => by simp [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Units.mul_inv])
    (LinearMap.ext fun y => by simp [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Units.inv_mul])
  have key : (⨅ w, LinearMap.ker (V.ρ w - (μ w : ℂ) • (1 : LocalCorrespondence.Mat m)).mulVecLin) =
      (⨅ w, LinearMap.ker (U.ρ w - (μ w : ℂ) • (1 : LocalCorrespondence.Mat m)).mulVecLin).map (e : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ)) := by
    ext y
    rw [Submodule.mem_map_equiv, Submodule.mem_iInf, Submodule.mem_iInf]
    refine forall_congr' fun w => ?_
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
    have hw : (V.ρ w - (μ w : ℂ) • (1 : LocalCorrespondence.Mat m)) * g.val = g.val * (U.ρ w - (μ w : ℂ) • (1 : LocalCorrespondence.Mat m)) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, hg w]; simp
    exact (ker_conj g hw y).symm
  unfold mult
  rw [key, LinearEquiv.finrank_map_eq]

theorem abel_of_tr (ha : WDa) {n m : ℕ} {V : WD x n} {U : WD x m} (h : V.tr = U.tr) (hU : Abel U) : Abel V := by
  obtain ⟨hm, g, hg⟩ := (ha x).1 n m V U h
  subst hm
  intro w w'
  rw [conj_eq g (hg w), conj_eq g (hg w')]
  have := hU w w'
  simp only [Matrix.mul_assoc] at this ⊢
  rw [← Matrix.mul_assoc (g⁻¹).val g.val, Units.inv_mul, Matrix.one_mul,
    ← Matrix.mul_assoc (g⁻¹).val g.val, Units.inv_mul, Matrix.one_mul, ← Matrix.mul_assoc (U.ρ w), this,
    Matrix.mul_assoc]

variable {y : LocalCorrespondence.LF}
theorem res_tr {n : ℕ} {e : LocalCorrespondence.Ext x y} {V : WD x n} {U : WD y n} (h : WD.IsRes e V U) {w' : y.W} {w : x.W}
    (hw : e.Im w' w) : U.tr w' = V.tr w := by
  obtain ⟨X, -, hX⟩ := h
  simp only [WD.tr, conj_eq X (hX w' w hw), trace_conj]

theorem abel_res {n : ℕ} {e : LocalCorrespondence.Ext x y} {V : WD x n} {U : WD y n} (h : WD.IsRes e V U)
    (hI : ∀ w', ∃ w, e.Im w' w) (hV : Abel V) : Abel U := by
  obtain ⟨X, -, hX⟩ := h
  intro a b
  obtain ⟨a', ha⟩ := hI a
  obtain ⟨b', hb⟩ := hI b
  rw [conj_eq X (hX a a' ha), conj_eq X (hX b b' hb)]
  have := hV a' b'
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (X⁻¹).val X.val, Units.inv_mul, Matrix.one_mul,
    ← Matrix.mul_assoc (X⁻¹).val X.val, Units.inv_mul, Matrix.one_mul, ← Matrix.mul_assoc (V.ρ a'), this,
    Matrix.mul_assoc]
end loc

section fam
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
variable {F : Type} [Field F] [NumberField F]

theorem finite_trace_eq_of_family_iso {φ ψ : Fam F} (h : IsLocallyIsomorphicFamily φ ψ) (v : RamanujanSelberg.Pl F) : (φ.fin v).tr = (ψ.fin v).tr := by
  obtain ⟨-, hn, hv⟩ := h
  rw [← iso_tr (hv v), tr_cast]

theorem form_tr (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hOE : OpsEx) (hC : Comp) {f : RamanujanSelberg.Form F} {φ ψ : Fam F} (hf : Sph f.φ) (hφ : OfForm r f φ)
    (hψ : OfForm r f ψ) (v : RamanujanSelberg.Pl F) : (φ.fin v).tr = (ψ.fin v).tr := by
  have e := fun g η => ((hOE a ε r hL F F).2.2.2.2.2 g η)
  obtain ⟨-, hu⟩ := hC a ε r hL F (single f) fun _ => hf
  obtain ⟨-, -, -, hI⟩ := hu φ ((e f φ).2 hφ)
  obtain ⟨-, hn, hv⟩ := hI ψ ((e f ψ).2 hψ)
  rw [← iso_tr (hv v), tr_cast]

theorem sum_tr (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hOE : OpsEx) (hC : Comp) {S : RamanujanSelberg.RealIsobaricSum F} {X : Fam F} (hX : OfSum r S X)
    (hU : S.Unitary) (hS : ∀ i, Sph (S.f i).φ) (θ : Fin S.r → Fam F) (hθ : ∀ i, OfForm r (S.f i) (θ i))
    (v : RamanujanSelberg.Pl F) : (X.fin v).tr = ∑ i, ((θ i).fin v).tr := by
  obtain ⟨θ', hθ', hs, -⟩ := hX
  rw [(hR.2.2.1 (lf v) S.r X.n (fun i => (θ' i).n) (fun i => (θ' i).fin v) (fun i => (S.x i : ℂ)) (X.fin v) (hs v)).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hU i, form_tr hL hOE hC (hS i) (hθ' i) (hθ i) v]
  funext w
  simp [LocalCorrespondence.LF.nrm]

theorem res_tr_fam {K : Type} [Field K] [NumberField K] [Algebra F K] {φ : Fam F} {φ' : Fam K} (h : Res φ φ')
    (w : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (lf (w.under (𝓞 F))) (lf w)) (he : e.Over) {x' : (lf w).W} {x : (lf (w.under (𝓞 F))).W}
    (hx : e.Im x' x) : (φ'.fin w).tr x' = (φ.fin (w.under (𝓞 F))).tr x := by
  obtain ⟨hn, hr, -⟩ := h
  rw [res_tr (hr w e he) hx, tr_cast]

theorem res_eq (hS : LocalCorrespondence.LocalDataNonempty) {K : Type} [Field K] [NumberField K] [Algebra F K] {φ ψ : Fam F} {φ' ψ' : Fam K}
    (h : Res φ φ') (h' : Res ψ ψ') (w : RamanujanSelberg.Pl K)
    (ht : (φ.fin (w.under (𝓞 F))).tr = (ψ.fin (w.under (𝓞 F))).tr) : (φ'.fin w).tr = (ψ'.fin w).tr := by
  obtain ⟨e, he⟩ := hS.2.2 F K w
  funext x'
  obtain ⟨x, hx, -⟩ := hS.2.1 _ _ e x'
  rw [res_tr_fam h w e he hx, res_tr_fam h' w e he hx, ht]

theorem res_abel (hS : LocalCorrespondence.LocalDataNonempty) {K : Type} [Field K] [NumberField K] [Algebra F K] {φ : Fam F} {φ' : Fam K}
    (h : Res φ φ') (w : RamanujanSelberg.Pl K) (hA : Abel (φ.fin (w.under (𝓞 F)))) : Abel (φ'.fin w) := by
  obtain ⟨e, he⟩ := hS.2.2 F K w
  obtain ⟨hn, hr, -⟩ := h
  refine abel_res (hr w e he) (fun w' => (hS.2.1 _ _ e w').exists) ?_
  exact (abel_cast hn _).2 hA
end fam
end ArtinGaloisProofs.AbelianParameterLocalExtension
