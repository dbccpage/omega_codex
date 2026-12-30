import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.RadiusChange.IntermediatePolyradius.LeibnizExtension

namespace AbsoluteGrothendieck.LeafBundles.RadiusChange

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries

noncomputable section

section Gen

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

theorem trace_map_ringHom₂ (φ : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    (M.map φ).trace = φ M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum]

theorem map_mulVec_comp_eq_of_mulVec_eq (φ : R →+* S) (e : Matrix (Fin n) (Fin n) R) {v : Fin n → R}
    (hv : e.mulVec v = v) : (e.map φ).mulVec (φ ∘ v) = φ ∘ v := by
  funext i
  rw [← RingHom.map_mulVec φ e v i, hv]
  rfl

theorem leibnizExtension_iter (φ : R →+* S) (e : Matrix (Fin n) (Fin n) R) (DA : R →+ R)
    (uA : Fin n → Fin n → R) (DB : S →+ S) (hD : ∀ a, DB (φ a) = φ (DA a))
    (UA : (Fin n → R) →+ (Fin n → R)) (hUA : ∀ w, e.mulVec w = w → UA w = leibnizExtension e DA uA w)
    (hmem : ∀ w, e.mulVec w = w → e.mulVec (UA w) = UA w) (k : ℕ) {w : Fin n → R}
    (hw : e.mulVec w = w) :
    (leibnizExtension (e.map φ) DB (fun j => φ ∘ uA j))^[k] (φ ∘ w) = φ ∘ UA^[k] w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, leibnizExtension_map φ e DA uA DB hD w,
      ← hUA w hw]
    exact ih (hmem w hw)

def subringInclusionHom {A : Type*} [CommRing A] {S T : Subring A} (h : S ≤ T) : S →+* T := Subring.inclusion h

theorem subringInclusionHom_val {A : Type*} [CommRing A] {S T : Subring A} (h : S ≤ T) (x : S) :
    ((subringInclusionHom h x : T) : A) = x := rfl

end Gen

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}

theorem operator_eq_leibnizExtension {ρ : Fin g → ℝ} [Fact (∀ i, 0 < ρ i)] {n m : ℕ} (X : gaussPointOperatorData (C' := C') ρ n m)
    {w : Fin n → polyradiusTateAlgebra C' g ρ} (hw : X.e.mulVec w = w) :
    X.U w = leibnizExtension X.e X.D (fun j => X.U (X.col j)) w := by
  rw [leibnizExtension_apply]
  exact U_formula X hw

def dataAtSmallerPolyradius {rr ρ : Fin g → ℝ} [Fact (∀ i, 0 < rr i)] [Fact (∀ i, 0 < ρ i)] {n m : ℕ}
    (X : gaussPointOperatorData (C' := C') rr n m) (hsub : polyradiusTateAlgebra C' g rr ≤ polyradiusTateAlgebra C' g ρ)
    (D : polyradiusTateAlgebra C' g ρ →+ polyradiusTateAlgebra C' g ρ) (hDleib : ∀ a b, D (a * b) = D a * b + a * D b)
    (hDle : ∀ a, polyradiusGaussNorm ρ (D a : MvPowerSeries (Fin g) C') ≤
      X.ε0 * polyradiusGaussNorm ρ (a : MvPowerSeries (Fin g) C'))
    (hgle : ∀ f ∈ polyradiusTateAlgebra C' g rr, polyradiusGaussNorm ρ f ≤ polyradiusGaussNorm rr f)
    (hD : ∀ a, D (subringInclusionHom hsub a) = subringInclusionHom hsub (X.D a)) :
    gaussPointOperatorData (C' := C') ρ n m where
  e := X.e.map (subringInclusionHom hsub)
  e_idem := by rw [← Matrix.map_mul, X.e_idem]
  e_tr := by rw [trace_map_ringHom₂, X.e_tr, map_natCast]
  D := D
  D_leib := hDleib
  ε0 := X.ε0
  ε0_nn := X.ε0_nn
  ε0_le := X.ε0_le
  D_le := hDle
  U := leibnizExtension (X.e.map (subringInclusionHom hsub)) D (fun j => subringInclusionHom hsub ∘ X.U (X.col j))
  U_mem := fun w _ => leibnizExtension_mem (by rw [← Matrix.map_mul, X.e_idem]) D
    (fun j => map_mulVec_comp_eq_of_mulVec_eq _ X.e (X.U_mem _ (X.col_mem j))) w
  U_leib := fun f _ hw => leibnizExtension_leib _ hDleib _ f hw
  n0 := X.n0
  decay := by
    intro j i
    have h := leibnizExtension_iter (subringInclusionHom hsub) X.e X.D (fun j => X.U (X.col j)) D hD X.U
      (fun w hw => operator_eq_leibnizExtension X hw) (fun w hw => X.U_mem w hw) (X.n0 + 1) (X.col_mem j)
    have hc : (fun l => (X.e.map (subringInclusionHom hsub)) l j) = subringInclusionHom hsub ∘ X.col j := by
      funext l
      rw [Matrix.map_apply]
      rfl
    rw [hc, h, Function.comp_apply, subringInclusionHom_val]
    exact (hgle _ (X.U^[X.n0 + 1] (X.col j) i).2).trans (X.decay j i)

section Y

variable {rr ρ : Fin g → ℝ} [Fact (∀ i, 0 < rr i)] [Fact (∀ i, 0 < ρ i)] {n m : ℕ}
    (X : gaussPointOperatorData (C' := C') rr n m) (hsub : polyradiusTateAlgebra C' g rr ≤ polyradiusTateAlgebra C' g ρ)
    (D : polyradiusTateAlgebra C' g ρ →+ polyradiusTateAlgebra C' g ρ) (hDleib : ∀ a b, D (a * b) = D a * b + a * D b)
    (hDle : ∀ a, polyradiusGaussNorm ρ (D a : MvPowerSeries (Fin g) C') ≤
      X.ε0 * polyradiusGaussNorm ρ (a : MvPowerSeries (Fin g) C'))
    (hgle : ∀ f ∈ polyradiusTateAlgebra C' g rr, polyradiusGaussNorm ρ f ≤ polyradiusGaussNorm rr f)
    (hD : ∀ a, D (subringInclusionHom hsub a) = subringInclusionHom hsub (X.D a))

theorem dataAtSmallerPolyradius_ε0 : (dataAtSmallerPolyradius X hsub D hDleib hDle hgle hD).ε0 = X.ε0 := rfl

theorem dataAtSmallerPolyradius_e (i j : Fin n) :
    ((dataAtSmallerPolyradius X hsub D hDleib hDle hgle hD).e i j : MvPowerSeries (Fin g) C') = X.e i j := by
  show ((X.e.map (subringInclusionHom hsub)) i j : MvPowerSeries (Fin g) C') = X.e i j
  rw [Matrix.map_apply, subringInclusionHom_val]

theorem dataAtSmallerPolyradius_D (f : polyradiusTateAlgebra C' g ρ) : (dataAtSmallerPolyradius X hsub D hDleib hDle hgle hD).D f = D f := rfl

theorem dataAtSmallerPolyradius_U_col (j i : Fin n) :
    ((dataAtSmallerPolyradius X hsub D hDleib hDle hgle hD).U ((dataAtSmallerPolyradius X hsub D hDleib hDle hgle hD).col j) i :
      MvPowerSeries (Fin g) C') = X.U (X.col j) i := by
  have h := leibnizExtension_iter (subringInclusionHom hsub) X.e X.D (fun j => X.U (X.col j)) D hD X.U
    (fun w hw => operator_eq_leibnizExtension X hw) (fun w hw => X.U_mem w hw) 1 (X.col_mem j)
  have h1 := congrFun h i
  rw [Function.iterate_one, Function.iterate_one, Function.comp_apply] at h1
  have hc : (dataAtSmallerPolyradius X hsub D hDleib hDle hgle hD).col j = subringInclusionHom hsub ∘ X.col j := by
    funext l
    show (X.e.map (subringInclusionHom hsub)) l j = subringInclusionHom hsub (X.col j l)
    rw [Matrix.map_apply]
    rfl
  rw [hc]
  show ((leibnizExtension (X.e.map (subringInclusionHom hsub)) D (fun j => subringInclusionHom hsub ∘ X.U (X.col j)))
    (subringInclusionHom hsub ∘ X.col j) i : MvPowerSeries (Fin g) C') = _
  rw [h1, subringInclusionHom_val]

end Y

end

end AbsoluteGrothendieck.LeafBundles.RadiusChange
