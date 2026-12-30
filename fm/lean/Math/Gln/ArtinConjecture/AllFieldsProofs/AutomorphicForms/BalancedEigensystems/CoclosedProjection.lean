import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.InteriorClassesStatements
set_option autoImplicit false
open scoped Matrix Topology Classical ComplexConjugate Kronecker InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.CodifferentialOrthogonal (FiniteHilbertPower QuotientL2Space rightTranslateL2 matOp mOp_apply inner_hc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsLemmas.CoclosedProjection
open AutomorphicCohomology
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ]
  {S : Sym G A ι κ} (w : S.CoefficientSystem δ) (g : Glob G Gf)

def gens (k : ℕ) : Set (SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g) :=
  {Y | ∃ (J : Subgroup Gf) (b : Frm G Gf ι δ), IsOpen (J : Set Gf) ∧ IsCompact (J : Set Gf) ∧
    Form w (latticeImage g) (ArithmeticGroupCohomology.Level.triv ℂ J) b ∧ HasCompactSupportModLattice (latticeImage g) b ∧ HasFormDegree k b ∧ dCod w b = 0 ∧ SquareIntegrableClasses.IsFormClass g Y b}

def tr (s : Gf) (b : Frm G Gf ι δ) : Frm G Gf ι δ := fun x => b (x.1, x.2 * s)

theorem cls_tr {X : SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g} {c : Frm G Gf ι δ} (h : SquareIntegrableClasses.IsFormClass g X c) (s : Gf) :
    SquareIntegrableClasses.IsFormClass g (matOp 1 (rightTranslateL2 g (g.j2 s)) X) (tr s c) := by
  have a := DegreePartSpan.isFormClass_rightTranslate g h (g.j2 s)
  convert a using 1
  funext x
  rw [LocallySymmetricDeRham.CodifferentialOrthogonal.e_j2', show x * ((1 : G), s) = (x.1, x.2 * s) from Prod.ext (mul_one _) rfl]
  rfl

theorem inner_rightTranslate_adjoint (s : Gf) (x y : SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g) :
    ⟪matOp 1 (rightTranslateL2 g (g.j2 s)) x, y⟫_ℂ = ⟪x, matOp 1 (rightTranslateL2 g (g.j2 s⁻¹)) y⟫_ℂ := by
  rw [LocallySymmetricDeRham.CodifferentialOrthogonal.mOp_adj 1 (LocallySymmetricDeRham.CodifferentialOrthogonal.r0_adj g (g.j2 s)) x y, Matrix.conjTranspose_one, map_inv]

theorem triv_chi {J : Subgroup Gf} (u : (ArithmeticGroupCohomology.Level.triv ℂ J).K) : ((ArithmeticGroupCohomology.Level.triv ℂ J).χ u : ℂ) = 1 := rfl

theorem tr_gens (k : ℕ) (s : Gf) {Y : SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g} (hY : Y ∈ gens w g k) :
    matOp 1 (rightTranslateL2 g (g.j2 s)) Y ∈ gens w g k := by
  obtain ⟨J, b, ho, hc, hb, hs, hd, h0, hcl⟩ := hY
  refine ⟨J.comap (MulAut.conj s⁻¹).toMonoidHom, tr s b, ?_, ?_, ⟨⟨fun q hq x => hb.1.eqK q hq (x.1, x.2 * s),
    fun γ hγ x => ?_, fun u x => ?_⟩, fun y => hb.2 (y * s)⟩, ?_, fun x p hp => hd _ p hp, ?_, cls_tr g hcl s⟩
  · show IsOpen ((fun x => s⁻¹ * x * s⁻¹⁻¹) ⁻¹' (J : Set Gf))
    exact ho.preimage (by fun_prop)
  · have e : ((J.comap (MulAut.conj s⁻¹).toMonoidHom : Subgroup Gf) : Set Gf) = (fun x => s * x * s⁻¹) '' (J : Set Gf) := by
      ext x
      constructor
      · intro hx
        exact ⟨s⁻¹ * x * s⁻¹⁻¹, hx, by group⟩
      · rintro ⟨y, hy, rfl⟩
        show s⁻¹ * (s * y * s⁻¹) * s⁻¹⁻¹ ∈ J
        simpa [mul_assoc] using hy
    rw [e]
    exact hc.image (by fun_prop)
  · have := hb.1.inv γ hγ (x.1, x.2 * s)
    simpa [tr, Prod.mul_def, mul_assoc] using this
  · have := hb.1.lev ⟨s⁻¹ * u.1 * s⁻¹⁻¹, u.2⟩ (x.1, x.2 * s)
    rw [triv_chi] at this ⊢
    simpa [tr, mul_assoc] using this
  · obtain ⟨Q, hQ, hQb⟩ := hs
    refine ⟨(fun x => x * ((1 : G), s⁻¹)) '' Q, hQ.image (by fun_prop), fun x hx => ?_⟩
    obtain ⟨γ, hγ, q, hq, e⟩ := hQb (x.1, x.2 * s) hx
    refine ⟨γ, hγ, _, ⟨q, hq, rfl⟩, ?_⟩
    rw [← mul_assoc, ← e]
    simp
  · funext x
    exact congrFun h0 (x.1, x.2 * s)

theorem rightTranslate_mem_span (k : ℕ) (s : Gf) : ∀ v ∈ Submodule.span ℂ (gens w g k),
    matOp 1 (rightTranslateL2 g (g.j2 s)) v ∈ Submodule.span ℂ (gens w g k) :=
  DegreePartSpan.map_span (ClassMapInnerProduct.mCL g 1 (rightTranslateL2 g (g.j2 s))) fun Y hY => Submodule.subset_span (tr_gens w g k s hY)

theorem rightTranslate_mem_orthogonal (k : ℕ) (s : Gf) {r : SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g} (hr : r ∈ (Submodule.span ℂ (gens w g k))ᗮ) :
    matOp 1 (rightTranslateL2 g (g.j2 s)) r ∈ (Submodule.span ℂ (gens w g k))ᗮ := by
  rw [Submodule.mem_orthogonal] at hr ⊢
  intro u hu
  have := hr _ (rightTranslate_mem_span w g k s⁻¹ u hu)
  rw [inner_rightTranslate_adjoint, inv_inv] at this
  exact this

theorem hk_mem {W : Submodule ℂ (SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g)} (hW : ∀ s, ∀ v ∈ W, matOp 1 (rightTranslateL2 g (g.j2 s)) v ∈ W)
    (t : MonoidAlgebra ℂ Gf) {v : SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g} (hv : v ∈ W) : DegreePartSpan.hkC g t v ∈ W := by
  rw [DegreePartSpan.hkC, ContinuousLinearMap.sum_apply]
  exact Submodule.sum_mem _ fun s _ => W.smul_mem _ (hW s v hv)

theorem fix_perp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {V : Submodule ℂ E}
    {x₀ r : E} (hr : r ∈ Vᗮ) (hp : x₀ - r ∈ Vᗮᗮ) (B : E →L[ℂ] E) (hV : ∀ v ∈ V, B v ∈ V) (hVp : ∀ v ∈ Vᗮ, B v ∈ Vᗮ)
    (h0 : B x₀ ∈ Vᗮ) : B (x₀ - r) = 0 := by
  refine ClassMapInnerProduct.perp_zero ?_ (ClassMapInnerProduct.cl_map B hV _ hp)
  rw [map_sub]
  exact sub_mem h0 (hVp r hr)

theorem dpart_self {k : ℕ} {c : Frm G Gf ι δ} (hd : HasFormDegree k c) : degreePart₂ k c = c := by
  funext x p
  simp only [degreePart₂]
  split_ifs with h
  · rfl
  · exact (hd x p h).symm

theorem inner_eq_inner_degreePart {k : ℕ} {Y Z : SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g} {f b : Frm G Gf ι δ} (hY : SquareIntegrableClasses.IsFormClass g Y f)
    (hZ : SquareIntegrableClasses.IsFormClass g Z b) (hd : HasFormDegree k b) : ⟪Z, Y⟫_ℂ = ⟪Z, DegreePartSpan.dgC g k Y⟫_ℂ := by
  rw [ClassMapInnerProduct.inner_eq_innr_of_clsJ g hY hZ, ClassMapInnerProduct.inner_eq_innr_of_clsJ g (DegreePartSpan.isFormClass_degreePart g hY k) hZ, formInnerProduct, formInnerProduct]
  congr 1
  funext x
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [degreePart₂]
  split_ifs with h
  · rfl
  · rw [hd _ p h]
    simp

theorem triv_open {J : Subgroup Gf} (ho : IsOpen (J : Set Gf)) (hc : IsCompact (J : Set Gf)) :
    OpenLev (ArithmeticGroupCohomology.Level.triv ℂ J) :=
  ⟨fun u => by rw [triv_chi, norm_one], J, ho, hc, le_rfl, fun u hu => rfl⟩

theorem triv_res {J J' : Subgroup Gf} (h : J' ≤ J) {b : Frm G Gf ι δ} (hb : Form w (latticeImage g) (ArithmeticGroupCohomology.Level.triv ℂ J) b) :
    Form w (latticeImage g) (ArithmeticGroupCohomology.Level.triv ℂ J') b :=
  ⟨⟨hb.1.eqK, hb.1.inv, fun u x => hb.1.lev ⟨u.1, h u.2⟩ x⟩, hb.2⟩

theorem lev_res {L : ArithmeticGroupCohomology.Level ℂ Gf} {J : Subgroup Gf} (h : J ≤ L.K) (hχ : ∀ u (hu : u ∈ J), L.χ ⟨u, h hu⟩ = 1)
    {b : Frm G Gf ι δ} (hb : Form w (latticeImage g) L b) : Form w (latticeImage g) (ArithmeticGroupCohomology.Level.triv ℂ J) b :=
  ⟨⟨hb.1.eqK, hb.1.inv, fun u x => by
    rw [triv_chi, hb.1.lev ⟨u.1, h u.2⟩ x, hχ u.1 u.2, Units.val_one]⟩, hb.2⟩

end ArtinAllFieldsLemmas.CoclosedProjection

namespace ArtinAllFieldsProofs.P3_11
open AutomorphicCohomology ArtinAllFieldsLemmas.CoclosedProjection

theorem pTotBOf_holds : ArtinAllFieldsProofs.P3_11.PTotBOf := by
  intro hR hIn0 G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hl g hsm L hL hLc X t θ k c ht hc hd hcl hcs hev
  obtain ⟨hEP, hFlatFrameAtMovingPoint, hCalc, -⟩ := id hIn0
  obtain ⟨-, hC2, hC3, -, -⟩ := hCalc G A ι κ Gf δ S w hl (latticeImage g) L
  obtain ⟨-, J₀, hJo, hJc, hJle, hJχ⟩ := id hL
  have res := fun b (hb : Form w (latticeImage g) L b) => lev_res w g hJle hJχ hb
  have cont : ∀ b, Form w (latticeImage g) L b → Continuous b := fun b hb => hC3 hL b ⟨hb.1, fun y => (hb.2 y).cont⟩
  have ccls : ∀ b, Form w (latticeImage g) L b → HasCompactSupportModLattice (latticeImage g) b → ∃ Y, SquareIntegrableClasses.IsFormClass g Y b := fun b hb hs =>
    SquareIntegrableClasses.exists_cls g (cont b hb) hb.1.inv (ClassMapInnerProduct.cpt_bdd (cont b hb) hs hb.1.inv)
  have ibp : ∀ (J : Subgroup Gf) b b', IsOpen (J : Set Gf) → IsCompact (J : Set Gf) → Form w (latticeImage g) L b →
      Form w (latticeImage g) (ArithmeticGroupCohomology.Level.triv ℂ J) b' → HasCompactSupportModLattice (latticeImage g) b' → dCod w b' = 0 → formInnerProduct g (dExt w b) b' = 0 := by
    intro J b b' ho hc' hb hb' hs h0
    have o : IsOpen ((J₀ ⊓ J : Subgroup Gf) : Set Gf) := hJo.inter ho
    have q : IsCompact ((J₀ ⊓ J : Subgroup Gf) : Set Gf) := hJc.inter_right (J.isClosed_of_isOpen ho)
    obtain ⟨-, -, -, -, h5⟩ := hCalc G A ι κ Gf δ S w hl (latticeImage g) (ArithmeticGroupCohomology.Level.triv ℂ (J₀ ⊓ J))
    rw [(h5 g rfl (triv_open o q)).1 b b' (triv_res w g inf_le_left (res b hb)) (triv_res w g inf_le_right hb') (Or.inr hs), h0]
    simp [formInnerProduct]
  set V : Submodule ℂ (SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g) := Submodule.span ℂ (gens w g k) with hV
  have perpV : ∀ b F, Form w (latticeImage g) L b → SquareIntegrableClasses.IsFormClass g F (dExt w b) → F ∈ Vᗮ := fun b F hb hF =>
    ClassMapInnerProduct.perp_span fun Y ⟨J, b', ho, hc', hb', hs, _, h0, hY⟩ => by
      rw [ClassMapInnerProduct.inner_eq_innr_of_clsJ g hF hY]
      exact ibp J b b' ho hc' hb hb' hs h0
  obtain ⟨x₀, hx₀⟩ := ccls c hc hcs
  obtain ⟨r, hP1, hP2⟩ := LocallySymmetricDeRham.CodifferentialOrthogonal.exists_P V x₀
  have lev : ∀ u : L.K, matOp 1 (rightTranslateL2 g (g.j2 u)) (x₀ - r) = (L.χ u : ℂ) • (x₀ - r) := by
    intro u
    set B := ClassMapInnerProduct.mCL g 1 (rightTranslateL2 g (g.j2 u)) - (L.χ u : ℂ) • ContinuousLinearMap.id ℂ (SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g) with hB0
    have h0 : B x₀ = 0 := by
      have a := cls_tr g hx₀ (u : Gf)
      rw [show tr (u : Gf) c = (L.χ u : ℂ) • c from funext fun x => hc.1.lev u x] at a
      have := SquareIntegrableClasses.IsFormClass.uniq g a (SquareIntegrableClasses.cls_smul g hx₀ _)
      simp [B, this]
    have := fix_perp hP1 hP2 B
      (fun v hv => sub_mem (rightTranslate_mem_span w g k u v hv) (V.smul_mem _ hv))
      (fun v hv => sub_mem (rightTranslate_mem_orthogonal w g k u hv) (Vᗮ.smul_mem _ hv)) (by rw [h0]; exact zero_mem _)
    simpa [B, sub_eq_zero] using this
  have eqK : ∀ q ∈ S.K, matOp (complexify₂ (Lam (S.adp q)) ⊗ₖ w.W q) (rightTranslateL2 g (g.j1 q)) (x₀ - r) = x₀ - r := by
    intro q hq
    set B := ClassMapInnerProduct.mCL g (complexify₂ (Lam (S.adp q)) ⊗ₖ w.W q) (rightTranslateL2 g (g.j1 q)) -
      ContinuousLinearMap.id ℂ (SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g) with hB0
    have hB : ∀ (L' : ArithmeticGroupCohomology.Level ℂ Gf) Y f, Form w (latticeImage g) L' f → SquareIntegrableClasses.IsFormClass g Y f → B Y = 0 := fun L' Y f hf hY => by
      have a := SquareIntegrableClasses.cls_mOp g hY (complexify₂ (Lam (S.adp q)) ⊗ₖ w.W q) (g.j1 q)
      have e : (fun x P => ∑ Q, (complexify₂ (Lam (S.adp q)) ⊗ₖ w.W q) P Q * f (x * g.e (g.j1 q)) Q) = f := by
        funext x P
        rw [LocallySymmetricDeRham.CodifferentialOrthogonal.e_j1', show x * ((q : G), (1 : Gf)) = (x.1 * q, x.2) from Prod.ext rfl (mul_one _)]
        exact congrFun (hf.1.eqK q hq x) P
      rw [e] at a
      have := SquareIntegrableClasses.IsFormClass.uniq g a hY
      simp [B, this]
    have hBV : ∀ v ∈ V, B v = 0 := DegreePartSpan.ker_span B fun Y ⟨J, b, _, _, hb, _, _, _, hY⟩ => hB _ Y b hb hY
    have := ClassMapInnerProduct.cl_ker B hBV _ hP2
    rw [show B (x₀ - r) = matOp (complexify₂ (Lam (S.adp q)) ⊗ₖ w.W q) (rightTranslateL2 g (g.j1 q)) (x₀ - r) - (x₀ - r) from rfl] at this
    exact sub_eq_zero.1 this
  have dfix : DegreePartSpan.dgC g k (x₀ - r) = x₀ - r := by
    set B := DegreePartSpan.dgC g k - ContinuousLinearMap.id ℂ (SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g) with hB0
    have hB : ∀ v ∈ V, B v = 0 := DegreePartSpan.ker_span B fun Y ⟨J, b, _, _, _, _, hbd, _, hY⟩ => by
      have a := DegreePartSpan.isFormClass_degreePart g hY k
      rw [dpart_self hbd] at a
      show DegreePartSpan.dgC g k Y - Y = 0
      rw [SquareIntegrableClasses.IsFormClass.uniq g a hY, sub_self]
    exact sub_eq_zero.1 (ClassMapInnerProduct.cl_ker B hB _ hP2)
  have perpK : ∀ Y f, SquareIntegrableClasses.IsFormClass g Y f → ⟪Y, x₀ - r⟫_ℂ = ⟪DegreePartSpan.dgC g k Y, x₀ - r⟫_ℂ := by
    intro Y f hY
    have hp : Y - DegreePartSpan.dgC g k Y ∈ Vᗮ := ClassMapInnerProduct.perp_span fun Z ⟨J, b, _, _, _, _, hbd, _, hZ⟩ => by
      rw [inner_sub_right, inner_eq_inner_degreePart g hY hZ hbd, sub_self]
    have := (Submodule.mem_orthogonal _ _).1 hP2 _ hp
    rwa [inner_sub_left, sub_eq_zero] at this
  have genL : ∀ f Y, Form w (latticeImage g) L f → HasCompactSupportModLattice (latticeImage g) f → dCod w f = 0 → SquareIntegrableClasses.IsFormClass g Y f →
      DegreePartSpan.dgC g k Y ∈ V := by
    intro f Y hf hfs hf0 hY
    refine Submodule.subset_span ⟨J₀, degreePart₂ k f, hJo, hJc, res _ ((hC2 f hf).2.2.2.2.2.2.1 k).1,
      DegreePartSpan.degreePart₂_cpt hfs k, fun x p hp => by simp [degreePart₂, hp], ?_, DegreePartSpan.isFormClass_degreePart g hY k⟩
    rcases k with _ | j
    · have : HasFormDegree 0 (degreePart₂ 0 f) := fun x p hp => by simp [degreePart₂, hp]
      exact (((hC2 _ ((hC2 f hf).2.2.2.2.2.2.1 0).1).2.2.2.2.2.1 0) this).2.2 rfl
    · rw [((hC2 f hf).2.2.2.2.2.2.1 j).2.2, hf0]
      funext x p
      simp [degreePart₂]
  have pair : ∀ f Y, Form w (latticeImage g) L f → HasCompactSupportModLattice (latticeImage g) f → dCod w f = 0 → SquareIntegrableClasses.IsFormClass g Y f →
      ⟪Y, x₀ - r⟫_ℂ = formInnerProduct g c f := by
    intro f Y hf hfs hf0 hY
    rw [perpK Y f hY, inner_sub_right, (Submodule.mem_orthogonal _ _).1 hP1 _ (genL f Y hf hfs hf0 hY), sub_zero,
      ← inner_conj_symm, ← inner_eq_inner_degreePart g hY hx₀ hd, inner_conj_symm, ClassMapInnerProduct.inner_eq_innr_of_clsJ g hx₀ hY]
  have orth : ∀ b Y, Form w (latticeImage g) L b → HasCompactSupportModLattice (latticeImage g) b →
      SquareIntegrableClasses.IsFormClass g Y (dExt w b) ∨ SquareIntegrableClasses.IsFormClass g Y (dCod w b) → ⟪Y, x₀ - r⟫_ℂ = 0 := by
    rintro b Y hb hbs (hY | hY)
    · exact (Submodule.mem_orthogonal _ _).1 hP2 Y (perpV b Y hb hY)
    · rw [pair _ Y (hC2 b hb).2.1 ((hC2 b hb).2.2.2.2.1 hbs).2 (hC2 b hb).2.2.2.1 hY]
      obtain ⟨-, -, -, -, h5⟩ := hCalc G A ι κ Gf δ S w hl (latticeImage g) L
      rw [← (h5 g rfl hL).1 c b hc hb (Or.inr hbs), hcl]
      simp [formInnerProduct]
  obtain ⟨ψ, hψ, hψf, hψd, hψc, hψΦ⟩ := hR hIn0 G A ι κ Gf δ S w hl g hsm L hL hLc (x₀ - r) lev eqK orth
  have deg : HasFormDegree k ψ := by
    have a := DegreePartSpan.isFormClass_degreePart g hψ k
    rw [dfix] at a
    have e2 := SquareIntegrableClasses.IsFormClass.inj g a hψ
    intro x p hp
    rw [← e2]
    simp [degreePart₂, hp]
  have hk : ∀ x, heckeActionForm (t x) ψ = θ x • ψ := by
    intro x
    set B := DegreePartSpan.hkC g (t x) - θ x • ContinuousLinearMap.id ℂ (SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g) with hB0
    have h0 : B x₀ ∈ Vᗮ := by
      obtain ⟨b, hb, e⟩ := hev x
      have a := SquareIntegrableClasses.cls_add g (DegreePartSpan.clsJ_hkC_heck g hx₀ (t x)) (SquareIntegrableClasses.cls_smul g hx₀ (-θ x))
      have e' : heckeActionForm (t x) c + (-θ x) • c = dExt w b := by rw [← e, neg_smul, ← sub_eq_add_neg]
      rw [e'] at a
      have : B x₀ = DegreePartSpan.hkC g (t x) x₀ + (-θ x) • x₀ := by
        show DegreePartSpan.hkC g (t x) x₀ - θ x • x₀ = _
        rw [neg_smul, ← sub_eq_add_neg]
      rw [this]
      exact perpV b _ hb a
    have hz := fix_perp hP1 hP2 B
      (fun v hv => sub_mem (hk_mem g (rightTranslate_mem_span w g k) (t x) hv) (V.smul_mem _ hv))
      (fun v hv => sub_mem (hk_mem g (fun s v hv => rightTranslate_mem_orthogonal w g k s hv) (t x) hv) (Vᗮ.smul_mem _ hv)) h0
    have e1 : DegreePartSpan.hkC g (t x) (x₀ - r) = θ x • (x₀ - r) := sub_eq_zero.1 hz
    have a := DegreePartSpan.clsJ_hkC_heck g hψ (t x)
    rw [e1] at a
    exact SquareIntegrableClasses.IsFormClass.inj g a (SquareIntegrableClasses.cls_smul g hψ _)
  have sq : SqI g ψ := by
    refine MeasureTheory.memLp_pi_iff.2 fun p => ?_
    obtain ⟨φ, -, e⟩ := hψ p
    have := φ.2.2.2.1
    convert this using 1
    funext x
    exact (e x).symm
  refine ⟨ψ, hψf, deg, hψd, hψc, sq, hk, hψΦ, fun c' hc' hcs' hcc' => ?_⟩
  obtain ⟨X', hX'⟩ := ccls c' hc' hcs'
  rw [← ClassMapInnerProduct.inner_eq_innr_of_clsJ g hψ hX', pair c' X' hc' hcs' hcc' hX']

end ArtinAllFieldsProofs.P3_11
