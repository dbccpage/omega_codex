import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.BlockTriangularMatrices
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.LocalData
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.IsotypicTrace
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.HarmonicModules
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.FixedVectorsAbstract
section
open scoped NumberField Classical Matrix
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open ArithmeticGroupCohomology (UUa UUq unitaryRationalToAdelic unitaryComponent IsUnitaryLocalEmbedding unitaryProductLevel₃)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace InertSplitComponents
section abs
variable {G Γ : Type} [Group G] [Group Γ] {M : Rp G} {σ : Rp Γ} {i : Γ →* G} {p : G →* Γ} {J : Subgroup G} {Jv : Subgroup Γ}
theorem alg_tw {Γ' : Type} [Group Γ'] {ρ : Rp Γ} {ρ' : Rp Γ'} (κ : Γ' →* Γ) (f : ρ.Y →ₗ[ℂ] ρ'.Y)
    (h : ∀ g v, f (ρ.π (κ g) v) = ρ'.π g (f v)) (T : MonoidAlgebra ℂ Γ') (v) :
    f (ρ.π.asAlgebraHom (MonoidAlgebra.mapDomain κ T) v) = ρ'.π.asAlgebraHom T (f v) := by
  induction T using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [MonoidAlgebra.mapDomain_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]
  | single g c =>
    rw [MonoidAlgebra.mapDomain_single, Representation.asAlgebraHom_single, Representation.asAlgebraHom_single]
    simp [h]
theorem alg_eq {ρ ρ' : Rp Γ} (f : ρ.Y →ₗ[ℂ] ρ'.Y) (h : ∀ g v, f (ρ.π g v) = ρ'.π g (f v)) (T : MonoidAlgebra ℂ Γ) (v) :
    f (ρ.π.asAlgebraHom T v) = ρ'.π.asAlgebraHom T (f v) := by
  induction T using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]
  | single g c =>
    rw [Representation.asAlgebraHom_single, Representation.asAlgebraHom_single]
    simp [h]
theorem alg_up {Γ' : Type} [Group Γ'] {ρ : Rp Γ} {ρ' : Rp Γ'} (κ : Γ' →* Γ) (f : ρ'.Y →ₗ[ℂ] ρ.Y)
    (h : ∀ g v, f (ρ'.π g v) = ρ.π (κ g) (f v)) (T : MonoidAlgebra ℂ Γ') (v) :
    f (ρ'.π.asAlgebraHom T v) = ρ.π.asAlgebraHom (MonoidAlgebra.mapDomain κ T) (f v) := by
  induction T using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [MonoidAlgebra.mapDomain_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]
  | single g c =>
    rw [MonoidAlgebra.mapDomain_single, Representation.asAlgebraHom_single, Representation.asAlgebraHom_single]
    simp [h]
theorem locVec (P : UnitaryBaseChange.InertHeckeOperators.IsLocalProductDecomposition J Jv i p) (hσ : UnitaryBaseChange.UnitaryDescentAscent.IsSchurIrreducible σ) {N : Submodule ℂ M.Y} (hN : UnitaryBaseChange.IsIrreducibleSubrepresentation M N) {j : σ.Y →ₗ[ℂ] M.Y}
    (hj : j ∈ UnitaryBaseChange.UnitaryDescentAscent.IntertwinersAlong σ M i) (j0 : j ≠ 0) (jN : ∀ y, j y ∈ N) {y : M.Y} (hy : y ∈ N) (y0 : y ≠ 0) :
    ∃ u : σ.Y, u ≠ 0 ∧ ∀ (T : MonoidAlgebra ℂ Γ) (c : ℂ), M.π.asAlgebraHom (MonoidAlgebra.mapDomain i T) y = c • y →
      σ.π.asAlgebraHom T u = c • u := by
  obtain ⟨Λ, L⟩ := UnitaryBaseChange.UnitaryDescentAscent.lift (M := M) (i := i) hσ
  have yu : y ∈ UnitaryBaseChange.UnitaryDescentAscent.up M i (⊤ : Submodule ℂ σ.Y) := UnitaryBaseChange.UnitaryDescentAscent.le_up P hN hj j0 jN hy
  obtain ⟨U, yU, hU⟩ := L.ann y yu
  have ne : ∃ u ∈ U, u ≠ 0 := by
    by_contra hc
    push Not at hc
    refine y0 (?_ : y ∈ (⊥ : Submodule ℂ M.Y))
    exact UnitaryBaseChange.UnitaryDescentAscent.up_le (fun j _ u hu => by rw [hc u hu, map_zero]; exact zero_mem _) yU
  obtain ⟨u, hu, u0⟩ := ne
  have act : ∀ T : MonoidAlgebra ℂ Γ, Λ (σ.π.asAlgebraHom T) y = M.π.asAlgebraHom (MonoidAlgebra.mapDomain i T) y := by
    have : ∀ T : MonoidAlgebra ℂ Γ, ∀ y ∈ UnitaryBaseChange.UnitaryDescentAscent.up M i (⊤ : Submodule ℂ σ.Y),
        Λ (σ.π.asAlgebraHom T) y = M.π.asAlgebraHom (MonoidAlgebra.mapDomain i T) y := fun T =>
      UnitaryBaseChange.UnitaryDescentAscent.up_ext fun j hj v _ => by
        rw [L.app j hj]
        exact alg_up i j (fun g v => hj g v) T v
    exact fun T => this T y yu
  refine ⟨u, u0, fun T c e => ?_⟩
  have := hU (σ.π.asAlgebraHom T - c • 1) (by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, act, e, L.one y yu, sub_self]) u hu
  simpa [sub_eq_zero] using this
end abs
section comp
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {w : Pl E}
theorem reindexGL_val_apply₂ {A : Type} [CommRing A] (g : GL (UnitaryLift.EvenUnitaryIndex 2) A) (a b) : (ArithmeticGroupCohomology.reindexGLFour g).val (ArithmeticGroupCohomology.ix4 a) (ArithmeticGroupCohomology.ix4 b) = g.val a b := by
  simp [ArithmeticGroupCohomology.reindexGLFour]
theorem cmp_val (x : UUa E) (a b) : (unitaryComponent w x).val (ArithmeticGroupCohomology.ix4 a) (ArithmeticGroupCohomology.ix4 b) = AutomorphicRepresentationsGL.ev w (x.1.val a b) := by
  show (ArithmeticGroupCohomology.reindexGLFour (ArithmeticGroupCohomology.localComponentGL w x.1)).val _ _ = _
  rw [reindexGL_val_apply₂]; rfl
theorem adelicUnitary_ext₃ {x y : UUa E} (h : ∀ w, unitaryComponent w x = unitaryComponent w y) : x = y :=
  Subtype.ext (Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w => by
    rw [← cmp_val, ← cmp_val, h w]))
theorem gl_four_ext {A : Type} [CommRing A] {g g' : GL (Fin 4) A} (h : ∀ a b, g.val (ArithmeticGroupCohomology.ix4 a) (ArithmeticGroupCohomology.ix4 b) = g'.val (ArithmeticGroupCohomology.ix4 a) (ArithmeticGroupCohomology.ix4 b)) :
    g = g' := Units.ext (Matrix.ext fun c d => by
  obtain ⟨a, rfl⟩ := ArithmeticGroupCohomology.ix4.surjective c
  obtain ⟨b, rfl⟩ := ArithmeticGroupCohomology.ix4.surjective d
  exact h a b)
theorem sh_conj {A : Type} [CommRing A] (H : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) A) (a b) :
    (UnitaryLift.EvenFormMatrix 2 A * H * UnitaryLift.EvenFormMatrix 2 A) a b = H a.swap b.swap := by
  rw [← Matrix.fromBlocks_toBlocks H]
  rcases a with a | a <;> rcases b with b | b <;> simp [UnitaryLift.EvenFormMatrix, Matrix.fromBlocks_multiply]
theorem inv_val (x : UUa E) (a b) : (x⁻¹).1.val a b = star (x.1.val b.swap a.swap) := by
  have h : x.1.val * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * x.1.valᴴ = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := x.2
  have e : x.1.val * (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * x.1.valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, UnitaryLift.evenFormMatrix_mul_self]
  have e' : (x⁻¹).1.val = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * x.1.valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := by
    have : (x.1⁻¹).val * x.1.val = 1 := Units.inv_mul _
    calc (x⁻¹).1.val = (x.1⁻¹).val * (x.1.val * (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * x.1.valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) := by rw [e, Matrix.mul_one]; rfl
      _ = _ := by rw [← Matrix.mul_assoc, this, Matrix.one_mul]
  rw [e', sh_conj]; rfl
theorem ev_star (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) : AutomorphicRepresentationsGL.ev (cP w) (star a) = DefiniteUnitaryGroup.cw (UnitaryLift.cA E) rfl (AutomorphicRepresentationsGL.ev w a) :=
  DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) rfl a
theorem component_conjPlace_eq_one₃ {x : UUa E} (h : unitaryComponent w x = 1) : unitaryComponent (cP w) x = 1 := by
  have h1 : ∀ a b, AutomorphicRepresentationsGL.ev w (x.1.val a b) = (1 : Matrix _ _ (Fv E w)) a b := fun a b => by
    rw [← cmp_val, h]; simp [Matrix.one_apply]
  have : unitaryComponent (cP w) x⁻¹ = 1 := gl_four_ext fun a b => by
    rw [cmp_val, inv_val, ev_star, h1]
    have e : (b.swap = a.swap) ↔ a = b := by
      rw [(Function.LeftInverse.injective Sum.swap_leftInverse).eq_iff, eq_comm]
    simp [Matrix.one_apply, apply_ite (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) rfl), e]
  simpa using this
theorem integral_component_conjPlace_inv {x : UUa E} (h : SymplecticTransfer.IsIntegralMatrix₃ w (unitaryComponent w x).val) : SymplecticTransfer.IsIntegralMatrix₃ (cP w) (unitaryComponent (cP w) x⁻¹).val := fun c d => by
  obtain ⟨a, rfl⟩ := ArithmeticGroupCohomology.ix4.surjective c
  obtain ⟨b, rfl⟩ := ArithmeticGroupCohomology.ix4.surjective d
  rw [cmp_val, inv_val, ev_star]
  have := h (ArithmeticGroupCohomology.ix4 b.swap) (ArithmeticGroupCohomology.ix4 a.swap)
  rw [cmp_val] at this
  exact Valued.toNormedField.norm_le_one_iff.2 ((DefiniteUnitaryGroup.valuation_localConj (UnitaryLift.cA E) rfl _).le.trans (Valued.toNormedField.norm_le_one_iff.1 this))
theorem component_conjPlace_mem_integralGL₂ {x : UUa E} (h : unitaryComponent w x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) : unitaryComponent (cP w) x ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin 4) := by
  obtain ⟨a, b⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 h
  have a' := integral_component_conjPlace_inv a
  have b' : SymplecticTransfer.IsIntegralMatrix₃ w (unitaryComponent w x⁻¹).val := by rwa [map_inv]
  have := integral_component_conjPlace_inv b'
  rw [inv_inv] at this
  refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨this, ?_⟩
  rwa [← map_inv]
theorem loc_comm {j} (hj : IsUnitaryLocalEmbedding w j) {x : UUa E} (h : unitaryComponent w x = 1) (z) : Commute (j z) x := adelicUnitary_ext₃ fun u => by
  by_cases e : u = w
  · subst e; simp [h]
  by_cases e' : u = cP w
  · subst e'; simp [component_conjPlace_eq_one₃ h]
  · simp [hj.other z u e e']
end comp
end InertSplitComponents
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (UUa UUq unitaryRationalToAdelic unitaryComponent IsUnitaryLocalEmbedding unitaryProductLevel₃)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace InertSplitComponents
open IsotypicHarmonicDegree
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] (u : UnitaryTwoTwo E) {w : Pl E}
def pW (w : Pl E) : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅 →* GLv (Fin 4) w := MonoidHom.mk' (fun g => SimpleTraceFormula.cp w (u.q.e g.1)) fun a b => by
  show SimpleTraceFormula.cp w (u.q.e (a.1 * b.1)) = _
  simp [map_mul]
abbrev cW (w : Pl E) : GLv (Fin 4) w := SimpleTraceFormula.cp w u.q.x₀
theorem localProjection_eq_conj₂ (g) : pW u w g = cW u w * unitaryComponent w (u.ef g) * (cW u w)⁻¹ := u.qe g w
def splitPlaceEmbedding₄ (j : GLv (Fin 4) w →* UUa E) : GLv (Fin 4) w →* UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅 :=
  (u.ef.symm.toMulEquiv.toMonoidHom).comp (j.comp (MulAut.conj (cW u w)⁻¹).toMonoidHom)
theorem finiteEquiv_localInclusion (j : GLv (Fin 4) w →* UUa E) (z) : u.ef (splitPlaceEmbedding₄ u j z) = j ((cW u w)⁻¹ * z * cW u w) := by
  show u.ef (u.ef.symm (j (MulAut.conj (cW u w)⁻¹ z))) = _
  rw [ContinuousMulEquiv.apply_symm_apply, MulAut.conj_apply, inv_inv]
theorem localProjection_localInclusion₄ {j} (hj : IsUnitaryLocalEmbedding w j) (z) : pW u w (splitPlaceEmbedding₄ u j z) = z := by
  rw [localProjection_eq_conj₂, finiteEquiv_localInclusion, hj.self]; group
theorem isLocalPlaceDecomposition_top {j} (hj : IsUnitaryLocalEmbedding w j) : UnitaryBaseChange.InertHeckeOperators.IsLocalProductDecomposition (⊤ : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) (⊤ : Subgroup (GLv (Fin 4) w)) (splitPlaceEmbedding₄ u j) (pW u w) where
  pi := localProjection_localInclusion₄ u hj
  comm s c hc := by
    rw [localProjection_eq_conj₂] at hc
    have h1 : unitaryComponent w (u.ef c) = 1 := by
      have := congrArg (fun t => (cW u w)⁻¹ * t * cW u w) hc
      simpa [mul_assoc] using this
    refine u.ef.injective ?_
    rw [map_mul, map_mul, finiteEquiv_localInclusion]
    exact (loc_comm hj h1 _).eq
  iJ _ _ := Subgroup.mem_top _
  pJ _ _ := Subgroup.mem_top _
theorem component_localInclusion_eq_one {j} (hj : IsUnitaryLocalEmbedding w j) (z t) (h : t ≠ w) (h' : t ≠ cP w) : SimpleTraceFormula.cp t (u.q.e (splitPlaceEmbedding₄ u j z).1) = 1 := by
  have := localProjection_eq_conj₂ u (w := t) (splitPlaceEmbedding₄ u j z)
  rw [finiteEquiv_localInclusion, hj.other _ _ h h'] at this
  show pW u t _ = 1
  rw [this]; simp
theorem mapDomain_localInclusion_conj₂ {j} (T : MonoidAlgebra ℂ (GLv (Fin 4) w)) :
    MonoidAlgebra.mapDomain (splitPlaceEmbedding₄ u j) (MonoidAlgebra.mapDomain (MulAut.conj (cW u w)).toMonoidHom T) =
      lift u (MonoidAlgebra.mapDomain j T) := by
  induction T using MonoidAlgebra.induction_linear with
  | zero => simp [lift]
  | add a b ha hb => simp only [MonoidAlgebra.mapDomain_add, lift] at *; rw [ha, hb]
  | single g c =>
    simp only [MonoidAlgebra.mapDomain_single, lift]
    congr 1
    show u.ef.symm (j (MulAut.conj (cW u w)⁻¹ (MulAut.conj (cW u w) g))) = _
    simp [MulAut.conj_apply, mul_assoc]
variable {u} in
theorem locEig {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {N : Submodule ℂ M.Y} {ρ : Rp (GLv (Fin 4) w)} {j} (hj : IsUnitaryLocalEmbedding w j) (hl : UnitaryTraceFormula.IsSplitLocalComponent u.q M N w ρ)
    (hS : UnitaryBaseChange.UnitaryDescentAscent.IsSchurIrreducible ρ) (hN : UnitaryBaseChange.IsIrreducibleSubrepresentation M N) {y : M.Y} (hy : y ∈ N) (y0 : y ≠ 0) :
    ∃ v : ρ.Y, v ≠ 0 ∧ ∀ (T : MonoidAlgebra ℂ (GLv (Fin 4) w)) (c : ℂ),
      M.π.asAlgebraHom (lift u (MonoidAlgebra.mapDomain j T)) y = c • y → ρ.π.asAlgebraHom T v = c • v := by
  obtain ⟨-, f, f0, fN, fe⟩ := hl
  have hf : f ∈ UnitaryBaseChange.UnitaryDescentAscent.IntertwinersAlong ρ M (splitPlaceEmbedding₄ u j) := fun a v => by
    have := fe (splitPlaceEmbedding₄ u j a) (fun t h h' => component_localInclusion_eq_one u hj a t h h') v
    rwa [show SimpleTraceFormula.cp w (u.q.e (splitPlaceEmbedding₄ u j a).1) = a from localProjection_localInclusion₄ u hj a] at this
  obtain ⟨v, v0, hv⟩ := locVec (isLocalPlaceDecomposition_top u hj) hS hN hf f0 fN hy y0
  let c := cW u w
  refine ⟨ρ.π c⁻¹ v, fun e => v0 ?_, fun T s e => ?_⟩
  · have := congrArg (ρ.π c) e
    rw [← Module.End.mul_apply, ← map_mul] at this
    simpa using this
  have h1 := hv (MonoidAlgebra.mapDomain (MulAut.conj c).toMonoidHom T) s (by rw [mapDomain_localInclusion_conj₂]; exact e)
  have h2 := alg_tw (ρ := ρ) (ρ' := ρ) (MulAut.conj c).toMonoidHom (ρ.π c⁻¹) (fun g x => by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
    simp [MulAut.conj_apply, mul_assoc]) T v
  rw [← h2, h1, map_smul]
variable {L : ArithmeticGroupCohomology.Level ℂ (UUa E)}
variable {u} in
theorem isoK {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {y : M.Y} (hy : IsIsotypicVector (u.lev L) M y) (x : UUa E) (hx : x ∈ L.K) :
    M.π (u.ef.symm x) y = (L.χ ⟨x, hx⟩ : ℂ) • y := by
  have hg : u.ef.symm x ∈ (u.lev L).K := by
    show u.ef (u.ef.symm x) ∈ L.K
    rwa [ContinuousMulEquiv.apply_symm_apply]
  have := hy ⟨_, hg⟩
  have e : (u.lev L).χ ⟨_, hg⟩ = L.χ ⟨x, hx⟩ := by
    show L.χ ⟨u.ef (u.ef.symm x), _⟩ = _
    congr 1
    exact Subtype.ext (ContinuousMulEquiv.apply_symm_apply _ _)
  rw [e] at this
  exact this
theorem lift_sub (a b : MonoidAlgebra ℂ (UUa E)) : lift u (a - b) = lift u a - lift u b := by
  rw [lift, lift, lift, eq_sub_iff_add_eq, ← MonoidAlgebra.mapDomain_add, sub_add_cancel]
theorem lift_one (x : UUa E) (c : ℂ) : lift u (MonoidAlgebra.single x c) = MonoidAlgebra.single (u.ef.symm x) c := by
  simp [lift, MonoidAlgebra.mapDomain_single]
variable {u} in
theorem ideal_kill {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {y : M.Y} (hy : IsIsotypicVector (u.lev L) M y) {x} (hx : x ∈ L.ideal) :
    M.π.asAlgebraHom (lift u x) y = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    rw [lift_sub, lift_one, lift_one, map_sub, LinearMap.sub_apply, Representation.asAlgebraHom_single,
      Representation.asAlgebraHom_single, map_one]
    have := isoK hy k.1 k.2
    simp [this]
  | zero => simp [lift]
  | add a b _ _ ha hb =>
    rw [lift, MonoidAlgebra.mapDomain_add, map_add, LinearMap.add_apply]
    exact (congrArg₂ (· + ·) ha hb).trans (add_zero _)
  | smul c x _ h =>
    rw [smul_eq_mul, lift, MonoidAlgebra.mapDomain_mul u.ef.symm, map_mul, Module.End.mul_apply]
    exact (congrArg _ h).trans (map_zero _)
variable {u} in
theorem grp_eig {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {ρ : Rp (GLv (Fin 4) w)} {j : GLv (Fin 4) w →* UUa E} {y : M.Y} {v : ρ.Y}
    (hv : ∀ (T : MonoidAlgebra ℂ (GLv (Fin 4) w)) (c : ℂ),
      M.π.asAlgebraHom (lift u (MonoidAlgebra.mapDomain j T)) y = c • y → ρ.π.asAlgebraHom T v = c • v)
    {z} {c : ℂ} (e : M.π (u.ef.symm (j z)) y = c • y) : ρ.π z v = c • v := by
  have := hv (MonoidAlgebra.single z 1) c (by
    rw [MonoidAlgebra.mapDomain_single, lift_one, Representation.asAlgebraHom_single, one_smul]; exact e)
  rwa [Representation.asAlgebraHom_single, one_smul] at this
theorem mem_loc {J : ∀ w : Pl E, Subgroup (GL (Fin 4) (Fv E w))} {S : Finset (Pl E)} (hJ : ∀ t ∉ S, J t = SymplecticTransfer.IntegralGLSubgroup t (Fin 4)) {j}
    (hj : IsUnitaryLocalEmbedding w j) (hw : w ∉ S) (hc : cP w ∉ S) {k} (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) : j k ∈ unitaryProductLevel₃ J :=
  Subgroup.mem_iInf.2 fun t => by
    show unitaryComponent t (j k) ∈ J t
    by_cases e : t = w
    · subst e; rw [hj.self, hJ t hw]; exact hk
    by_cases e' : t = cP w
    · subst e'
      rw [hJ _ hc]
      exact component_conjPlace_mem_integralGL₂ (by rw [hj.self]; exact hk)
    rw [hj.other k t e e']; exact one_mem _
theorem mem_inert {J : ∀ w : Pl E, Subgroup (GL (Fin 4) (Fv E w))} {S : Finset (Pl E)} (hJ : ∀ t ∉ S, J t = SymplecticTransfer.IntegralGLSubgroup t (Fin 4))
    (hS : ∀ t ∈ S, cP t ≠ t ∧ cP t ∈ S) (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)
    (hg : ∀ w, if cP w = w then SimpleTraceFormula.cp w (u.q.e g.1) ∈ UnitaryTraceFormula.Kw w 4 else SimpleTraceFormula.cp w (u.q.e g.1) = 1) : u.ef g ∈ unitaryProductLevel₃ J :=
  Subgroup.mem_iInf.2 fun t => by
    show unitaryComponent t (u.ef g) ∈ J t
    have e : unitaryComponent t (u.ef g) = (cW u t)⁻¹ * pW u t g * cW u t := by rw [localProjection_eq_conj₂]; group
    have c0 : cW u t ∈ UnitaryTraceFormula.Kw t 4 := u.x0 t
    by_cases ct : cP t = t
    · have := hg t
      rw [if_pos ct] at this
      have nS : t ∉ S := fun m => (hS t m).1 ct
      rw [hJ t nS, e]
      exact mul_mem (mul_mem (inv_mem c0) this) c0
    · have := hg t
      rw [if_neg ct] at this
      rw [e, show pW u t g = 1 from this]
      simp
end InertSplitComponents
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open ArithmeticGroupCohomology (UUa UUq unitaryRationalToAdelic unitaryComponent IsUnitaryLocalEmbedding unitaryProductLevel₃ IsLev)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent UnitaryTraceFormula UnitaryTraceFormula.FiniteRankTraceDecomposition OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace LocalVectorLemma
section abs
variable {G Γ P : Type} [Group G] [Group Γ] {M : Rp G} {N : Submodule ℂ M.Y} {Lv : ArithmeticGroupCohomology.Level ℂ G}
def LocalVectorStep (Tr : P → G → Prop) (M : Rp G) (N : Submodule ℂ M.Y) (Lv : ArithmeticGroupCohomology.Level ℂ G) (p : P) : Prop :=
  ∀ y ∈ N, y ≠ 0 → ∃ y' ∈ N, y' ≠ 0 ∧ ∀ g : Lv.K, ∃ c : Lv.K, Tr p c.1 ∧ (∀ q, Tr q g.1 → Tr q c.1) ∧
    (M.π c.1 y = (Lv.χ c : ℂ) • y → M.π g.1 y' = (Lv.χ g : ℂ) • y')
theorem exists_level_eigenvector_of_steps (Tr : P → G → Prop) (S : Finset P) (h : ∀ p ∈ S, LocalVectorStep Tr M N Lv p) : ∀ y ∈ N, y ≠ 0 →
    (∀ g : Lv.K, (∀ p ∈ S, Tr p g.1) → M.π g.1 y = (Lv.χ g : ℂ) • y) → ∃ y' ∈ N, y' ≠ 0 ∧ ∀ g : Lv.K, M.π g.1 y' = (Lv.χ g : ℂ) • y' := by
  induction S using Finset.induction_on with
  | empty => exact fun y hy y0 f => ⟨y, hy, y0, fun g => f g (by simp)⟩
  | insert p S _ ih =>
    intro y hy y0 f
    obtain ⟨y', a, b, c⟩ := h p (by simp) y hy y0
    refine ih (fun q hq => h q (by simp [hq])) y' a b fun g t => ?_
    obtain ⟨x, x2, x3, x4⟩ := c g
    exact x4 (f x fun q hq => by
      rcases Finset.mem_insert.1 hq with rfl | hq
      exacts [x2, x3 q (t q hq)])
theorem cstep {σ : Rp Γ} {i : Γ →* G} {p : G →* Γ} {Jv : Subgroup Γ} (Pl : InertHeckeOperators.IsLocalProductDecomposition Lv.K Jv i p) (hM : Prj M) (hN : IsInvariantSubmodule M N)
    (le : N ≤ up M i (⊤ : Submodule ℂ σ.Y)) (hσ : IsSchurIrreducible σ) {u₀ : σ.Y} (u0 : u₀ ≠ 0)
    (hu : ∀ (g : G) (hi : i (p g) ∈ Lv.K), σ.π (p g) u₀ = (Lv.χ ⟨_, hi⟩ : ℂ) • u₀) {Tr : P → G → Prop} {w : P}
    (t1 : ∀ c, p c = 1 → Tr w c) (t2 : ∀ g q, Tr q g → Tr q ((i (p g))⁻¹ * g)) : LocalVectorStep Tr M N Lv w := fun y hy y0 => by
  obtain ⟨Λ, L⟩ := lift (M := M) (i := i) hσ
  obtain ⟨φ, h⟩ := L.ne (le hy) y0 u0
  refine ⟨_, L.st_inv hM hN _ (le hy) hy, h, fun g => ?_⟩
  have hi : i (p g.1) ∈ Lv.K := Pl.iJ _ (Pl.pJ _ g.2)
  let a : Lv.K := ⟨_, hi⟩
  let c : Lv.K := a⁻¹ * g
  refine ⟨c, t1 _ (Pl.p1 g.1), t2 g.1, fun e => ?_⟩
  have e1 : g = a * c := by simp [c]
  have hup := L.maps (A := φ.smulRight u₀) (D' := ⊤) (fun _ _ => trivial) y (le hy)
  have ck : M.π c.1 (Λ (φ.smulRight u₀) y) = Λ (φ.smulRight u₀) (M.π c.1 y) :=
    L.comm (ker_comm Pl (Pl.p1 g.1)) _ y (le hy)
  have e2 : σ.π (p g.1) * φ.smulRight u₀ = ((Lv.χ a : ℂˣ) : ℂ) • φ.smulRight u₀ := by
    ext x
    simp only [Module.End.mul_apply, LinearMap.smulRight_apply, map_smul, LinearMap.smul_apply]
    rw [hu g.1 hi, smul_comm]
  have e3 : M.π g.1 = M.π a.1 * M.π c.1 := by
    rw [← map_mul]; exact congrArg _ (congrArg Subtype.val e1)
  have e4 : M.π a.1 (Λ (φ.smulRight u₀) y) = Λ (σ.π (p g.1)) (Λ (φ.smulRight u₀) y) := (L.act _ _ hup).symm
  have e5 : Λ (σ.π (p g.1)) (Λ (φ.smulRight u₀) y) = ((Lv.χ a : ℂˣ) : ℂ) • Λ (φ.smulRight u₀) y := by
    rw [← Module.End.mul_apply, ← L.mul, e2, map_smul, LinearMap.smul_apply]
  have e6 : ((Lv.χ g : ℂˣ) : ℂ) = ((Lv.χ c : ℂˣ) : ℂ) * ((Lv.χ a : ℂˣ) : ℂ) := by
    rw [e1, map_mul, Units.val_mul, mul_comm]
  rw [e3, Module.End.mul_apply, ck, e, map_smul, map_smul, e4, e5, smul_smul, e6]
end abs
section near
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {n : ℕ} {A : Arc (E := E) 𝔅 n} (q : HermitianMatrixFrame A)
theorem exists_finset_fixed_of_split_components (hS : SimpleTraceFormula.Soft E n) (W : UnitaryTraceComparison.Half E) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} (hM : SymplecticTransfer.Smooth M.π) {y : M.Y}
    (hy : ∀ g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅, (∀ w, if cP w = w then cp w (q.e g.1) ∈ Kw w n else cp w (q.e g.1) = 1) → M.π g y = y) :
    ∃ P : Finset (Pl E), ∀ g, (∀ w, PP q w g ∈ Kw w n) → (∀ w ∈ P, cP w ≠ w → PP q w g = 1) → M.π g y = y := by
  have ind : Topology.IsInducing fun g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 => q.e g.1 :=
    q.e.toHomeomorph.isInducing.comp Topology.IsInducing.subtypeVal
  have := (hM y).mem_nhds (x := 1) (by simp)
  rw [ind.nhds_eq_comap, mem_comap] at this
  obtain ⟨V, hV, hV'⟩ := this
  obtain ⟨S', Vv, h1, h2⟩ := hS.nhd V (by rwa [OneMemClass.coe_one, map_one] at hV)
  refine ⟨S', fun g gK gP => ?_⟩
  obtain ⟨c, c1, c2⟩ := exists_unitary_localComponent_eq hS W (fun w => if cP w = w then PP q w g else 1)
    (fun w h => by rw [if_pos h]; exact (PP_conjugate_place_eq_Jm q h g).symm) (.of_forall fun w => by
      split_ifs with h; exacts [gK w, one_mem _])
  let c' := (phi q).symm ⟨c, c1⟩
  have c3 : ∀ w, PP q w c' = cp w c := fun w => congrArg (fun x : FiniteAdelicUnitaryGroup₂ E n => cp w x.1) ((phi q).apply_symm_apply _)
  have c4 : ∀ w, PP q w c' = if cP w = w then PP q w g else 1 := fun w => by
    by_cases h : IsInertOrChosenSplit W w
    · rw [c3, c2 w h]
    · rw [if_neg fun e => h (.inl e), PP_conjugate_place_eq_Jm q (AutomorphyLiftingStatement.cPl_cPl w), c3, c2 _ (.inr (conjPlace_mem_of_not_isInertOrChosenSplit W h)), if_neg (W_ne W (conjPlace_mem_of_not_isInertOrChosenSplit W h)), map_one]
  have c5 : ∀ w, PP q w (c'⁻¹ * g) = if cP w = w then 1 else PP q w g := fun w => by
    rw [map_mul, map_inv, c4]; split_ifs <;> simp
  have f1 := hy c' fun w => by
    rw [← localProjection_eq, c4]; split_ifs with h; exacts [gK w, rfl]
  have f2 : M.π (c'⁻¹ * g) y = y := hV' (h2 _ (fun v hv => ?_) fun v _ => ?_)
  · rw [← mul_inv_cancel_left c' g, map_mul, Module.End.mul_apply, f2, f1]
  · rw [← localProjection_eq, c5]
    split_ifs with h
    · exact mem_of_mem_nhds (h1 v)
    · rw [gP v hv h]; exact mem_of_mem_nhds (h1 v)
  · rw [← localProjection_eq, c5]
    split_ifs with h
    exacts [one_mem _, gK v]
end near
end LocalVectorLemma
end LocallySymmetricDeRham
end
end
