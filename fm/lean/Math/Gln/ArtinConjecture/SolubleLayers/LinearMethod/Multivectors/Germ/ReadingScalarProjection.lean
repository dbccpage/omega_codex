import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.ClozelRationality.ClozelForForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.PatchedComplexDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Interpolation
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.Conjugation
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
noncomputable section
namespace ArtinSoluble.L.Multivectors.GermScalars
open ArtinGalois.Z
variable {p : ℕ} [Fact p.Prime] {B : Base p} [Fam.IsIso B]

theorem clozel : ArtinGalois.ZZ.Clozel := ArtinSoluble.X.ClozelJ.Clozel_holds

namespace ScalarProjection
open Matrix
set_option linter.unusedSectionVars false

structure Fixes (O : Subring ℂ_[p]) (σ : ℂ_[p] ≃+* ℂ_[p]) : Prop where
  eq : ∀ o : O, σ o = o
  alg : ∃ g : PadicAlgCl p ≃+* PadicAlgCl p, ∀ x : PadicAlgCl p, σ x = g x

variable {O : Subring ℂ_[p]} {σ : ℂ_[p] ≃+* ℂ_[p]}

theorem Fixes.symm (h : Fixes O σ) : Fixes O σ.symm :=
  ⟨fun o => σ.symm_apply_eq.2 (h.eq o).symm, h.alg.elim fun g e => ⟨g.symm, fun x => σ.symm_apply_eq.2 (by simp [e])⟩⟩

open PadicHodge C.Rec C.Rec.Leg in
theorem mem_O (h : IsO O) {z : ℂ_[p]} (hz : ‖z‖ ≤ 1) (k : ∀ σ, Fixes O σ → σ z = z) : z ∈ O := by
  obtain ⟨E, fin, h⟩ := h
  let i := IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]
  obtain ⟨F, rfl⟩ : ∃ F : IntermediateField ℚ_[p] (PadicAlgCl p), F.map i = E := ⟨_, IntermediateField.map_comap_eq_self fun x m =>
    minpoly.mem_range_of_degree_eq_one (PadicAlgCl p) x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible
      ((IsIntegral.of_finite ℚ_[p] (⟨x, m⟩ : E)).map E.val).tower_top))⟩
  have := (F.equivMap i).symm.toLinearEquiv.finiteDimensional
  have : z ∈ CoefficientFieldInCp F := ArtinSoluble.C.Rec.Leg.CoverConjugation.mem_coefficientFieldInCp_of_fixed fun g hg => by
    have c (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) : Continuous g :=
      (AddMonoidHomClass.isometry_of_norm g fun x => (spectralNorm_eq_of_equiv g x).symm).continuous
    have e := UniformSpace.Completion.mapRingHom_coe (f := g.toRingEquiv.toRingHom) (c g)
    refine k (UniformSpace.Completion.mapRingEquiv g.toRingEquiv (c g) (c g.symm)) ⟨fun ⟨o, m⟩ => ?_, g.toRingEquiv, e⟩
    obtain ⟨x, hx, rfl⟩ := ((h o).1 m).1
    exact (e x).trans (congrArg i (hg ⟨x, hx⟩))
  exact (h z).2 ⟨this, hz⟩

variable {star : Bool} {Mx : Set QPlace} {G : Geo B.toZ star Mx} (D : Lev G)

theorem exists_conj (s : Fixes O σ) (par : ∀ σ τ, G.k σ = G.k τ) {π : Z.Form} (h : G.Has π) :
    ∃ π', G.Has π' ∧ ∀ v ∉ G.S, π'.H B.toZ.ι v = (π.H B.toZ.ι v).map σ := by
  have ex {σ} (s : Fixes O σ) z : ∃ w, B.toZ.ι w = σ (B.toZ.ι z) := by
    obtain ⟨g, e⟩ := s.alg
    obtain ⟨x, hx⟩ := (Fam.IsIso.out (B := B) _).1 ⟨z, rfl⟩
    exact (Fam.IsIso.out (B := B) _).2 ⟨g x, (congrArg σ hx).trans (e x)⟩
  obtain ⟨a, ha⟩ : ∃ a : ℂ ≃+* ℂ, ∀ z, B.toZ.ι (a z) = σ (B.toZ.ι z) := by
    choose a ha using ex s
    choose b hb using ex s.symm
    refine ⟨⟨⟨a, b, fun _ => ?_, fun _ => ?_⟩, fun _ _ => ?_, fun _ _ => ?_⟩, ha⟩ <;> exact B.toZ.ι.injective (by simp [ha, hb])
  obtain ⟨π', h1, h2, h3⟩ := clozel π a fun g m =>
    B.toZ.imaginary (inv_mul_cancel_left g Qb.conj ▸ (Subgroup.normal_of_index_eq_two B.toZ.index).mem_comm (G.le (h.1.1 ▸ m)))
  have w (g : GQ) τ : π'.wt g = Finset.univ.image (G.k τ) := by
    obtain ⟨g₀, e⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) Qb.toC
      (a.symm.toRingHom.comp (Qb.toC.comp (g : Qb →+* Qb))) (Subsingleton.elim _ _)
    rw [h3 g₀.symm g fun x => a.symm_apply_eq.1 (DFunLike.congr_fun e x).symm, h.1.2.2, par _ τ]
  refine ⟨π', ⟨⟨h1.trans h.1.1, ?_, fun g => w g _⟩, fun v m => (h2 v (h.2 v m)).1⟩, fun v m => ?_⟩
  · rw [← ArtinSoluble.Z.PartialLFunctionIdentity.card_wt π' 1, w 1 (Classical.arbitrary _), Finset.card_image_of_injective _ (G.lat.1 _).injective, Finset.card_fin]
  · ext n; simp [Z.Form.H, (h2 v (h.2 v m)).2, ha]

abbrev ProjectionIndex := Σ i, Fin (G.rk i) × Fin (G.rk i) × Fin D.nb

def ev : D.GradedEndomorphismCoordinates ℂ_[p] →ₗ[ℂ_[p]] ProjectionIndex D → ℂ_[p] := ⟨⟨fun e k => e k.1 k.2.1 k.2.2.1 k.2.2.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem echelon {C M X : Type} [NormedField C] [IsUltrametricDist C] [AddCommGroup M] [Module C M] [Finite X] (ev : M →ₗ[C] X → C)
    (inj : Function.Injective ev) (V : Submodule C M) : ∃ (n : ℕ) (g : Fin n → X) (e : Fin n → M), (∀ j, e j ∈ V ∧ ∀ k, ‖ev (e j) k‖ ≤ 1) ∧
      (∀ i j, ev (e i) (g j) = if i = j then 1 else 0) ∧ ∀ x ∈ V, ∑ j, ev x (g j) • e j = x := by
  have := FiniteDimensional.of_injective ev inj
  let _ : TopologicalSpace X := ⊥
  obtain ⟨_, f, hf⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian V)
  obtain ⟨n, g, e, a, b, c⟩ := Vec.RationalInterpolation.lagrange (F := ⊤) ev (V.restrictScalars _) (fun _ _ => continuous_bot) (fun _ _ _ => trivial)
    Set.finite_univ.isCompact (f := f) fun i => Submodule.subset_span (hf.le (Submodule.subset_span ⟨i, rfl⟩))
  exact ⟨n, g, e, fun j => ⟨(a j).2.1, fun k => (a j).2.2 k trivial⟩, b, fun x h => inj (funext fun k => by simpa using (c x (hf.ge h) k trivial).symm)⟩

instance : Finite (ProjectionIndex D) := D.C.bnd.elim fun m h =>
  .of_surjective (fun k : Σ i : Fin (m + 1), Fin (G.rk i) × Fin (G.rk i) × Fin D.nb => (⟨k.1, k.2⟩ : ProjectionIndex D)) fun k =>
    ⟨⟨⟨k.1, by have := h k.1; have := k.2.1.2; omega⟩, k.2⟩, rfl⟩

section
variable {A : Type} [CommRing A] [Algebra ℂ_[p] A] (y : D.R →+* A) (e e' : D.GradedEndomorphismCoordinates ℂ_[p]) (i : ℕ)
theorem push_zero : D.push (0 : D.GradedEndomorphismCoordinates ℂ_[p]) y i = 0 := by ext; simp [Lev.push]
theorem push_add : D.push (e + e') y i = D.push e y i + D.push e' y i := by ext; simp [Lev.push, add_smul, Finset.sum_add_distrib]
theorem push_smul (c : ℂ_[p]) : D.push (c • e) y i = c • D.push e y i := by ext; simp [Lev.push, mul_smul, Finset.smul_sum]
end

def scal : Submodule ℂ_[p] (D.GradedEndomorphismCoordinates ℂ_[p]) where
  carrier := {e | D.Chain (.id _) e ∧ ∀ y π, D.OccursInComplex (.id _) y π → ∃ s, D.Acts (.id _) e y π s}
  zero_mem' := ⟨fun A _ _ y _ i => by simp [push_zero], fun y π _ => ⟨0, fun x _ => by simp [push_zero]⟩⟩
  add_mem' a b := ⟨fun A _ _ y h i => by simp [push_add, Matrix.mul_add, Matrix.add_mul, a.1 A y h i, b.1 A y h i], fun y π h => by
    obtain ⟨s, a⟩ := a.2 y π h; obtain ⟨t, b⟩ := b.2 y π h
    exact ⟨s + t, fun x m => by rw [push_add, add_mulVec, add_smul, add_sub_add_comm]; exact add_mem (a x m) (b x m)⟩⟩
  smul_mem' c _ a := ⟨fun A _ _ y h i => by simp [push_smul, a.1 A y h i], fun y π h => (a.2 y π h).elim fun s a =>
    ⟨c * s, fun x m => by rw [push_smul, smul_mulVec, mul_smul, ← smul_sub]; exact Submodule.smul_mem _ _ (a x m)⟩⟩

theorem bd_map {R L : Type} [CommRing R] [Field L] {rk} {C : MatrixComplex₂ R rk} {y : R →+* L} (τ : L →+* L) {i x} (h : x ∈ C.Bd y i) :
    τ ∘ x ∈ C.Bd (τ.comp y) i := by
  cases i with
  | zero => obtain rfl : x = 0 := h; exact funext fun _ => map_zero τ
  | succ i => obtain ⟨z, rfl⟩ := h; exact ⟨τ ∘ z, funext fun k => (τ.map_mulVec ((C.d i).map y) z k).symm⟩

theorem stable (s : Fixes G.O σ) (par : ∀ σ τ, G.k σ = G.k τ) {e} (h : e ∈ scal D) : (fun i a b β => σ (e i a b β)) ∈ scal D := by
  refine ⟨fun A _ _ y hy => ?_, fun y π ⟨hy, hπ, x, hx, nx⟩ => ?_⟩
  · have := @h.1 A _ ((algebraMap ℂ_[p] A).comp σ.toRingHom).toAlgebra y fun o => (hy o).trans (congrArg (algebraMap ℂ_[p] A) (s.eq o).symm)
    unfold Lev.push; simp only [Algebra.smul_def]; exact this
  obtain ⟨π', hπ', H⟩ := exists_conj s.symm par hπ
  have inv z : σ ((σ.symm : ℂ_[p] →+* ℂ_[p]) z) = z := by simp
  generalize (σ.symm : ℂ_[p] →+* ℂ_[p]) = τ at H inv
  have back {x} (h : x ∈ D.C.Bd (τ.comp y) G.q) : σ ∘ x ∈ D.C.Bd y G.q :=
    (show σ.toRingHom.comp (τ.comp y) = y from RingHom.ext fun _ => inv _) ▸ bd_map σ.toRingHom h
  have eig x (m : x ∈ D.E (.id _) y π) : τ ∘ x ∈ D.E (.id _) (τ.comp y) π' := by
    refine ⟨funext fun k => (τ.map_mulVec ((D.C.d _).map y) x k).symm.trans (by rw [m.1]; exact map_zero τ), fun v hv w hw j hj => ?_⟩
    rw [hπ'.1.2.1, ← hπ.1.2.1] at hj
    refine (m.2 v hv w hw j hj).imp fun n k => Set.mem_of_eq_of_mem (funext fun a => ?_) (bd_map τ k)
    rw [Function.comp_apply, τ.map_mulVec, Matrix.map_pow]
    refine congrArg (fun M => (M ^ n *ᵥ τ ∘ x) a) ?_
    ext a b; by_cases e : a = b <;> simp [H v hv, hπ'.1.2.1, hπ.1.2.1, e]
  obtain ⟨c, hc⟩ := h.2 (τ.comp y) π' ⟨fun o => σ.injective ((inv _).trans ((hy o).trans (s.eq o).symm)), hπ', _, eig x hx,
    fun k => nx (by simpa [Function.comp_def, inv] using back k)⟩
  exact ⟨σ c, fun x m => Set.mem_of_eq_of_mem (by ext; simp [mulVec, dotProduct, Lev.push, inv]) (back (hc _ (eig x m)))⟩

end ScalarProjection

theorem exists_proj {star Mx} {G : Geo B.toZ star Mx} (D : Lev G) (par : ∀ σ τ, G.k σ = G.k τ) : ∃ pr : D.GradedEndomorphismCoordinates ℂ_[p] →ₗ[ℂ_[p]] D.GradedEndomorphismCoordinates ℂ_[p],
    (∀ e : D.GradedEndomorphismCoordinates ℂ_[p], (∀ i a b β, e i a b β ∈ WittExtendedSubring G.O) → D.Scal (pr e)) ∧
    ∀ e, D.Chain (.id _) e → (∀ y π, D.OccursInComplex (.id _) y π → ∃ s, D.Acts (.id _) e y π s) → pr e = e := by
  obtain ⟨n, g, e, h1, h2, h3⟩ := ScalarProjection.echelon (ScalarProjection.ev D) (fun x y h => by funext i a b β; exact congrFun h ⟨i, a, b, β⟩) (ScalarProjection.scal D)
  have m j (k : ScalarProjection.ProjectionIndex D) : ScalarProjection.ev D (e j) k ∈ G.O := ScalarProjection.mem_O G.isO ((h1 j).2 k) fun σ s => by
    have c k : ScalarProjection.ev D (fun i a b β => σ (e j i a b β)) k = σ (ScalarProjection.ev D (e j) k) := rfl
    simpa [c, h2, apply_ite σ] using congrArg (ScalarProjection.ev D · k) (h3 _ (ScalarProjection.stable D s par (h1 j).1)).symm
  refine ⟨Fintype.linearCombination ℂ_[p] e ∘ₗ LinearMap.funLeft _ _ g ∘ₗ ScalarProjection.ev D, fun x hx => ⟨fun i a b β => ?_,
    show ∑ j, ScalarProjection.ev D x (g j) • e j ∈ ScalarProjection.scal D from sum_mem fun j _ => Submodule.smul_mem _ _ (h1 j).1⟩, fun x a b => h3 x ⟨a, b⟩⟩
  change ScalarProjection.ev D (∑ j, ScalarProjection.ev D x (g j) • e j) ⟨i, a, b, β⟩ ∈ _
  rw [map_sum, Finset.sum_apply]
  exact sum_mem fun j _ => mul_mem (hx _ _ _ _) (le_sup_left (a := G.O) (m j ⟨i, a, b, β⟩))

end ArtinSoluble.L.Multivectors.GermScalars
