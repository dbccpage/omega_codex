import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OuterAutomorphisms.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleCaseStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.ContinuousExtension

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Weights
open Matrix ProPGrothendieck
open ProPGrothendieck.SO (HasMultiplier₂)

theorem exists_eigenvalues_of_similitude {k n : Type} [Field k] [IsAlgClosed k] [Fintype n] [DecidableEq n]
    [Nonempty n] {M B : Matrix n n k} {u : k} (hB : B.det ≠ 0) (hu : u ≠ 0) (h : M * B * Mᵀ = u • B) :
    ∃ γ δ, γ * δ = u ∧ (∃ c ≠ 0, c ᵥ* M = γ • c) ∧ ∃ c ≠ 0, c ᵥ* M = δ • c := by
  obtain ⟨γ, hγ⟩ := Module.End.exists_eigenvalue M.vecMulLinear
  obtain ⟨c, hc⟩ := hγ.exists_hasEigenvector
  have eigen : c ᵥ* M = γ • c := hc.apply_eq_smul
  have ne : c ᵥ* B ≠ 0 := fun h => hc.2 (eq_zero_of_vecMul_eq_zero hB h)
  have dual : γ • (M *ᵥ (c ᵥ* B)) = u • (c ᵥ* B) := by
    have := congrArg (c ᵥ* ·) h
    simpa only [← vecMul_vecMul, eigen, smul_vecMul, vecMul_transpose, vecMul_smul, mulVec_smul] using this
  have hγ : γ ≠ 0 := fun h => smul_ne_zero hu ne (by rw [← dual, h, zero_smul])
  obtain ⟨d, hd, e⟩ := (exists_vecMul_eq_zero_iff (M := M - (γ⁻¹ * u) • 1)).2 <|
    exists_mulVec_eq_zero_iff.1 ⟨_, ne, by
      rw [sub_mulVec, smul_mulVec, one_mulVec, mul_smul, ← dual, inv_smul_smul₀ hγ, sub_self]⟩
  rw [vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero] at e
  exact ⟨γ, _, mul_inv_cancel_left₀ hγ u, ⟨c, hc.2, eigen⟩, d, hd, e⟩

variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {s t : MulAut Y.Q} {u v : ℤ_[p]ˣ}

theorem cupProduct_multiplier_unique (hu : HasMultiplier₂ s u) (hv : HasMultiplier₂ s v) : u = v := by
  obtain ⟨l, m, hl, hm, one⟩ := FinitelyGeneratedFields.et_ex_one Y.sf
  exact Units.ext (by simpa only [one, mul_one] using (hu.2 l m hl hm).symm.trans (hv.2 l m hl hm))

theorem multiplier_map_mul (hs : HasMultiplier₂ s u) (ht : HasMultiplier₂ t v) : HasMultiplier₂ (s * t) (u * v) :=
  ⟨hs.1.comp ht.1, fun l m hl hm => by
    rw [mul_comm u, Units.val_mul, mul_assoc, ← hs.2 l m hl hm]
    exact ht.2 (l.comp s.toMonoidHom) (m.comp s.toMonoidHom) (hl.comp hs.1) (hm.comp hs.1)⟩

theorem cupProduct_multiplier_conj (d : Y.Q) : HasMultiplier₂ (MulAut.conj d) 1 :=
  ⟨IsTopologicalGroup.continuous_conj d, fun l m _ _ => by simp [om]⟩

theorem exists_multiplier {E : Type} [Group E] [TopologicalSpace E] (α : E →* MulAut Y.Q)
    (hα : Continuous fun z : E × Y.Q => α z.1 z.2) : ∃ μ : E →* ℤ_[p]ˣ, Continuous μ ∧ ∀ e, HasMultiplier₂ (α e) (μ e) := by
  have (e : E) : ∃ u, HasMultiplier₂ (α e) u :=
    have c : Continuous (α e) := hα.comp (.prodMk_right e)
    (SO.H.exists_actsOnSecondHomologyBy c).imp fun u h => ⟨c, (SurfaceActionWeightCriterion.h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 h⟩
  choose μ hμ using this
  refine ⟨.mk' μ fun a b => cupProduct_multiplier_unique (hμ _) ?_, ?_, hμ⟩
  · rw [map_mul]
    exact multiplier_map_mul (hμ a) (hμ b)
  obtain ⟨l, m, hl, hm, one⟩ := FinitelyGeneratedFields.et_ex_one Y.sf
  have entry (y) {l : Y.Q →* Multiplicative ℤ_[p]} (h : Continuous l) : Continuous fun e => (l (α e y)).toAdd :=
    h.comp (hα.comp (.prodMk_left y))
  have : Continuous fun e => om p (α e ∘ Y.a) (α e ∘ Y.b) l m :=
    continuous_finsetSum _ fun i _ => ((entry _ hl).mul (entry _ hm)).sub ((entry _ hl).mul (entry _ hm))
  refine Units.isOpenEmbedding_val.isInducing.continuous_iff.2 (this.congr fun e => ?_)
  rw [(hμ e).2 l m hl hm, one, mul_one]
  rfl

def IsEigenvalue (O : OpenSubgroup Y.Q) (s : MulAut Y.Q) (γ : ℂ_[p]) : Prop :=
  ∃ l ∈ AbsoluteGenusZero.PadicComplexHoms p (∅ : Set O), l ≠ 0 ∧ ∀ x y : O, y = s x → l y = γ * l x

theorem exists_eigenvalues (h : HasMultiplier₂ s u) :
    ∃ γ δ, γ * δ = zC p u ∧ IsEigenvalue ⊤ s γ ∧ IsEigenvalue ⊤ s δ := by
  have : Nonempty (Fin Y.g) := ⟨⟨0, two_pos.trans_le Y.sf.1⟩⟩
  choose l hl ha hb using fun i : Fin Y.g ⊕ Fin Y.g =>
    FinitelyGeneratedFields.et_ex Y.sf (fun k => if i = .inl k then 1 else 0) fun k => if i = .inr k then 1 else 0
  let x := Sum.elim Y.a Y.b
  let M (f : Y.Q → Y.Q) := Matrix.of fun i k => zC p (l i (f (x k))).toAdd
  have one : M id = 1 := by
    ext i (k | k) <;> simp [M, x, ha, hb, one_apply, apply_ite (zC p)]
  have cup (f i k) : (M f * J (Fin Y.g) ℂ_[p] * (M f)ᵀ) i k =
      -zC p (om p (f ∘ Y.a) (f ∘ Y.b) (l i) (l k)) := by
    simp [M, x, J, Matrix.mul_apply, one_apply, om, sub_eq_add_neg, Finset.sum_add_distrib]
  have similitude : M s * J (Fin Y.g) ℂ_[p] * (M s)ᵀ = zC p u • (M id * J (Fin Y.g) ℂ_[p] * (M id)ᵀ) := by
    ext i k
    rw [Matrix.smul_apply, cup, cup, h.2 _ _ (hl i) (hl k), map_mul, smul_neg]
    rfl
  rw [one, transpose_one, mul_one, one_mul] at similitude
  have key {γ : ℂ_[p]} : (∃ c ≠ 0, c ᵥ* M s = γ • c) → IsEigenvalue ⊤ s γ := by
    rintro ⟨c, ne, hc⟩
    let f (y : Y.Q) := ∑ i, c i * zC p (l i y).toAdd
    have cont : Continuous f := continuous_finsetSum _ fun i _ => continuous_const.mul (MotivicMarkedExtensions.continuous_and_injective_zC.1.comp (hl i))
    have add (y z) : f (y * z) = f y + f z := by
      simp only [f, map_mul, toAdd_mul, map_add, mul_add, Finset.sum_add_distrib]
    have value (k) : f (x k) = c k := congrFun (show c ᵥ* M id = c by rw [one, vecMul_one]) k
    let F : Y.Q →* Multiplicative ℂ_[p] := .mk' (fun y => .ofAdd (f (s y) - γ * f y)) fun y z => by
      rw [← ofAdd_add, map_mul, add, add, mul_add, add_sub_add_comm]
    have : (fun y => f (s y)) = fun y => γ * f y :=
      (cont.comp h.1).ext_on (PadicSimpsonCocycles.dense_closure_of_isProPSurfaceGroup x Y.pro Y.sf) (continuous_const.mul cont) fun y hy =>
        sub_eq_zero.1 <| ofAdd_eq_one.1 <| (Subgroup.closure_le F.ker).2 (Set.range_subset_iff.2 fun k =>
          ofAdd_eq_one.2 (by rw [value, sub_eq_zero]; exact congrFun hc k)) hy
    exact ⟨fun y => f y, ⟨cont.comp continuous_subtype_val, fun _ _ => add _ _, nofun⟩,
      fun e => ne (funext fun k => (value k).symm.trans (congrFun e ⟨x k, trivial⟩)),
      fun y z e => (congrArg f e).trans (congrFun this y)⟩
  obtain ⟨γ, δ, e, hγ, hδ⟩ := exists_eigenvalues_of_similitude (isUnit_det_J _ _).ne_zero
    (u.isUnit.map (zC p)).ne_zero similitude
  exact ⟨γ, δ, e, key hγ, key hδ⟩

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Weights
