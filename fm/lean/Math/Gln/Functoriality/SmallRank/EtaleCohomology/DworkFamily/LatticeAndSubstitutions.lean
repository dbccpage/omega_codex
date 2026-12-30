import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.DiagonalHypersurfaceVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.ProjectiveHypersurfaces
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkPullbackFunctoriality
open DworkFibreRepresentation

section lat
variable (l : ℕ) [Fact l.Prime]

theorem cohomology_pullback_id (X : Scheme.{0}) (r : ℕ) : pb l (𝟙 X) r = LinearMap.id := by
  unfold pb
  rw [(EtaleCohomologyTheory.weilCoh l).pull_id]
  exact LinearMap.baseChange_id

theorem cohomology_pullback_comp {X Y Z : Scheme.{0}} (a : X ⟶ Y) (b : Y ⟶ Z) (r : ℕ) :
    pb l (a ≫ b) r = pb l a r ∘ₗ pb l b r := by
  unfold pb
  rw [(EtaleCohomologyTheory.weilCoh l).pull_comp, LinearMap.baseChange_comp]

def gen {X : Scheme.{0}} {r : ℕ} (t : EtaleCohomologyTheory.IntegralAdicCohomology l X r) : V l X r :=
  (1 : Ql l) ⊗ₜ[ℚ_[l]] (show (EtaleCohomologyTheory.W l).H X r from (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] t)

theorem exists_pullback_gen_eq_gen {X Y : Scheme.{0}} (f : X ⟶ Y) (r : ℕ) (t : EtaleCohomologyTheory.IntegralAdicCohomology l Y r) :
    ∃ t' : EtaleCohomologyTheory.IntegralAdicCohomology l X r, pb l f r (gen l t) = gen l t' :=
  ⟨_, rfl⟩

theorem pullback_mem_lattice {X Y : Scheme.{0}} (f : X ⟶ Y) (r : ℕ) (v : V l Y r) (hv : v ∈ Lat l Y r) :
    pb l f r v ∈ Lat l X r := by
  induction hv using Submodule.span_induction with
  | mem x h =>
    obtain ⟨t, rfl⟩ := h
    obtain ⟨t', e⟩ := exists_pullback_gen_eq_gen l f r t
    exact e ▸ Submodule.subset_span ⟨t', rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have : pb l f r (a • x) = a • pb l f r x := map_smul (pb l f r) (a : Ql l) x
    rw [this]
    exact Submodule.smul_mem _ a hx
end lat

section sub
variable {R : Type} [CommRing R] {M : ℕ} {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)}

theorem sub_uniq (hi : IsClosedImmersion i) {ξ : Fin (M + 1) → R} {p : Equiv.Perm (Fin (M + 1))} {α β : X ⟶ X}
    (h : IsSub i ξ p α) (h' : IsSub i ξ p β) : α = β := by
  refine ext_loc _ _ fun x => ?_
  obtain ⟨B, g, a, h1, h2, h3⟩ := HypersurfaceAutomorphism.nb i x
  refine ⟨_, g, h1, h2, ?_⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (g ≫ i ≫ ProjSpace.π R M)
  have c := h.2.2 B g a φ h3 hφ.symm
  have c' := h'.2.2 B g a φ h3 hφ.symm
  have e : (g ≫ α ≫ i) ≫ ProjSpace.π R M = (g ≫ β ≫ i) ≫ ProjSpace.π R M := by
    simp only [Category.assoc, h.2.1, h'.2.1]
  have := IsHomogeneousCoords.uniq c c' e
  rw [← cancel_mono i]
  simpa only [Category.assoc] using this

theorem isSub_substitution_of_exists {ξ : Fin (M + 1) → R} {p : Equiv.Perm (Fin (M + 1))} (h : ∃ α, IsSub i ξ p α) :
    IsSub i ξ p (sm i ξ p) := by
  unfold sm
  rw [dif_pos h]
  exact h.choose_spec

theorem sub_id : IsSub i (fun _ => 1) 1 (𝟙 X) := by
  refine ⟨inferInstance, by simp, fun B g a φ c e => ?_⟩
  simpa using c

theorem sub_comp {ξ ξ' : Fin (M + 1) → R} {p p' : Equiv.Perm (Fin (M + 1))} {α β : X ⟶ X}
    (h : IsSub i ξ p α) (h' : IsSub i ξ' p' β) :
    IsSub i (fun k => ξ' k * ξ (p' k)) (p * p') (α ≫ β) := by
  have := h.1
  have := h'.1
  refine ⟨inferInstance, ?_, fun B g a φ c e => ?_⟩
  · rw [Category.assoc, h'.2.1, h.2.1]
  · have c1 := h.2.2 B g a φ c e
    have e1 : (g ≫ α) ≫ i ≫ ProjSpace.π R M = Spec.map φ := by
      rw [Category.assoc, h.2.1, e]
    have c2 := h'.2.2 B (g ≫ α) _ φ (by simpa only [Category.assoc] using c1) e1
    have : (fun k => φ.hom (ξ' k * ξ (p' k)) * a ((p * p') k)) =
        fun k => φ.hom (ξ' k) * (φ.hom (ξ (p' k)) * a (p (p' k))) := by
      funext k
      simp only [map_mul, Equiv.Perm.mul_apply, mul_assoc]
    rw [this]
    simpa only [Category.assoc] using c2

theorem isSub_substitution_of_eval_scaled {F : MvPolynomial (Fin (M + 1)) R} (h : Hyp M F i) (ξ : Fin (M + 1) → Rˣ)
    (p : Equiv.Perm (Fin (M + 1))) (v : Rˣ)
    (hv : ∀ (B : Type) [CommRing B] (φ : R →+* B) (a : Fin (M + 1) → B),
      eval₂Hom φ (fun k => φ (ξ k) * a (p k)) F = φ v * eval₂Hom φ a F) :
    IsSub i (fun k => ξ k) p (sm i (fun k => ξ k) p) := by
  obtain ⟨α, h1, h2, h3⟩ := aut R M F X i ξ p v h hv
  exact isSub_substitution_of_exists ⟨α, h1, h2, h3⟩
end sub
end DworkPullbackFunctoriality

theorem auxiliary_property₂ : T.SubstitutionAutomorphismUnique := fun {_} _ {_} {_} i ξ p α hi h =>
  DworkPullbackFunctoriality.sub_uniq hi (DworkPullbackFunctoriality.isSub_substitution_of_exists ⟨α, h⟩) h

theorem pullback_lattice_statement : T.PullbackPreservesLattice := fun l _ =>
  ⟨DworkPullbackFunctoriality.cohomology_pullback_id l, DworkPullbackFunctoriality.cohomology_pullback_comp l, DworkPullbackFunctoriality.pullback_mem_lattice l⟩
end DworkFamily.G
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra

theorem isSub_substitution_hypersurface {R : Type} [CommRing R] {M : ℕ} {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)}
    {F : MvPolynomial (Fin (M + 1)) R} (h : Hyp M F i) (ξ : Fin (M + 1) → Rˣ)
    (p : Equiv.Perm (Fin (M + 1))) (v : Rˣ)
    (hv : ∀ (B : Type) [CommRing B] (φ : R →+* B) (a : Fin (M + 1) → B),
      eval₂Hom φ (fun k => φ (ξ k) * a (p k)) F = φ v * eval₂Hom φ a F) :
    DworkFibreRepresentation.IsSub i (fun k => ξ k) p (DworkFibreRepresentation.sm i (fun k => ξ k) p) :=
  DworkPullbackFunctoriality.isSub_substitution_of_eval_scaled h ξ p v hv

namespace DworkPullbackFunctoriality
open DworkFibreRepresentation

section form
variable {R B : Type} [CommRing R] [CommRing B] {M : ℕ}

theorem eval_dworkForm (φ : R →+* B) (c τ : R) (b : Fin (M + 1) → B) :
    eval₂Hom φ b (dwF M c τ) =
      ∑ k, φ (if k = 0 then c else 1) * b k ^ (M + 1) - φ (((M + 1 : ℕ) : R) * τ) * ∏ k, b k := by
  simp only [dwF, map_sub, map_sum, map_mul, map_pow, map_prod, eval₂Hom_C, eval₂Hom_X']

theorem eval_dworkForm_diagonal_invariant (c τ : R) (ξ : Fin (M + 1) → Rˣ) (h1 : ∀ k, (ξ k : R) ^ (M + 1) = 1) (h2 : ∏ k, (ξ k : R) = 1)
    (φ : R →+* B) (a : Fin (M + 1) → B) :
    eval₂Hom φ (fun k => φ (ξ k) * a ((1 : Equiv.Perm (Fin (M + 1))) k)) (dwF M c τ) =
      φ ((1 : Rˣ) : R) * eval₂Hom φ a (dwF M c τ) := by
  rw [eval_dworkForm, eval_dworkForm]
  simp only [Equiv.Perm.one_apply, Units.val_one, map_one, one_mul, mul_pow, Finset.prod_mul_distrib, ← map_pow, h1,
    ← map_prod, h2]

theorem eval_dworkForm_perm_invariant (c τ : R) (p : Equiv.Perm (Fin (M + 1))) (h0 : p 0 = 0) (φ : R →+* B) (a : Fin (M + 1) → B) :
    eval₂Hom φ (fun k => φ (((fun _ => 1 : Fin (M + 1) → Rˣ) k : Rˣ) : R) * a (p k)) (dwF M c τ) =
      φ ((1 : Rˣ) : R) * eval₂Hom φ a (dwF M c τ) := by
  rw [eval_dworkForm, eval_dworkForm]
  simp only [Units.val_one, map_one, one_mul]
  rw [Equiv.prod_comp p a]
  congr 1
  rw [← Equiv.sum_comp p (fun k => φ (if k = 0 then c else 1) * a k ^ (M + 1))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : p k = 0 ↔ k = 0 := ⟨fun e => p.injective (e.trans h0.symm), fun e => e ▸ h0⟩
  simp only [this]
end form

section perm
variable {M : ℕ}

theorem pm_one : pm M 1 = 1 := Equiv.ext fun k => (ZMod.finEquiv (M + 1)).injective (by
  rw [zmod_finEquiv_eq_val, zmod_finEquiv_eq_val, mulPerm_val_cast₂ isUnit_one, one_mul]
  rfl)

theorem mulPerm_mul {b b' : ZMod (M + 1)} (hb : IsUnit b) (hb' : IsUnit b') : pm M (b * b') = pm M b * pm M b' :=
  Equiv.ext fun k => (ZMod.finEquiv (M + 1)).injective (by
    rw [zmod_finEquiv_eq_val, zmod_finEquiv_eq_val, Equiv.Perm.mul_apply, mulPerm_val_cast₂ (hb.mul hb'), mulPerm_val_cast₂ hb, mulPerm_val_cast₂ hb', mul_assoc])

theorem isUnit_of_memPowersMod {n u : ℕ} {b : ZMod (M + 1)} (hp : DworkFamily.Par (M + 1) n u) (h : DworkFamily.MemPowersMod (M + 1) n u b) : IsUnit b := by
  obtain ⟨j, _, rfl⟩ := h
  have : IsOfFinOrder (u : ZMod (M + 1)) := orderOf_pos_iff.1 (hp.ord ▸ hp.np.pos)
  exact this.isUnit.pow j

theorem one_mem : (fun _ => 1 : Fin (M + 1) → Qb) ∈ DiagonalProductOneGroup M := ⟨fun _ => one_pow _, Finset.prod_const_one⟩

theorem mul_mem_diagonalGroup {ξ ξ' : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalProductOneGroup M) (h' : ξ' ∈ DiagonalProductOneGroup M) : ξ * ξ' ∈ DiagonalProductOneGroup M :=
  ⟨fun k => by rw [Pi.mul_apply, mul_pow, h.1, h'.1, one_mul], by
    simp only [Pi.mul_apply, Finset.prod_mul_distrib, h.2, h'.2, one_mul]⟩

theorem comp_perm_mem_diagonalGroup {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalProductOneGroup M) (p : Equiv.Perm (Fin (M + 1))) :
    (fun k => ξ (p k)) ∈ DiagonalProductOneGroup M :=
  ⟨fun k => h.1 _, (Equiv.prod_comp p ξ).trans h.2⟩
end perm

section sub
variable {M : ℕ} {c τ : Qb} {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ Qb M)}

theorem sub_cast {ξ ξ' : Fin (M + 1) → Qb} {p p' : Equiv.Perm (Fin (M + 1))} {α : X ⟶ X} (h : IsSub i ξ p α)
    (e1 : ξ = ξ') (e2 : p = p') : IsSub i ξ' p' α := e1 ▸ e2 ▸ h

theorem sub_h (H : Hyp M (dwF M c τ) i) {ξ : Fin (M + 1) → Qb} (hξ : ξ ∈ DiagonalProductOneGroup M) :
    IsSub i ξ 1 ((hAct i (RingHom.id Qb)).h ξ) := by
  have h0 : ∀ k, ξ k ≠ 0 := fun k e => by
    have := hξ.1 k
    rw [e, zero_pow (Nat.succ_ne_zero _)] at this
    exact zero_ne_one this
  exact isSub_substitution_hypersurface H (fun k => Units.mk0 (ξ k) (h0 k)) 1 1 fun B _ φ a =>
    eval_dworkForm_diagonal_invariant c τ _ (fun k => hξ.1 k) hξ.2 φ a

theorem sub_p (H : Hyp M (dwF M c τ) i) (b : ZMod (M + 1)) :
    IsSub i (fun _ => 1) (pm M b) ((hAct i (RingHom.id Qb)).p b) :=
  isSub_substitution_hypersurface H (fun _ => 1) (pm M b) 1 fun B _ φ a => eval_dworkForm_perm_invariant c τ (pm M b) (mulPerm_zero₂ b) φ a
end sub

section lat
variable (l : ℕ) [Fact l.Prime] {X : Scheme.{0}} {r : ℕ}

theorem algebraMap_padicInt_mem_integers₂ (z : ℤ_[l]) : algebraMap ℚ_[l] (Ql l) (z : ℚ_[l]) ∈ Ol l := by
  refine (Valuation.mem_valuationSubring_iff _ _).2 ?_
  rw [PadicAlgCl.valuation_def]
  have : ‖algebraMap ℚ_[l] (Ql l) (z : ℚ_[l])‖ ≤ 1 :=
    (PadicAlgCl.norm_extends l (z : ℚ_[l])).trans_le (PadicInt.norm_le_one z)
  exact NNReal.coe_le_coe.1 (by simpa using this)

theorem pure_eq (s : Ql l) (q : ℚ_[l]) (t : EtaleCohomologyTheory.IntegralAdicCohomology l X r) :
    (s ⊗ₜ[ℚ_[l]] (show (EtaleCohomologyTheory.W l).H X r from q ⊗ₜ[ℤ_[l]] t) : V l X r) =
      (s * algebraMap ℚ_[l] (Ql l) q) • gen l t := by
  have e : (show (EtaleCohomologyTheory.W l).H X r from q ⊗ₜ[ℤ_[l]] t) =
      q • (show (EtaleCohomologyTheory.W l).H X r from (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] t) := by
    show q ⊗ₜ[ℤ_[l]] t = q • ((1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] t)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [e, ← TensorProduct.smul_tmul, gen, TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.smul_def, mul_comm]

theorem gen_smul (z : ℤ_[l]) (t : EtaleCohomologyTheory.IntegralAdicCohomology l X r) :
    gen l (z • t) = algebraMap ℚ_[l] (Ql l) (z : ℚ_[l]) • gen l t := by
  have e : (show (EtaleCohomologyTheory.W l).H X r from (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] (z • t)) =
      (show (EtaleCohomologyTheory.W l).H X r from (z : ℚ_[l]) ⊗ₜ[ℤ_[l]] t) := by
    show (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] (z • t) = (z : ℚ_[l]) ⊗ₜ[ℤ_[l]] t
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  have := pure_eq l 1 (z : ℚ_[l]) t
  rw [one_mul] at this
  rw [← this, gen, e]

theorem gen_add (s t : EtaleCohomologyTheory.IntegralAdicCohomology l X r) : gen l (s + t) = gen l s + gen l t := by
  have e : (show (EtaleCohomologyTheory.W l).H X r from (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] (s + t)) =
      (show (EtaleCohomologyTheory.W l).H X r from (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] s) + (show (EtaleCohomologyTheory.W l).H X r from (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] t) :=
    TensorProduct.tmul_add _ _ _
  rw [gen, e, TensorProduct.tmul_add]
  rfl

theorem gen_zero : gen l (0 : EtaleCohomologyTheory.IntegralAdicCohomology l X r) = 0 := by
  have e : (show (EtaleCohomologyTheory.W l).H X r from (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] (0 : EtaleCohomologyTheory.IntegralAdicCohomology l X r)) = 0 := TensorProduct.tmul_zero _ _
  rw [gen, e, TensorProduct.tmul_zero]

theorem lat_gen (t : EtaleCohomologyTheory.IntegralAdicCohomology l X r) : gen l t ∈ Lat l X r := Submodule.subset_span ⟨t, rfl⟩

theorem lat_fg [Module.Finite ℤ_[l] (EtaleCohomologyTheory.IntegralAdicCohomology l X r)] : (Lat l X r).FG := by
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ_[l] (EtaleCohomologyTheory.IntegralAdicCohomology l X r)).FG)
  refine ⟨S.image (gen l), le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)⟩
  · intro v hv
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    exact lat_gen l t
  · rintro v ⟨t, rfl⟩
    have ht : t ∈ Submodule.span ℤ_[l] (S : Set (EtaleCohomologyTheory.IntegralAdicCohomology l X r)) := hS ▸ Submodule.mem_top
    show gen l t ∈ _
    induction ht using Submodule.span_induction with
    | mem x h => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 h)))
    | zero => rw [gen_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [gen_add]; exact add_mem hx hy
    | smul z x _ hx =>
      rw [gen_smul]
      exact Submodule.smul_mem _ (⟨_, algebraMap_padicInt_mem_integers₂ l z⟩ : Ol l) hx

theorem lat_span : Submodule.span (Ql l) (Lat l X r : Set (V l X r)) = ⊤ := by
  have key : ∀ (w : ℚ_[l] ⊗[ℤ_[l]] EtaleCohomologyTheory.IntegralAdicCohomology l X r) (s : Ql l),
      (s ⊗ₜ[ℚ_[l]] (show (EtaleCohomologyTheory.W l).H X r from w) : V l X r) ∈
        Submodule.span (Ql l) (Lat l X r : Set (V l X r)) := by
    intro w s
    induction w using TensorProduct.induction_on with
    | zero =>
      have e : (show (EtaleCohomologyTheory.W l).H X r from (0 : ℚ_[l] ⊗[ℤ_[l]] EtaleCohomologyTheory.IntegralAdicCohomology l X r)) = 0 := rfl
      rw [e, TensorProduct.tmul_zero]
      exact zero_mem _
    | tmul q t =>
      rw [pure_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (lat_gen l t))
    | add a b ha hb =>
      have e : (show (EtaleCohomologyTheory.W l).H X r from a + b) = (show (EtaleCohomologyTheory.W l).H X r from a) + (show (EtaleCohomologyTheory.W l).H X r from b) := rfl
      rw [e, TensorProduct.tmul_add]
      exact add_mem ha hb
  refine eq_top_iff.2 fun x _ => ?_
  induction x using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul s w => exact key w s
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
end lat
end DworkPullbackFunctoriality

open DworkFibreRepresentation DworkPullbackFunctoriality in
theorem dwork_cohomology_system_Qbar : T.DworkCohomologySystem := by
  intro l _ M n u c τ X i hM hp hl hc hτ H
  have hu : IsUnit (((M + 1 : ℕ)) : Qb) := (Nat.cast_ne_zero.2 (Nat.succ_ne_zero M)).isUnit
  have hcr := (dworkFormJacobianCriterion_holds Qb M hM).1 c τ
  have sp : UnitarySimilitudeShimura.SP (M - 1) (i ≫ ProjSpace.π Qb M) :=
    hypersurfaceSmoothProjective_holds Qb M (M + 1) _ X i hM (Nat.succ_pos _) hcr.1 H (hcr.2 hu hc.isUnit (sub_ne_zero.2 hτ).isUnit)
  refine ⟨sp, fun r => ?_⟩
  have hT := (EtaleCohomologyTheory.allFin_of_smoothProper (l := l) sp).fg r
  have hF : Module.Finite ℚ_[l] ((EtaleCohomologyTheory.W l).H X r) := ((EtaleCohomologyTheory.weilCoh l).fin _ _ sp).1 r
  exact
  { par := hp
    lN := hl
    fd := Module.Finite.base_change ℚ_[l] (Ql l) _
    fg := lat_fg l
    span := lat_span l
    D1 := by
      rw [sub_uniq H.1 (sub_h H one_mem) sub_id]
      exact cohomology_pullback_id l X r
    Dm := fun ξ hξ ξ' hξ' => by
      rw [← cohomology_pullback_comp]
      exact congrArg (pb l · r) (sub_uniq H.1 (sub_h H (mul_mem_diagonalGroup hξ hξ'))
        (sub_cast (sub_comp (sub_h H hξ) (sub_h H hξ')) (funext fun k => mul_comm _ _) (mul_one _)))
    DL := fun ξ _ v hv => pullback_mem_lattice l _ r v hv
    P1 := by
      have h := sub_p H (1 : ZMod (M + 1))
      rw [pm_one] at h
      rw [sub_uniq H.1 h sub_id]
      exact cohomology_pullback_id l X r
    Pm := fun b b' hb hb' => by
      have ub := isUnit_of_memPowersMod hp hb
      have ub' := isUnit_of_memPowersMod hp hb'
      rw [← cohomology_pullback_comp]
      exact congrArg (pb l · r) (sub_uniq H.1 (sub_cast (sub_p H (b * b')) (funext fun k => (mul_one _).symm) (mulPerm_mul ub ub'))
        (sub_comp (sub_p H b) (sub_p H b')))
    PermMem := fun b _ v hv => pullback_mem_lattice l _ r v hv
    PD := fun b hb ξ hξ => by
      rw [← cohomology_pullback_comp, ← cohomology_pullback_comp]
      exact congrArg (pb l · r) (sub_uniq H.1
        (sub_cast (sub_comp (sub_h H hξ) (sub_p H b)) rfl (one_mul _))
        (sub_cast (sub_comp (sub_p H b) (sub_h H (comp_perm_mem_diagonalGroup hξ (pm M b))))
          (funext fun k => by simp) (mul_one _))) }
end DworkFamily.G
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkSubstitutionScaling
open DworkFibreRepresentation

theorem cg {R R' : Type} [CommRing R] [CommRing R'] {M : ℕ} {X X' : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)}
    {i' : X' ⟶ Proj (HomogeneousGrading₂ R' M)} {ψ ψ' : R' →+* R} {ξ ξ' : Fin (M + 1) → R} {p p' : Equiv.Perm (Fin (M + 1))}
    {α : X ⟶ X'} (h : ScalesAndPermutesCoordinates i i' ψ ξ p α) (e1 : ψ = ψ') (e2 : ∀ k, ξ k = ξ' k) (e3 : p = p') :
    ScalesAndPermutesCoordinates i i' ψ' ξ' p' α := by
  obtain rfl := e1
  obtain rfl := e3
  obtain rfl : ξ = ξ' := funext e2
  exact h

theorem eff_rw {R R' : Type} [CommRing R] [CommRing R'] {M : ℕ} {X X' : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)}
    {i' : X' ⟶ Proj (HomogeneousGrading₂ R' M)} {ψ : R' →+* R} {ξ : Fin (M + 1) → R} {α β : X ⟶ X'} (h : α = β)
    (E : Eff i i' ψ ξ β) : Eff i i' ψ ξ α := h ▸ E

section pb
variable (l : ℕ) [Fact l.Prime] (r : ℕ)
theorem pullback_comp_of_comm_sq {X Y Z W : Scheme.{0}} {a : X ⟶ Y} {b : Y ⟶ W} {c : X ⟶ Z} {d : Z ⟶ W} (h : a ≫ b = c ≫ d) :
    pb l a r ∘ₗ pb l b r = pb l c r ∘ₗ pb l d r := by
  rw [← (pullback_lattice_statement l).2.1, ← (pullback_lattice_statement l).2.1, h]
end pb

variable {M : ℕ}

abbrev up (w : Qb) : Fin (M + 1) → Qb := Function.update (fun _ => 1) 0 w

theorem up_zero (w : Qb) : up (M := M) w 0 = w := Function.update_self _ _ _
theorem up_ne (w : Qb) {k : Fin (M + 1)} (h : k ≠ 0) : up (M := M) w k = 1 := Function.update_of_ne h _ _
theorem prod_up (w : Qb) : ∏ k, up (M := M) w k = w := by
  rw [Finset.prod_update_of_mem (Finset.mem_univ 0)]
  simp
theorem up_pow {w : Qb} (h : w ^ (M + 1) = 1) (k : Fin (M + 1)) : up (M := M) w k ^ (M + 1) = 1 := by
  by_cases e : k = 0
  · rw [e, up_zero, h]
  · rw [up_ne _ e, one_pow]
theorem mulPerm_eq_zero_iff (b : ZMod (M + 1)) (k : Fin (M + 1)) : pm M b k = 0 ↔ k = 0 := by
  constructor
  · intro e
    apply (pm M b).injective
    rw [e, mulPerm_zero₂]
  · intro e
    rw [e, mulPerm_zero₂]
theorem up_mulPerm_qbar (w : Qb) (b : ZMod (M + 1)) (k : Fin (M + 1)) : up (M := M) w (pm M b k) = up w k := by
  by_cases e : k = 0
  · rw [e, mulPerm_zero₂]
  · rw [up_ne _ e, up_ne _ fun h => e ((mulPerm_eq_zero_iff b k).1 h)]

variable (hM : 1 ≤ M) (n u : ℕ)

instance iq_mono (c τ : Qb) : Mono (iq hM n u c τ) := (dworkFibreBaseChangeData hM n u c τ).mono

theorem effP_substitution {c τ : Qb} (ξ : Fin (M + 1) → Qb) (p : Equiv.Perm (Fin (M + 1))) (h0 : p 0 = 0)
    (hx : ∀ k, ξ k ^ (M + 1) = 1) (ht : τ * ∏ k, ξ k = τ) :
    ScalesAndPermutesCoordinates (iq hM n u c τ) (iq hM n u c τ) (RingHom.id Qb) ξ p (sm (iq hM n u c τ) ξ p) :=
  (isSub_iff.1 (substitutionMap_isSubstitution_dwork (iqH hM n u c τ) ξ p h0 hx ht)).2

theorem h_e {c τ : Qb} {ξ : Fin (M + 1) → Qb} (hξ : ξ ∈ DiagonalProductOneGroup M) :
    ScalesAndPermutesCoordinates (iq hM n u c τ) (iq hM n u c τ) (RingHom.id Qb) ξ 1 ((fA hM n u c τ).h ξ) :=
  effP_substitution hM n u ξ 1 rfl hξ.1 (by rw [hξ.2, mul_one])

theorem p_e {c τ : Qb} (b : ZMod (M + 1)) :
    ScalesAndPermutesCoordinates (iq hM n u c τ) (iq hM n u c τ) (RingHom.id Qb) (fun _ => 1) (pm M b) ((fA hM n u c τ).p b) :=
  effP_substitution hM n u _ _ (mulPerm_zero₂ b) (fun _ => one_pow _) (by simp)

theorem d_e {c τ z : Qb} (hz : z ^ (M + 1) = 1) (ht : τ * z = τ) :
    ScalesAndPermutesCoordinates (iq hM n u c τ) (iq hM n u c τ) (RingHom.id Qb) (up z) 1 ((fA hM n u c τ).d z) :=
  effP_substitution hM n u (up z) 1 rfl (up_pow hz) (by rw [prod_up, ht])

theorem gm_e {c τ : Qb} {g : G} (hg : g ∈ Gal (k0 (M := M) n u c τ)) :
    ScalesAndPermutesCoordinates (iq hM n u c τ) (iq hM n u c τ) (g : Qb →+* Qb) (fun _ => 1) 1 (gm hM n u c τ g) := by
  have hk := fix_k0 (M := M) n u c τ hg
  refine ScalesAndPermutesCoordinates.of_eff ?_
  refine (dworkFibreBaseChangeData hM n u c τ).lift _ _ _ _ ?_ ?_
  · have e := (dworkFibreBaseChangeData hM n u c τ).snd
    refine (FermatDiagonalActionJacobiCount.galMap_snd hk).trans ?_
    rw [← Category.assoc]
    exact congrArg (· ≫ _) e.symm
  · have e := (dworkFibreBaseChangeData hM n u c τ).fst
    rw [hk]
    have e2 : gm hM n u c τ g ≫ pullback.fst _ _ = pullback.fst _ _ := FermatDiagonalActionJacobiCount.galMap_fst hk
    exact eff_rw e2 e

theorem gm_mul {c τ : Qb} {g g' : G} (hg : g ∈ Gal (k0 (M := M) n u c τ)) (hg' : g' ∈ Gal (k0 (M := M) n u c τ)) :
    gm hM n u c τ (g * g') = gm hM n u c τ g ≫ gm hM n u c τ g' :=
  ScalesAndPermutesCoordinates.uniq (gm_e hM n u (mul_mem hg hg'))
    (cg (ScalesAndPermutesCoordinates.comp (gm_e hM n u hg) (gm_e hM n u hg')) (RingHom.ext fun _ => rfl) (fun k => by simp) (by simp))

theorem gm_one {c τ : Qb} : gm hM n u c τ 1 = 𝟙 _ :=
  ScalesAndPermutesCoordinates.uniq (gm_e hM n u (one_mem _)) (cg ScalesAndPermutesCoordinates.id' (RingHom.ext fun _ => rfl) (fun _ => rfl) rfl)

theorem gm_p {c τ : Qb} {g : G} (hg : g ∈ Gal (k0 (M := M) n u c τ)) (b : ZMod (M + 1)) :
    gm hM n u c τ g ≫ (fA hM n u c τ).p b = (fA hM n u c τ).p b ≫ gm hM n u c τ g :=
  ScalesAndPermutesCoordinates.uniq (ScalesAndPermutesCoordinates.comp (gm_e hM n u hg) (p_e hM n u b))
    (cg (ScalesAndPermutesCoordinates.comp (p_e hM n u b) (gm_e hM n u hg)) (RingHom.ext fun _ => rfl) (fun k => by simp) (by simp))

theorem gm_h {c τ : Qb} {g : G} (hg : g ∈ Gal (k0 (M := M) n u c τ)) {ξ ξ' : Fin (M + 1) → Qb} (hξ : ξ ∈ DiagonalProductOneGroup M)
    (hξ' : ξ' ∈ DiagonalProductOneGroup M) (hx : ∀ k, g (ξ k) = ξ' k) :
    gm hM n u c τ g ≫ (fA hM n u c τ).h ξ = (fA hM n u c τ).h ξ' ≫ gm hM n u c τ g :=
  ScalesAndPermutesCoordinates.uniq (ScalesAndPermutesCoordinates.comp (gm_e hM n u hg) (h_e hM n u hξ))
    (cg (ScalesAndPermutesCoordinates.comp (h_e hM n u hξ') (gm_e hM n u hg)) (RingHom.ext fun _ => rfl)
      (fun k => by simpa using (hx k).symm) (by simp))

theorem pow_mem_Hg {ξ : Fin (M + 1) → Qb} (hξ : ξ ∈ DiagonalProductOneGroup M) (s : ℕ) : (fun k => ξ k ^ s) ∈ DiagonalProductOneGroup M :=
  ⟨fun k => by rw [← pow_mul, mul_comm, pow_mul, hξ.1 k, one_pow], by rw [Finset.prod_pow, hξ.2, one_pow]⟩

theorem gm_nrm (l : ℕ) [Fact l.Prime] {c τ : Qb} {g : G} (hg : g ∈ Gal (k0 (M := M) n u c τ)) {s : ZMod (M + 1)}
    (hs : DworkFamily.ActsOnRootsOfUnityByPow (M + 1) g s) (r : ℕ) :
    Nrm l n u (fun ξ => pb l ((fA hM n u c τ).h ξ) r) (fun b => pb l ((fA hM n u c τ).p b) r) s
      (pb l (gm hM n u c τ g) r) :=
  ⟨fun b _ => pullback_comp_of_comm_sq l r (gm_p hM n u hg b),
    fun ξ hξ => pullback_comp_of_comm_sq l r (gm_h hM n u hg hξ (pow_mem_Hg hξ _) fun k => hs _ (hξ.1 k))⟩

theorem d_p {c τ z : Qb} (hz : z ^ (M + 1) = 1) (ht : τ * z = τ) (b : ZMod (M + 1)) :
    (fA hM n u c τ).d z ≫ (fA hM n u c τ).p b = (fA hM n u c τ).p b ≫ (fA hM n u c τ).d z :=
  ScalesAndPermutesCoordinates.uniq (ScalesAndPermutesCoordinates.comp (d_e hM n u hz ht) (p_e hM n u b))
    (cg (ScalesAndPermutesCoordinates.comp (p_e hM n u b) (d_e hM n u hz ht)) (RingHom.ext fun _ => rfl)
      (fun k => by simp only [RingHom.id_apply, mul_one, one_mul, up_mulPerm_qbar]) (by simp))

theorem d_h {c τ z : Qb} (hz : z ^ (M + 1) = 1) (ht : τ * z = τ) {ξ : Fin (M + 1) → Qb} (hξ : ξ ∈ DiagonalProductOneGroup M) :
    (fA hM n u c τ).d z ≫ (fA hM n u c τ).h ξ = (fA hM n u c τ).h ξ ≫ (fA hM n u c τ).d z :=
  ScalesAndPermutesCoordinates.uniq (ScalesAndPermutesCoordinates.comp (d_e hM n u hz ht) (h_e hM n u hξ))
    (cg (ScalesAndPermutesCoordinates.comp (h_e hM n u hξ) (d_e hM n u hz ht)) (RingHom.ext fun _ => rfl)
      (fun k => by simp only [Equiv.Perm.one_apply, RingHom.id_apply, mul_comm]) rfl)

theorem d_one {c τ : Qb} : (fA hM n u c τ).d 1 = 𝟙 _ :=
  ScalesAndPermutesCoordinates.uniq (d_e hM n u (one_pow _) (mul_one _))
    (cg ScalesAndPermutesCoordinates.id' rfl (fun k => by
      by_cases e : k = 0
      · rw [e, up_zero]
      · rw [up_ne _ e]) rfl)

theorem up_mul (z z' : Qb) (k : Fin (M + 1)) : up (M := M) z k * up z' k = up (z * z') k := by
  by_cases e : k = 0
  · simp only [e, up_zero]
  · simp only [up_ne _ e, mul_one]

theorem d_mul {c τ z z' : Qb} (hz : z ^ (M + 1) = 1) (hz' : z' ^ (M + 1) = 1) (ht : τ * z = τ) (ht' : τ * z' = τ) :
    (fA hM n u c τ).d (z * z') = (fA hM n u c τ).d z ≫ (fA hM n u c τ).d z' :=
  ScalesAndPermutesCoordinates.uniq (d_e hM n u (by rw [mul_pow, hz, hz', one_mul]) (by rw [← mul_assoc, ht, ht']))
    (cg (ScalesAndPermutesCoordinates.comp (d_e hM n u hz ht) (d_e hM n u hz' ht')) (RingHom.ext fun _ => rfl)
      (fun k => by simp only [Equiv.Perm.one_apply, RingHom.id_apply, up_mul]) rfl)

theorem g_up (g : G) (z : Qb) (k : Fin (M + 1)) : g (up (M := M) z k) = up (g z) k := by
  by_cases e : k = 0
  · simp only [e, up_zero]
  · simp only [up_ne _ e, map_one]

theorem gm_d {c τ z : Qb} {g : G} (hg : g ∈ Gal (k0 (M := M) n u c τ)) (hz : z ^ (M + 1) = 1) (ht : τ * z = τ)
    (ht' : τ * g z = τ) :
    gm hM n u c τ g ≫ (fA hM n u c τ).d z = (fA hM n u c τ).d (g z) ≫ gm hM n u c τ g :=
  ScalesAndPermutesCoordinates.uniq (ScalesAndPermutesCoordinates.comp (gm_e hM n u hg) (d_e hM n u hz ht))
    (cg (ScalesAndPermutesCoordinates.comp (d_e hM n u (by rw [← map_pow, hz, map_one]) ht') (gm_e hM n u hg)) (RingHom.ext fun _ => rfl)
      (fun k => by simpa using (g_up g z k).symm) (by simp))

end DworkSubstitutionScaling
open DworkFibreRepresentation DworkSubstitutionScaling

theorem fibre_galoisAction_statement : T.CoefficientActionOnFibre := fun l _ {M} hM n u c τ _ =>
  ⟨fun _ hg => gm_e hM n u hg, fun _ hg _ hg' => gm_mul hM n u hg hg', gm_one hM n u,
    fun _ hg _ hs r => gm_nrm hM n u l hg hs r⟩

theorem zq : T.FirstCoordinateScalings := fun l _ {M} hM n u c _ r => by
  have : Fact (1 < M + 1) := ⟨by omega⟩
  have t0 : ∀ z : Qb, (0 : Qb) * z = 0 := zero_mul
  refine ⟨fun z hz => ⟨fun b _ => pullback_comp_of_comm_sq l r (d_p hM n u hz (t0 z) b), fun ξ hξ => ?_⟩, ?_,
    fun z z' hz hz' => ?_, fun g hg z hz => pullback_comp_of_comm_sq l r (gm_d hM n u hg hz (t0 z) (t0 _))⟩
  · rw [show (fun k => ξ k ^ (1 : ZMod (M + 1)).val) = ξ by funext k; rw [ZMod.val_one, pow_one]]
    exact pullback_comp_of_comm_sq l r (d_h hM n u hz (t0 z) hξ)
  · rw [d_one]
    exact (pullback_lattice_statement l).1 _ r
  · rw [d_mul hM n u hz hz' (t0 z) (t0 z')]
    exact (pullback_lattice_statement l).2.1 _ _ r
end DworkFamily.G
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkSubstitutionScaling
open DworkFibreRepresentation
variable {M : ℕ}

theorem ev_sc {B : Type} [CommRing B] (φ : Qb →+* B) {c τ c' τ' w : Qb} (hc : c' * w ^ (M + 1) = c)
    (ht : τ' * w = τ) (a : Fin (M + 1) → B) :
    eval₂Hom φ (fun k => φ (up w k) * a k) (dwF M c' τ') = eval₂Hom φ a (dwF M c τ) := by
  rw [DworkPullbackFunctoriality.eval_dworkForm, DworkPullbackFunctoriality.eval_dworkForm]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases e : k = 0
    · subst e
      simp only [if_true, up_zero]
      rw [← hc, mul_pow, ← map_pow, map_mul]
      ring
    · simp only [if_neg e, up_ne _ e, map_one, one_mul]
  · rw [Finset.prod_mul_distrib, ← map_prod, prod_up, ← ht]
    simp only [map_mul]
    ring

theorem up_ne0 {w : Qb} (hw : w ≠ 0) (k : Fin (M + 1)) : up (M := M) w k ≠ 0 := by
  by_cases e : k = 0
  · rw [e, up_zero]; exact hw
  · rw [up_ne _ e]; exact one_ne_zero

theorem up_inv {w : Qb} (hw : w ≠ 0) (k : Fin (M + 1)) : up (M := M) w⁻¹ k * up w k = 1 := by
  rw [up_mul, inv_mul_cancel₀ hw]
  by_cases e : k = 0
  · rw [e, up_zero]
  · rw [up_ne _ e]

variable (hM : 1 ≤ M) (n u : ℕ)

theorem sc_ex {c τ c' τ' w : Qb} (hw : w ≠ 0) (hc : c' * w ^ (M + 1) = c) (ht : τ' * w = τ) :
    ∃ α : geometricDworkFibre hM n u c τ ⟶ geometricDworkFibre hM n u c' τ', ScalesAndPermutesCoordinates (iq hM n u c τ) (iq hM n u c' τ') (RingHom.id Qb) (up w) 1 α := by
  obtain ⟨α, h1, h2⟩ := DworkGenericSpecialisation.smap (i := iq hM n u c' τ') (i' := iq hM n u c τ) (RingHom.id Qb)
    (iqH hM n u c' τ') (iqH hM n u c τ) (fun k => Units.mk0 (up w k) (up_ne0 hw k)) 1 (fun B _ φ a h => by
      rw [RingHom.comp_id]
      show eval₂Hom φ (fun k => φ (up w k) * a k) _ = 0
      rw [ev_sc φ hc ht, h])
  exact ⟨α, h1, h2⟩

end DworkSubstitutionScaling
open DworkFibreRepresentation DworkSubstitutionScaling

theorem dworkFibreScalingIso_holds : T.DworkFibreRescalingIso := fun {M} hM n u c τ lam _ hc hl => by
  obtain ⟨e, he⟩ := sc_ex hM n u (c := c) (τ := τ) (c' := c * lam ^ (M + 1)) (τ' := τ * lam) (w := lam⁻¹)
    (inv_ne_zero hl) (by rw [inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hl), mul_one])
    (mul_inv_cancel_right₀ hl τ)
  obtain ⟨e', he'⟩ := sc_ex hM n u (c := c * lam ^ (M + 1)) (τ := τ * lam) (c' := c) (τ' := τ) (w := lam) hl rfl rfl
  have i1 : e ≫ e' = 𝟙 _ := ScalesAndPermutesCoordinates.uniq (cg (ScalesAndPermutesCoordinates.comp he he') (RingHom.ext fun _ => rfl) (fun k => up_inv hl k)
    (mul_one _)) ScalesAndPermutesCoordinates.id'
  have i2 : e' ≫ e = 𝟙 _ := ScalesAndPermutesCoordinates.uniq (cg (ScalesAndPermutesCoordinates.comp he' he) (RingHom.ext fun _ => rfl) (fun k => by
    show up lam k * up lam⁻¹ k = 1
    rw [mul_comm]; exact up_inv hl k) (mul_one _)) ScalesAndPermutesCoordinates.id'
  refine ⟨e, ⟨e', i1, i2⟩, fun ξ hξ => ?_, fun b _ => ?_, fun g hg hg' hl' => ?_, fun h0 z hz => ?_,
    fun h0 g hg hg' => ?_⟩
  · exact ScalesAndPermutesCoordinates.uniq (ScalesAndPermutesCoordinates.comp he (h_e hM n u hξ))
      (cg (ScalesAndPermutesCoordinates.comp (h_e hM n u hξ) he) (RingHom.ext fun _ => rfl)
        (fun k => by simp only [Equiv.Perm.one_apply, RingHom.id_apply, mul_comm]) rfl)
  · exact ScalesAndPermutesCoordinates.uniq (ScalesAndPermutesCoordinates.comp he (p_e hM n u b))
      (cg (ScalesAndPermutesCoordinates.comp (p_e hM n u b) he) (RingHom.ext fun _ => rfl)
        (fun k => by simp only [Equiv.Perm.one_apply, RingHom.id_apply, mul_one, one_mul, up_mulPerm_qbar]) (by simp))
  · refine ScalesAndPermutesCoordinates.uniq (ScalesAndPermutesCoordinates.comp (gm_e hM n u hg) he)
      (cg (ScalesAndPermutesCoordinates.comp he (gm_e hM n u hg')) (RingHom.ext fun _ => rfl) (fun k => ?_) rfl)
    have := g_up (M := M) g lam⁻¹ k
    rw [map_inv₀, hl'] at this
    simp only [Equiv.Perm.one_apply, RingHom.id_apply, map_one, mul_one, one_mul]
    exact this.symm
  · have t1 : τ * z = τ := by rw [h0, zero_mul]
    have t2 : τ * lam * z = τ * lam := by rw [h0, zero_mul, zero_mul]
    exact ScalesAndPermutesCoordinates.uniq (ScalesAndPermutesCoordinates.comp he (d_e hM n u hz t2))
      (cg (ScalesAndPermutesCoordinates.comp (d_e hM n u hz t1) he) (RingHom.ext fun _ => rfl)
        (fun k => by simp only [Equiv.Perm.one_apply, RingHom.id_apply, mul_comm]) rfl)
  · have h1 : g c = c := mem_Gal.1 hg c (c_mem (M := M) n u c τ)
    have h2 : g (c * lam ^ (M + 1)) = c * lam ^ (M + 1) :=
      mem_Gal.1 hg' _ (c_mem (M := M) n u (c * lam ^ (M + 1)) (τ * lam))
    rw [map_mul, h1, map_pow] at h2
    have h3 : g lam ^ (M + 1) = lam ^ (M + 1) := mul_left_cancel₀ hc h2
    have gl : g lam ≠ 0 := fun e0 => hl ((map_eq_zero g).1 e0)
    have hw : (lam / g lam) ^ (M + 1) = 1 := by
      rw [div_pow, h3, div_self (pow_ne_zero _ hl)]
    have t2 : τ * lam * (lam / g lam) = τ * lam := by rw [h0, zero_mul, zero_mul]
    refine ScalesAndPermutesCoordinates.uniq (ScalesAndPermutesCoordinates.comp (gm_e hM n u hg) he)
      (cg (ScalesAndPermutesCoordinates.comp he (ScalesAndPermutesCoordinates.comp (d_e hM n u hw t2) (gm_e hM n u hg'))) (RingHom.ext fun _ => rfl)
        (fun k => ?_) (by simp))
    have e1 := g_up (M := M) g lam⁻¹ k
    simp only [mul_one, Equiv.Perm.one_apply, RingHom.id_apply, map_one, one_mul]
    show up lam⁻¹ k * up (lam / g lam) k = g (up lam⁻¹ k)
    rw [e1, up_mul, map_inv₀]
    have : lam⁻¹ * (lam / g lam) = (g lam)⁻¹ := by field_simp
    rw [this]
end DworkFamily.G
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkSystemOverField
open DworkFibreRepresentation DworkPullbackFunctoriality

section lin
variable (l : ℕ) [Fact l.Prime] {M : ℕ} {W W' : Type} [AddCommGroup W] [Module (Ql l) W]
  [AddCommGroup W'] [Module (Ql l) W']

theorem conj_eigenProjector (j : Qb →+* Ql l) (a : Fin (M + 1) → ℕ) {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)}
    {D' : (Fin (M + 1) → Qb) → (W' →ₗ[Ql l] W')} (e : W ≃ₗ[Ql l] W')
    (h : ∀ ξ ∈ DiagonalProductOneGroup M, ∀ v, D' ξ (e v) = e (D ξ v)) : e.conj (CharacterProjector l j a D) = CharacterProjector l j a D' := by
  have hc : ∀ ξ ∈ DiagonalProductOneGroup M, e.conj (D ξ) = D' ξ := fun ξ hξ => LinearMap.ext fun w => by
    obtain ⟨v, rfl⟩ := e.surjective w
    simp [LinearEquiv.conj_apply, h ξ hξ]
  unfold CharacterProjector
  rw [map_smul]
  congr 1
  have h1 := e.conj.toAddEquiv.map_finsum (fun ξ => ∑ᶠ (_ : ξ ∈ DiagonalProductOneGroup M), diagonalCharacterValue l j a ξ • D ξ)
  refine h1.trans (finsum_congr fun ξ => ?_)
  have h2 := e.conj.toAddEquiv.map_finsum (fun (_ : ξ ∈ DiagonalProductOneGroup M) => diagonalCharacterValue l j a ξ • D ξ)
  refine Eq.trans h2 (finsum_congr fun hξ => ?_)
  show e.conj (diagonalCharacterValue l j a ξ • D ξ) = _
  rw [map_smul, hc ξ hξ]

theorem conj_symmetriser {n u : ℕ} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)} {P' : ZMod (M + 1) → (W' →ₗ[Ql l] W')}
    (e : W ≃ₗ[Ql l] W') (h : ∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ v, P' b (e v) = e (P b v)) :
    e.conj (SumOverPowers l n u P) = SumOverPowers l n u P' := by
  unfold SumOverPowers
  rw [map_sum]
  refine Finset.sum_congr rfl fun m hm => LinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := e.surjective w
  simp [LinearEquiv.conj_apply, h _ ⟨m, Finset.mem_range.1 hm, rfl⟩]

theorem conj_app {A : W →ₗ[Ql l] W} {A' : W' →ₗ[Ql l] W'} {e : W ≃ₗ[Ql l] W'} (h : e.conj A = A') (v : W) :
    A' (e v) = e (A v) := by
  subst h
  simp [LinearEquiv.conj_apply]
end lin

section sub
variable {K : Type} [Field K] {M : ℕ} {θ : Qb →+* K} {c τ : K} {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ K M)}

theorem isSub_congr {ξ ξ' : Fin (M + 1) → K} {p p' : Equiv.Perm (Fin (M + 1))} {α : X ⟶ X} (h : IsSub i ξ p α)
    (e1 : ξ = ξ') (e2 : p = p') : IsSub i ξ' p' α := e1 ▸ e2 ▸ h

theorem isSub_diagonal_action (H : Hyp M (dwF M c τ) i) {ξ : Fin (M + 1) → Qb} (hξ : ξ ∈ DiagonalProductOneGroup M) :
    IsSub i (fun k => θ (ξ k)) 1 ((hAct i θ).h ξ) := by
  have h1 : ∀ k, θ (ξ k) ^ (M + 1) = 1 := fun k => by rw [← map_pow, hξ.1, map_one]
  have h0 : ∀ k, θ (ξ k) ≠ 0 := fun k e => by
    have := h1 k
    rw [e, zero_pow (Nat.succ_ne_zero _)] at this
    exact zero_ne_one this
  exact isSub_substitution_hypersurface H (fun k => Units.mk0 (θ (ξ k)) (h0 k)) 1 1 fun B _ φ a =>
    eval_dworkForm_diagonal_invariant c τ _ h1 (by
      show ∏ k, θ (ξ k) = 1
      rw [← map_prod, hξ.2, map_one]) φ a

theorem isSub_perm_action (H : Hyp M (dwF M c τ) i) (b : ZMod (M + 1)) :
    IsSub i (fun _ => 1) (pm M b) ((hAct i θ).p b) :=
  isSub_substitution_hypersurface H (fun _ => 1) (pm M b) 1 fun B _ φ a => eval_dworkForm_perm_invariant c τ (pm M b) (mulPerm_zero₂ b) φ a
end sub
end DworkSystemOverField

open DworkFibreRepresentation DworkSystemOverField in
theorem symmetrySystemTransport_holds : T.SymmetrySystemTransport := by
  intro l _ M n u W W' _ _ _ _ L L' D P D' P' j e hL hD hP
  have hE := conj_app l (conj_eigenProjector l j (DworkFamily.labelNat (M + 1) n u) e hD)
  have hS := conj_app l (conj_symmetriser l e hP)
  have key : ∀ v, e v ∈ SymmetrisedEigenspace l j n u D' P' ↔ v ∈ SymmetrisedEigenspace l j n u D P := fun v => by
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨w, rfl⟩ := e.surjective w
      refine ⟨w, e.injective ?_⟩
      rw [← hw]
      simp only [LinearMap.comp_apply, hE, hS]
    · rintro ⟨w, rfl⟩
      refine ⟨e w, ?_⟩
      simp only [LinearMap.comp_apply, hE, hS]
  refine ⟨key, fun v => ?_⟩
  show e v ∈ L' ∧ e v ∈ SymmetrisedEigenspace l j n u D' P' ↔ v ∈ L ∧ v ∈ SymmetrisedEigenspace l j n u D P
  rw [hL, key]

open DworkFibreRepresentation DworkPullbackFunctoriality DworkSystemOverField in
theorem dwork_cohomology_system_field : T.DworkCohomologySystemOverField := by
  intro l _ K _ M n u θ c τ X i hM hp hl H r hT hF
  have hh : ∀ {ξ}, ξ ∈ DiagonalProductOneGroup M → IsSub i (fun k => θ (ξ k)) 1 ((hAct i θ).h ξ) := fun h => isSub_diagonal_action H h
  have hq : ∀ b, IsSub i (fun _ => 1) (pm M b) ((hAct i θ).p b) := fun b => isSub_perm_action H b
  exact
  { par := hp
    lN := hl
    fd := Module.Finite.base_change ℚ_[l] (Ql l) _
    fg := lat_fg l
    span := lat_span l
    D1 := by
      have h : IsSub i (fun _ => 1) 1 ((hAct i θ).h fun _ => 1) :=
        isSub_congr (hh one_mem) (funext fun _ => map_one θ) rfl
      rw [sub_uniq H.1 h sub_id]
      exact cohomology_pullback_id l X r
    Dm := fun ξ hξ ξ' hξ' => by
      rw [← cohomology_pullback_comp]
      have h : IsSub i (fun k => θ ((ξ * ξ') k)) 1 ((hAct i θ).h ξ ≫ (hAct i θ).h ξ') :=
        isSub_congr (sub_comp (hh hξ) (hh hξ')) (funext fun k => by simp [mul_comm]) (mul_one _)
      exact congrArg (pb l · r) (sub_uniq H.1 (hh (mul_mem_diagonalGroup hξ hξ')) h)
    DL := fun ξ _ v hv => pullback_mem_lattice l _ r v hv
    P1 := by
      have h := hq (1 : ZMod (M + 1))
      rw [pm_one] at h
      rw [sub_uniq H.1 h sub_id]
      exact cohomology_pullback_id l X r
    Pm := fun b b' hb hb' => by
      have ub := isUnit_of_memPowersMod hp hb
      have ub' := isUnit_of_memPowersMod hp hb'
      rw [← cohomology_pullback_comp]
      have h : IsSub i (fun _ => 1) (pm M (b * b')) ((hAct i θ).p b ≫ (hAct i θ).p b') :=
        isSub_congr (sub_comp (hq b) (hq b')) (funext fun k => by simp) (mulPerm_mul ub ub').symm
      exact congrArg (pb l · r) (sub_uniq H.1 (hq (b * b')) h)
    PermMem := fun b _ v hv => pullback_mem_lattice l _ r v hv
    PD := fun b hb ξ hξ => by
      rw [← cohomology_pullback_comp, ← cohomology_pullback_comp]
      have h1 : IsSub i (fun k => θ (ξ (pm M b k))) (pm M b) ((hAct i θ).h ξ ≫ (hAct i θ).p b) :=
        isSub_congr (sub_comp (hh hξ) (hq b)) (funext fun k => by simp) (one_mul _)
      have h2 : IsSub i (fun k => θ (ξ (pm M b k))) (pm M b)
          ((hAct i θ).p b ≫ (hAct i θ).h fun k => ξ (pm M b k)) :=
        isSub_congr (sub_comp (hq b) (hh (comp_perm_mem_diagonalGroup hξ (pm M b)))) (funext fun k => by simp) (mul_one _)
      exact congrArg (pb l · r) (sub_uniq H.1 h1 h2) }
end DworkFamily.G
end
end
