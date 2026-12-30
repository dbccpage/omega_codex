import Mathlib
section

open scoped Matrix
namespace PeriodModulesAndTowers.FontainePeriodRegularity
section
variable {B V G : Type} [CommRing B] [IsDomain B] [AddCommGroup V] [Module B V]

theorem indep [Module.IsTorsionFree B V] (σ : G → B →+* B) (θ : G → V →+ V)
    (hθ : ∀ g b v, θ g (b • v) = σ g b • θ g v)
    (frac : ∀ b c : B, c ≠ 0 → (∀ g, σ g b * c = b * σ g c) → ∃ e, (∀ g, σ g e = e) ∧ b = e * c)
    {ι : Type} (x : ι → V) (hx : ∀ i g, θ g (x i) = x i)
    (h : ∀ (s : Finset ι) (c : ι → B), (∀ i ∈ s, ∀ g, σ g (c i) = c i) → ∑ i ∈ s, c i • x i = 0 →
      ∀ i ∈ s, c i = 0) : LinearIndependent B x := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro b hb j hj
    by_contra h0
    have key : ∀ g, ∀ i ∈ s, σ g (b i) * b j = b i * σ g (b j) := by
      intro g i hi
      have e1 : ∑ i ∈ s, σ g (b i) • x i = 0 := by
        have := congrArg (θ g) hb
        simpa only [map_sum, hθ, hx, map_zero] using this
      have e2 : ∑ i ∈ s, (σ g (b i) * b j - b i * σ g (b j)) • x i = 0 := by
        have : ∀ i, (σ g (b i) * b j - b i * σ g (b j)) • x i
            = b j • (σ g (b i) • x i) - σ g (b j) • (b i • x i) := fun i => by
          rw [sub_smul, smul_smul, smul_smul, mul_comm (b j), mul_comm (b i)]
        simp only [this, Finset.sum_sub_distrib, ← Finset.smul_sum, e1, hb, smul_zero, sub_zero]
      by_cases hij : i = j
      · rw [hij, mul_comm]
      rw [← Finset.add_sum_erase s _ hj, mul_comm (b j), sub_self, zero_smul, zero_add] at e2
      exact sub_eq_zero.1 (ih _ (Finset.erase_ssubset hj) _ e2 i (Finset.mem_erase.2 ⟨hij, hi⟩))
    have : ∀ i, ∃ e, i ∈ s → (∀ g, σ g e = e) ∧ b i = e * b j := fun i => by
      by_cases hi : i ∈ s
      · exact (frac _ _ h0 fun g => key g i hi).imp fun _ a _ => a
      · exact ⟨0, fun a => (hi a).elim⟩
    choose e he using this
    have e3 : b j • ∑ i ∈ s, e i • x i = 0 := by
      rw [← hb, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [smul_smul, (he i hi).2, mul_comm]
    have := h s e (fun i hi => (he i hi).1) ((smul_eq_zero.1 e3).resolve_left h0) j hj
    exact h0 (by rw [(he j hj).2, this, zero_mul])

omit [IsDomain B] in
theorem det_line {ι : Type} [Fintype ι] [DecidableEq ι] (β : Module.Basis ι B V) (σ : B →+* B)
    (θ : V →+ V) (hθ : ∀ b v, θ (b • v) = σ b • θ v) (x : ι → V) (hx : ∀ i, θ (x i) = x i) :
    β.det (fun j => θ (β j)) * σ (β.det x) = β.det x := by
  simp only [Module.Basis.det_apply]
  rw [RingHom.map_det, ← Matrix.det_mul]
  congr 1
  ext i j
  have : β.repr (x j) i = β.repr (θ (∑ l, β.repr (x j) l • β l)) i := by rw [β.sum_repr, hx]
  simp only [Matrix.mul_apply, Module.Basis.toMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [this]
  simp only [map_sum, hθ, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul, mul_comm]

theorem dense {k X ι : Type} [Field k] [Infinite k] [Algebra k B] [AddCommGroup X] [Module B X]
    [Module k X] [IsScalarTower k B X] [Fintype ι] [DecidableEq ι] (Φ : X →ₗ[B] Matrix ι ι B)
    (U : Submodule k X) {x : X} (hx : x ∈ Submodule.span B (U : Set X)) :
    ∀ y, (Φ (y + x)).det ≠ 0 → ∃ u ∈ U, (Φ (y + u)).det ≠ 0 := by
  induction hx using Submodule.closure_induction with
  | zero => exact fun y h => ⟨0, U.zero_mem, h⟩
  | add a b _ _ ha hb =>
    intro y h
    obtain ⟨v, hv, h⟩ := hb (y + a) (by rwa [add_assoc])
    obtain ⟨u, hu, h⟩ := ha (y + v) (by rwa [add_right_comm])
    exact ⟨v + u, U.add_mem hv hu, by rwa [← add_assoc]⟩
  | smul_mem r u hu =>
    intro y h
    by_contra! hc
    let Q : Polynomial B := ((Φ y).map Polynomial.C + (Polynomial.X : Polynomial B) • (Φ u).map Polynomial.C).det
    have ev : ∀ b, Q.eval b = (Φ (y + b • u)).det := fun b => by
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, map_add,
        map_smul, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
    have : Q = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.infinite_range_of_injective
        (algebraMap k B).injective).mono ?_)
      rintro _ ⟨c, rfl⟩
      rw [Set.mem_ofPred, Polynomial.IsRoot, ev, algebraMap_smul]
      exact hc _ (U.smul_mem c hu)
    exact h (by rw [← ev, this, Polynomial.eval_zero])
end

theorem norm_char {G K : Type} [Group G] [TopologicalSpace G] [NormedField K] (H : Subgroup G)
    (hc : IsCompact (H : Set G)) (χ : G → K) (hm : ∀ g ∈ H, ∀ h ∈ H, χ (g * h) = χ g * χ h)
    (h1 : χ 1 = 1) (ct : ContinuousOn χ H) : ∀ g ∈ H, ‖χ g‖ = 1 := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn ct
  have le : ∀ g ∈ H, ‖χ g‖ ≤ 1 := fun g hg => by
    have pw : ∀ m : ℕ, χ (g ^ m) = χ g ^ m := fun m => by
      induction m with
      | zero => simpa using h1
      | succ m ih => rw [pow_succ, hm _ (H.pow_mem hg m) _ hg, ih, pow_succ]
    by_contra! lt
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C lt
    have := hC _ (H.pow_mem hg m)
    rw [pw, norm_pow] at this
    exact absurd hm this.not_gt
  intro g hg
  have e : ‖χ g‖ * ‖χ g⁻¹‖ = 1 := by
    rw [← norm_mul, ← hm _ hg _ (H.inv_mem hg), mul_inv_cancel, h1, norm_one]
  have := le _ (H.inv_mem hg)
  have := le _ hg
  nlinarith [norm_nonneg (χ g), norm_nonneg (χ g⁻¹)]
end PeriodModulesAndTowers.FontainePeriodRegularity
end
section

open scoped Matrix
open Module
set_option linter.unusedSectionVars false
namespace PeriodModulesAndTowers.FontainePeriodRegularity
variable {k B E T G : Type} [Field k] [CommRing B] [Algebra k B] [Field E] [Algebra k E]
  [CommRing T] [Algebra B T] [Algebra E T] [Algebra k T] [IsScalarTower k B T] [IsScalarTower k E T]
  {n f : ℕ} {ι : Type}

def th (τ : T →+* T) (M : Matrix (Fin n) (Fin n) E) : (Fin n → T) →+ (Fin n → T) where
  toFun x := M.map (algebraMap E T) *ᵥ (fun l => τ (x l))
  map_zero' := by simp [← Pi.zero_def]
  map_add' x y := by rw [← Matrix.mulVec_add]; congr 1; ext; simp
theorem th_apply (τ : T →+* T) (M : Matrix (Fin n) (Fin n) E) (x) :
    th τ M x = M.map (algebraMap E T) *ᵥ (fun l => τ (x l)) := rfl
theorem th_smul (τ : T →+* T) (M : Matrix (Fin n) (Fin n) E) (t : T) (x) :
    th τ M (t • x) = τ t • th τ M x := by
  rw [th_apply, th_apply, ← Matrix.mulVec_smul]; congr 1; ext; simp
noncomputable def chi (k : Type) [Field k] [Algebra k E] (M : Matrix (Fin n) (Fin n) E) : k :=
  LinearMap.det ((Matrix.toLin' M).restrictScalars k)

structure Ctx (σ : G → B →+* B) (τ : G → T →+* T) (a : Basis ι k E) (β : Basis ι B T)
    (e : Fin f → B) : Prop where
  sk : ∀ g c, σ g (algebraMap k B c) = algebraMap k B c
  tB : ∀ g b, τ g (algebraMap B T b) = algebraMap B T (σ g b)
  tE : ∀ g c, τ g (algebraMap E T c) = algebraMap E T c
  bas : ∀ i, β i = algebraMap E T (a i)
  inv : ∀ i g, σ g (e i) = e i
  ind : LinearIndependent k e
  sp : ∀ b, (∀ g, σ g b = b) → b ∈ Submodule.span k (Set.range e)

variable {σ : G → B →+* B} {τ : G → T →+* T} {a : Basis ι k E} {β : Basis ι B T} {e : Fin f → B}

theorem Ctx.smul (C : Ctx σ τ a β e) (g : G) (b : B) (t : T) : τ g (b • t) = σ g b • τ g t := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, C.tB]
theorem Ctx.thB (C : Ctx σ τ a β e) (g : G) (M : Matrix (Fin n) (Fin n) E) (b : B) (x : Fin n → T) :
    th (τ g) M (b • x) = σ g b • th (τ g) M x := by
  rw [← algebraMap_smul T b, th_smul, C.tB, algebraMap_smul]
theorem Ctx.repr_alg (C : Ctx σ τ a β e) (c : E) (i : ι) :
    β.repr (algebraMap E T c) i = algebraMap k B (a.repr c i) := by
  have : ((β.coord i).restrictScalars k).comp (IsScalarTower.toAlgHom k E T).toLinearMap
      = (Algebra.linearMap k B).comp (a.coord i) := a.ext fun j => by
    classical
    simp [← C.bas, Finsupp.single_apply]
  exact LinearMap.congr_fun this c
theorem Ctx.repr_tau (C : Ctx σ τ a β e) (g : G) (t : T) (i : ι) :
    β.repr (τ g t) i = σ g (β.repr t i) := by
  classical
  have : t ∈ Submodule.span B (Set.range β) := by simp
  induction this using Submodule.span_induction with
  | mem x h => obtain ⟨j, rfl⟩ := h; rw [C.bas, C.tE, C.repr_alg, C.sk]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul b x _ hx => simp [C.smul, hx]

theorem Ctx.linearIndependent_algebraMap_basis (C : Ctx σ τ a β e) : LinearIndependent E fun j => algebraMap B T (e j) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  refine a.repr.injective (Finsupp.ext fun i => ?_)
  have h := congrArg (fun t => β.repr t i) hc
  have : ∀ j, β.repr (c j • algebraMap B T (e j)) i = a.repr (c j) i • e j := fun j => by
    rw [Algebra.smul_def, mul_comm, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, C.repr_alg,
      smul_eq_mul, mul_comm, ← Algebra.smul_def]
  simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, this, map_zero] at h
  simpa using Fintype.linearIndependent_iff.1 C.ind _ h j
theorem Ctx.spE (C : Ctx σ τ a β e) (t : T) (h : ∀ g, τ g t = t) :
    t ∈ Submodule.span E (Set.range fun j => algebraMap B T (e j)) := by
  rw [← β.linearCombination_repr t, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1
    (C.sp (β.repr t i) fun g => by rw [← C.repr_tau, h])
  beta_reduce
  rw [← hc, C.bas, Algebra.smul_def, mul_comm, ← Algebra.smul_def, map_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => ?_)
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply k E T, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem Ctx.of_adm (C : Ctx σ τ a β e) (ρ : G → Matrix (Fin n) (Fin n) E)
    (D : Submodule E (Fin n → T)) (hD : ∀ x, x ∈ D ↔ ∀ g, th (τ g) (ρ g) x = x)
    (W : GL (Fin n) T) (hW : ∀ g, (ρ g).map (algebraMap E T) * W.val.map (τ g) = W.val) :
    finrank E D = n * f := by
  let I : Submodule E T := Submodule.span E (Set.range fun j => algebraMap B T (e j))
  have hI : ∀ t, t ∈ I ↔ ∀ g, τ g t = t := fun t => ⟨fun h g => by
    induction h using Submodule.span_induction with
    | mem x h => obtain ⟨j, rfl⟩ := h; rw [C.tB, C.inv]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul b x _ hx => rw [Algebra.smul_def, map_mul, C.tE, hx], C.spE t⟩
  have rI : finrank E I = f := by rw [finrank_span_eq_card C.linearIndependent_algebraMap_basis, Fintype.card_fin]
  have fI : Module.Finite E I := Module.Finite.span_of_finite _ (Set.finite_range _)
  have key : ∀ g y, th (τ g) (ρ g) (W.val *ᵥ y) = W.val *ᵥ fun l => τ g (y l) := fun g y => by
    rw [th_apply]
    conv_rhs => rw [← hW g, ← Matrix.mulVec_mulVec]
    congr 1
    ext l
    exact RingHom.map_mulVec _ _ _ _
  have inj : Function.Injective W.val.mulVec := Matrix.mulVec_injective_of_isUnit W.isUnit
  let φ : (Fin n → I) →ₗ[E] (Fin n → T) :=
    (W.val.mulVecLin.restrictScalars E).comp (I.subtype.compLeft (Fin n))
  have hφ : Function.Injective φ := fun x y h => funext fun l => Subtype.ext (congrFun (inj h) l)
  have : LinearMap.range φ = D := by
    ext x
    rw [hD]
    constructor
    · rintro ⟨y, rfl⟩ g
      exact (key g _).trans (congrArg _ (funext fun l => (hI _).1 (y l).2 g))
    · intro h
      obtain ⟨y, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 W.isUnit x
      exact ⟨fun l => ⟨y l, (hI _).2 fun g => congrFun (inj ((key g y).symm.trans (h g))) l⟩, rfl⟩
  rw [← this, LinearMap.finrank_range_of_inj hφ, finrank_pi_fintype]
  simp [rI]

theorem Ctx.det_th [Fintype ι] [DecidableEq ι] (C : Ctx σ τ a β e) (g : G)
    (M : Matrix (Fin n) (Fin n) E) : (Pi.basis fun _ : Fin n => β).det
      (fun j => th (τ g) M (Pi.basis (fun _ : Fin n => β) j)) = algebraMap k B (chi k M) := by
  rw [chi, ← LinearMap.det_toMatrix (Pi.basis fun _ : Fin n => a), RingHom.map_det, Basis.det_apply]
  congr 1
  ext ⟨l, i⟩ ⟨l', i'⟩
  have : (fun m => τ g ((Pi.single l' (β i') : Fin n → T) m))
      = algebraMap E T ∘ (Pi.single l' (a i') : Fin n → E) := funext fun m => by
    by_cases h : m = l'
    · subst h; simp [C.bas, C.tE]
    · simp [h]
  simp only [Basis.toMatrix_apply, Pi.basis_repr, Pi.basis_apply, th_apply, this,
    RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
  rw [← RingHom.map_mulVec, C.repr_alg]
  rfl
end PeriodModulesAndTowers.FontainePeriodRegularity
end
section

open scoped Matrix
open Module
set_option linter.unusedSectionVars false
namespace PeriodModulesAndTowers.FontainePeriodRegularity
variable {k B E T G : Type} [Field k] [CommRing B] [Algebra k B] [Field E] [Algebra k E]
  [CommRing T] [Algebra B T] [Algebra E T] [Algebra k T] [IsScalarTower k B T] [IsScalarTower k E T]
  {n f : ℕ} {ι : Type}
  {σ : G → B →+* B} {τ : G → T →+* T} {a : Basis ι k E} {β : Basis ι B T} {e : Fin f → B}

theorem free_of_isField {R : Type} [CommRing R] (h : IsField R) (M : Type) [AddCommGroup M]
    [Module R M] : Module.Free R M := by
  let _ := h.toField
  infer_instance

def Ctx.F (C : Ctx σ τ a β e) : Subalgebra k B where
  carrier := {b | ∀ g, σ g b = b}
  mul_mem' h h' g := by rw [map_mul, h, h']
  add_mem' h h' g := by rw [map_add, h, h']
  algebraMap_mem' c g := C.sk g c
theorem Ctx.finite_and_finrank_invariants (C : Ctx σ τ a β e) : Module.Finite k C.F ∧ finrank k C.F = f := by
  have : Subalgebra.toSubmodule C.F = Submodule.span k (Set.range e) :=
    le_antisymm (fun b h => C.sp b h) (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact C.inv i))
  change Module.Finite k (Subalgebra.toSubmodule C.F) ∧ finrank k (Subalgebra.toSubmodule C.F) = f
  rw [this, finrank_span_eq_card C.ind, Fintype.card_fin]
  exact ⟨Module.Finite.span_of_finite _ (Set.finite_range _), rfl⟩
def Ctx.SemilinearInvariants (C : Ctx σ τ a β e) (ρ : G → Matrix (Fin n) (Fin n) E) : Submodule C.F (Fin n → T) where
  carrier := {x | ∀ g, th (τ g) (ρ g) x = x}
  zero_mem' g := map_zero _
  add_mem' h h' g := by rw [map_add, h, h']
  smul_mem' c x h g := by
    change th _ _ ((c : B) • x) = (c : B) • x
    rw [C.thB, c.2, h]

variable [IsDomain B] [Fintype ι] [DecidableEq ι]

theorem Ctx.span_top (C : Ctx σ τ a β e) (ρ : G → Matrix (Fin n) (Fin n) E)
    (line : ∀ b : B, b ≠ 0 → (∀ g, algebraMap k B (chi k (ρ g)) * σ g b = b) → IsUnit b)
    (x : (Σ _ : Fin n, ι) → Fin n → T) (hx : ∀ i g, th (τ g) (ρ g) (x i) = x i)
    (h : (Pi.basis fun _ : Fin n => β).det x ≠ 0) : Submodule.span B (Set.range x) = ⊤ := by
  refine ((Basis.is_basis_iff_det _).2 (line _ h fun g => ?_)).2
  rw [← C.det_th g]
  exact det_line _ _ _ (C.thB g _) x fun i => hx i g

theorem Ctx.adm_of_span [Infinite k] (C : Ctx σ τ a β e) (ρ : G → Matrix (Fin n) (Fin n) E)
    (line : ∀ b : B, b ≠ 0 → (∀ g, algebraMap k B (chi k (ρ g)) * σ g b = b) → IsUnit b)
    (D : Submodule E (Fin n → T)) (hD : ∀ x, x ∈ D ↔ ∀ g, th (τ g) (ρ g) x = x)
    (sp : Submodule.span B (D : Set (Fin n → T)) = ⊤) :
    ∃ W : GL (Fin n) T, ∀ g, (ρ g).map (algebraMap E T) * W.val.map (τ g) = W.val := by
  let γ := Pi.basis fun _ : Fin n => β
  let L : Matrix (Fin n) (Fin n) T →ₗ[B] (Fin n → T) →ₗ[B] (Fin n → T) :=
    LinearMap.mk₂ B (fun W x => W *ᵥ x) (fun _ _ _ => Matrix.add_mulVec _ _ _)
      (fun _ _ _ => Matrix.smul_mulVec _ _ _) (fun _ _ _ => Matrix.mulVec_add _ _ _)
      (fun _ _ _ => Matrix.mulVec_smul _ _ _)
  let U : Submodule k (Matrix (Fin n) (Fin n) T) :=
    { carrier := {W | ∀ j, (fun i => W i j) ∈ D}
      zero_mem' := fun _ => D.zero_mem
      add_mem' := fun h h' j => D.add_mem (h j) (h' j)
      smul_mem' := fun c W h j => (D.restrictScalars k).smul_mem c (h j) }
  have h1 : (1 : Matrix (Fin n) (Fin n) T) ∈ Submodule.span B (U : Set _) := by
    let col : Fin n → (Fin n → T) →ₗ[B] Matrix (Fin n) (Fin n) T := fun l =>
      { toFun := fun x => Matrix.of fun i j => if j = l then x i else 0
        map_add' := fun x y => by ext i j; by_cases h : j = l <;> simp [h]
        map_smul' := fun x y => by ext i j; by_cases h : j = l <;> simp [h] }
    have : (1 : Matrix (Fin n) (Fin n) T) = ∑ l, col l (Pi.single l 1) := by
      ext i j
      simp [col, Matrix.sum_apply, Matrix.one_apply, Pi.single_apply]
    rw [this]
    refine Submodule.sum_mem _ fun l _ => ?_
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (col l)
      (sp ▸ Submodule.mem_top : _ ∈ Submodule.span B (D : Set (Fin n → T))))
    rintro _ ⟨x, hx, rfl⟩ j
    by_cases h : j = l
    · simpa [col, h] using hx
    · simpa [col, h, Pi.zero_def] using D.zero_mem
  obtain ⟨W, hU, hW⟩ := dense ((LinearMap.toMatrix γ γ).toLinearMap.comp L) U h1 0 (by
    have : L 1 = LinearMap.id := LinearMap.ext fun x => Matrix.one_mulVec x
    simp [this])
  rw [zero_add] at hW
  have top := C.span_top ρ line (fun j => L W (γ j)) (fun ⟨l, i⟩ g => (hD _).1 (by
    have : L W (γ ⟨l, i⟩) = a i • fun m => W m l := by
      ext m
      simp [L, γ, C.bas, Algebra.smul_def, mul_comm]
    rw [this]
    exact D.smul_mem _ (hU l)) g) (by
      have := γ.det_comp (L W) γ
      rw [γ.det_self, mul_one, ← LinearMap.det_toMatrix γ] at this
      exact this ▸ hW)
  have : IsUnit W := by
    refine Matrix.mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (?_ : (L W).range = ⊤))
    rw [eq_top_iff, ← top, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨_, rfl⟩
  obtain ⟨W, rfl⟩ := this
  refine ⟨W, fun g => ?_⟩
  ext i j
  exact congrFun ((hD _).1 (hU j) g) i

theorem Ctx.main [Infinite k] (C : Ctx σ τ a β e) (ρ : G → Matrix (Fin n) (Fin n) E)
    (frac : ∀ b c : B, c ≠ 0 → (∀ g, σ g b * c = b * σ g c) → ∃ e, (∀ g, σ g e = e) ∧ b = e * c)
    (line : ∀ b : B, b ≠ 0 → (∀ g, algebraMap k B (chi k (ρ g)) * σ g b = b) → IsUnit b)
    (D : Submodule E (Fin n → T)) (hD : ∀ x, x ∈ D ↔ ∀ g, th (τ g) (ρ g) x = x) :
    Module.Finite E D ∧ finrank E D ≤ n * f ∧ (finrank E D = n * f →
    ∃ W : GL (Fin n) T, ∀ g, (ρ g).map (algebraMap E T) * W.val.map (τ g) = W.val) := by
  let γ := Pi.basis fun _ : Fin n => β
  have hF : IsField C.F := ⟨exists_pair_ne _, mul_comm, fun {b} hb => by
    obtain ⟨c, hc, h⟩ := frac 1 b (fun h => hb (Subtype.ext h)) fun g => by rw [map_one, b.2]
    exact ⟨⟨c, hc⟩, Subtype.ext (by simpa [mul_comm] using h.symm)⟩⟩
  have fr : Module.Free C.F (C.SemilinearInvariants ρ) := free_of_isField hF _
  obtain ⟨fF, rF⟩ := C.finite_and_finrank_invariants
  have : Module.Free B (Fin n → T) := .of_basis γ
  have : Module.Finite B (Fin n → T) := .of_basis γ
  have ind : ∀ {κ : Type} (x : κ → C.SemilinearInvariants ρ), LinearIndependent C.F x →
      LinearIndependent B fun i => (x i).1 := fun x hx =>
    indep σ (fun g => th (τ g) (ρ g)) (fun g => C.thB g _) frac _ (fun i => (x i).2) fun s c hc h i hi => by
      classical
      have := linearIndependent_iff'.1 hx s (fun i => if h : i ∈ s then ⟨c i, hc i h⟩ else 0)
        (Subtype.ext (by
          rw [Submodule.coe_sum, Submodule.coe_zero, ← h]
          exact Finset.sum_congr rfl fun i hi => by rw [dif_pos hi]; rfl)) i hi
      simp only [dif_pos hi] at this
      exact congrArg Subtype.val this
  have rB : finrank B (Fin n → T) = n * Fintype.card ι := by
    rw [finrank_eq_card_basis γ]; simp
  have hr : Module.rank C.F (C.SemilinearInvariants ρ) ≤ (n * Fintype.card ι : ℕ) := rank_le fun s hs => by
    simpa [rB] using (ind _ hs).fintype_card_le_finrank
  have fD : Module.Finite C.F (C.SemilinearInvariants ρ) :=
    Module.rank_lt_aleph0_iff.1 (hr.trans_lt (Cardinal.natCast_lt_aleph0))
  have hr' : finrank C.F (C.SemilinearInvariants ρ) ≤ n * Fintype.card ι := finrank_le_of_rank_le hr
  let φ : C.SemilinearInvariants ρ ≃ₗ[k] D :=
    { toFun := fun x => ⟨x.1, (hD _).2 x.2⟩
      invFun := fun x => ⟨x.1, (hD _).1 x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Module.Finite k (C.SemilinearInvariants ρ) := .trans C.F _
  have : Module.Finite k D := .equiv φ
  have fE : Module.Finite E D := .of_restrictScalars_finite k _ _
  have eq : Fintype.card ι * finrank E D = f * finrank C.F (C.SemilinearInvariants ρ) := by
    rw [← finrank_eq_card_basis a, finrank_mul_finrank, ← φ.finrank_eq, ← finrank_mul_finrank k C.F, rF]
  have pos : 0 < Fintype.card ι := Fintype.card_pos_iff.2 a.index_nonempty
  have fpos : 0 < f := rF ▸ finrank_pos
  refine ⟨fE, Nat.le_of_mul_le_mul_left ?_ pos, fun h => C.adm_of_span ρ line D hD ?_⟩
  · rw [eq]
    calc _ ≤ f * (n * Fintype.card ι) := Nat.mul_le_mul_left _ hr'
      _ = _ := by ring
  have : finrank C.F (C.SemilinearInvariants ρ) = Fintype.card (Σ _ : Fin n, ι) := by
    refine Nat.eq_of_mul_eq_mul_left fpos ?_
    rw [← eq, h]; simp; ring
  let b := (finBasisOfFinrankEq _ _ this).reindex (Fintype.equivFin _).symm
  have top := C.span_top ρ line (fun j => (b j).1) (fun j => (b j).2) (by
    have li := ind _ b.linearIndependent
    have := li.map' γ.equivFun.toLinearMap γ.equivFun.ker
    rw [Basis.det_apply]
    intro h0
    obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact hv (Matrix.mulVec_injective_iff.2 this (h0.trans (Matrix.mulVec_zero _).symm)))
  rw [eq_top_iff, ← top]
  exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact (hD _).2 (b j).2)
end PeriodModulesAndTowers.FontainePeriodRegularity
end
section

open scoped Matrix
open Module
set_option linter.unusedSectionVars false
namespace PeriodModulesAndTowers.FontainePeriodRegularity
variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem bc {V W : Type} [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W] [Module A W]
    [IsScalarTower E A W] (j : V →ₗ[E] W) (Λ : (A →ₗ[E] E) → W →ₗ[E] V)
    (hΛ : ∀ l c y, Λ l (c • j y) = l c • y) (sp : Submodule.span A (Set.range j) = ⊤)
    (D : Submodule E V) (D' : Submodule A W) (h : ∀ y ∈ D, j y ∈ D')
    (h' : ∀ l, ∀ x ∈ D', Λ l x ∈ D) [Module.Finite E D] :
    Module.Finite A D' ∧ finrank E D = finrank A D' := by
  classical
  let u := Module.Free.chooseBasis E A
  have dec : ∀ x ∈ Submodule.span A (Set.range j), ∃ s : Finset _, ∀ s', s ⊆ s' →
      x = ∑ i ∈ s', u i • j (Λ (u.coord i) x) := fun x hx => by
    induction hx using Submodule.closure_induction with
    | zero => exact ⟨∅, fun _ _ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs⟩ := hx
      obtain ⟨t, ht⟩ := hy
      refine ⟨s ∪ t, fun s' h => ?_⟩
      simp only [map_add, smul_add, Finset.sum_add_distrib]
      rw [← hs s' (Finset.union_subset_left h), ← ht s' (Finset.union_subset_right h)]
    | smul_mem c x hx =>
      obtain ⟨y, rfl⟩ := hx
      refine ⟨(u.repr c).support, fun s' h => ?_⟩
      have : c = ∑ i ∈ s', u.repr c i • u i := by
        conv_lhs => rw [← u.linearCombination_repr c]
        rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ h _ (by simp)]
      simp only [hΛ, map_smul, Basis.coord_apply]
      conv_lhs => rw [this, Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_assoc, smul_comm]
  let b := Module.finBasis E D
  have ind : LinearIndependent A fun i => j (b i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    refine u.repr.injective (Finsupp.ext fun m => ?_)
    have := congrArg (Λ (u.coord m)) hc
    simp only [map_sum, hΛ, map_zero] at this
    simpa using Fintype.linearIndependent_iff.1
      (b.linearIndependent.map' D.subtype D.ker_subtype) _ this i
  have : D' = Submodule.span A (Set.range fun i => j (b i)) := by
    refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h _ (b i).2))
    obtain ⟨s, hs⟩ := dec x (sp ▸ Submodule.mem_top)
    rw [hs s subset_rfl]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have := congrArg (fun y : D => j y) (b.sum_repr ⟨_, h' (u.coord i) x hx⟩)
    simp only [Submodule.coe_sum, map_sum, Submodule.coe_smul, map_smul] at this
    rw [← this]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_of_tower_mem _ _
      (Submodule.subset_span ⟨m, rfl⟩)
  rw [this, finrank_span_eq_card ind, Fintype.card_fin]
  exact ⟨Module.Finite.span_of_finite _ (Set.finite_range _), rfl⟩

variable {T T' G : Type} [CommRing T] [CommRing T'] [Algebra E T] [Algebra E T'] [Algebra A T']
  [IsScalarTower E A T'] {n : ℕ}

theorem th_coord (τ : T →+* T) (M : Matrix (Fin n) (Fin n) E) (x : Fin n → T) (l : Fin n) :
    th τ M x l = ∑ m, M l m • τ (x m) := by
  simp [th_apply, Matrix.mulVec, dotProduct, Algebra.smul_def]
theorem th_coord' (τ : T' →+* T') (M : Matrix (Fin n) (Fin n) E) (x : Fin n → T') (l : Fin n) :
    th τ (M.map (algebraMap E A)) x l = ∑ m, M l m • τ (x m) := by
  simp [th_coord]

theorem finrank_invariants_baseChange (τ : G → T →+* T) (τ' : G → T' →+* T') (j : T →ₗ[E] T') (Λ : (A →ₗ[E] E) → T' →ₗ[E] T)
    (hΛ : ∀ l c y, Λ l (c • j y) = l c • y) (sp : Submodule.span A (Set.range j) = ⊤)
    (hj : ∀ g y, j (τ g y) = τ' g (j y)) (hΛ' : ∀ l g y, Λ l (τ' g y) = τ g (Λ l y))
    (ρ : G → Matrix (Fin n) (Fin n) E)
    (D : Submodule E (Fin n → T)) (hD : ∀ x, x ∈ D ↔ ∀ g, th (τ g) (ρ g) x = x)
    (D' : Submodule A (Fin n → T'))
    (hD' : ∀ x, x ∈ D' ↔ ∀ g, th (τ' g) ((ρ g).map (algebraMap E A)) x = x) [Module.Finite E D] :
    Module.Finite A D' ∧ finrank E D = finrank A D' := by
  refine bc (j.compLeft (Fin n)) (fun l => (Λ l).compLeft (Fin n))
    (fun l c y => funext fun m => hΛ l c (y m)) ?_ D D' (fun y hy => (hD' _).2 fun g => funext fun l => ?_)
    (fun c x hx => (hD _).2 fun g => funext fun l => ?_)
  · refine eq_top_iff.2 fun x _ => ?_
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun l _ => Submodule.span_mono ?_
      (Submodule.apply_mem_span_image_of_mem_span (LinearMap.single A (fun _ => T') l)
        (sp ▸ Submodule.mem_top : x l ∈ Submodule.span A (Set.range j)))
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨Pi.single l y, funext fun m => ?_⟩
    by_cases h : m = l
    · subst h; simp
    · simp [h]
  · have := congrArg j (congrFun ((hD _).1 hy g) l)
    rw [th_coord] at this
    rw [th_coord']
    simpa [hj] using this
  · have := congrArg (Λ c) (congrFun ((hD' _).1 hx g) l)
    rw [th_coord'] at this
    rw [th_coord]
    simpa [hΛ'] using this
end PeriodModulesAndTowers.FontainePeriodRegularity
end
