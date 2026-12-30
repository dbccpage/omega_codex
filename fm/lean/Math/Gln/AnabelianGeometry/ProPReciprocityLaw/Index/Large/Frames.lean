import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Large.Character
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Analytic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Large
open Matrix ProP.Count

variable {k k' : Type} [Field k] [Field k'] {N r : ℕ}

structure Frame (r : ℕ) (ε : Mat N k) where
  incl : Matrix (Fin N) (Fin r) k
  proj : Matrix (Fin r) (Fin N) k
  proj_mul_incl : proj * incl = 1
  incl_mul_proj : incl * proj = ε

namespace Frame
variable {ε γ γ' : Mat N k} (Φ : Frame r ε)

def block (γ : Mat N k) : Mat r k := Φ.proj * γ * Φ.incl

theorem cancel {m : Type} (X : Matrix (Fin r) m k) : Φ.proj * (Φ.incl * X) = X := by
  rw [← Matrix.mul_assoc, Φ.proj_mul_incl, Matrix.one_mul]

theorem mul_incl : ε * Φ.incl = Φ.incl := by
  simpa [Matrix.mul_assoc, Φ.proj_mul_incl] using congrArg (· * Φ.incl) Φ.incl_mul_proj.symm

theorem proj_mul : Φ.proj * ε = Φ.proj := by
  simpa [Φ.cancel] using congrArg (Φ.proj * ·) Φ.incl_mul_proj.symm

theorem incl_mul_block (h : Commute γ ε) : Φ.incl * Φ.block γ = γ * Φ.incl := by
  rw [block, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Φ.incl_mul_proj, ← h.eq, Matrix.mul_assoc, Φ.mul_incl]

theorem block_mul_proj (h : Commute γ ε) : Φ.block γ * Φ.proj = Φ.proj * γ := by
  rw [block, Matrix.mul_assoc, Φ.incl_mul_proj, Matrix.mul_assoc, h.eq, ← Matrix.mul_assoc, Φ.proj_mul]

theorem block_mul (h : Commute γ ε) (γ' : Mat N k) : Φ.block (γ * γ') = Φ.block γ * Φ.block γ' := by
  rw [block, ← Matrix.mul_assoc, ← Φ.block_mul_proj h]
  simp only [block, Matrix.mul_assoc]

theorem block_one : Φ.block 1 = 1 := by simp [block, Φ.proj_mul_incl]

theorem adjoint_extend (h : Commute γ ε) (unit : IsUnit γ) (X : Mat r k) :
    adjoint γ (Φ.incl * X * Φ.proj) = Φ.incl * adjoint (Φ.block γ) X * Φ.proj := by
  have := unit.invertible
  have h' : Commute γ⁻¹ ε := by simpa using h.invOf_left
  have inverse : (Φ.block γ)⁻¹ = Φ.block γ⁻¹ := inv_eq_right_inv (by simp [← Φ.block_mul h, Φ.block_one])
  simp only [adjoint_apply, inverse, Matrix.mul_assoc, Φ.block_mul_proj h']
  simp only [← Matrix.mul_assoc, Φ.incl_mul_block h]

def map (θ : k ≃+* k') {ε' : Mat N k'} (h : ε.map θ = ε') : Frame r ε' where
  incl := Φ.incl.map θ
  proj := Φ.proj.map θ
  proj_mul_incl := by rw [← Matrix.map_mul, Φ.proj_mul_incl, Matrix.map_one _ θ.map_zero θ.map_one]
  incl_mul_proj := by rw [← Matrix.map_mul, Φ.incl_mul_proj, h]

theorem exists_inner (Φ' : Frame r ε) : ∃ u, IsUnit u ∧ ∀ γ, adjoint u (Φ.block γ) = Φ'.block γ := by
  have left : Φ'.proj * Φ.incl * Φ.proj = Φ'.proj := by rw [Matrix.mul_assoc, Φ.incl_mul_proj, Φ'.proj_mul]
  have one : Φ'.proj * Φ.incl * (Φ.proj * Φ'.incl) = 1 := by rw [← Matrix.mul_assoc, left, Φ'.proj_mul_incl]
  refine ⟨_, .of_mul_eq_one _ one, fun γ => ?_⟩
  simp only [adjoint_apply, inv_eq_right_inv one, block, ← Matrix.mul_assoc, left]
  rw [Matrix.mul_assoc _ Φ.incl, Φ.incl_mul_proj, Matrix.mul_assoc, Φ'.mul_incl]

end Frame

section algebra
variable {J : Type}

theorem exists_restriction {ε : J → Mat N k} (Φ : ∀ i, Frame r (ε i)) {T : Set (J → Mat N k)}
    (h : ∀ u ∈ T, IsUnit u ∧ ∀ i, Commute (u i) (ε i)) : ∃ π : envelope T →ₐ[k] J → Module.End k (Mat r k),
      ∀ u (hu : u ∈ T), π ⟨_, adjoint_mem_envelope hu⟩ = fun i => adjoint ((Φ i).block (u i)) := by
  obtain ⟨e, injective, he⟩ : ∃ e : J → Mat r k →ₗ[k] Mat N k, (∀ i, Function.Injective (e i)) ∧
      ∀ u ∈ T, ∀ i X, e i (adjoint ((Φ i).block (u i)) X) = adjoint (u i) (e i X) :=
    ⟨fun i => mulRightLinearMap _ k (Φ i).proj ∘ₗ mulLeftLinearMap _ k (Φ i).incl, fun i =>
      Function.LeftInverse.injective (g := (Φ i).block) fun X => by
        simp [Frame.block, Matrix.mul_assoc, Frame.cancel, Frame.proj_mul_incl],
      fun u hu i X => ((Φ i).adjoint_extend ((h u hu).2 i) ((h u hu).1.apply i) X).symm⟩
  have key (a) (ha : a ∈ envelope T) : ∃ a' : J → Module.End k (Mat r k), ∀ i X, e i (a' i X) = a i (e i X) := by
    induction ha using Algebra.adjoin_induction with
    | mem _ hu =>
      obtain ⟨u, hu, rfl⟩ := hu
      exact ⟨_, he u hu⟩
    | algebraMap c => exact ⟨algebraMap k _ c, by simp⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨⟨a, ea⟩, b, eb⟩ := And.intro ha hb
      exact ⟨a + b, by simp [ea, eb]⟩
    | mul _ _ _ _ ha hb =>
      obtain ⟨⟨a, ea⟩, b, eb⟩ := And.intro ha hb
      exact ⟨a * b, by simp [ea, eb]⟩
  choose π hπ using fun a : envelope T => key a a.2
  have unique (a : envelope T) (a' : J → Module.End k (Mat r k)) (h : ∀ i X, e i (a' i X) = a.1 i (e i X)) :
      π a = a' := funext fun i => LinearMap.ext fun X => injective i ((hπ a i X).trans (h i X).symm)
  exact ⟨{
    toFun := π
    map_one' := unique _ _ fun _ _ => rfl
    map_mul' a b := unique _ _ fun i X => (hπ a i _).trans (congrArg _ (hπ b i X))
    map_zero' := unique _ _ fun i _ => (e i).map_zero
    map_add' a b := unique _ _ fun i X => ((e i).map_add ..).trans congr($(hπ a i X) + $(hπ b i X))
    commutes' c := unique _ _ fun i => (e i).map_smul c }, fun u hu => unique _ _ (he u hu)⟩

theorem exists_isCharacter [Fintype J] {A V : Type} [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (θ : A →ₐ[k] J → Module.End k V) (h : Function.Injective θ) :
    ∃ χ : A →ₗ[k] k, IsCharacter χ ∧ ∀ a, χ a = ∑ i, (θ a i).trace k V := by
  obtain ⟨χ, hχ⟩ : ∃ χ : A →ₗ[k] k, ∀ a, χ a = ∑ i, (θ a i).trace k V :=
    ⟨∑ i, LinearMap.trace k V ∘ₗ LinearMap.proj i ∘ₗ θ.toLinearMap, by simp⟩
  refine ⟨χ, ⟨fun a b => ?_, fun a ha => ?_, fun e he => ?_⟩, hχ⟩ <;> simp only [hχ]
  · simp [LinearMap.trace_mul_comm k (θ a _)]
  · exact Finset.sum_eq_zero fun i _ =>
      (LinearMap.isNilpotent_trace_of_isNilpotent ((ha.map θ).map (Pi.evalRingHom _ i))).eq_zero
  · refine ⟨∑ i, Module.finrank k (θ e i).range, ?_, fun zero => h (funext ?_)⟩
    · rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ =>
        (LinearMap.IsIdempotentElem.isProj_range _ (congrFun (he.map θ) i)).trace
    · simpa [LinearMap.range_eq_bot] using zero

theorem trace_adjoint (u : Mat N k) : (adjoint u).trace k _ = u.trace * u⁻¹.trace := by
  have repr (X : Mat N k) (a b) : (stdBasis k (Fin N) (Fin N)).repr X (a, b) = X a b := by simp [stdBasis]
  rw [LinearMap.trace_eq_matrix_trace k (stdBasis k _ _)]
  simp [trace, LinearMap.toMatrix_apply, Fintype.sum_prod_type, repr, stdBasis_eq_single, adjoint_apply,
    Finset.sum_mul_sum, mul_apply, single_apply, ite_and]

end algebra

variable {g n : ℕ} {Γ : Subgroup (Fin n → GL (Fin (g + g)) ℤ)} {ε : Fin n → Mat (g + g) k}

variable (k Γ) in
def standard : Γ →* Fin n → Mat (g + g) k :=
  (((Int.castRingHom k).mapMatrix.toMonoidHom.comp (Units.coeHom _)).compLeft _).comp Γ.subtype

theorem standard_apply (γ : Γ) (i) : standard k Γ γ i = (γ.val i).val.map Int.cast := rfl

variable (Γ) in
def blocks (Φ : ∀ i, Frame r (ε i)) (γ : Γ) (i : Fin n) : Mat r k := (Φ i).block (standard k Γ γ i)

variable {Φ : ∀ i, Frame r (ε i)} {i : Fin n}

theorem IsLargeAt.transfer (h : IsLargeAt (Set.range (blocks Γ Φ)) i) (θ : k ≃+* k') {ε' : Fin n → Mat (g + g) k'}
    (e : ∀ i, (ε i).map θ = ε' i) (Φ' : ∀ i, Frame r (ε' i)) : IsLargeAt (Set.range (blocks Γ Φ')) i := by
  choose u unit hu using fun i => ((Φ i).map θ (e i)).exists_inner (Φ' i)
  refine h.map θ (fun i => θ.mapMatrix.trans (inner (unit i))) (fun i c Y => ?_)
    (Set.forall_mem_range.2 fun γ => ⟨γ, funext fun i => (hu i _).symm.trans (congrArg (adjoint (u i)) ?_)⟩)
  · exact (congrArg (adjoint (u i)) (Matrix.map_smul' θ c Y θ.map_mul)).trans (map_smul ..)
  · change _ = (blocks Γ Φ γ i).map θ
    simp [blocks, Frame.block, Frame.map, standard_apply, Function.comp_def, Matrix.map_mul]

theorem exists_algebra (Φ : ∀ i, Frame r (ε i)) (commute : ∀ γ i, Commute (standard k Γ γ i) (ε i)) :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra k A) (_ : FiniteDimensional k A) (x : Γ → A) (χ : A →ₗ[k] k)
      (π : A →ₐ[k] Fin n → Module.End k (Mat r k)), IsCharacter χ ∧ Submodule.span k (Set.range x) = ⊤ ∧
      (∀ γ γ', χ (x γ * x γ') = adjointTrace (γ.val * γ'.val)) ∧ ∀ γ, π (x γ) = fun i => adjoint (blocks Γ Φ γ i) := by
  obtain ⟨π, hπ⟩ := exists_restriction Φ (T := Set.range (standard k Γ))
    (Set.forall_mem_range.2 fun γ => ⟨(Group.isUnit γ).map _, commute γ⟩)
  obtain ⟨χ, character, hχ⟩ := exists_isCharacter (envelope (Set.range (standard k Γ))).val Subtype.val_injective
  have value (γ : Γ) : ∑ i, (adjoint (standard k Γ γ i)).trace k _ = adjointTrace γ.val := by
    have (i : Fin n) : (standard k Γ γ i)⁻¹ = standard k Γ γ⁻¹ i :=
      inv_eq_right_inv (by rw [← Pi.mul_apply, ← map_mul, mul_inv_cancel, map_one, Pi.one_apply])
    simp only [trace_adjoint, this]
    simp [adjointTrace, standard_apply, trace]
  refine ⟨envelope (Set.range (standard k Γ)), inferInstance, inferInstance, inferInstance,
    fun γ => ⟨_, adjoint_mem_envelope ⟨γ, rfl⟩⟩, χ, π, character, ?_, fun γ γ' => ?_, fun γ => hπ _ ⟨γ, rfl⟩⟩
  · exact (Submodule.span_range_subtype_eq_top_iff (envelope _).toSubmodule _).2 (envelope_range _).symm
  · rw [hχ, ← Subgroup.coe_mul, ← value]
    simp

theorem IsLargeAt.exists_formula [CharZero k] [Nontrivial (Fin r)] (large : IsLargeAt (Set.range (blocks Γ Φ)) i)
    (commute : ∀ γ i, Commute (standard k Γ γ i) (ε i)) {b : ℕ} (kills : KillsDiscriminant b Γ)
    {f : Module.End k (Mat r k)} (hf : ∀ X, (f X).trace = 0) :
    ∃ (s : Finset (Γ × Γ)) (c : Γ × Γ → ℤ), ∀ j, IsLargeAt (Set.range (blocks Γ Φ)) j → ∀ X : Mat r k, X.trace = 0 →
      ∑ α ∈ s, (c α * pairing f (adjoint (blocks Γ Φ α.1 i))) • adjoint (blocks Γ Φ α.2 j) X =
        (b : k) • if j = i then f X else 0 := by
  obtain ⟨A, _, _, _, x, χ, π, character, span, hχ, hπ⟩ := exists_algebra Φ commute
  obtain ⟨c, hc⟩ := kills
  let B := (LinearMap.mul k A).compr₂ χ
  have inverse : (b : k) • B = ∑ α ∈ c.support, (c α : k) • (B.flip (x α.1)).smulRight (B (x α.2)) :=
    LinearMap.ext_on_range span fun γ => LinearMap.ext_on_range span fun γ' => by
      simpa [B, hχ, Finsupp.sum, mul_assoc] using congrArg (Int.cast : ℤ → k) (hc γ γ.2 γ' γ'.2)
  obtain ⟨m, hm⟩ := character.exists_formula π (envelope_le (Set.forall_mem_range.2 fun γ => ⟨x γ, hπ γ⟩)) large
    c.support b (c ·) (x ·.1) (x ·.2) (fun y a => by simpa [B, mul_assoc] using LinearMap.congr_fun₂ inverse y a)
    (fun α j X hX => hπ α.2 ▸ Germs.trace_adjoint _ hX) hf
  exact ⟨c.support, fun α => c α * m, by simpa only [hπ, Int.cast_mul, Int.cast_natCast, mul_assoc] using hm⟩

end MainClauses.AnabelianReciprocity.ProP.Index.Large
