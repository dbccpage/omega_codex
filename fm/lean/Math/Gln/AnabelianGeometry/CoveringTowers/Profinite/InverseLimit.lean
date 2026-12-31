import Gln.AnabelianGeometry.CoveringTowers.Profinite.Completion

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Profinite

open Function

theorem exists_forall_apply_eq {A : Type*} [TopologicalSpace A] [CompactSpace A] {B : ℕ → Type*}
    [∀ i, TopologicalSpace (B i)] [∀ i, T1Space (B i)] {q : ∀ i, A → B i} {b : ∀ i, B i}
    (hq : ∀ i, Continuous (q i)) (hb : ∀ i a, q (i + 1) a = b (i + 1) → q i a = b i)
    (h : ∀ i, ∃ a, q i a = b i) : ∃ a, ∀ i, q i a = b i :=
  have hc i : IsClosed {a | q i a = b i} := isClosed_singleton.preimage (hq i)
  Set.nonempty_iInter.1 <| IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => {a | q i a = b i}) hb h (hc 0).isCompact hc

variable {Y : ℕ → ProfiniteGrp.{0}} (f : ∀ i, Y (i + 1) →ₜ* Y i)

def inverseLimit : ProfiniteGrp.{0} :=
  .ofClosedSubgroup (G := .of (∀ i, Y i))
    { carrier := {y | ∀ i, f i (y (i + 1)) = y i}
      one_mem' _ := map_one _
      mul_mem' ha hb i := by simp [ha i, hb i]
      inv_mem' ha i := by simp [ha i]
      isClosed' := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop) }

namespace inverseLimit

def eval (i : ℕ) : inverseLimit f →ₜ* Y i :=
  ⟨.mk' (fun y => y.1 i) fun _ _ => rfl, (continuous_apply i).comp continuous_subtype_val⟩

@[simp]
theorem map_eval (i : ℕ) (y : inverseLimit f) : f i (eval f (i + 1) y) = eval f i y := y.2 i

variable {f}

theorem ext {y z : inverseLimit f} (h : ∀ i, eval f i y = eval f i z) : y = z := Subtype.ext (funext h)

theorem eval_surjective (hf : ∀ i, Surjective (f i)) (i : ℕ) : Surjective (eval f i) := by
  induction i generalizing Y with
  | zero => exact fun a => ⟨⟨Nat.rec a fun n => surjInv (hf n), fun n => surjInv_eq (hf n) _⟩, rfl⟩
  | succ i ih =>
    intro a
    obtain ⟨y, rfl⟩ := ih (Y := fun n => Y (n + 1)) (fun n => hf (n + 1)) a
    exact ⟨⟨fun n => f n (y.1 n), fun n => congrArg (f n) (y.2 n)⟩, y.2 i⟩

theorem exists_apply_eq {A : Type*} [TopologicalSpace A] [CompactSpace A] {q : A → inverseLimit f}
    (hq : Continuous q) {y : inverseLimit f} (h : ∀ i, ∃ a, eval f i (q a) = eval f i y) :
    ∃ a, q a = y :=
  (exists_forall_apply_eq (fun _ => by fun_prop) (fun i a ha => by simpa using congrArg (f i) ha) h).imp
    fun _ => ext

variable {p g : ℕ} {K : Subgroup (inverseLimit f)}

theorem exists_generators [CompactSpace K]
    (h : ∀ i, ∃ φ : SurfaceGroup p g →ₜ* Y i, φ.toMonoidHom.range = K.map (eval f i).toMonoidHom) :
    ∃ x : Fin g ⊕ Fin g → K, surfaceRelator x = 1 ∧
      ∀ i (U : OpenSubgroup (Y i)), (∀ j, eval f i (x j) ∈ U) → ∀ y ∈ K, eval f i y ∈ U := by
  let S i := {x : Fin g ⊕ Fin g → K | surfaceRelator (fun j => eval f i (x j)) = 1 ∧
    ∀ U : OpenSubgroup (Y i), (∀ j, eval f i (x j) ∈ U) → ∀ y ∈ K, eval f i y ∈ U}
  have hclosed i : IsClosed (S i) := by
    refine .and (isClosed_eq (continuous_surfaceRelator.comp (by fun_prop)) continuous_const) ?_
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun U => isClosed_imp ?_ isClosed_const
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => U.isOpen.preimage (by fun_prop)
  have hle i : S (i + 1) ⊆ S i := fun x ⟨hr, hx⟩ =>
    ⟨by simpa [map_surfaceRelator] using congrArg (f i) hr,
      fun U => by simpa using hx (U.comap (f i).toMonoidHom (f i).continuous)⟩
  have hne i : (S i).Nonempty := by
    obtain ⟨φ, hφ⟩ := h i
    have : ∀ q, ∃ y ∈ K, eval f i y = φ q := fun q => hφ.le ⟨q, rfl⟩
    choose x hxK hx using this
    refine ⟨fun j => ⟨_, hxK (SurfaceGroup.gen p g j)⟩, by simp [hx, ← map_surfaceRelator],
      fun U hU y hy => ?_⟩
    obtain ⟨q, hq⟩ : ∃ q, φ q = eval f i y := hφ.ge ⟨y, hy, rfl⟩
    exact hq ▸ (SurfaceGroup.topologicallyGenerates p g).mem (U.comap φ.toMonoidHom φ.continuous).isClosed
      (Set.range_subset_iff.2 fun j => by simpa [hx] using hU j) q
  obtain ⟨x, hx⟩ := Set.nonempty_iInter.1 <|
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hle hne (hclosed 0).isCompact hclosed
  exact ⟨x, Subtype.ext (ext fun i =>
    (map_surfaceRelator ((eval f i).comp (subtypeMap K)) x).trans (hx i).1), fun i => (hx i).2⟩

theorem exists_range_eq [Fact p.Prime] (hK : IsClosed (K : Set (inverseLimit f)))
    (h : ∀ i, ∃ φ : SurfaceGroup p g →ₜ* Y i, φ.toMonoidHom.range = K.map (eval f i).toMonoidHom) :
    ∃ φ : SurfaceGroup p g →ₜ* inverseLimit f, φ.toMonoidHom.range = K := by
  have := compactSpace_of_isClosed hK
  have : IsProP p K := by
    refine ⟨fun y => tendsto_subtype_rng.2 <| tendsto_subtype_rng.2 <| tendsto_pi_nhds.2 fun i => ?_⟩
    obtain ⟨φ, hφ⟩ := h i
    obtain ⟨q, hq⟩ : ∃ q, φ q = eval f i y := hφ.ge ⟨y, y.2, rfl⟩
    have := ((map_continuous φ).tendsto 1).comp (IsProP.tendsto_pow (p := p) q)
    simp only [comp_def, map_pow, map_one, hq] at this
    exact this
  obtain ⟨x, hr, hx⟩ := exists_generators h
  let φ := (subtypeMap K).comp (SurfaceGroup.lift p x hr)
  refine ⟨φ, le_antisymm (Set.range_subset_iff.2 fun q => Subtype.prop _)
    fun y hy => exists_apply_eq φ.continuous fun i => ?_⟩
  let ψ := (eval f i).comp φ
  refine mem_of_forall_mem_sup (U := ψ.toMonoidHom.range) (isCompact_range ψ.continuous).isClosed fun N => ?_
  exact hx i ⟨ψ.toMonoidHom.range ⊔ N.toSubgroup, Subgroup.isOpen_mono le_sup_right N.isOpen⟩
    (fun j => Subgroup.mem_sup_left ⟨SurfaceGroup.gen p g j, by simp [ψ, φ]⟩) y hy

end inverseLimit

end MainClauses.AnabelianReciprocity.Tower.Profinite
