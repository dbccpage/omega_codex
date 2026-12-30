import Mathlib

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Image

open Module

variable {L V H : Type} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V] [Monoid H]

namespace Razmyslov

omit [FiniteDimensional L V] in
theorem trace_smul {ι : Type} [Fintype ι] [DecidableEq ι] (c : V [⋀^ι]→ₗ[L] V) (b : Basis ι L V)
    (f : End L V) : LinearMap.trace L V f • c b = ∑ i, c (Function.update b i (f (b i))) := by
  rw [LinearMap.trace_eq_matrix_trace L b, Matrix.trace, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← b.sum_repr (f (b i)), c.map_update_sum, Fintype.sum_eq_single i fun j hj => by
    rw [c.map_update_smul, c.map_update_self _ hj.symm, smul_zero]]
  simp [LinearMap.toMatrix_apply]

theorem smul_mem_closure (c : V [⋀^Fin (finrank L V)]→ₗ[L] V) {R : Set V} {s : L}
    (hs : s ∈ Subring.closure (LinearMap.trace L V '' {f | Set.MapsTo f R R})) {w : V}
    (hw : w ∈ AddSubgroup.closure (c '' {x | ∀ i, x i ∈ R})) :
    s • w ∈ AddSubgroup.closure (c '' {x | ∀ i, x i ∈ R}) := by
  induction hs using Subring.closure_induction generalizing w with
  | mem s hs =>
    obtain ⟨f, hf, rfl⟩ := hs
    refine (AddSubgroup.mem_comap (f := DistribSMul.toAddMonoidHom V (LinearMap.trace L V f))).1
      ((AddSubgroup.closure_le _).2 ?_ hw)
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : LinearIndependent L x
    · have := trace_smul c (.mk h (h.span_eq_top_of_card_eq_finrank' (by simp)).ge) f
      rw [Basis.coe_mk] at this
      change LinearMap.trace L V f • c x ∈ AddSubgroup.closure _
      rw [this]
      exact sum_mem fun i _ => AddSubgroup.subset_closure
        ⟨_, (Function.forall_update_iff x fun _ y => y ∈ R).2 ⟨hf (hx i), fun j _ => hx j⟩, rfl⟩
    · rw [c.map_linearDependent x h]
      exact zero_mem _
  | zero => simp
  | one => simpa
  | add a b _ _ ha hb => exact add_smul a b w ▸ add_mem (ha hw) (hb hw)
  | neg a _ ha => exact neg_smul a w ▸ neg_mem (ha hw)
  | mul a b _ _ ha hb => exact mul_smul a b w ▸ ha (hb hw)

section Capelli

variable {A : Type} [Ring A] [Algebra L A] {n : ℕ}

variable (L) in
def capelli (x : Fin n → A) : MultilinearMap L (fun _ : Fin n => End L A) A :=
  ∑ σ : Equiv.Perm (Fin n), σ.sign •
    (MultilinearMap.mkPiAlgebraFin L n A).compLinearMap fun i => LinearMap.applyₗ (x (σ i))

theorem capelli_apply (x : Fin n → A) (f : Fin n → End L A) :
    capelli L x f = ∑ σ : Equiv.Perm (Fin n), σ.sign • (List.ofFn fun i => f i (x (σ i))).prod := by
  simp [capelli]

theorem capelli_surjective (b : Basis (Fin n) L A) : Function.Surjective (capelli L b) := fun w => by
  obtain _ | n := n
  · exact ⟨0, b.ext_elem finZeroElim⟩
  refine ⟨fun i => (b.coord i).smulRight (if i = 0 then w else 1), ?_⟩
  rw [capelli_apply, Fintype.sum_eq_single 1 fun σ hσ => ?_]
  · simp
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := DFunLike.ne_iff.1 hσ
  rw [List.prod_eq_zero (List.mem_ofFn.2 ⟨i, by simp [hi]⟩), smul_zero]

theorem span_eq_top [FiniteDimensional L A] {R : Subring A} (hR : Submodule.span L (R : Set A) = ⊤)
    (h : Submodule.span L {f : End L A | Set.MapsTo f R R} = ⊤) :
    Submodule.span L
      {w : A | ∀ s ∈ Subring.closure (LinearMap.trace L A '' {f | Set.MapsTo f R R}), s • w ∈ R} = ⊤ := by
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin (finrank L A)) L A, ∀ i, b i ∈ R :=
    ⟨(Basis.ofSpan hR.ge).reindex ((Basis.ofSpan hR.ge).indexEquiv (finBasis L A)),
      fun i => Basis.ofSpan_subset hR.ge ⟨_, (Basis.reindex_apply ..).symm⟩⟩
  refine Submodule.eq_top_iff'.2 ((capelli_surjective b).forall.2 fun f => ?_)
  refine (Submodule.Quotient.mk_eq_zero _).1 (DFunLike.congr_fun (Basis.ext_multilinear
    (f := (Submodule.mkQ _).compMultilinearMap (capelli L b)) (g := 0) (fun _ => Basis.ofSpan h.ge)
    fun k => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span fun s hs => ?_)) f)
  let c := ((MultilinearMap.mkPiAlgebraFin L _ A).compLinearMap fun i => Basis.ofSpan h.ge (k i)).alternatization
  have hc (x) : c x = capelli L x fun i => Basis.ofSpan h.ge (k i) := by
    rw [MultilinearMap.alternatization_apply, capelli_apply]
    rfl
  refine (AddSubgroup.closure_le R.toAddSubgroup).2 ?_
    (smul_mem_closure c hs (AddSubgroup.subset_closure ⟨b, hb, hc b⟩))
  rintro _ ⟨x, hx, rfl⟩
  rw [hc, capelli_apply]
  exact R.sum_mem fun σ _ => R.zsmul_mem (R.list_prod_mem
    (List.forall_mem_ofFn_iff.2 fun i => Basis.ofSpan_subset h.ge ⟨_, rfl⟩ (hx _))) _

theorem span_mapsTo [IsAzumaya L A] {R : Subring A} (hR : Submodule.span L (R : Set A) = ⊤) :
    Submodule.span L {f : End L A | Set.MapsTo f R R} = ⊤ := by
  refine Submodule.eq_top_iff'.2 ((IsAzumaya.bij (R := L) (A := A)).2.forall.2 fun t => ?_)
  induction t with
  | add s t hs ht => rw [map_add]; exact add_mem hs ht
  | tmul a b =>
    have := Submodule.apply_mem_map₂
      ((LinearMap.mul L (End L A)).compl₁₂ (LinearMap.mul L A) (LinearMap.mul L A).flip)
      (hR.ge (Submodule.mem_top (x := a))) (hR.ge (Submodule.mem_top (x := b.unop)))
    rw [Submodule.map₂_span_span] at this
    convert Submodule.span_mono (t := {f : End L A | Set.MapsTo f R R})
      (Set.image2_subset_iff.2 fun a ha b hb x hx => R.mul_mem ha (R.mul_mem hx hb)) this
    ext
    simp [mul_assoc]

end Capelli

theorem trace_mulLeftRight (a b : End L V) : LinearMap.trace L _ (LinearMap.mulLeftRight L (a, b)) =
    LinearMap.trace L V a * LinearMap.trace L V b := by
  let e := finBasis L V
  have he (k) : LinearMap.toMatrix e e (e.end k) = Matrix.single k.1 k.2 1 := by
    rw [Basis.end_apply, LinearMap.toMatrix_toLin, Matrix.stdBasis_eq_single]
  simp only [LinearMap.trace_eq_matrix_trace L e.end, LinearMap.trace_eq_matrix_trace L e, Matrix.trace,
    Fintype.sum_mul_sum, Fintype.sum_prod_type, Matrix.diag, LinearMap.toMatrix_apply e.end]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  trans LinearMap.toMatrix e e (a * e.end (i, j) * b) i j
  · simp [Matrix.stdBasis]
  · rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, he]
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]

end Razmyslov

open Razmyslov in
theorem span_traceConductor_eq_top (hV : (Module.finrank L V : L) ≠ 0) {r : H →* Module.End L V}
    (h : Submodule.span L (Set.range r) = ⊤) :
    Submodule.span L {w : Module.End L V | ∀ s ∈ Subring.closure (Set.range fun e => LinearMap.trace L V (r e)),
      s • w ∈ AddSubgroup.closure (Set.range r)} = ⊤ := by
  have : NeZero (finrank L V) := ⟨fun h => by simp [h] at hV⟩
  have := IsAzumaya.matrix L (Fin (finrank L V))
  have : IsAzumaya L (End L V) := .of_AlgEquiv _ _ _ (algEquivMatrix (finBasis L V)).symm
  let R := Subring.closure (Set.range r)
  let S := Subring.closure (LinearMap.trace L (End L V) '' {f | Set.MapsTo f R R})
  have hR : Submodule.span L (R : Set (End L V)) = ⊤ :=
    top_unique (h ▸ Submodule.span_mono Subring.subset_closure)
  have hr (e) : r e ∈ R := Subring.subset_closure ⟨e, rfl⟩
  have hS (a b) : LinearMap.trace L V (r a) * LinearMap.trace L V (r b) ∈ S :=
    Subring.subset_closure ⟨_, fun x hx => R.mul_mem (R.mul_mem (hr a) hx) (hr b), trace_mulLeftRight _ _⟩
  rw [eq_top_iff, ← span_eq_top hR (span_mapsTo hR), Submodule.span_le]
  refine fun w hw => (Submodule.smul_mem_iff _ hV).1 (Submodule.subset_span fun s hs => ?_)
  have key : s * finrank L V ∈ S ∧ ∀ e, LinearMap.trace L V (r e) * (s * finrank L V) ∈ S := by
    refine Subring.InClosure.recOn hs ⟨by simp, fun e => by simpa using hS e 1⟩
      ⟨by simp, fun e => by simpa using hS e 1⟩ ?_ fun ha hb => ?_
    · rintro _ ⟨a, rfl⟩ t ht
      exact ⟨by simpa only [mul_assoc] using ht.2 a,
        fun e => by simpa only [mul_assoc] using mul_mem (hS e a) ht.1⟩
    · simp only [add_mul, mul_add]
      exact ⟨add_mem ha.1 hb.1, fun e => add_mem (ha.2 e) (hb.2 e)⟩
  have := Subring.mem_closure_iff.1 (hw _ key.1)
  rwa [← MonoidHom.coe_mrange, Submonoid.closure_eq, mul_smul] at this

end MainClauses.AnabelianReciprocity.Tower.Exact.Image
