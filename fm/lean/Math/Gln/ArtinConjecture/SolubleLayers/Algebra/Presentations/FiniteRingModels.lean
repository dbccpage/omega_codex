import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.Lovasz
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation

open Function Matrix

namespace ArtinSoluble.FinModel
open Lovasz

variable {Λ I I' k l Y M : Type} [Ring Λ] [Fintype k] [Fintype l] [AddCommGroup Y] [Module Λ Y]
  [AddCommGroup M] [Module Λ M]

abbrev Fam (Λ I : Type) [Ring Λ] : Type 1 := ∀ (M : Type) [AddCommGroup M] [Module Λ M], Submodule ℤ (I → M)

structure IsLE (F : Fam Λ I) (t : k → I) : Prop where
  map : ∀ {M M' : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ M'] [Finite M] [Finite M']
    (f : M →ₗ[Λ] M') {b : I → M}, b ∈ F M → f ∘ b ∈ F M'
  comap : ∀ {M M' : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ M'] [Finite M] [Finite M']
    (f : M →ₗ[Λ] M') {b : I → M}, Injective f → f ∘ b ∈ F M' → b ∈ F M
  det : ∀ {M : Type} [AddCommGroup M] [Module Λ M] [Finite M] {b : I → M}, b ∈ F M → (∀ j, b (t j) = 0) → b = 0

def FinPresents (F : Fam Λ I) (D : Matrix l k Λ) (u : Matrix I k Λ) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M], Set.BijOn (mvec u) {x : k → M | mvec D x = 0} (F M)

def FinReps (F : Fam Λ I) (y : I → Y) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M], Set.BijOn (fun f : Y →ₗ[Λ] M => f ∘ y) Set.univ (F M)

variable {F : Fam Λ I}

theorem FinReps.card {y : I → Y} (h : FinReps F y) [Finite M] : Nat.card (Y →ₗ[Λ] M) = Nat.card (F M) :=
  Nat.card_congr ((Equiv.Set.univ _).symm.trans (h M).equiv)

theorem IsLE.exists_reps [Finite Λ] {t : k → I} (h : IsLE F t) :
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module Λ Y) (π : (k → Λ) →ₗ[Λ] Y) (y : I → Y),
      Surjective π ∧ FinReps F y := by
  classical
  obtain ⟨_, ⟨M₀, _, _, _, b₀, hb₀, rfl⟩, hmin⟩ := exists_minimal_of_wellFoundedLT
    (fun N : Submodule Λ (k → Λ) => ∃ (M : Type) (_ : AddCommGroup M) (_ : Module Λ M) (_ : Finite M),
      ∃ b ∈ F M, LinearMap.ker (Fintype.linearCombination Λ (b ∘ t)) = N)
    ⟨_, Λ, inferInstance, inferInstance, inferInstance, 0, zero_mem _, rfl⟩
  set e := Fintype.linearCombination Λ (b₀ ∘ t) with he
  have hr : ∀ i, b₀ i ∈ LinearMap.range e := fun i => (Submodule.Quotient.mk_eq_zero _).1 <|
    congrFun (h.det (h.map (LinearMap.range e).mkQ hb₀) fun j =>
      (Submodule.Quotient.mk_eq_zero _).2 ⟨Pi.single j 1, by simp [he]⟩) i
  choose u hu using hr
  let π := (LinearMap.ker e).mkQ
  have hy : π ∘ u ∈ F _ := h.comap ((LinearMap.ker e).liftQ e le_rfl)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)) (by convert hb₀; exact funext hu)
  have ht : ∀ j, π (u (t j)) = π (Pi.single j 1) := fun j =>
    (Submodule.Quotient.eq _).2 (by rw [LinearMap.sub_mem_ker_iff, hu]; simp [he])
  refine ⟨_, _, _, π, π ∘ u, Submodule.mkQ_surjective _, fun M _ _ _ =>
    ⟨fun f _ => h.map f hy, fun f _ g _ hfg => ?_, fun b hb => ?_⟩⟩
  · refine Submodule.linearMap_qext _ ((Pi.basisFun Λ k).ext fun j => ?_)
    have : f (π (u (t j))) = g (π (u (t j))) := congrFun hfg (t j)
    rw [ht] at this; simpa [π] using this
  · have hk : LinearMap.ker e ≤ LinearMap.ker e ⊓ LinearMap.ker (Fintype.linearCombination Λ (b ∘ t)) :=
      hmin ⟨M₀ × M, inferInstance, inferInstance, inferInstance, _,
        add_mem (h.map (LinearMap.inl Λ M₀ M) hb₀) (h.map (LinearMap.inr Λ M₀ M) hb), by
          ext v; simp [he, Fintype.linearCombination_apply, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]⟩ inf_le_left
    refine ⟨(LinearMap.ker e).liftQ _ (hk.trans inf_le_right), trivial,
      sub_eq_zero.1 (h.det (sub_mem (h.map _ hy) hb) fun j => ?_)⟩
    simp only [Pi.sub_apply, Function.comp_apply, ht]
    simp [π]

theorem mvec_map_single [DecidableEq k] (f : (k → Λ) →ₗ[Λ] M) (u : Matrix I k Λ) :
    mvec u (fun j => f (Pi.single j 1)) = fun i => f (u i) := by
  ext i
  simp only [mvec, ← f.map_smul, ← map_sum]
  congr 1; ext; simp [Pi.single_apply]

omit [Fintype l] in
variable (M) in
theorem bijOn_hom [DecidableEq k] {π : (k → Λ) →ₗ[Λ] Y} (hπ : Surjective π) {D : Matrix l k Λ}
    (hD : LinearMap.ker π = Submodule.span Λ (Set.range D.row)) :
    Set.BijOn (fun (f : Y →ₗ[Λ] M) j => (f ∘ₗ π) (Pi.single j 1)) Set.univ {x | mvec D x = 0} := by
  refine ⟨fun f _ => (mvec_map_single _ D).trans (funext fun i => ?_), fun f _ g _ h => ?_, fun x hx => ?_⟩
  · have : π (D i) = 0 := hD.ge (Submodule.subset_span ⟨i, rfl⟩)
    simp [this]
  · exact (LinearMap.cancel_right hπ).1 ((Pi.basisFun Λ k).ext fun j => by simpa using congrFun h j)
  · refine ⟨(LinearMap.ker π).liftQ (Fintype.linearCombination Λ x) (hD.le.trans (Submodule.span_le.2 ?_)) ∘ₗ
      (π.quotKerEquivOfSurjective hπ).symm.toLinearMap, trivial, by simp⟩
    rintro _ ⟨i, rfl⟩; exact congrFun hx i

omit [Fintype l] in
theorem card_hom {π : (k → Λ) →ₗ[Λ] Y} (hπ : Surjective π) {D : Matrix l k Λ}
    (hD : LinearMap.ker π = Submodule.span Λ (Set.range D.row)) :
    Nat.card (Y →ₗ[Λ] M) = Nat.card {x : k → M // mvec D x = 0} := by
  classical exact Nat.card_congr ((Equiv.Set.univ _).symm.trans (bijOn_hom M hπ hD).equiv)

omit [Fintype l] in
theorem FinReps.presents {y : I → Y} (h : FinReps F y) {π : (k → Λ) →ₗ[Λ] Y} (hπ : Surjective π)
    {D : Matrix l k Λ} (hD : LinearMap.ker π = Submodule.span Λ (Set.range D.row)) : ∃ u, FinPresents F D u := by
  classical
  choose u hu using fun i => hπ (y i)
  refine ⟨of u, fun M _ _ _ => ?_⟩
  have b := bijOn_hom M hπ hD
  rw [← b.image_eq, ← Set.bijOn_comp_iff b.injOn]
  exact (h M).congr fun f _ => ((mvec_map_single _ _).trans (funext fun i => congrArg f (hu i))).symm

section Dual
variable {C M' : Type} [AddCommGroup C] [AddCommGroup M'] [Module Λᵐᵒᵖ M']

def Dualises (C : Type) [AddCommGroup C] (N : ℕ) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Finite M], (∀ m : M, N • m = 0) → Nat.card (M →+ C) = Nat.card M

variable {N : ℕ}

theorem nsmul_eq_zero (hN : (N : Λ) = 0) (m : M) : N • m = 0 := by rw [← Nat.cast_smul_eq_nsmul Λ, hN, zero_smul]

theorem Dualises.finite (hC : Dualises C N) [Finite M] (h : ∀ m : M, N • m = 0) : Finite (M →+ C) :=
  Nat.finite_of_card_ne_zero (hC M h ▸ Nat.card_pos.ne')

theorem Dualises.card_ann (hC : Dualises C N) [Finite M] (h : ∀ m : M, N • m = 0) (H : AddSubgroup M) :
    Nat.card {f : M →+ C // H ≤ f.ker} * Nat.card H = Nat.card M := by
  rw [H.card_eq_card_quotient_mul_card_addSubgroup, ← hC (M ⧸ H) (by
    rintro ⟨m⟩; exact congrArg (QuotientAddGroup.mk (s := H)) (h m))]
  congr 1
  exact Nat.card_congr ⟨fun f => QuotientAddGroup.lift H f.1 f.2, fun f => ⟨f.comp (QuotientAddGroup.mk' H),
    fun m hm => by simp [(QuotientAddGroup.eq_zero_iff m).2 hm]⟩, fun _ => rfl, fun f => by ext; rfl⟩

theorem Dualises.eq_zero (hC : Dualises C N) [Finite M] (h : ∀ m : M, N • m = 0) (m : M)
    (hm : ∀ f : M →+ C, f m = 0) : m = 0 := by
  have := hC.card_ann h (AddSubgroup.zmultiples m)
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (by simpa using hm)), hC M h, mul_eq_left₀ Nat.card_pos.ne'] at this
  simpa using AddSubgroup.card_eq_one.1 this

variable (Λ) in
structure IsDual (B : M →+ M' →+ C) : Prop where
  left : ∀ m, (∀ m', B m m' = 0) → m = 0
  right : ∀ m', (∀ m, B m m' = 0) → m' = 0
  smul : ∀ (a : Λ) m m', B (a • m) m' = B m (MulOpposite.op a • m')

theorem IsDual.card [Finite M] [Finite M'] (hC : Dualises C N) (hN : (N : Λ) = 0) {B : M →+ M' →+ C}
    (hB : IsDual Λ B) : Nat.card M ≤ Nat.card M' := by
  have h := nsmul_eq_zero (Λ := Λᵐᵒᵖ) (M := M') (N := N) (congrArg MulOpposite.op hN)
  have := hC.finite h
  exact (Nat.card_le_card_of_injective B ((injective_iff_map_eq_zero _).2 fun m hm => hB.left m (by simp [hm]))).trans
    (hC M' h).le

theorem IsDual.card_ker [Finite M] [Finite M'] (hC : Dualises C N) (hN : (N : Λ) = 0) {B : M →+ M' →+ C}
    (hB : IsDual Λ B) (D : Matrix l k Λ) :
    Nat.card {x : k → M // mvec D x = 0} * Nat.card M ^ Nat.card l =
      Nat.card {x : l → M' // mvec (Dᵀ.map MulOpposite.op) x = 0} * Nat.card M ^ Nat.card k := by
  classical
  have h := nsmul_eq_zero (M := M) hN
  have := hC.finite h
  have hb : Bijective B.flip := Injective.bijective_of_nat_card_le
    ((injective_iff_map_eq_zero _).2 fun m hm => hB.right m fun x => DFunLike.congr_fun hm x)
    ((hC M h).le.trans (hB.card hC hN))
  let d : (k → M) →+ l → M := .mk' (mvec D) fun x y => by ext; simp [mvec, Finset.sum_add_distrib]
  let E : (l → M') → (l → M) →+ C := fun x => ∑ i, (B.flip (x i)).comp (Pi.evalAddMonoidHom _ i)
  have hE : ∀ x y, E x y = ∑ i, B (y i) (x i) := by simp [E]
  have hs : ∀ {n : Type} [Fintype n] (x : n → M') i m, ∑ j, B ((Pi.single i m : n → M) j) (x j) = B m (x i) :=
    fun x i m => by rw [Finset.sum_eq_single i] <;> simp +contextual
  have hEb : Bijective E := by
    refine ⟨fun x y e => funext fun i => hb.1 (AddMonoidHom.ext fun m => ?_), fun f => ?_⟩
    · simpa [hE, hs] using DFunLike.congr_fun e (Pi.single i m)
    · choose x hx using fun i => hb.2 (f.comp (AddMonoidHom.single (fun _ => M) i))
      exact ⟨x, AddMonoidHom.functions_ext _ _ _ fun i m => by rw [hE, hs]; exact DFunLike.congr_fun (hx i) m⟩
  have had : ∀ x y, E x (d y) = ∑ j, B (y j) (mvec (Dᵀ.map MulOpposite.op) x j) := fun x y => by
    simp [hE, d, mvec, hB.smul]; exact Finset.sum_comm
  have e : {x : l → M' // mvec (Dᵀ.map MulOpposite.op) x = 0} ≃ {f : (l → M) →+ C // d.range ≤ f.ker} :=
    (Equiv.ofBijective E hEb).subtypeEquiv fun x => ⟨by rintro hx _ ⟨y, rfl⟩; simp [had, hx],
      fun hx => funext fun j => hB.right _ fun m => by simpa [had, hs] using hx ⟨Pi.single j m, rfl⟩⟩
  rw [← Nat.card_fun, ← Nat.card_fun, ← hC.card_ann (nsmul_eq_zero hN) d.range, Nat.card_congr e,
    ← d.ker.card_mul_index, AddSubgroup.index_ker, mul_left_comm]
  rfl

abbrev dualModule {Λ' : Type} [Ring Λ'] (σ : Λ' →+* Λᵐᵒᵖ) (M C : Type) [AddCommGroup M] [Module Λ M]
    [AddCommGroup C] : Module Λ' (M →+ C) := Module.compHom (R := Λᵈᵐᵃ) (M →+ C) σ

theorem card_free : Nat.card ((k → Λ) →ₗ[Λ] M) = Nat.card M ^ Nat.card k := by
  rw [← Nat.card_fun]; exact Nat.card_congr ((Pi.basisFun Λ k).constr ℕ).symm.toEquiv

theorem exists_model [Finite Λ] (hC : Dualises C N) (hN : (N : Λ) = 0) {F' : Fam Λᵐᵒᵖ I'} {t : k → I}
    {k' : Type} [Fintype k'] {t' : k' → I'} (hF : IsLE F t) (hF' : IsLE F' t')
    (h : ∀ (M M' : Type) [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λᵐᵒᵖ M'] [Finite M] [Finite M']
      (B : M →+ M' →+ C), IsDual Λ B →
      Nat.card (F M) * Nat.card M ^ Nat.card l = Nat.card (F' M') * Nat.card M ^ Nat.card k) :
    ∃ (D : Matrix l k Λ) (u : Matrix I k Λ) (u' : Matrix I' l Λᵐᵒᵖ),
      FinPresents F D u ∧ FinPresents F' (Dᵀ.map MulOpposite.op) u' := by
  classical
  have : Finite Λᵐᵒᵖ := .of_equiv _ MulOpposite.opEquiv
  obtain ⟨Y, _, _, π, y, hπ, hy⟩ := hF.exists_reps
  obtain ⟨Y', _, _, π', y', hπ', hy'⟩ := hF'.exists_reps
  have := Finite.of_surjective _ hπ'
  obtain ⟨r, hr⟩ := exists_exact (Q := l → Λ) π hπ fun M _ _ _ T => by
    let _ := dualModule (.id Λᵐᵒᵖ) M C
    let _ := dualModule (.id Λᵐᵒᵖ) (M ⧸ T) C
    have := hC.finite (nsmul_eq_zero (M := M) hN)
    have := hC.finite (nsmul_eq_zero (M := M ⧸ T) hN)
    have h1 := h M (M →+ C) AddMonoidHom.eval
      ⟨hC.eq_zero (nsmul_eq_zero hN), fun _ h => AddMonoidHom.ext h, fun _ _ _ => rfl⟩
    have h2 := h (M ⧸ T) (M ⧸ T →+ C) AddMonoidHom.eval
      ⟨hC.eq_zero (nsmul_eq_zero hN), fun _ h => AddMonoidHom.ext h, fun _ _ _ => rfl⟩
    let i : (M ⧸ T →+ C) →ₗ[Λᵐᵒᵖ] M →+ C := ⟨⟨fun f => f.comp T.mkQ.toAddMonoidHom, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have hi : Injective i := fun f g e => (AddMonoidHom.cancel_right (f := T.mkQ.toAddMonoidHom) T.mkQ_surjective).1 e
    have h3 := Nat.card_le_card_of_injective (fun f : Y' →ₗ[Λᵐᵒᵖ] M ⧸ T →+ C => i ∘ₗ f)
      fun _ _ => (LinearMap.cancel_left hi).1
    rw [hy'.card, hy'.card] at h3
    rw [hy.card, hy.card, card_free, card_free]
    refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (Nat.card_pos (α := M ⧸ T)) (Nat.card l))
    rw [mul_right_comm, h2, mul_right_comm, mul_assoc, mul_assoc, ← mul_pow, ← mul_pow,
      ← T.card_eq_card_quotient_mul_card, h1]
    gcongr
  let D : Matrix l k Λ := of fun i => r (Pi.basisFun Λ l i)
  have hD : LinearMap.ker π = Submodule.span Λ (Set.range D.row) := by
    rw [hr.linearMap_ker_eq, LinearMap.range_eq_map, ← (Pi.basisFun Λ l).span_eq, Submodule.map_span,
      ← Set.range_comp]; rfl
  let L := Submodule.span Λᵐᵒᵖ (Set.range (Dᵀ.map MulOpposite.op).row)
  obtain ⟨e⟩ := nonempty_equiv (Λ := Λᵐᵒᵖ) (Y := _ ⧸ L) (Y' := Y') fun M' _ _ _ => by
    let _ := dualModule (RingEquiv.opOp Λ).toRingHom M' C
    have hM := nsmul_eq_zero (Λ := Λᵐᵒᵖ) (M := M') (N := N) (congrArg MulOpposite.op hN)
    have := hC.finite hM
    have hB : IsDual Λ (AddMonoidHom.id (M' →+ C)) := ⟨fun _ h => AddMonoidHom.ext h, hC.eq_zero hM, fun _ _ _ => rfl⟩
    have := h _ _ _ hB
    rw [← hy.card, card_hom hπ hD, hB.card_ker hC hN] at this
    rw [hy'.card, card_hom L.mkQ_surjective L.ker_mkQ]
    exact Nat.eq_of_mul_eq_mul_right (pow_pos Nat.card_pos _) this
  obtain ⟨u, hu⟩ := hy.presents hπ hD
  obtain ⟨u', hu'⟩ := hy'.presents (π := e.toLinearMap ∘ₗ L.mkQ) (e.surjective.comp L.mkQ_surjective)
    ((e.ker_comp _).trans L.ker_mkQ)
  exact ⟨D, u, u', hu, hu'⟩

end Dual
end ArtinSoluble.FinModel
