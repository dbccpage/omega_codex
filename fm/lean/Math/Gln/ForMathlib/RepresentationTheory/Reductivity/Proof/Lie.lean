import Gln.ForMathlib.RepresentationTheory.Reductivity.Defs
import Gln.ForMathlib.Lie.Recoupling.Whitehead

open LieAlgebra LieModule Module

namespace Science.ChevalleyTensorSemisimple

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]

omit [CharZero k] in
private theorem hasTrivialRadical_quotient (h : ∀ z ∈ radical k L, ∀ x : L, ⁅x, z⁆ = 0) :
    HasTrivialRadical k (L ⧸ radical k L) := by
  rw [hasTrivialRadical_iff_no_abelian_ideals]
  intro J hJ
  let q : L →ₗ⁅k⁆ L ⧸ radical k L := ⟨(radical k L).toSubmodule.mkQ, rfl⟩
  have hq (x : L) : q x = 0 ↔ x ∈ radical k L := Submodule.Quotient.mk_eq_zero _
  let I : LieIdeal k L := J.comap q
  have h1 : ⁅I, I⁆ ≤ radical k L := by
    rw [LieSubmodule.lie_le_iff]
    intro a ha b hb
    rw [← hq, q.map_lie]
    exact congrArg Subtype.val (hJ.trivial ⟨q a, ha⟩ ⟨q b, hb⟩)
  have h2 : IsSolvable I := by
    refine .mk (k := 2) ((LieIdeal.derivedSeries_eq_bot_iff (R := k) I 2).2 ?_)
    rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero, eq_bot_iff,
      LieSubmodule.lie_le_iff]
    intro a _ b hb
    exact h b (h1 hb) a
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨x, rfl⟩ : ∃ x, q x = y := Submodule.mkQ_surjective _ y
  exact (hq x).2 ((LieIdeal.solvable_iff_le_radical k L I).1 h2 hy)

theorem lie_exists_invariant (h : ∀ z ∈ radical k L, ∀ x : L, ⁅x, z⁆ = 0)
    {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W] (φ : L →ₗ⁅k⁆ End k W)
    (hz : ∀ z ∈ radical k L, ∀ w, φ z (φ z w) = 0 → φ z w = 0)
    (f : Dual k W) (hf : ∀ x w, f (φ x w) = 0) (h0 : f ≠ 0) : ∃ w, f w ≠ 0 ∧ ∀ x, φ x w = 0 := by
  induction hn : finrank k W using Nat.strong_induction_on generalizing W with | _ n ih
  by_cases hr : ∀ z ∈ radical k L, φ z = 0
  · have := hasTrivialRadical_quotient h
    let ψ : (L ⧸ radical k L) →ₗ⁅k⁆ End k W :=
      ⟨(radical k L).toSubmodule.liftQ φ.toLinearMap hr, by
        rintro ⟨a⟩ ⟨b⟩
        exact φ.map_lie a b⟩
    let := LieRingModule.compLieHom W ψ
    have := LieModule.compLieHom W ψ
    obtain ⟨w, hw, hw'⟩ := Science.PhysicalSymmetry.Malcev.exists_invariant (L := L ⧸ radical k L) f
      (by rintro ⟨a⟩ w; exact hf a w) h0
    exact ⟨w, hw, fun x => hw' (Submodule.Quotient.mk x)⟩
  push Not at hr
  obtain ⟨z, hzr, hz0⟩ := hr
  have comm (x : L) (w : W) : φ z (φ x w) = φ x (φ z w) := by
    have := congr($(φ.map_lie x z) w)
    rw [h z hzr x, map_zero] at this
    exact (sub_eq_zero.1 this.symm).symm
  let N := LinearMap.ker (φ z)
  have hN (x : L) : ∀ w ∈ N, φ x w ∈ N := fun w hw => by
    rw [LinearMap.mem_ker] at hw ⊢
    rw [comm, hw, map_zero]
  let ψ : L →ₗ⁅k⁆ End k N :=
    { toFun x := (φ x).restrict (hN x)
      map_add' a b := by ext; simp
      map_smul' c a := by ext; simp
      map_lie' := by intro a b; ext; simp [Ring.lie_def] }
  have hc : N ⊔ LinearMap.range (φ z) = ⊤ := by
    refine Submodule.eq_top_of_disjoint _ _ ?_ ?_
    · rw [add_comm, LinearMap.finrank_range_add_finrank_ker]
    · rw [Submodule.disjoint_def]
      rintro _ hw ⟨w, rfl⟩
      exact hz z hzr w hw
  obtain ⟨w, hw, hw'⟩ := ih _ (hn ▸ Submodule.finrank_lt (s := N) (fun e => hz0 (LinearMap.ker_eq_top.1 e))) ψ
    (fun y hy w e => Subtype.ext (hz y hy w (congrArg Subtype.val e))) (f ∘ₗ N.subtype) (fun x w => hf x w)
    (fun e => h0 (LinearMap.ext fun w => by
      obtain ⟨a, ha, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (hc.ge (Submodule.mem_top (x := w)))
      have : f a = 0 := congr($e ⟨a, ha⟩)
      simp [this, hf])) rfl
  exact ⟨w, hw, fun x => congrArg Subtype.val (hw' x)⟩

private theorem radical_on_minimal [IsAlgClosed k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (φ : L →ₗ⁅k⁆ End k V) {N : Submodule k V}
    (hN : Minimal (fun N : Submodule k V => N ≠ ⊥ ∧ ∀ x, ∀ v ∈ N, φ x v ∈ N) N) {z : L} (hz : z ∈ radical k L) :
    ∃ μ : k, ∀ v ∈ N, φ z v = μ • v := by
  let ψ : L →ₗ⁅k⁆ End k N :=
    { toFun x := (φ x).restrict (hN.1.2 x)
      map_add' a b := by ext; simp
      map_smul' c a := by ext; simp
      map_lie' := by intro a b; ext; simp [Ring.lie_def] }
  let := LieRingModule.compLieHom N ψ
  have := LieModule.compLieHom N ψ
  have : Nontrivial N := Submodule.nontrivial_iff_ne_bot.2 hN.1.1
  obtain ⟨χ, hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable k (radical k L) N
  let M : LieSubmodule k L N := weightSpaceOfIsLieTower k N (A := radical k L) χ
  have hM : M.toSubmodule.map N.subtype = N := by
    refine hN.eq_of_le ⟨?_, ?_⟩ (Submodule.map_subtype_le _ _)
    · obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : weightSpace N χ)
      exact (Submodule.ne_bot_iff _).2 ⟨v, ⟨v, hv, rfl⟩, fun e => hv0 (Subtype.ext (Subtype.ext e))⟩
    · rintro x _ ⟨v, hv, rfl⟩
      exact ⟨ψ x v, M.lie_mem (x := x) hv, rfl⟩
  refine ⟨χ ⟨z, hz⟩, fun v hv => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hM.ge hv
  exact congrArg Subtype.val ((mem_weightSpace χ w).1 hw ⟨z, hz⟩)

theorem radical_action [IsAlgClosed k] {G V : Type*} [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {π : Representation k G V} (hπ : π.IsSemisimpleRepresentation) (φ : L →ₗ⁅k⁆ End k V)
    (h1 : ∀ W : Submodule k V, (∀ g, ∀ w ∈ W, π g w ∈ W) → ∀ x, ∀ w ∈ W, φ x w ∈ W)
    (h2 : ∀ g x, ∃ y, ∀ v, φ x (π g v) = π g (φ y v)) {z : L} (hz : z ∈ radical k L) :
    (∀ x : L, φ ⁅x, z⁆ = 0) ∧ ⨆ μ, End.eigenspace (φ z) μ = ⊤ := by
  let P := fun N : Submodule k V => N ≠ ⊥ ∧ ∀ x, ∀ v ∈ N, φ x v ∈ N
  have back (g : G) (N : Submodule k V) : (N.map (π g)).map (π g⁻¹) = N := by
    rw [← Submodule.map_comp, ← End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; exact Submodule.map_id N
  have hP (g : G) {N} (h : P N) : P (N.map (π g)) := by
    refine ⟨fun e => h.1 (by rw [← back g N, e, Submodule.map_bot]), ?_⟩
    rintro x _ ⟨v, hv, rfl⟩
    obtain ⟨y, hy⟩ := h2 g x
    exact ⟨φ y v, h.2 y v hv, (hy v).symm⟩
  have hmin (g : G) {N} (h : Minimal P N) : Minimal P (N.map (π g)) := by
    refine ⟨hP g h.1, fun M hM hle => ?_⟩
    have := h.2 (hP g⁻¹ hM) (by simpa [back] using Submodule.map_mono (f := π g⁻¹) hle)
    have := Submodule.map_mono (f := π g) this
    have e := back g⁻¹ M
    rw [inv_inv] at e
    rwa [e] at this
  have top : sSup {N | Minimal P N} = ⊤ := by
    obtain ⟨C, hC, hc⟩ := semisimple_iff.1 hπ (sSup {N | Minimal P N}) fun g w hw => by
      have : (sSup {N | Minimal P N}).map (π g) ≤ sSup {N | Minimal P N} := by
        rw [Submodule.map_le_iff_le_comap, sSup_le_iff]
        intro N hN
        rw [← Submodule.map_le_iff_le_comap]
        exact le_sSup (hmin g hN)
      exact this ⟨w, hw, rfl⟩
    by_contra hne
    have hC0 : P C := ⟨fun e => hne (by simpa [e] using hc.sup_eq_top), h1 C hC⟩
    obtain ⟨N, hle, hN⟩ := exists_minimal_le_of_wellFoundedLT P C hC0
    exact hN.1.1 (eq_bot_iff.2 (hc.inf_eq_bot ▸ le_inf (le_sSup hN) hle))
  constructor
  · intro x
    rw [← LinearMap.ker_eq_top, eq_top_iff, ← top, sSup_le_iff]
    intro N hN v hv
    obtain ⟨μ, hμ⟩ := radical_on_minimal φ hN hz
    simp [Ring.lie_def, hμ v hv, hμ _ (hN.1.2 x v hv)]
  · rw [eq_top_iff, ← top, sSup_le_iff]
    intro N hN v hv
    obtain ⟨μ, hμ⟩ := radical_on_minimal φ hN hz
    exact Submodule.mem_iSup_of_mem μ (End.mem_eigenspace_iff.2 (hμ v hv))

end Science.ChevalleyTensorSemisimple
