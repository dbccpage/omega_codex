import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.GradedLimit.DeltaFunction

namespace PadicSections
namespace G
namespace GradedInducedFactoring

open InducedModuleDelta

theorem core {D A : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
    [AddCommGroup A] [DistribMulAction D A] [TopologicalSpace A] (L : FiniteModuleLimit D A)
    (Y : L.I → Type) [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] [∀ a, MulAction D (Y a)]
    (pt : ∀ a, Y a) (C : ∀ a, Y a → AddSubgroup (L.X a))
    (hint : ∀ a, DirectSum.IsInternal (C a)) (hpt : ∀ a, C a (pt a) = ⊥)
    (hC : ∀ a (g : D) (y : Y a) (m : L.X a), m ∈ C a y → g • m ∈ C a (g • y))
    (hfix : ∀ a (g : D), g • pt a = pt a) (a : L.I) (N : Subgroup D) (hNo : IsOpen (N : Set D))
    (hNt : ∀ g ∈ N, ∀ x : L.X a, g • x = x) (N'' : Subgroup D) (hle : N'' ≤ N)
    (hN''o : IsOpen (N'' : Set D)) (b : L.I) (hab : a ≤ b)
    (hstab : ∀ y : Y b, y ≠ pt b → MulAction.stabilizer D y ≤ N'') :
    ∃ (u : L.X b →+ InducedCosetFunctions D N'' (L.X a)) (w : InducedCosetFunctions D N (L.X a) →+ L.X a),
        (∀ (g : D) x, u (g • x) = g • u x) ∧
        (∀ (g : D) x, w (g • x) = g • w x) ∧
        ∀ x, L.t a b hab x = w (inducedFiberSum hle (u x)) := by
  have : Finite (D ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNo
  have : Finite (D ⧸ N'') := Subgroup.quotient_finite_of_isOpen N'' hN''o
  have : Fintype (D ⧸ N) := Fintype.ofFinite _
  have hmk : ∀ h h' : D, (QuotientGroup.mk h : D ⧸ N) = QuotientGroup.mk h' →
      ∀ x : L.X a, h • x = h' • x := by
    intro h h' hh x
    have hm : h⁻¹ * h' ∈ N := QuotientGroup.eq.mp hh
    have : h' = h * (h⁻¹ * h') := by group
    rw [this, mul_smul, hNt _ hm x]
  let rep : Y b → Y b := fun y => Quotient.out (Quotient.mk (MulAction.orbitRel D (Y b)) y)
  have hrep : ∀ y, ∃ g : D, g • rep y = y := by
    intro y
    have h1 : MulAction.orbitRel D (Y b) (rep y) y := Quotient.exact (Quotient.out_eq _)
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h1
    obtain ⟨g, hg⟩ := h1
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  choose gy hgy using hrep
  have hrep_smul : ∀ (g : D) y, rep (g • y) = rep y := by
    intro g y
    show Quotient.out (Quotient.mk (MulAction.orbitRel D (Y b)) (g • y)) =
      Quotient.out (Quotient.mk (MulAction.orbitRel D (Y b)) y)
    congr 1
    apply Quotient.sound
    show MulAction.orbitRel D (Y b) (g • y) y
    rw [MulAction.orbitRel_apply]
    exact MulAction.mem_orbit y g
  let E := AddEquiv.ofBijective (DirectSum.coeAddMonoidHom (C b)) (hint b)
  have hE : ∀ y (m : C b y), E (DirectSum.of (fun i => C b i) y m) = (m : L.X b) :=
    fun y m => DirectSum.coeAddMonoidHom_of _ _ _
  let dh : (D ⧸ N'') → L.X a →+ InducedCosetFunctions D N'' (L.X a) := fun z =>
    { toFun := fun v => del N'' z v, map_zero' := del_zero N'' z, map_add' := del_add N'' z }
  let uy : ∀ y, C b y →+ InducedCosetFunctions D N'' (L.X a) := fun y =>
    (dh (QuotientGroup.mk (gy y))).comp ((L.t a b hab).comp
      ((DistribSMul.toAddMonoidHom (L.X b) (gy y)⁻¹).comp (C b y).subtype))
  let u : L.X b →+ InducedCosetFunctions D N'' (L.X a) := (DirectSum.toAddMonoid uy).comp E.symm.toAddMonoidHom
  have hu : ∀ y (m : L.X b), m ∈ C b y →
      u m = del N'' (QuotientGroup.mk (gy y)) (L.t a b hab ((gy y)⁻¹ • m)) := by
    intro y m hm
    have h1 : E.symm m = DirectSum.of (fun i => C b i) y ⟨m, hm⟩ := by
      rw [AddEquiv.symm_apply_eq, hE]
    show DirectSum.toAddMonoid uy (E.symm m) = _
    rw [h1, DirectSum.toAddMonoid_of]
    rfl
  have hind : ∀ (P : L.X b → Prop), P 0 → (∀ x x', P x → P x' → P (x + x')) →
      (∀ y (m : L.X b), m ∈ C b y → P m) → ∀ x, P x := by
    intro P h0 hadd hof x
    rw [← E.apply_symm_apply x]
    induction E.symm x using DirectSum.induction_on with
    | zero => rw [map_zero]; exact h0
    | of y m => rw [hE]; exact hof y m m.2
    | add f f' hf hf' => rw [map_add]; exact hadd _ _ hf hf'
  let w : InducedCosetFunctions D N (L.X a) →+ L.X a :=
    { toFun := fun φ => ∑ q : D ⧸ N, (Quotient.out q) • φ q
      map_zero' := by
        show ∑ q : D ⧸ N, (Quotient.out q) • (0 : L.X a) = 0
        simp
      map_add' := by
        intro φ ψ
        show ∑ q : D ⧸ N, (Quotient.out q) • (φ q + ψ q) = _
        simp only [smul_add, Finset.sum_add_distrib] }
  have hw : ∀ φ : InducedCosetFunctions D N (L.X a), w φ = ∑ q : D ⧸ N, (Quotient.out q) • φ q :=
    fun _ => rfl
  refine ⟨u, w, ?_, ?_, ?_⟩
  · intro g
    refine hind (fun x => u (g • x) = g • u x) ?_ ?_ ?_
    · rw [smul_zero, map_zero, smul_zero]
    · intro x x' h h'
      rw [smul_add, map_add, map_add, h, h', smul_add]
    · intro y m hm
      by_cases hy : y = pt b
      · subst hy
        have h0 : m = 0 := by rw [hpt] at hm; exact (AddSubgroup.mem_bot).mp hm
        subst h0
        rw [smul_zero, map_zero, smul_zero]
      · have hm' := hC b g y m hm
        rw [hu _ _ hm', hu _ _ hm, del_smul]
        have hry : rep y ≠ pt b := by
          intro h; apply hy; rw [← hgy y, h, hfix]
        have hgg : gy (g • y) • rep y = g • y := by
          rw [← hrep_smul g y]; exact hgy _
        have hs : (gy y)⁻¹ * g⁻¹ * gy (g • y) ∈ N'' := by
          apply hstab (rep y) hry
          rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hgg, inv_smul_smul]
          exact inv_smul_eq_iff.mpr (hgy y).symm
        obtain ⟨s, hs, hk⟩ : ∃ s ∈ N'', gy (g • y) = g * gy y * s := ⟨_, hs, by group⟩
        rw [hk]
        congr 1
        · rw [QuotientGroup.mk_mul_of_mem _ hs]
          rfl
        · have he : (g * gy y * s)⁻¹ * g = s⁻¹ * (gy y)⁻¹ := by group
          rw [← mul_smul, he, mul_smul, L.t_smul, hNt _ (hle (inv_mem hs))]
  · intro g φ
    rw [hw, hw, Finset.smul_sum]
    refine (Equiv.sum_comp (MulAction.toPerm g) _).symm.trans ?_
    apply Finset.sum_congr rfl
    intro q _
    show Quotient.out (g • q) • (g • φ) (g • q) = g • (Quotient.out q • φ q)
    rw [InducedCosetFunctions.smul_apply, inv_smul_smul, ← mul_smul]
    apply hmk
    rw [QuotientGroup.out_eq']
    show g • q = g • (QuotientGroup.mk (Quotient.out q) : D ⧸ N)
    rw [QuotientGroup.out_eq']
  · refine hind (fun x => L.t a b hab x = w (inducedFiberSum hle (u x))) ?_ ?_ ?_
    · rw [map_zero, map_zero, inducedFiberSum_zero, map_zero]
    · intro x x' h h'
      rw [map_add, map_add, inducedFiberSum_add, map_add, h, h']
    · intro y m hm
      rw [hu y m hm, hw]
      simp only [inducedFiberSum_del, del_apply, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true]
      have hz : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk (gy y) : D ⧸ N'')) : D ⧸ N'') =
          QuotientGroup.mk (gy y) := QuotientGroup.out_eq' _
      have hz' : (Quotient.out (QuotientGroup.mk (gy y) : D ⧸ N''))⁻¹ * gy y ∈ N :=
        hle (QuotientGroup.eq.mp hz)
      rw [hmk _ (gy y), ← L.t_smul, smul_inv_smul]
      rw [QuotientGroup.out_eq']
      exact QuotientGroup.eq.mpr hz'

end GradedInducedFactoring
end G
end PadicSections
