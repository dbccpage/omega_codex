import Gln.AnabelianGeometry.Foundations.MagnusExpansion.SurfaceRingMaps
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.ContinuousMapUniqueness

namespace PadicSections
namespace MagnusFiltration

open SurfaceWeightFiltration SurfaceWordRingMaps

namespace SurfaceMagnusMaps

def Good (p g w : ℕ) {F : Type} [Group F] [TopologicalSpace F] (x : SL g → F) (n : ℕ)
    (φ : F →* (SurfaceWordRing p g w n)ˣ) : Prop :=
  IsOpen (φ.ker : Set F) ∧
    ∀ i, ((φ (x i) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) = 1 + SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i)

theorem val_lift (R : Type) [Ring R] (g n : ℕ) (u : SL g → Rˣ)
    (hn : ∀ i, ((u i : R) - 1) ^ n = 0) :
    ((FreeGroup.lift u (surfaceWord g) : Rˣ) : R) = (List.ofFn fun i : Fin g =>
      (1 + ((u (i, true) : R) - 1)) * (1 + ((u (i, false) : R) - 1)) *
      truncatedInvOneAdd n ((u (i, true) : R) - 1) * truncatedInvOneAdd n ((u (i, false) : R) - 1)).prod := by
  have hinv : ∀ i, truncatedInvOneAdd n ((u i : R) - 1) = ((u i)⁻¹ : Rˣ) := fun i =>
    Units.eq_inv_of_mul_eq_one_left (by
      have := truncatedInvOneAdd_mul n ((u i : R) - 1) (hn i); rwa [add_sub_cancel] at this)
  change Units.coeHom R (FreeGroup.lift u (surfaceWord g)) = _
  unfold surfaceWord
  rw [map_list_prod, List.map_ofFn, map_list_prod, List.map_ofFn]
  congr 1; congr 1; funext i
  simp [hinv]

def Q (p g w n : ℕ) : Subgroup (SurfaceWordRing p g w n)ˣ where
  carrier := {u | (u : SurfaceWordRing p g w n) - 1 ∈ J p g w n 1}
  one_mem' := by
    show ((1 : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 ∈ J p g w n 1
    rw [Units.val_one, sub_self]; exact zero_mem _
  mul_mem' := by
    intro u v hu hv
    show ((u * v : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 ∈ J p g w n 1
    have e : ((u * v : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 =
        ((u : SurfaceWordRing p g w n) - 1) * v + ((v : SurfaceWordRing p g w n) - 1) := by
      rw [Units.val_mul, sub_mul, one_mul]; abel
    rw [e]
    exact add_mem (mul_right_mem hu _) hv
  inv_mem' := by
    intro u hu
    show ((u⁻¹ : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 ∈ J p g w n 1
    have e : ((u⁻¹ : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 =
        (-((u : SurfaceWordRing p g w n) - 1)) * ↑u⁻¹ := by
      rw [neg_mul, sub_mul, Units.mul_inv, one_mul, neg_sub]
    rw [e]
    exact mul_right_mem (neg_mem hu) _

noncomputable def xu (p : ℕ) [Fact p.Prime] {g w : ℕ} (hw : 1 ≤ w) (n : ℕ) (i : SL g) :
    Q p g w n :=
  ⟨(IsNilpotent.isUnit_one_add ⟨n, X_pow p hw n i⟩).unit, by
    show ((IsUnit.unit _ : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 ∈ J p g w n 1
    rw [IsUnit.unit_spec, add_sub_cancel_left]; exact anti hw (X_mem p g w n i)⟩

theorem letterUnit_val_eq_one_add_iota (p : ℕ) [Fact p.Prime] {g w : ℕ} (hw : 1 ≤ w) (n : ℕ) (i : SL g) :
    (((xu p hw n i : Q p g w n) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) =
      1 + SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i) :=
  IsUnit.unit_spec _

theorem pn (p : ℕ) [Fact p.Prime] (g w n : ℕ) (a : SurfaceWordRing p g w n) : (p ^ n) • a = 0 := by
  have h0 : (p : SurfaceWordRing p g w n) ^ n = 0 :=
    eq_zero (le_refl n) (by simpa using pow_mem (p_mem p g w n) n)
  rw [nsmul_eq_mul, Nat.cast_pow, h0, zero_mul]

theorem pgroup (p : ℕ) [Fact p.Prime] {g w : ℕ} (hw : 1 ≤ w) (n : ℕ) :
    IsPGroup p (Q p g w n) := by
  have hfin := SurfaceWeightFiltration.finite p g w n hw
  have hK : IsPGroup p (Multiplicative (J p g w n 1)) := by
    intro a
    refine ⟨n, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    apply Subtype.ext
    rw [AddSubgroup.coe_nsmul, pn]
    rfl
  have : Finite (Multiplicative (J p g w n 1)) :=
    inferInstanceAs (Finite (J p g w n 1))
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hK
  refine IsPGroup.of_card (n := k) ?_
  rw [← hk]
  refine Nat.card_eq_of_bijective
    (fun u : Q p g w n => (⟨((u : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1, u.2⟩ :
      J p g w n 1)) ⟨?_, ?_⟩
  · intro u v h
    apply Subtype.ext; apply Units.ext
    have := congrArg Subtype.val h
    simpa using this
  · intro a
    refine ⟨⟨(IsNilpotent.isUnit_one_add ⟨n, J1_pow p a.2⟩).unit, ?_⟩, ?_⟩
    · show ((IsUnit.unit _ : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 ∈ J p g w n 1
      rw [IsUnit.unit_spec, add_sub_cancel_left]; exact a.2
    · apply Subtype.ext
      show ((IsUnit.unit _ : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 = a.1
      rw [IsUnit.unit_spec, add_sub_cancel_left]

theorem lift_letterUnit_surfaceWord_eq_one (p : ℕ) [Fact p.Prime] {g w : ℕ} (hw : 1 ≤ w) (n : ℕ) :
    FreeGroup.lift (xu p hw n) (surfaceWord g) = 1 := by
  have hc := DFunLike.congr_fun (FreeGroup.ext_hom ((Q p g w n).subtype.comp
    (FreeGroup.lift (xu p hw n))) (FreeGroup.lift fun i => ((xu p hw n i : Q p g w n) :
      (SurfaceWordRing p g w n)ˣ)) (fun i => by simp)) (surfaceWord g)
  have h2 := val_lift (SurfaceWordRing p g w n) g n (fun i => ((xu p hw n i : Q p g w n) : (SurfaceWordRing p g w n)ˣ))
    (fun i => by rw [letterUnit_val_eq_one_add_iota, add_sub_cancel_left]; exact X_pow p hw n i)
  apply Subtype.ext; apply Units.ext
  rw [Subgroup.coe_one, Units.val_one]
  change (((Q p g w n).subtype.comp (FreeGroup.lift (xu p hw n)) (surfaceWord g) :
    (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) = 1
  rw [hc, h2]
  simp only [letterUnit_val_eq_one_add_iota, add_sub_cancel_left]
  rw [← hom_truncatedSurfaceRelator, mk_truncatedSurfaceRelator]

theorem exists_good (p : ℕ) [Fact p.Prime] {g w : ℕ} (hw : 1 ≤ w) {F : Type} [Group F]
    [TopologicalSpace F] (x : SL g → F) (hF : IsPresented p F x {surfaceWord g}) (n : ℕ) :
    ∃ φ, Good p g w x n φ := by
  have hfin := SurfaceWeightFiltration.finite p g w n hw
  have : Finite (Q p g w n) :=
    Finite.of_injective (fun u : Q p g w n => ((u : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n))
      (fun u v h => Subtype.ext (Units.ext h))
  obtain ⟨φ', hop, hxφ⟩ := hF.univ (Q p g w n) (pgroup p hw n) (xu p hw n) (by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    exact lift_letterUnit_surfaceWord_eq_one p hw n)
  have hker : ((Q p g w n).subtype.comp φ').ker = φ'.ker := by
    ext f; simp [MonoidHom.mem_ker]
  refine ⟨(Q p g w n).subtype.comp φ', by rw [hker]; exact hop, fun i => ?_⟩
  rw [MonoidHom.comp_apply, hxφ i]
  exact letterUnit_val_eq_one_add_iota p hw n i

theorem unique (p : ℕ) {g w : ℕ} {F : Type} [Group F] [TopologicalSpace F] (x : SL g → F)
    (hF : IsPresented p F x {surfaceWord g}) (n : ℕ) (φ φ' : F →* (SurfaceWordRing p g w n)ˣ)
    (h : Good p g w x n φ) (h' : Good p g w x n φ') : φ = φ' := by
  have := hF.prop.grp
  exact ExistUniq.eq x hF.dense φ φ' h.1 h'.1 fun i => Units.ext (by rw [h.2 i, h'.2 i])

theorem step_eq (p : ℕ) {g w : ℕ} {F : Type} [Group F] [TopologicalSpace F] (x : SL g → F)
    (hF : IsPresented p F x {surfaceWord g}) (n : ℕ) (φ : F →* (SurfaceWordRing p g w n)ˣ)
    (hφ : Good p g w x n φ) : SurfaceMagnusStep p g w x n = φ.ker := by
  apply le_antisymm
  · exact iInf_le_of_le φ (iInf_le_of_le hφ.1 (iInf_le_of_le hφ.2 le_rfl))
  · refine le_iInf fun φ' => le_iInf fun h1 => le_iInf fun h2 => ?_
    rw [unique p x hF n φ' φ ⟨h1, h2⟩ hφ]

theorem img (p : ℕ) {g w : ℕ} {F : Type} [Group F] [TopologicalSpace F] (x : SL g → F)
    (hF : IsPresented p F x {surfaceWord g}) (n : ℕ) (φ : F →* (SurfaceWordRing p g w n)ˣ)
    (hφ : Good p g w x n φ) (f : F) :
    ((φ f : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 ∈ J p g w n w := by
  have := hF.prop.grp
  let H : Subgroup F :=
    { carrier := {f | ((φ f : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 ∈ J p g w n w}
      one_mem' := by
        show ((φ 1 : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 ∈ J p g w n w
        rw [map_one, Units.val_one, sub_self]; exact zero_mem _
      mul_mem' := by
        intro a b ha hb
        show ((φ (a * b) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 ∈ J p g w n w
        have e : ((φ (a * b) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 =
            (((φ a : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1) * (φ b : (SurfaceWordRing p g w n)ˣ) +
              (((φ b : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1) := by
          rw [map_mul, Units.val_mul, sub_mul, one_mul]; abel
        rw [e]
        exact add_mem (mul_right_mem ha _) hb
      inv_mem' := by
        intro a ha
        show ((φ a⁻¹ : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 ∈ J p g w n w
        have e : ((φ a⁻¹ : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 =
            (-(((φ a : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1)) * ↑(φ a)⁻¹ := by
          rw [map_inv, neg_mul, sub_mul, Units.mul_inv, one_mul, neg_sub]
        rw [e]
        exact mul_right_mem (neg_mem ha) _ }
  have hker : φ.ker ≤ H := fun a ha => by
    show ((φ a : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 ∈ J p g w n w
    rw [MonoidHom.mem_ker.mp ha, Units.val_one, sub_self]; exact zero_mem _
  have hO : IsOpen (H : Set F) := Subgroup.isOpen_mono hker hφ.1
  have hC := Subgroup.isClosed_of_isOpen _ hO
  have hcl : Subgroup.closure (Set.range x) ≤ H := (Subgroup.closure_le _).mpr (by
    rintro _ ⟨i, rfl⟩
    show ((φ (x i) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 ∈ J p g w n w
    rw [hφ.2 i, add_sub_cancel_left]; exact X_mem p g w n i)
  have hf : f ∈ closure ((Subgroup.closure (Set.range x) : Subgroup F) : Set F) := by
    rw [hF.dense.closure_eq]; trivial
  exact (closure_minimal (fun a ha => hcl ha) hC) hf

noncomputable def down (p : ℕ) [Fact p.Prime] (g : ℕ) {w : ℕ} (hw : 1 ≤ w) {m n : ℕ}
    (hmn : m ≤ n) {F : Type} [Group F] (φ : F →* (SurfaceWordRing p g w n)ˣ) : F →* (SurfaceWordRing p g w m)ˣ :=
  (Units.map (proj p g hw hmn).toMonoidHom).comp φ

theorem down_val (p : ℕ) [Fact p.Prime] (g : ℕ) {w : ℕ} (hw : 1 ≤ w) {m n : ℕ}
    (hmn : m ≤ n) {F : Type} [Group F] (φ : F →* (SurfaceWordRing p g w n)ˣ) (f : F) :
    ((down p g hw hmn φ f : (SurfaceWordRing p g w m)ˣ) : SurfaceWordRing p g w m) =
      proj p g hw hmn ((φ f : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) := rfl

theorem down_good (p : ℕ) [Fact p.Prime] {g w : ℕ} (hw : 1 ≤ w) {m n : ℕ} (hmn : m ≤ n)
    {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (x : SL g → F)
    (φ : F →* (SurfaceWordRing p g w n)ˣ)
    (hφ : Good p g w x n φ) : Good p g w x m (down p g hw hmn φ) := by
  refine ⟨Subgroup.isOpen_mono (fun f hf => ?_) hφ.1, fun i => ?_⟩
  · rw [MonoidHom.mem_ker] at hf ⊢
    unfold down; rw [MonoidHom.comp_apply, hf, map_one]
  · rw [down_val, hφ.2 i, map_add, map_one, proj_mk]

theorem mem_J (p : ℕ) [Fact p.Prime] {g w : ℕ} (hw : 1 ≤ w) {F : Type} [Group F]
    [TopologicalSpace F] (x : SL g → F) (hF : IsPresented p F x {surfaceWord g}) {m n : ℕ}
    (hmn : m ≤ n) (φ : F →* (SurfaceWordRing p g w n)ˣ) (hφ : Good p g w x n φ) (f : F)
    (hf : f ∈ SurfaceMagnusStep p g w x m) : ((φ f : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 ∈ J p g w n m := by
  have := hF.prop.grp
  rw [step_eq p x hF m _ (down_good p hw hmn x φ hφ), MonoidHom.mem_ker] at hf
  apply proj_ker p g hw hmn
  rw [← down_val, hf, Units.val_one, map_one]

end SurfaceMagnusMaps

end MagnusFiltration
end PadicSections
