import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02

namespace PadicSections.GrothendieckTeichmullerTheory.T

open Set

private theorem hasSimplyConnectedBasis_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (h : HasSimplyConnectedBasis Y) : HasSimplyConnectedBasis X := by
  intro x U hU
  obtain ⟨V, hVU, hV, hx, hs⟩ := h (e x) (e.symm ⁻¹' U)
    (e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU))
  refine ⟨e ⁻¹' V, fun y hy => by simpa using hVU hy, hV.preimage e.continuous, hx, ?_⟩
  exact (e.sets (s := e ⁻¹' V) (t := V) rfl).toHomotopyEquiv.simplyConnectedSpace

private theorem isOpen_setOf_injective_complex (I : Type) [Finite I] :
    IsOpen {a : I → ℂ | Function.Injective a} := by
  have : {a : I → ℂ | Function.Injective a} = ⋂ i, ⋂ j, ⋂ _ : i ≠ j, {a | a i ≠ a j} := by
    ext a
    simp only [mem_iInter, mem_setOf_eq]
    exact ⟨fun h i j hij => h.ne hij, fun h i j e => by_contra fun n => h i j n e⟩
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)

private theorem isPathConnected_compl_of_countable {S : Set ℂ} (h : S.Countable) : IsPathConnected Sᶜ :=
  h.isPathConnected_compl_of_one_lt_rank (by simp)

private theorem pathConnectedSpace_conf (I : Type) [Finite I] : PathConnectedSpace (PlaneConfiguration I) := by
  obtain ⟨f, hf⟩ := exists_injective_nat I
  refine ⟨⟨⟨fun i => (f i : ℂ), Nat.cast_injective.comp hf⟩⟩, fun a b => ?_⟩
  let L : ℂ → I → ℂ := fun t i => a.1 i + t * (b.1 i - a.1 i)
  have hL : Continuous L := by fun_prop
  have hS : ({t | Function.Injective (L t)}ᶜ).Countable := by
    refine (countable_range fun p : I × I => (a.1 p.2 - a.1 p.1) /
      ((b.1 p.1 - a.1 p.1) - (b.1 p.2 - a.1 p.2))).mono fun t ht => ?_
    obtain ⟨i, j, e, n⟩ := Function.not_injective_iff.1 ht
    have e' : a.1 j - a.1 i = t * ((b.1 i - a.1 i) - (b.1 j - a.1 j)) := by
      simp only [L] at e
      linear_combination -e
    have h0 : (b.1 i - a.1 i) - (b.1 j - a.1 j) ≠ 0 := fun h => by
      rw [h, mul_zero, sub_eq_zero] at e'
      exact n (a.2 e').symm
    exact ⟨(i, j), (div_eq_iff h0).2 e'⟩
  have hp := isPathConnected_compl_of_countable hS
  rw [compl_compl] at hp
  have h0 : L 0 = a.1 := by ext i; simp [L]
  have h1 : L 1 = b.1 := by ext i; simp [L]
  have hj := (hp.image hL).joinedIn a.1 ⟨0, by simpa [h0] using a.2, h0⟩ b.1
    ⟨1, by simpa [h1] using b.2, h1⟩
  have hj' : JoinedIn {a : I → ℂ | Function.Injective a} a.1 b.1 :=
    hj.mono (by rintro _ ⟨t, ht, rfl⟩; exact ht)
  exact hj'.joined_subtype

private theorem moduli_hasSimplyConnectedBasis (slc_holds : ConfigurationSlice) (hThin : Thin) (I : Type) [Finite I] : HasSimplyConnectedBasis (M I) := by
  classical
  have := Fintype.ofFinite I
  rcases subsingleton_or_nontrivial I with hI | hI
  · have : Subsingleton (M I) := ⟨by
      rintro ⟨a⟩ ⟨b⟩
      refine Quotient.sound ⟨1, ∑ i, (b.1 i - a.1 i), one_ne_zero, fun i => ?_⟩
      rw [Fintype.sum_subsingleton _ i]; ring⟩
    intro x U hU
    have : Nonempty (univ : Set (M I)) := ⟨⟨x, trivial⟩⟩
    exact ⟨univ, fun y _ => Subsingleton.elim x y ▸ mem_of_mem_nhds hU, isOpen_univ, trivial,
      inferInstance⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  obtain ⟨s, hs, -⟩ := slc_holds I i j 0 1 hij zero_ne_one
  let V : Submodule ℂ (I → ℂ) :=
    LinearMap.ker (LinearMap.proj i) ⊓ LinearMap.ker (LinearMap.proj j)
  have hV : ∀ v, v ∈ V ↔ v i = 0 ∧ v j = 0 := fun v => Iff.rfl
  let e : I → ℂ := Pi.single j 1
  have ei : e i = 0 := Pi.single_eq_of_ne hij _
  have ej : e j = 1 := Pi.single_eq_same _ _
  let U : Set V := {v | Function.Injective (v.1 + e)}
  have hU : IsOpen U := (isOpen_setOf_injective_complex I).preimage (continuous_subtype_val.add continuous_const)
  have m1 : ∀ x, (s x).1 - e ∈ V := fun x => (hV _).2 (by simp [(hs x).2, ei, ej])
  have m2 : ∀ x, (⟨_, m1 x⟩ : V) ∈ U := fun x => by simpa [U] using (s x).2
  refine hasSimplyConnectedBasis_of_homeomorph (Y := U)
    { toFun := fun x => ⟨_, m2 x⟩
      invFun := fun v => mk ⟨v.1.1 + e, v.2⟩
      left_inv := fun x => ?_
      right_inv := fun v => ?_
      continuous_toFun := (((continuous_subtype_val.comp s.continuous).sub
        continuous_const).subtype_mk _).subtype_mk _
      continuous_invFun := mk.continuous.comp
        (((continuous_subtype_val.comp continuous_subtype_val).add continuous_const).subtype_mk _) }
    (hThin V U hU).1
  · refine Eq.trans (congrArg mk (Subtype.ext ?_)) (hs x).1
    exact sub_add_cancel _ _
  · obtain ⟨h1, h2, h3⟩ := hs (mk ⟨v.1.1 + e, v.2⟩)
    obtain ⟨c, d, -, h⟩ := Quotient.exact h1
    obtain ⟨vi, vj⟩ := (hV _).1 v.1.2
    have hd := h i
    have hc := h j
    rw [h2] at hd
    rw [h3] at hc
    simp only [Pi.add_apply, vi, vj, ei, ej] at hd hc
    have hd' : d = 0 := by linear_combination -hd
    have hc' : c = 1 := by linear_combination hd - hc
    refine Subtype.ext (Subtype.ext (funext fun k => ?_))
    have := h k
    rw [hd', hc', one_mul, add_zero] at this
    exact sub_eq_iff_eq_add.2 this.symm

theorem conf_connected_of (hFar : Far) (coveringThirdLemma : TcH) (slc_holds : ConfigurationSlice) (hThin : Thin) :
    Cnn := by
  intro I _
  have := Fintype.ofFinite I
  have := pathConnectedSpace_conf I
  refine ⟨this, (hThin _ _ (isOpen_setOf_injective_complex I)).1, inferInstance, moduli_hasSimplyConnectedBasis slc_holds hThin I, fun a => ⟨?_, ?_⟩⟩
  · exact isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_of_countable (countable_range a.1))
  · exact (hThin ℂ (range a.1)ᶜ (finite_range a.1).isClosed.isOpen_compl).1

end PadicSections.GrothendieckTeichmullerTheory.T
