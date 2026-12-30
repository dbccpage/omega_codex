import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.CocycleCount

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [TotallyDisconnectedSpace F] (U : Subgroup F) (A : Type) [CommGroup A]

theorem gr_card_Z [Finite A] {r : ℕ} (e : Fin (r + 1) → F) (he : FreeAll e) (hU : IsOpen (U : Set F)) :
    Nat.card (gr_Z U A) = Nat.card (Fin (r + 1) → (F ⧸ U) → A) := by
  classical
  have : Finite (F ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have := gr_W_finite (F ⧸ U) A
  have : Fintype (F ⧸ U) := Fintype.ofFinite _
  refine Nat.card_congr (Equiv.ofBijective (fun c i => c.1 (e i)) ⟨fun c c' h => ?_, fun v => ?_⟩)
  · obtain ⟨T0, -, hu⟩ := he (gr_W (F ⧸ U) A) fun i => gr_hom c.1 c.2.1 (e i)
    have h1 := hu (gr_hom c.1 c.2.1) ⟨gr_hom_lc U hU c.1 c.2.1 c.2.2, fun i => rfl⟩
    have h2 := hu (gr_hom c'.1 c'.2.1) ⟨gr_hom_lc U hU c'.1 c'.2.1 c'.2.2, fun i =>
      SemidirectProduct.ext (congrFun h i).symm rfl⟩
    have h3 : gr_hom c.1 c.2.1 = gr_hom c'.1 c'.2.1 := h1.trans h2.symm
    exact Subtype.ext (funext fun f => congrArg (fun w : gr_W (F ⧸ U) A => w.left) (DFunLike.congr_fun h3 f))
  · obtain ⟨S, ⟨hSl, hSe⟩, -⟩ := he (gr_W (F ⧸ U) A) fun i => ⟨v i, gr_rho (e i)⟩
    have hSr : ∀ f : F, (S f).right = gr_rho f := by
      obtain ⟨T0, -, hu⟩ := he (Equiv.Perm (F ⧸ U)) fun i => gr_rho (e i)
      have h1 := hu (SemidirectProduct.rightHom.comp S) ⟨by rw [MonoidHom.coe_comp]; exact hSl.comp _,
        fun i => by rw [MonoidHom.comp_apply, hSe i]; rfl⟩
      have h2 := hu gr_rho ⟨gr_rho_lc U hU, fun i => rfl⟩
      intro f
      exact DFunLike.congr_fun (h1.trans h2.symm) f
    refine ⟨⟨fun f => (S f).left, wreath_hom_left_mul_cocycle S hSr, hSl.comp fun w : gr_W (F ⧸ U) A => w.left⟩, ?_⟩
    funext i
    show (S (e i)).left = v i
    rw [hSe i]
end

theorem gr_count (l : ℕ) [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [TotallyDisconnectedSpace F] (U : Subgroup F) {r : ℕ} (e : Fin (r + 1) → F)
    (he : FreeAll e) (hU : IsOpen (U : Set F)) :
    Nat.card (gr_H U (Multiplicative (ZMod l))) = l ^ (U.index * r + 1) := by
  have hl : 0 < l := (Fact.out : l.Prime).pos
  have : Finite (F ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have : Finite (Multiplicative (ZMod l)) := by
    have : NeZero l := ⟨hl.ne'⟩
    exact Finite.of_equiv _ Multiplicative.ofAdd
  set A := Multiplicative (ZMod l)
  set d := U.index with hd
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (Subgroup.index_ne_zero_of_finite)
  have hX : Nat.card (F ⧸ U) = d := rfl
  have h1 : Nat.card (gr_Z U A) = l ^ (d * (r + 1)) := by
    rw [gr_card_Z U A e he hU, Nat.card_fun, Nat.card_fun, gr_card_A, hX, Nat.card_fin, pow_mul]
  have h2 := gr_card_hom (gr_R U A)
  rw [(MonoidHom.range_eq_top.2 (gr_R_surj U A hU)), Subgroup.card_top] at h2
  have h3 := gr_card_hom (gr_d U A hU)
  rw [gr_range_d, gr_card_ker_d, Nat.card_fun, gr_card_A, hX] at h3
  have hK : Nat.card (gr_R U A).ker = l ^ (d - 1) := by
    apply Nat.eq_of_mul_eq_mul_right hl
    rw [← h3, ← pow_succ, Nat.sub_add_cancel hd1]
  have he2 : d * (r + 1) = (d * r + 1) + (d - 1) := by
    rw [Nat.mul_succ]; generalize d * r = k; omega
  apply Nat.eq_of_mul_eq_mul_right (pow_pos hl (d - 1))
  rw [← hK, ← h2, h1, he2, pow_add, hK]

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
