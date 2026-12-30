import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup
theorem exists_transfer_crossedMap {E : Type} [Group E] (N S H : Subgroup E) [N.Normal] [Finite N] [H.FiniteIndex] (cm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (s1 : S ⊓ N = ⊥) (s2 : S ⊔ N = H) :
    S.FiniteIndex ∧ ∃ F : E → N, (∀ g h, F (g * h) = MulAut.conjNormal g (F h) * F g) ∧ (∀ n : N, F n = n ^ H.index) ∧ ∀ g ∈ S.normalCore, F g = 1 := by
  classical
  let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := fun a b => Subtype.ext (cm _ a.2 _ b.2) }
  have nN : N.Normal := inferInstance
  have := Fintype.ofFinite (E ⧸ H)
  have un : ∀ (a b : N) (y : E ⧸ S), a.1 • y = b.1 • y → a = b := fun a b y e => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    have m : (a.1 * y)⁻¹ * (b.1 * y) ∈ S ⊓ N := ⟨QuotientGroup.eq.1 e, by simpa [mul_assoc] using nN.conj_mem _ (a⁻¹ * b).2 y⁻¹⟩
    rw [s1, mem_bot, inv_mul_eq_one, mul_left_inj] at m
    exact Subtype.ext m
  have ex : ∀ (g : E) (c : E ⧸ H), c = g → ∃ n : N, (g : E ⧸ S) = n.1 • (c.out : E ⧸ S) := fun g c e => by
    have m : c.out⁻¹ * g ∈ N ⊔ S := by rw [sup_comm, s2, ← QuotientGroup.eq, QuotientGroup.out_eq', e]
    obtain ⟨n, a, s, b, o⟩ := mem_sup_of_normal_left.1 m
    refine ⟨⟨_, nN.conj_mem n a c.out⟩, (QuotientGroup.eq.2 ?_).symm⟩
    rw [eq_inv_mul_iff_mul_eq] at o
    simpa [← o, mul_assoc] using b
  have : Finite (E ⧸ S) := .of_surjective (fun x : N × (E ⧸ H) => x.1.1 • (x.2.out : E ⧸ S)) fun y => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨n, e⟩ := ex g g rfl
    exact ⟨(n, g), e.symm⟩
  choose φ hφ using fun (g : E) (c : E ⧸ H) => show ∃ n : N, g • (c.out : E ⧸ S) = n.1 • ((g • c).out : E ⧸ S) from ex (g * c.out) (g • c) (MulAction.Quotient.coe_smul_out H g c).symm
  have fx : ∀ g ∈ H.normalCore, ∀ c : E ⧸ H, g • c = c := fun g m c => by
    rw [normalCore_eq_ker] at m
    exact DFunLike.congr_fun m c
  refine ⟨finiteIndex_of_finite_quotient, fun g => ∏ c, φ g c, fun g h => ?_, fun n => ?_, fun g m => Finset.prod_eq_one fun c _ => un _ _ c.out ?_⟩
  · beta_reduce
    rw [map_prod, ← Equiv.prod_comp (MulAction.toPerm h) (φ g), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => un _ _ ((g * h) • c).out ?_
    rw [← hφ, mul_smul, hφ, coe_mul, mul_smul, mul_smul g h c, MulAction.toPerm_apply, ← hφ g, MulAut.conjNormal_apply, mul_smul, mul_smul, inv_smul_smul]
  · beta_reduce
    rw [Finset.prod_congr rfl fun c _ => un (φ n c) n c.out (by rw [hφ n c, fx n (normal_le_normalCore.2 (le_sup_right.trans s2.le) n.2)]), Finset.prod_const, index_eq_card, Nat.card_eq_fintype_card]
    rfl
  · have := hφ g c
    rw [fx g (normalCore_mono (le_sup_left.trans s2.le) m)] at this
    rw [normalCore_eq_ker] at m
    rw [← this, coe_one, one_smul]
    exact DFunLike.congr_fun m (c.out : E ⧸ S)
theorem complementAveraging_holds : ComplementAveraging := by
  rintro p _ E _ _ _ N H ⟨_, pN, _, cm⟩ - i ⟨S, c, s1, s2⟩
  have : H.FiniteIndex := ⟨fun e => i (e ▸ dvd_zero p)⟩
  obtain ⟨_, F, f1, f2, f3⟩ := exists_transfer_crossedMap N S H cm s1 s2
  let T : Subgroup E :=
    { carrier := {g | F g = 1}
      mul_mem' := fun {g h} (a : F g = 1) (b : F h = 1) => show F _ = 1 by rw [f1, a, b, map_one, mul_one]
      one_mem' := f3 1 (one_mem _)
      inv_mem' := fun {g} (a : F g = 1) => show F _ = 1 by simpa [a, f3 1 (one_mem _)] using (f1 g⁻¹ g).symm }
  have b : Function.Bijective fun n : N => n ^ H.index := (pN.powEquiv' i).bijective
  refine ⟨T, T.isClosed_of_isOpen (isOpen_mono (H₁ := S.normalCore) f3 (isOpen_of_isClosed_of_finiteIndex _ (normalCore_isClosed _ c))), eq_bot_iff.2 fun n m => ?_, eq_top_iff.2 fun g _ => ?_⟩
  · exact congrArg Subtype.val (b.1 (((f2 ⟨n, m.2⟩).symm.trans m.1).trans (one_pow _).symm))
  · obtain ⟨n, e⟩ := b.2 (F g)⁻¹
    have : F (n * g) = 1 := by
      rw [f1, f2, show n ^ H.index = _ from e, mul_inv_eq_one]
      exact Subtype.ext (by rw [MulAut.conjNormal_apply, cm _ n.2 _ (F g).2, mul_inv_cancel_right])
    rw [← inv_mul_cancel_left n.1 g]
    exact mul_mem (mem_sup_right (inv_mem n.2)) (mem_sup_left this)
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
