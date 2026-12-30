import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Defs

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.CofinalLevels
noncomputable section
variable {G : Type} [Group G] (N : Subgroup G) {A : Type} [AddCommGroup A]

theorem out_inv_mul_mul_out_mem₂ (g : G) (c : G ⧸ N) : (g • c).out⁻¹ * g * c.out ∈ N := by
  rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq']
  exact (MulAction.Quotient.mk_smul_out N g c).symm

def transferComponent (g : G) (c : G ⧸ N) : N := ⟨(g • c).out⁻¹ * g * c.out, out_inv_mul_mul_out_mem₂ N g c⟩

theorem transferElement_mul (g h : G) (c : G ⧸ N) : transferComponent N (g * h) c = transferComponent N g (h • c) * transferComponent N h c := by
  apply Subtype.ext
  simp only [transferComponent, Subgroup.coe_mul, mul_smul]
  group

variable [Fintype (G ⧸ N)]
def additiveTransfer (ψ : N → A) (g : G) : A := ∑ c : G ⧸ N, ψ (transferComponent N g c)

theorem sum_quotient_smul (h : G) (f : G ⧸ N → A) : ∑ c : G ⧸ N, f (h • c) = ∑ c : G ⧸ N, f c :=
  Equiv.sum_comp (MulAction.toPerm h) f

theorem additiveTransfer_mul (ψ : N → A) (ha : ∀ a b : N, ψ (a * b) = ψ a + ψ b) (g h : G) :
    additiveTransfer N ψ (g * h) = additiveTransfer N ψ g + additiveTransfer N ψ h := by
  simp only [additiveTransfer, transferElement_mul, ha, Finset.sum_add_distrib]
  rw [sum_quotient_smul N h fun c => ψ (transferComponent N g c)]

omit [Fintype (G ⧸ N)] in
theorem additive_apply_inv₂ {H : Type} [Group H] (φ : H → A) (ha : ∀ a b : H, φ (a * b) = φ a + φ b) (a : H) :
    φ a⁻¹ = -φ a := by
  have h1 : φ 1 = 0 := by
    have := ha 1 1
    rw [mul_one] at this
    exact left_eq_add.1 this
  have := ha a⁻¹ a
  rw [inv_mul_cancel, h1] at this
  exact eq_neg_of_add_eq_zero_left this.symm

theorem additiveTransfer_restrict (φ : G → A) (ha : ∀ a b : G, φ (a * b) = φ a + φ b) (g : G) :
    additiveTransfer N (fun a : N => φ a) g = Fintype.card (G ⧸ N) • φ g := by
  simp only [additiveTransfer, transferComponent, ha, additive_apply_inv₂ φ ha, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [sum_quotient_smul N g fun c => φ c.out, Finset.sum_const, Finset.card_univ]
  abel

theorem continuous_additiveTransfer [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace A] [ContinuousAdd A]
    (hN : IsOpen (N : Set G)) (ψ : N → A) (hc : Continuous ψ) : Continuous (additiveTransfer N ψ) := by
  have : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology hN
  refine continuous_finsetSum _ fun c _ => hc.comp (Continuous.subtype_mk ?_ _)
  have h1 : Continuous fun g : G => (g • c).out :=
    (continuous_of_discreteTopology (f := fun d : G ⧸ N => d.out)).comp (continuous_id.smul continuous_const)
  exact (h1.inv.mul continuous_id).mul continuous_const

theorem additiveTransfer_equivariant [N.Normal] (ψ : N → A) (ha : ∀ a b : N, ψ (a * b) = ψ a + ψ b) (κ : G →* G)
    (hκ : ∀ g : G, g⁻¹ * κ g ∈ N) (l : A →+ A) (hl : ∀ a b : N, (b : G) = κ a → ψ b = l (ψ a)) (g : G) :
    additiveTransfer N ψ (κ g) = l (additiveTransfer N ψ g) := by
  have hs : ∀ c : G ⧸ N, κ g • c = g • c := by
    intro c
    rw [← MulAction.Quotient.mk_smul_out N (κ g) c, ← MulAction.Quotient.mk_smul_out N g c, smul_eq_mul,
      smul_eq_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.eq.2 (hκ g)]
  let w : G ⧸ N → N := fun c => ⟨c.out⁻¹ * κ c.out, hκ _⟩
  have h2 : ∀ c : G ⧸ N, l (ψ (transferComponent N g c)) = -ψ (w (g • c)) + ψ (transferComponent N (κ g) c) + ψ (w c) := by
    intro c
    rw [← additive_apply_inv₂ ψ ha, ← ha, ← ha]
    refine (hl _ _ ?_).symm
    simp only [transferComponent, w, Subgroup.coe_mul, Subgroup.coe_inv, hs, map_mul, map_inv]
    group
  simp only [additiveTransfer, map_sum, h2, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [sum_quotient_smul N g fun c => ψ (w c)]
  abel

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.CofinalLevels
