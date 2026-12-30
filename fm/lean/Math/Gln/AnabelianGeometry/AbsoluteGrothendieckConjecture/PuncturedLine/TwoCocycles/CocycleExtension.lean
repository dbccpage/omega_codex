import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.TwoCocycles.CocyclesAreCoboundaries

namespace AbsoluteGrothendieck.PuncturedLineInertia.TwoCocycles
noncomputable section

section
variable {G A : Type} [Group G] [CommGroup A] [MulDistribMulAction G A]

abbrev hc_Coc (G A : Type) [Group G] [CommGroup A] [MulDistribMulAction G A] : Type :=
  {c : G → G → A // ∀ σ τ υ : G, c σ τ * c (σ * τ) υ = σ • c τ υ * c σ (τ * υ)}

@[ext] structure hc_Tw (c : hc_Coc G A) : Type where
  a : A
  g : G

variable (c : hc_Coc G A)

theorem hc_c1 (υ : G) : c.1 1 υ = c.1 1 1 := by
  have h := c.2 1 1 υ
  rw [one_mul, one_smul, one_mul] at h
  exact (mul_right_cancel h).symm

theorem hc_c2 (σ : G) : c.1 σ 1 = σ • c.1 1 1 := by
  have h := c.2 σ 1 1
  rw [mul_one, one_mul] at h
  exact mul_right_cancel h

instance hc_instMul : Mul (hc_Tw c) := ⟨fun x y => ⟨x.a * x.g • y.a * c.1 x.g y.g, x.g * y.g⟩⟩
instance hc_instOne : One (hc_Tw c) := ⟨⟨(c.1 1 1)⁻¹, 1⟩⟩
instance hc_instInv : Inv (hc_Tw c) := ⟨fun x => ⟨(c.1 1 1)⁻¹ * (x.g⁻¹ • x.a * c.1 x.g⁻¹ x.g)⁻¹, x.g⁻¹⟩⟩

theorem hc_mul_a (x y : hc_Tw c) : (x * y).a = x.a * x.g • y.a * c.1 x.g y.g := rfl
theorem hc_mul_g (x y : hc_Tw c) : (x * y).g = x.g * y.g := rfl

instance hc_instGroup : Group (hc_Tw c) := Group.ofLeftAxioms
  (fun x y z => hc_Tw.ext (by
      simp only [hc_mul_a, hc_mul_g, smul_mul', mul_smul]
      calc _ = x.a * x.g • y.a * x.g • y.g • z.a * (c.1 x.g y.g * c.1 (x.g * y.g) z.g) := by ac_rfl
        _ = _ := by rw [c.2]; ac_rfl) (mul_assoc _ _ _))
  (fun x => hc_Tw.ext (by
      show (c.1 1 1)⁻¹ * (1 : G) • x.a * c.1 1 x.g = x.a
      rw [one_smul, hc_c1 c x.g, mul_right_comm, inv_mul_cancel, one_mul]) (one_mul _))
  (fun x => hc_Tw.ext (by
      show (c.1 1 1)⁻¹ * (x.g⁻¹ • x.a * c.1 x.g⁻¹ x.g)⁻¹ * x.g⁻¹ • x.a * c.1 x.g⁻¹ x.g = (c.1 1 1)⁻¹
      rw [mul_assoc, inv_mul_cancel_right]) (inv_mul_cancel _))

def hc_pi : hc_Tw c →* G := MonoidHom.mk' (fun x => x.g) fun _ _ => rfl

def cocycleExtensionInl₂ : A →* hc_Tw c := MonoidHom.mk' (fun a => ⟨a * (c.1 1 1)⁻¹, 1⟩) fun a b => hc_Tw.ext (by
  show a * b * (c.1 1 1)⁻¹ = a * (c.1 1 1)⁻¹ * (1 : G) • (b * (c.1 1 1)⁻¹) * c.1 1 1
  rw [one_smul, mul_assoc _ _ (c.1 1 1), inv_mul_cancel_right, mul_right_comm]) (one_mul _).symm

theorem hc_ext : hc_Ext (hc_pi c) (cocycleExtensionInl₂ c) where
  surj := fun g => ⟨⟨1, g⟩, rfl⟩
  inj := fun _ _ h => mul_right_cancel (congrArg hc_Tw.a h)
  comp := fun _ => rfl
  ker := fun x hx => ⟨x.a * c.1 1 1, hc_Tw.ext (mul_inv_cancel_right _ _) (Eq.symm hx)⟩
  conj := fun x a => hc_Tw.ext (by
    show x.a * x.g • (a * (c.1 1 1)⁻¹) * c.1 x.g 1 = x.g • a * (c.1 1 1)⁻¹ * (1 : G) • x.a * c.1 1 x.g
    rw [hc_c2 c x.g, hc_c1 c x.g, one_smul, mul_assoc, ← smul_mul', inv_mul_cancel_right, mul_right_comm,
      inv_mul_cancel_right, mul_comm]) ((mul_one _).trans (one_mul _).symm)

end

theorem hc_h2 (p : ℕ) [Fact p.Prime] : NormStatement → H2ConditionOpenSubgroup p := by
  intro hN k _ _ _ M _ _ _ E _ _ _ _ hG c hc0 hc
  let c' : hc_Coc (E ≃ₐ[M] E) Eˣ := ⟨fun σ τ => Units.mk0 (c σ τ) (hc0 σ τ), fun σ τ υ => Units.ext (hc σ τ υ)⟩
  obtain ⟨s, hs1, hs2⟩ := hc_split hG (hc_ext c') hilbert90_subgroup
    fun N σ a1 a2 a3 a a4 a5 => hc_nrm hN k Fact.out N σ a1 a2 a3 a a4 a5
  refine ⟨fun σ => ((s σ).a⁻¹ : Eˣ), fun σ => Units.ne_zero _, fun σ τ => ?_⟩
  have h1 : ∀ x, (s x).g = x := hs1
  have h2 : (s (σ * τ)).a = (s σ).a * σ • (s τ).a * c'.1 σ τ := by rw [hs2, hc_mul_a, h1, h1]
  have h3 : c'.1 σ τ * (s (σ * τ)).a⁻¹ = (s σ).a⁻¹ * σ • (s τ).a⁻¹ := by
    rw [h2, smul_inv', mul_inv, mul_comm, inv_mul_cancel_right, mul_inv]
  exact congrArg Units.val h3

end
end AbsoluteGrothendieck.PuncturedLineInertia.TwoCocycles
