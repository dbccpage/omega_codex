import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup

def compactGroupEquivOfBijective {A B : Type} [Group A] [TopologicalSpace A] [CompactSpace A] [Group B] [TopologicalSpace B] [T2Space B]
    (f : A →* B) (c : Continuous f) (b : Function.Bijective f) : A ≃ₜ* B :=
  { MulEquiv.ofBijective f b with
    continuous_toFun := c
    continuous_invFun := (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f b) c).symm.continuous }

theorem fp_holds : EqualOuterActions := by
  intro p _ E _ _ _ E' _ _ _ G q q' β i cq cq' r r' hz hg
  have m : ∀ y, q y ∈ G := fun y => r ▸ ⟨y, rfl⟩
  let q0 : E →* G := q.codRestrict G m
  let c : E →* MulAut q.ker := MulAut.conjNormal
  have hc : ∀ y u, (c y u).1 = y * u * y⁻¹ := fun _ _ => rfl
  let H : Subgroup (E × E') :=
    { carrier := {x | q' x.2 = β (q0 x.1) ∧ ∀ u, (i (c x.1 u)).1 = x.2 * i u * x.2⁻¹}
      one_mem' := ⟨by simp, fun u => by simp⟩
      mul_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], fun u => by
        rw [Prod.fst_mul, Prod.snd_mul, map_mul, MulAut.mul_apply, ha.2, hb.2]; group⟩
      inv_mem' := fun {a} ha => ⟨by simp [ha.1], fun u => by
        have := ha.2 (c a.1⁻¹ u)
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at this
        rw [Prod.fst_inv, Prod.snd_inv, this]; group⟩ }
  have cl : IsClosed (H : Set (E × E')) := by
    have c0 : Continuous q0 := cq.subtype_mk _
    refine (isClosed_eq (cq'.comp continuous_snd)
      (continuous_subtype_val.comp (β.continuous.comp (c0.comp continuous_fst)))).inter ?_
    have : IsClosed (⋂ u : q.ker, {x : E × E' | (i (c x.1 u)).1 = x.2 * i u * x.2⁻¹}) := isClosed_iInter fun u => by
      have : Continuous fun x : E × E' => c x.1 u :=
        Continuous.subtype_mk (f := fun x : E × E' => x.1 * u * x.1⁻¹) (by fun_prop) _
      exact isClosed_eq (continuous_subtype_val.comp (i.continuous.comp this)) (by fun_prop)
    rwa [← Set.ofPred_forall] at this
  have : CompactSpace H := isCompact_iff_compactSpace.1 cl.isCompact
  have hk : ∀ k : q.ker, (k.1, (i k).1) ∈ H := fun k => ⟨by
    have : q0 k = 1 := Subtype.ext k.2
    rw [this, map_one]; exact (i k).2, fun u => by
    have : c k u = k * u * k⁻¹ := Subtype.ext rfl
    rw [this, map_mul, map_mul, map_inv]; rfl⟩
  have hG : ∀ g : G, ∃ x ∈ H, q x.1 = g ∧ q' x.2 = β g := fun g => by
    obtain ⟨y, y', h1, h2, h3⟩ := hg g
    exact ⟨(y, y'), ⟨by rw [show q0 y = g from Subtype.ext h1]; exact h2, fun u => h3 u _ rfl⟩, h1, h2⟩
  have i2 : ∀ y, (y, 1) ∈ H → y = 1 := fun y h => by
    have h1 : β (q0 y) = 1 := Subtype.ext (h.1.symm.trans (map_one q'))
    have h2 : q0 y = 1 := β.injective (h1.trans (map_one β).symm)
    refine mem_bot.1 (hz ▸ ⟨congrArg Subtype.val h2, mem_centralizer_iff.2 fun u hu => ?_⟩)
    have h3 : c y ⟨u, hu⟩ = ⟨u, hu⟩ := i.injective (Subtype.ext (by simpa using h.2 ⟨u, hu⟩))
    have h4 : y * u * y⁻¹ = u := congrArg Subtype.val h3
    exact (mul_inv_eq_iff_eq_mul.1 h4).symm
  have i1 : ∀ y, (1, y) ∈ H → y = 1 := fun y h => by
    have h1 : y ∈ q'.ker := by simpa using h.1
    have h2 := H.mul_mem (hk (i.symm ⟨y, h1⟩)) (H.inv_mem h)
    rw [i.apply_symm_apply, Prod.inv_mk, Prod.mk_mul_mk, mul_inv_cancel, inv_one, mul_one] at h2
    have h3 : i.symm ⟨y, h1⟩ = 1 := Subtype.ext (i2 _ h2)
    exact congrArg Subtype.val (i.symm.injective (h3.trans (map_one _).symm))
  let e1 : H ≃ₜ* E := compactGroupEquivOfBijective ((MonoidHom.fst E E').comp H.subtype) (continuous_fst.comp continuous_subtype_val)
    ⟨(injective_iff_map_eq_one _).2 fun ⟨⟨a, b⟩, h⟩ e => by
      obtain rfl : a = 1 := e
      obtain rfl := i1 b h
      rfl, fun y => by
      obtain ⟨x, hx, h1, -⟩ := hG (q0 y)
      have k : y * x.1⁻¹ ∈ q.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, h1]; exact mul_inv_cancel _
      exact ⟨⟨_, H.mul_mem (hk ⟨_, k⟩) hx⟩, inv_mul_cancel_right _ _⟩⟩
  let e2 : H ≃ₜ* E' := compactGroupEquivOfBijective ((MonoidHom.snd E E').comp H.subtype) (continuous_snd.comp continuous_subtype_val)
    ⟨(injective_iff_map_eq_one _).2 fun ⟨⟨a, b⟩, h⟩ e => by
      obtain rfl : b = 1 := e
      obtain rfl := i2 a h
      rfl, fun y => by
      obtain ⟨x, hx, -, h1⟩ := hG (β.symm ⟨q' y, r' ▸ ⟨y, rfl⟩⟩)
      rw [β.apply_symm_apply] at h1
      have k : y * x.2⁻¹ ∈ q'.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, h1]; exact mul_inv_cancel _
      refine ⟨⟨_, H.mul_mem (hk (i.symm ⟨_, k⟩)) hx⟩, ?_⟩
      change (i (i.symm ⟨_, k⟩)).1 * x.2 = y
      rw [i.apply_symm_apply]; exact inv_mul_cancel_right _ _⟩
  have key : ∀ x : H, (e1.symm.trans e2) x.1.1 = x.1.2 := fun x => congrArg e2 (e1.symm_apply_apply x)
  refine ⟨e1.symm.trans e2, fun u => key ⟨_, hk u⟩, fun y g h => ?_⟩
  obtain ⟨x, rfl⟩ := e1.surjective y
  rw [← show q0 x.1.1 = g from Subtype.ext h, ← x.2.1, ← key]
  rfl

end ProPGrothendieck.ForallProSigmaSurfaceQuotients
