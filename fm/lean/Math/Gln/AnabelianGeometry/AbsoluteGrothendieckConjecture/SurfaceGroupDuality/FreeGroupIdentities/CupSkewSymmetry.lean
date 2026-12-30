import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.FreeGroupIdentities.CupLinearity

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.FreeGroupIdentities
open AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem Matrix
noncomputable section
variable {R : Type} [CommRing R] {g n : ℕ}

theorem boundary_dotProduct_relatorVector_eq_zero (u : Gen g n → Rˣ) (hu : surfaceRelator₄ u = 1) : bd u ⬝ᵥ rho u = 0 := by
  rw [← fox_eq_dotProduct_rho]
  have hm := surfaceRelator_mem_subgroup (MonoidHom.eqLocus heisenbergProjA (heisenbergCoboundaryA.comp heisenbergUnitHom))
    (fun s => (⟨u s, bd u s, (0 : Gen g n → R) s, 0⟩ : TwistedHeisenbergMatrix R)) (fun j => mem_eqLocus_iff_apply_eq.2 rfl)
  have h := congrArg TwistedHeisenbergMatrix.a (mem_eqLocus_iff_apply_eq.1 hm)
  have h2 : foxRelatorValue u (bd u) = ((ev u (bd u) 0).u : R) - 1 := h
  rw [h2, ev_u_eq_surfaceRelator, hu, Units.val_one, sub_self]

theorem cup_cb_eq_fox (u : Gen g n → Rˣ) (a : Gen g n → R) : cup u a (cb u) = foxRelatorValue u a := by
  have hF : ∀ x y : TwistedHeisenbergMatrix R, x ∈ MonoidHom.eqLocus heisenbergProjB (heisenbergCoboundaryB.comp heisenbergUnitHom) →
      y ∈ MonoidHom.eqLocus heisenbergProjB (heisenbergCoboundaryB.comp heisenbergUnitHom) →
      (x * y).z + (x * y).a = (x.z + x.a) + (y.z + y.a) := by
    rintro ⟨ux, ax, bx, zx⟩ ⟨uy, ay, b2, zy⟩ hx -
    have hb : bx = ((ux⁻¹ : Rˣ) : R) - 1 := congrArg TwistedHeisenbergMatrix.b (mem_eqLocus_iff_apply_eq.1 hx)
    subst hb
    simp only [TwistedHeisenbergMatrix.mul_def]
    linear_combination ay * (Units.inv_mul ux)
  have hz := additive_surfaceRelator_eq_sum_cusps (MonoidHom.eqLocus heisenbergProjB (heisenbergCoboundaryB.comp heisenbergUnitHom)) (fun A : TwistedHeisenbergMatrix R => A.z + A.a) hF
    (fun s => (⟨u s, a s, bd u⁻¹ s, 0⟩ : TwistedHeisenbergMatrix R)) (fun j => mem_eqLocus_iff_apply_eq.2 rfl)
  have hz2 : (ev u a (bd u⁻¹)).z + (ev u a (bd u⁻¹)).a = ∑ c : Fin n, (0 + a (gx c)) := hz
  rw [ev_a_eq_fox] at hz2
  unfold cup
  rw [underlyingCochain_coboundary]
  simp only [cb, Sum.elim_inr, one_mul]
  simp only [zero_add] at hz2
  linear_combination -hz2

theorem cup_bd (u : Gen g n → Rˣ) (hu : surfaceRelator₄ u = 1) (w : Gen g n → R) :
    cup u (bd u) w = -foxRelatorValue u⁻¹ (UnderlyingCochain u w) := by
  have hF : ∀ x y : TwistedHeisenbergMatrix R, x ∈ MonoidHom.eqLocus heisenbergProjA (heisenbergCoboundaryA.comp heisenbergUnitHom) →
      y ∈ MonoidHom.eqLocus heisenbergProjA (heisenbergCoboundaryA.comp heisenbergUnitHom) →
      (x * y).z - (x * y).b * ((x * y).u : R) = (x.z - x.b * (x.u : R)) + (y.z - y.b * (y.u : R)) := by
    rintro ⟨ux, ax, bx, zx⟩ ⟨uy, ay, b2, zy⟩ - hy
    have ha : ay = (uy : R) - 1 := congrArg TwistedHeisenbergMatrix.a (mem_eqLocus_iff_apply_eq.1 hy)
    subst ha
    simp only [TwistedHeisenbergMatrix.mul_def, Units.val_mul]
    linear_combination (-(b2 * uy)) * (Units.inv_mul ux)
  have hz := additive_surfaceRelator_eq_sum_cusps (MonoidHom.eqLocus heisenbergProjA (heisenbergCoboundaryA.comp heisenbergUnitHom))
    (fun A : TwistedHeisenbergMatrix R => A.z - A.b * (A.u : R)) hF
    (fun s => (⟨u s, bd u s, UnderlyingCochain u w s, 0⟩ : TwistedHeisenbergMatrix R)) (fun j => mem_eqLocus_iff_apply_eq.2 rfl)
  have hz2 : (ev u (bd u) (UnderlyingCochain u w)).z - (ev u (bd u) (UnderlyingCochain u w)).b * ((ev u (bd u) (UnderlyingCochain u w)).u : R) =
      ∑ c : Fin n, (0 - UnderlyingCochain u w (gx c) * (u (gx c) : R)) := hz
  rw [ev_b_eq_fox_inv, ev_u_eq_surfaceRelator, hu, Units.val_one, mul_one] at hz2
  have key : ∑ c : Fin n, w (gx c) * bd u (gx c) =
      ∑ c : Fin n, (0 - UnderlyingCochain u w (gx c) * (u (gx c) : R)) :=
    Finset.sum_congr rfl fun c _ => by
      simp only [bd, UnderlyingCochain, jd, Sum.elim_inr]
      linear_combination (w (gx c)) * (Units.inv_mul (u (gx c)))
  unfold cup
  linear_combination key - hz2

def heisenbergSwappedPairs : Subgroup (TwistedHeisenbergMatrix R × TwistedHeisenbergMatrix R) :=
  MonoidHom.eqLocus (heisenbergProjA.comp (MonoidHom.snd _ _)) (heisenbergInvUnitBToA.comp (MonoidHom.fst _ _)) ⊓
    MonoidHom.eqLocus (heisenbergProjB.comp (MonoidHom.snd _ _)) (heisenbergInvUnitAToB.comp (MonoidHom.fst _ _))

theorem skew_ev (u : Gen g n → Rˣ) (a b : Gen g n → R) :
    (ev u a b).z + (ev u⁻¹ b a).z - foxRelatorValue u a * foxRelatorValue u⁻¹ b =
      ∑ c : Fin n, (0 + 0 - a (gx c) * b (gx c)) := by
  have hF : ∀ x y : TwistedHeisenbergMatrix R × TwistedHeisenbergMatrix R, x ∈ heisenbergSwappedPairs → y ∈ heisenbergSwappedPairs →
      (x * y).1.z + (x * y).2.z - (x * y).1.a * (x * y).1.b =
        (x.1.z + x.2.z - x.1.a * x.1.b) + (y.1.z + y.2.z - y.1.a * y.1.b) := by
    rintro ⟨⟨u1, a1, b1, z1⟩, ⟨v1, c1, d1, w1⟩⟩ ⟨⟨u2, a2, b2, z2⟩, ⟨v2, c2, d2, w2⟩⟩ hx hy
    have hv : v1 = u1⁻¹ := congrArg TwistedHeisenbergMatrix.u (mem_eqLocus_iff_apply_eq.1 (Subgroup.mem_inf.1 hx).1)
    have hc : c1 = b1 := congrArg TwistedHeisenbergMatrix.a (mem_eqLocus_iff_apply_eq.1 (Subgroup.mem_inf.1 hx).1)
    have hd : d1 = a1 := congrArg TwistedHeisenbergMatrix.b (mem_eqLocus_iff_apply_eq.1 (Subgroup.mem_inf.1 hx).2)
    have hc2 : c2 = b2 := congrArg TwistedHeisenbergMatrix.a (mem_eqLocus_iff_apply_eq.1 (Subgroup.mem_inf.1 hy).1)
    have hd2 : d2 = a2 := congrArg TwistedHeisenbergMatrix.b (mem_eqLocus_iff_apply_eq.1 (Subgroup.mem_inf.1 hy).2)
    subst hv hc hd hc2 hd2
    simp only [Prod.mk_mul_mk, TwistedHeisenbergMatrix.mul_def]
    linear_combination (-(d2 * c2)) * (Units.mul_inv u1)
  have hz := additive_surfaceRelator_eq_sum_cusps heisenbergSwappedPairs (fun x : TwistedHeisenbergMatrix R × TwistedHeisenbergMatrix R => x.1.z + x.2.z - x.1.a * x.1.b) hF
    (fun s => ((⟨u s, a s, b s, 0⟩ : TwistedHeisenbergMatrix R), (⟨u⁻¹ s, b s, a s, 0⟩ : TwistedHeisenbergMatrix R)))
    (fun j => Subgroup.mem_inf.2 ⟨mem_eqLocus_iff_apply_eq.2 rfl, mem_eqLocus_iff_apply_eq.2 rfl⟩)
  simp only [surfaceRelator_fst, surfaceRelator_snd] at hz
  have hz2 : (ev u a b).z + (ev u⁻¹ b a).z - (ev u a b).a * (ev u a b).b =
      ∑ c : Fin n, (0 + 0 - a (gx c) * b (gx c)) := hz
  rw [ev_a_eq_fox, ev_b_eq_fox_inv] at hz2
  exact hz2

theorem freeGroupIdentity_cup_skew (u : Gen g n → Rˣ) (w w' : Gen g n → R) :
    cup u (UnderlyingCochain u⁻¹ w') w + cup u⁻¹ (UnderlyingCochain u w) w' = -(foxRelatorValue u (UnderlyingCochain u⁻¹ w') * foxRelatorValue u⁻¹ (UnderlyingCochain u w)) := by
  have hz := skew_ev u (UnderlyingCochain u⁻¹ w') (UnderlyingCochain u w)
  have key : ∑ c : Fin n, w (gx c) * UnderlyingCochain u⁻¹ w' (gx c) + ∑ c : Fin n, w' (gx c) * UnderlyingCochain u w (gx c) =
      ∑ c : Fin n, (0 + 0 - UnderlyingCochain u⁻¹ w' (gx c) * UnderlyingCochain u w (gx c)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [UnderlyingCochain, jd, Sum.elim_inr, Pi.inv_apply, inv_inv]
    linear_combination (w (gx c) * w' (gx c)) * (Units.mul_inv (u (gx c)))
  unfold cup
  linear_combination key - hz

theorem cup_zero (u : Gen g n → Rˣ) (a w : Gen g n → R) (h : UnderlyingCochain u w = 0) :
    cup u a w = ∑ c : Fin n, w (gx c) * a (gx c) := by
  have hm := surfaceRelator_mem_subgroup heisenbergBZZeroSubgroup (fun s => (⟨u s, a s, (0 : Gen g n → R) s, 0⟩ : TwistedHeisenbergMatrix R))
    (fun j => mem_subgroupOfPredicate_iff.2 ⟨rfl, rfl⟩)
  have hz : (ev u a 0).z = 0 := (mem_subgroupOfPredicate_iff.1 hm).2
  unfold cup
  rw [h, hz, sub_zero]

end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.FreeGroupIdentities
