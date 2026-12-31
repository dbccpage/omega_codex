import Gln.ArtinConjecture.AllFields.GaloisPoints.FreePoints
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.AllFields.GaloisPoints.InitialPointDefs
noncomputable section
namespace ArtinAllFields.Gal.TripleProducts
open ArtinSoluble IsLocalRing

structure Heis (G k : Type) [Group G] [Field k] where
  ℓ : G →* k
  (B C e : G → k)
  B_mul : ∀ g h, B (g * h) = B g + ℓ g * B h
  C_mul : ∀ g h, C (g * h) = C g * ℓ h + C h
  e_mul : ∀ g h, e (g * h) = e g + e h + C g * B h

namespace Heis
variable {G k : Type} [Group G] [Field k] (H : Heis G k) {g h u u' : G}

def θ (g : G) : k := H.e g - H.C g * H.B g / (H.ℓ g - 1)

theorem ne (g : G) : H.ℓ g ≠ 0 := ((Group.isUnit g).map H.ℓ).ne_zero
theorem B_inv (g : G) : H.B g⁻¹ = -H.B g / H.ℓ g := by
  have := H.B_mul g g⁻¹
  rw [mul_inv_cancel, show H.B 1 = 0 by simpa using H.B_mul 1 1] at this
  rw [eq_div_iff (H.ne g)]; linear_combination -this
theorem C_inv (g : G) : H.C g⁻¹ = -H.C g / H.ℓ g := by
  have := H.C_mul g⁻¹ g
  rw [inv_mul_cancel, show H.C 1 = 0 by simpa using H.C_mul 1 1] at this
  rw [eq_div_iff (H.ne g)]; linear_combination -this
theorem e_inv (g : G) : H.e g⁻¹ = H.C g * H.B g / H.ℓ g - H.e g := by
  have := H.e_mul g g⁻¹
  rw [mul_inv_cancel, show H.e 1 = 0 by simpa [show H.B 1 = 0 by simpa using H.B_mul 1 1] using H.e_mul 1 1, B_inv] at this
  linear_combination -this

theorem ℓ_conj (g h : G) : H.ℓ (g * h * g⁻¹) = H.ℓ h := by rw [map_mul, mul_comm, ← map_mul, inv_mul_cancel_left]

theorem θ_conj (g : G) (n : H.ℓ h ≠ 1) : H.θ (g * h * g⁻¹) = H.θ h := by
  have := H.ne g
  have := sub_ne_zero.2 n
  simp only [θ, ℓ_conj]
  simp only [B_mul, C_mul, e_mul, B_inv, C_inv, e_inv, map_mul, map_inv]
  field_simp; ring

theorem B_comm (c : g * h = h * g) (n : H.ℓ h ≠ 1) : H.B g = (H.ℓ g - 1) * H.B h / (H.ℓ h - 1) := by
  have := congrArg H.B c
  rw [B_mul, B_mul] at this
  rw [eq_div_iff (sub_ne_zero.2 n)]; linear_combination -this

theorem ℓ_comm (m : u ∈ commutator G) : H.ℓ u = 1 :=
  congrArg Units.val (Abelianization.commutator_subset_ker H.ℓ.toHomUnits m)

theorem θ_mul (g : G) (a : H.ℓ h = 1) (b : H.B h = 0) (c : H.C h = 0) : H.θ (g * h) = H.θ g + H.e h := by
  simp [θ, B_mul, C_mul, e_mul, a, b, c]; ring

theorem θ_comm (g : G) (m : u ∈ commutator G) (m' : u' ∈ commutator G) :
    H.θ (g * (u * u' * u⁻¹ * u'⁻¹)) = H.θ g + H.e (u * u' * u⁻¹ * u'⁻¹) := by
  apply θ_mul <;> simp [B_mul, C_mul, B_inv, C_inv, H.ℓ_comm m, H.ℓ_comm m']

theorem exists_e {γ} (hγ : H.ℓ γ ^ 2 ≠ 1) (ind : ∀ a b c, (∀ g, a * (H.ℓ g - 1) + b * H.B g + c * H.C g = 0) → b = 0 ∧ c = 0) :
    ∃ u ∈ commutator G, ∃ u' ∈ commutator G, H.e (u * u' * u⁻¹ * u'⁻¹) ≠ 0 := by
  have n : H.ℓ γ - 1 ≠ 0 := sub_ne_zero.2 fun e => hγ (by rw [e, one_pow])
  have := H.ne γ
  have m (g : G) : γ * g * γ⁻¹ * g⁻¹ ∈ commutator G := Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have sw (g : G) : γ * g * γ⁻¹ * g⁻¹ * (g * γ) = γ * g := by group
  obtain ⟨a, ma, ha⟩ : ∃ u ∈ commutator G, H.B u ≠ 0 := by
    by_contra! z
    refine n (ind (-H.B γ) _ 0 fun g => ?_).1
    have := congrArg H.B (sw g)
    rw [B_mul, z _ (m g), H.ℓ_comm (m g), B_mul, B_mul] at this
    linear_combination -this
  obtain ⟨b, mb, hb⟩ : ∃ u ∈ commutator G, H.C u ≠ 0 := by
    by_contra! z
    refine n (ind (-H.C γ) 0 _ fun g => ?_).2
    have := congrArg H.C (sw g)
    rw [C_mul, z _ (m g), C_mul, C_mul] at this
    linear_combination this
  obtain ⟨u, mu, hB, hC⟩ : ∃ u ∈ commutator G, H.B u ≠ 0 ∧ H.C u ≠ 0 := by
    by_contra! z
    have := z _ (mul_mem ma mb)
    simp [B_mul, C_mul, z a ma ha, not_not.1 (mt (z b mb) hb), ha, hb] at this
  refine ⟨u, mu, γ * u * γ⁻¹, Subgroup.Normal.conj_mem inferInstance u mu γ,
    ne_of_eq_of_ne ?_ (div_ne_zero (mul_ne_zero (mul_ne_zero hB hC) (sub_ne_zero.2 hγ)) this)⟩
  simp only [B_mul, C_mul, e_mul, B_inv, C_inv, e_inv, map_mul, map_inv, H.ℓ_comm mu]
  field_simp; ring
end Heis

variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev} {z : Point (Y n b S)}

theorem triangularAlgebraMul_zero_adjacent {R : Type} [CommRing R] (x y : Mat n R) {i l : Fin (n + 1)} (h : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) :
    triangularAlgebraMul 0 x y i l = x i i * y i l + x i l * y l l := by
  rw [orderMul_apply, Fintype.sum_eq_add i l (by omega) fun m _ => by rw [cst_zero, if_neg (by omega)]; simp]
  simp

theorem minor_succ {R : Type} [CommRing R] (j : Fin n) (y : Mat n R) :
    minor 0 j y = y j.succ j.succ * ∏ i : Fin (n + 1) with j.1 + 1 < i.1, y i i := by
  rw [minor_zero, ← Finset.prod_insert (f := fun i => y i i) (by simp)]
  congr 1; ext i; simp [Fin.ext_iff]; omega

variable (h0 : I0 n b S ≤ z.ker) (j : Fin n)
include h0

theorem x_mul (g h : F.G) : z.pt.x (g * h) = groupLaw₂ 0 (z.pt.x g) (z.pt.x h) := by rw [z.isPt.mul, (I0_le_iff.1 h0).2]

theorem diag_inv (g : F.G) (i) : (z.pt.x g).y i i * z.pt.χ i g⁻¹ = 1 := by
  simpa [z.isPt.one, triangularAlgebraMul_zero_diag, GPt.χ] using congr($(x_mul h0 g g⁻¹).y i i).symm

theorem diag_ne (g : F.G) (i) : (z.pt.x g).y i i ≠ 0 := left_ne_zero_of_mul_eq_one (diag_inv h0 g i)

def heis : Heis F.G z.k where
  ℓ := ⟨⟨fun g => (z.pt.x g).y j.castSucc j.castSucc / (z.pt.x g).y j.succ j.succ, by simp [z.isPt.one]⟩,
    fun g h => by simp only [x_mul h0, groupMul_y_eq_algebraMul, triangularAlgebraMul_zero_diag, mul_div_mul_comm]⟩
  B g := (z.pt.x g).y j.castSucc j.succ / (z.pt.x g).y j.succ j.succ
  C g := (z.pt.x g).y j.succ j.castSucc / (z.pt.x g).y j.succ j.succ
  e g := (z.pt.x g).e j / minor 0 j (z.pt.x g).y
  B_mul g h := by
    have := diag_ne h0 g j.succ; have := diag_ne h0 h j.succ
    simp only [x_mul h0, groupMul_y_eq_algebraMul, triangularAlgebraMul_zero_diag, triangularAlgebraMul_zero_adjacent _ _ (i := j.castSucc) (l := j.succ) (.inl rfl), MonoidHom.coe_mk, OneHom.coe_mk]
    field_simp; ring
  C_mul g h := by
    have := diag_ne h0 g j.succ; have := diag_ne h0 h j.succ
    simp only [x_mul h0, groupMul_y_eq_algebraMul, triangularAlgebraMul_zero_diag, triangularAlgebraMul_zero_adjacent _ _ (l := j.castSucc) (i := j.succ) (.inr rfl), MonoidHom.coe_mk, OneHom.coe_mk]
    field_simp; ring
  e_mul g h := by
    have N (g) : ∏ i : Fin (n + 1) with j.1 + 1 < i.1, (z.pt.x g).y i i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => diag_ne h0 g i
    have := diag_ne h0 g j.succ; have := diag_ne h0 h j.succ; have := N g; have := N h
    simp only [x_mul h0, groupLaw₂, minor_succ, defect_zero, triangularAlgebraMul_zero_diag, Finset.prod_mul_distrib, Pi.zero_apply]
    field_simp; ring

theorem heis_ℓ (g) : (heis h0 j).ℓ g = (z.pt.x g).y j.castSucc j.castSucc / (z.pt.x g).y j.succ j.succ := rfl

theorem ratio_eq (g) : z.pt.ratio j.castSucc j.succ g = (heis h0 j).ℓ g := by
  rw [GPt.ratio, eq_inv_of_mul_eq_one_right (diag_inv h0 g _), ← div_eq_mul_inv]; rfl
theorem entry_eq (g) : z.pt.entry j.castSucc j.succ g = (heis h0 j).B g := by
  rw [GPt.entry, eq_inv_of_mul_eq_one_right (diag_inv h0 g _), ← div_eq_mul_inv]; rfl

theorem heis_one {g} (e : z.pt.x g = 1) : (heis h0 j).ℓ g = 1 ∧ (heis h0 j).B g = 0 ∧ (heis h0 j).C g = 0 ∧ (heis h0 j).e g = 0 := by
  simp [heis, e, Matrix.one_apply, Fin.ext_iff]

theorem exists_e (sp : z.pt.Spans) : ∃ u ∈ commutator F.G, ∃ u' ∈ commutator F.G, (heis h0 j).e (u * u' * u⁻¹ * u'⁻¹) ≠ 0 := by
  have ind (a b c) (e : ∀ g, a * ((heis h0 j).ℓ g - 1) + b * (heis h0 j).B g + c * (heis h0 j).C g = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
    have all (y : Mat n z.k) : a * (y j.castSucc j.castSucc - y j.succ j.succ) + b * y j.castSucc j.succ + c * y j.succ j.castSucc = 0 := by
      induction Eq.ge sp (Submodule.mem_top (x := y)) using Submodule.span_induction with
      | mem y m =>
        obtain ⟨g, -, rfl⟩ := m
        have := diag_ne h0 g j.succ
        have e := e g
        simp only [heis, MonoidHom.coe_mk, OneHom.coe_mk] at e
        field_simp at e; linear_combination e
      | zero => simp
      | add x y _ _ s t => simp only [Matrix.add_apply]; linear_combination s + t
      | smul r x _ s => simp only [Matrix.smul_apply, smul_eq_mul]; linear_combination r * s
    have ne : j.castSucc ≠ j.succ := Fin.castSucc_lt_succ.ne
    exact ⟨by simpa [ne] using all (.single j.castSucc j.castSucc 1), by simpa [ne, ne.symm] using all (.single j.castSucc j.succ 1),
      by simpa [ne, ne.symm] using all (.single j.succ j.castSucc 1)⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, (heis h0 j).ℓ γ ≠ 1 := by
    by_contra! e
    exact one_ne_zero (ind 1 0 0 (by simp [e])).1
  refine Heis.exists_e _ (γ := γ) (fun e => ?_) fun a b c e => (ind a b c e).2
  have e := (sq_eq_one_iff.1 e).resolve_left hγ
  rw [heis_ℓ, div_eq_iff (diag_ne h0 _ _), neg_one_mul, eq_neg_iff_add_eq_zero] at e
  have m (i) : ((upt n b S).x γ).y i i - 1 ∈ maximalIdeal _ := by
    simpa [GPt.coord, Frame.o] using (isLocPt_universalPoint n b S).mem (.y γ i i)
  have s : ((upt n b S).x γ).y j.castSucc j.castSucc + ((upt n b S).x γ).y j.succ j.succ ∈ maximalIdeal _ :=
    fun u => (u.map z.f).ne_zero ((map_add _ _ _).trans e)
  have two : ((2 : ℕ) : Y n b S) ∈ maximalIdeal _ := by convert sub_mem (sub_mem s (m j.castSucc)) (m j.succ) using 1; push_cast; ring
  obtain ⟨a, c, e⟩ := ((Nat.coprime_primes hp.out Nat.prime_two).2 F.odd).cast (R := Y n b S)
  exact (e ▸ add_mem ((maximalIdeal _).mul_mem_left a (isLocPt_universalPoint n b S).p_mem) (Ideal.mul_mem_left _ c two) : 1 ∈ maximalIdeal (Y n b S)) isUnit_one

end ArtinAllFields.Gal.TripleProducts
