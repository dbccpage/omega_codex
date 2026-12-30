import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.SpotTriples.TorsionVanishing
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.SpotTriples.WildPrimeExists
import Gln.ArtinConjecture.AllFields.GaloisPoints.ArrowsWithCharts
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Matrix ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal

noncomputable section
namespace ArtinAllFieldsProofs.TripleLevelChange
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {R : Type} [CommRing R] (j : Fin n)

def aft (x : Mat n R) : R := ∏ i : Fin (n + 1) with j.1 + 1 < i.1, x i i

theorem uconj_facts {up : Bool} {k : Mat n R} (hk : IsUni up k) (g : El n R) :
    (unipotentConj 0 k g).e j = g.e j + aft j g.y * ((g.y j.succ j.castSucc - k j.succ j.castSucc * g.y j.castSucc j.castSucc) * k j.castSucc j.succ
      - k j.succ j.castSucc * g.y j.castSucc j.succ) ∧
    minor 0 j (unipotentConj 0 k g).y = minor 0 j g.y ∧
    (unipotentConj 0 k g).y j.succ j.succ = g.y j.succ j.succ ∧
    (up = true → k j.succ j.castSucc = 0) ∧ (up = false → k j.castSucc j.succ = 0) := by
  obtain ⟨⟨hU, hU1⟩, h1, -⟩ := IsUni.uinv (0 : Fin n → R) hk
  have e1 : (1 : El n R).y = 1 := rfl
  have hy := congrArg (fun x => x.y j.succ j.castSucc) h1
  simp only [groupMul_y_eq_algebraMul, e1, omul_zero_of_adjacent _ _ (show j.succ.1 + 1 = j.castSucc.1 ∨ j.castSucc.1 + 1 = j.succ.1 from .inr (by simp)),
    hk.2, hU1, one_mul, mul_one, Matrix.one_apply_ne (Fin.castSucc_lt_succ (i := j)).ne'] at hy
  have hUli : uinv 0 k j.succ j.castSucc = -k j.succ j.castSucc := eq_neg_of_add_eq_zero_right hy
  refine ⟨?_, ?_, ?_, fun h => ?_, fun h => ?_⟩
  · simp only [unipotentConj, groupLaw₂, defect_zero, omul_zero_diag₃, omul_zero_of_adjacent _ _ (show j.succ.1 + 1 = j.castSucc.1 ∨ j.castSucc.1 + 1 = j.succ.1 from .inr (by simp)),
      minor_zero, hk.2, hU1, Finset.prod_const_one, one_mul, mul_one, Pi.zero_apply, mul_zero, zero_mul, add_zero, sub_zero, hUli, aft]
    ring
  · simp [unipotentConj, minor_zero, omul_zero_diag₃, hk.2, hU1]
  · simp [unipotentConj, omul_zero_diag₃, hk.2, hU1]
  · exact hk.1 _ _ (by subst h; simp [Out])
  · exact hk.1 _ _ (by subst h; simp [Out])

section Point
variable {b : Frame F} {S : F.Lev} {z : Point (Y n b S)} (h0 : I0 n b S ≤ z.ker)
include h0

theorem z_mul (g h : F.G) : z.pt.x (g * h) = groupLaw₂ 0 (z.pt.x g) (z.pt.x h) := by
  have := congrArg (El.map z.f) ((isLocPt_universalPoint n b S).mul g h)
  rw [map_groupMul] at this
  rw [← z_t h0]
  exact this

theorem z_one : z.pt.x 1 = 1 := by
  have := congrArg (El.map z.f) (isLocPt_universalPoint n b S).one
  simpa [Point.pt] using this

theorem χ_mul (i : Fin (n + 1)) (g h : F.G) : z.pt.χ i (g * h) = z.pt.χ i g * z.pt.χ i h := by
  simp [GPt.χ, z_mul h0, omul_zero_diag₃]

theorem χ_inv (i : Fin (n + 1)) (g : F.G) : z.pt.χ i g * z.pt.χ i g⁻¹ = 1 := by
  rw [← χ_mul h0, mul_inv_cancel]; simp [GPt.χ, z_one h0]

theorem minor_inv (g : F.G) : minor 0 j (z.pt.x g).y * minor 0 j (z.pt.x g⁻¹).y = 1 := by
  rw [minor_zero, minor_zero, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => χ_inv h0 i g

theorem z_uni (v : F.Prime) : IsUni (!up v) (z.pt.k v) := by
  obtain ⟨h1, h2⟩ := (isLocPt_universalPoint n b S).uni v
  refine ⟨fun i k o => ?_, fun i => ?_⟩
  · show z.f _ = 0
    rw [h1 i k o, map_zero]
  · show z.f _ = 1
    rw [h2 i, map_one]

def E0 (z : Point (Y n b S)) (g : F.G) : z.k := (z.pt.x g).e j * minor 0 j (z.pt.x g⁻¹).y

theorem E0_mul (g h : F.G) : E0 j z (g * h) = E0 j z g + E0 j z h +
    ((z.pt.x g).y j.succ j.castSucc * z.pt.χ j.succ g⁻¹) * z.pt.entry j.castSucc j.succ h := by
  have hm : ∀ a c : F.G, minor 0 j (z.pt.x (a * c)).y = minor 0 j (z.pt.x a).y * minor 0 j (z.pt.x c).y := fun a c => by
    simp [minor_zero, z_mul h0, omul_zero_diag₃, Finset.prod_mul_distrib]
  have hg := minor_inv j h0 g
  have hh := minor_inv j h0 h
  have he : (z.pt.x (g * h)).e j = (z.pt.x g).y j.succ j.castSucc * (z.pt.x h).y j.castSucc j.succ *
      (∏ i : Fin (n + 1) with j.1 + 1 < i.1, (z.pt.x g).y i i * (z.pt.x h).y i i) +
      minor 0 j (z.pt.x g).y * (z.pt.x h).e j + (z.pt.x g).e j * minor 0 j (z.pt.x h).y := by
    simp [z_mul h0, groupLaw₂, defect_zero]
  have ht : ∀ a : F.G, aft j (z.pt.x a).y * aft j (z.pt.x a⁻¹).y = 1 := fun a => by
    rw [aft, aft, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => χ_inv h0 i a
  have ma : ∀ a : F.G, minor 0 j (z.pt.x a).y = z.pt.χ j.succ a * aft j (z.pt.x a).y := fun a => minor_eq j _
  rw [E0, E0, E0, _root_.mul_inv_rev, hm, he, Finset.prod_mul_distrib, GPt.entry]
  simp only [ma, GPt.χ] at hg hh ⊢
  have tg := ht g
  have th := ht h
  simp only [aft] at tg th hg hh ⊢
  linear_combination ((z.pt.x h).e j * ((z.pt.x h⁻¹).y j.succ j.succ * ∏ i : Fin (n + 1) with j.1 + 1 < i.1, (z.pt.x h⁻¹).y i i)) * hg +
    ((z.pt.x g).e j * ((z.pt.x g⁻¹).y j.succ j.succ * ∏ i : Fin (n + 1) with j.1 + 1 < i.1, (z.pt.x g⁻¹).y i i)) * hh +
    ((z.pt.x g).y j.succ j.castSucc * (z.pt.x g⁻¹).y j.succ j.succ * (z.pt.x h).y j.castSucc j.succ * (z.pt.x h⁻¹).y j.succ j.succ) *
      (tg * ((∏ i : Fin (n + 1) with j.1 + 1 < i.1, (z.pt.x h).y i i) * ∏ i : Fin (n + 1) with j.1 + 1 < i.1, (z.pt.x h⁻¹).y i i) + th)

theorem entry_inv (g : F.G) : -z.pt.entry j.succ j.castSucc g⁻¹ = (z.pt.x g).y j.succ j.castSucc * z.pt.χ j.succ g⁻¹ := by
  have c := congrArg (fun x => x.y j.succ j.castSucc) (z_mul h0 g⁻¹ g)
  simp only [inv_mul_cancel, z_one h0, El.one_y, groupMul_y_eq_algebraMul,
    omul_zero_of_adjacent _ _ (show j.succ.1 + 1 = j.castSucc.1 ∨ j.castSucc.1 + 1 = j.succ.1 from .inr (by simp)),
    Matrix.one_apply_ne (Fin.castSucc_lt_succ (i := j)).ne'] at c
  have a := χ_inv h0 j.castSucc g
  simp only [GPt.entry, inv_inv, GPt.χ] at a ⊢
  linear_combination c - 0 * a

theorem theta_eq (v : F.Prime) (g : F.G) :
    (z.pt.loc v g).e j / minor 0 j (z.pt.loc v g).y = E0 j z g -
      if up v then z.pt.k v j.succ j.castSucc * z.pt.entry j.castSucc j.succ g
      else -z.pt.entry j.succ j.castSucc g⁻¹ * -z.pt.k v j.castSucc j.succ := by
  obtain ⟨he, hm, -, hu, hd⟩ := uconj_facts j (z_uni h0 v) (z.pt.x g)
  have hi : (minor 0 j (z.pt.x g).y)⁻¹ = minor 0 j (z.pt.x g⁻¹).y := inv_eq_of_mul_eq_one_right (minor_inv j h0 g)
  have ha : aft j (z.pt.x g).y * minor 0 j (z.pt.x g⁻¹).y = z.pt.χ j.succ g⁻¹ := by
    rw [minor_eq j (z.pt.x g⁻¹).y, aft, mul_left_comm, ← Finset.prod_mul_distrib, show (∏ i : Fin (n + 1) with j.1 + 1 < i.1, (z.pt.x g).y i i * (z.pt.x g⁻¹).y i i) = 1 from Finset.prod_eq_one fun i _ => χ_inv h0 i g, mul_one]
    rfl
  rw [GPt.loc, z_t h0, he, hm, div_eq_mul_inv, hi, entry_inv j h0, E0, GPt.entry]
  cases hv : up v <;> simp only [hv, Bool.not_true, Bool.not_false, forall_const, reduceCtorEq, false_imp_iff, IsEmpty.forall_iff] at hu hd
  · rw [hu]
    simp only [Bool.false_eq_true, ↓reduceIte]
    linear_combination ((z.pt.x g).y j.succ j.castSucc * z.pt.k v j.castSucc j.succ) * ha
  · rw [hd]
    simp only [↓reduceIte]
    linear_combination -(z.pt.k v j.succ j.castSucc * (z.pt.x g).y j.castSucc j.succ) * ha

end Point
end ArtinAllFieldsProofs.TripleLevelChange
