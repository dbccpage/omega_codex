import Gln.ArtinConjecture.GaloisFields.LFunctions.Residues.RegularPart
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourResidueLimit
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

def IntegrandTimesSimpleZero (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (Φ : List (KindPoint B) → ℂ) {m : ℕ} (π : Fin m → B.Form) (S : Finset (Fin m))
    {mt : Fin m → Option (Fin m)} (bb a : Fr mt) (t : OtherUnmatchedIndex bb → ℝ) (s : ℂ) : ℂ :=
  PP ((Finset.univ.filter fun j => mt j = none).erase bb.1)
      (fun j k => pfG W 0 (Kx W c i π mt j, P W i S bb t j) (Kx W c i π mt k, P W i S bb t k)) *
    (∏ j ∈ ((Finset.univ.filter fun j => mt j = none).erase bb.1).erase a.1,
      pfG W 0 (Kx W c i π mt j, P W i S bb t j) (.inl (π bb.1), s)) *
    PairRegularPart W (π a.1) (π bb.1) (P W i S bb t a.1) s *
    ((∏ j ∈ (Finset.univ.filter fun j => mt j = none).erase bb.1, wt W c i (Kx W c i π mt j, P W i S bb t j)) *
      wt W c i (.inl (π bb.1), s)) *
    Φ ((((Finset.univ : Finset (Fr mt)).sort).map fun a => (Kx W c i π mt a.1, Y W i S bb t s a.1)))

section
variable {M : Set B.Form} {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)} {mt : Fin m → Option (Fin m)}
  {bb a : Fr mt}
variable (h : Hy W c i M π S mt bb a)
include h

theorem val_ne_of_simplePole_indices : a.1 ≠ bb.1 := fun e => (hzc h).1 (by rw [e])

theorem a_mem : a.1 ∈ (Finset.univ.filter fun j => mt j = none).erase bb.1 :=
  Finset.mem_erase.2 ⟨val_ne_of_simplePole_indices h, by simp [a.2]⟩

theorem mem_filter_unmatched : bb.1 ∈ Finset.univ.filter fun j => mt j = none := by simp [bb.2]

theorem rank_le_and_abs_re_le_of_mem_unmatched (t : OtherUnmatchedIndex bb → ℝ) (j : Fin m) (hj : mt j = none) (u : Ptc B)
    (hu : u ∈ kindPointMembers (Kx W c i π mt j, P W i S bb t j)) : B.rank u.1 ≤ c.R ∧ |u.2.re| ≤ c.ϑ / 2 := by
  obtain ⟨hp, ⟨r1, r2⟩, -⟩ := mem_facts h t j hj u hu
  have hι := ι_pos h.E
  have := h.E.small; have := theta_pos' c
  exact ⟨hp.1, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem xs_ext_eq_P_of_ne (t : OtherUnmatchedIndex bb → ℝ) (x : Fr mt) (hx : x ≠ bb) : xs W i S mt (ext bb t) x = P W i S bb t x.1 := by
  have hx' : x.1 ≠ bb.1 := fun e => hx (Subtype.ext e)
  simp [xs, P, ArtinGalois.ContourResidueClaims.ext, τ, hx, hx', x.2]

theorem update_point_apply_eq (t : OtherUnmatchedIndex bb → ℝ) (s : ℂ) (x : Fr mt) :
    Function.update (xs W i S mt (ext bb t)) bb s x = Y W i S bb t s x.1 := by
  by_cases hx : x = bb
  · subst hx; simp [Y]
  · have hx' : x.1 ≠ bb.1 := fun e => hx (Subtype.ext e)
    rw [Function.update_of_ne hx, xs_ext_eq_P_of_ne h t x hx]
    simp [Y, hx']

theorem integrand_eq_integrandTimesSimpleZero_mul_inv {Φ : List (Ptc B) → ℂ} (t : OtherUnmatchedIndex bb → ℝ) (s : ℂ) (hs : |s.re| ≤ c.ϑ / 2) :
    gs W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb t s =
      IntegrandTimesSimpleZero W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb a t s *
        (W.DD (π a.1) (π bb.1) (0 + P W i S bb t a.1 - s))⁻¹ := by
  unfold gs
  rw [Ig_eq_prod_weight_mul _ π mt _ (Y W i S bb t s) (update_point_apply_eq h t s)]
  have hsym : ∀ j ∈ Finset.univ.filter (fun j => mt j = none),
      pfG W 0 (Kx W c i π mt j, Y W i S bb t s j) (Kx W c i π mt bb.1, Y W i S bb t s bb.1) =
        pfG W 0 (Kx W c i π mt bb.1, Y W i S bb t s bb.1) (Kx W c i π mt j, Y W i S bb t s j) := by
    intro j hj
    have hb : ∀ u ∈ kindPointMembers (Kx W c i π mt bb.1, Y W i S bb t s bb.1), B.rank u.1 ≤ c.R ∧ |u.2.re| ≤ c.ϑ / 2 := by
      intro u hu
      rw [Kx_bb_eq_inl h] at hu
      simp [kindPointMembers, Y] at hu
      subst hu
      exact ⟨(h.pool _).1, hs⟩
    by_cases hjb : j = bb.1
    · subst hjb; rfl
    · refine groupPairFactor_zero_symm h.ax.a4 h.hS ?_ hb
      simp only [Y, if_neg hjb]
      exact rank_le_and_abs_re_le_of_mem_unmatched h t j (Finset.mem_filter.1 hj).2
  rw [PP_eq_PP_erase_mul_prod _ _ bb.1 (mem_filter_unmatched h) hsym]
  have hPP : PP ((Finset.univ.filter fun j => mt j = none).erase bb.1)
      (fun j k => pfG W 0 (Kx W c i π mt j, Y W i S bb t s j) (Kx W c i π mt k, Y W i S bb t s k)) =
      PP ((Finset.univ.filter fun j => mt j = none).erase bb.1)
      (fun j k => pfG W 0 (Kx W c i π mt j, P W i S bb t j) (Kx W c i π mt k, P W i S bb t k)) := by
    refine pairProduct_congr₂ _ _ _ fun j hj k hk => ?_
    simp [Y, Finset.ne_of_mem_erase hj, Finset.ne_of_mem_erase hk]
  rw [hPP, ← Finset.mul_prod_erase _ _ (a_mem h)]
  have hrest : ∀ j ∈ ((Finset.univ.filter fun j => mt j = none).erase bb.1).erase a.1,
      pfG W 0 (Kx W c i π mt j, Y W i S bb t s j) (Kx W c i π mt bb.1, Y W i S bb t s bb.1) =
        pfG W 0 (Kx W c i π mt j, P W i S bb t j) (.inl (π bb.1), s) := by
    intro j hj
    have hj' := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
    simp [Y, hj', Kx_bb_eq_inl h]
  rw [Finset.prod_congr rfl hrest]
  have hab : pfG W 0 (Kx W c i π mt a.1, Y W i S bb t s a.1) (Kx W c i π mt bb.1, Y W i S bb t s bb.1) =
      PairRegularPart W (π a.1) (π bb.1) (P W i S bb t a.1) s * (W.DD (π a.1) (π bb.1) (0 + P W i S bb t a.1 - s))⁻¹ := by
    have e1 : Y W i S bb t s a.1 = P W i S bb t a.1 := by simp [Y, val_ne_of_simplePole_indices h]
    have e2 : Y W i S bb t s bb.1 = s := by simp [Y]
    rw [Kx_a_eq_inl h, Kx_bb_eq_inl h, e1, e2]
    simp only [pfG, kindPointMembers, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    unfold TowerWithFamilies.pf PairRegularPart
    dsimp only
    have e3 : W.DL (π a.1) (π bb.1) (0 + P W i S bb t a.1 - s) = W.DD (π a.1) (π bb.1) (0 + P W i S bb t a.1 - s) := by
      rw [TowerWithFamilies.DL, if_neg (hzc h).1]
    rw [e3]
    ring
  rw [hab, ← Finset.prod_erase_mul _ _ (mem_filter_unmatched h)]
  have hw : ∏ j ∈ (Finset.univ.filter fun j => mt j = none).erase bb.1, wt W c i (Kx W c i π mt j, Y W i S bb t s j) =
      ∏ j ∈ (Finset.univ.filter fun j => mt j = none).erase bb.1, wt W c i (Kx W c i π mt j, P W i S bb t j) :=
    Finset.prod_congr rfl fun j hj => by simp [Y, Finset.ne_of_mem_erase hj]
  rw [hw, Kx_bb_eq_inl h, show Y W i S bb t s bb.1 = s by simp [Y]]
  unfold IntegrandTimesSimpleZero
  ring

end
end ArtinGaloisProofs.ContourResidueLimit
