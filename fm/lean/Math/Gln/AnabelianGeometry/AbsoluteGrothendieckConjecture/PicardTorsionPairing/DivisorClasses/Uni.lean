import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.DivisorClasses.MovingDivisors

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.CurvePicardCorrespondences
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {X : Cv k}

theorem wd_chD (hW : WeilReciprocity₃) {x : J X} {n : ℕ} {D D' E : Dv k X.F} {f f' g : X.F} (hD : Rep x D) (hD' : Rep x D')
    (hf : IsDiv X f (n • D)) (hf' : IsDiv X f' (n • D')) (hg : IsDiv X g (n • E)) (hd : DisjointSupports D E) (hd' : DisjointSupports D' E)
    (hE : deg E = 0) : ev f' E / ev g D' = ev f E / ev g D := by
  obtain ⟨h, hh⟩ := (divisorClass_eq_iff_isDiv_sub_of_rep hD' hD).1 rfl
  have hj : DisjointSupports (D' - D) E := fun V => by
    by_cases hV : E V = 0
    · exact Or.inr hV
    · left
      rw [Finsupp.sub_apply, (hd V).resolve_right hV, (hd' V).resolve_right hV, sub_zero]
  have uh : IsUnitOnSupport h E := un_of_isDiv_of_disjointSupports (n := 1) (by rwa [one_nsmul]) hj
  have uhn : IsUnitOnSupport (h ^ n) E := un_of_isDiv_of_disjointSupports (wd_isDiv_pow hh n) hj
  have h1 : IsDiv X (f * h ^ n) (n • D') := by
    have := isDiv_mul_add hf (wd_isDiv_pow hh n)
    rwa [← nsmul_add, add_sub_cancel] at this
  have e1 : ev f' E = ev f E * ev h E ^ n := by
    rw [wd_ev_same h1 hf' (un_of_isDiv_of_disjointSupports h1 hd') hE, ev_mul (un_of_isDiv_of_disjointSupports hf hd) uhn, ev_pow uh]
  have e2 : ev g (D' - D) = ev h E ^ n := by
    rw [← ev_nsmul]
    refine hW k X g h _ _ hg hh fun V => (hj V).symm.imp_left fun hV => ?_
    rw [Finsupp.smul_apply, hV, smul_zero]
  have e3 : ev g D' = ev g D * ev h E ^ n := by
    rw [← e2, ← ev_add (un_of_isDiv_of_disjointSupports hg (disjointSupports_symm hd)) (un_of_isDiv_of_disjointSupports hg (disjointSupports_symm hj)), add_sub_cancel]
  rw [e1, e3, mul_div_mul_right _ _ (pow_ne_zero _ (ev_ne_zero uh))]

theorem wd_uniq (hW : WeilReciprocity₃) {n : ℕ} {x y : J X} {ζ ζ' : k} (h : IsWeilPairingValue n x y ζ) (h' : IsWeilPairingValue n x y ζ') : ζ = ζ' := by
  obtain ⟨D, E, f, g, hD, hE, hf, hg, hd, rfl⟩ := h
  obtain ⟨D', E', f', g', hD', hE', hf', hg', hd', rfl⟩ := h'
  have h0 : Rep (0 : J X) (0 : Dv k X.F) := by simpa using rep_zsmul hD 0
  have hn : n • x = 0 := (divisorClass_eq_iff_isDiv_sub_of_rep (wd_rep_nsmul hD n) h0).2 ⟨f, by rwa [sub_zero]⟩
  obtain ⟨C, hC, c1, c2⟩ := exists_rep_disjointSupports_pair x E E'
  obtain ⟨u, hu⟩ := wd_fun hC hn
  rw [← wd_chD hW hD hC hf hu hg hd c1 (wd_rep_deg hE), ← wd_chD hW hD' hC hf' hu hg' hd' c2 (wd_rep_deg hE'),
    ← inv_div (ev g C), ← inv_div (ev g' C),
    wd_chD hW hE hE' hg hg' hu (disjointSupports_symm c1) (disjointSupports_symm c2) (wd_rep_deg hC)]

theorem wd_add {n : ℕ} {x x' y : J X} (hx : n • x = 0) (hx' : n • x' = 0) (hy : n • y = 0) :
    ∃ ζ ζ' : k, IsWeilPairingValue n x y ζ ∧ IsWeilPairingValue n x' y ζ' ∧ IsWeilPairingValue n (x + x') y (ζ * ζ') := by
  obtain ⟨E, hE⟩ := exists_divisorClass_rep y
  obtain ⟨D, hD, hd, -⟩ := exists_rep_disjointSupports_pair x E E
  obtain ⟨D', hD', hd', -⟩ := exists_rep_disjointSupports_pair x' E E
  obtain ⟨f, hf⟩ := wd_fun hD hx
  obtain ⟨f', hf'⟩ := wd_fun hD' hx'
  obtain ⟨g, hg⟩ := wd_fun hE hy
  refine ⟨_, _, ⟨D, E, f, g, hD, hE, hf, hg, hd, rfl⟩, ⟨D', E, f', g, hD', hE, hf', hg, hd', rfl⟩,
    D + D', E, f * f', g, divisorClass_rep_add hD hD', hE, by rw [nsmul_add]; exact isDiv_mul_add hf hf', hg, fun V => ?_, ?_⟩
  · by_cases hV : E V = 0
    · exact Or.inr hV
    · left
      rw [Finsupp.add_apply, (hd V).resolve_right hV, (hd' V).resolve_right hV, add_zero]
  · rw [ev_mul (un_of_isDiv_of_disjointSupports hf hd) (un_of_isDiv_of_disjointSupports hf' hd'), ev_add (un_of_isDiv_of_disjointSupports hg (disjointSupports_symm hd)) (un_of_isDiv_of_disjointSupports hg (disjointSupports_symm hd')),
      div_mul_div_comm]

theorem wd_skew {n : ℕ} {x y : J X} (hx : n • x = 0) (hy : n • y = 0) :
    ∃ ζ ζ' : k, IsWeilPairingValue n x y ζ ∧ IsWeilPairingValue n y x ζ' ∧ ζ * ζ' = 1 := by
  obtain ⟨E, hE⟩ := exists_divisorClass_rep y
  obtain ⟨D, hD, hd, -⟩ := exists_rep_disjointSupports_pair x E E
  obtain ⟨f, hf⟩ := wd_fun hD hx
  obtain ⟨g, hg⟩ := wd_fun hE hy
  refine ⟨_, _, ⟨D, E, f, g, hD, hE, hf, hg, hd, rfl⟩, ⟨E, D, g, f, hE, hD, hg, hf, disjointSupports_symm hd, rfl⟩, ?_⟩
  have h1 := ev_ne_zero (un_of_isDiv_of_disjointSupports hf hd)
  have h2 := ev_ne_zero (un_of_isDiv_of_disjointSupports hg (disjointSupports_symm hd))
  rw [div_mul_div_comm, mul_comm (ev g D), div_self (mul_ne_zero h1 h2)]

theorem wd_lev {m n : ℕ} {x y : J X} (hx : (m * n) • x = 0) (hy : n • y = 0) :
    ∃ ζ : k, IsWeilPairingValue (m * n) x y ζ ∧ IsWeilPairingValue n (m • x) y ζ := by
  obtain ⟨E, hE⟩ := exists_divisorClass_rep y
  obtain ⟨D, hD, hd, -⟩ := exists_rep_disjointSupports_pair x E E
  obtain ⟨f, hf⟩ := wd_fun hD hx
  obtain ⟨g, hg⟩ := wd_fun hE hy
  refine ⟨_, ⟨D, E, f, g ^ m, hD, hE, hf, by rw [mul_smul]; exact wd_isDiv_pow hg m, hd, rfl⟩,
    m • D, E, f, g, wd_rep_nsmul hD m, hE, by rwa [smul_smul, mul_comm], hg,
    fun V => (hd V).imp_left fun hV => by rw [Finsupp.smul_apply, hV, smul_zero], ?_⟩
  rw [ev_pow (un_of_isDiv_of_disjointSupports hg (disjointSupports_symm hd)), ev_nsmul]

end
end AbsoluteGrothendieck.PicTorsionPairing
