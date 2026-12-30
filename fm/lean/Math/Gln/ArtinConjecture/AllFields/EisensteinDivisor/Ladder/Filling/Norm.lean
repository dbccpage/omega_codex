import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.Defs
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
noncomputable section
namespace ArtinAllFields.EisensteinLadder.FlagFilling
open ArtinSoluble Gal IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O A R R' : Type} [CommRing O] [IsCoef p O] [CommRing A]
  [CommRing R] [IsLocalRing R] [Algebra A R] [CommRing R'] [IsLocalRing R'] [Algebra A R'] {n : ℕ} {S : F.Lev}
  {x x' : Pt O (S.Tor (n + 1)) R} {γ : Fin (n + 1) → Fin (n + 1) → F.G} {w : Bool → S.primes}
  {D D' : Dat S n R}

def Sym (t : Fin n → R) (ρ : F.G → El n R) (t' : Fin n → R) (ρ' : F.G → El n R) : Prop :=
  ∃ (s : Fin n → Rˣ) (u : Mat n R), IsUnit (Ot.of t u) ∧ (∀ j, t' j = s j * t j) ∧
    ∀ g, triangularAlgebraMul t u (toMat (fun j => (s j : R)) (ρ' g).y) = triangularAlgebraMul t (ρ g).y u

section
omit [IsLocalRing R]
variable {t t' t₀ : Fin n → R} {ρ ρ' ρ₀ : F.G → El n R}

theorem Sym.euclid (h : Sym t ρ t₀ ρ₀) (h' : Sym t' ρ' t₀ ρ₀) : Sym t ρ t' ρ' := by
  obtain ⟨s, u, hu, a, b⟩ := h
  obtain ⟨s', u', hu', a', b'⟩ := h'
  obtain ⟨r, rfl⟩ := mul_left_surjective s' s
  obtain ⟨v, e1, e2⟩ : ∃ v, triangularAlgebraMul t' u' v = 1 ∧ triangularAlgebraMul t' v u' = 1 := isUnit_iff_exists.1 hu'
  have c (g) : triangularAlgebraMul t' v (ρ' g).y = triangularAlgebraMul t' (toMat (fun j => (s' j : R)) (ρ₀ g).y) v := by
    rw [← one_orderMul t' (toMat _ _), ← e2, orderMul_assoc t' v, b']; simp [orderMul_assoc, e1]
  obtain rfl : t' = (fun j => (r j : R)) * t := funext fun j => (s' j).isUnit.mul_left_cancel (by rw [← a', a]; simp [mul_assoc])
  have k {x y} (e : triangularAlgebraMul ((fun j => (r j : R)) * t) x y = 1) : triangularAlgebraMul t (toMat (fun j => (r j : R)) x) (toMat (fun j => (r j : R)) y) = 1 := by
    rw [← toMat_omul_mul_left, e, toMat_one]
  refine ⟨r, triangularAlgebraMul t u (toMat (fun j => (r j : R)) v), hu.mul (isUnit_iff_exists.2 ⟨Ot.of t _, k e2, k e1⟩), fun _ => rfl, fun g => ?_⟩
  rw [orderMul_assoc, ← toMat_omul_mul_left, c, toMat_omul_mul_left, toMat_scale, ← orderMul_assoc, ← orderMul_assoc, ← b]; rfl

theorem Sym.charpolyRev (h : Sym t ρ t' ρ') (g) : (toMat t (ρ g).y).charpolyRev = (toMat t' (ρ' g).y).charpolyRev := by
  obtain ⟨s, u, hu, a, b⟩ := h
  obtain rfl : t' = (fun j => (s j : R)) * t := funext a
  obtain ⟨v, (e : _ = toMat t u)⟩ := hu.map (Ot.mat t)
  have := congrArg (toMat t) (b g)
  rw [toMat_orderMul, toMat_orderMul, toMat_scale, ← e, ← Units.eq_inv_mul_iff_mul_eq] at this
  rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, this, Matrix.charpoly_mul_comm, Units.mul_inv_cancel_right]

end

namespace IsDef
variable (h : IsDef A x γ D)
include h

theorem res_add {i l} (a : Adj i l) {g g'} (e : S.toCl g = 1) (e' : S.toCl g' = 1) :
    residue R ((D.x (g * g')).y i l) = residue R ((D.x g').y i l) + residue R ((D.x g).y i l) := by
  simp [h.mul, residue_omul h.t_mem, omul_zero_adjacent a, h.res_diag, globalCharacterAt_apply, e, e']

theorem common {γ'} (h' : IsDef A x' γ' D') : ∃ γ, IsDef A x γ D ∧ IsDef A x' γ D' := by
  have (i l) (a : Adj i l) : ∃ g, S.toCl g = 1 ∧ IsUnit ((D.x g).y i l) ∧ IsUnit ((D'.x g).y i l) := by
    obtain ⟨e, u⟩ := h.arrow i l a
    obtain ⟨e', u'⟩ := h'.arrow i l a
    simp only [← residue_ne_zero_iff_isUnit] at u u' ⊢
    by_contra! k
    have := k (γ i l * γ' i l) (by simp [e, e'])
    rw [h.res_add a e e', h'.res_add a e e', k _ e u, not_not.1 (mt (k _ e') u'), zero_add, add_zero] at this
    exact u' (this u)
  choose! g a b c using this
  exact ⟨g, { h with arrow := fun i l m => ⟨a i l m, b i l m⟩ }, { h' with arrow := fun i l m => ⟨a i l m, c i l m⟩ }⟩

theorem exists_twist [IsArtinianRing R] :
    ∃ D', IsDef A x γ D' ∧ D'.t = D.t ∧ (∀ g, (D'.x g).y = (D.x g).y) ∧ ∀ c j, D'.θ (S.sec c) j = 0 := by
  have one : D.θ 1 = fun _ => 0 := funext (h.θ_tors 1 .one)
  obtain ⟨m, nil⟩ := exists_nil R
  have lc (j) : IsLocallyConstant (D.θ · j) := (IsLocallyConstant.iff_exists_open _).2 fun a =>
    ⟨_, (IsFiniteZpModule.isOpen_range_pow (G := S.H) m).preimage (continuous_const_mul a⁻¹), ⟨1, by simp⟩, fun b ⟨c, e⟩ => by
      obtain rfl : a * c ^ p ^ m = b := eq_inv_mul_iff_mul_eq.1 e
      have : D.θ (c ^ p ^ m) j = 0 := congr($(map_pow (h.θHom j) c _).1).trans (nil _ (CentreCoordinate.pow_mem (p_mem h.seed) (h.t_mem j) _ m))
      simp [h.θ_mul, this]⟩
  refine ⟨⟨D.t, fun g => centralTwist₂ D.t (D.x g) (D.θ (S.sec (S.toCl g))⁻¹), D.k, fun a => D.θ (a * (S.sec (S.art a))⁻¹)⟩, ?_, rfl, fun _ => rfl,
    by simp [(BaseChange₃.hypU_of_full h.seed.large.toFull).artin_section, one]⟩
  exact
  { h with
    one := by simp [one, h.one]
    mul g g' := by simp only [gmul_ctw_ctw, ← h.θ_mul, h.mul, map_mul, mul_inv]
    cont := ⟨h.cont.y, fun j => (h.cont.e j).add ((h.cont.a _ j).mul (.of_isLocallyConstant
      ((lc j).comp_continuous (f := fun g => (S.sec (S.toCl g))⁻¹) (by fun_prop))))⟩
    unr g m := by simp [one, h.unr g m, toCl_unr m]
    loc v g m := by
      simp only [Dat.loc, uconj_ctw_comm, S.artin_loc (S.mem_primes.1 v.2) g m]
      rw [funext (h.θ_mul _ _)]; exact (h.loc v g m).isTri_centralTwist _
    θ_mul a b j := by simp only [← h.θ_mul, map_mul, mul_inv]; rw [mul_mul_mul_comm]
    θ_tors a m := h.θ_tors _ (m.mul ((S.sec.comp S.art).toMonoidHom.isOfFinOrder m).inv) }

theorem exists_conj {u} (hu : IsUnit (Ot.of D.t u)) : ∃ ρ k, IsDef A x γ ⟨D.t, ρ, k, D.θ⟩ ∧
    (∀ g, triangularAlgebraMul D.t u (ρ g).y = triangularAlgebraMul D.t (D.x g).y u) ∧ ∀ v, ∀ b ∈ tri n R (sd v.1), u = triangularAlgebraMul D.t (D.k v) b → k v = 1 := by
  obtain ⟨U, hU⟩ : ∃ U : (TriangularMonoid D.t)ˣ, groupToOrder _ U.1 = Ot.of _ u := ⟨(unit_gt (g := ⟨u, 0⟩) h.t_mem hu).unit, rfl⟩
  choose k k1 k2 k3 using fun v => exists_flag h.t_mem U (h.uni v)
  let ρ g := (TriangularMonoid.of D.t).symm (U⁻¹.1 * TriangularMonoid.of D.t (D.x g) * U.1)
  have e (g) : triangularAlgebraMul D.t u (ρ g).y = triangularAlgebraMul D.t (D.x g).y u := by
    show Ot.of D.t u * groupToOrder D.t (U⁻¹.1 * TriangularMonoid.of D.t (D.x g) * U.1) = groupToOrder D.t (TriangularMonoid.of _ (D.x g)) * Ot.of D.t u
    rw [← hU, ← map_mul, ← map_mul, mul_assoc, Units.mul_inv_cancel_left]
  have ne (i) := ((unit_diag h.t_mem hu i).map (residue R)).ne_zero
  have d (g i) : residue R ((ρ g).y i i) = globalCharacterAt (x.map (residue R)) i g := by
    have := congr(residue R ($(e g) i i))
    simp only [residue_omul h.t_mem, omul_zero_diag₂, Matrix.map_apply, h.res_diag] at this
    exact mul_left_cancel₀ (ne i) (this.trans (mul_comm _ _))
  refine ⟨ρ, k, ?_, e, fun v b m e => k2 v b m (e ▸ hU)⟩
  exact
  { h with
    one := (TriangularMonoid.of D.t).injective (by simp [ρ, h.one])
    mul g g' := (TriangularMonoid.of D.t).injective (by simp [ρ, h.mul, mul_assoc])
    cont := ((HasContinuousEntries.const _).hasContinuousEntries_gmul h.cont _).hasContinuousEntries_gmul (.const _) _
    unr g m := (TriangularMonoid.of D.t).injective (by simp [ρ, h.unr g m])
    diag g i := Ideal.Quotient.eq.1 (d g i)
    arrow i l a := by
      obtain ⟨c, z⟩ := h.arrow i l a
      have := congr(residue R ($(e (γ i l)) i l))
      simp only [residue_omul h.t_mem, omul_zero_adjacent a, Matrix.map_apply, d, h.res_diag, globalCharacterAt_apply, c, map_one, Units.val_one] at this
      exact ⟨c, (residue_ne_zero_iff_isUnit ((ρ _).y i l)).1 fun k => mul_ne_zero (z.map (residue R)).ne_zero (ne l) (by
        linear_combination residue R (u i i) * k - this)⟩
    uni := k1
    loc v g m := k3 v _ _ _ (h.loc v g m) }

theorem scale (s : Fin n → R) (hs : ∀ j, IsUnit (s j)) {t} (e : D.t = s * t) :
    IsDef A x γ ⟨t, fun g => scale s (D.x g), fun v => toMat s (D.k v), fun a j => s j * D.θ a j⟩ :=
  { h with
    t_mem j u := h.t_mem j (e ▸ (hs j).mul u)
    one := by simp [h.one, scale_one]
    mul := by simp [h.mul, e, scale_gmul_mul]
    cont := ⟨fun i l => (IsCont.const _).mul (h.cont.y i l), fun j => (IsCont.const _).mul (h.cont.e j)⟩
    unr g m := by simp [h.unr g m, scale_one]
    diag g i := by simpa [FlagFilling.scale, toMat_apply] using h.diag g i
    arrow i l a := (h.arrow i l a).imp_right (IsUnit.prod_univ_iff.2 fun j => by split_ifs; exacts [hs j, isUnit_one]).mul
    uni v := uni_scale s (h.uni v)
    loc v g m := by simp only [Dat.loc, uconj_scale t s (h.uni v), ← e]; exact (h.loc v g m).scale s
    θ_mul a b j := by simp only [h.θ_mul, e, Pi.mul_apply]; ring
    θ_tors a m := by simp [h.θ_tors a m] }

theorem exists_normal [IsArtinianRing R] (hw : ∀ s, sd (w s).1 = s) : ∃ D', IsDef A x γ D' ∧ Normal γ w D' ∧ Sym D.t D.x D'.t D'.x := by
  obtain ⟨D₀, h₀, et, ey, eθ⟩ := h.exists_twist
  rw [← et]
  simp only [Sym, ← ey]
  choose u hu b hb ub using exists_frame h₀.t_mem (k := fun s => D₀.k (w s)) fun s => by simpa only [hw] using h₀.uni (w s)
  obtain ⟨ρ₁, k₁, h₁, e₁, f₁⟩ := h₀.exists_conj hu
  choose β hβ using fun j : Fin n => (h₁.arrow j.castSucc j.succ (.inl rfl)).2
  let d := Fin.partialProd β⁻¹
  have dl (d y i l) : triangularAlgebraMul D₀.t (.diagonal d) y i l = d i * y i l := by simp [orderMul_apply, Matrix.diagonal_apply]
  have dr (d y i l) : triangularAlgebraMul D₀.t y (.diagonal d) i l = y i l * d l := by simp [orderMul_apply, Matrix.diagonal_apply]
  have hd : IsUnit (Ot.of D₀.t (.diagonal fun i => d i)) := isUnit_iff_exists.2 ⟨Ot.of _ (.diagonal fun i => (d i)⁻¹.1), by
    simp only [← Ot.of_algebraMul, triangularAlgebraMul_eq_mul_of_triangular (up := true) _ (diagonal_tri _) (diagonal_tri _)]; simp⟩
  obtain ⟨ρ₂, k₂, h₂, e₂, f₂⟩ := h₁.exists_conj hd
  choose s hs using fun j : Fin n => (h₂.arrow j.succ j.castSucc (.inr rfl)).2
  dsimp only at hs hβ e₂ f₂
  refine ⟨_, h₂.scale (fun j => (s j)⁻¹.1) (fun _ => Units.isUnit _) (t := fun j => s j * D₀.t j) (by ext; simp),
    ⟨hw, fun c => ?_, ?_, by simp [eθ]⟩, s, triangularAlgebraMul D₀.t u (.diagonal fun i => d i), hu.mul hd, fun _ => rfl, fun g => ?_⟩
  · simp [f₂ (w c) _ (diagonal_tri fun i => (d i).1) (by rw [f₁ (w c) (b c) (by rw [hw]; exact hb c) (ub c), one_orderMul])]
  · have k {i l : Fin (n + 1)} (e : i.1 + 1 = l.1) : ∃ j : Fin n, i = j.castSucc ∧ l = j.succ := ⟨⟨i, by omega⟩, rfl, Fin.ext e.symm⟩
    rintro i l (a | a) <;> obtain ⟨j, rfl, rfl⟩ := k a
    · have := congr($(e₂ (γ j.castSucc j.succ)) j.castSucc j.succ)
      rw [dl, dr, ← hβ] at this
      simp only [FlagFilling.scale, toMat_apply, wt_of_le _ Fin.castSucc_lt_succ.le, one_mul]
      exact (d _).isUnit.mul_left_cancel (this.trans (by simp [d, Fin.partialProd_succ, mul_left_comm (β j).1]))
    · simp [FlagFilling.scale, toMat_apply, wt_adj, ← hs]
  · rw [← orderMul_assoc, ← e₁, orderMul_assoc, orderMul_assoc, ← e₂]
    congr 2; simp only [FlagFilling.scale, toMat_scale]; ext i l; simp [toMat_apply, wt]

end IsDef
end ArtinAllFields.EisensteinLadder.FlagFilling
