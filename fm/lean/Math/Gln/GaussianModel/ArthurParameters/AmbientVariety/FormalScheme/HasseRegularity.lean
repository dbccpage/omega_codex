import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormalScheme.AdaptedBases

noncomputable section

namespace ArthurParameters.Ambient

open RamanujanBound RamanujanBound.Witt Matrix Legs

section

variable {F : Local} {k S : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n : ℕ} {A : Affine k F.p S} {t : S → GL (Fin n) (F.UnramifiedCompletion k)}

theorem coeff_mem {v : S → F.UnramifiedCompletion k} {u : S → F.W k} (h : A.Reg v) (e : ∀ s ∈ A.pts, algebraMap _ _ (u s) = v s) (l : ℕ) :
    (fun s => (u s).coeff l) ∈ A.ring :=
  let ⟨w, h⟩ := h.exists_integral.2; A.congr (w.coeff l).2 fun s p => congr($(h s p _ (e s p)).coeff l)

omit [Algebra F.𝔽 k] in
theorem isUnit_of_ne {ι : F.𝔽 →+* A.ring} {w : Witt ι} (h : ∀ s, (res w).1 s ≠ 0) : IsUnit w :=
  isUnit_iff.2 (.of_mul_eq_one ⟨_, Affine.inv_mem (res w).2 fun s _ => h s⟩ (Subtype.ext (funext fun s => mul_inv_cancel₀ (h s))))

theorem IsRegularBasisFamily.inv (h : IsRegularBasisFamily A t) {l : ℤ} (lev : ∀ s ∈ A.pts, (t s • Lat.std (F.W k) (F.UnramifiedCompletion k) n).level = l) : IsRegularBasisFamily A fun s => (t s)⁻¹ := by
  choose u e using fun s => Lat.exists_det (F.W k) (t s)
  replace e (s) (p : s ∈ A.pts) : algebraMap _ _ (u s).1 = (unifUnit (F.W k) _ ^ l).1 * (t s).1.det := by
    rw [← GeneralLinearGroup.val_det_apply, ← Units.val_mul, e, lev s p]; simp
  obtain ⟨w, i⟩ := (isUnit_of_ne (w := (⟨fun l => ⟨_, coeff_mem ((Affine.reg_const _).mul (Affine.reg_det h)) e l⟩⟩ : A.W))
    fun s => ((u s).isUnit.map res).ne_zero).exists_left_inv
  have r : A.Reg fun s => (t s).1.det⁻¹ := ((Affine.reg_of_digits (w := (Affine.ev · w)) fun l => (w.coeff l).2).mul
    (Affine.reg_const (unifUnit (F.W k) _ ^ l).1)).congr fun s p => eq_inv_of_mul_eq_one_left <| by
      rw [mul_assoc, ← e s p, ← map_mul, show Affine.ev s w * u s = 1 from (map_mul ..).symm.trans ((congrArg (Affine.ev s) i).trans (map_one _)), map_one]
  refine fun i j => (r.mul (Affine.reg_det (G := fun s => (t s).1.updateRow j (Pi.single i 1)) fun a b => ?_)).congr fun s _ => ?_
  · by_cases z : a = j <;> simp only [updateRow_apply, z, reduceIte]; exacts [Affine.reg_const _, h a b]
  · simp [Matrix.inv_def, adjugate_apply]

omit [Algebra F.𝔽 k] in
theorem exists_gl {ι : F.𝔽 →+* A.ring} {κ : F.𝔽 →+* k} (h : ∀ s c, (ι c).1 s = κ c) {u : S → GL (Fin n) (Witt κ)}
    (r : ∀ i j l, (fun s => (u s i j).coeff l) ∈ A.ring) : ∃ U : GL (Fin n) (Witt ι), ∀ s i j l, ((U i j).coeff l).1 s = (u s i j).coeff l := by
  refine ⟨.mk'' (.of fun i j => ⟨fun l => ⟨_, r i j l⟩⟩) (isUnit_of_ne fun s => ?_), fun _ _ _ _ => rfl⟩
  exact ne_of_eq_of_ne (congrArg res (AlgHom.map_det (Witt.map ((Pi.evalRingHom _ s).comp A.ring.val.toRingHom) (h s)) _))
    ((isUnits_det_units (u s)).map res).ne_zero

end

namespace Setup

variable {𝔖 : Setup} {S : Type} {A : Affine 𝔖.k 𝔖.F.p S}

theorem exists_window {w : S → 𝔖.Window 𝔖.k} {x y} (a : IsRegularBasisFamily A x) (b : IsRegularBasisFamily A y) (f : ∀ s ∈ A.pts, 𝔖.Fits (w s) (x s) (y s))
    (lev : ∀ s ∈ A.pts, ((x s * 𝔖.drop) • 𝔖.std).level = 0) : ∃ W : 𝔖.Window A.ring, ∀ s, W.map ((Pi.evalAlgHom _ _ s).comp A.ring.val) = w s := by
  have i := (a.mul (.const 𝔖.drop)).inv lev
  have j : IsRegularBasisFamily A fun s => 𝔖.σGL (x s * 𝔖.drop)⁻¹ := fun a b => (i a b).frob
  have key {t} {u : S → GL (Fin 𝔖.N) (𝔖.W₀ 𝔖.k)} (r : IsRegularBasisFamily A t) (e : ∀ s ∈ A.pts, 𝔖.toL (u s) = t s) (i j l) : (fun s => (u s i j).coeff l) ∈ A.ring :=
    coeff_mem (u := fun s => ⟨(u s i j).coeff⟩) (r i j) (fun s p => congr($(e s p).1 i j)) l
  obtain ⟨U, u⟩ := exists_gl (A := A) (ι := 𝔖.ι₁ _) (fun s => 𝔖.map_ι₁ ((Pi.evalAlgHom _ _ s).comp A.ring.val)) (u := fun s => (w s).U) fun c d l =>
    A.of_pow (e := 𝔖.F.f - 3 + 1) (key (u := fun s => 𝔖.twist (w s).U) (((IsRegularBasisFamily.const 𝔖.drop).mul i).mul b) (fun s p => by simp [(f s p).eq]) c d l)
  obtain ⟨V, v⟩ := exists_gl (A := A) (ι := 𝔖.ι₀ _) (fun s => 𝔖.map_ι₀ ((Pi.evalAlgHom _ _ s).comp A.ring.val)) (u := fun s => (w s).V⁻¹) fun c d l =>
    A.of_pow (e := 𝔖.F.f) (key (u := fun s => .map σ.toRingHom (w s).V⁻¹) (j.mul (b.mul (.const 𝔖.drop)))
      (fun s p => by rw [← σ_toL, ← (f s p).frob, ← map_mul, inv_mul_cancel_left, map_inv 𝔖.toL]) c d l)
  exact ⟨⟨U, V⁻¹⟩, fun s => Window.ext (by ext; exact u ..) ((map_inv ..).trans (inv_eq_iff_eq_inv.2 (by ext; exact v ..)))⟩

variable (𝔖) in
def Good (L L' : 𝔖.F.WLat 𝔖.k 𝔖.N) : Prop := ∃ w x y, Adapted 𝔖.T L L' x ∧ 𝔖.Fits w x y ∧ 𝔖.Short w

theorem Fits.good_iff {L L' w x y} (f : 𝔖.Fits w x y) (a : Adapted 𝔖.T L L' x) : 𝔖.Good L L' ↔ 𝔖.Short w :=
  ⟨fun ⟨_, _, _, b, g, z⟩ => let ⟨h, e, _⟩ := g.exists_gauge f b a; e ▸ z.smul h, fun z => ⟨w, x, y, a, f, z⟩⟩

variable (𝔖) in
@[simps T] def kind : Kind 𝔖.F 𝔖.k 𝔖.N where
  T := 𝔖.T
  pos := 𝔖.card_bounds.1
  good := 𝔖.Good
  smul g _ _ := fun ⟨w, _, _, a, f, z⟩ => ⟨w, _, _, a.smul _, f.mul g, z⟩
  closed {S A L L'} l l' a b lev s p n := by
    obtain ⟨f, r, x, y, ne, rx, ry, i, j⟩ := exists_marks l l' a b lev p
    have : Nonempty (𝔖.Window 𝔖.k) := ⟨1, 1⟩
    replace i (s p) := i s (a s p)
    choose! w h using fun s p => exists_fits (i s p) (j s (b s p))
    obtain ⟨W, e⟩ := exists_window rx ry (fun s p => h s p.1) fun s p => (i s p.1).2 ▸ lev s p.1
    obtain ⟨c, lt, z⟩ := not_forall₂.1 (mt ((h s p).good_iff (i s p)).2 n)
    replace e (s) : (𝔖.eqn W c).1 s = 𝔖.eqn (w s) c := by rw [← e, 𝔖.eqn_map]; rfl
    obtain ⟨N, m⟩ := (𝔖.eqn W c).2
    exact ⟨_, m, mul_ne_zero (pow_ne_zero _ ne) (e s ▸ z), fun s p g => mul_eq_zero_of_right _ ((e s).trans (((h s p).good_iff (i s p)).1 g c lt))⟩

end Setup

end ArthurParameters.Ambient
