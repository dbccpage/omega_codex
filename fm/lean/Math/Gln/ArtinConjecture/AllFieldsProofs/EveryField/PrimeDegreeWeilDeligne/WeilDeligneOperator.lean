import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrimeDegreeWeilDeligne.RootsGaloisElements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PrimeDegreeInertia
open PadicHodge Matrix

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

def weil (H : Subgroup (PadicHodge.Γ p)) : Subgroup (PadicHodge.Γ p) where
  carrier := {g | g ∈ H ∧ ∃ a b, Deg g a b}
  one_mem' := ⟨one_mem _, 0, 0, deg_one⟩
  mul_mem' := fun ⟨ha, a, b, da⟩ ⟨hb, c, d, db⟩ => ⟨mul_mem ha hb, a + c, b + d, deg_mul da db⟩
  inv_mem' := fun ⟨ha, a, b, da⟩ => ⟨inv_mem ha, b, a, deg_inv da⟩

theorem core {T : Type} [CommRing T] [Algebra (PadicHodge.Qp p) T] (f : T →ₐ[PadicHodge.Qp p] T)
    (W : GL (Fin n) T) (Ag Ak Agk : Matrix (Fin n) (Fin n) T → Matrix (Fin n) (Fin n) T)
    (ainj : Function.Injective fun M : Matrix (Fin n) (Fin n) (PadicHodge.Qp p) => M.map (algebraMap (PadicHodge.Qp p) T))
    (am : ∀ X (M : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)),
      Ag (X * M.map (algebraMap (PadicHodge.Qp p) T)) = Ag X * M.map (algebraMap (PadicHodge.Qp p) T))
    (af : ∀ X, (Ag X).map f = Ag (X.map f)) (aa : Agk W.val = Ag (Ak W.val))
    {a b c d : ℕ} {R S Q : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)}
    (e1 : (Ag W.val).map f^[b] = W.val.map f^[a] * R.map (algebraMap (PadicHodge.Qp p) T))
    (e2 : (Ak W.val).map f^[d] = W.val.map f^[c] * S.map (algebraMap (PadicHodge.Qp p) T))
    (e : (Agk W.val).map f^[b + d] = W.val.map f^[a + c] * Q.map (algebraMap (PadicHodge.Qp p) T)) :
    Q = R * S := by
  have mf : ∀ (k : ℕ) (X : Matrix (Fin n) (Fin n) T) (M : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)),
      (X * M.map (algebraMap (PadicHodge.Qp p) T)).map f^[k] = X.map f^[k] * M.map (algebraMap (PadicHodge.Qp p) T) := fun k X M => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ', ← Matrix.map_map, ih, Matrix.map_mul, ← Matrix.map_map]
      simp only [Matrix.map_map, Function.comp_def, AlgHom.commutes]
  have afk : ∀ (k : ℕ) (X : Matrix (Fin n) (Fin n) T), (Ag X).map f^[k] = Ag (X.map f^[k]) := fun k X => by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ', ← Matrix.map_map, ih, ← Matrix.map_map, af]
  have mm : ∀ (i j : ℕ) (X : Matrix (Fin n) (Fin n) T), X.map f^[i + j] = (X.map f^[j]).map f^[i] := fun i j X => by
    rw [Function.iterate_add, Matrix.map_map]
  have pw : IsUnit (W.val.map f^[a + c]) := by
    induction a + c with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ', ← Matrix.map_map]
      exact ih.map f.toRingHom.mapMatrix
  have t : (Agk W.val).map f^[b + d] = W.val.map f^[a + c] * (R * S).map (algebraMap (PadicHodge.Qp p) T) := by
    rw [aa, mm, afk d, e2, am, mf, ← afk c, ← mm b c, add_comm b c, mm c b, e1, mf, ← mm c a, add_comm c a,
      mul_assoc, Matrix.map_mul]
  exact ainj (pw.mul_left_cancel (e.symm.trans t))

theorem wd_hom {H : Subgroup (PadicHodge.Γ p)} {V : PadicHodge.LRep p n} {r : PadicHodge.Γ p → Matrix (Fin n) (Fin n) (PadicHodge.Qp p)}
    (h : IsWeilDeligneRepOf H V r 0) : ∃ ρ : weil H →* GL (Fin n) (PadicHodge.Qp p),
      (∀ g : weil H, (ρ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) = r g.1) ∧
      ∃ U : Subgroup (PadicHodge.Γ p), IsOpen (U : Set (PadicHodge.Γ p)) ∧ ∀ g ∈ U, Deg g 0 0 → r g = 1 := by
  obtain ⟨⟨-, hmul, -⟩, U, W, hU, hUH, hfix, -, hr⟩ := h
  let al := algebraMap (PadicHodge.Qp p) (TensorProduct ℤ_[p] (PadicHodge.Qp p) (Bst p))
  have ainj : Function.Injective fun M : Matrix (Fin n) (Fin n) (PadicHodge.Qp p) => M.map al := fun M M' e => by
    refine PadicHodge.Z.alg_inj ?_
    have := congrArg (fun X : Matrix (Fin n) (Fin n) (TensorProduct ℤ_[p] (PadicHodge.Qp p) (Bst p)) => X.map PadicHodge.Z.ΨX) e
    simpa only [al, Matrix.map_map, Function.comp_def, AlgHom.commutes] using this
  have af : ∀ (g : PadicHodge.Γ p) (X : Matrix (Fin n) (Fin n) (TensorProduct ℤ_[p] (PadicHodge.Qp p) (Bst p))),
      (act σS V g X).map (algClosureTensorMap φS) = act σS V g (X.map (algClosureTensorMap φS)) := fun g X => by
    have key : ∀ x : TensorProduct ℤ_[p] (PadicHodge.Qp p) (Bst p),
        algClosureTensorMap φS (algClosureTensorMap (σS g) x) = algClosureTensorMap (σS g) (algClosureTensorMap φS x) :=
      PadicHodge.W.tmap_tmap_eq_of_comm_sq (a := φS) (b := σS g) (c := σS g) (d := φS) fun x => (PadicHodge.W.galois_frobenius_comm_bst g x).symm
    simp only [act, Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes, key]
  have rmul : ∀ g ∈ weil H, ∀ k ∈ weil H, r (g * k) = r g * r k := by
    rintro g ⟨hg, a, b, dg⟩ k ⟨hk, c, d, dk⟩
    refine core (algClosureTensorMap φS) W (act σS V g) (act σS V k) (act σS V (g * k)) ainj (fun X M => ?_) (af g) ?_
      (hr g hg a b dg) (hr k hk c d dk) (hr (g * k) (mul_mem hg hk) (a + c) (b + d) (deg_mul dg dk))
    · simp only [act, Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes, mul_assoc]
    · simp only [act, Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes, hmul g hg k hk,
        Units.val_mul, mul_assoc]
      rw [show W.val.map (algClosureTensorMap (σS (g * k))) = W.val.map fun x => algClosureTensorMap (σS g) (algClosureTensorMap (σS k) x) from
        Matrix.ext fun i j => PadicHodge.W.algClosureTensorMap_mul PadicHodge.W.galois_bst_mul g k _]
  have rone : ∀ g ∈ U, Deg g 0 0 → r g = 1 := fun g hg dg => by
    have e := hr g (hUH hg) 0 0 dg
    simp only [Function.iterate_zero] at e
    rw [hfix g hg] at e
    simp only [Matrix.map_id] at e
    refine ainj ?_
    change (r g).map al = (1 : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)).map al
    rw [Matrix.map_one al (map_zero _) (map_one _)]
    exact W.isUnit.mul_left_cancel (e.symm.trans (mul_one _).symm)
  let m : weil H →* Matrix (Fin n) (Fin n) (PadicHodge.Qp p) :=
    { toFun := fun g => r g.1
      map_one' := rone 1 (one_mem U) deg_one
      map_mul' := fun g k => rmul g.1 g.2 k.1 k.2 }
  exact ⟨m.toHomUnits, fun g => rfl, U, hU, rone⟩

theorem det_eq {H : Subgroup (PadicHodge.Γ p)} {V : PadicHodge.LRep p n} {r r' : PadicHodge.Γ p → Matrix (Fin n) (Fin n) (PadicHodge.Qp p)}
    (h : IsWeilDeligneRepOf H V r 0) (h' : IsWeilDeligneRepOf H V r' 0) {g : PadicHodge.Γ p} (hg : g ∈ H) (hd : Deg g 0 0) :
    (r g).det = (r' g).det := by
  obtain ⟨U, X, u1, u2, u3, -, u5⟩ := PadicHodge.Z.wd_data h
  obtain ⟨U', X', v1, v2, v3, -, v5⟩ := PadicHodge.Z.wd_data h'
  have o : IsOpen ((U ⊓ U' : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) := u1.inter v1
  obtain ⟨c, c1, c2⟩ := PadicHodge.Z.quot o X X'.val (fun x hx => u3 x hx.1) (fun x hx => v3 x hx.2)
  have ce : c.map (algClosureTensorMap (PadicHodge.W.σT ℤ_[p] g)) = c := Matrix.ext fun i j =>
    PadicHodge.Z.inertia_fixes_tensor_of_subgroup_fixes o (fun u hu => congrFun (congrFun (c2 u hu) i) j) hd
  have e := v5 g hg hd
  rw [c1, PadicHodge.Z.ac_mul, ce, u5 g hg hd, mul_assoc, mul_assoc] at e
  have e2 := congrArg Matrix.det (X.isUnit.mul_left_cancel e)
  rw [det_mul, det_mul, mul_comm] at e2
  have uc : IsUnit (c.map Polynomial.C).det := by
    refine (Matrix.isUnit_iff_isUnit_det _).1 ?_
    rw [show c.map Polynomial.C = (X⁻¹).val * X'.val by rw [c1, Units.inv_mul_cancel_left]]
    exact (X⁻¹).isUnit.mul X'.isUnit
  have e3 := uc.mul_left_cancel e2
  change ((algebraMap (PadicHodge.Qp p) (Polynomial (PadicHodge.Z.TT p))).mapMatrix (r g)).det =
    ((algebraMap (PadicHodge.Qp p) (Polynomial (PadicHodge.Z.TT p))).mapMatrix (r' g)).det at e3
  rw [← RingHom.map_det, ← RingHom.map_det] at e3
  exact (algebraMap (PadicHodge.Qp p) (Polynomial (PadicHodge.Z.TT p))).injective e3

end ArtinAllFieldsProofs.PrimeDegreeInertia
