import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitPlaceSpherical.SatakeTransport
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitOutsideComparison
open ArtinGalois.PW ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem ad_ext (x y : RamanujanSelberg.Ad k) (h1 : x.1 = y.1) (h2 : ∀ u, x.2 u = y.2 u) : x = y := by
  refine Prod.ext h1 ?_
  apply RestrictedProduct.ext
  exact h2

def two (w : RamanujanSelberg.Pl k) (a : w.adicCompletion k) (b : (conjOf w).adicCompletion k) : RamanujanSelberg.Ad k :=
  1 + l0 w (a - 1) + l0 (conjOf w) (b - 1)

theorem two_fst (w : RamanujanSelberg.Pl k) (a : w.adicCompletion k) (b : (conjOf w).adicCompletion k) : (two w a b).1 = 1 := by
  show (1 : InfiniteAdeleRing k) + 0 + 0 = 1
  rw [add_zero, add_zero]

theorem two_w (w : RamanujanSelberg.Pl k) (hw : conjOf w ≠ w) (a : w.adicCompletion k) (b : (conjOf w).adicCompletion k) :
    (two w a b).2 w = a := by
  unfold two
  rw [snd_add, snd_add, snd_one, l0_same, l0_ne (fun e => hw e.symm)]
  ring

theorem twoPlaceAdele_apply_conjOf (w : RamanujanSelberg.Pl k) (hw : conjOf w ≠ w) (a : w.adicCompletion k) (b : (conjOf w).adicCompletion k) :
    (two w a b).2 (conjOf w) = b := by
  unfold two
  rw [snd_add, snd_add, snd_one, l0_same, l0_ne hw]
  ring

theorem two_ne (w : RamanujanSelberg.Pl k) (a : w.adicCompletion k) (b : (conjOf w).adicCompletion k) (u : RamanujanSelberg.Pl k)
    (h1 : u ≠ w) (h2 : u ≠ conjOf w) : (two w a b).2 u = 1 := by
  unfold two
  rw [snd_add, snd_add, snd_one, l0_ne h1, l0_ne h2, add_zero, add_zero]

theorem two_mul (w : RamanujanSelberg.Pl k) (hw : conjOf w ≠ w) (a a' : w.adicCompletion k) (b b' : (conjOf w).adicCompletion k) :
    two w a b * two w a' b' = two w (a * a') (b * b') := by
  refine ad_ext _ _ ?_ fun u => ?_
  · show (two w a b).1 * (two w a' b').1 = _
    rw [two_fst, two_fst, two_fst, one_mul]
  · rw [snd_mul]
    by_cases h1 : u = w
    · subst h1
      rw [two_w _ hw, two_w _ hw, two_w _ hw]
    by_cases h2 : u = conjOf w
    · subst h2
      rw [twoPlaceAdele_apply_conjOf _ hw, twoPlaceAdele_apply_conjOf _ hw, twoPlaceAdele_apply_conjOf _ hw]
    rw [two_ne _ _ _ _ h1 h2, two_ne _ _ _ _ h1 h2, two_ne _ _ _ _ h1 h2, one_mul]

theorem two_one (w : RamanujanSelberg.Pl k) : two w 1 1 = 1 := by
  unfold two
  rw [sub_self, sub_self]
  refine ad_ext _ _ (by show (1 : InfiniteAdeleRing k) + 0 + 0 = 1; rw [add_zero, add_zero]) fun u => ?_
  show (1 : RamanujanSelberg.Ad k).2 u + (l0 w 0).2 u + (l0 (conjOf w) 0).2 u = _
  have e : ∀ (v : RamanujanSelberg.Pl k), (l0 v 0).2 u = 0 := fun v => by
    by_cases h : u = v
    · subst h; exact l0_same u 0
    · exact l0_ne h 0
  rw [e, e, add_zero, add_zero]

def mkZ (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (hw : conjOf w ≠ w) (z : (w.adicCompletion k)ˣ) : (RamanujanSelberg.Ad k)ˣ where
  val := two w (z⁻¹ : (w.adicCompletion k)ˣ) ((E g.c g.hc w).symm z)
  inv := two w z ((E g.c g.hc w).symm (z⁻¹ : (w.adicCompletion k)ˣ))
  val_inv := by rw [two_mul _ hw, ← map_mul, Units.inv_mul, Units.mul_inv, map_one, two_one]
  inv_val := by rw [two_mul _ hw, ← map_mul, Units.inv_mul, Units.mul_inv, map_one, two_one]

theorem tau_one (g : GlobalChoices k) : ArtinGaloisProofs.a12_conj.tau g.c 1 = 1 := ArtinGaloisProofs.a12_conj.map_infiniteIdempotent_fst g.c g.hc

theorem centralIdele_mul_conj_eq_one (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (hw : conjOf w ≠ w) (z : (w.adicCompletion k)ˣ) :
    (mkZ g w hw z).val * g.c (mkZ g w hw z).val = 1 := by
  have hc1 : (g.c (mkZ g w hw z).val).1 = 1 := by
    rw [ArtinGaloisProofs.a12_conj.c_eq g.c g.hc]
    show ArtinGaloisProofs.a12_conj.tau g.c (two w _ _).1 + 0 = 1
    rw [two_fst, add_zero, tau_one]
  refine ad_ext _ _ ?_ fun u => ?_
  · show (two w _ _).1 * (g.c (mkZ g w hw z).val).1 = 1
    rw [two_fst, hc1, one_mul]
  · rw [snd_mul, snd_one]
    by_cases h1 : u = w
    · subst h1
      rw [c_w' g.c g.hc u]
      show (two u _ _).2 u * E g.c g.hc u ((two u _ _).2 (conjOf u)) = 1
      rw [two_w _ hw, twoPlaceAdele_apply_conjOf _ hw, RingEquiv.apply_symm_apply, Units.inv_mul]
    by_cases h2 : u = conjOf w
    · subst h2
      rw [c_wb' g.c g.hc w]
      show (two w _ _).2 (conjOf w) * (E g.c g.hc w).symm ((two w _ _).2 w) = 1
      rw [two_w _ hw, twoPlaceAdele_apply_conjOf _ hw, ← map_mul, Units.mul_inv, map_one]
    · have h3 : conjOf u ≠ w := fun e => h2 (by rw [← e, ArtinGaloisProofs.g1true.conjOf_conjOf])
      have h4 : conjOf u ≠ conjOf w := fun e => h1 (by
        rw [← ArtinGaloisProofs.g1true.conjOf_conjOf u, e, ArtinGaloisProofs.g1true.conjOf_conjOf])
      rw [c_w' g.c g.hc u]
      show (two w _ _).2 u * E g.c g.hc u ((two w _ _).2 (conjOf u)) = 1
      rw [two_ne _ _ _ _ h1 h2, two_ne _ _ _ _ h3 h4, map_one, one_mul]

theorem centralIdele_apply_eq_inv (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (hw : conjOf w ≠ w) (z : (w.adicCompletion k)ˣ) :
    (mkZ g w hw z).val.2 w = ((z⁻¹ : (w.adicCompletion k)ˣ) : w.adicCompletion k) := two_w _ hw _ _

theorem adelicScalar_val_eq_diagonal (Z : (RamanujanSelberg.Ad k)ˣ) : (RamanujanSelberg.blockScalarDiagonal N Z : RamanujanSelberg.G k N).val = Matrix.diagonal fun _ : Fin N => Z.val := by
  show Matrix.diagonal (fun a : Fin N => if (a : ℕ) < N then (Z : RamanujanSelberg.Ad k) else 1) = _
  congr 1
  funext a
  rw [if_pos a.2]

theorem localComponent_scalar_mul (u : RamanujanSelberg.Pl k) (Z : (RamanujanSelberg.Ad k)ˣ) (s : RamanujanSelberg.G k N) :
    (cpt u (RamanujanSelberg.blockScalarDiagonal N Z * s)).val = (Z.val.2 u) • (cpt u s).val := by
  refine Matrix.ext fun i j => ?_
  rw [ArtinGaloisProofs.ThetaSpectralExpansion.cpt_apply, Units.val_mul, adelicScalar_val_eq_diagonal, Matrix.diagonal_mul, snd_mul, Matrix.smul_apply,
    ArtinGaloisProofs.ThetaSpectralExpansion.cpt_apply, smul_eq_mul]

theorem inS_scalar_mul (g : GlobalChoices k) (Z : (RamanujanSelberg.Ad k)ˣ) (hZ : Z.val * g.c Z.val = 1) {s : RamanujanSelberg.G k N} (hs : g.InAdelicSymmetricSpace s) :
    g.InAdelicSymmetricSpace (RamanujanSelberg.blockScalarDiagonal N Z * s) := by
  unfold GlobalChoices.InAdelicSymmetricSpace at hs ⊢
  have hb : g.bar (RamanujanSelberg.blockScalarDiagonal N Z * s) = g.bar (RamanujanSelberg.blockScalarDiagonal N Z) * g.bar s := map_mul (Matrix.GeneralLinearGroup.map g.c.toRingHom) _ _
  rw [hb, ← mul_assoc, mul_assoc (RamanujanSelberg.blockScalarDiagonal N Z), ← ArtinGaloisProofs.ThetaSpectralExpansion.bar_comm g _ (ArtinGaloisProofs.ThetaSpectralExpansion.adelicScalar_comm_cusp Z) s,
    ← mul_assoc, mul_assoc _ s, hs, mul_one]
  refine Units.ext ?_
  rw [Units.val_mul, adelicScalar_val_eq_diagonal]
  have hb2 : (g.bar (RamanujanSelberg.blockScalarDiagonal N Z)).val = (RamanujanSelberg.blockScalarDiagonal N Z : RamanujanSelberg.G k N).val.map g.c := rfl
  rw [Units.val_one, hb2, adelicScalar_val_eq_diagonal, Matrix.diagonal_map (map_zero g.c), Matrix.diagonal_mul_diagonal]
  simp only [hZ]
  exact Matrix.diagonal_one

end ArtinGaloisProofs.SplitOutsideComparison
