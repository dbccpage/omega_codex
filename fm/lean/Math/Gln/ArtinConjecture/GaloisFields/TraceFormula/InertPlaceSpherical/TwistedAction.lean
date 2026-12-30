import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertPlaceSpherical.LocalComponent
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertOutsideComparison
open DworkFamily.St ArtinGalois.PW ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {k : Fld} [NumberField k] [IsCMField k]

theorem jFin_val {N : ℕ} (w : RamanujanSelberg.Pl k) (x : GL (Fin N) (w.adicCompletion k)) :
    (RamanujanSelberg.finitePlaceEmbedding w x).val = 1 + (x.val - 1).map (io w) := rfl

theorem one_snd {N : ℕ} (i j : Fin N) (w : RamanujanSelberg.Pl k) :
    ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).2 w = (1 : Matrix (Fin N) (Fin N) (w.adicCompletion k)) i j := by
  rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> rfl

theorem one_fst {N : ℕ} (i j : Fin N) :
    ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).1 = if i = j then 1 else 0 := by
  rw [Matrix.one_apply]; split_ifs <;> rfl

theorem cpt_jFin_same {N : ℕ} (w : RamanujanSelberg.Pl k) (x : GL (Fin N) (w.adicCompletion k)) : cpt w (RamanujanSelberg.finitePlaceEmbedding w x) = x := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show ((RamanujanSelberg.finitePlaceEmbedding w x).val i j).2 w = x.val i j
  rw [jFin_val, Matrix.add_apply, snd_add, Matrix.map_apply, localEmbedding_apply_self₂, one_snd, Matrix.sub_apply]
  ring

theorem cpt_jFin_ne {N : ℕ} {w w' : RamanujanSelberg.Pl k} (h : w' ≠ w) (x : GL (Fin N) (w.adicCompletion k)) :
    cpt w' (RamanujanSelberg.finitePlaceEmbedding w x) = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show ((RamanujanSelberg.finitePlaceEmbedding w x).val i j).2 w' = (1 : Matrix (Fin N) (Fin N) (w'.adicCompletion k)) i j
  rw [jFin_val, Matrix.add_apply, snd_add, Matrix.map_apply, localEmbedding_apply_of_ne h, one_snd, add_zero]

theorem jFin_fst {N : ℕ} (w : RamanujanSelberg.Pl k) (x : GL (Fin N) (w.adicCompletion k)) (a b : Fin N) :
    ((RamanujanSelberg.finitePlaceEmbedding w x).val a b).1 = if a = b then 1 else 0 := by
  rw [jFin_val, Matrix.add_apply, fst_add, Matrix.map_apply, localEmbedding_fst, add_zero, one_fst]

theorem hecke_cpt {N : ℕ} (w : RamanujanSelberg.Pl k) (l : List (GL (Fin N) (w.adicCompletion k)))
    (Gf : GL (Fin N) (w.adicCompletion k) → ℂ) :
    (l.map fun x => (⟨w, x⟩ : Σ w' : RamanujanSelberg.Pl k, GL (Fin N) (w'.adicCompletion k))).foldr
      (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => Gf (cpt w x)) =
      fun x => (l.foldr (fun x F => ArtinGalois.AutomorphicHeckeAnalysis.Sx.hkLoc w x F) Gf) (cpt w x) := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    funext x
    unfold RamanujanSelberg.hecke ArtinGalois.AutomorphicHeckeAnalysis.Sx.hkLoc
    simp only [map_mul, cpt_jFin_same]

theorem det_int {r : ℕ} (w : RamanujanSelberg.Pl k) (M : Matrix (Fin r) (Fin r) (w.adicCompletion k)) (h : ∀ i j, ‖M i j‖ ≤ 1) :
    ‖M.det‖ ≤ 1 := by
  let M0 : Matrix (Fin r) (Fin r) (w.adicCompletionIntegers k) := fun i j =>
    ⟨M i j, (HeightOneSpectrum.mem_adicCompletionIntegers ..).mpr ((norm_le_one_iff' w _).mp (h i j))⟩
  have hM : (w.adicCompletionIntegers k).subtype.mapMatrix M0 = M := by ext i j; rfl
  have hdet : ((M0.det : w.adicCompletionIntegers k) : w.adicCompletion k) = M.det := by
    rw [← hM, ← RingHom.map_det]; rfl
  rw [← hdet]
  exact (norm_le_one_iff' w _).mpr ((HeightOneSpectrum.mem_adicCompletionIntegers ..).mp (M0.det).2)

theorem scalarGL_one₄ (N : ℕ) : (RamanujanSelberg.blockScalarDiagonal (n := N) N (1 : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.G k N) = 1 := by
  refine Units.ext ?_
  show Matrix.diagonal (fun a : Fin N => if a.val < N then ((1 : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.Ad k) else 1) = 1
  simp

theorem norm_absNorm_pow_le_zpow_neg (w : RamanujanSelberg.Pl k) (a : ℕ) :
    ‖((Ideal.absNorm w.asIdeal ^ a : ℕ) : w.adicCompletion k)‖ ≤ ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ (-(a : ℤ)) := by
  rw [Nat.cast_pow, norm_pow, _root_.zpow_neg, zpow_natCast, ← inv_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_q_le w) a

section glob
variable (g : GlobalChoices k) (hinv : ∀ x, g.c (g.c x) = x)
include hinv

theorem inS_act {N : ℕ} (s x : RamanujanSelberg.G k N) (hs : g.InAdelicSymmetricSpace s) : g.InAdelicSymmetricSpace (g.act s x) := by
  unfold GlobalChoices.InAdelicSymmetricSpace GlobalChoices.act at *
  have hb : Matrix.GeneralLinearGroup.map g.c.toRingHom (Matrix.GeneralLinearGroup.map g.c.toRingHom x) = x :=
    Units.ext (Matrix.ext fun i j => hinv _)
  have hbar : g.bar (x⁻¹ * s * g.bar x) = (g.bar x)⁻¹ * g.bar s * x := by
    unfold GlobalChoices.bar; rw [map_mul, map_mul, map_inv, hb]
  rw [hbar]
  calc x⁻¹ * s * g.bar x * ((g.bar x)⁻¹ * g.bar s * x) = x⁻¹ * (s * g.bar s) * x := by group
    _ = 1 := by rw [hs]; group

end glob
end ArtinGaloisProofs.InertOutsideComparison
