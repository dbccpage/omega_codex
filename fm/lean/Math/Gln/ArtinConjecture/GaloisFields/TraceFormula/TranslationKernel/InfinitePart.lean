import Gln.ArtinConjecture.GaloisFields.TraceFormula.TranslationKernel.ConjugateTransport
import Gln.ArtinConjecture.GaloisFields.TraceFormula.TranslationKernel.PeriodLinearity
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TranslationKernelConjugation
open NumberField IsDedekindDomain DworkFamily.St ArtinGalois.PW ArtinGalois.SliceCentralCharacter ArtinGaloisProofs.ThetaSpectralExpansion

set_option linter.unusedSectionVars false
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k)

theorem bar_mul {N : ℕ} (a b : RamanujanSelberg.G k N) : g.bar (a * b) = g.bar a * g.bar b := by
  unfold GlobalChoices.bar; exact map_mul _ a b

theorem bar_inv {N : ℕ} (a : RamanujanSelberg.G k N) : g.bar a⁻¹ = (g.bar a)⁻¹ := by
  unfold GlobalChoices.bar; exact map_inv _ a

theorem bar_bar {N : ℕ} (a : RamanujanSelberg.G k N) : g.bar (g.bar a) = a := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show g.c (g.c (a.val i j)) = a.val i j
  exact cc g _

theorem act_mem_symmetricSpace₄ {N : ℕ} (s y : RamanujanSelberg.G k N) (hs : g.InAdelicSymmetricSpace s) : g.InAdelicSymmetricSpace (g.act s y) := by
  unfold GlobalChoices.InAdelicSymmetricSpace at hs ⊢
  unfold GlobalChoices.act
  rw [bar_mul, bar_mul, bar_inv, bar_bar]
  calc y⁻¹ * s * g.bar y * ((g.bar y)⁻¹ * g.bar s * y) = y⁻¹ * (s * g.bar s) * y := by group
    _ = 1 := by rw [hs, mul_one, inv_mul_cancel]

def adelicMatrixInfinitePart {N : ℕ} : RamanujanSelberg.G k N →* GL (Fin N) (InfiniteAdeleRing k) :=
  Matrix.GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing k) (FiniteAdeleRing (𝓞 k) k))

theorem adelicMatrixInfinitePart_finiteEmbed {N : ℕ} (u : RamanujanSelberg.Pl k) (Y : GL (Fin N) (u.adicCompletion k)) : adelicMatrixInfinitePart (RamanujanSelberg.finitePlaceEmbedding u Y) = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show ((RamanujanSelberg.finitePlaceEmbedding u Y).val a b).1 = (1 : Matrix (Fin N) (Fin N) (InfiniteAdeleRing k)) a b
  rw [jFin_val, Matrix.one_apply]
  show (if a = b then (1 : RamanujanSelberg.Ad k) else 0).1 + (adeleSingleAtPlace u _).1 = _
  rw [iw_fst_eq_zero, add_zero]
  split_ifs <;> rfl

section comp
variable {N : ℕ} (w : RamanujanSelberg.Pl k) (s x t : RamanujanSelberg.G k N) (Y : GL (Fin N) ((conjOf w).adicCompletion k))

theorem cpt_other (u : RamanujanSelberg.Pl k) (hu : u ≠ w) (hu' : u ≠ conjOf w) :
    ArtinGalois.AutomorphicAnalyticInputs.cpt u (g.act s (x * RamanujanSelberg.finitePlaceEmbedding (conjOf w) Y * t⁻¹)) = ArtinGalois.AutomorphicAnalyticInputs.cpt u (g.act s (x * t⁻¹)) := by
  rw [act_cpt, act_cpt, bar_mul, bar_mul, bar_mul, bar_jFin]
  simp only [map_mul, cpt_jFin' _ _ _ hu, cpt_jFin' _ _ _ hu', mul_one]

theorem cpt_w (hw0 : conjOf w ≠ w) :
    ArtinGalois.AutomorphicAnalyticInputs.cpt w (g.act s (x * RamanujanSelberg.finitePlaceEmbedding (conjOf w) Y * t⁻¹)) =
      (ArtinGalois.AutomorphicAnalyticInputs.cpt w t⁻¹)⁻¹ * (ArtinGalois.AutomorphicAnalyticInputs.cpt w x)⁻¹ * ArtinGalois.AutomorphicAnalyticInputs.cpt w s * ArtinGalois.AutomorphicAnalyticInputs.cpt w (g.bar x) *
        Matrix.GeneralLinearGroup.map (conjugationCompletionEquiv g w).toRingHom Y * ArtinGalois.AutomorphicAnalyticInputs.cpt w (g.bar t⁻¹) := by
  have hw : w ≠ conjOf w := Ne.symm hw0
  rw [act_cpt, bar_mul, bar_mul, bar_jFin]
  simp only [map_mul, cpt_jFin' _ _ _ hw, cpt_jFin_self, mul_one, mul_inv_rev]
  group

theorem adelicMatrixInfinitePart_act_finiteEmbed : adelicMatrixInfinitePart (g.act s (x * RamanujanSelberg.finitePlaceEmbedding (conjOf w) Y * t⁻¹)) = adelicMatrixInfinitePart (g.act s (x * t⁻¹)) := by
  unfold GlobalChoices.act
  rw [bar_mul, bar_mul, bar_jFin, bar_mul]
  simp only [map_mul, map_inv, adelicMatrixInfinitePart_finiteEmbed, mul_one]

theorem infiniteComponent_eq_of_infinitePart_eq {Z Z' : RamanujanSelberg.G k N} (h : adelicMatrixInfinitePart Z = adelicMatrixInfinitePart Z') (w' : InfinitePlace k) : cI w' Z = cI w' Z' := by
  refine Matrix.ext fun a b => ?_
  have e : (Z.val a b).1 = (Z'.val a b).1 := congrArg (fun X : GL (Fin N) (InfiniteAdeleRing k) => X.val a b) h
  unfold cI
  simp only [Matrix.map_apply]
  rw [e]
end comp

theorem list_tsum {ι α : Type} (l : List (ℂ × α)) (F : α → ι → ℂ) (hs : ∀ p ∈ l, Summable (F p.2)) :
    (l.map fun p => p.1 * ∑' s, F p.2 s).sum = ∑' s, (l.map fun p => p.1 * F p.2 s).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hsl : Summable fun s => (l.map fun p => p.1 * F p.2 s).sum := by
      clear ih
      induction l with
      | nil => simp
      | cons q l ih2 =>
        simp only [List.map_cons, List.sum_cons]
        exact ((hs q (by simp)).mul_left q.1).add (ih2 (fun r hr => hs r (by
          rcases List.mem_cons.1 hr with h | h
          · exact List.mem_cons.2 (Or.inl h)
          · exact List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inr h))))))
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun q hq => hs q (List.mem_cons_of_mem _ hq)), ← tsum_mul_left,
      ← ((hs p List.mem_cons_self).mul_left p.1).tsum_add hsl]

theorem list_mul {α : Type} (l : List (ℂ × α)) (K : ℂ) (f : α → ℂ) :
    (l.map fun p => p.1 * (K * f p.2)).sum = K * (l.map fun p => p.1 * f p.2).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem list_zero {α : Type} (l : List (ℂ × α)) (G : α → ℂ) (K : ℂ) (f : α → ℂ)
    (hG : ∀ p ∈ l, p.1 * G p.2 = p.1 * (K * f p.2)) (h0 : (l.map fun p => p.1 * f p.2).sum = 0) :
    (l.map fun p => p.1 * G p.2).sum = 0 := by
  rw [List.map_congr_left hG, list_mul, h0, mul_zero]

end ArtinGaloisProofs.TranslationKernelConjugation
