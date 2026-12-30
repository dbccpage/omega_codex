import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.CosetRepresentatives
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitPlaceSpherical.HeckeIdentity
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.SplitOutsideComparison
open ArtinGalois.PW ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.EllipticWhittakerLocal

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem adelicBounds_of_splitLocalBounds_above (g : GlobalChoices k) (n : ℕ) (v : (places k).V) (w : RamanujanSelberg.Pl k) (hvw : w = v.1) (hw : conjOf w ≠ w)
    (Φν : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) (B : ℝ) (a : ℕ) (y : ℕ → ℝ)
    (hP : SplitLocalBounds (x := LocalCorrespondence.lf w) Φν B a y) : LocalFactorBounds n g (fun s => Φν (cpt w s).val) v B a y := by
  subst hvw
  exact adelicBounds_of_splitLocalBounds g n v hw Φν B a y hP

theorem corner_cl' (g : GlobalChoices k) (n : ℕ) (v : (places k).V) (w : RamanujanSelberg.Pl k) (hvw : w = v.1) (hw : conjOf w ≠ w)
    (Φ0 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) (r b : ℕ)
    (hC : CornerLoc (x := LocalCorrespondence.lf w) Φ0 r b) : CornerInv n g (fun s => Φ0 (cpt w s).val) v r b := by
  subst hvw
  exact corner_cl g n v hw Φ0 r b hC

theorem unit_cl' (g : GlobalChoices k) (n : ℕ) (v : (places k).V) (w : RamanujanSelberg.Pl k) (hvw : w = v.1)
    (Φν : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) :
    (∀ s, IsPrincipalCongruent (x := LocalCorrespondence.lf w) s 0 → Φν s = 1) → ∀ s : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s →
      cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → Φν (cpt w s).val = 1 := by
  subst hvw
  exact unit_cl g n v Φν

theorem trans_cl' (g : GlobalChoices k) (n : ℕ) (v : (places k).V) (w : RamanujanSelberg.Pl k) (hvw : w = v.1) (hw : conjOf w ≠ w)
    (t : RamanujanSelberg.G k (2 * n + 1)) (Φ0 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ)
    (hT : ∀ s (x₁ x₂ : GL (Fin (2 * n + 1)) (w.adicCompletion k)), x₁ ∈ RamanujanSelberg.KO w _ → x₂ ∈ RamanujanSelberg.KO w _ →
      Φ0 ((cpt w t * x₁ * (cpt w t)⁻¹).val⁻¹ * s *
        (io g w (cpt (conjOf w) t) * x₂ * (io g w (cpt (conjOf w) t))⁻¹).val) = Φ0 s) :
    ∀ s, g.InAdelicSymmetricSpace s → ∀ u ∈ above v, ∀ x ∈ RamanujanSelberg.KO u _,
      Φ0 (cpt w (g.act s (t * RamanujanSelberg.finitePlaceEmbedding u x * t⁻¹))).val = Φ0 (cpt w s).val := by
  subst hvw
  exact trans_cl g n v hw t Φ0 hT

theorem phi0_cl' (g : GlobalChoices k) (n : ℕ) (v : (places k).V) (w : RamanujanSelberg.Pl k) (hvw : w = v.1) (hw : conjOf w ≠ w)
    (t : RamanujanSelberg.G k (2 * n + 1)) (t₁ : GL (Fin (2 * n + 1)) (w.adicCompletion k)) (c : ℂ)
    (Φ0 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ)
    (h1 : cpt w t = t₁) (h2 : io g w (cpt (conjOf w) t) = t₁)
    (ω : (w.adicCompletion k)ˣ →* ℂˣ) (hω : ∀ a : (w.adicCompletion k)ˣ, ‖(a : w.adicCompletion k)‖ = 1 → ω a = 1)
    (hΦ : ∀ s, Φ0 s = c * if hz : ∃ z : (w.adicCompletion k)ˣ, IsPrincipalCongruent (x := LocalCorrespondence.lf w)
      ((z : w.adicCompletion k)⁻¹ • ((t₁⁻¹ : GL (Fin (2 * n + 1)) (w.adicCompletion k)).val * s * t₁.val)) 0
      then (ω hz.choose : ℂ) else 0)
    (s : RamanujanSelberg.G k (2 * n + 1)) (hs : g.InAdelicSymmetricSpace s) :
    (cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → Φ0 (cpt w (g.act s t⁻¹)).val = c) ∧
    (Φ0 (cpt w (g.act s t⁻¹)).val ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
      cpt v.1 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO v.1 _ ∧
      cpt (conjOf v.1) (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO (conjOf v.1) _) := by
  subst hvw
  exact sphericalUnit_spec g _ hw (by omega) t t₁ c Φ0 h1 h2 ω hω hΦ s hs

end ArtinGaloisProofs.SplitOutsideComparison

open ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.PW ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGaloisProofs.SplitOutsideComparison in
theorem ArtinGalois.AutomorphicHeckeAnalysis.Sy3.comparisonCompactOfUnimodular_holds : ArtinGalois.AutomorphicHeckeAnalysis.Sy3.ComparisonCompactOfUnimodular := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sy3.ComparisonCompactOfUnimodular ArtinGalois.AutomorphicHeckeAnalysis.ComparisonMaximalCompact.ComparisonOutsideSplitCompact
  intro _ _ _ _ _ k _ _ _ g n v h
  obtain ⟨hw, -⟩ := g.hs v h
  have hsp : conjOf (g.Qs v h).w ≠ (g.Qs v h).w := by rw [hw]; exact h
  refine ⟨io g (g.Qs v h).w, fun a x => lam_eq g _ a x, fun t₁ hd => ?_,
    fun t t₁ c Φ0 h1 h2 ω hω hΦ s hs => phi0_cl' g n v _ hw hsp t t₁ c Φ0 h1 h2 ω hω hΦ s hs,
    fun t Φ0 Φν => ⟨fun B a y hP => adelicBounds_of_splitLocalBounds_above g n v _ hw hsp Φν B a y hP,
      fun r b hC => corner_cl' g n v _ hw hsp Φ0 r b hC, unit_cl' g n v _ hw Φν,
      fun hT => trans_cl' g n v _ hw hsp t Φ0 hT,
      fun _ J c l hν s _ => hecke_cl g _ hsp t Φ0 Φν ‹_› J c l hν s⟩⟩
  obtain ⟨tv, e1, e2, e3, e4, e5, e6, e7⟩ := exists_diagonal_bar_invariant_translation g _ hsp t₁ hd
  refine ⟨tv, fun u hu => e1 u ?_ ?_, e2, e3, e4, e5, e6, e7⟩
  · rw [hw]; exact (not_ab hu).1
  · rw [hw]; exact (not_ab hu).2
