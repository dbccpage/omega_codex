import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorisation.LocalSupport
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix IsDedekindDomain
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LocalOrbitalIntegrals
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Fg ArtinGalois.AutomorphicHeckeAnalysis.SupportNonzeroScalar ArtinGalois.PW DworkFamily.St ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L8
variable {k : Fld} [NumberField k] [IsCMField k]

theorem superdiagonalEntrySum_map {N : ℕ} {A B : Type*} [AddCommMonoid A] [AddCommMonoid B] (f : A →+ B) (y : QL.Tri N → A) :
    superdiagonalEntrySum (fun p => f (y p)) = f (superdiagonalEntrySum y) := by
  unfold superdiagonalEntrySum
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem sum_tri {N : ℕ} {A : Type*} [AddCommMonoid A] (b : QL.Tri N → A) :
    (∑ p : QL.Tri N, if p.1.1.val + 1 = p.1.2.val then b p else 0) = superdiagonalEntrySum b := by
  let G : Fin N × Fin N → A := fun q => if h : q.1.val + 1 = q.2.val then
    b ⟨q, show q.1 < q.2 by rw [Fin.lt_def]; omega⟩ else 0
  have h1 : (∑ p : QL.Tri N, if p.1.1.val + 1 = p.1.2.val then b p else 0) = ∑ p : QL.Tri N, G p.1 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [G]
    split_ifs <;> rfl
  have h2 : superdiagonalEntrySum b = ∑ q : Fin N × Fin N, G q := by
    rw [superdiagonalEntrySum, ← Fintype.sum_prod_type']
  have h3 : ∑ q : {q : Fin N × Fin N // ¬ q.1 < q.2}, G q.1 = 0 := by
    refine Finset.sum_eq_zero fun q _ => ?_
    simp only [G]
    rw [dif_neg]; intro h; exact q.2 (by rw [Fin.lt_def]; omega)
  rw [h1, h2, ← Fintype.sum_subtype_add_sum_subtype (fun q : Fin N × Fin N => q.1 < q.2) G, h3, add_zero]

def fv (g : GlobalChoices k) (n : ℕ) (D : FiniteLocalData g n) (v : (places k).V) (x : QL.Tri (2 * n + 1) → RamanujanSelberg.Ad k) : ℂ :=
  loc g n D v (g.act 1 (ux x)) * ((g.Z (2 * n + 1)).χ (ux x) : ℂ)⁻¹

def fI (g : GlobalChoices k) {N : ℕ} (Φa : RamanujanSelberg.G k N → ℂ) (x : QL.Tri N → RamanujanSelberg.Ad k) : ℂ :=
  Φa (g.act 1 (ux x)) * ((g.Z N).χ (ux x) : ℂ)⁻¹

theorem circ_inv (z : Circle) : ((z : ℂ))⁻¹ = conj (z : ℂ) := by
  rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]

theorem singleAdele_add (w : RamanujanSelberg.Pl k) (a b : w.adicCompletion k) : singleTerm₂ w (a + b) = singleTerm₂ w a + singleTerm₂ w b := by
  refine ad_ext (by rw [fst_add', singleAdele_fst, singleAdele_fst, singleAdele_fst, add_zero]) ?_
  apply RestrictedProduct.ext; intro w'
  show (singleTerm₂ w (a + b)).2 w' = (singleTerm₂ w a).2 w' + (singleTerm₂ w b).2 w'
  by_cases h : w' = w
  · subst h; rw [singleAdele_snd_self, singleAdele_snd_self, singleAdele_snd_self]
  · rw [singleAdele_snd_of_ne _ h, singleAdele_snd_of_ne _ h, singleAdele_snd_of_ne _ h, add_zero]

theorem singleAdele_zero (w : RamanujanSelberg.Pl k) : singleTerm₂ w 0 = 0 := by
  have := singleAdele_add w 0 0
  rw [add_zero] at this
  have h2 : singleTerm₂ w 0 + singleTerm₂ w 0 - singleTerm₂ w 0 = singleTerm₂ w 0 - singleTerm₂ w 0 := by rw [← this]
  rwa [add_sub_cancel_right, sub_self] at h2

def singleAdeleSubConj (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) : w.adicCompletion k →+ RamanujanSelberg.Ad k where
  toFun t := singleTerm₂ w t - g.c (singleTerm₂ w t)
  map_zero' := by rw [singleAdele_zero, map_zero, sub_zero]
  map_add' a b := by rw [singleAdele_add, map_add]; abel

theorem localFactor_eq_of_split (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {n : ℕ} (D : FiniteLocalData g n) (v : (places k).V) (h : (places k).split v)
    (y : QL.Tri (2 * n + 1) → (g.Qs v h).x.K) :
    fv g n D v (fun a => singleTerm₂ (g.Qs v h).w (y a) - g.c (singleTerm₂ (g.Qs v h).w (y a))) =
      D.Φs v h ((QL.uT0 y)⁻¹ * QL.uT0 (-y)) *
        conj ((((g.Qs v h).D.ψ (superdiagonalEntrySum y) * (g.Qs v h).D.ψ (superdiagonalEntrySum y) : Circle)) : ℂ) := by
  set w := (g.Qs v h).w with hwdef
  have hw : w = v.1 := (g.hs v h).1
  have hcj : conjOf w ≠ w := by rw [hw]; exact h
  have h0 : ∀ t : w.adicCompletion k, (g.c (singleTerm₂ w t)).2 w = 0 := fun t => by
    rw [tau_spec hC g, singleAdele_snd_of_ne _ hcj, map_zero]
  have h1 : ∀ a, (singleTerm₂ w (y a) - g.c (singleTerm₂ w (y a))).2 w = y a := fun a => by
    rw [snd_sub']; show (singleTerm₂ w (y a)).2 w - (g.c (singleTerm₂ w (y a))).2 w = _; rw [singleAdele_snd_self, h0, sub_zero]
  have h2 : ∀ a, (g.c (singleTerm₂ w (y a) - g.c (singleTerm₂ w (y a)))).2 w = -(y a) := fun a => by
    rw [map_sub, cc hC g, snd_sub']; show (g.c (singleTerm₂ w (y a))).2 w - (singleTerm₂ w (y a)).2 w = _; rw [singleAdele_snd_self, h0, zero_sub]
  unfold fv loc
  rw [dif_pos h, character_unipotentOfEntries]
  have hP : (cpt w (g.act 1 (ux fun a => singleTerm₂ w (y a) - g.c (singleTerm₂ w (y a))))).val = (QL.uT0 y)⁻¹ * QL.uT0 (-y) := by
    rw [cpt_act]
    have hA : (fun i j hh => (singleTerm₂ w (y ⟨(i, j), hh⟩) - g.c (singleTerm₂ w (y ⟨(i, j), hh⟩))).2 w) =
        (fun i j hh => y ⟨(i, j), hh⟩) := by funext i j hh; exact h1 _
    have hB : (fun i j hh => (g.c (singleTerm₂ w (y ⟨(i, j), hh⟩) - g.c (singleTerm₂ w (y ⟨(i, j), hh⟩)))).2 w) =
        (fun i j hh => (-y) ⟨(i, j), hh⟩) := by funext i j hh; exact h2 _
    rw [hA, hB]; rfl
  rw [hP]
  congr 1
  have hs : superdiagonalEntrySum (fun a => singleTerm₂ w (y a) - g.c (singleTerm₂ w (y a))) = singleAdeleSubConj g w (superdiagonalEntrySum y) :=
    superdiagonalEntrySum_map (singleAdeleSubConj g w) y
  rw [hs, ← circ_inv]
  congr 1
  show (g.ψ (singleTerm₂ w (superdiagonalEntrySum y) - g.c (singleTerm₂ w (superdiagonalEntrySum y))) : ℂ) = _
  rw [AddChar.map_sub_eq_div, psi_c g hC, div_inv_eq_mul]
  have hψ : g.ψ (singleTerm₂ w (superdiagonalEntrySum y)) = (g.Qs v h).D.ψ (superdiagonalEntrySum y) := ((g.hs v h).2.2.2 (superdiagonalEntrySum y)).symm
  rw [hψ]

theorem localFactor_eq_of_inert (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {n : ℕ} (D : FiniteLocalData g n) (v : (places k).V)
    (h : ¬ (places k).split v) (b : QL.Tri (2 * n + 1) → (g.Qi v h).y.K) :
    fv g n D v (fun a => singleTerm₂ (g.Qi v h).w ((g.Qi v h).δv * (g.Qi v h).e.f (b a))) =
      D.Φi v h ((g.Qi v h).act 1 ((g.Qi v h).unipotentQuotientRepresentative b * (1 : (g.Qi v h).x.G (2 * n + 1)).val)) *
        conj ((g.Qi v h).inertBaseUnipotentCharacter b : ℂ) := by
  have hcl := (conjLoc hC k g).2.2.2.1 v h
  have h2 : ∀ t : (g.Qi v h).w.adicCompletion k, (g.c (singleTerm₂ (g.Qi v h).w t)).2 (g.Qi v h).w = (g.Qi v h).σ t := fun t => by
    rw [hcl, singleAdele_snd_self]
  unfold fv loc
  rw [dif_neg h, character_unipotentOfEntries]
  have hP : (cpt (g.Qi v h).w (g.act 1 (ux fun a => singleTerm₂ (g.Qi v h).w ((g.Qi v h).δv * (g.Qi v h).e.f (b a))))).val =
      (g.Qi v h).act 1 ((g.Qi v h).unipotentQuotientRepresentative b * (1 : (g.Qi v h).x.G (2 * n + 1)).val) := by
    rw [cpt_act]
    have hA : (fun i j hh => (singleTerm₂ (g.Qi v h).w ((g.Qi v h).δv * (g.Qi v h).e.f (b ⟨(i, j), hh⟩))).2 (g.Qi v h).w) =
        (fun i j hh => (g.Qi v h).δv * (g.Qi v h).e.f (b ⟨(i, j), hh⟩)) := by funext i j hh; exact singleAdele_snd_self _ _
    have hB : (fun i j hh => (g.c (singleTerm₂ (g.Qi v h).w ((g.Qi v h).δv * (g.Qi v h).e.f (b ⟨(i, j), hh⟩)))).2 (g.Qi v h).w) =
        (fun i j hh => (g.Qi v h).σ ((g.Qi v h).δv * (g.Qi v h).e.f (b ⟨(i, j), hh⟩))) := by funext i j hh; exact h2 _
    rw [hA, hB]
    unfold QL.act QL.entrywiseConjugate
    rw [Units.val_one, Matrix.mul_one, Matrix.mul_one]
    have hU : (g.Qi v h).unipotentQuotientRepresentative b = UnitriangularOfEntries₂ fun i j hh => (g.Qi v h).δv * (g.Qi v h).e.f (b ⟨(i, j), hh⟩) := rfl
    rw [hU, show (UnitriangularOfEntries₂ fun i j hh => (g.Qi v h).δv * (g.Qi v h).e.f (b ⟨(i, j), hh⟩)).map (g.Qi v h).σ =
      (UnitriangularOfEntries₂ fun i j hh => (g.Qi v h).δv * (g.Qi v h).e.f (b ⟨(i, j), hh⟩)).map ((g.Qi v h).σ : (g.Qi v h).x.K →+* (g.Qi v h).x.K) from rfl, map_unitriangularOfEntries]
    rfl
  rw [hP]
  congr 1
  let f : (g.Qi v h).y.K →+ RamanujanSelberg.Ad k :=
    { toFun := fun t => singleTerm₂ (g.Qi v h).w ((g.Qi v h).δv * (g.Qi v h).e.f t)
      map_zero' := by rw [map_zero, mul_zero, singleAdele_zero]
      map_add' := fun a b => by rw [map_add, mul_add, singleAdele_add] }
  have hs : superdiagonalEntrySum (fun a => singleTerm₂ (g.Qi v h).w ((g.Qi v h).δv * (g.Qi v h).e.f (b a))) = f (superdiagonalEntrySum b) := superdiagonalEntrySum_map f b
  rw [hs, circ_inv]
  congr 2
  show g.ψ (singleTerm₂ (g.Qi v h).w ((g.Qi v h).δv * (g.Qi v h).e.f (superdiagonalEntrySum b))) =
    (g.Qi v h).Dy.ψ (∑ p : QL.Tri (2 * n + 1), if p.1.1.val + 1 = p.1.2.val then b p else 0)
  have hψ : g.ψ (singleTerm₂ (g.Qi v h).w ((g.Qi v h).δv * (g.Qi v h).e.f (superdiagonalEntrySum b))) = (g.Qi v h).Dx.ψ ((g.Qi v h).δv * (g.Qi v h).e.f (superdiagonalEntrySum b)) :=
    ((g.hi v h).2.2.2 _).symm
  rw [hψ, sum_tri]
  exact ((g.Qi v h).psiF (superdiagonalEntrySum b)).symm

end ArtinGaloisProofs.LocalOrbitalIntegrals
