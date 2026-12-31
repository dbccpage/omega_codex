import Gln.ArtinConjecture.GaloisFields.Heights.WellRoundedCells.ProperDiscontinuity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamCutoff.Exponential
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField Matrix Filter IsDedekindDomain
open scoped Classical
namespace ArtinGaloisProofs.DeRhamCutoffFunction
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison

variable {B : Base} (D : Datum B)

def Gam (U : Subgroup (FiniteAdelicGL₁₁ D)) (r : FiniteAdelicGL₁₁ D) : Subgroup (GL (Fin D.N) D.K) :=
  Subgroup.comap ((MulAut.conj r⁻¹).toMonoidHom.comp (iK D)) U

theorem mem_Gam (U : Subgroup (FiniteAdelicGL₁₁ D)) (r : FiniteAdelicGL₁₁ D) (δ : GL (Fin D.N) D.K) :
    δ ∈ Gam D U r ↔ r⁻¹ * iK D δ * r ∈ U := by
  simp [Gam]

def loc (u : HeightOneSpectrum (𝓞 D.K)) : FiniteAdelicGL₁₁ D →* GL (Fin D.N) (u.adicCompletion D.K) :=
  Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev u)

theorem localComponent_rationalEmbedding (u : HeightOneSpectrum (𝓞 D.K)) (δ : GL (Fin D.N) D.K) :
    loc D u (iK D δ) = Matrix.GeneralLinearGroup.map (algebraMap D.K (u.adicCompletion D.K)) δ := by
  ext a b; rfl

theorem mem_loc {U : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    (hP : IsProd D U Uw) (g : FiniteAdelicGL₁₁ D) (hg : g ∈ U) (u : HeightOneSpectrum (𝓞 D.K)) : loc D u g ∈ Uw u := by
  obtain ⟨h, hh, e⟩ := (hP.1 g).1 hg u
  have : h = loc D u g := Units.ext e
  rwa [← this]

theorem entry_bd {L : Type} [NormedField L] {m : ℕ} (X Y Z : Matrix (Fin m) (Fin m) L) (a b : Fin m) :
    ‖(X * Y * Z) a b‖ ≤ ∑ l, ∑ k, ‖X a k‖ * ‖Y k l‖ * ‖Z l b‖ := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => (norm_sum_le _ _).trans
    (le_of_eq (Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_mul])))

theorem entry_int (u : HeightOneSpectrum (𝓞 D.K)) {m : ℕ} (X Y Z : Matrix (Fin m) (Fin m) (u.adicCompletion D.K))
    (hX : ∀ a b, X a b ∈ u.adicCompletionIntegers D.K) (hY : ∀ a b, Y a b ∈ u.adicCompletionIntegers D.K)
    (hZ : ∀ a b, Z a b ∈ u.adicCompletionIntegers D.K) (a b : Fin m) :
    (X * Y * Z) a b ∈ u.adicCompletionIntegers D.K := by
  simp only [Matrix.mul_apply]
  exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (Subring.sum_mem _ fun k _ =>
    Subring.mul_mem _ (hX a k) (hY k l)) (hZ l b)

theorem norm_le_one_of_mem (u : HeightOneSpectrum (𝓞 D.K)) (x : u.adicCompletion D.K)
    (hx : x ∈ u.adicCompletionIntegers D.K) : ‖x‖ ≤ 1 := by
  have h1 : ArithmeticGroupCohomology.absF u x ≤ 1 := (ArithmeticGroupCohomology.HeightQuadraticForm.absF_le_one_iff u x).2 ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 hx)
  rw [← ArithmeticGroupCohomology.LatticeHeightProductFormula.absF_eq_norm]; exact_mod_cast h1

theorem cpt_bd {m : ℕ} (u : HeightOneSpectrum (𝓞 D.K)) (H : Set (GL (Fin m) (u.adicCompletion D.K)))
    (hH : IsCompact H) : ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ H, ∀ k l, ‖(h : Matrix (Fin m) (Fin m) (u.adicCompletion D.K)) k l‖ ≤ M := by
  obtain ⟨M, hM⟩ := hH.exists_bound_of_continuousOn
    (f := fun h : GL (Fin m) (u.adicCompletion D.K) => ∑ k, ∑ l, ‖(h : Matrix (Fin m) (Fin m) (u.adicCompletion D.K)) k l‖)
    (Continuous.continuousOn (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
      (Units.continuous_val.matrix_elem k l).norm))
  refine ⟨max M 0, le_max_right _ _, fun h hh k l => ?_⟩
  have h1 := hM h hh
  have h2 : ‖(h : Matrix (Fin m) (Fin m) (u.adicCompletion D.K)) k l‖ ≤ ∑ k, ∑ l, ‖(h : Matrix (Fin m) (Fin m) (u.adicCompletion D.K)) k l‖ :=
    (Finset.single_le_sum (f := fun l => ‖(h : Matrix (Fin m) (Fin m) (u.adicCompletion D.K)) k l‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ l)).trans (Finset.single_le_sum (f := fun k => ∑ l, ‖(h : Matrix (Fin m) (Fin m) (u.adicCompletion D.K)) k l‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ k))
  have h3 := Real.le_norm_self (∑ k, ∑ l, ‖(h : Matrix (Fin m) (Fin m) (u.adicCompletion D.K)) k l‖)
  exact le_max_of_le_left (by linarith)

theorem ent_ev (x : FiniteAdeleRing (𝓞 D.K) D.K) :
    ∀ᶠ u in cofinite, AutomorphicRepresentationsGL.ev u x ∈ u.adicCompletionIntegers D.K := x.2

theorem fin_bd {U : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    {S : Set (RamanujanSelberg.Pl D.K)} (hL : Lev D U Uw S) (r : FiniteAdelicGL₁₁ D) :
    ∃ Bf : ℝ, ∀ δ ∈ Gam D U r, ∀ (u : HeightOneSpectrum (𝓞 D.K)) a b,
      ‖algebraMap D.K (u.adicCompletion D.K) ((δ : Matrix (Fin D.N) (Fin D.N) D.K) a b)‖ ≤ Bf := by
  obtain ⟨hP, hS, hKO, hoc, -⟩ := hL
  choose M hM0 hM using fun u : HeightOneSpectrum (𝓞 D.K) =>
    cpt_bd D (m := D.N) u (Uw u : Set (GL (Fin D.N) (u.adicCompletion D.K))) (hoc u).2
  have hgood : ∀ᶠ u in cofinite, ∀ a b, AutomorphicRepresentationsGL.ev u (r.val a b) ∈
      u.adicCompletionIntegers D.K ∧ AutomorphicRepresentationsGL.ev u ((r⁻¹ : FiniteAdelicGL₁₁ D).val a b) ∈
      u.adicCompletionIntegers D.K := by
    simp only [Filter.eventually_all]
    intro a b
    exact (ent_ev D _).and (ent_ev D _)
  set T : Set (HeightOneSpectrum (𝓞 D.K)) := S ∪ {u | ¬ ∀ a b, AutomorphicRepresentationsGL.ev u (r.val a b) ∈
      u.adicCompletionIntegers D.K ∧ AutomorphicRepresentationsGL.ev u ((r⁻¹ : FiniteAdelicGL₁₁ D).val a b) ∈
      u.adicCompletionIntegers D.K} with hTdef
  have hT : T.Finite := hS.union (Filter.eventually_cofinite.1 hgood)
  let C : HeightOneSpectrum (𝓞 D.K) → ℝ := fun u => ∑ a, ∑ b, ∑ l, ∑ k,
    ‖(loc D u r).val a k‖ * M u *
      ‖((loc D u r)⁻¹).val l b‖
  have hC0 : ∀ u, 0 ≤ C u := fun u => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by have := hM0 u; positivity
  refine ⟨1 + ∑ u ∈ hT.toFinset, C u, fun δ hδ u a b => ?_⟩
  have hsum0 : 0 ≤ ∑ u ∈ hT.toFinset, C u := Finset.sum_nonneg fun u _ => hC0 u
  have hmem : loc D u (r⁻¹ * iK D δ * r) ∈ Uw u := mem_loc D hP _ ((mem_Gam D U r δ).1 hδ) u
  set h := loc D u (r⁻¹ * iK D δ * r) with hh
  have e : Matrix.GeneralLinearGroup.map (algebraMap D.K (u.adicCompletion D.K)) δ =
      loc D u r * h * (loc D u r)⁻¹ := by
    rw [hh, map_mul, map_mul, map_inv, localComponent_rationalEmbedding]; group
  have e2 : algebraMap D.K (u.adicCompletion D.K) ((δ : Matrix (Fin D.N) (Fin D.N) D.K) a b) =
      ((loc D u r).val * h.val *
        ((loc D u r)⁻¹).val) a b := by
    rw [← Units.val_mul, ← Units.val_mul, ← e]; rfl
  rw [e2]
  by_cases hu : u ∈ T
  · refine (entry_bd _ _ _ a b).trans ?_
    have h1 : ∑ l, ∑ k, ‖(loc D u r).val a k‖ *
        ‖h.val k l‖ *
        ‖((loc D u r)⁻¹).val l b‖ ≤ C u := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun b => ∑ l, ∑ k,
        ‖(loc D u r).val a k‖ * M u *
          ‖((loc D u r)⁻¹).val l b‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by have := hM0 u; positivity)
        (Finset.mem_univ b) |>.trans (Finset.single_le_sum (f := fun a => ∑ b, ∑ l, ∑ k,
        ‖(loc D u r).val a k‖ * M u *
          ‖((loc D u r)⁻¹).val l b‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          have := hM0 u; positivity) (Finset.mem_univ a)))
      refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ => ?_
      have := hM u h hmem k l
      gcongr
    have h2 : C u ≤ ∑ u ∈ hT.toFinset, C u :=
      Finset.single_le_sum (f := C) (fun u _ => hC0 u) (hT.mem_toFinset.2 hu)
    linarith
  · have hS' : u ∉ S := fun h' => hu (Or.inl h')
    have hr : ∀ a b, AutomorphicRepresentationsGL.ev u (r.val a b) ∈ u.adicCompletionIntegers D.K ∧
        AutomorphicRepresentationsGL.ev u ((r⁻¹ : FiniteAdelicGL₁₁ D).val a b) ∈ u.adicCompletionIntegers D.K := by
      by_contra hc; exact hu (Or.inr hc)
    have hk : h ∈ RamanujanSelberg.KO u D.N := hKO u hS' ▸ hmem
    obtain ⟨h', hh'⟩ := hk
    have hint : ∀ k l, h.val k l ∈ u.adicCompletionIntegers D.K := fun k l => by
      rw [← hh']; exact (h'.val k l).2
    refine (norm_le_one_of_mem D u _ (entry_int D u _ _ _ (fun a b => (hr a b).1) hint ?_ a b)).trans (by linarith)
    intro l b'
    rw [← map_inv]; exact (hr l b').2

variable (j : DworkFamily.St.Qb →+* ℂ)

def ArchimedeanCoordinateHom₂ : GL (Fin D.N) D.K →* (EmbeddingsInPhi D j → GL (Fin D.N) ℂ) :=
  MonoidHom.pi fun t => Matrix.GeneralLinearGroup.map (t.1 : D.K →+* ℂ)

theorem gam_fin {U : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    {S : Set (RamanujanSelberg.Pl D.K)} (hL : Lev D U Uw S) (r : FiniteAdelicGL₁₁ D) (R : ℝ) :
    {δ | δ ∈ Gam D U r ∧ ∀ t a b, ‖((ArchimedeanCoordinateHom₂ D j δ t : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) a b‖ ≤ R}.Finite := by
  haveI : IsTotallyComplex D.K := ⟨fun w => isComplex D j w⟩
  obtain ⟨Bf, hBf⟩ := fin_bd D hL r
  have hS : (Set.univ.pi fun _ : Fin D.N => Set.univ.pi fun _ : Fin D.N =>
      {x : D.K | (∀ u : AdelicSymplecticBasics.Pl D.K, (ArithmeticGroupCohomology.absF u (algebraMap D.K (AdelicSymplecticBasics.Fv D.K u) x) : ℝ) ≤ max Bf R) ∧
        ∀ w : AutomorphicRepresentationsGL.CP D.K, ‖AutomorphicRepresentationsGL.coE w x‖ ≤ max Bf R}).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => ArtinGaloisProofs.AdelicLocalFiniteness.finite_setOf_bounded_at_all_places₂ (max Bf R)
  refine (hS.preimage (f := fun γ : GL (Fin D.N) D.K => fun i k => γ.val i k) ?_).subset ?_
  · intro a _ b _ h
    exact Units.ext (Matrix.ext fun i k => congrFun (congrFun h i) k)
  · rintro γ ⟨hγ, hR⟩
    refine fun i _ k _ => ⟨fun u => ?_, fun w => ?_⟩
    · rw [ArithmeticGroupCohomology.LatticeHeightProductFormula.absF_eq_norm]; exact (hBf γ hγ u i k).trans (le_max_left _ _)
    · rcases one_of D j w.1.embedding with h | h
      · have := hR ⟨w.1.embedding, h⟩ i k
        exact this.trans (le_max_right _ _)
      · have := hR ⟨cj D w.1.embedding, h⟩ i k
        have e : ‖((ArchimedeanCoordinateHom₂ D j γ ⟨cj D w.1.embedding, h⟩ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) i k‖ =
            ‖AutomorphicRepresentationsGL.coE w (γ.val i k)‖ := by
          show ‖(starRingEnd ℂ) (w.1.embedding (γ.val i k))‖ = _
          rw [Complex.norm_conj]; rfl
        rw [e] at this
        exact this.trans (le_max_right _ _)

end ArtinGaloisProofs.DeRhamCutoffFunction
