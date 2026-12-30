import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.UniformThetaBounds
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.ArchimedeanRegularity
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaRegularity
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

section
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem der_left (l : List (LieAlgebraBasisIndex k N)) (f : RamanujanSelberg.G k N → ℂ) (y : RamanujanSelberg.G k N) :
    (der l fun x => f (y * x)) = fun x => der l f (y * x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext x
    show RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l fun x => f (y * x)) x = RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l f) (y * x)
    rw [ih]; unfold RamanujanSelberg.lie; simp only [mul_assoc]

theorem der_mul_of_jC_invariant (l : List (LieAlgebraBasisIndex k N)) (A B : RamanujanSelberg.G k N → ℂ)
    (hB : ∀ x (w : InfinitePlace k) (h : GL (Fin N) ℂ), B (x * complexPlaceInclusion₂ w h) = B x) : der l (A * B) = der l A * B := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext x
    show RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l (A * B)) x = RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l A) x * B x
    rw [ih]; unfold RamanujanSelberg.lie; simp only [Pi.mul_apply, hB]
    exact deriv_mul_const_field _

theorem bar_mul (g : GlobalChoices k) (x y : RamanujanSelberg.G k N) : g.bar (x * y) = g.bar x * g.bar y := by
  simp [GlobalChoices.bar]

theorem bar_inv (g : GlobalChoices k) (x : RamanujanSelberg.G k N) : g.bar x⁻¹ = (g.bar x)⁻¹ := by
  simp [GlobalChoices.bar]

theorem bar_bar (hcs : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (x : RamanujanSelberg.G k N) : g.bar (g.bar x) = x := by
  have h := (hcs k g.c g.hc).1
  ext i j
  simp [GlobalChoices.bar, h]

theorem act_mul (g : GlobalChoices k) (s y x : RamanujanSelberg.G k N) : g.act s (y * x) = g.act (g.act s y) x := by
  simp only [GlobalChoices.act, bar_mul, mul_inv_rev]; group

theorem symmetricSpace_act_mem_of_standardConj (hcs : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {s : RamanujanSelberg.G k N} (hs : g.InAdelicSymmetricSpace s) (y : RamanujanSelberg.G k N) :
    g.InAdelicSymmetricSpace (g.act s y) := by
  unfold GlobalChoices.InAdelicSymmetricSpace at *
  simp only [GlobalChoices.act, bar_mul, bar_inv, bar_bar hcs]
  calc y⁻¹ * s * g.bar y * ((g.bar y)⁻¹ * g.bar s * y) = y⁻¹ * (s * g.bar s) * y := by group
    _ = 1 := by rw [hs]; group
end

section
variable {k : Fld} [NumberField k] {N : ℕ}

def fp : RamanujanSelberg.G k N →* GL (Fin N) (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) := Matrix.GeneralLinearGroup.map
  { toFun := fun a => a.2, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }

theorem fp_apply (x : RamanujanSelberg.G k N) (i j : Fin N) : (fp x).val i j = (x.val i j).2 := rfl

theorem fp_eq {x y : RamanujanSelberg.G k N} : fp x = fp y ↔ ∀ i j, (x.val i j).2 = (y.val i j).2 := by
  constructor
  · intro h i j; rw [← fp_apply, ← fp_apply, h]
  · intro h; ext i j; rw [fp_apply, fp_apply, h]

variable [IsCMField k]
theorem c_fin (hcs : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {x x' : RamanujanSelberg.Ad k} (h : x.2 = x'.2) : (g.c x).2 = (g.c x').2 := by
  have hsub : ∀ a b : RamanujanSelberg.Ad k, (a - b).2 = a.2 - b.2 := fun a b => rfl
  have h0 : (g.c (x - x')).2 = 0 := by
    apply RestrictedProduct.ext
    intro w
    have := (hcs k g.c g.hc).2 (x - x') w
    have h1 : (x - x').2 = 0 := by rw [hsub, h, sub_self]
    rw [h1] at this
    exact norm_eq_zero.mp (this.trans (norm_eq_zero.mpr rfl))
  rw [map_sub, hsub, sub_eq_zero] at h0
  exact h0

theorem fp_bar (hcs : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {x y : RamanujanSelberg.G k N} (h : fp x = fp y) : fp (g.bar x) = fp (g.bar y) := by
  rw [fp_eq] at h ⊢
  intro i j
  exact c_fin hcs g (h i j)

theorem fp_act (hcs : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (s : RamanujanSelberg.G k N) {x y : RamanujanSelberg.G k N} (h : fp x = fp y) :
    fp (g.act s x) = fp (g.act s y) := by
  simp only [GlobalChoices.act, map_mul, map_inv, h, fp_bar hcs g h]

theorem finitePart_mul_complexPlaceEmbedding (x : RamanujanSelberg.G k N) (w : InfinitePlace k) (h : GL (Fin N) ℂ) : fp (x * complexPlaceInclusion₂ w h) = fp x := by
  rw [map_mul]
  have : fp (complexPlaceInclusion₂ w h : RamanujanSelberg.G k N) = 1 := by
    apply Units.ext; apply Matrix.ext; intro i j
    rw [fp_apply]
    by_cases hij : i = j
    · subst hij; simp [complexPlaceInclusion₂, RamanujanSelberg.infinitePlaceEmbedding, RamanujanSelberg.emb]
      change (1 : RamanujanSelberg.Ad k).2 + (0 - 0) = 1
      rw [sub_self, add_zero]; rfl
    · simp [complexPlaceInclusion₂, RamanujanSelberg.infinitePlaceEmbedding, RamanujanSelberg.emb, hij]; rfl
  rw [this, mul_one]

theorem cpt_of_fp {x y : RamanujanSelberg.G k N} (h : fp x = fp y) (w : RamanujanSelberg.Pl k) : cpt w x = cpt w y := by
  rw [fp_eq] at h
  apply Units.ext; apply Matrix.ext; intro i j
  show (x.val i j).2 w = (y.val i j).2 w
  rw [h i j]
end

section
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

def ψw (w : InfinitePlace k) : RamanujanSelberg.Ad k →+* ℂ :=
  (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).toRingHom.comp
    ((Pi.evalRingHom _ w).comp (RingHom.fst _ _))

theorem complexComponent_eq_map (w : InfinitePlace k) (s : RamanujanSelberg.G k N) : cI w s = s.val.map (ψw w) := rfl

theorem mnorm_nonneg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ ArtinGalois.KA.entrywiseNorm M :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _

theorem mnorm_pos (hN : 0 < N) (w : InfinitePlace k) (s : RamanujanSelberg.G k N) : 0 < ArtinGalois.KA.entrywiseNorm (cI w s) := by
  have hne : cI w s ≠ 0 := by
    intro h0
    have h1 : cI w s * cI w s⁻¹ = 1 := by
      rw [complexComponent_eq_map, complexComponent_eq_map, ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [h0, zero_mul] at h1
    have := congrFun (congrFun h1 ⟨0, hN⟩) ⟨0, hN⟩
    simp at this
  unfold ArtinGalois.KA.entrywiseNorm
  by_contra hle
  push Not at hle
  apply hne
  ext i j
  have h0 : ∀ i, 0 ≤ ∑ j, ‖cI w s i j‖ := fun i => Finset.sum_nonneg fun j _ => norm_nonneg _
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h0 i).mp (le_antisymm hle (Finset.sum_nonneg fun i _ => h0 i)) i (Finset.mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => norm_nonneg (cI w s i j)).mp h2 j (Finset.mem_univ _)
  simpa using h3

theorem der_act (g : GlobalChoices k) (Φ : RamanujanSelberg.G k N → ℂ) (l : List (LieAlgebraBasisIndex k N)) (s y : RamanujanSelberg.G k N) :
    der l (fun y => Φ (g.act s y)) y = der l (fun x => Φ (g.act (g.act s y) x)) 1 := by
  have : (fun x => Φ (g.act (g.act s y) x)) = fun x => Φ (g.act s (y * x)) :=
    funext fun x => by simp only [act_mul]
  rw [this, der_left l (fun y => Φ (g.act s y)) y]
  simp only [mul_one]
end

theorem join (hA : ArtinGalois.AutomorphicHeckeAnalysis.Th.ArchReg) (hC : ArtinGalois.AutomorphicHeckeAnalysis.Th.CptBd) (hR : ArtinGalois.AutomorphicHeckeAnalysis.Th.RepCnt) (hL : ArtinGalois.AutomorphicHeckeAnalysis.Th.LocCst) :
    ArtinGalois.AutomorphicHeckeAnalysis.Sq.UniformThetaOfStandardConjugation := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sq.UniformThetaOfStandardConjugation ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThU ForallGlobalChoices ForallTwistData
  intro hcs hIn hSubgroupTreeOfCharts hSat hFam k _ _ k' L K _ _ hS T gc hk g n O hn
  obtain ⟨κA, hκA⟩ := hA hcs k g (2 * n + 1)
  obtain ⟨κR, hκR⟩ := hR hcs k g (2 * n + 1)
  refine ⟨max κA κR, fun κ hκ Tw hTw S i μ hoff => ?_⟩
  obtain ⟨C0, hC0⟩ := S.size
  obtain ⟨Lv, -, hSz⟩ := hC0 i μ hoff
  obtain ⟨f, -, -, hPure⟩ := S.pure i μ hoff
  obtain ⟨Φs, Φi, hΦ, -⟩ := hPure
  have hfin : ∀ x y : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace x → g.InAdelicSymmetricSpace y → fp x = fp y → S.Φf i μ x = S.Φf i μ y := by
    intro x y hx hy hxy
    rw [hΦ x hx, hΦ y hy]
    simp only [cpt_of_fp hxy]
  have hsplit : ∀ s : g.RationalSymmetricSpaceModCenter (2 * n + 1), (fun y => S.Φ i μ (g.act s.out.1.1 y)) =
      (fun y => S.Φa (g.act s.out.1.1 y)) * (fun y => S.Φf i μ (g.act s.out.1.1 y)) := fun s => rfl
  have hB : ∀ s : g.RationalSymmetricSpaceModCenter (2 * n + 1), ∀ x (w : InfinitePlace k) (h : GL (Fin (2 * n + 1)) ℂ),
      S.Φf i μ (g.act s.out.1.1 (x * complexPlaceInclusion₂ w h)) = S.Φf i μ (g.act s.out.1.1 x) := by
    intro s x w h
    exact hfin _ _ (symmetricSpace_act_mem_of_standardConj hcs g s.out.2 _) (symmetricSpace_act_mem_of_standardConj hcs g s.out.2 _) (fp_act hcs g _ (finitePart_mul_complexPlaceEmbedding x w h))
  refine ⟨fun s => ?_, fun l C hCc => ?_⟩
  · rw [hsplit]
    refine Continuous.mul ?_ ?_
    · obtain ⟨Cl, hCl⟩ := hκA κ (le_trans (le_max_left _ _) hκ) Tw.l S.Φa S.arch []
      exact (hCl _ s.out.2).1
    · exact hL k (2 * n + 1) Lv _ hSz.pos (hSz.lev _ s.out.2) fun y y' h =>
        hfin _ _ (symmetricSpace_act_mem_of_standardConj hcs g s.out.2 _) (symmetricSpace_act_mem_of_standardConj hcs g s.out.2 _) (fp_act hcs g _ (fp_eq.mpr h))
  · obtain ⟨Cl, hCl⟩ := hκA κ (le_trans (le_max_left _ _) hκ) Tw.l S.Φa S.arch l
    obtain ⟨c, D, hc, hD, hCD⟩ := hC hcs k g (2 * n + 1) C hCc
    have hsum := hκR κ (le_trans (le_max_right _ _) hκ) (Lv * D) (Nat.mul_pos hSz.pos hD)
    set B := C0 * (Tw.X i.1 * len μ) ^ O
    refine ⟨_, hsum.mul_left (|Cl| * (c ^ (-(κ : ℝ))) ^ Fintype.card (InfinitePlace k) * |B|), ?_⟩
    intro s y hy
    have hs0 := s.out.2
    have hN : 0 < 2 * n + 1 := by omega
    have hact := symmetricSpace_act_mem_of_standardConj hcs g hs0 y
    rw [hsplit, der_mul_of_jC_invariant l (fun y => S.Φa (g.act s.out.1.1 y)) (fun y => S.Φf i μ (g.act s.out.1.1 y)) (hB s),
      Pi.mul_apply, norm_mul]
    have hder := der_act g S.Φa l s.out.1.1 y
    have h1 := (hCl (g.act s.out.1.1 y) hact).2.2
    rw [← hder] at h1
    obtain ⟨hcmp, hden⟩ := hCD y hy s.out.1.1
    have hprod : ∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w (g.act s.out.1.1 y)) ^ (-(κ : ℝ)) ≤
        (c ^ (-(κ : ℝ))) ^ Fintype.card (InfinitePlace k) *
          ∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w s.out.1.1) ^ (-(κ : ℝ)) := by
      rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod₀ (fun w _ => Real.rpow_nonneg (mnorm_nonneg _) _) (fun w _ => ?_)
      rw [← Real.mul_rpow hc.le (mnorm_pos hN w _).le]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos hc (mnorm_pos hN w _)) (hcmp w) (by simp)
    have hP0 : 0 ≤ ∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w s.out.1.1) ^ (-(κ : ℝ)) :=
      Finset.prod_nonneg fun w _ => Real.rpow_nonneg (mnorm_nonneg _) _
    have hP1 : 0 ≤ ∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w (g.act s.out.1.1 y)) ^ (-(κ : ℝ)) :=
      Finset.prod_nonneg fun w _ => Real.rpow_nonneg (mnorm_nonneg _) _
    have hcp : 0 ≤ (c ^ (-(κ : ℝ))) ^ Fintype.card (InfinitePlace k) := pow_nonneg (Real.rpow_nonneg hc.le _) _
    by_cases hz : S.Φf i μ (g.act s.out.1.1 y) = 0
    · rw [hz, norm_zero, mul_zero]
      apply mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hcp) (abs_nonneg _))
      split_ifs
      · exact hP0
      · exact le_rfl
    · obtain ⟨z, hz1, hz2⟩ := hSz.supp _ hact hz
      rw [if_pos ⟨z, hz1, hden Lv z hz2⟩]
      have hsup : ‖S.Φf i μ (g.act s.out.1.1 y)‖ ≤ |B| := (hSz.sup _ hact).trans (le_abs_self _)
      calc ‖der l (fun y => S.Φa (g.act s.out.1.1 y)) y‖ * ‖S.Φf i μ (g.act s.out.1.1 y)‖
          ≤ (|Cl| * ∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w (g.act s.out.1.1 y)) ^ (-(κ : ℝ))) * |B| := by
            apply mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hP1)) hsup (norm_nonneg _)
            positivity
        _ ≤ (|Cl| * ((c ^ (-(κ : ℝ))) ^ Fintype.card (InfinitePlace k) *
              ∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w s.out.1.1) ^ (-(κ : ℝ)))) * |B| := by
            gcongr
        _ = _ := by ring

end ArtinGaloisProofs.ThetaRegularity
