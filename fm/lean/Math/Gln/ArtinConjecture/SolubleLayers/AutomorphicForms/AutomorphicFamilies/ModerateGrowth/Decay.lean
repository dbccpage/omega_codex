import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.Main
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.SpectralExpansion
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.GlobalConverse
noncomputable section
namespace ArtinSoluble.X.Fr.Bd
open Filter Topology Set NumberField MeasureTheory
open EisensteinContinuation.K (IteratedDifference₅)
open ArtinGalois.SliceCentralCharacter (cI)
open ArtinGalois.KA (entrywiseNorm)
open ArtinGaloisProofs.ThetaRegularity (fp complexComponent_of_mul complexComponent_one_eq_one mnorm_nonneg)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG jG_tG_eq_self matL pI pF)
open scoped Classical
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem iteratedDifference_eq_of_rel {α β : Type} {f : α → ℂ} {g : β → ℂ} (r : α → β → Prop) (e : ∀ x y, r x y → f x = g y) {l l'}
    (h : List.Forall₂ (fun (s : α → α) (t : β → β) => ∀ x y, r x y → r (s x) (t y)) l l') {x y} (m : r x y) : IteratedDifference₅ l f x = IteratedDifference₅ l' g y := by
  induction h generalizing x y with
  | nil => exact e x y m
  | cons a _ ih => exact congrArg₂ (· - ·) (ih (a x y m)) (ih m)

theorem mnorm_mul_le {a b : Matrix (Fin N) (Fin N) ℂ} {R R'} (h : entrywiseNorm a ≤ R) (h' : entrywiseNorm b ≤ R') : entrywiseNorm (a * b) ≤ R * R' := by
  refine le_trans ?_ (mul_le_mul h h' (mnorm_nonneg b) ((mnorm_nonneg a).trans h))
  simp only [entrywiseNorm, Finset.sum_mul, Matrix.mul_apply]
  refine Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun _ _ => norm_sum_le _ _).trans (Finset.sum_comm.trans_le (Finset.sum_le_sum fun j m => ?_))
  simp only [norm_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => ∑ i, ‖b j i‖) (fun _ _ => by positivity) m) (norm_nonneg _)

def Small (x : RamanujanSelberg.G k N) (R : ℝ) : Prop := ∀ w, entrywiseNorm (cI w x) ≤ R ∧ entrywiseNorm (cI w x⁻¹) ≤ R

theorem Small.mul {x y : RamanujanSelberg.G k N} {R R'} (h : Small x R) (h' : Small y R') : Small (x * y) (R * R') := fun w => by
  rw [mul_inv_rev, complexComponent_of_mul, complexComponent_of_mul]
  exact ⟨mnorm_mul_le (h w).1 (h' w).1, (mnorm_mul_le (h' w).2 (h w).2).trans_eq (mul_comm ..)⟩

def Near (η : ℝ) (y : RamanujanSelberg.G k N) : Prop := fp y = 1 ∧ ∀ w i j, ‖(cI w y - 1) i j‖ ≤ η

def Moderate (φ : RamanujanSelberg.G k N → ℂ) : Prop := ∃ p : ℕ, ∀ Ω, IsCompact Ω → ∀ J : ℕ, ∃ C, ∃ δ > (0 : ℝ), ∀ x R, fp x ∈ Ω → Small x R → ∀ η ∈ Icc 0 δ,
  ∀ l : List (RamanujanSelberg.G k N), l.length = J → (∀ y ∈ l, Near η y) → ‖IteratedDifference₅ (l.map fun y u => u * y) (fun u => φ (x * u)) 1‖ ≤ C * η ^ J * R ^ p

variable {φ : RamanujanSelberg.G k N → ℂ} (cont : Continuous φ) (mod : Moderate φ)
  (lev : ∀ᶠ u : RamanujanSelberg.G k N in 𝓝 1, (∀ a b, (u.val a b).1 = if a = b then 1 else 0) → ∀ x, φ (x * u) = φ x)
include cont mod lev

theorem smooth (ε : GL (Fin N) (AdeleRingProduct k) →* RamanujanSelberg.G k N) (c : Continuous ε) (fin : ∀ g, fp (ε g) = pF g)
    (inf : ∀ g w i j, cI w (ε g) i j = (matL g i j).2 ⟨w, IsTotallyComplex.isComplex w⟩) : UnitaryConverseTheorem.A.Sm fun g => φ (ε g) := by
  refine ⟨cont.comp c, ((c.tendsto' 1 1 ε.map_one).eventually lev).mono fun u h e x => ?_, fun Ω Ω' h h' => ?_⟩
  · rw [map_mul]
    refine h (fun a b => Eq.trans (b := ((ε 1).val a b).1) (funext fun w => ?_) ?_) _
    · exact (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).injective ((inf u w a b).trans
        ((congrArg (fun g : GL _ (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct k) => (g.val a b).2 ⟨w, _⟩) (e.trans (map_one (pI (B := AutomorphicRepresentationsGL.FiniteAdeles₄ k))).symm)).trans (inf 1 w a b).symm))
    · rw [map_one, Units.val_one, Matrix.one_apply]; split_ifs <;> rfl
  have ent (m : Fin N → Fin N → LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct k) (i j w) : ‖(m i j).2 w‖ ≤ ‖m‖ :=
    (norm_le_pi_norm _ w).trans ((norm_snd_le _).trans ((norm_le_pi_norm _ j).trans (norm_le_pi_norm m i)))
  have one {g R} (h : ‖matL g‖ ≤ R) (w) : entrywiseNorm (cI w (ε g)) ≤ N * (N * R) := by
    simp only [entrywiseNorm, inf]
    exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (ent _ i j _).trans h).trans (by simp)
  have sm {g R} (h : ‖matL g‖ ≤ R ∧ ‖matL g⁻¹‖ ≤ R) : Small (ε g) (N * (N * R)) := fun w => ⟨one h.1 w, map_inv ε g ▸ one h.2 w⟩
  have cm : Continuous (matL : GL (Fin N) (AdeleRingProduct k) → _) := continuous_pi fun i => continuous_pi fun j => (Units.continuous_val.matrix_elem i j).fst
  obtain ⟨R, hR⟩ := (h.union h').exists_bound_of_continuousOn (cm.prodMk (cm.comp continuous_inv)).continuousOn
  obtain ⟨p, H⟩ := mod
  refine ⟨p, p.cast_nonneg, fun J => ?_⟩
  obtain ⟨C, δ, pos, H⟩ := H _ ((h.mul h').image (f := pF) (Continuous.generalLinearGroup_map continuous_snd)) J
  refine ⟨|C * (N ^ 6 * R ^ 2) ^ p|, δ, abs_nonneg _, pos, fun x hx y hy t s z η l a b len hl => ?_⟩
  refine le_trans (le_of_eq (congrArg _ ?_)) ((H _ _ ⟨_, mul_mem_mul hx hy, by simp only [map_mul, fin, z.1, mul_one]⟩
    (((sm (max_le_iff.1 (hR x (.inl hx)))).mul (sm z.2.2)).mul (sm (max_le_iff.1 (hR y (.inr hy))))) η ⟨a, b⟩ (l.map ε) (by simpa)
    (List.forall_mem_map.2 fun y m => ⟨(fin y).trans (hl y m).1, fun w i j => ?_⟩)).trans ?_)
  · refine iteratedDifference_eq_of_rel (ε · = ·) (by rintro _ _ rfl; simp only [map_mul]) ?_ ε.map_one
    simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    rintro _ _ _ _ rfl; exact map_mul ..
  · rw [← complexComponent_one_eq_one w, ← ε.map_one, Matrix.sub_apply, inf, inf]
    exact (ent (matL y - matL (1 : GL _ (AdeleRingProduct k))) i j _).trans (le_of_max_le_left (hl y m).2)
  · grw [← le_abs_self]
    exact le_of_eq (by rw [Real.exp_nat_mul]; ring)

open RamanujanSelberg.UnipotentRadicalParametrization in
theorem bounded [NeZero N] (inv : ∀ (γ : GL (Fin N) k) x, φ (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ * x) = φ x)
    (cen : ∀ z x, ‖φ (RamanujanSelberg.blockScalarDiagonal N z * x)‖ ≤ ‖φ x‖) (cu : RamanujanSelberg.GlobalConverseIntegrability.HasVanishingConstantTerms₃ φ) : ∃ C, ∀ x, ‖φ x‖ ≤ C := by
  obtain ⟨e, hE⟩ := RamanujanSelberg.exists_adelicModelComparison k N
  obtain ⟨rat, -, -, -, sc, -⟩ := RamanujanSelberg.isoB k N e hE
  obtain ⟨ε, c, hε⟩ : ∃ ε : GL (Fin N) (AdeleRingProduct k) →* RamanujanSelberg.G k N, Continuous ε ∧ ∀ x, ε (jG (e x)) = x :=
    ⟨.mk' (fun g => e.symm (LocalHarmonicAnalysis.FlathNumberField.tG g)) fun a b => by rw [UnitaryConverseTheorem.A.toGLAdeles_mul, map_mul], e.symm.continuous.comp UnitaryConverseTheorem.A.continuous_toGLAdeles, e.symm_apply_apply⟩
  have sur : Function.Surjective fun x => jG (e x) := .comp (g := jG) (fun g => ⟨_, jG_tG_eq_self g⟩) e.surjective
  have sm := smooth cont mod lev ε c (sur.forall.2 fun x => by rw [hε]; exact Units.ext (congrArg Units.val (hE x).2.2).symm)
    (sur.forall.2 fun x w i j => by rw [hε]; exact (congrArg (·.val i j) ((hE x).2.1 ⟨w, _⟩)).symm)
  refine (UnitaryConverseTheorem.Cp.CuspidalSpectralExpansion.decay1 sm (fun γ m x => ?_) (fun c ⟨b, hb⟩ => ?_) (isCompact_singleton (x := 1))).imp fun C h x => ?_
  · obtain ⟨γ', eq⟩ := AutomorphicRepresentationsGL.mem_Γ1.1 m
    change φ (ε (jG γ.1 * x)) = _
    rw [map_mul, ← eq, ← rat, hε, inv]
  · rw [← UnitaryConverseTheorem.A.rad_eq]
    rintro ν E ⟨hν, hF, -⟩ g
    obtain ⟨μ, _, fd, mp⟩ := GT.Cus.transfer (Phi c hE) (Phi_add c hE) (PS k N (c.val + 1)) ((AutomorphicRepresentationsGL.Γ1 k (Fin N)).subgroupOf _) (Phi_mem c hE rat) ν E hν hF
    refine (mp.setIntegral_preimage_emb (Phi c hE).measurableEmbedding _ E).symm.trans (.trans (integral_congr_ae (.of_forall fun x => ?_))
      (cu (c.val + 1) (by omega) (by omega) μ _ fd (ε g)))
    change φ (ε (jG (e (RamanujanSelberg.uni x)) * g)) = _
    rw [map_mul, hε]
  · obtain ⟨z, y, eq⟩ : ∃ (z : _) (y : AutomorphicRepresentationsGL.G1 k (Fin N)), AutomorphicRepresentationsGL.scA z * y.1 = e x := ⟨_, _, AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj _⟩
    obtain ⟨z, hz⟩ := sc z
    obtain ⟨u, hu⟩ := e.surjective y.1
    have : ‖φ (ε (jG y.1 * 1))‖ ≤ C := h y 1 rfl
    rw [mul_one, ← hu, hε] at this
    rw [← hz, ← hu, ← map_mul] at eq
    exact e.injective eq ▸ (cen z u).trans this

end ArtinSoluble.X.Fr.Bd
