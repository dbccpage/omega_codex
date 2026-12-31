import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerFunctions.Asymptotics
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.MirabolicEmbeddings
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.WhittakerType
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Polynomial
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.WhittakerGaugeRecursion
open LocalCorrespondence LocalCorrespondence.LF SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB

variable {x : LocalCorrespondence.LF} {n : ℕ}

def wI (n i : ℕ) : Fin n → ℤ := fun l => if l.val ≤ i then 1 else 0

theorem apply_mem_coinvariantKernel_of_conj_mem {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (x.G n) V) {A : Subgroup (x.G n)}
    {g : x.G n} (hg : ∀ u ∈ A, g * u * g⁻¹ ∈ A) {w : V} (hw : w ∈ cv π A) : π g w ∈ cv π A := by
  refine coinvariantsKer_le₂ (π := π) (S := (cv π A).comap (π g)) (fun u hu ξ => ?_) hw
  show π g (π u ξ - ξ) ∈ cv π A
  have e : π g (π u ξ) = π (g * u * g⁻¹) (π g ξ) := by
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]; congr 1; group
  rw [map_sub, e]
  exact Submodule.subset_span ⟨_, hg u hu, _, rfl⟩

theorem dg_val_apply_eq_ite (t : Fin n → x.Kˣ) (a b : Fin n) : (dg t).val a b = if a = b then (t a).val else 0 := by
  simp [dg, diagonal_apply]

theorem conj_val (t : Fin n → x.Kˣ) (u : x.G n) (a b : Fin n) :
    (dg t * u * (dg t)⁻¹).val a b = (t a).val * u.val a b * ((t b)⁻¹).val := by
  have : ((dg t)⁻¹).val = diagonal fun i => ((t i)⁻¹).val := rfl
  rw [Units.val_mul, Units.val_mul, this]
  simp only [dg, diagonal_mul, mul_diagonal]

theorem rad_conj {wt : Fin n → ℤ} (t : Fin n → x.Kˣ) {u : x.G n} (hu : u ∈ unipotentRadicalGL wt x.K) :
    dg t * u * (dg t)⁻¹ ∈ unipotentRadicalGL wt x.K := by
  rw [mem_unipotentRadicalGL] at hu ⊢
  intro a b h
  rw [conj_val, hu a b h]
  by_cases e : a = b
  · subst e; simp
  · simp [one_apply_ne e]


def IsWhittakerFunctional₃ (ψ : AddChar x.K Circle) (σ : LocalCorrespondence.Irr x n) (Λ : σ.V →ₗ[ℂ] ℂ) : Prop :=
  ∀ u : x.G n, u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ∀ b,
    Λ (σ.π u b) = (ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * Λ b

def uniformizerPowerDiagonal₂ (D : LocalCorrespondence.Ms x) (ν : Fin n → ℤ) : x.G n := dg fun l => D.ϖ ^ ν l

theorem cocharacterWeight_le_of_ge {n i : ℕ} {a b : Fin n} (h : b.val ≤ a.val) : wI n i a ≤ wI n i b := by
  unfold wI; split_ifs <;> omega

theorem cocharacterWeight_le_of_succ_of_ne {n i : ℕ} {a b : Fin n} (h : a.val + 1 = b.val) (hi : a.val ≠ i) : wI n i a ≤ wI n i b := by
  unfold wI; split_ifs <;> omega

theorem norm_uniformizer_zpow_eq_zpow_neg (D : LocalCorrespondence.Ms x) (k : ℤ) : ‖(D.ϖ ^ k).val‖ = qv x.v ^ (-k) := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, LocalFunctionalEquation.norm_pi, _root_.inv_zpow']

theorem kill (D : LocalCorrespondence.Ms x) (σ : LocalCorrespondence.Irr x n) {ψ : AddChar x.K Circle} (hc : Continuous ψ) (h1 : ψ ≠ 1)
    {Λ : σ.V →ₗ[ℂ] ℂ} (hΛ : IsWhittakerFunctional₃ ψ σ Λ) (i : Fin n) (hi : i.val + 1 < n) {w : σ.V}
    (hw : w ∈ cv σ.π (unipotentRadicalGL (wI n i.val) x.K)) :
    ∃ m : ℕ, ∀ ν : Fin n → ℤ, ν ⟨i.val + 1, hi⟩ + m ≤ ν i → Λ (σ.π (uniformizerPowerDiagonal₂ D ν) w) = 0 := by
  obtain ⟨c0, hc0, -⟩ := exists_conductor ψ hc h1
  have q1 := one_lt_residueCard₇ x.v
  have q0 := residueCard_pos₃ x.v
  refine Submodule.span_induction (p := fun w _ => ∃ m : ℕ, ∀ ν : Fin n → ℤ, ν ⟨i.val + 1, hi⟩ + m ≤ ν i →
    Λ (σ.π (uniformizerPowerDiagonal₂ D ν) w) = 0) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨u, hu, ξ, rfl⟩
    have hR := mem_unipotentRadicalGL.1 hu
    let j : Fin n := ⟨i.val + 1, hi⟩
    obtain ⟨k, hk⟩ := LocalHarmonicAnalysis.WeilRepresentationPresentation.exists_le_residueCard_zpow (v := x.v) ‖u.val i j‖
    refine ⟨(k - c0).toNat, fun ν hν => ?_⟩
    let t : Fin n → x.Kˣ := fun l => D.ϖ ^ ν l
    have hu' := rad_conj t hu
    have hR' := mem_unipotentRadicalGL.1 hu'
    have e : σ.π (uniformizerPowerDiagonal₂ D ν) (σ.π u ξ) = σ.π (dg t * u * (dg t)⁻¹) (σ.π (uniformizerPowerDiagonal₂ D ν) ξ) := by
      rw [show uniformizerPowerDiagonal₂ D ν = dg t from rfl, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
      congr 1; group
    have tri : (dg t * u * (dg t)⁻¹).val.BlockTriangular id := fun a b hab => by
      rw [hR' a b (cocharacterWeight_le_of_ge (le_of_lt hab)), Matrix.one_apply]; exact if_neg (ne_of_gt hab)
    have dia : ∀ a, (dg t * u * (dg t)⁻¹).val a a = 1 := fun a => by
      rw [hR' a a le_rfl, Matrix.one_apply, if_pos rfl]
    have s : (∑ a : Fin n, ∑ b : Fin n, if a.val + 1 = b.val then (dg t * u * (dg t)⁻¹).val a b else 0) =
        (dg t * u * (dg t)⁻¹).val i j := by
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp [j]
      · intro b _ hb
        split_ifs with h
        · exact absurd (Fin.ext (by simp [j]; omega)) hb
        · rfl
      · simp
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        split_ifs with h
        · have hai : a.val ≠ i.val := fun e => ha (Fin.ext e)
          rw [hR' a b (cocharacterWeight_le_of_succ_of_ne h hai), Matrix.one_apply, if_neg (fun e => by rw [e] at h; omega)]
        · rfl
      · simp
    have pe : ψ ((dg t * u * (dg t)⁻¹).val i j) = 1 := by
      apply hc0
      rw [conj_val, norm_mul, norm_mul]
      have h2 : ‖((t j)⁻¹ : x.Kˣ).val‖ = qv x.v ^ (ν j) := by
        rw [← _root_.zpow_neg_one, ← _root_.zpow_mul, norm_uniformizer_zpow_eq_zpow_neg]; ring_nf
      rw [h2, show t i = D.ϖ ^ ν i from rfl, norm_uniformizer_zpow_eq_zpow_neg]
      calc qv x.v ^ (-ν i) * ‖u.val i j‖ * qv x.v ^ ν j
          ≤ qv x.v ^ (-ν i) * qv x.v ^ k * qv x.v ^ ν j := by gcongr
        _ = qv x.v ^ (-ν i + k + ν j) := by rw [zpow_add₀ q0.ne', zpow_add₀ q0.ne']
        _ ≤ qv x.v ^ c0 := zpow_le_zpow_right₀ q1.le (by have := Int.self_le_toNat (k - c0); have hj : ν j = ν ⟨i.val + 1, hi⟩ := rfl; omega)
    rw [map_sub, map_sub, e, hΛ _ tri dia, s, pe]
    simp
  · exact ⟨0, fun ν _ => by simp⟩
  · rintro y z _ _ ⟨m, hm⟩ ⟨m', hm'⟩
    refine ⟨max m m', fun ν h => ?_⟩
    have h1 : (m : ℤ) ≤ (max m m' : ℕ) := Nat.cast_le.2 (le_max_left m m')
    have h2 : (m' : ℤ) ≤ (max m m' : ℕ) := Nat.cast_le.2 (le_max_right m m')
    rw [map_add, map_add, hm ν (by omega), hm' ν (by omega), add_zero]
  · rintro a y _ ⟨m, hm⟩
    exact ⟨m, fun ν h => by rw [map_smul, map_smul, hm ν h, smul_zero]⟩

theorem pow_fix1 {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (x.G n) V} (hs : Smooth π)
    {g : x.G n} (hg : g ∈ IntegralGLSubgroup x.v (Fin n)) (y : V) : ∃ N : ℕ, 0 < N ∧ π (g ^ N) y = y := by
  have fin := LocalHarmonicAnalysis.Jac.orb_fin hs (integralGLSubgroup_compact (v := x.v) (ι := Fin n)) y
  obtain ⟨a, b, hab, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => π (g ^ k) y)
    (fun k => show π (g ^ k) y ∈ (fun h => π h y) '' (IntegralGLSubgroup x.v (Fin n) : Set (x.G n)) from
      ⟨g ^ k, Subgroup.pow_mem _ hg k, rfl⟩) fin
  refine ⟨b - a, by omega, ?_⟩
  have h2 : g ^ b = g ^ a * g ^ (b - a) := by rw [← pow_add]; congr 1; omega
  simp only [h2, map_mul, Module.End.mul_apply] at e
  have := congrArg (π (g ^ a)⁻¹) e
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
    Module.End.one_apply] at this
  exact this.symm

theorem pow_fix {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (x.G n) V} (hs : Smooth π)
    {g : x.G n} (hg : g ∈ IntegralGLSubgroup x.v (Fin n)) (Y : Finset V) : ∃ N : ℕ, 0 < N ∧ ∀ y ∈ Y, π (g ^ N) y = y := by
  choose f hf0 hf using pow_fix1 hs hg
  refine ⟨∏ y ∈ Y, f y, Finset.prod_pos fun y _ => hf0 y, fun y hy => ?_⟩
  obtain ⟨M, hM⟩ := Finset.dvd_prod_of_mem f hy
  rw [hM, pow_mul]
  clear hM
  induction M with
  | zero => simp
  | succ M ih => rw [pow_succ, map_mul, Module.End.mul_apply, hf, ih]

theorem aeval_mem_coinvariantKernel {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (x.G n) V) {A : Subgroup (x.G n)}
    {t : x.G n} (ht : ∀ u ∈ A, t * u * t⁻¹ ∈ A) (p : ℂ[X]) : ∀ w ∈ cv π A, aeval (π t) p w ∈ cv π A := by
  have hk : ∀ k : ℕ, ∀ w ∈ cv π A, (π t ^ k) w ∈ cv π A := fun k => by
    induction k with
    | zero => intro w hw; simpa using hw
    | succ k ih => intro w hw; rw [pow_succ', Module.End.mul_apply]; exact apply_mem_coinvariantKernel_of_conj_mem π ht (ih w hw)
  induction p using Polynomial.induction_on' with
  | add p q a b => intro w hw; rw [map_add, LinearMap.add_apply]; exact add_mem (a w hw) (b w hw)
  | monomial k c => intro w hw; rw [aeval_monomial, Module.End.mul_apply]; simpa [Algebra.algebraMap_eq_smul_one] using
      Submodule.smul_mem _ c (hk k w hw)

theorem pr_dvd_pr_map_pow_comp_X_pow (N : ℕ) (A : Multiset ℂ) : LocalHarmonicAnalysis.WhittakerTypeLFactors.pr A ∣ (LocalHarmonicAnalysis.WhittakerTypeLFactors.pr (A.map (· ^ N))).comp (X ^ N) := by
  induction A using Multiset.induction_on with
  | empty => simp [LocalHarmonicAnalysis.WhittakerTypeLFactors.pr]
  | cons a A ih =>
    simp only [LocalHarmonicAnalysis.WhittakerTypeLFactors.pr, Multiset.map_cons, Multiset.prod_cons, mul_comp] at *
    refine mul_dvd_mul ?_ ih
    simpa [C_pow] using sub_dvd_pow_sub_pow X (C a) N

def RecurrencePowerPolynomial (A : Multiset ℂ) (N : ℕ) : ℂ[X] := (LocalHarmonicAnalysis.WhittakerTypeLFactors.pr (A.map (· ^ N))).comp (X ^ N)

theorem monic_RP (A : Multiset ℂ) {N : ℕ} (hN : 0 < N) : (RecurrencePowerPolynomial A N).Monic :=
  (LocalHarmonicAnalysis.WhittakerTypeLFactors.rootPolynomial_monic _).comp (monic_X_pow N) (by rw [natDegree_X_pow]; omega)

theorem exists_norm_eq_of_mem_roots_RP (A : Multiset ℂ) {N : ℕ} (hN : 0 < N) {ζ : ℂ} (h : ζ ∈ (RecurrencePowerPolynomial A N).roots) : ∃ a ∈ A, ‖ζ‖ = ‖a‖ := by
  have h0 := (monic_RP A hN).ne_zero
  have := (mem_roots h0).1 h
  rw [RecurrencePowerPolynomial, IsRoot, eval_comp, eval_pow, eval_X, LocalHarmonicAnalysis.WhittakerTypeLFactors.rootPolynomial_eval_eq_zero_iff, Multiset.mem_map] at this
  obtain ⟨a, ha, e⟩ := this
  refine ⟨a, ha, ?_⟩
  have e2 : ‖ζ‖ ^ N = ‖a‖ ^ N := by rw [← norm_pow, ← norm_pow, e]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hN.ne').1 e2

theorem aeval_RP_mem_cv {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (x.G n) V) {U : Subgroup (x.G n)}
    {t g : x.G n} (hU : ∀ u ∈ U, t * u * t⁻¹ ∈ U) (tg : t * g = g * t) {A : Multiset ℂ}
    (hA : ∀ y, aeval (π t) (LocalHarmonicAnalysis.WhittakerTypeLFactors.pr A) y ∈ cv π U) {N : ℕ} {y : V} (hy : π (g ^ N) y = y) :
    aeval (π (t * g)) (RecurrencePowerPolynomial A N) y ∈ cv π U := by
  let S : Submodule ℂ V := LinearMap.ker (π (g ^ N) - 1)
  have mS : ∀ v, v ∈ S ↔ π (g ^ N) v = v := fun v => by simp [S, sub_eq_zero]
  have cm : t ^ N * g ^ N = g ^ N * t ^ N := ((Commute.pow_pow (a := t) (b := g) tg N N)).eq
  have e1 : aeval (π (t * g)) (RecurrencePowerPolynomial A N) y = aeval (π (t ^ N * g ^ N)) (LocalHarmonicAnalysis.WhittakerTypeLFactors.pr (A.map (· ^ N))) y := by
    rw [RecurrencePowerPolynomial, aeval_comp, map_pow, aeval_X, ← map_pow, (Commute.mul_pow tg N)]
  have fix : ∀ v ∈ S, π (t ^ N * g ^ N) v = π (t ^ N) v := fun v hv => by
    rw [map_mul, Module.End.mul_apply, (mS v).1 hv]
  have inv : ∀ v ∈ S, π (t ^ N) v ∈ S := fun v hv => by
    rw [mS, ← Module.End.mul_apply, ← map_mul, ← cm, map_mul, Module.End.mul_apply, (mS v).1 hv]
  have e2 := LocalHarmonicAnalysis.SquareIntegrableExponents.aeval_int (A := π (t ^ N * g ^ N)) (B := π (t ^ N)) (T := LinearMap.id) (C := S)
    (fun v hv => by rw [fix v hv]; exact inv v hv) (fun v hv => by simp only [LinearMap.id_apply]; exact fix v hv)
    (LocalHarmonicAnalysis.WhittakerTypeLFactors.pr (A.map (· ^ N))) y ((mS y).2 hy)
  simp only [LinearMap.id_apply] at e2
  obtain ⟨H, hH⟩ := pr_dvd_pr_map_pow_comp_X_pow N A
  have e3 : aeval (π (t ^ N)) (LocalHarmonicAnalysis.WhittakerTypeLFactors.pr (A.map (· ^ N))) y = aeval (π t) H (aeval (π t) (LocalHarmonicAnalysis.WhittakerTypeLFactors.pr A) y) := by
    have h4 : π (t ^ N) = aeval (π t) (X ^ N : ℂ[X]) := by rw [map_pow, map_pow, aeval_X]
    rw [h4, ← aeval_comp, hH, mul_comm, map_mul, Module.End.mul_apply]
  rw [e1, e2, e3]
  exact aeval_mem_coinvariantKernel π hU H _ (hA y)

end ArtinGaloisProofs.WhittakerGaugeRecursion
