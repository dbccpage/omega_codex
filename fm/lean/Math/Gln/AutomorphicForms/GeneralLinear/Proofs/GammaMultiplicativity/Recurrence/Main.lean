import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Recurrence.CongruenceInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical Topology
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.Proofs₂.TorusLaurentExpansion GeneralLinearForms.Proofs₂.L_k37

namespace GeneralLinearForms.Proofs₂.GammaRecurrenceRelation

def al {R : Type} [CommRing R] (n i : ℕ) (τ : Rˣ) : Fin n → Rˣ := fun a => if a.val = i then τ else 1
def be {R : Type} [CommRing R] (n i : ℕ) (w : Rˣ) : Fin n → Rˣ := fun a => if a.val < i then w⁻¹ else 1

theorem diagonal_one_eq_one₂ {R : Type} [CommRing R] {n : ℕ} : dg (1 : Fin n → Rˣ) = 1 := Units.ext (by show diagonal _ = 1; simp)

theorem th_pow (hm : St_mat) {R : Type} [CommRing R] {n : ℕ} {F : GL (Fin n) R → ℂ} {β : Fin n → Rˣ} {θ : ℂ} (hθ : ∀ g, F (dg β * g) = θ * F g) (j : ℕ) :
    ∀ g, F (dg (β ^ j) * g) = θ ^ j * F g := by
  induction j with
  | zero => intro g; simp [diagonal_one_eq_one₂]
  | succ j ih => intro g; rw [pow_succ', (hm R n).dg.1, mul_assoc, hθ, ih, pow_succ']; ring

theorem ent {R : Type} [CommRing R] (n i j : ℕ) (w u : Rˣ) (X : Fin n → Rˣ) : al n i (w ^ j * u) * X = be n i w ^ j * (al n i u * X * DiagonalPowerEntries n i w j) := by
  funext a
  simp only [al, be, DiagonalPowerEntries, Pi.mul_apply, Pi.pow_apply]
  by_cases h1 : a.val = i
  · rw [if_pos h1, if_pos h1, if_neg (by omega), if_pos (by omega), one_pow, one_mul]; ac_rfl
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : a.val < i
    · rw [if_pos h2, if_pos (by omega), one_mul, mul_comm (X a), ← mul_assoc, inv_pow, inv_mul_cancel, one_mul]
    · rw [if_neg h2, if_neg (by omega)]; simp

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem pt (hb : St_bas) (hp : St_psi) (hm : St_mat) (i : ℕ) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {F : GL (Fin n) (v.adicCompletion k) → ℂ}
    (hty : ∀ y g, Uni y → F (y * g) = psi (ev v (sup i y)) * F g) {θ : ℂ} (hθ : ∀ g, F (dg (be n i ϖ) * g) = θ * F g)
    {y : GL (Fin n) (v.adicCompletion k)} (hy : Uni y) (X : Fin n → (v.adicCompletion k)ˣ) (κ : GL (Fin n) (v.adicCompletion k)) (k₀ : ℕ)
    (hk : ∀ a b, ‖ϖ.val‖ ^ k₀ * ‖y.val a b‖ ≤ 1) (u : (v.adicCompletion k)ˣ) (hu : ‖u.val‖ = 1) (j : ℕ) (hj : k₀ ≤ j) :
    F (ai n i (ϖ ^ j * u) * (y * dg X * κ)) = psi (ev v (sup i (dg (al n i (ϖ ^ k₀)) * y * (dg (al n i (ϖ ^ k₀)))⁻¹))) *
      (θ ^ j * F (dg (al n i u * X * DiagonalPowerEntries n i ϖ j) * κ)) := by
  obtain ⟨w0, w1⟩ := nrm_lt hb v hϖ
  have E : ai n i (ϖ ^ j * u) * (y * dg X * κ) = (dg (al n i (ϖ ^ j * u)) * y * (dg (al n i (ϖ ^ j * u)))⁻¹) *
      (dg (be n i ϖ ^ j) * (dg (al n i u * X * DiagonalPowerEntries n i ϖ j) * κ)) := by
    have e2 : dg (al n i (ϖ ^ j * u)) * dg X = dg (be n i ϖ ^ j) * dg (al n i u * X * DiagonalPowerEntries n i ϖ j) := by
      rw [← (hm _ n).dg.1, ← (hm _ n).dg.1, ent]
    calc ai n i (ϖ ^ j * u) * (y * dg X * κ) = dg (al n i (ϖ ^ j * u)) * y * (dg (al n i (ϖ ^ j * u)))⁻¹ * ((dg (al n i (ϖ ^ j * u)) * dg X) * κ) := by
          show dg (al n i (ϖ ^ j * u)) * _ = _; group
      _ = _ := by rw [e2, mul_assoc (dg (be n i ϖ ^ j))]
  have hs : psi (ev v (sup i (dg (al n i (ϖ ^ j * u)) * y * (dg (al n i (ϖ ^ j * u)))⁻¹))) =
      psi (ev v (sup i (dg (al n i (ϖ ^ k₀)) * y * (dg (al n i (ϖ ^ k₀)))⁻¹))) :=
    addChar_eq_of_norm_sub_le_one hb hp v _ _ (sup_diff (hb k) v i (al n i (ϖ ^ j * u)) (al n i (ϖ ^ k₀)) y y zero_le_one fun a b ha hab => ?_)
  · rw [E, hty _ _ (unipotent_diagonal_conj₂ _ hy), th_pow hm hθ, hs]
  simp only [al]
  rw [if_neg (show ¬ b.val = i by omega), if_neg (show ¬ b.val = i by omega)]
  by_cases h1 : a.val = i
  · rw [if_pos h1, if_pos h1]
    have e3 : (ϖ ^ j * u : (v.adicCompletion k)ˣ).val * y.val a b * ((1 : (v.adicCompletion k)ˣ)⁻¹ : (v.adicCompletion k)ˣ).val -
        (ϖ ^ k₀ : (v.adicCompletion k)ˣ).val * y.val a b * ((1 : (v.adicCompletion k)ˣ)⁻¹ : (v.adicCompletion k)ˣ).val = (ϖ.val ^ j * u.val + -(ϖ.val ^ k₀)) * y.val a b := by
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, inv_one, Units.val_one]; ring
    rw [e3, norm_mul]
    have h5 : ‖ϖ.val ^ j * u.val + -(ϖ.val ^ k₀)‖ ≤ ‖ϖ.val‖ ^ k₀ := by
      refine (((hb k).nrm v _).2.2 _).2.trans (max_le ?_ ?_)
      · rw [norm_mul, hu, mul_one, norm_pow]; exact pow_le_pow_of_le_one w0.le w1.le hj
      · rw [norm_neg, norm_pow]
    exact (mul_le_mul_of_nonneg_right h5 (norm_nonneg _)).trans (hk a b)
  · rw [if_neg h1, if_neg h1, sub_self, norm_zero]; exact zero_le_one

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_dif → ReductionTheory.St_mat → SymmetricFunctions.LocalIwasawaDecomposition₃ → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.St_eM → WhittakerRays.LevelVectorsFiniteDimensional → IwahoriForms.St_g1 → LocalZetaFunction.LevelIffLocalLevel → St_p1 := by
  intro hb hc hp _ hm hi _ _ heM had hg hlj k _ _ _ _ v μ _ ϖ f φ c₀ i l h α F c hϖ hCl hPe
  obtain ⟨t, w, p₀, t0, t1, hp0, hw, hw1, hFl, hK⟩ := glob hb hc hm heM had hlj v hϖ f φ hCl i F hPe.rel
  obtain ⟨w0, w1⟩ := nrm_lt hb v hϖ
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ, ∀ g, F (dg (be f.n i ϖ) * g) = θ * F g :=
    ⟨_, fun g => hPe.tor (be f.n i ϖ) g fun j hj => by simp only [be]; rw [if_neg (by omega)]⟩
  have hMid : Mid F := mid_of hb hc hϖ t0 t1.le hFl
  refine ⟨p₀.scaleRoots θ, scaleRoots_ne_zero hp0 θ, fun g => ?_⟩
  obtain ⟨L, ⟨y, κ, hy, hκ, e⟩, _⟩ := hi k v f.n ϖ hϖ g
  obtain ⟨k₁, hk₁⟩ := small_pow hb hϖ (localMatrixSize v y) (szv_nonneg v y)
  obtain ⟨k₂, hk₂⟩ := small_pow hb hϖ (localMatrixSize v (dg fun a => ϖ ^ L a) * localMatrixSize v (dg fun a => ϖ ^ L a)) (mul_self_nonneg _)
  refine ⟨max k₁ k₂, fun j hj => ?_⟩
  rw [auxiliaryTransform, Polynomial.sum_over_range' _ (fun _ => zero_mul _) (p₀.natDegree + 1) (by rw [natDegree_scaleRoots]; exact Nat.lt_succ_self _)]
  simp only [coeff_scaleRoots]
  refine sum_mul_unitMean_exponents_eq_zero hb hc hm μ hMid ϖ i _ (fun r => p₀.coeff r * θ ^ (p₀.natDegree - r)) (fun r => j + r) g fun u hu => ?_
  have hloc := loc hb hc hp hm hg v i hϖ t1 hPe.ty w hw hw1 κ (hK κ hκ).1 p₀ (hK κ hκ).2 (al f.n i u * fun a => ϖ ^ L a) k₂ (fun a b _ _ => ?_) j ((le_max_right _ _).trans hj)
  · have h1 : ∀ r ∈ Finset.range (p₀.natDegree + 1), p₀.coeff r * θ ^ (p₀.natDegree - r) * F (ai f.n i (ϖ ^ (j + r) * u) * g) =
        (psi (ev v (sup i (dg (al f.n i (ϖ ^ k₁)) * y * (dg (al f.n i (ϖ ^ k₁)))⁻¹))) * θ ^ (p₀.natDegree + j)) *
          (p₀.coeff r * F (dg (al f.n i u * (fun a => ϖ ^ L a) * DiagonalPowerEntries f.n i ϖ (j + r)) * κ)) := by
      intro r hr
      have hr' : r ≤ p₀.natDegree := by have := Finset.mem_range.1 hr; omega
      rw [e, pt hb hp hm i hϖ hPe.ty hθ hy _ κ k₁ (fun a b => le_trans (mul_le_mul_of_nonneg_left (norm_entry_le_localMatrixSize v y a b) (by positivity)) hk₁) u hu (j + r)
        (by have := (le_max_left k₁ k₂).trans hj; omega)]
      have : θ ^ (p₀.natDegree + j) = θ ^ (p₀.natDegree - r) * θ ^ (j + r) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hloc, mul_zero]
  · have ha1 : ∀ a : Fin f.n, ‖(al f.n i u a).val‖ = 1 := fun a => by simp only [al]; split_ifs <;> simp [hu]
    have e1 : ‖((al f.n i u * fun a => ϖ ^ L a) a).val‖ ≤ localMatrixSize v (dg fun a => ϖ ^ L a) := by
      have := norm_entry_le_localMatrixSize v (dg fun a => ϖ ^ L a) a a
      have e5 : (dg fun a => ϖ ^ L a : GL (Fin f.n) (v.adicCompletion k)).val a a = (ϖ ^ L a : (v.adicCompletion k)ˣ).val := diagonal_apply_eq _ _
      rw [e5] at this
      rw [Pi.mul_apply, Units.val_mul, norm_mul, ha1, one_mul]; exact this
    have e2 : ‖(((al f.n i u * fun a => ϖ ^ L a) b)⁻¹ : (v.adicCompletion k)ˣ).val‖ ≤ localMatrixSize v (dg fun a => ϖ ^ L a) := by
      have := norm_inv_entry_le_localMatrixSize v (dg fun a => ϖ ^ L a) b b
      have e5 : (dg fun a => ϖ ^ L a : GL (Fin f.n) (v.adicCompletion k)).inv b b = ((ϖ ^ L b)⁻¹ : (v.adicCompletion k)ˣ).val := diagonal_apply_eq _ _
      rw [e5] at this
      rw [Pi.mul_apply, mul_inv, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, ha1, inv_one, one_mul]; exact this
    calc _ ≤ localMatrixSize v (dg fun a => ϖ ^ L a) * localMatrixSize v (dg fun a => ϖ ^ L a) * ‖ϖ.val‖ ^ k₂ :=
          mul_le_mul_of_nonneg_right (mul_le_mul e1 e2 (norm_nonneg _) (szv_nonneg v _)) (by positivity)
      _ = ‖ϖ.val‖ ^ k₂ * (localMatrixSize v (dg fun a => ϖ ^ L a) * localMatrixSize v (dg fun a => ϖ ^ L a)) := by ring
      _ ≤ 1 := hk₂

end GeneralLinearForms.Proofs₂.GammaRecurrenceRelation
