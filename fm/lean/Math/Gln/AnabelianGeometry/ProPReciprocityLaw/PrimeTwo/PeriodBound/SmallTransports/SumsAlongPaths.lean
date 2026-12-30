import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.TaylorSums
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.SmallDiscValues

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Flow
open Filter Topology MvPowerSeries ProP.Comparison Two.Hecke MumfordTateTateForms.LG MumfordTateTateForms.LG.LevelRing

variable (ι : ℂ ≃+* ℂ_[2]) {n : ℕ} {f : Fn n} {u u' : (Fin n → ℂ) → Fin n → ℂ} {ε δ : ℝ}

variable (n) in
def small : Filter (Fin n → ℂ) := comap (ι ∘ ·) (𝓝 0)

variable (n) in
abbrev convergent : Subring (Fn n) := W.GermsWithSeriesIn (ι : ℂ →+* ℂ_[2]) (W.Cv n 2)

def HasRadius (r : ℝ) (f : Fn n) : Prop :=
  AnalyticAt ℂ f 0 ∧ ∃ M : ℝ, ∀ d, ‖ι ((MumfordTateTateForms.tc f).coeff d)‖ * r ^ d.degree ≤ M

def taylorSum (f : Fn n) (x : Fin n → ℂ) : ℂ :=
  ι.symm (∑' d : Fin n →₀ ℕ, ι ((MumfordTateTateForms.tc f).coeff d) * ∏ i, ι (x i) ^ d i)

structure IsConvergentMap (u : (Fin n → ℂ) → Fin n → ℂ) : Prop where
  zero : u 0 = 0
  mem : ∀ i, (u · i) ∈ convergent ι n

def sumMap (u : (Fin n → ℂ) → Fin n → ℂ) (x : Fin n → ℂ) : Fin n → ℂ := fun i => taylorSum ι (u · i) x

structure IsPath (ε : ℝ) (p : ℂ → Fin n → ℂ) (s : Fin n → ℂ) : Prop where
  zero : p 0 = 0
  bounded : ∀ i, IsBoundedGerm ι ε (p · i)
  sumsTo : ∀ i, SumsTo ι (p · i) (s i)

variable (n) in
def paths : Filter ((ℂ → Fin n → ℂ) × (Fin n → ℂ)) := ⨅ ε > (0 : ℝ), 𝓟 {x | IsPath ι ε x.1 x.2}

theorem eventually_isPath (h : 0 < ε) : ∀ᶠ x in paths ι n, IsPath ι ε x.1 x.2 :=
  mem_iInf_of_mem ε (mem_iInf_of_mem h (mem_principal_self _))

theorem hasBasis_small : (small ι n).HasBasis (fun ε : ℝ => 0 < ε) fun ε => {s | ∀ i, ‖ι (s i)‖ ≤ ε} :=
  (Metric.nhds_basis_closedBall.comap _).congr (fun _ => .rfl) fun ε h => by
    ext s
    simp [pi_norm_le_iff_of_nonneg h.le]

variable {ι}

theorem sumsTo_congr {F G : ℂ → ℂ} {v : ℂ} (h : SumsTo ι F v) (e : ∀ᶠ z in 𝓝 0, F z = G z) :
    SumsTo ι G v :=
  ⟨h.1.congr e, by simpa only [HasTaylorSum, Filter.EventuallyEq.iteratedDeriv_eq _ e] using h.2⟩

theorem sumsTo_norm_le {F : ℂ → ℂ} {v : ℂ} (h : SumsTo ι F v) (b : IsBoundedGerm ι ε F) : ‖ι v‖ ≤ ε := by
  obtain ⟨v', h', le⟩ := b.exists_sumsTo
  rwa [h.unique h' (.of_forall fun _ => rfl)]

theorem sumsTo_aeval {R J : Type} [CommRing R] [Algebra R ℂ] {F : ℂ → J → ℂ} {v : J → ℂ}
    (h : ∀ j, SumsTo ι (F · j) (v j)) (P : MvPolynomial J R) :
    SumsTo ι (fun z => MvPolynomial.aeval (F z) P) (MvPolynomial.aeval v P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.aeval_C] using .const _
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P j hP => simpa only [map_mul, MvPolynomial.aeval_X] using hP.mul (h j)

theorem sumsTo_matrix_mul {I J K : Type} [Fintype J] {F : ℂ → Matrix I J ℂ} {G : ℂ → Matrix J K ℂ}
    {A : Matrix I J ℂ} {B : Matrix J K ℂ} (h : ∀ i j, SumsTo ι (F · i j) (A i j))
    (h' : ∀ i j, SumsTo ι (G · i j) (B i j)) (i k) : SumsTo ι (fun z => (F z * G z) i k) ((A * B) i k) :=
  .sum _ fun j => (h i j).mul (h' j k)

theorem mem_convergent (h : AnalyticAt ℂ f 0) {M C : ℝ}
    (b : ∀ d, ‖ι ((MumfordTateTateForms.tc f).coeff d)‖ ≤ M * C ^ d.degree) : f ∈ convergent ι n := by
  refine ⟨h, ((eventually_ge_atTop |M|).and (eventually_ge_atTop |C|)).mono fun c ⟨hM, hC⟩ d =>
    (b d).trans ((le_abs_self _).trans ?_)⟩
  have := (abs_nonneg _).trans hM
  rw [abs_mul, abs_pow, pow_succ']
  gcongr

theorem HasRadius.mem {r : ℝ} (h : HasRadius ι r f) (hr : 0 < r) : f ∈ convergent ι n :=
  let ⟨M, b⟩ := h.2
  mem_convergent h.1 (M := M) (C := r⁻¹) fun d => by
    rw [inv_pow, le_mul_inv_iff₀ (by positivity)]
    exact b d

theorem IsPath.tendsto {p : ℂ → Fin n → ℂ} {s} (h : IsPath ι ε p s) : Tendsto p (𝓝 0) (𝓝 0) :=
  h.zero ▸ (continuousAt_pi.2 fun i => (h.sumsTo i).1.continuousAt).tendsto

theorem IsPath.comp {q : ℂ} {p : ℂ → Fin n → ℂ} {s} (h : IsPath ι ‖ι q‖ p s) (hq : q ≠ 0)
    (hf : AnalyticAt ℂ f 0) (B : BoundedBy δ (W.T (ι : ℂ →+* ℂ_[2]) (f ∘ (q • ·)))) :
    IsBoundedGerm ι δ (fun z => f (p z)) ∧ SumsTo ι (fun z => f (p z)) (taylorSum ι f s) := by
  have H i : IsBoundedGerm ι 1 fun z => q⁻¹ * p z i :=
    ((IsBoundedGerm.const le_rfl).mul (h.bounded i)).mono (by simp [hq])
  choose P hP bP using H
  have c i : constantCoeff (P i) = 0 := by simp [(hP i).constantCoeff_eq, h.zero]
  have c' i : constantCoeff (map (ι : ℂ →+* ℂ_[2]) (P i)) = 0 := by simp [c]
  have e := map_subst (h := (ι : ℂ →+* ℂ_[2])) (hasSubst_of_constantCoeff_zero c) (MumfordTateTateForms.tc (f ∘ (q • ·)))
  have T : HasTaylor (fun z : Unit → ℂ => f (p (2⁻¹ * z ()))) (subst P (MumfordTateTateForms.tc (f ∘ (q • ·)))) := by
    simpa [hq] using (hasTaylor (hf.comp_of_eq (W.analyticAt_const_smul_id q 0) (smul_zero q))).comp
      (φ := fun z => q⁻¹ • p (2⁻¹ * z ())) hP (by simp [h.zero])
  have S := sumsTo_evalAt (ι := ι) (F := fun z => f (p z)) T (e ▸ B.subst c' bP)
  have value i := ι.eq_symm_apply.1 <| ((SumsTo.const q⁻¹).mul (h.sumsTo i)).unique
    (sumsTo_evalAt (F := fun z => q⁻¹ * p z i) (hP i) (bP i)) (.of_forall fun _ => rfl)
  rw [e, ← W.T, evalAt_subst B.isConvergent c' bP norm_const_two_lt] at S
  refine ⟨⟨_, T, e ▸ B.subst c' bP⟩, ?_⟩
  convert S using 1
  refine congrArg _ (tsum_congr fun d => ?_)
  simp only [← value, W.scale _ q d f hf, map_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
  have : ι q ≠ 0 := by simpa
  simp [W.T]
  field_simp

theorem eventually_sumsTo_of_hasRadius {r : ℝ} (hr : 0 < r) : ∀ᶠ x in paths ι n, ∀ f, HasRadius ι r f →
    SumsTo ι (fun z => f (x.1 z)) (taylorSum ι f x.2) := by
  obtain ⟨q, pos, lt⟩ := ι.surjective.exists.1 (NormedField.exists_norm_lt ℂ_[2] hr)
  filter_upwards [eventually_isPath ι pos] with x h f ⟨hf, M, b⟩
  refine (h.comp (by simpa using pos) hf (δ := M) fun d => le_trans ?_ (b d)).2
  rw [W.scale _ q d f hf, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le lt.le _) (norm_nonneg _)

theorem eventually_bounded (hf : f ∈ convergent ι n) (zero : f 0 = 0) (hδ : 0 < δ) : ∀ᶠ x in paths ι n,
    IsBoundedGerm ι δ (fun z => f (x.1 z)) ∧ SumsTo ι (fun z => f (x.1 z)) (taylorSum ι f x.2) := by
  obtain ⟨k, b⟩ := (W.eventually_isSmallOnDisc_comp_smul hf hδ).exists
  filter_upwards [eventually_isPath ι (norm_pos_iff.2 (W.pk0 (ι : ℂ →+* ℂ_[2]) k))] with x h
  exact h.comp (by simp) hf.1 fun d => (b.le d).trans (by simp [zero, hδ.le])

theorem eventually_exists_sumsTo (hf : f ∈ convergent ι n) (hδ : 0 < δ) :
    ∀ᶠ x in paths ι n, ∃ c, SumsTo ι (fun z => f (x.1 z)) c ∧ ‖ι (c - f 0)‖ ≤ δ := by
  filter_upwards [eventually_bounded (sub_mem hf (W.const_mem_convergentGerms (f 0))) (sub_self _) hδ] with x ⟨b, h⟩
  exact ⟨_, sumsTo_congr (h.add (.const (f 0))) (by simp), by simpa using sumsTo_norm_le h b⟩

theorem tendsto_line : Tendsto (fun s => (fun z : ℂ => z • s, s)) (small ι n) (paths ι n) := by
  simp only [paths, tendsto_iInf, tendsto_principal]
  intro ε hε
  filter_upwards [(hasBasis_small ι).mem_of_mem (half_pos hε)] with s hs
  exact ⟨zero_smul .., fun i => .linear (by linarith [hs i]), fun i => by
    simpa using (SumsTo.id (ι := ι)).mul (.const (s i))⟩

theorem tendsto_sum : Tendsto Prod.snd (paths ι n) (small ι n) :=
  (hasBasis_small ι).tendsto_right_iff.2 fun _ hε =>
    (eventually_isPath ι hε).mono fun _ h i => sumsTo_norm_le (h.sumsTo i) (h.bounded i)

namespace IsConvergentMap

theorem tendsto_paths (h : IsConvergentMap ι u) :
    Tendsto (fun x => (fun z => u (x.1 z), sumMap ι u x.2)) (paths ι n) (paths ι n) := by
  refine tendsto_iInf.2 fun ε => tendsto_iInf.2 fun hε => tendsto_principal.2 ?_
  filter_upwards [eventually_isPath ι hε,
    eventually_all.2 fun i => eventually_bounded (h.mem i) (congrFun h.zero i) hε] with x hx H
  exact ⟨by simp [hx.zero, h.zero], fun i => (H i).1, fun i => (H i).2⟩

theorem tendsto_small (h : IsConvergentMap ι u) : Tendsto (sumMap ι u) (small ι n) (small ι n) :=
  tendsto_sum.comp (h.tendsto_paths.comp tendsto_line)

theorem eventually_inverse (h : IsConvergentMap ι u) (h' : IsConvergentMap ι u')
    (e : ∀ᶠ x in 𝓝 0, u' (u x) = x) : ∀ᶠ s in small ι n, sumMap ι u' (sumMap ι u s) = s := by
  have path := eventually_isPath ι (n := n) one_pos
  filter_upwards [tendsto_line.eventually
    (path.and (h.tendsto_paths.eventually (h'.tendsto_paths.eventually path)))] with s ⟨a, b⟩
  exact funext fun i => (b.sumsTo i).unique (a.sumsTo i)
    ((a.tendsto.eventually e).mono fun _ e => congrFun e i)

end IsConvergentMap
end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Flow
