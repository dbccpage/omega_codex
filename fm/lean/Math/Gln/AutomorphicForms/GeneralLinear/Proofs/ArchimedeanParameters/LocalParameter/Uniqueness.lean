import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.OpenCellSections
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalParameterUniqueness₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

section
variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem exists_forall_placeComponent_eq (A : UniformInfinitePlaces k 𝕜 ι) (g : ι → GL (Fin n) 𝕜) : ∃ x : GL (Fin n) (EE k), ∀ i, A.gI i x = g i := by
  let M : Matrix (Fin n) (Fin n) (ι → 𝕜) := fun a b i => (g i).val a b
  let M' : Matrix (Fin n) (Fin n) (ι → 𝕜) := fun a b i => (g i).inv a b
  have h1 : M * M' = 1 := by
    ext a b i
    rw [Matrix.mul_apply, Finset.sum_apply]
    have : ((g i).val * (g i).inv) a b = (1 : Matrix (Fin n) (Fin n) 𝕜) a b := by rw [(g i).val_inv]
    rw [Matrix.mul_apply] at this
    simp only [Pi.mul_apply]
    rw [show (∑ c, M a c i * M' c b i) = ∑ c, (g i).val a c * (g i).inv c b from rfl, this]
    by_cases e : a = b <;> simp [Matrix.one_apply, e]
  have h2 : M' * M = 1 := by
    ext a b i
    rw [Matrix.mul_apply, Finset.sum_apply]
    have : ((g i).inv * (g i).val) a b = (1 : Matrix (Fin n) (Fin n) 𝕜) a b := by rw [(g i).inv_val]
    rw [Matrix.mul_apply] at this
    simp only [Pi.mul_apply]
    rw [show (∑ c, M' a c i * M c b i) = ∑ c, (g i).inv a c * (g i).val c b from rfl, this]
    by_cases e : a = b <;> simp [Matrix.one_apply, e]
  refine ⟨GeneralLinearGroup.map A.E.symm.toRingHom ⟨M, M', h1, h2⟩, fun i => ?_⟩
  apply Units.ext
  ext a b
  show A.E (A.E.symm (M a b)) i = _
  rw [RingEquiv.apply_symm_apply]

theorem fourier_coeff_zero_eq_zero [AdeleTopologyProperties k] (c : k) (j : ℕ) : coF c (0 : G k n → ℂ) j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext g
    show step c _ (coF c 0 j) g = 0
    rw [ih]
    simp [step, avg]

end

theorem prod_inj (A B : Multiset ℂ) (h : ∀ u : ℂ, (A.map (u + ·)).prod = (B.map (u + ·)).prod) : A = B := by
  have ev : ∀ (T : Multiset ℂ) (u : ℂ), ((T.map fun a => (X - C (-a) : ℂ[X])).prod).eval u = (T.map (u + ·)).prod := by
    intro T u
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
    simp
  have hp : (A.map fun a => (X - C (-a) : ℂ[X])).prod = (B.map fun a => (X - C (-a) : ℂ[X])).prod :=
    Polynomial.funext fun u => by rw [ev, ev, h u]
  have r : ∀ T : Multiset ℂ, ((T.map fun a => (X - C (-a) : ℂ[X])).prod).roots = T.map fun a => -a := by
    intro T
    have := Polynomial.roots_multiset_prod_X_sub_C (T.map fun a => -a)
    rwa [Multiset.map_map] at this
  have := congrArg Polynomial.roots hp
  rw [r, r] at this
  exact Multiset.map_injective neg_injective this

theorem inf_uniq {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H) (v : H → ℂ) (g₀ : H) (h0 : v g₀ ≠ 0) (A B : Multiset ℂ)
    (hA : InfAt j v A) (hB : InfAt j v B) : A = B :=
  prod_inj A B fun u => mul_right_cancel₀ h0 ((hA.2.2 u g₀).symm.trans (hB.2.2 u g₀))

theorem eig_par {k : Type} [Field k] [NumberField k] {f : Form k} (h : Eigen f) : ∃ (S : Finset (Pl k)) (a : Sys k), Par f S a := by
  have hfin : {v : Pl k | ¬ ∃ a, Sat v f.φ a}.Finite := h
  refine ⟨hfin.toFinset, fun v => if e : ∃ a, Sat v f.φ a then e.choose else 0, fun v hv => ?_⟩
  have e : ∃ a, Sat v f.φ a := by
    by_contra hn; exact hv (hfin.mem_toFinset.2 hn)
  simp only [dif_pos e]; exact e.choose_spec

theorem main : ArchimedeanModels.PrincipalSeriesModelExists → St_cs → WhittakerAtOneNonvanishing → SatakeUniqueness.SatakeParametersUnique₂ → NumberFieldPlaces.St_q1 → ArchimedeanExponentsDependOnClass := by
  intro hmod hcs hnz hsat hq1 k _ _ _ _ 𝕜 _ _ _ μ ι _ A f g L L' hμ hf hfg hL hL' i
  haveI : Infinite (Pl k) := (hq1 k).2.1
  obtain ⟨n, fp, fφ, fc⟩ := f
  obtain ⟨m, gp, gφ, gc⟩ := g
  have hnm : n = m := by
    obtain ⟨v, a, h1, h2⟩ := hfg.exists
    exact h1.1.symm.trans h2.1
  subst hnm
  obtain ⟨S, a, hp⟩ := eig_par hf
  obtain ⟨M, 𝒰, _, hCS, hne, _⟩ := hcs k ⟨n, fp, fφ, fc⟩ S a hp
  obtain ⟨L₁, _, κ, ⟨y₀, hy₀, hκ⟩, hm⟩ := hmod k 𝕜 μ ι A 1 ⟨n, fp, fφ, fc⟩ M 𝒰 hμ (Or.inl rfl) hCS hne
  have hc0 : (((1 : ℤ) : 𝕜)) ≠ 0 := by simp
  choose F hF hF1 using fun j => hnz 𝕜 μ hμ n (((1 : ℤ) : 𝕜)) (L₁ j) hc0
  obtain ⟨v, hv𝒰, _, hSmA, hco⟩ := hm F hF
  have hv0 : v ≠ 0 := by
    intro e
    have t := hco y₀ 1 hy₀
    rw [e] at t
    have z : co (((1 : ℤ) : k)) 0 (⇑(0 : AdelicBoundedContinuous k n)) (y₀ * jE 1) = 0 := by
      rw [BoundedContinuousFunction.coe_zero]; unfold co; rw [fourier_coeff_zero_eq_zero]; rfl
    rw [z] at t
    refine mul_ne_zero hκ (Finset.prod_ne_zero_iff.2 fun w _ => ?_) t.symm
    rw [map_one]; exact hF1 w
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, v g₀ ≠ 0 := by
    by_contra hc; push_neg at hc
    exact hv0 (BoundedContinuousFunction.ext hc)
  have hCl := (hCS.2 v hv𝒰).1.resolve_left hv0
  have hCl' : InCuspidalClass ⟨n, gp, gφ, gc⟩ v := by
    obtain ⟨h1, h2, h3⟩ := hCl
    refine ⟨h1, ?_, h3⟩
    filter_upwards [hfg, h2] with u ⟨a, a1, a2⟩ ⟨b, b1, b2⟩
    have : a = b := hsat k ⟨n, fp, fφ, fc⟩ u a b a1 b1
    exact ⟨a, a2, this ▸ b2⟩
  have i1 := ((hL.2 v hCl i).2 hSmA)
  have i2 := ((hL'.2 v hCl' i).2 hSmA)
  refine ⟨inf_uniq _ _ g₀ hg₀ _ _ i1.1 i2.1, ?_⟩
  have := inf_uniq (jA A i) (fun g => conj (v g)) g₀ (by simpa using hg₀) _ _ i1.2 i2.2
  exact Multiset.map_injective (starRingEnd ℂ).injective this

end GeneralLinearForms.Proofs₂.LocalParameterUniqueness₂
