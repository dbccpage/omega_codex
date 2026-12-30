import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.Statement
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.Embeddings
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.QuadraticCharacterSign
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
section
open NumberField Filter Complex Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.ArchimedeanFunctionalEquation
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct

theorem ev_ne {h : ℂ → ℂ} (hd : Differentiable ℂ h) (h0 : h ≠ 0) (z : ℂ) : ∀ᶠ s in 𝓝[≠] z, h s ≠ 0 := by
  have an : AnalyticOnNhd ℂ h Set.univ := fun x _ => hd.analyticAt x
  rcases (an z (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with e | e
  · exact absurd (an.eq_of_eventuallyEq (g := 0) (fun x _ => analyticAt_const) e) h0
  · exact e

theorem ev_shift {h : ℂ → ℂ} (hd : Differentiable ℂ h) (h0 : h ≠ 0) (u z : ℂ) : ∀ᶠ s in 𝓝[≠] z, h (s + u) ≠ 0 := by
  refine ev_ne (h := fun s => h (s + u)) (hd.comp (differentiable_id.add_const u)) (fun e => h0 (funext fun x => ?_)) z
  have := congrFun e (x - u)
  simpa using this

theorem eq0 {F : ℂ → ℂ} {z : ℂ} (hF : ContinuousAt F z) (H : ∀ᶠ s in 𝓝[≠] z, F s = 0) : F z = 0 :=
  tendsto_nhds_unique (hF.tendsto.mono_left nhdsWithin_le_nhds)
    ((tendsto_const_nhds (x := (0 : ℂ))).congr' (H.mono fun _ e => e.symm))

theorem continuous_invGammaComplex (l : ℤ) : Continuous (RankinSelbergTheory.iC l) := by
  unfold RankinSelbergTheory.iC
  exact (differentiable_Gammaℂ_inv.comp (differentiable_id.add_const _)).continuous

theorem invGammaComplex_ne_zero (l : ℤ) {s : ℂ} (h : 0 < s.re) : RankinSelbergTheory.iC l s ≠ 0 := by
  unfold RankinSelbergTheory.iC
  have : ((l.natAbs : ℂ) / 2).re = (l.natAbs : ℝ) / 2 := by simp
  have hp : 0 < (s + (l.natAbs : ℂ) / 2).re := by rw [add_re, this]; positivity
  refine inv_ne_zero ?_
  rw [Gammaℂ_def]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (by
    rw [cpow_def_of_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero))]; exact exp_ne_zero _)) (Complex.Gamma_ne_zero_of_re_pos hp)

theorem continuousAt_complexGammaFactor₄ (l : ℤ) (r : ℝ) {z : ℂ} (h : z.re < 1) : ContinuousAt (gC l (r * I)) z := by
  unfold gC
  refine ContinuousAt.div ?_ ?_ (invGammaComplex_ne_zero l (by simp; linarith))
  · exact continuousAt_const.mul ((continuous_invGammaComplex l).continuousAt.comp (by fun_prop))
  · exact (continuous_invGammaComplex l).continuousAt.comp (by fun_prop)

theorem complexGammaFactor_shift (l : ℤ) (r : ℝ) (u s : ℂ) : gC (0 + l) (u + r * I) s = gC l (r * I) (s + u) := by
  unfold gC
  rw [zero_add]
  congr 2
  · ring_nf
  · ring_nf

end BaseChangeAndInduction.ArchimedeanFunctionalEquation
end
end
section
open NumberField Filter Complex Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.ArchimedeanFunctionalEquation
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
variable [Fact AutomorphicRepresentationsGL.CharCusp]

theorem realChar_parity (e : ℕ) {y : ℝ} (hy : y ≠ 0) : chR (decide (e % 2 = 1)).toNat 0 y = chR e 0 y := by
  have hs : ((SignType.sign y : ℝ) : ℂ) = 1 ∨ ((SignType.sign y : ℝ) : ℂ) = -1 := by
    rcases hy.lt_or_gt with h | h
    · right; simp [sign_neg h]
    · left; simp [sign_pos h]
  unfold chR
  congr 1
  rcases Nat.mod_two_eq_zero_or_one e with h | h
  · have ev : Even e := Nat.even_iff.2 h
    rcases hs with q | q <;> simp [q, h, ev.neg_one_pow]
  · have od : Odd e := Nat.odd_iff.2 h
    rcases hs with q | q <;> simp [q, h, od.neg_one_pow]

theorem gl_one_entry_ne_zero₂ (b : GL (Fin 1) ℝ) (a : Fin 1) : b.val a a ≠ 0 := by
  have h := (Matrix.isUnit_iff_isUnit_det _).1 b.isUnit
  rw [Matrix.det_fin_one] at h
  rw [Subsingleton.elim a 0]
  exact h.ne_zero

theorem prin_chR_parity (e : ℕ) : principalSeriesKFinite (fun _ : Fin 1 => chR (decide (e % 2 = 1)).toNat 0) = principalSeriesKFinite fun _ : Fin 1 => chR e 0 := by
  have hk : ∀ (b : GL (Fin 1) ℝ) a, chR (decide (e % 2 = 1)).toNat 0 (b.val a a) = chR e 0 (b.val a a) :=
    fun b a => realChar_parity e (gl_one_entry_ne_zero₂ b a)
  refine Set.ext fun f => ⟨fun h => ⟨h.1, h.2.1, fun b g t => (h.2.2 b g t).trans ?_⟩,
    fun h => ⟨h.1, h.2.1, fun b g t => (h.2.2 b g t).trans ?_⟩⟩
  · simp only [hk]
  · simp only [hk]

theorem sgn_of (χ : Hecke k) (e : ℕ) (hR : ∀ w (y : ℝˣ), (χ.re w y : ℂ) = chR e 0 y)
    (hC : ∀ w (y : ℂˣ), (χ.co w y : ℂ) = 1) : RankinSelbergTheory.SgnInf χ.cusp fun _ => e := by
  have I := LocalHarmonicAnalysis.locAll.2.1
  refine ⟨fun w => ?_, fun w => ?_⟩
  · obtain ⟨β, a, ε, -, -, he, hM⟩ := (((I k 1 χ.cusp).1 w).1 _).2 rfl
    have p := Hecke.parR_cusp I χ w (decide (e % 2 = 1)) 0 0 fun y => by
      simpa [realChar_parity e y.ne_zero] using hR w y
    rw [p] at he
    have ha : ∀ i, a i = (.inl (decide (e % 2 = 1), 0), 0) := fun i => by
      have : a i ∈ Finset.univ.val.map a := Multiset.mem_map_of_mem _ (Finset.mem_univ i)
      rw [← he] at this
      exact Multiset.mem_singleton.1 this
    have hs : realInducingCharacter β a ε = fun _ => chR (decide (e % 2 = 1)).toNat 0 := by
      funext i; simp [realInducingCharacter, ha]
    have hst : realStandardModule β a ε = Submodule.span ℂ (principalSeriesKFinite fun _ : Fin 1 => chR e 0) := by
      unfold realStandardModule
      rw [hs, ← prin_chR_parity e]
      congr 1
      ext f
      exact ⟨(·.1), fun hf => ⟨hf, fun x y _ _ l => absurd l (by simp [Subsingleton.elim x y])⟩⟩
    exact ⟨_, le_rfl, Loc.isGK_span_prin, hst ▸ hM⟩
  · obtain ⟨A, -, hA, hM⟩ := (((I k 1 χ.cusp).2 w).1 _).2 rfl
    have e1 : χ.cusp.parC w = {(0, 0)} := Hecke.complexParam_cusp_eq I _ w 0 0 fun z => by rw [hC]; simp [chC]
    have e2 : A 0 = (0, 0) := by
      have : (Finset.univ.val.map A : Multiset (ℤ × ℂ)) = {A 0} := by simp [Finset.univ_unique]
      rw [e1, this] at hA
      exact (Multiset.singleton_inj.1 hA).symm
    have eA : (fun i => chC (A i).1 (A i).2) = fun _ : Fin 1 => chC 0 0 := funext fun i => by
      rw [Subsingleton.elim i 0, e2]
    exact ⟨_, le_rfl, Loc.isGK_span_prin, eA ▸ hM⟩

theorem eta_sgn (C : CycExt k k' 2 s σ η) [IsTotallyComplex k'] (e : ℕ) :
    RankinSelbergTheory.SgnInf (η.pow e).cusp fun _ => e := by
  refine sgn_of _ e (fun w y => ?_) (fun w y => Ar.co_eta C Nat.prime_two e w y)
  have e2 : (η.pow e).re w y = η.re w y ^ (e : ℤ) := by simp [Hecke.re, Hecke.pow]
  rw [e2, zpow_natCast, Units.val_pow_eq_pow_val, QuadraticCharacterInduction.eta_re C w y]
  simp [chR]

theorem heckeCharCompNorm_cyclicChar_pow (C : CycExt k k' d s σ η) (j : ℕ) : LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le (η.pow j) = Hecke.one k' := by
  obtain ⟨χ, hχ, ha⟩ := C.eta
  have hc : Continuous χ := cont_fin (N := k') inferInstance fun g hg => (hχ g).2 hg
  have hc' : Continuous (χ.comp (Subgroup.inclusion (CharactersWithLocalConditions.Gal_anti C.le))) :=
    hc.comp (continuous_inclusion (CharactersWithLocalConditions.Gal_anti C.le))
  have a' := AutomorphicTensorProduct.isArt_res C.le hc ha
  have h1 : ∀ x, (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le η).χ x = 1 := fun x => by
    have := IsArt.pow hc' a' 1 (fun g => by
      rw [pow_one]; exact (hχ _).2 g.2) x
    simpa using this
  refine Hecke.ext' fun x => ?_
  have e : (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le (η.pow j)).χ x = (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le η).χ x ^ (j : ℤ) := rfl
  rw [e, h1]
  simp [Hecke.one]
end BaseChangeAndInduction.ArchimedeanFunctionalEquation
end
end
section
open NumberField Filter Complex Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.ArchimedeanFunctionalEquation
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct
variable [Fact AutomorphicRepresentationsGL.CharCusp]

theorem strip_ev {p q : ℝ} {z : ℂ} (h1 : p < z.re) (h2 : z.re < q) : ∀ᶠ t in 𝓝[≠] z, p < t.re ∧ t.re < q := by
  have h : {t : ℂ | p < t.re ∧ t.re < q} ∈ 𝓝 z :=
    (continuous_re.isOpen_preimage _ (isOpen_Ioo (a := p) (b := q))).mem_nhds (show z ∈ re ⁻¹' Set.Ioo p q from ⟨h1, h2⟩)
  exact nhdsWithin_le_nhds h

theorem archimedean_niceness_of_tate (hMul : Mul22) (hT : TateG) (hFE : RankinSelbergTheory.GlobalFunctionalEquation₂) : QuadraticBaseChangeDatum.ArchimedeanGammaIdentity₃ := by
  intro k k' _ _ s σ η C tc π Sg τ e u₁ u₂ e' t' l r c a b hπ hSg hτ hM hd hre hDu hW hAt hc0 hc1 hBlk hGam z hz1 hz2
  have := tc
  have uχ : (η.pow e).cusp.Unitary := BaseChangeAndInduction.Ar.unitary_cyclicChar_pow C Nat.prime_two e
  have hχ : UH (η.pow e) := (Hecke.unitary_iff _).1 uχ
  have uτ : τ.cusp.Unitary := (Hecke.unitary_iff _).2 hτ
  have u1 : (Hecke.one k').cusp.Unitary := AutomorphicTensorProduct.Ar.unitary_cusp_hecke_one
  obtain ⟨a₁, b₁, h₁⟩ := hFE k 2 1 Sg (η.pow e).cusp two_pos one_pos hSg uχ
  have g₁ := h₁ Sg _ hSg uχ (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨x, y, h₂⟩ := hFE k' 1 1 τ.cusp (Hecke.one k').cusp one_pos one_pos uτ u1
  have g₂ := h₂ τ.cusp _ uτ u1 (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  have M := hMul k Sg π (η.pow e).cusp e u₁ u₂ a b a₁ b₁ hSg hπ uχ hDu hM hd (eta_sgn C e) hGam g₁
  have hE : IsEmpty (RP k') := ⟨fun w => by
    have := tc.isComplex w.1; exact (InfinitePlace.not_isReal_iff_isComplex.2 this) w.2⟩
  set Cc : ℂ := ∏ᶠ v, c v with hCc
  let F : ℂ → ℂ := fun s => ∏ w, gC (l w) (r w * I) s
  have hF : ∀ {s : ℂ}, s.re < 1 → ContinuousAt F s := fun h =>
    tendsto_finsetProd _ fun w _ => continuousAt_complexGammaFactor₄ (l w) (r w) h
  have B : ∀ s, Cc * x s * b₁ s = a₁ s * y s := fun s => by
    have := hBlk (η.pow e) x y (fun _ => a₁) (fun _ => b₁) hχ
      (by rw [heckeCharCompNorm_cyclicChar_pow C e, Hecke.one_cusp_twist]; exact g₂)
      (fun π' h => by
        rw [Multiset.mem_singleton] at h; subst h; rw [Hecke.one_cusp_twist]; exact g₁) s
    simpa using this
  have Tt : ∀ s : ℂ, 0 < s.re → s.re < 1 → x s = y s * F s := fun s h0 h1 => by
    have := (hT k' τ hτ).2 e' t' l r x y hAt g₂ s h0 h1
    simpa [F] using this
  have A1 : ∀ s : ℂ, 0 < s.re → s.re < 1 → a₁ s = Cc * b₁ s * F s := by
    intro s h0 h1
    have := eq0 (F := fun s => a₁ s - Cc * b₁ s * F s) (z := s)
      (g₁.1.continuous.continuousAt.sub ((continuousAt_const.mul g₁.2.1.continuous.continuousAt).mul (hF h1))) ?_
    · exact sub_eq_zero.1 this
    filter_upwards [strip_ev h0 h1, ev_ne g₂.2.1 g₂.2.2.2.1 s] with t ht hy
    have b := B t
    rw [Tt t ht.1 ht.2] at b
    refine mul_right_cancel₀ hy ?_
    linear_combination -b
  have hα1 := (le_max_left |u₁.re| |u₂.re|)
  have hα2 := (le_max_right |u₁.re| |u₂.re|)
  have R : ∀ {t : ℂ} {u : ℂ}, |u.re| ≤ max |u₁.re| |u₂.re| → max |u₁.re| |u₂.re| < t.re →
      t.re < 1 - max |u₁.re| |u₂.re| → 0 < (t + u).re ∧ (t + u).re < 1 := fun h p q => by
    have := abs_le.1 h
    rw [add_re]; constructor <;> linarith [this.1, this.2]
  have c1 : ContinuousAt (fun t => F (t + u₁)) z :=
    ContinuousAt.comp (g := F) (hF (R hα1 hz1 hz2).2) (by fun_prop)
  have c2 : ContinuousAt (fun t => F (t + u₂)) z :=
    ContinuousAt.comp (g := F) (hF (R hα2 hz1 hz2).2) (by fun_prop)
  have key := eq0 (F := fun t => a t - b t * Cc ^ 2 * (F (t + u₁) * F (t + u₂))) (z := z)
    (hGam.1.continuous.continuousAt.sub ((hGam.2.1.continuous.continuousAt.mul continuousAt_const).mul (c1.mul c2))) (by
      filter_upwards [strip_ev hz1 hz2, ev_shift g₁.2.1 g₁.2.2.2.1 u₁ z, ev_shift g₁.2.1 g₁.2.2.2.1 u₂ z] with t ht n1 n2
      have m := M t
      have r1 := R hα1 ht.1 ht.2
      have r2 := R hα2 ht.1 ht.2
      rw [A1 _ r1.1 r1.2, A1 _ r2.1 r2.2] at m
      refine mul_right_cancel₀ (mul_ne_zero n1 n2) ?_
      linear_combination m)
  have P : ∏ w, QuadraticBaseChangeDatum.datumArchGammaFactor u₁ u₂ w (l w) (r w) z = F (z + u₁) * F (z + u₂) := by
    simp only [QuadraticBaseChangeDatum.datumArchGammaFactor, F]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => by rw [complexGammaFactor_shift, complexGammaFactor_shift]
  rw [P]
  exact sub_eq_zero.1 key
end BaseChangeAndInduction.ArchimedeanFunctionalEquation
end
end
section
noncomputable section
namespace BaseChangeAndInduction
theorem datum_archimedean_niceness [Fact AutomorphicRepresentationsGL.CharCusp] (hMul : Mul22) (hT : TateG) (hFE : RankinSelbergTheory.GlobalFunctionalEquation₂) : QuadraticBaseChangeDatum.ArchimedeanGammaIdentity₃ := ArchimedeanFunctionalEquation.archimedean_niceness_of_tate hMul hT hFE
end BaseChangeAndInduction
end
end
