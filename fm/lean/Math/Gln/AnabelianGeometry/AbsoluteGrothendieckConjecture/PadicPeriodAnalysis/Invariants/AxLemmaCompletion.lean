import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.AxLemma.Main
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.AxRing

set_option linter.style.haveILetI false

open Polynomial

noncomputable section

theorem charZero_of_norm_prime_eq_inv {E : Type*} [NormedField E] [IsUltrametricDist E] {p : ℕ}
    (hp : p.Prime) (hpE : ‖(p : E)‖ = (p : ℝ)⁻¹) : CharZero E := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra hne
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hne p hp.ne_one
  have hp0 : (p : E) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hpE
    have : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hp.pos)
    linarith
  have hm0 : (m : E) = 0 := by
    push_cast at hn
    rcases mul_eq_zero.1 hn with h | h
    · exact (pow_ne_zero k hp0 h).elim
    · exact h
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).2 hm
  have hg := Nat.gcd_eq_gcd_ab p m
  rw [hcop.gcd_eq_one] at hg
  have h1 : (1 : E) = (p : E) * ((Nat.gcdA p m : ℤ) : E) := by
    have := congrArg (fun z : ℤ => (z : E)) hg
    push_cast at this
    rw [hm0, zero_mul, add_zero] at this
    exact this
  have hA : ‖((Nat.gcdA p m : ℤ) : E)‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one E _
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have := congrArg norm h1
  rw [norm_one, norm_mul, hpE] at this
  nlinarith [norm_nonneg ((Nat.gcdA p m : ℤ) : E), inv_pos.2 (show (0:ℝ) < p by exact_mod_cast hp.pos)]

theorem ax_lemma_topologicalClosure {E : Type} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
    {p : ℕ} (hp : p.Prime) (hpE : ‖(p : E)‖ = (p : ℝ)⁻¹) (K0 : Subfield E) (f : K0[X])
    (hfs : (f.map (algebraMap K0 E)).Splits)
    (x : E) (hx : x ∈ Subring.closure ((K0 : Set E) ∪ f.rootSet E)) (ε : ℝ)
    (hτ : ∀ τ : Subring.closure ((K0 : Set E) ∪ f.rootSet E) →+*
        Subring.closure ((K0 : Set E) ∪ f.rootSet E),
      (∀ c (hc : c ∈ K0), τ ⟨c, Subring.subset_closure (Or.inl hc)⟩ =
        ⟨c, Subring.subset_closure (Or.inl hc)⟩) →
      ‖(τ ⟨x, hx⟩ : E) - x‖ ≤ ε) :
    ∃ y ∈ K0.topologicalClosure, ‖x - y‖ ≤ (p : ℝ) ^ 2 * ε := by
  haveI hCZ : CharZero E := charZero_of_norm_prime_eq_inv hp hpE
  set Kc := K0.topologicalClosure with hKc
  have hp0 : (p : E) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hpE
    have : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hp.pos)
    linarith
  have hpK : ‖(p : Kc)‖ = (p : ℝ)⁻¹ := by
    rw [← hpE]; rfl
  letI : NontriviallyNormedField Kc := NontriviallyNormedField.ofNormNeOne
    ⟨(p : Kc), fun h => hp0 (by simpa using congrArg Subtype.val h), by
      rw [hpK]; exact ne_of_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))⟩
  haveI : CompleteSpace Kc := K0.isClosed_topologicalClosure.completeSpace_coe
  haveI : CharZero Kc := RingHom.charZero (algebraMap Kc E)
  let ιK : K0 →+* Kc := Subfield.inclusion K0.le_topologicalClosure
  set f' := f.map ιK with hf'
  have hcomp : (algebraMap Kc E).comp ιK = algebraMap K0 E := by ext; rfl
  have hf's : (f'.map (algebraMap Kc E)).Splits := by
    rw [hf', Polynomial.map_map, hcomp]; exact hfs
  have hroot : f'.rootSet E = f.rootSet E := by
    simp only [Polynomial.rootSet, Polynomial.aroots, hf', Polynomial.map_map, hcomp]
  set E' := IntermediateField.adjoin Kc (f'.rootSet E) with hE'
  haveI : IsSplittingField Kc E' f' := IntermediateField.adjoin_rootSet_isSplittingField hf's
  haveI : Normal Kc E' := Normal.of_isSplittingField f'
  haveI : FiniteDimensional Kc E' := IsSplittingField.finiteDimensional E' f'
  letI : NormedAlgebra Kc E' :=
    { toAlgebra := inferInstance
      norm_smul_le := fun c y => by
        rw [Algebra.smul_def]
        refine le_of_eq ?_
        change ‖((algebraMap Kc E' c * y : E') : E)‖ = ‖(c : E)‖ * ‖(y : E)‖
        rw [IntermediateField.coe_mul, norm_mul]
        rfl }
  have hK0E : ∀ c ∈ K0, c ∈ E' := fun c hc =>
    E'.algebraMap_mem (⟨c, K0.le_topologicalClosure hc⟩ : Kc)
  have hSE : Subring.closure ((K0 : Set E) ∪ f.rootSet E) ≤ E'.toSubalgebra.toSubring := by
    rw [Subring.closure_le]
    rintro z (hz | hz)
    · exact hK0E z hz
    · rw [← hroot] at hz
      exact IntermediateField.subset_adjoin Kc _ hz
  have hmap : ∀ σ : E' ≃ₐ[Kc] E', ∀ s (hs : s ∈ Subring.closure ((K0 : Set E) ∪ f.rootSet E)),
      ((σ ⟨s, hSE hs⟩ : E') : E) ∈ Subring.closure ((K0 : Set E) ∪ f.rootSet E) := by
    intro σ s hs
    induction hs using Subring.closure_induction with
    | mem z hz =>
      rcases hz with hz | hz
      · have : (⟨z, hSE (Subring.subset_closure (Or.inl hz))⟩ : E') =
            algebraMap Kc E' ⟨z, K0.le_topologicalClosure hz⟩ := rfl
        rw [this, σ.commutes]
        exact Subring.subset_closure (Or.inl hz)
      · apply Subring.subset_closure
        right
        have hz' : z ∈ f'.rootSet E := hroot ▸ hz
        rw [Polynomial.mem_rootSet] at hz'
        have h0 : Polynomial.aeval
            (⟨z, hSE (Subring.subset_closure (Or.inr hz))⟩ : E') f' = 0 := by
          have h := Polynomial.aeval_algHom_apply (IntermediateField.val E')
            (⟨z, hSE (Subring.subset_closure (Or.inr hz))⟩ : E') f'
          apply Subtype.ext
          exact h.symm.trans hz'.2
        have h1 : ((IntermediateField.val E') (σ ⟨z, hSE (Subring.subset_closure (Or.inr hz))⟩))
            ∈ f'.rootSet E := by
          rw [Polynomial.mem_rootSet, Polynomial.aeval_algHom_apply (IntermediateField.val E'),
            Polynomial.aeval_algEquiv, AlgHom.comp_apply, h0, map_zero, map_zero]
          exact ⟨hz'.1, rfl⟩
        exact (Set.ext_iff.mp hroot _).mp h1
    | zero =>
      show ((σ 0 : E') : E) ∈ _
      rw [map_zero]; exact Subring.zero_mem _
    | one =>
      show ((σ 1 : E') : E) ∈ _
      rw [map_one]; exact Subring.one_mem _
    | add a b ha hb iha ihb =>
      have : (⟨a + b, hSE (Subring.add_mem _ ha hb)⟩ : E') = ⟨a, hSE ha⟩ + ⟨b, hSE hb⟩ := rfl
      rw [this, map_add]
      exact Subring.add_mem _ iha ihb
    | neg a ha iha =>
      have : (⟨-a, hSE (Subring.neg_mem _ ha)⟩ : E') = -⟨a, hSE ha⟩ := rfl
      rw [this, map_neg]
      exact Subring.neg_mem _ iha
    | mul a b ha hb iha ihb =>
      have : (⟨a * b, hSE (Subring.mul_mem _ ha hb)⟩ : E') = ⟨a, hSE ha⟩ * ⟨b, hSE hb⟩ := rfl
      rw [this, map_mul]
      exact Subring.mul_mem _ iha ihb
  set S := Subring.closure ((K0 : Set E) ∪ f.rootSet E) with hS
  have hxE : x ∈ E' := hSE hx
  have hAx : ∀ σ : E' ≃ₐ[Kc] E', ‖σ ⟨x, hxE⟩ - ⟨x, hxE⟩‖ ≤ ε := by
    intro σ
    let τ : S →+* S :=
      { toFun := fun s => ⟨σ ⟨s, hSE s.2⟩, hmap σ s s.2⟩
        map_one' := by
          apply Subtype.ext
          show ((σ 1 : E') : E) = 1
          rw [map_one]; rfl
        map_mul' := fun a b => by
          apply Subtype.ext
          show ((σ (⟨a, hSE a.2⟩ * ⟨b, hSE b.2⟩) : E') : E) = _
          rw [map_mul]; rfl
        map_zero' := by
          apply Subtype.ext
          show ((σ 0 : E') : E) = 0
          rw [map_zero]; rfl
        map_add' := fun a b => by
          apply Subtype.ext
          show ((σ (⟨a, hSE a.2⟩ + ⟨b, hSE b.2⟩) : E') : E) = _
          rw [map_add]; rfl }
    have hfix : ∀ c (hc : c ∈ K0), τ ⟨c, Subring.subset_closure (Or.inl hc)⟩ =
        ⟨c, Subring.subset_closure (Or.inl hc)⟩ := by
      intro c hc
      ext
      have : (⟨c, hSE (Subring.subset_closure (Or.inl hc))⟩ : E') =
          algebraMap Kc E' ⟨c, K0.le_topologicalClosure hc⟩ := rfl
      change ((σ ⟨c, hSE (Subring.subset_closure (Or.inl hc))⟩ : E') : E) = c
      rw [this, σ.commutes]
      rfl
    exact hτ τ hfix
  obtain ⟨y, hy⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma.axLemmaFiniteNormal_normed (F := Kc) (E := E') hp hpK ⟨x, hxE⟩ ε hAx
  exact ⟨y, y.2, hy⟩

section Frac

variable {D : Type} [CommRing D] [IsDomain D] (v : AbsoluteValue D ℝ)

def fracAbsFun (z : FractionRing D) : ℝ :=
  v (Classical.choose (IsFractionRing.div_surjective (A := D) z)) /
    v (Classical.choose (Classical.choose_spec (IsFractionRing.div_surjective (A := D) z)))

theorem fracAbsFun_eq (a b : D) (hb : b ≠ 0) :
    fracAbsFun v (algebraMap D (FractionRing D) a / algebraMap D (FractionRing D) b) =
      v a / v b := by
  unfold fracAbsFun
  set z := algebraMap D (FractionRing D) a / algebraMap D (FractionRing D) b with hzdef
  obtain ⟨hy, hz⟩ := Classical.choose_spec (Classical.choose_spec
    (IsFractionRing.div_surjective (A := D) z))
  set a' := Classical.choose (IsFractionRing.div_surjective (A := D) z)
  set b' := Classical.choose (Classical.choose_spec (IsFractionRing.div_surjective (A := D) z))
  have inj := IsFractionRing.injective D (FractionRing D)
  have hb' : b' ≠ 0 := nonZeroDivisors.ne_zero hy
  have hb0 : algebraMap D (FractionRing D) b ≠ 0 := (map_ne_zero_iff _ inj).2 hb
  have hb0' : algebraMap D (FractionRing D) b' ≠ 0 := (map_ne_zero_iff _ inj).2 hb'
  have key : a' * b = a * b' := by
    apply inj
    rw [map_mul, map_mul]
    rw [hzdef, div_eq_div_iff hb0' hb0] at hz
    exact hz
  have hvb : v b ≠ 0 := (v.pos hb).ne'
  have hvb' : v b' ≠ 0 := (v.pos hb').ne'
  rw [div_eq_div_iff hvb' hvb, ← map_mul, ← map_mul, key]

theorem fracAbsFun_rep (z : FractionRing D) :
    ∃ a b : D, b ≠ 0 ∧ z = algebraMap D (FractionRing D) a / algebraMap D (FractionRing D) b := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := D) z
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, rfl⟩

theorem fracAbsFun_max (hv : ∀ a b, v (a + b) ≤ max (v a) (v b)) (x y : FractionRing D) :
    fracAbsFun v (x + y) ≤ max (fracAbsFun v x) (fracAbsFun v y) := by
  obtain ⟨a, b, hb, rfl⟩ := fracAbsFun_rep x
  obtain ⟨c, d, hd, rfl⟩ := fracAbsFun_rep y
  have inj := IsFractionRing.injective D (FractionRing D)
  have hb0 : algebraMap D (FractionRing D) b ≠ 0 := (map_ne_zero_iff _ inj).2 hb
  have hd0 : algebraMap D (FractionRing D) d ≠ 0 := (map_ne_zero_iff _ inj).2 hd
  rw [div_add_div _ _ hb0 hd0, ← map_mul, ← map_mul, ← map_mul, ← map_add,
    fracAbsFun_eq v _ _ (mul_ne_zero hb hd), fracAbsFun_eq v _ _ hb, fracAbsFun_eq v _ _ hd]
  have hvb := v.pos hb
  have hvd := v.pos hd
  rw [div_le_iff₀ (by rw [map_mul]; positivity), map_mul]
  refine (hv _ _).trans ?_
  rw [map_mul, map_mul, max_mul_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ v b * v d)]
  have e1 : v a / v b * (v b * v d) = v a * v d := by field_simp
  have e2 : v c / v d * (v b * v d) = v b * v c := by field_simp
  rw [e1, e2]

def fracAbsoluteValue (hv : ∀ a b, v (a + b) ≤ max (v a) (v b)) :
    AbsoluteValue (FractionRing D) ℝ where
  toFun := fracAbsFun v
  map_mul' x y := by
    obtain ⟨a, b, hb, rfl⟩ := fracAbsFun_rep x
    obtain ⟨c, d, hd, rfl⟩ := fracAbsFun_rep y
    rw [div_mul_div_comm, ← map_mul, ← map_mul, fracAbsFun_eq v _ _ (mul_ne_zero hb hd),
      fracAbsFun_eq v _ _ hb, fracAbsFun_eq v _ _ hd, map_mul, map_mul, div_mul_div_comm]
  nonneg' x := by
    obtain ⟨a, b, hb, rfl⟩ := fracAbsFun_rep x
    rw [fracAbsFun_eq v _ _ hb]
    exact div_nonneg (v.nonneg _) (v.nonneg _)
  eq_zero' x := by
    obtain ⟨a, b, hb, rfl⟩ := fracAbsFun_rep x
    have inj := IsFractionRing.injective D (FractionRing D)
    have hb0 : algebraMap D (FractionRing D) b ≠ 0 := (map_ne_zero_iff _ inj).2 hb
    rw [fracAbsFun_eq v _ _ hb, div_eq_zero_iff, div_eq_zero_iff]
    simp [hb, hb0, map_eq_zero_iff _ inj]
  add_le' x y := by
    refine (fracAbsFun_max v hv x y).trans (max_le ?_ ?_)
    · have : 0 ≤ fracAbsFun v y := by
        obtain ⟨a, b, hb, rfl⟩ := fracAbsFun_rep y
        rw [fracAbsFun_eq v _ _ hb]
        exact div_nonneg (v.nonneg _) (v.nonneg _)
      linarith
    · have : 0 ≤ fracAbsFun v x := by
        obtain ⟨a, b, hb, rfl⟩ := fracAbsFun_rep x
        rw [fracAbsFun_eq v _ _ hb]
        exact div_nonneg (v.nonneg _) (v.nonneg _)
      linarith

theorem fracAbsoluteValue_alg (hv : ∀ a b, v (a + b) ≤ max (v a) (v b)) (a : D) :
    fracAbsoluteValue v hv (algebraMap D (FractionRing D) a) = v a := by
  show fracAbsFun v _ = v a
  have := fracAbsFun_eq v a 1 one_ne_zero
  rwa [map_one, div_one, map_one, div_one] at this

end Frac

section Ring

variable {D : Type} [CommRing D] [IsDomain D]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem ax_lemma_domain_fraction (v : AbsoluteValue D ℝ)
    (hv : ∀ a b, v (a + b) ≤ max (v a) (v b)) {p : ℕ} (hp : p.Prime)
    (hpv : v (p : D) = (p : ℝ)⁻¹)
    (R : Subring D) (Z : Finset D) (hgen : ∀ d : D, d ∈ Subring.closure ((R : Set D) ∪ Z))
    (hZ : ∀ z ∈ Z, ∃ P : Polynomial R, P.Monic ∧ (P.map R.subtype).Splits ∧
      (P.map R.subtype).eval z = 0)
    (x : D) (ε : ℝ) (hτ : ∀ τ : D →+* D, (∀ r ∈ R, τ r = r) → v (τ x - x) ≤ ε)
    (η : ℝ) (hη : 0 < η) :
    ∃ k ∈ R, k ≠ 0 ∧ ∃ u ∈ R, v (k * x - u) ≤ v k * max ((p : ℝ) ^ 2 * ε) η := by
  classical
  set w := fracAbsoluteValue v hv with hw
  let ι : D →+* w.Completion := UniformSpace.Completion.coeRingHom.comp
    ((WithAbs.equiv w).symm.toRingHom.comp (algebraMap D (FractionRing D)))
  have hιn : ∀ d, ‖ι d‖ = v d := by
    intro d
    change ‖((WithAbs.toAbs w (algebraMap D (FractionRing D) d) : WithAbs w) :
      w.Completion)‖ = v d
    rw [UniformSpace.Completion.norm_coe]
    exact fracAbsoluteValue_alg v hv d
  haveI hUlt : IsUltrametricDist w.Completion := by
    apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    intro a b
    refine UniformSpace.Completion.induction_on₂ a b ?_ ?_
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · intro a b
      rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
      exact fracAbsFun_max v hv _ _
  have hpE : ‖((p : ℕ) : w.Completion)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast ι p, hιn, hpv]
  have hιinj : Function.Injective ι := by
    refine (injective_iff_map_eq_zero ι).2 fun d hd => ?_
    have := hιn d
    rw [hd, norm_zero] at this
    exact v.eq_zero.1 this.symm
  set K0 : Subfield w.Completion := Subfield.closure (Set.range (ι.comp R.subtype)) with hK0
  let ιR : R →+* K0 := (ι.comp R.subtype).codRestrict K0
    (fun r => Subfield.subset_closure ⟨r, rfl⟩)
  choose! P hPm hPs hPe using hZ
  set f : K0[X] := ∏ z ∈ Z, (P z).map ιR with hf
  have hcomp : (algebraMap K0 w.Completion).comp ιR = ι.comp R.subtype := by ext; rfl
  have hfmap : f.map (algebraMap K0 w.Completion) =
      ∏ z ∈ Z, ((P z).map R.subtype).map ι := by
    rw [hf, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun z _ => ?_
    rw [Polynomial.map_map, Polynomial.map_map, hcomp]
  have hfs : (f.map (algebraMap K0 w.Completion)).Splits := by
    rw [hfmap]
    exact Polynomial.Splits.prod fun z hz => (hPs z hz).map ι
  have hfm : f.Monic := Polynomial.monic_prod_of_monic _ _ fun z hz => (hPm z hz).map ιR
  have hf0 : f.map (algebraMap K0 w.Completion) ≠ 0 := (hfm.map _).ne_zero
  set S := Subring.closure ((K0 : Set w.Completion) ∪ f.rootSet w.Completion) with hS
  have hιS : ∀ d, ι d ∈ S := by
    intro d
    induction hgen d using Subring.closure_induction with
    | mem z hz =>
      rcases hz with hz | hz
      · exact Subring.subset_closure (Or.inl (Subfield.subset_closure ⟨⟨z, hz⟩, rfl⟩))
      · apply Subring.subset_closure
        right
        rw [Polynomial.mem_rootSet']
        refine ⟨hf0, ?_⟩
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hfmap, Polynomial.eval_prod]
        apply Finset.prod_eq_zero hz
        rw [Polynomial.eval_map, Polynomial.eval₂_hom, hPe z hz, map_zero]
    | zero => rw [map_zero]; exact Subring.zero_mem _
    | one => rw [map_one]; exact Subring.one_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Subring.add_mem _ ha hb
    | neg a _ ha => rw [map_neg]; exact Subring.neg_mem _ ha
    | mul a b _ _ ha hb => rw [map_mul]; exact Subring.mul_mem _ ha hb
  let ιS : D →+* S := ι.codRestrict S hιS
  have hιSinj : Function.Injective ιS := fun a b h => hιinj (congrArg Subtype.val h)
  have hτS : ∀ τ : S →+* S, (∀ c (hc : c ∈ K0), τ ⟨c, Subring.subset_closure (Or.inl hc)⟩ =
        ⟨c, Subring.subset_closure (Or.inl hc)⟩) →
      ‖(τ ⟨ι x, hιS x⟩ : w.Completion) - ι x‖ ≤ ε := by
    intro τ hfix
    have hfixR : ∀ r ∈ R, τ (ιS r) = ιS r := fun r hr =>
      hfix (ι r) (Subfield.subset_closure ⟨⟨r, hr⟩, rfl⟩)
    have hex : ∀ d, ∃ d', ιS d' = τ (ιS d) := by
      intro d
      induction hgen d using Subring.closure_induction with
      | mem z hz =>
        rcases hz with hz | hz
        · exact ⟨z, (hfixR z hz).symm⟩
        · set Q := (P z).map R.subtype with hQ
          have hQm : Q.Monic := (hPm z hz).map _
          have hQz : Q.eval z = 0 := hPe z hz
          have hQ' : Q = (Q.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod :=
            (hPs z hz).eq_prod_roots_of_monic hQm
          have e1 : (Q.map ιS).map τ = Q.map ιS := by
            rw [Polynomial.map_map, hQ, Polynomial.map_map, Polynomial.map_map]
            congr 1
            ext r
            exact congrArg Subtype.val (hfixR r r.2)
          have h0 : (Q.map ιS).eval (τ (ιS z)) = 0 := by
            rw [← e1, Polynomial.eval_map, Polynomial.eval₂_hom, Polynomial.eval_map,
              Polynomial.eval₂_hom, hQz, map_zero, map_zero]
          have h1 : (Q.map ιS).eval (τ (ιS z)) =
              (Q.roots.map (fun a => τ (ιS z) - ιS a)).prod := by
            conv_lhs => rw [hQ']
            rw [Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map,
              Multiset.map_map]
            congr 1
            apply Multiset.map_congr rfl
            intro a _
            simp
          rw [h1, Multiset.prod_eq_zero_iff] at h0
          obtain ⟨b, _, hb0⟩ := Multiset.mem_map.1 h0
          exact ⟨b, (sub_eq_zero.1 hb0).symm⟩
      | zero => exact ⟨0, by simp⟩
      | one => exact ⟨1, by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨a', ha'⟩ := ha
        obtain ⟨b', hb'⟩ := hb
        exact ⟨a' + b', by rw [map_add, map_add, map_add, ha', hb']⟩
      | neg a _ ha =>
        obtain ⟨a', ha'⟩ := ha
        exact ⟨-a', by rw [map_neg, map_neg, map_neg, ha']⟩
      | mul a b _ _ ha hb =>
        obtain ⟨a', ha'⟩ := ha
        obtain ⟨b', hb'⟩ := hb
        exact ⟨a' * b', by rw [map_mul, map_mul, map_mul, ha', hb']⟩
    choose τ0 hτ0 using hex
    let τ' : D →+* D :=
      { toFun := τ0
        map_one' := hιSinj (by simp [hτ0])
        map_mul' := fun a b => hιSinj (by simp [hτ0])
        map_zero' := hιSinj (by simp [hτ0])
        map_add' := fun a b => hιSinj (by simp [hτ0]) }
    have hτ'R : ∀ r ∈ R, τ' r = r := fun r hr => hιSinj (by
      change ιS (τ0 r) = ιS r
      rw [hτ0, hfixR r hr])
    have hle := hτ τ' hτ'R
    have e : (τ ⟨ι x, hιS x⟩ : w.Completion) = ι (τ0 x) :=
      (congrArg Subtype.val (hτ0 x)).symm
    rw [e, ← map_sub, hιn]
    exact hle
  obtain ⟨y, hyK, hy⟩ := ax_lemma_topologicalClosure hp hpE K0 f hfs (ι x) (hιS x) ε hτS
  have hycl : y ∈ closure (K0 : Set w.Completion) := hyK
  obtain ⟨b, hbK, hb⟩ := Metric.mem_closure_iff.1 hycl η hη
  have hbK' : b ∈ Subfield.closure (Set.range (ι.comp R.subtype)) := hbK
  rw [Subfield.mem_closure_iff] at hbK'
  obtain ⟨y1, hy1, z1, hz1, hyz⟩ := hbK'
  have hcl : ∀ t ∈ Subring.closure (Set.range (ι.comp R.subtype)), ∃ r ∈ R, ι r = t := by
    intro t ht
    have hle : Subring.closure (Set.range (ι.comp R.subtype)) ≤ R.map ι := by
      rw [Subring.closure_le]
      rintro _ ⟨r, rfl⟩
      exact ⟨r, r.2, rfl⟩
    obtain ⟨r, hr, hrt⟩ := Subring.mem_map.1 (hle ht)
    exact ⟨r, hr, hrt⟩
  obtain ⟨u, hu, rfl⟩ := hcl y1 hy1
  obtain ⟨k, hk, rfl⟩ := hcl z1 hz1
  have hmax : ‖ι x - b‖ ≤ max ((p : ℝ) ^ 2 * ε) η := by
    have : ι x - b = (ι x - y) + (y - b) := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max hy ?_)
    rw [← dist_eq_norm]
    exact hb.le
  by_cases hk0 : k = 0
  · subst hk0
    rw [map_zero, div_zero] at hyz
    subst hyz
    refine ⟨1, R.one_mem, one_ne_zero, 0, R.zero_mem, ?_⟩
    rw [one_mul, sub_zero, v.map_one, one_mul, ← hιn]
    simpa using hmax
  · refine ⟨k, hk, hk0, u, hu, ?_⟩
    have hιk : ι k ≠ 0 := (map_ne_zero_iff _ hιinj).2 hk0
    rw [← hιn, ← hιn, map_sub, map_mul]
    have : ι k * ι x - ι u = ι k * (ι x - ι u / ι k) := by field_simp
    rw [this, norm_mul, hyz]
    exact mul_le_mul_of_nonneg_left hmax (norm_nonneg _)

end Ring

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.AxRing
