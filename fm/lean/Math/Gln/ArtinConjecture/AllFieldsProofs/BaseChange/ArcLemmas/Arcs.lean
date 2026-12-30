import Gln.ArtinConjecture.AllFields.BaseChange.Main.Defs
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.RingTheory.PowerSeries.Order
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CharacterArcRegularity
open ArtinAllFields ArtinAllFields.BaseChange₃ ArtinSoluble Iwasawa ArtinAllFields.Fld PowerSeries
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (T : F.Lev) {φ : F.G → ℤ_[p]} {κ : Type} [Field κ]

def bin (φ : F.G → ℤ_[p]) (m : ℕ) : F.G → ℤ_[p] := fun g => Ring.choose (φ g) m

theorem exists_char (hφ : φ ∈ T.homs ℤ_[p]) :
    ∃ c : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p], ∀ g, φ g = (c (T.toCl g)).toAdd := by
  obtain ⟨f, e⟩ := Lev.isFn_of_mem hφ
  have h (a b) : f (a * b) = f a + f b := by
    have := hφ.1 (T.out a) (T.out b)
    simp only [e, Function.comp_apply, map_mul, Lev.toCl_out] at this
    exact this
  have h1 : f 1 = 0 := by simpa using h 1 1
  exact ⟨⟨⟨⟨fun a => Multiplicative.ofAdd (f a), by simp [h1]⟩, fun a b => by simp [h]⟩,
    continuous_ofAdd.comp f.continuous⟩, fun g => congrFun e g⟩

theorem isFn_bin (hφ : φ ∈ T.homs ℤ_[p]) (m : ℕ) : T.IsFn (bin φ m) := by
  obtain ⟨c, e⟩ := Lev.isFn_of_mem hφ
  exact ⟨(ContinuousMap.mk _ (PadicInt.continuous_choose m)).comp c, by subst e; rfl⟩

theorem bin_mul (hφ : φ ∈ T.homs ℤ_[p]) (m : ℕ) (a b : F.G) : bin φ m (a * b) =
    ∑ ij : {ij : ℕ × ℕ // ij ∈ Finset.HasAntidiagonal.antidiagonal m}, bin φ ij.1.1 a * bin φ ij.1.2 b := by
  show Ring.choose (φ (a * b)) m = _
  rw [hφ.1 a b, Ring.add_choose_eq m (Commute.all (φ a) (φ b))]
  exact (Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal m) fun ij => bin φ ij.1 a * bin φ ij.2 b).symm

theorem bin_zero (φ : F.G → ℤ_[p]) : bin φ 0 = 1 := funext fun g => Ring.choose_zero_right _

variable [PComplete p κ]

def arcFun (φ : F.G → ℤ_[p]) (μ : Iwasawa κ T.LevelClassGroup) : κ⟦X⟧ := .mk fun m => T.int μ (bin φ m)

def arc (hφ : φ ∈ T.homs ℤ_[p]) : Iwasawa κ T.LevelClassGroup →+* κ⟦X⟧ where
  toFun := arcFun T φ
  map_zero' := PowerSeries.ext fun m => by
    rw [arcFun, coeff_mk, map_zero]; exact moment_zero_left (isFn_bin T hφ m).continuous
  map_one' := PowerSeries.ext fun m => by
    have h0 : φ (T.out 1) = 0 := by
      obtain ⟨c, e⟩ := exists_char T hφ
      simp [e]
    rw [arcFun, coeff_mk, coeff_one, ← map_one (of κ : T.LevelClassGroup →* Iwasawa κ T.LevelClassGroup)]
    refine (measureIntegral_of (isFn_bin T hφ m).continuous 1).trans ?_
    cases m <;> simp [bin, h0, Ring.choose_zero_succ]
  map_add' μ ν := PowerSeries.ext fun m => by
    simp only [arcFun, coeff_mk, map_add]; exact moment_add_left μ ν (isFn_bin T hφ m).continuous
  map_mul' μ ν := PowerSeries.ext fun m => by
    simp only [arcFun, coeff_mk, coeff_mul]
    rw [Lev.IsFn.int_mul μ ν (isFn_bin T hφ m) (ι := {ij : ℕ × ℕ // ij ∈ Finset.HasAntidiagonal.antidiagonal m}) (fun ij => bin φ ij.1.1)
      (fun ij => bin φ ij.1.2) (fun ij => ⟨isFn_bin T hφ _, isFn_bin T hφ _⟩) ?_]
    · exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal m) fun ij => T.int μ (bin φ ij.1) * T.int ν (bin φ ij.2)
    · exact bin_mul T hφ m

variable (hφ : φ ∈ T.homs ℤ_[p])
include hφ

theorem coeff_arc (μ : Iwasawa κ T.LevelClassGroup) (m : ℕ) : coeff m (arc T hφ μ) = T.int μ (bin φ m) := by
  show coeff m (arcFun T φ μ) = _
  rw [arcFun, coeff_mk]

theorem arc_of (t : T.LevelClassGroup) (h : φ (T.out t) = 0) : arc T hφ (of κ t) = 1 := PowerSeries.ext fun m => by
  rw [coeff_arc, coeff_one]
  refine (measureIntegral_of (isFn_bin T hφ m).continuous t).trans ?_
  cases m <;> simp [bin, h, Ring.choose_zero_succ]

theorem coeff_zero_arc (μ : Iwasawa κ T.LevelClassGroup) : coeff 0 (arc T hφ μ) = aug κ T.LevelClassGroup μ := by
  rw [coeff_arc, bin_zero, Lev.int_one]

theorem arc_arcIdeal (hp : (p : κ) = 0) :
    arcIdeal T φ ≤ RingHom.ker ((arc T hφ).comp (mapCoeff T.LevelClassGroup (padicIntHom p κ))) := by
  refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 ?_) (augIdeal_le.2 ?_)
  · rw [RingHom.mem_ker, map_natCast, ← map_natCast (PowerSeries.C (R := κ)) p, hp, map_zero]
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨c, e⟩ := exists_char T hφ
    rw [RingHom.mem_ker, map_sub, map_one, RingHom.comp_apply, mapCoeff_of, arc_of T hφ _ ?_, sub_self]
    simpa [e] using hg

theorem arc_aug : augIdeal ℤ_[p] (Set.univ : Set T.LevelClassGroup) ≤
    (Ideal.span {(X : κ⟦X⟧)}).comap ((arc T hφ).comp (mapCoeff T.LevelClassGroup (padicIntHom p κ))) := augIdeal_le.2 fun g _ => by
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply, RingHom.comp_apply, coeff_zero_arc]
  simp

theorem mem_arcIdeal (hp : (p : κ) = 0) (h0 : bar φ ≠ 0) (ν : T.Λ)
    (h : arc T hφ (mapCoeff T.LevelClassGroup (padicIntHom p κ) ν) = 0) : ν ∈ arcIdeal T φ := by
  obtain ⟨c, e⟩ := exists_char T hφ
  have hsurj : Function.Surjective c := by
    obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
    obtain ⟨u, hu⟩ : IsUnit (φ g) := by
      by_contra k
      exact hg (by simpa [bar, ← RingHom.mem_ker, PadicInt.ker_toZMod] using k)
    intro b
    have : ∀ a : ℤ_[p], Multiplicative.ofAdd (a * φ g) ∈ Set.range c := by
      have hcl : IsClosed {a : ℤ_[p] | Multiplicative.ofAdd (a * φ g) ∈ Set.range c} :=
        (isCompact_range c.continuous_toFun).isClosed.preimage (continuous_ofAdd.comp (continuous_id.mul continuous_const))
      refine fun a => PadicInt.denseRange_natCast.induction_on a hcl fun k => ⟨T.toCl g ^ k, ?_⟩
      rw [map_pow, ← nsmul_eq_mul, e, ofAdd_nsmul, ofAdd_toAdd]
    simpa [← hu] using this (b.toAdd * ↑u⁻¹)
  have h1 : push κ c (mapCoeff T.LevelClassGroup (padicIntHom p κ) ν) = 0 := by
    have hm : ∀ f : C(Multiplicative ℤ_[p], ℤ_[p]), measureIntegral (push κ c (mapCoeff T.LevelClassGroup (padicIntHom p κ) ν)) f = 0 := by
      intro f
      let g : C(ℤ_[p], ℤ_[p]) := f.comp ⟨Multiplicative.ofAdd, continuous_ofAdd⟩
      have hs := (PadicInt.hasSum_mahler g).tendsto_sum_nat
      obtain ⟨M, hM⟩ := Filter.Eventually.exists (Metric.tendsto_nhds.1 hs 1 one_pos)
      let g' : C(ℤ_[p], ℤ_[p]) := ∑ i ∈ Finset.range M, PadicInt.mahlerTerm ((fwdDiff 1)^[i] ⇑g 0) i
      have hd (a) : (p : ℤ_[p]) ∣ g a - g' a := by
        rw [← PadicInt.norm_lt_one_iff_dvd, ← norm_neg, neg_sub]
        exact ((g' - g).norm_coe_le_norm a).trans_lt (by rwa [dist_eq_norm] at hM)
      have hc' : Continuous (g' ∘ fun a : Multiplicative ℤ_[p] => a.toAdd) := g'.continuous.comp continuous_toAdd
      have := dvd_moment_sub (push κ c (mapCoeff T.LevelClassGroup (padicIntHom p κ) ν)) f.continuous hc' (fun a => hd a.toAdd)
      rw [map_natCast, hp, zero_dvd_iff, sub_eq_zero] at this
      rw [this, moment_push hc']
      have h2 : ((g' ∘ fun a : Multiplicative ℤ_[p] => a.toAdd) ∘ c : T.LevelClassGroup → ℤ_[p]) =
          ∑ i ∈ Finset.range M, ((fwdDiff 1)^[i] ⇑g 0) • (bin φ i ∘ T.out) := funext fun a => by
        have := e (T.out a)
        simp only [Lev.toCl_out] at this
        simp [g', bin, this, PadicInt.mahlerTerm_apply, mahler_apply, mul_comm]
      rw [h2]
      clear h2 this hc' hd
      induction Finset.range M using Finset.induction_on with
      | empty => simpa using (moment_smul_right (mapCoeff T.LevelClassGroup (padicIntHom p κ) ν) (f := (1 : T.LevelClassGroup → ℤ_[p])) continuous_const 0)
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, moment_add_right _ ((isFn_bin T hφ a).continuous.const_smul _)
          (Finset.sum_induction _ (fun f : T.LevelClassGroup → ℤ_[p] => Continuous f) (fun _ _ x y => x.add y) continuous_const fun i _ => (isFn_bin T hφ i).continuous.const_smul _), ih,
          moment_smul_right _ (isFn_bin T hφ a).continuous]
        have := congrArg (coeff a) h
        rw [coeff_arc, map_zero] at this
        simp [show measureIntegral (mapCoeff T.LevelClassGroup (padicIntHom p κ) ν) (bin φ a ∘ T.out) = 0 from this]
    refine Iwasawa.ext fun U => ?_
    rw [map_zero]
    refine MonoidAlgebra.ext ?_
    ext d
    classical
    have hf : Continuous fun a : Multiplicative ℤ_[p] => if (a : _ ⧸ U.toSubgroup) = d then (1 : ℤ_[p]) else 0 :=
      (continuous_of_discreteTopology (f := fun q : Multiplicative ℤ_[p] ⧸ U.toSubgroup => if q = d then (1 : ℤ_[p]) else 0)).comp
        continuous_quot_mk
    have := pow_dvd_moment_sub_sum (push κ c (mapCoeff T.LevelClassGroup (padicIntHom p κ) ν)) hf 1 U (fun q => if q = d then 1 else 0) fun a => by split_ifs <;> simp_all
    have h' := hm ⟨_, hf⟩
    simp only [ContinuousMap.coe_mk] at h'
    rw [h', pow_one, hp, zero_dvd_iff] at this
    simpa [Finsupp.sum_ite_eq'] using this.symm
  rw [push_mapCoeff] at h1
  have hker : push ℤ_[p] c ν ∈ Ideal.span {(p : Iwasawa ℤ_[p] (Multiplicative ℤ_[p]))} := by
    have hk : RingHom.ker (padicIntHom p κ) = Ideal.span {(p : ℤ_[p])} := by
      rw [← PadicInt.maximalIdeal_eq_span_p]
      exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).eq_of_le (RingHom.ker_ne_top _) (by
        rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, hp]) |>.symm
    have := ker_mapCoeff (G := Multiplicative ℤ_[p]) (padicIntHom p κ) (hk ▸ Submodule.fg_span_singleton _)
    rw [hk, Ideal.map_span, Set.image_singleton, map_natCast] at this
    exact this.le h1
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 hker
  obtain ⟨w, rfl⟩ := push_surjective (A := ℤ_[p]) hsurj z
  have h3 : ν - (p : T.Λ) * w ∈ RingHom.ker (push ℤ_[p] c) := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_natCast, hz, sub_self]
  rw [ker_push] at h3
  rw [← sub_add_cancel ν ((p : T.Λ) * w)]
  have hsub : (c.toMonoidHom.ker : Set T.LevelClassGroup) ⊆ T.toCl '' {g | φ g = 0} := fun a ha => ⟨T.out a, ?_, T.toCl_out a⟩
  refine add_mem (Ideal.mem_sup_right (Ideal.span_mono (Set.image_mono hsub) h3))
    (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
  show φ (T.out a) = 0
  rw [e, Lev.toCl_out, show c a = 1 from ha]; rfl

theorem coeff_arc_taylor (y : Pt ℤ_[p] T.LevelClassGroup κ) (m : ℕ) :
    coeff m (arc T hφ (y.taylor T.zeta)) = y (T.zetaMul (bin φ m)) := by
  rw [coeff_arc, Lev.apply_zetaMul (isFn_bin T hφ m)]

omit hφ in
theorem taylor_eq_mapCoeff (hp : (p : κ) = 0) (y : Pt ℤ_[p] T.LevelClassGroup κ) (h : ∀ a, y (of ℤ_[p] a) = 1) :
    y.taylor = mapCoeff T.LevelClassGroup (padicIntHom p κ) := by
  have hb : (p : κ) ∈ (⊥ : Ideal κ) := by simp [hp]
  have := Iwasawa.isAdicComplete T.LevelClassGroup (⊥ : Ideal κ) hb
  refine ringHom_ext' (adicIdeal T.LevelClassGroup (⊥ : Ideal κ)) (natCast_mem_adicIdeal _ hb) (fun g => ?_) (fun a => ?_) fun g => ?_
  · rw [Pt.taylor_of, Pt.coe_chr, h, map_one, one_mul]
    exact of_sub_one_mem_adicIdeal _ g
  · rw [Pt.taylor_algebraMap, mapCoeff_algebraMap]
    exact congrArg _ (RingHom.congr_fun (padicIntHom_unique (y.comp (algebraMap ℤ_[p] T.Λ))) a)
  · rw [Pt.taylor_of, Pt.coe_chr, h, map_one, one_mul, mapCoeff_of]

end ArtinAllFieldsProofs.CharacterArcRegularity
