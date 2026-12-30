import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.GenericSteps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

namespace DetectLc
variable {n : ℕ}
theorem nilpotent {W : Type} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W] (A : Module.End ℂ W) (h : ∀ k, LinearMap.trace ℂ W (A ^ (k + 1)) = 0) : IsNilpotent A := by
  have tr (k : ℕ) : LinearMap.trace ℂ W (A ^ k) = (A.charpoly.roots.map (· ^ k)).sum := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Module.finBasis ℂ W), ← LinearMap.toMatrix_pow, GaussianFoundations.Motives.Induction.trace_pow, LinearMap.charpoly_toMatrix]
  have e : A.charpoly.roots = Multiset.replicate A.charpoly.roots.card 0 := Rules.ps_inj fun j => by
    cases j with
    | zero => simp [FunctorialLifts₂.ps]
    | succ j => simpa [FunctorialLifts₂.ps] using (tr _).symm.trans (h j)
  have c := (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic
  rw [e, Multiset.map_replicate, Multiset.prod_replicate, map_zero, sub_zero] at c
  refine ⟨A.charpoly.roots.card, ?_⟩
  have := A.aeval_self_charpoly
  rwa [c, map_pow, Polynomial.aeval_X] at this
omit [AdeleTopologyProperties K]
variable {σ : Irr v n} {J : Adm v n}
theorem one (h : ¬ J.Subquotient σ.toAdm) (y : J.V) (x : σ.V) : ∃ ν, comb J.ρ ν y = 0 ∧ comb σ.ρ ν x = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, rfl, rfl⟩
  by_cases c : ∃ ν, comb J.ρ ν y = 0 ∧ comb σ.ρ ν x ≠ 0
  · obtain ⟨ν, a, b⟩ := c
    obtain ⟨μ, e⟩ := σ.exists_comb b x
    exact ⟨conv μ ν, by rw [comb_conv, Module.End.mul_apply, a, map_zero], by rw [comb_conv, Module.End.mul_apply, e]⟩
  refine (h ?_).elim
  push Not at c
  let Y : (GLv v n →₀ ℂ) →ₗ[ℂ] (generated J.ρ {y}).toSubmodule := ((LinearMap.applyₗ y).comp (translationSumLinearMap J.ρ)).codRestrict _ fun ν => mem_generated_singleton.2 ⟨ν, rfl⟩
  let X : (GLv v n →₀ ℂ) →ₗ[ℂ] σ.V := (LinearMap.applyₗ x).comp (translationSumLinearMap σ.ρ)
  have s : Function.Surjective Y := fun z => (mem_generated_singleton.1 z.2).imp fun _ => Subtype.ext
  obtain ⟨r, hr⟩ := Y.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 s)
  have k ν : X (r (Y ν)) = X ν := by
    rw [← sub_eq_zero, ← map_sub]
    refine c _ (congrArg Subtype.val (show Y _ = 0 from ?_))
    rw [map_sub, sub_eq_zero]; exact congr($hr (Y ν))
  refine ⟨generated J.ρ {y}, ⟨X ∘ₗ r, fun g => LinearMap.ext <| s.forall.2 fun ν => ?_⟩, fun z => ?_⟩
  · have : (generated J.ρ {y}).toRepresentation g (Y ν) = Y (ν.mapDomain (g * ·)) := Subtype.ext congr($(comb_left (ρ := J.ρ) g ν) y).symm
    show X (r (_)) = σ.ρ g (X (r (Y ν)))
    rw [this, k, k]; exact congr($(comb_left (ρ := σ.ρ) g ν) x)
  · obtain ⟨ν, e⟩ := σ.exists_comb hx z
    exact ⟨Y ν, (k ν).trans e⟩
theorem comb_compl (π : Adm v n) (ν) (x : π.V) : comb π.ρ (Finsupp.single 1 1 - ν) x = x - comb π.ρ ν x := by simp [comb_sub]
theorem many (h : ¬ J.Subquotient σ.toAdm) (y : J.V) (X : Finset σ.V) : ∃ ν, comb J.ρ ν y = 0 ∧ ∀ x ∈ X, comb σ.ρ ν x = x := by
  suffices ∃ ν, comb J.ρ ν y = y ∧ ∀ x ∈ X, comb σ.ρ ν x = 0 from this.elim fun ν a =>
    ⟨Finsupp.single 1 1 - ν, by rw [comb_compl, a.1, sub_self], fun x b => (comb_compl σ.toAdm ν x).trans (by rw [a.2 x b, sub_zero])⟩
  induction X using Finset.induction_on with
  | empty => exact ⟨Finsupp.single 1 1, by simp, by simp⟩
  | insert x X _ i =>
    obtain ⟨ν, a, b⟩ := i
    obtain ⟨μ, c, d⟩ := one h y (comb σ.ρ ν x)
    refine ⟨conv (Finsupp.single 1 1 - μ) ν, by rw [comb_conv, Module.End.mul_apply, a, comb_compl, c, sub_zero], (Finset.forall_mem_insert ..).2 ⟨?_, fun z e => ?_⟩⟩
    · rw [comb_conv, Module.End.mul_apply]; exact (comb_compl σ.toAdm μ _).trans (by rw [d, sub_self])
    · rw [comb_conv, Module.End.mul_apply, b z e, map_zero]
theorem all {ι : Type} {J : ι → Adm v n} (h : ∀ i, ¬ (J i).Subquotient σ.toAdm) (Y : Finset (Σ i, (J i).V)) (X : Finset σ.V) :
    ∃ ν, (∀ y ∈ Y, comb (J y.1).ρ ν y.2 = 0) ∧ ∀ x ∈ X, comb σ.ρ ν x = x := by
  induction Y using Finset.induction_on with
  | empty => exact ⟨Finsupp.single 1 1, by simp, by simp⟩
  | insert y Y _ i =>
    obtain ⟨ν, a, b⟩ := i
    obtain ⟨μ, c, d⟩ := many (h y.1) (comb (J y.1).ρ ν y.2) X
    refine ⟨conv μ ν, (Finset.forall_mem_insert ..).2 ⟨by rw [comb_conv, Module.End.mul_apply, c], fun z e => ?_⟩, fun x e => ?_⟩
    · rw [comb_conv, Module.End.mul_apply, a z e, map_zero]
    · rw [comb_conv, Module.End.mul_apply, b x e, d x e]
theorem level (e : Level v) (ν : GLv v n →₀ ℂ) : ∃ d : Level v, ∀ π : Adm v n, ∀ x ∈ π.fixed e, comb π.ρ ν x ∈ π.fixed d := by
  induction ν using Finsupp.induction_linear with
  | zero => exact ⟨e, fun π x _ => (π.fixed e).zero_mem⟩
  | add ν μ a b =>
    obtain ⟨d, a⟩ := a
    obtain ⟨d', b⟩ := b
    obtain ⟨c, k, k'⟩ := d.exists_le d'
    exact ⟨c, fun π x h => by rw [comb_add]; exact add_mem (π.fixed_mono k (a π x h)) (π.fixed_mono k' (b π x h))⟩
  | single g c =>
    obtain ⟨d, -, a⟩ := e.exists_conj g
    exact ⟨d, fun π x h => by rw [comb_single]; exact (π.fixed d).smul_mem c (Fixed.move h a)⟩
theorem keeps (e : Level v) (ν : GLv v n →₀ ℂ) : ∃ μ, Adm.Keeps e (conv μ ν) ∧ ∀ π : Adm v n, ∀ x ∈ π.fixed e, comb π.ρ μ x = x := by
  obtain ⟨d, h⟩ := level e ν
  obtain ⟨μ, a, b, -, c⟩ := s_means _ (e.sub n) (d.opn n) (e.compact n)
  exact ⟨μ, fun π x k => by rw [comb_conv]; exact (c _ π.ρ _ (h π x k)).2, fun π x k => apply_comb_const (ℓ := .id) b fun g hg => k g (a hg)⟩
theorem spanning (π : Adm v n) (e : Level v) : ∃ X : Finset π.V, ∀ f g : Module.End ℂ π.V, (∀ x ∈ X, f x = g x) → ∀ x ∈ π.fixed e, f x = g x := by
  obtain ⟨X, h⟩ := Module.Finite.iff_fg.1 (π.finite_fixed e)
  exact ⟨X, fun f g a x b => LinearMap.eqOn_span a (h ▸ b)⟩
theorem separate (σ : Irr v n) (e : Level v) (ι : Type) [Finite ι] (J : ι → Adm v n) (h : ∀ i, ¬ (J i).Subquotient σ.toAdm) :
    ∃ ν, Adm.Keeps e ν ∧ (∀ x ∈ σ.fixed e, comb σ.ρ ν x = x) ∧ ∀ i, ∀ x ∈ (J i).fixed e, comb (J i).ρ ν x = 0 := by
  let _ := Fintype.ofFinite ι
  obtain ⟨X, hX⟩ := spanning σ.toAdm e
  choose Y hY using fun i => spanning (J i) e
  obtain ⟨ν, a, b⟩ := all h (Finset.univ.sigma Y) X
  obtain ⟨μ, c, d⟩ := keeps e ν
  refine ⟨_, c, fun x k => ?_, fun i x k => ?_⟩
  · rw [comb_conv, Module.End.mul_apply, hX (comb σ.ρ ν) 1 b x k]; exact d _ x k
  · rw [comb_conv, Module.End.mul_apply, hY i (comb (J i).ρ ν) 0 (fun y m => a ⟨i, y⟩ (by simpa using m)) x k]; exact map_zero _
theorem kill (J σ : Adm v n) (e : Level v) (ν) (h : J.Subquotient σ) (a : ∀ x ∈ J.fixed e, comb J.ρ ν x = 0) : ∀ x ∈ σ.fixed e, comb σ.ρ ν x = 0 := by
  obtain ⟨τ, i, f, hi, hf⟩ := Adm.subquotient_iff.1 h
  intro x hx
  obtain ⟨y, b, rfl⟩ := (map_fixedBy τ.smooth (e.compact n) f.toLinearMap (f.isIntertwining _ _) hf).ge hx
  have : comb τ.ρ ν y = 0 := hi (((map_comb i.toLinearMap (i.isIntertwining _ _) ν y).trans (a _ (Fixed.map b i.toLinearMap (i.isIntertwining _ _)))).trans (map_zero i).symm)
  rw [← map_comb f.toLinearMap (f.isIntertwining _ _), this, map_zero]
theorem power (ν : GLv v n →₀ ℂ) (k : ℕ) : ∃ μ, ∀ π : Adm v n, comb π.ρ μ = comb π.ρ ν ^ k := by
  induction k with
  | zero => exact ⟨Finsupp.single 1 1, by simp⟩
  | succ k i => exact i.elim fun μ h => ⟨conv μ ν, fun π => by rw [comb_conv, h, pow_succ]⟩
theorem same (J J' : Adm v n) (σ : Irr v n) (h : ∀ e ν (h : Adm.Keeps e ν), J.trace h = J'.trace h) (s : J.Subquotient σ.toAdm) : J'.Subquotient σ.toAdm := by
  by_contra c
  obtain ⟨e, x, x0, hx⟩ := σ.exists_fixed
  obtain ⟨ν, k, a, b⟩ := separate σ e Unit (fun _ => J') fun _ => c
  choose μ hμ using power ν
  have k' j : Adm.Keeps e (μ j) := fun π y m => by rw [hμ]; exact Module.End.pow_apply_mem_of_forall_mem j (k π) y m
  have r j (π : Adm v n) : (comb π.ρ (μ j)).restrict (k' j π) = (comb π.ρ ν).restrict (k π) ^ j := by rw [Module.End.pow_restrict]; simp only [hμ]
  obtain ⟨N, hN⟩ := nilpotent ((comb J.ρ ν).restrict (k J)) fun j => by
    have z : (comb J'.ρ ν).restrict (k J') = 0 := LinearMap.ext fun y => Subtype.ext (b () y.1 y.2)
    rw [← r]; refine (h e _ (k' _)).trans ?_
    rw [Adm.trace, r, z, pow_succ, mul_zero, map_zero]
  have := kill J σ.toAdm e (μ N) s (fun y m => congrArg Subtype.val congr($((r N J).trans hN) ⟨y, m⟩)) x hx
  rw [hμ, Module.End.pow_apply, Function.iterate_fixed (a x hx)] at this
  exact x0 this
end DetectLc

theorem c_detect (L : Pairs.Place v) (J : St_induce v) : St_detect v := ⟨fun _ => DetectLc.separate, fun _ => DetectLc.kill, fun _ => DetectLc.same⟩

end GeneralLinearForms.LocalBijection
