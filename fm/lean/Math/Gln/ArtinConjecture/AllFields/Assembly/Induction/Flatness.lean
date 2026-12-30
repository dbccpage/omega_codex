import Gln.ArtinConjecture.AllFields.Assembly.Induction.BorelSubgroup
noncomputable section
open CategoryTheory MonoidalCategory NumberField IsLocalRing Topology
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.Top.InductionDescent₂
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {S : Finset (Pl K)} {A : ∀ v : Pl K, Subgroup (Fv K v)ˣ}
  {Λ : Type} [CommRing Λ] {M : Type} [AddCommGroup M] [Module Λ M]

structure Stable (c : Chr K N Λ) (U : Set (GLa K N)) : Prop where
  loc : ∀ g, ∀ᶠ x in 𝓝 g, x ∈ U ↔ g ∈ U
  inv : ∀ h t, c.IsBorelAt h t → ∀ g, g * h ∈ U ↔ g ∈ U

theorem Stable.mem {c : Chr K N Λ} {U : Set (GLa K N)} (hU : Stable c U) {f : GLa K N → M} (hf : f ∈ c.ind M) :
    (fun g => if g ∈ U then 0 else f g) ∈ c.ind M := by
  obtain ⟨a, b, C, hC, d⟩ := hf
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_, fun h t H g => ?_, C, hC, fun g hg => d g fun e => hg (by simp [e])⟩
  · filter_upwards [a.eventually_eq g, hU.loc g] with x h1 h2
    simp only [h1, h2]
  · simp only [hU.inv h t H, smul_ite, smul_zero, b h t H]

theorem pi_mem {c : Chr K N Λ} {ι : Type} [Finite ι] (f : ι → c.ind M) : (fun g i => (f i).1 g) ∈ c.ind (ι → M) := by
  choose C hC d using fun i => (f i).2.2.2
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_, fun h t H g => funext fun i => (f i).2.2.1 h t H g, _,
    isCompact_iUnion hC, fun g hg => ?_⟩
  · exact (Filter.eventually_all.2 fun i => (f i).2.1.eventually_eq g).mono fun _ => funext
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hg
    obtain ⟨h, t, H, m⟩ := d i g hi
    exact ⟨h, t, H, Set.mem_iUnion_of_mem i m⟩

variable (S) in
def psi (χ : Chars K N Λ) : (∀ v : Pl K, Fin N → (Fv K v)ˣ) →* Λ where
  toFun t := ∏ v ∈ S, ∏ i, χ v i (t v i)
  map_one' := by simp
  map_mul' a b := by simp [Finset.prod_mul_distrib]

variable [Finite Λ] {χ : Chars K N Λ}

theorem psi_near : ∀ᶠ h in 𝓝 (1 : GLa K N), ∀ t, (χ.on S A).IsBorelAt h t → psi S χ t = 1 := by
  have (v : Pl K) (i : Fin N) : ∀ᶠ h in 𝓝 (1 : GLa K N), (localComponentGL v h).val i i ∈ Units.val '' {u | χ v i u = 1} :=
    ((Units.isOpenEmbedding_val.isOpenMap _ ((locallyConstant_chr (χ v i)).isOpen_fiber 1)).preimage
      ((Units.continuous_val.comp (continuous_cmp v)).matrix_elem i i)).mem_nhds ⟨1, map_one _, by simp⟩
  filter_upwards [S.eventually_all.2 fun v _ => Filter.eventually_all.2 (this v)] with h hh t H
  refine Finset.prod_eq_one fun v hv => Finset.prod_eq_one fun i _ => ?_
  obtain ⟨u, hu, e⟩ := hh v hv i
  rwa [← Units.ext (e.trans (H.diag v hv i).1)]

theorem exists_local {f : GLa K N → M} (hf : f ∈ (χ.on S A).ind M) (g : GLa K N) :
    ∃ U, Stable (χ.on S A) U ∧ g ∈ U ∧ ∃ e ∈ (χ.on S A).ind Λ, ∀ x, e x • f g = if x ∈ U then f x else 0 := by
  have c1 : Continuous fun j : GLa K N => g⁻¹ * j * g := by fun_prop
  obtain ⟨J, op, cp, hJ⟩ := exists_small (((c1.tendsto' 1 1 (by simp)).eventually (psi_near (S := S) (A := A) (χ := χ))).and
    (((continuous_mul_const g).tendsto' 1 g (one_mul g)).eventually (hf.1.eventually_eq g)))
  obtain ⟨P, hP⟩ : ∃ P : GLa K N → _ → Prop, ∀ x t, P x t ↔ ∃ h, (χ.on S A).IsBorelAt h t ∧ x * h * g⁻¹ ∈ J := ⟨_, fun _ _ => Iff.rfl⟩
  have uniq {x t t'} (a : P x t) (b : P x t') : psi S χ t = psi S χ t' := by
    obtain ⟨h, H, m⟩ := (hP _ _).1 a
    obtain ⟨h', H', m'⟩ := (hP _ _).1 b
    have := (hJ (J.mul_mem (J.inv_mem m) m')).1 (t⁻¹ * t') (by convert isBorelAt_mul (isBorelAt_inv H) H' using 1; group)
    rw [← mul_inv_cancel_left t t', map_mul, this, mul_one]
  have mul {x h t t'} (H : (χ.on S A).IsBorelAt h t) (a : P (x * h) t') : P x (t * t') := by
    obtain ⟨h', H', m⟩ := (hP _ _).1 a
    exact (hP _ _).2 ⟨_, isBorelAt_mul H H', by rwa [← mul_assoc]⟩
  have loc (x) : ∀ᶠ y in 𝓝 x, P y = P x := by
    filter_upwards [(op.preimage (continuous_mul_const x⁻¹)).mem_nhds (x := x) (by simp)] with y hy
    ext t
    rw [hP, hP]
    refine exists_congr fun h => and_congr_right fun _ => ?_
    rw [← J.mul_mem_cancel_left (y := x * h * g⁻¹) hy]; simp [mul_assoc]
  have st : Stable (χ.on S A) {x | ∃ t, P x t} := ⟨fun x => (loc x).mono fun y e => by simp [e],
    fun h t H x => ⟨fun ⟨_, a⟩ => ⟨_, mul H a⟩, fun ⟨t', a⟩ => ⟨_, mul (t' := t') (isBorelAt_inv H) (by rwa [mul_inv_cancel_right])⟩⟩⟩
  let E (p : (∀ v : Pl K, Fin N → (Fv K v)ˣ) → Prop) : Λ := if h : ∃ t, p t then psi S χ h.choose else 0
  have pos {x t} (a : P x t) : E (P x) = psi S χ t := (dif_pos ⟨t, a⟩).trans (uniq (Exists.choose_spec _) a)
  have neg {x} (a : ¬∃ t, P x t) : E (P x) = 0 := dif_neg a
  refine ⟨_, st, ⟨1, (hP _ _).2 ⟨1, isBorelAt_one_one, by simp⟩⟩, fun x => E (P x),
    ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => (loc x).mono fun _ => congrArg E, fun h t H x => ?_, _,
      cp.image (continuous_mul_const g), fun x hx => ?_⟩, fun x => ?_⟩
  · show psi S χ t * E (P (x * h)) = E (P x)
    by_cases a : ∃ t, P (x * h) t
    · obtain ⟨t', a⟩ := a
      rw [pos a, pos (mul H a), map_mul]
    · rw [neg a, neg (mt (st.inv h t H x).2 a), mul_zero]
  · obtain ⟨t, a⟩ := not_not.1 (mt neg hx)
    obtain ⟨h, H, m⟩ := (hP _ _).1 a
    exact ⟨h, t, H, _, m, inv_mul_cancel_right _ _⟩
  · beta_reduce
    split_ifs with a
    · obtain ⟨t, a⟩ := a
      obtain ⟨h, H, m⟩ := (hP _ _).1 a
      rw [pos a, ← (hJ m).2, inv_mul_cancel_right]
      exact hf.2.1 h t H x
    · rw [neg a, zero_smul]

theorem exists_sum {f : GLa K N → M} (hf : f ∈ (χ.on S A).ind M) :
    ∃ (n : ℕ) (e : Fin n → (χ.on S A).ind Λ) (g : Fin n → GLa K N), ∀ x, f x = ∑ i, (e i).1 x • f (g i) := by
  choose U st mem e he hs using exists_local hf
  have key (s : Finset (GLa K N)) : ∃ (n : ℕ) (e : Fin n → (χ.on S A).ind Λ) (g : Fin n → GLa K N),
      ∀ x, ∑ i, (e i).1 x • f (g i) = if ∃ g ∈ s, x ∈ U g then f x else 0 := by
    induction s using Finset.induction with
    | empty => exact ⟨0, 0, 1, by simp⟩
    | insert a s _ ih =>
      obtain ⟨n, e', g, ih⟩ := ih
      refine ⟨n + 1, Fin.cons ⟨_, he a⟩ fun i => ⟨_, (st a).mem (e' i).2⟩, Fin.cons a g, fun x => ?_⟩
      by_cases h : x ∈ U a <;> simp [Fin.sum_univ_succ, h, hs, ih]
  obtain ⟨C, hC, d⟩ := hf.2.2
  obtain ⟨s, -, sub⟩ := hC.elim_nhds_subcover U fun g _ => ((st g).loc g).mono fun x h => h.2 (mem g)
  obtain ⟨n, e, g, h⟩ := key s
  refine ⟨n, e, g, fun x => ((h x).trans (ite_eq_left_iff.2 (not_imp_comm.1 fun ne => ?_))).symm⟩
  obtain ⟨h, t, H, m⟩ := d x (Ne.symm ne)
  obtain ⟨g, hg, m⟩ := Set.mem_iUnion₂.1 (sub m)
  exact ⟨g, hg, ((st g).inv h t H x).1 m⟩

theorem exists_sum_pi {ι : Type} [Finite ι] (f : ι → (χ.on S A).ind Λ) :
    ∃ (n : ℕ) (e : Fin n → (χ.on S A).ind Λ) (g : Fin n → GLa K N), ∀ j, f j = ∑ i, (f j).1 (g i) • e i := by
  obtain ⟨n, e, g, h⟩ := exists_sum (pi_mem f)
  exact ⟨n, e, g, fun j => Subtype.ext (funext fun x => by simpa [mul_comm] using congrFun (h x) j)⟩

theorem flat : Module.Flat Λ ((χ.on S A).ind Λ) := .of_forall_isTrivialRelation fun {l a f} h => by
  obtain ⟨n, e, g, H⟩ := exists_sum_pi f
  exact ⟨n, _, e, H, fun i => by simpa using congrFun (congrArg Subtype.val h) (g i)⟩

variable (M) in
def tens (c : Chr K N Λ) : TensorProduct Λ (c.ind Λ) M →ₗ[Λ] c.ind M :=
  TensorProduct.lift (LinearMap.mk₂ Λ (fun f m => ⟨fun g => f.1 g • m, by
      obtain ⟨a, b, C, hC, d⟩ := f.2
      exact ⟨a.comp (· • m), fun h t H g => by rw [← smul_assoc, b h t H], C, hC, fun g hg => d g fun e => hg (by simp [e])⟩⟩)
    (fun _ _ _ => Subtype.ext (funext fun _ => add_smul _ _ _)) (fun _ _ _ => Subtype.ext (funext fun _ => mul_smul _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => smul_add _ _ _)) (fun _ _ _ => Subtype.ext (funext fun _ => smul_comm _ _ _)))

omit [Finite Λ] in
@[simp] theorem tens_tmul (c : Chr K N Λ) (f : c.ind Λ) (m : M) (g) : (tens M c (f ⊗ₜ m)).1 g = f.1 g • m := rfl

theorem tens_bijective : Function.Bijective (tens M (χ.on S A)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun f => ?_⟩
  · obtain ⟨l, f, m, rfl⟩ := z.exists_sum_tmul_eq
    obtain ⟨n, e, g, H⟩ := exists_sum_pi f
    have z (i) : ∑ j, (f j).1 (g i) • m j = 0 := by simpa using congrFun (congrArg Subtype.val hz) (g i)
    calc _ = ∑ j, (∑ i, (f j).1 (g i) • e i) ⊗ₜ[Λ] m j := by simp only [← H]
      _ = 0 := by
        simp only [TensorProduct.sum_tmul, TensorProduct.smul_tmul]
        rw [Finset.sum_comm]
        simp only [← TensorProduct.tmul_sum, z, TensorProduct.tmul_zero, Finset.sum_const_zero]
  · obtain ⟨n, e, g, h⟩ := exists_sum f.2
    exact ⟨∑ i, e i ⊗ₜ f.1 (g i), Subtype.ext (funext fun x => by simpa using (h x).symm)⟩
end ArtinAllFields.Top.InductionDescent₂
