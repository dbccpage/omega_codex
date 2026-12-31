import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.RegularFunctionsCompletion
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.KummerCocycle
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Logarithmic
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.CauchyInequality

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open Filter Topology IntermediateField

variable {p : ℕ} [hp : Fact p.Prime] {k C Ω B L : Type} [NormedField k] [NontriviallyNormedField C]
  [NormedAlgebra k C] [NormedAlgebra ℚ_[p] C]

variable (C) in
def padic : ℤ_[p] →+* C := (algebraMap ℚ_[p] C).comp PadicInt.Coe.ringHom

@[simp] theorem norm_padic (a : ℤ_[p]) : ‖padic C a‖ = ‖a‖ := norm_algebraMap' C (a : ℚ_[p])

theorem tendsto_inv_prime_pow : Tendsto ((p : ℝ)⁻¹ ^ · : ℕ → ℝ) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))

theorem exists_inv_prime_pow_mul_le (p : ℕ) [Fact p.Prime] (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, (p : ℝ)⁻¹ ^ (n + 1) * K ≤ δ :=
  (((tendsto_inv_prime_pow.comp (tendsto_add_atTop_nat 1)).mul_const K).eventually_le_const (by simpa)).exists

section
variable (p k C)
include C

theorem norm_prime : ‖(p : k)‖ = (p : ℝ)⁻¹ := by
  rw [← norm_algebraMap' C, map_natCast, ← map_natCast (padic (p := p) C), norm_padic, PadicInt.norm_p]

theorem norm_prime_lt_one : ‖(p : k)‖ < 1 :=
  norm_prime p k C ▸ inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)

end

theorem norm_constant_smul (C : Type) [NormedField C] [NormedAlgebra k C] [NormedCommRing B] [NormedAlgebra C B]
    [Algebra k B] [IsScalarTower k C B] (c : k) (x : B) : ‖c • x‖ = ‖c‖ * ‖x‖ := by
  rw [← algebraMap_smul C, norm_smul, norm_algebraMap']

variable [IsUltrametricDist k] [IsAlgClosed k] [CharZero k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  [NormedCommRing B] [CompleteSpace B] [IsUltrametricDist B] [NormOneClass B] [NormedAlgebra C B] [Algebra Ω B]
  [Algebra k B] [IsScalarTower k C B] [IsScalarTower k Ω B] (R : RootSystem p k) {S : Set k} {U : Subalgebra C B}

namespace IsCompletion

theorem isAlmostCoboundary_sum {G : Type} [Group G] [MulSemiringAction G Ω] [MulSemiringAction G B]
    [SMulDistribClass G Ω B] [SMulCommClass G k Ω] [IsIsometricSMul G B] {t : Ω} [IsParameter k t]
    (h : IsCompletion k t B) (ht : ∀ γ : G, γ • t = t) (hU : ∀ x ∈ regular k t S, algebraMap Ω B x ∈ U)
    {ι : Type} [Fintype ι] (c : ι → ℤ) (x : ι → Ω) (mem : ∀ i, x i ∈ regular k t S)
    (inv : ∀ (γ : G) i, γ • x i = x i) (sum : ∑ i, c i * x i = 0) :
    IsAlmostCoboundary U fun γ : G => ∑ i, padic C (R.kummer (x i) γ) • algebraMap Ω B (c i * x i) := by
  have := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  let O : Subring Ω :=
    { carrier := {x | x ∈ regular k t S ∧ ‖algebraMap Ω B x‖ ≤ 1}
      zero_mem' := by simp
      one_mem' := by simp
      neg_mem' := by simp
      add_mem' := fun a b => ⟨add_mem a.1 b.1, by simpa using norm_add_le_of_le a.2 b.2⟩
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1, by simpa using norm_mul_le_of_le a.2 b.2⟩ }
  have root {y} (n : ℕ) [NeZero n] (hy : y ^ n ∈ O) : y ∈ O := ⟨mem_regular_of_pow_mem (NeZero.ne n) hy.1,
    (pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne n)).1 (by simpa only [h.1, gaussNorm_pow] using hy.2)⟩
  have small {n : ℕ} {y : O} (hy : (p : O) ^ n ∣ y) : ‖algebraMap Ω B y‖ ≤ (p : ℝ)⁻¹ ^ n := by
    obtain ⟨y, rfl⟩ := hy
    have := norm_constant_smul C ((p : k) ^ n) (algebraMap Ω B y)
    simpa [Algebra.smul_def, norm_prime p k C] using this.trans_le (mul_le_of_le_one_right (norm_nonneg _) y.2.2)
  let R' : RootSystem p O := ⟨fun n => ⟨algebraMap k Ω (R.ζ n),
    root (p ^ n) (by simp [← map_pow, (R.isPrimitiveRoot n).pow_eq_one])⟩,
    fun n => Subtype.ext (by simp [← map_pow, R.pow_eq]), fun n => IsPrimitiveRoot.coe_submonoidClass_iff.1
      ((R.isPrimitiveRoot n).map_of_injective (algebraMap k Ω).injective)⟩
  obtain ⟨a, a0, ha⟩ : ∃ a : k, a ≠ 0 ∧ ∀ i, a • x i ∈ O := by
    obtain ⟨K, hK⟩ := Finite.exists_le fun i => gaussNorm k t (x i)
    obtain ⟨n, hn⟩ := exists_inv_prime_pow_mul_le p K one_pos
    exact ⟨p ^ (n + 1), pow_ne_zero _ (NeZero.ne _), fun i => ⟨Subalgebra.smul_mem _ (mem i) _, by
      grw [h.1, gaussNorm_smul, hK, norm_pow, norm_prime p k C, hn]⟩⟩
  obtain ⟨d, hd⟩ := (mul_ne_zero (sub_ne_zero.2 ((R.isPrimitiveRoot 1).ne_one (by simpa using hp.out.one_lt)))
    a0).isUnit.exists_left_inv
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_inv_prime_pow_mul_le p (‖d‖ + ∑ i, ‖algebraMap Ω B (c i * x i)‖) hδ
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a (NeZero.pos (p ^ (n + 1)))
  choose y hy using fun i => IsAlgClosed.exists_pow_nat_eq (x i) (NeZero.pos (p ^ (n + 1)))
  have pow i : (b • y i) ^ p ^ (n + 1) = a • x i := by rw [smul_pow, hb, hy]
  obtain ⟨u, hu⟩ := exists_coboundary_of_sum_eq_zero (O := O)
    (fun hu => (norm_prime_lt_one p k C).not_ge (by simpa [norm_prime p k C] using small (y := 1) (hu.pow 1).dvd))
    (fun x => let ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x.1 hp.out.pos; ⟨⟨y, root p (hy ▸ x.2)⟩, Subtype.ext hy⟩)
    (fun n a b ⟨c, hc⟩ => by
      obtain rfl | a0 := eq_or_ne a 0
      · simpa [hp.out.ne_zero] using hc
      replace hc : b.1 ^ p ^ n = a.1 ^ p ^ n * c := congrArg Subtype.val hc
      exact ⟨⟨b / a, root (p ^ n) (by simp [div_pow, hc, a0])⟩, Subtype.ext (mul_div_cancel₀ _ (by simpa)).symm⟩)
    R' n c (fun i => ⟨b • y i, root (p ^ (n + 1)) (pow i ▸ ha i)⟩) (Subtype.ext (by simp [pow, ← Finset.smul_sum, sum]))
  refine ⟨_, hU _ (Subalgebra.smul_mem _ u.2.1 d), fun γ => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = fun i => ((R.kummer (x i) γ).toZModPow (n + 1)).val := ⟨_, rfl⟩
  have := small <| hu ((MulSemiringAction.toRingHom G Ω γ).restrict O O fun x hx => ⟨by
    simpa [ht] using (map_mem_regular_iff (MulSemiringAction.toRingHom G Ω γ) (.refl k) (smul_algebraMap γ)
      fun _ => .rfl).2 hx.1, by simpa [← conj_algebraMap] using hx.2⟩) m (fun j => Subtype.ext (smul_algebraMap γ (R.ζ j)))
    fun i => Subtype.ext <| by
      show γ • b • y i = algebraMap k Ω _ ^ _ * b • y i
      rw [smul_comm, R.smul_root (inv γ i) (hy i), smul_comm, ← map_pow, ← Algebra.smul_def, hm, RootSystem.pow]
  have h₁ : ‖algebraMap Ω B (γ • d • u.1 - d • u.1 - ∑ i, m i * (c i * x i))‖ ≤ ‖d‖ * (p : ℝ)⁻¹ ^ (n + 1) := by
    grw [← this, h.1, h.1, ← gaussNorm_smul]
    refine (congrArg _ ?_).le
    push_cast
    simp only [smul_sub, smul_comm γ d, Finset.mul_sum, Finset.smul_sum, pow]
    congr 2 with i
    have := congrArg (algebraMap k Ω) hd
    simp only [map_mul, map_sub, map_one, Algebra.smul_def, R'] at this ⊢
    linear_combination -(m i * c i * x i) * this
  have h₂ : ‖∑ i, padic C (R.kummer (x i) γ - m i : ℤ_[p]) • algebraMap Ω B (c i * x i)‖ ≤
      ∑ i, (p : ℝ)⁻¹ ^ (n + 1) * ‖algebraMap Ω B (c i * x i)‖ :=
    norm_sum_le_of_le _ fun i _ => by grw [norm_smul, norm_padic, hm, norm_sub_val_le]
  refine le_trans ?_ hn
  convert _root_.norm_sub_le_of_le h₁ h₂ using 1
  · simp [conj_algebraMap, sub_smul, Nat.cast_smul_eq_nsmul]
  · rw [← Finset.mul_sum]; ring

variable [Field L] [Algebra k L] [IsFunctionField k L] [Algebra L Ω] [IsScalarTower k L Ω] [Algebra.IsAlgebraic L Ω]
  [Algebra L B] [IsScalarTower L Ω B] {t r : L} [IsParameter k t] (h : IsCompletion k (algebraMap L Ω t) B)
include h

theorem norm_level (x : L) : ‖algebraMap L B x‖ = gaussNorm k t x := by
  rw [IsScalarTower.algebraMap_apply L Ω B, h.1]
  exact gaussNorm_map k t _ (.refl k) (fun _ => rfl) (fun c => (IsScalarTower.algebraMap_apply ..).symm) x

variable [MulSemiringAction Gal(Ω/L) B] [SMulDistribClass Gal(Ω/L) Ω B] [IsIsometricSMul Gal(Ω/L) B]

omit h in
theorem conj_level (γ : Gal(Ω/L)) (x : L) : γ • algebraMap L B x = algebraMap L B x := by
  rw [IsScalarTower.algebraMap_apply L Ω B, conj_algebraMap, smul_algebraMap]

variable (C Ω B) in
def _root_.MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism.RootSystem.cochain (f : L) (γ : Gal(Ω/L)) : B :=
  padic C (R.kummer (algebraMap L Ω f) γ) • 1

theorem isAlmostCoboundary_logForms (pencil : IsCanonicalPencil k t r)
    (hU : ∀ x ∈ regular k (algebraMap L Ω t) S, algebraMap Ω B x ∈ U) {x y : L × (Gal(Ω/L) → B)}
    (hx : x ∈ logForms k t r (R.cochain C Ω B)) (hy : y ∈ logForms k t r (R.cochain C Ω B)) {a : L}
    (ha : a ∈ regular k t S) (e : x.1 = a * y.1) : IsAlmostCoboundary U (x.2 - a • y.2) := by
  have := IsScalarTower.to₁₂₄ k L Ω B
  have up {a} (ha : a ∈ regular k t S) := (map_mem_regular_iff (algebraMap L Ω) (.refl k)
    (fun c => (IsScalarTower.algebraMap_apply ..).symm) fun _ => .rfl).2 ha
  have smul {a} (ha : a ∈ regular k t S) {c : Gal(Ω/L) → B} (hc : IsAlmostCoboundary U c) :
      IsAlmostCoboundary U (a • c) := (hc.mul (IsScalarTower.algebraMap_apply L Ω B a ▸ hU _ (up ha))
    (conj_level · a)).congr fun _ => (Algebra.smul_def ..).symm
  have le : regular k t .univ ≤ regular k t S := regular_antitone S.subset_univ
  let Z : Submodule (regular k t .univ) (Gal(Ω/L) → B) :=
    ⟨⟨⟨{c | IsAlmostCoboundary U c}, IsAlmostCoboundary.add⟩, IsAlmostCoboundary.zero⟩, fun a _ => smul (le a.2)⟩
  obtain ⟨d, hd, d0, inv, hda⟩ := exists_denominator ha
  have := smul inv <| pencil.snd_mem (κ := R.cochain C Ω B) (Z := Z)
    (fun hf hg => funext fun γ => by simp [RootSystem.cochain, R.kummer_mul, hf, hg, add_smul])
    (fun c => funext fun γ => by simp [RootSystem.cochain, ← IsScalarTower.algebraMap_apply, R.kummer_algebraMap])
    (fun a ha b hb => (h.isAlmostCoboundary_sum R (G := Gal(Ω/L)) (smul_algebraMap · t) hU ![1, -1, -1]
      (fun i => algebraMap L Ω (![a + b, a, b] i)) (fun i => up (le (by fin_cases i; exacts [add_mem ha hb, ha, hb])))
      (by simp) (by simp [Fin.sum_univ_three])).congr fun γ => by
        simp [Fin.sum_univ_three, RootSystem.cochain, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
        ring)
    (sub_mem (Submodule.smul_mem _ ⟨d, hd⟩ hx) (Submodule.smul_mem _ ⟨_, hda⟩ hy))
    (by simp [Subalgebra.smul_def, e, mul_assoc])
  simpa [Subalgebra.smul_def, smul_sub, smul_smul, d0] using this

theorem isAlmostCoboundary_kummer (pencil : IsCanonicalPencil k t r) (f : L) :
    IsAlmostCoboundary (⊤ : Subalgebra C B) (R.cochain C Ω B f - (t / r * dlog k t r f) • R.cochain C Ω B t) := by
  refine h.isAlmostCoboundary_logForms R (S := ∅) (U := (⊤ : Subalgebra C B)) pencil (fun _ _ => trivial) (Submodule.subset_span ⟨f, rfl⟩)
    (Submodule.subset_span ⟨t, rfl⟩) (fun _ => False.elim) ?_
  have := IsParameter.ne_zero k t
  have := pencil.ne_zero
  simp only [dlog, derivative_parameter]
  field_simp

theorem exists_regular_near (pencil : IsCanonicalPencil k t r)
    (hU : ∀ x ∈ inside k (algebraMap L Ω t), algebraMap Ω B x ∈ U) :
    ∃ (η : Gal(Ω/L) → B) (A K : ℝ), (∀ γ, ‖η γ‖ ≤ A) ∧ ∀ (n : ℕ) f, (∀ v : Place k L, (p : ℤ) ^ n ∣ v.ord f) →
      ∃ a ∈ inside k t, ‖algebraMap L B (dlog k t r f - a)‖ ≤ (p : ℝ)⁻¹ ^ n * K ∧ ∃ c,
        IsAlmostCoboundary U (R.cochain C Ω B f - c - a • η) ∧ ∀ γ, ‖c γ‖ ≤ (p : ℝ)⁻¹ ^ n * K := by
  have := IsScalarTower.to₁₂₄ k L Ω B
  let ev (γ : Gal(Ω/L)) := (Algebra.linearMap L B).prodMap (LinearMap.proj (φ := fun _ => B) γ)
  have smul (γ) (a : L) (x) : ‖ev γ (a • x)‖ ≤ gaussNorm k t a * ‖ev γ x‖ := by
    grw [map_smul, ← algebraMap_smul B, norm_smul_le, h.norm_level]
  have nonneg := gaussNorm_nonneg k t
  obtain ⟨A, hA⟩ : ∃ A, ∀ f γ, ‖ev γ (dlog k t r f, R.cochain C Ω B f)‖ ≤ A := by
    obtain ⟨K, -, hK⟩ := exists_logDerivative_le (norm_prime_lt_one p k C) t
    refine ⟨max (gaussNorm k t r * K) 1, fun f γ => max_le_max ?_ ?_⟩
    · refine (h.norm_level (dlog k t r f)).trans_le ?_
      grw [dlog, mul_div_assoc, gaussNorm_mul_le, hK]
      exact nonneg r
    · simp [ev, RootSystem.cochain, norm_smul, PadicInt.norm_le_one]
  have bounded (x) (hx : x ∈ logForms k t r (R.cochain C Ω B)) : ∃ A, ∀ γ, ‖ev γ x‖ ≤ A := by
    induction hx using Submodule.span_induction with
    | mem _ hx => obtain ⟨f, rfl⟩ := hx; exact ⟨A, hA f⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ a b => exact ⟨_, fun γ => map_add (ev γ) _ _ ▸ _root_.norm_add_le_of_le (a.choose_spec γ) (b.choose_spec γ)⟩
    | smul a x _ hx => exact ⟨_, fun γ => (smul γ a x).trans (mul_le_mul_of_nonneg_left (hx.choose_spec γ) (nonneg _))⟩
  obtain ⟨η, hη⟩ := pencil.exists_one_mem_logForms (R.cochain C Ω B)
  obtain ⟨A', hA'⟩ := bounded _ hη
  obtain ⟨ι, _, b, K, c, u, third⟩ := pencil.exists_thirdKind
  refine ⟨η, A', |∑ i, K i * (gaussNorm k t (b i) * A)|, fun γ => (norm_snd_le _).trans (hA' γ), fun n f hf => ?_⟩
  obtain ⟨s, hc, mem⟩ := third f
  let y := ∑ v ∈ s, ∑ i, ((v.ord f * c v i) • b i) • (dlog k t r (u v i), R.cochain C Ω B (u v i))
  have small γ : ‖ev γ y‖ ≤ (p : ℝ)⁻¹ ^ n * |∑ i, K i * (gaussNorm k t (b i) * A)| := by
    refine Finset.sum_induction _ (‖ev γ ·‖ ≤ _) (fun x y hx hy => ?_) (by rw [map_zero, norm_zero]; positivity) fun v hv => ?_
    · simp only [map_add, norm_prod_le_iff] at hx hy ⊢
      exact ⟨norm_add_le_of_le hx.1 hy.1, norm_add_le_of_le hx.2 hy.2⟩
    grw [← le_abs_self, map_sum, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun i _ => (smul γ _ _).trans ?_
    obtain ⟨m, hm⟩ := hf v
    have := nonneg (b i)
    have := (norm_nonneg _).trans (hc v hv i)
    grw [Subalgebra.coe_smul, gaussNorm_smul, hm, Int.cast_mul, norm_mul, norm_mul, hc v hv i, hA,
      IsUltrametricDist.norm_intCast_le_one k m]
    · simp [norm_prime p k C, mul_assoc]
    · exact (norm_nonneg _).trans (hA 0 γ)
  replace mem : dlog k t r f - y.1 ∈ inside k t := by simpa [y, Prod.fst_sum, Subalgebra.smul_def] using mem
  refine ⟨_, mem, by rw [sub_sub_cancel]; exact (norm_fst_le _).trans (small 1), y.2, ?_,
    fun γ => (norm_snd_le _).trans (small γ)⟩
  exact h.isAlmostCoboundary_logForms R pencil hU (sub_mem (y := y) (Submodule.subset_span ⟨f, rfl⟩)
    (sum_mem fun _ _ => sum_mem fun _ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))) hη mem (mul_one _).symm

variable [IsGalois L Ω]

theorem exists_level_near (hp : ‖(p : k)‖ < 1) : ∃ K > 0, ∀ x : B, ∀ δ > 0,
    (∀ γ : Gal(Ω/L), ‖γ • x - x‖ ≤ δ) → ∃ y : L, ‖x - algebraMap L B y‖ ≤ K * δ := by
  obtain ⟨K, hK, ax⟩ := h.ax (G := Gal(Ω/L)) hp (smul_algebraMap · t)
  refine ⟨K, hK, fun x δ hδ hx => ?_⟩
  obtain ⟨y, hy, near⟩ := ax .univ x δ hδ fun γ _ => hx γ
  obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) y).2 (hy · trivial)
  exact ⟨y, by rwa [IsScalarTower.algebraMap_apply L Ω B]⟩

variable (C) in
theorem tate : ∃ K > 0, ∀ w x : B, ∀ δ > 0, (∀ γ : Gal(Ω/L), γ • w = w) →
    (∀ γ : Gal(Ω/L), ‖γ • x - x - padic C (R.kummer (algebraMap L Ω t) γ) • w‖ ≤ δ) → ‖w‖ ≤ K * δ := by
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  choose z hz using fun n => IsAlgClosed.exists_pow_nat_eq (algebraMap L Ω t) (NeZero.pos (p ^ n))
  obtain ⟨g, hg⟩ : ∃ g : Gal(Ω/L), R.kummer (algebraMap L Ω t) g ≠ 0 := by
    by_contra! zero
    obtain ⟨v, hv⟩ := Place.exists_notMem (IsParameter.transcendental (k := k) (t := t))
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |v.ord t| (Nat.one_lt_cast.2 hp.out.one_lt)
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (z n)).2 fun γ => by
      simpa [zero] using R.smul_root (smul_algebraMap γ t) (hz n)
    have : y ^ p ^ n = t := (algebraMap L Ω).injective (by rw [map_pow, hy, hz])
    exact hv (v.ord_nonneg_iff.1 (Int.eq_zero_of_abs_lt_dvd (by simp [← this]) hn).ge)
  obtain ⟨K₀, hK₀, level⟩ := h.exists_level_near (norm_prime_lt_one p k C)
  obtain ⟨K₁, hK₁, ax⟩ := h.ax (G := Gal(Ω/L)) (norm_prime_lt_one p k C) (smul_algebraMap · t)
  obtain ⟨K₂, hK₂, trace⟩ := exists_normalizedTrace_le k Ω t
  refine ⟨(1 + K₂ * (1 + K₁)) / ‖R.kummer (algebraMap L Ω t) g‖, by positivity, fun w x δ hδ hw hx => ?_⟩
  obtain ⟨a, ha⟩ := level w (δ / K₀) (by positivity) fun γ => by rw [hw, sub_self, norm_zero]; positivity
  rw [mul_div_cancel₀ _ hK₀.ne'] at ha
  obtain ⟨n, hn⟩ := exists_inv_prime_pow_mul_le p ‖w‖ hδ
  generalize n + 1 = n at hn
  have near (c : ℤ_[p]) : ‖padic C c • w - algebraMap L B ((c.toZModPow n).val • a)‖ ≤ δ := by
    have h₁ : ‖padic C (c - (c.toZModPow n).val : ℤ_[p]) • w‖ ≤ δ := by grw [norm_smul, norm_padic, norm_sub_val_le, hn]
    convert norm_add_le_of_le h₁ ((IsUltrametricDist.norm_nsmul_le _ (c.toZModPow n).val).trans ha) using 2
    rw [map_nsmul, map_sub, map_natCast]
    module
  replace hx (γ) := norm_add_le_of_le (hx γ) (near (R.kummer (algebraMap L Ω t) γ))
  simp only [sub_add_sub_cancel] at hx
  obtain ⟨y, hy, hxy⟩ := ax L⟮z n⟯.fixingSubgroup x δ hδ fun γ hγ => by
    simpa [R.toZModPow_kummer (a := 0) (γ := γ) (IsParameter.ne_zero k _) (hz n)
      (by simpa using hγ ⟨_, mem_adjoin_simple_self L _⟩)] using hx γ
  replace hy : y ∈ L⟮z n⟯ := (InfiniteGalois.fixedField_fixingSubgroup _).le fun γ => hy γ γ.2
  have hgy : y ∈ L⟮z n⟯.comap g.toAlgHom := (adjoin_simple_le_iff (K := L⟮z n⟯.comap g.toAlgHom)).2 (by
    show g • z n ∈ L⟮z n⟯
    rw [R.smul_root (smul_algebraMap g t) (hz n), ← algebraMap_smul L]
    exact smul_mem _ (mem_adjoin_simple_self L _)) hy
  specialize hx g
  specialize near (R.kummer (algebraMap L Ω t) g)
  generalize ((R.kummer (algebraMap L Ω t) g).toZModPow n).val • a = b at hx near
  have key := trace _ _ (hz n) _ (sub_mem (sub_mem (show g.toAlgHom y ∈ _ from hgy) hy) (L⟮z n⟯.algebraMap_mem b))
  rw [map_sub, map_sub, Algebra.normalizedTrace_map, Algebra.normalizedTrace_algebraMap_apply_eq_self, sub_self, zero_sub,
    gaussNorm_neg, ← h.norm_level, ← h.1] at key
  have : ‖algebraMap Ω B (g.toAlgHom y - y - algebraMap L Ω b)‖ ≤ δ + K₁ * δ := by
    convert _root_.norm_sub_le_of_le hx ((norm_conj_sub_le g _).trans hxy) using 2
    simp [smul_sub, conj_algebraMap, ← IsScalarTower.algebraMap_apply]
    ring
  grw [this] at key
  have := _root_.norm_add_le_of_le near key
  rw [sub_add_cancel, norm_smul, norm_padic] at this
  rw [div_mul_eq_mul_div, le_div_iff₀' (norm_pos_iff.2 hg)]
  linarith

end IsCompletion

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
