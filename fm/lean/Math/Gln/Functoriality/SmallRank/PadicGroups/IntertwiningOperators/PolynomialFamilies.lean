import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.LiftedRadicals
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.UnipotentModulus
import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.SiegelCharacter
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.LongWeylElement
import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.ConeSum
import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.SignedPermutations
import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.ParabolicSubgroups
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.UnramifiedComputation
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.PolynomialSectionFamilies
open AdelicSymplecticBasics LocalFactorsTheory
section lau
variable {σ : Type} [Fintype σ] {q : ℝ} {G : (σ → ℂ) → ℂ}
theorem ldiff2 (hq : 1 < q) (hF : Laurent q G) (a b : σ → ℂ) :
    Differentiable ℂ fun s : ℂ => G fun i => a i + s * b i := by
  obtain ⟨P, N, h⟩ := hF
  have e : (fun s : ℂ => G fun i => a i + s * b i) = fun s => MvPolynomial.eval (powerPoint q fun i => a i + s * b i) P /
      (∏ i, powerPoint q (fun i => a i + s * b i) i) ^ N := funext fun s => eq_div_of_mul_eq (prod_ne hq _ N) (h _)
  have d : ∀ i, Differentiable ℂ fun s : ℂ => powerPoint q (fun i => a i + s * b i) i := fun i =>
    Differentiable.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast (one_pos.trans hq).ne'))
  rw [e]
  refine Differentiable.div ?_ ((Differentiable.fun_finsetProd fun i _ => d i).pow N) fun s => prod_ne hq _ N
  clear e h
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p p' h h' => simp only [map_add]; exact h.add h'
  | mul_X p i h => simp only [map_mul, MvPolynomial.eval_X]; exact h.mul (d i)
theorem imag (hq : 1 < q) (hF : Laurent q G) (h0 : G ≠ 0) : ∃ z, (∀ i, (z i).re = 0) ∧ G z ≠ 0 := by
  by_contra hc
  push Not at hc
  refine h0 (funext fun z => ?_)
  have d := (ldiff2 hq hF (fun i => (z i).im * Complex.I) fun i => (z i).re).differentiableOn.analyticOnNhd
    isOpen_univ
  have t : Tendsto (fun x : ℝ => (x : ℂ) * Complex.I) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun x hx => ?_⟩
    · have : Continuous fun x : ℝ => (x : ℂ) * Complex.I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · simpa using hx
  have := d.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 0)
    (t.frequently (Eventually.frequently (.of_forall fun x => hc _ fun i => by simp))) (Set.mem_univ 1)
  simpa [add_comm] using this
end lau
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v} {l l' l'' : 𝔣.Ch}
theorem mem_GSp {z f} : f ∈ GSp M 𝔣 l z ↔ IsGenuineInducedSection M 𝔣 l z f := by
  let S : Submodule ℂ (M.G → 𝔣.Y) :=
    { carrier := {f | IsGenuineInducedSection M 𝔣 l z f}
      zero_mem' := ⟨by simp, by simp, by simp, by simp⟩
      add_mem' := fun h h' => ⟨fun x => by simp [h.1 x, h'.1 x, add_comm], fun b p x a c => by
          simp only [Pi.add_apply, h.2.1 b p x a c, h'.2.1 b p x a c, map_add, smul_add],
        fun u hu x => by simp [h.2.2.1 u hu, h'.2.2.1 u hu], M.open_add h.2.2.2 h'.2.2.2⟩
      smul_mem' := fun c f h => ⟨fun x => by simp [h.1 x], fun b p x a c' => by
          simp only [Pi.smul_apply, h.2.1 b p x a c', map_smul, smul_comm c],
        fun u hu x => by simp [h.2.2.1 u hu], M.open_smul h.2.2.2 c⟩ }
  exact SetLike.ext_iff.1 S.span_eq f
variable (M 𝔣) in
def IsPolynomialFamily (l : 𝔣.Ch) (g : 𝔣.Z → M.G → 𝔣.Y) : Prop := ∃ (m : ℕ) (ρ : Fin m → 𝔣.Z → ℂ)
  (f' : Fin m → 𝔣.Z → M.G → 𝔣.Y), (∀ j, Laurent (qv v) (ρ j) ∧ IsFlatGenuineSection M 𝔣 l (f' j)) ∧ ∀ z, g z = ∑ j, ρ j z • f' j z
theorem IsPolynomialFamily.mk' {ι : Type} [Fintype ι] {g} (ρ : ι → 𝔣.Z → ℂ) (f' : ι → 𝔣.Z → M.G → 𝔣.Y)
    (h : ∀ j, Laurent (qv v) (ρ j) ∧ IsFlatGenuineSection M 𝔣 l (f' j)) (e : ∀ z, g z = ∑ j, ρ j z • f' j z) : IsPolynomialFamily M 𝔣 l g :=
  ⟨_, ρ ∘ (Fintype.equivFin ι).symm, f' ∘ (Fintype.equivFin ι).symm, fun j => h _, fun z =>
    (e z).trans ((Fintype.equivFin ι).symm.sum_comp fun j => ρ j z • f' j z).symm⟩
theorem IsPolynomialFamily.of {f} (h : IsFlatGenuineSection M 𝔣 l f) : IsPolynomialFamily M 𝔣 l f :=
  ⟨1, fun _ _ => 1, fun _ => f, fun _ => ⟨.const 1, h⟩, by simp⟩
theorem IsPolynomialFamily.sec {g} (h : IsPolynomialFamily M 𝔣 l g) (z) : IsGenuineInducedSection M 𝔣 l z (g z) := by
  obtain ⟨m, ρ, f, a, e⟩ := h
  rw [e, ← mem_GSp]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (mem_GSp.2 ((a j).2.1 z))
theorem IsPolynomialFamily.laurent_coefficient_of_polynomialFamily (hl : 𝔣.Reg l) {g} (h : IsPolynomialFamily M 𝔣 l g) (x y) : Laurent (qv v) fun z => 𝔣.cof y (g z x) := by
  obtain ⟨m, ρ, f, a, e⟩ := h
  simp only [e, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, smul_eq_mul]
  refine LC.lsum _ fun j _ => (a j).1.mul ?_
  have := (G4.ht_laurent hl (M.pr x) 0).mul (.const (𝔣.cof y (f j 0 x)))
  convert this using 2 with z
  rw [G4.flat_eq hl (a j).2 z 0 x, map_smul, smul_eq_mul]
variable (M 𝔣) in
def Op (l l' : 𝔣.Ch) (A : 𝔣.Z → (M.G → 𝔣.Y) →ₗ[ℂ] (M.G → 𝔣.Y)) : Prop :=
  (∀ z f, IsGenuineInducedSection M 𝔣 l z f → IsGenuineInducedSection M 𝔣 l' z (A z f) ∧ ∀ x, A z (rt x f) = rt x (A z f)) ∧
  ∀ f, IsFlatGenuineSection M 𝔣 l f → IsPolynomialFamily M 𝔣 l' fun z => A z (f z)
theorem Op.of {D A} (h : IsRationalIntertwiner M 𝔣 l l' D A) : Op M 𝔣 l l' A := ⟨h.2.2.1, h.2.2.2.1⟩
theorem Op.pf {A} (h : Op M 𝔣 l l' A) {g} (hg : IsPolynomialFamily M 𝔣 l g) : IsPolynomialFamily M 𝔣 l' fun z => A z (g z) := by
  obtain ⟨m, ρ, f, a, e⟩ := hg
  choose k ρ' f' b e' using fun j => h.2 _ (a j).2
  refine IsPolynomialFamily.mk' (ι := Σ j, Fin (k j)) (fun p z => ρ p.1 z * ρ' p.1 p.2 z) (fun p => f' p.1 p.2)
    (fun p => ⟨(a _).1.mul (b _ _).1, (b _ _).2⟩) fun z => ?_
  simp only [e, map_sum, map_smul, Fintype.sum_sigma, mul_smul, ← Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => congrArg _ (e' j z)
theorem Op.id : Op M 𝔣 l l fun _ => LinearMap.id := ⟨fun _ _ h => ⟨h, fun _ => rfl⟩, fun _ h => .of h⟩
theorem Op.comp {A B} (h : Op M 𝔣 l l' A) (h' : Op M 𝔣 l' l'' B) : Op M 𝔣 l l'' fun z => B z ∘ₗ A z :=
  ⟨fun z f a => ⟨(h'.1 z _ (h.1 z f a).1).1, fun x => by
    simp only [LinearMap.comp_apply, (h.1 z f a).2, (h'.1 z _ (h.1 z f a).1).2]⟩,
    fun f a => h'.pf (h.2 f a)⟩
theorem ext_flat (hl : 𝔣.Reg l) {z f} (h : IsGenuineInducedSection M 𝔣 l z f) : ∃ g, IsFlatGenuineSection M 𝔣 l g ∧ g z = f :=
  ⟨_, G4.flat_tw hl h, funext fun x => by simp [G4.ht, G4.blockCharacter_zero]⟩
theorem flat_ne (hl : 𝔣.Reg l) {f} (h : IsFlatGenuineSection M 𝔣 l f) {z} (h0 : f z ≠ 0) :
    ∃ x y c, c ≠ 0 ∧ M.pr x ∈ Kv n v ∧ ∀ z, 𝔣.cof y (f z x) = c := by
  by_contra hc
  push Not at hc
  refine h0 (G4.gluedSection_ext hl (h.1 z) (mem_GSp.1 (zero_mem _)) fun x hx => G1.cof_sep 𝔣 _ fun y => ?_)
  by_contra e
  obtain ⟨z', h'⟩ := hc x y _ e hx
  exact h' (by rw [h.2 z' z x hx])
theorem ne_all (hl : 𝔣.Reg l) {z₀ f} (h : IsGenuineInducedSection M 𝔣 l z₀ f) (h0 : f ≠ 0) (z) : ∃ g, IsGenuineInducedSection M 𝔣 l z g ∧ g ≠ 0 := by
  obtain ⟨g, hg, rfl⟩ := ext_flat hl h
  obtain ⟨x, y, c, hc, -, e⟩ := flat_ne hl hg h0
  exact ⟨g z, hg.1 z, fun e' => hc (by rw [← e z, e']; simp)⟩
theorem Op.ext (hl : 𝔣.Reg l) (hl' : 𝔣.Reg l') {A B} (hA : Op M 𝔣 l l' A) (hB : Op M 𝔣 l l' B) {a b}
    (ha : Laurent (qv v) a) (hb : Laurent (qv v) b) {U : Set 𝔣.Z} (hU : IsOpen U) (hn : U.Nonempty)
    (e : ∀ z ∈ U, ∀ f, IsGenuineInducedSection M 𝔣 l z f → a z • A z f = b z • B z f) (z f) (hf : IsGenuineInducedSection M 𝔣 l z f) :
    a z • A z f = b z • B z f := by
  obtain ⟨g, hg, rfl⟩ := ext_flat hl hf
  refine funext fun x => sub_eq_zero.1 (G1.cof_sep 𝔣 _ fun y => ?_)
  have := LocalZetaIntegrals.laurent_eq_of_eqOn_open (one_lt_residueCard₇ v) (ha.mul ((hA.2 g hg).laurent_coefficient_of_polynomialFamily hl' x y)) (hb.mul ((hB.2 g hg).laurent_coefficient_of_polynomialFamily hl' x y)) hU hn
    (fun z hz => by simpa using congrArg (fun w => 𝔣.cof y (w x)) (e z hz _ (hg.1 z))) z
  simpa [sub_eq_zero] using this
theorem Op.scalar (hl : 𝔣.Reg l) (hI : StIrrG M 𝔣) {A} (hA : Op M 𝔣 l l A) : ∃ a, Laurent (qv v) a ∧
    (∀ z f, IsGenuineInducedSection M 𝔣 l z f → A z f = a z • f) ∧ ((∀ z f, IsGenuineInducedSection M 𝔣 l z f → f = 0) → a = fun _ => 1) := by
  by_cases h : ∀ z f, IsGenuineInducedSection M 𝔣 l z f → f = 0
  · exact ⟨_, .const 1, fun z f hf => by simp [h z f hf], fun _ => rfl⟩
  push Not at h
  obtain ⟨z₀, f₀, h0, h1⟩ := h
  obtain ⟨g, hg, rfl⟩ := ext_flat hl h0
  obtain ⟨x, y, c, hc, -, e⟩ := flat_ne hl hg h1
  obtain ⟨G, hG, G0, H⟩ := hI l hl
  have la := ((hA.2 g hg).laurent_coefficient_of_polynomialFamily hl x y).mul (.const c⁻¹)
  refine ⟨_, la, fun z f hf => ?_, fun h => (h1 (h _ _ h0)).elim⟩
  have := Op.ext hl hl hA Op.id (.const 1) la (U := {z | G z ≠ 0})
    (isOpen_ne_fun (hG.cont (one_lt_residueCard₇ v)) continuous_const) (Function.ne_iff.1 G0) (fun z hz f hf => by
      obtain ⟨c', h'⟩ := (H z hz).1 (A z) (hA.1 z)
      simp [h' _ hf, h' _ (hg.1 z), e, hc]) z f hf
  simpa using this
theorem Op.gen (hl : 𝔣.Reg l) (hl' : 𝔣.Reg l') {A} (hA : Op M 𝔣 l l' A) {z₀ f} (hf : IsGenuineInducedSection M 𝔣 l z₀ f)
    (h0 : A z₀ f ≠ 0) : ∃ G, Laurent (qv v) G ∧ G ≠ 0 ∧ ∀ z, G z ≠ 0 → ∃ f, IsGenuineInducedSection M 𝔣 l z f ∧ A z f ≠ 0 := by
  obtain ⟨g, hg, rfl⟩ := ext_flat hl hf
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  obtain ⟨y, hy⟩ := not_forall.1 (mt (G1.cof_sep 𝔣 _) hx)
  exact ⟨_, (hA.2 g hg).laurent_coefficient_of_polynomialFamily hl' x y, fun e => hy (congrFun e z₀), fun z hz =>
    ⟨g z, hg.1 z, fun e => hz (by simp [e])⟩⟩
end SymplecticTransfer.PolynomialSectionFamilies
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.PolynomialSectionFamilies
open AdelicSymplecticBasics LocalFactorsTheory
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v} {l l' l'' : 𝔣.Ch}
theorem far_open (l l' : 𝔣.Ch) (X : ℝ) : ∃ U : Set 𝔣.Z, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U, 𝔣.Far l l' X z := by
  refine ⟨{z | ∀ a b, wtL l b < wtL l a → X < (wtL z a - wtL z b).re}, ?_, ⟨fun i => ((|X| + 1) * l i : ℝ),
    fun a b h => ?_⟩, fun z hz a b h _ => (hz a b h).le⟩
  · simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const ?_
    rcases a with a | a <;> rcases b with b | b <;> simp only [wtL, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  · have e : ∀ a, wtL (fun i => (((|X| + 1) * l i : ℝ) : ℂ)) a = (((|X| + 1) * (wtL l a : ℤ) : ℝ) : ℂ) := by
      rintro (a | a) <;> simp [wtL]
    have h1 : ((wtL l b : ℤ) : ℝ) + 1 ≤ (wtL l a : ℤ) := by exact_mod_cast h
    rw [e, e, ← Complex.ofReal_sub, Complex.ofReal_re]
    nlinarith [le_abs_self X, abs_nonneg X]
theorem iwahori {lam : Fin n → ℤ} {m : ℕ} {u p k : Sp n (Fv F v)} (hu : u ∈ localUnipotentRadicalSp v (-lam))
    (hp : p ∈ parabolicSp v lam) (hk : k ∈ Kvc n v (m + 1)) (e : u = p * k) : u ∈ Kvc n v (m + 1) := by
  have hk' : Cong v (m + 1) (k⁻¹).val := inv_mem hk
  have e' : u.val * (k⁻¹).val = p.val := by rw [← Submonoid.coe_mul, e]; simp
  generalize (k⁻¹).val = k' at *
  set r := (qv v)⁻¹ ^ (m + 1)
  have r0 : 0 < r := pow_pos (inv_residueCard_pos₂ v) _
  have r1 : r < 1 := pow_lt_one₀ (inv_residueCard_pos₂ v).le (inv_residueCard_lt_one₂ v) (by simp)
  intro a b
  have h1 : ‖(u.val - 1) a‖ ≤ max r (‖(u.val - 1) a‖ * r) := by
    refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left r0.le)).2 fun c => ?_
    by_cases h : wtL lam c ≤ wtL lam a
    · rw [Matrix.sub_apply, G1.mem_uSp.1 hu a c (by simpa [G4.doubledWeight_neg] using h)]; simp [r0.le]
    have h0 := G1.mem_parabolicSp.1 hp a c (not_le.1 h)
    have h2 : (1 : Matrix _ _ (Fv F v)) a c = 0 := one_apply_ne fun e => h (e ▸ le_rfl)
    have : (u.val - 1) a c = -(k' - 1) a c - ((u.val - 1) * (k' - 1)) a c := by
      rw [show (u.val - 1) * (k' - 1) = u.val * k' - u.val - k' + 1 by noncomm_ring, e']
      simp [h0, h2]; ring
    rw [this]
    refine norm_sub_le_of_le_local (by rw [norm_neg]; exact le_max_of_le_left (hk' a c)) (le_max_of_le_right ?_)
    rw [mul_apply]
    exact norm_sum_le_of_le_local _ _ (by positivity) fun d _ => by
      rw [norm_mul]; exact mul_le_mul (norm_le_pi_norm _ d) (hk' d c) (norm_nonneg _) (norm_nonneg _)
  refine (norm_le_pi_norm _ b).trans ?_
  rcases le_max_iff.1 h1 with h | h
  · exact h
  · nlinarith [norm_nonneg ((u.val - 1) a)]
theorem J_ne (hL : StLift M) (hl : 𝔣.Reg l) (l') {z f₀} (h : IsGenuineInducedSection M 𝔣 l z f₀) (h0 : f₀ ≠ 0) :
    ∃ f y, IsGenuineInducedSection M 𝔣 l z f ∧ ∫ u : 𝔣.S l l', 𝔣.cof y (f (can M u.1 * 1)) ∂G4.μS 𝔣 l l' ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  obtain ⟨y, hy⟩ := not_forall.1 (mt (G1.cof_sep 𝔣 _) hx)
  have hg := (G4.gluedSection_iff hl).1 (G4.gSec_rt_of_gSec hl h x)
  have hy : 𝔣.cof y (rt x f₀ 1) ≠ 0 := by simpa [rt] using hy
  generalize rt x f₀ = g at *
  obtain ⟨m, hm⟩ := exists_Kvc (IntertwiningOperatorMajorants.ev_lift ((LA.ev_f M hg.1).and (hL.2.2.2.2.1 (-𝔣.up l)).2))
  let O : Set (Sp n (Fv F v)) := {g | ∃ p ∈ parabolicSp v (𝔣.up l), ∃ k ∈ Kvc n v (m + 1), g = p * k}
  have O1 : ∀ p ∈ parabolicSp v (𝔣.up l), ∀ g ∈ O, p * g ∈ O := fun p hp g ⟨p', a, k, b, e⟩ =>
    ⟨p * p', mul_mem hp a, k, b, by rw [e, mul_assoc]⟩
  have O2 : ∀ p ∈ Kvc n v (m + 1), ∀ g ∈ O, g * p ∈ O := fun p hp g ⟨p', a, k, b, e⟩ =>
    ⟨p', a, k * p, mul_mem b hp, by rw [e, mul_assoc]⟩
  refine ⟨fun x => if M.pr x ∈ O then g x else 0, y, (G4.gluedSection_iff hl).2 ⟨LA.open_of_nhds M (fun x => if M.pr x ∈ O then g x else 0) ?_, fun p hp x => ?_⟩, ?_⟩
  · filter_upwards [LA.ev_f M hg.1, LA.ev_K M ((Kvc_open (m + 1)).mem_nhds (one_mem _))] with k a b x
    have : M.pr (x * M.s k) ∈ O ↔ M.pr x ∈ O := by
      rw [map_mul, M.projSection]
      exact ⟨fun h => by simpa using O2 _ (inv_mem b) _ h, O2 _ b _⟩
    simp only [this, a]
  · have : M.pr (p * x) ∈ O ↔ M.pr x ∈ O := by
      rw [map_mul]
      exact ⟨fun h => by simpa using O1 _ (inv_mem hp) _ h, O1 _ hp _⟩
    simp only [this, hg.2 p hp]
    split_ifs <;> simp
  · let T : Set (𝔣.S l l') := {u | u.1 ∈ Kvc n v (m + 1)}
    have To : IsOpen T := (Kvc_open _).preimage continuous_subtype_val
    have Tc : IsCompact T := G4.S_closed.isClosedEmbedding_subtypeVal.isCompact_preimage (Kvc_compact _)
    have : (fun u : 𝔣.S l l' => 𝔣.cof y (if M.pr (can M u.1 * 1) ∈ O then g (can M u.1 * 1) else 0)) =
        T.indicator fun _ => 𝔣.cof y (g 1) := funext fun u => by
      rw [mul_one, G4.pr_can_eq_of_mem_uSp u.2.2]
      by_cases hu : u ∈ T
      · obtain ⟨hk, a, b⟩ := hm u.1 (Kvc_anti (Nat.le_succ m) hu)
        rw [if_pos ⟨1, one_mem _, u.1, hu, by simp⟩, Set.indicator_of_mem hu, b u.2.2, ← a 1, one_mul]
      · rw [if_neg fun ⟨p, a, k, b, e⟩ => hu (iwahori u.2.2 a b e), Set.indicator_of_notMem hu, map_zero]
    rw [this, integral_indicator_const _ To.measurableSet]
    exact smul_ne_zero (ENNReal.toReal_ne_zero.2 ⟨To.measure_ne_zero _ ⟨1, one_mem (Kvc n v (m + 1))⟩, Tc.measure_ne_top⟩) hy
theorem rat_ne (hL : StLift M) (hl : 𝔣.Reg l) {D A} (h : IsRationalIntertwiner M 𝔣 l l' D A) {z₀ f₀} (hf : IsGenuineInducedSection M 𝔣 l z₀ f₀)
    (h0 : f₀ ≠ 0) : ∃ z f, IsGenuineInducedSection M 𝔣 l z f ∧ A z f ≠ 0 := by
  obtain ⟨X, hX⟩ := h.2.2.2.2
  obtain ⟨U, a, b, c⟩ := far_open l l' X
  obtain ⟨z, hz, hD⟩ : ∃ z ∈ U, D z ≠ 0 := by
    by_contra hc
    push Not at hc
    exact LocalZetaIntegrals.ne_zero_of_nonzeroOnDiagonalLines h.2.1 (funext (LocalZetaIntegrals.laurent_eq_of_eqOn_open (one_lt_residueCard₇ v) h.1 (.const 0) a b hc))
  obtain ⟨g, hg, g0⟩ := ne_all hl hf h0 z
  obtain ⟨f, y, hf, e⟩ := J_ne hL hl l' hg g0
  exact ⟨z, f, hf, fun e' => mul_ne_zero hD e (by rw [(hX z (c z hz) f hf 1 y).2, e']; simp)⟩
theorem rat_cmp (hl : 𝔣.Reg l) (hl' : 𝔣.Reg l') {D A D' A'} (h : IsRationalIntertwiner M 𝔣 l l' D A) (h' : IsRationalIntertwiner M 𝔣 l l' D' A')
    (z f) (hf : IsGenuineInducedSection M 𝔣 l z f) : D' z • A z f = D z • A' z f := by
  obtain ⟨X, hX⟩ := h.2.2.2.2
  obtain ⟨X', hX'⟩ := h'.2.2.2.2
  obtain ⟨U, a, b, c⟩ := far_open l l' (max X X')
  refine Op.ext hl hl' (.of h) (.of h') h'.1 h.1 a b (fun z hz f hf => ?_) z f hf
  refine funext fun x => sub_eq_zero.1 (G1.cof_sep 𝔣 _ fun y => ?_)
  have e := (hX z (fun a b i j => (le_max_left _ _).trans (c z hz a b i j)) f hf x y).2
  have e' := (hX' z (fun a b i j => (le_max_right _ _).trans (c z hz a b i j)) f hf x y).2
  simp only [map_sub, Pi.smul_apply, map_smul, smul_eq_mul, ← e, ← e']; ring
theorem adj_symm {i j} (h : 𝔣.Adj i j l l') : 𝔣.Adj i j l' l := by
  obtain ⟨a, b, c, d, e⟩ := h
  have := (a i j).1
  have := (b i j).1
  exact ⟨b, a, fun x y => (c x y).symm, by omega, fun x y h => (e x y h).symm⟩
theorem comp_ne (hI : StIrrG M 𝔣) (hl : 𝔣.Reg l) (hl' : 𝔣.Reg l') {A B} (hA : Op M 𝔣 l l' A) (hB : Op M 𝔣 l' l'' B)
    (hl'' : 𝔣.Reg l'') (a : ∃ z f, IsGenuineInducedSection M 𝔣 l z f ∧ A z f ≠ 0) (b : ∃ z f, IsGenuineInducedSection M 𝔣 l' z f ∧ B z f ≠ 0) :
    ∃ z f, IsGenuineInducedSection M 𝔣 l z f ∧ B z (A z f) ≠ 0 := by
  obtain ⟨_, _, a1, a2⟩ := a
  obtain ⟨_, _, b1, b2⟩ := b
  obtain ⟨G1, g1, n1, H1⟩ := hA.gen hl hl' a1 a2
  obtain ⟨G2, g2, n2, H2⟩ := hB.gen hl' hl'' b1 b2
  obtain ⟨G3, g3, n3, H3⟩ := hI l' hl'
  have q := one_lt_residueCard₇ v
  obtain ⟨z, hz, h⟩ := imag q ((g1.mul g2).mul g3) (LocalZetaIntegrals.lne q (g1.mul g2) g3 (LocalZetaIntegrals.lne q g1 g2 n1 n2) n3)
  simp only [ne_eq, mul_eq_zero, not_or] at h
  obtain ⟨f, f1, f2⟩ := H1 z h.1.1
  obtain ⟨g, g1, g2⟩ := H2 z h.1.2
  rcases (H3 z h.2).2 hz ((GSp M 𝔣 l z).map (A z)) (by
      rintro _ ⟨f, hf, rfl⟩; exact mem_GSp.2 (hA.1 z f (mem_GSp.1 hf)).1) (by
      rintro x _ ⟨f, hf, rfl⟩
      exact ⟨_, mem_GSp.2 (G4.gSec_rt_of_gSec hl (mem_GSp.1 hf) x), (hA.1 z f (mem_GSp.1 hf)).2 x⟩) with e | e
  · exact (f2 ((Submodule.eq_bot_iff _).1 e _ ⟨f, mem_GSp.2 f1, rfl⟩)).elim
  · obtain ⟨f', h1, rfl⟩ : g ∈ (GSp M 𝔣 l z).map (A z) := e ▸ mem_GSp.2 g1
    exact ⟨z, f', mem_GSp.1 h1, g2⟩
theorem stMu (hL : StLift M) (hI : StIrrG M 𝔣) (hR : StRank1 M 𝔣) : StMu M 𝔣 := by
  intro i j l l' D A D' A' adj h h'
  have hl := adj.1
  have hl' := adj.2.1
  have q := one_lt_residueCard₇ v
  obtain ⟨a, la, ha, ha1⟩ := ((Op.of h).comp (.of h')).scalar hl hI
  refine ⟨a, la, ?_, ha⟩
  by_cases h0 : ∀ z f, IsGenuineInducedSection M 𝔣 l z f → f = 0
  · rw [ha1 h0]; exact fun _ => ⟨0, one_ne_zero⟩
  push Not at h0
  obtain ⟨z₀, f₀, s0, n0⟩ := h0
  obtain ⟨D0, A0, r, d⟩ := hR i j l l' adj
  obtain ⟨D0', A0', r', d'⟩ := hR i j l' l (adj_symm adj)
  obtain ⟨b, lb, hb, -⟩ := ((Op.of r).comp (.of r')).scalar hl hI
  simp only [LinearMap.comp_apply] at ha hb
  have n1 := rat_ne hL hl r s0 n0
  obtain ⟨z₁, f₁, s1, n1'⟩ := id n1
  obtain ⟨z₂, f₂, s2, n2⟩ := comp_ne hI hl hl' (.of r) (.of r') hl n1 (rat_ne hL hl' r' (r.2.2.1 _ _ s1).1 n1')
  obtain ⟨g, hg, rfl⟩ := ext_flat hl s0
  obtain ⟨x, y, c, hc, hx, e⟩ := flat_ne hl hg n0
  have one : ∀ z z' : 𝔣.Z, z i + z j = z' i + z' j → b z = b z' := fun z z' s => by
    obtain ⟨k, hk, ek⟩ := ext_flat hl' (r.2.2.1 z _ (hg.1 z)).1
    have ek' : k z' = A0 z' (g z') := G4.gluedSection_ext hl' (hk.1 z') (r.2.2.1 z' _ (hg.1 z')).1 fun x hx => by
      rw [hk.2 z' z x hx, ek, (d z z' s).2 g hg x hx]
    have := congrArg (𝔣.cof y) ((d' z z' s).2 k hk x hx)
    rw [ek, ek', hb _ _ (hg.1 z), hb _ _ (hg.1 z')] at this
    simpa [e, hc] using this
  have nb : NonzeroOnDiagonalLines b := fun z => ⟨(z₂ i + z₂ j - z i - z j) / 2, by
    rw [one _ z₂ (by ring)]; rintro e; exact n2 (by rw [hb _ _ s2, e, zero_smul])⟩
  intro z
  obtain ⟨s, hs⟩ := LocalZetaIntegrals.nonzeroOnDiagonalLines_mul q (h.1.mul h'.1) lb (LocalZetaIntegrals.nonzeroOnDiagonalLines_mul q h.1 h'.1 h.2.1 h'.2.1) nb z
  refine ⟨s, fun e0 => hs ?_⟩
  generalize (fun i => z i + s) = w at *
  have e1 := congrArg (A0' w) (rat_cmp hl hl' h r w _ (hg.1 w))
  have e2 := rat_cmp hl' hl h' r' w _ (h.2.2.1 w _ (hg.1 w)).1
  rw [ha _ _ (hg.1 w), e0, zero_smul, smul_zero] at e2
  rw [map_smul, map_smul, hb _ _ (hg.1 w)] at e1
  have e3 := congrArg (fun t => 𝔣.cof y ((D' w • t) x)) e1
  simp only [smul_comm (D' w) (D0 w), ← e2] at e3
  simp [e, hc] at e3
  simp; tauto
end SymplecticTransfer.PolynomialSectionFamilies
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.PolynomialSectionFamilies
open AdelicSymplecticBasics LocalFactorsTheory
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v} {l l' l'' : 𝔣.Ch}
theorem far_of (du : Bool) (ho : ∀ a b, l a < l b ↔ l' a < l' b) (hs : ∀ a b,
    (0 < l a + l b → l' a + l' b < 0 → du = false) ∧ (l a + l b < 0 → 0 < l' a + l' b → du = true))
    {X Y : ℝ} (hY : |X| ≤ Y) {z} (hz : z ∈ LocalZetaIntegrals.half _ du Y) : 𝔣.Far l l' X z := by
  have := le_abs_self X
  have := abs_nonneg X
  rintro (a | a) (b | b) h h' <;> simp only [wtL, Sum.elim_inl, Sum.elim_inr] at h h' ⊢
  · have := ho b a; omega
  · obtain rfl := (hs a b).1 (by omega) (by omega)
    have h1 := hz a; have h2 := hz b
    simp at h1 h2 ⊢; linarith
  · obtain rfl := (hs a b).2 (by omega) (by omega)
    have h1 := hz a; have h2 := hz b
    simp at h1 h2 ⊢; linarith
  · have := ho a b; omega
def sg (du : Bool) : ℤ := if du then -1 else 1
theorem far_adj {du i j} (h : 𝔣.Adj i j l l') (hs : 0 < sg du * (l i + l j)) {X Y : ℝ} (hY : |X| ≤ Y) {z}
    (hz : z ∈ LocalZetaIntegrals.half _ du Y) : 𝔣.Far l l' X z := by
  refine far_of du h.2.2.1 (fun a b => ?_) hY hz
  by_cases e : s(a, b) = s(i, j)
  · have : l a + l b = l i + l j := by
      rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
    cases du <;> simp [sg] at hs ⊢ <;> omega
  · have := h.2.2.2.2 a b e; omega
theorem far_l0 {du} {X Y : ℝ} (hY : |X| ≤ Y) {z} (hz : z ∈ LocalZetaIntegrals.half _ du Y) : 𝔣.Far (𝔣.l0 du) (𝔣.l0 !du) X z := by
  refine far_of du (fun a b => ?_) (fun a b => ?_) hY hz <;> cases du <;> simp [Fam.l0] <;> omega
theorem reg_l0 (du) : 𝔣.Reg (𝔣.l0 du) := fun i j => by
  cases du <;> simp [Fam.l0] <;> omega
abbrev OpT (M : Mp n v ψ) (𝔣 : Fam n v) := 𝔣.Z → (M.G → 𝔣.Y) →ₗ[ℂ] (M.G → 𝔣.Y)
def cmp (A : ℕ → OpT M 𝔣) : ℕ → OpT M 𝔣
  | 0 => fun _ => LinearMap.id
  | k + 1 => fun z => A k z ∘ₗ cmp A k z
theorem cmp_op {N} {l : ℕ → 𝔣.Ch} {A} (h : ∀ k < N, Op M 𝔣 (l k) (l (k + 1)) (A k)) :
    ∀ k ≤ N, Op M 𝔣 (l 0) (l k) (cmp A k)
  | 0, _ => Op.id
  | k + 1, hk => (cmp_op h k (by omega)).comp (h k hk)
theorem gal (hR : StRank1 M 𝔣) (hF : StFact M 𝔣) (du) : ∃ (N : ℕ) (l : ℕ → 𝔣.Ch)
    (e : Fin N ≃ {p : Fin 𝔣.β.r × Fin 𝔣.β.r // p.1 ≤ p.2}) (D : ℕ → 𝔣.Z → ℂ) (A : ℕ → OpT M 𝔣),
    l 0 = 𝔣.l0 du ∧ l N = 𝔣.l0 (!du) ∧ (∀ k : Fin N, 𝔣.Adj (e k).1.1 (e k).1.2 (l k) (l (k + 1)) ∧
      0 < sg du * (l k (e k).1.1 + l k (e k).1.2)) ∧ (∀ k < N, IsRationalIntertwiner M 𝔣 (l k) (l (k + 1)) (D k) (A k)) ∧
    ∃ X, ∀ z ∈ LocalZetaIntegrals.half _ du X, (∀ k < N, ∀ f, IsGenuineInducedSection M 𝔣 (l k) z f →
      IsIntertwiningIntegral M 𝔣 (l k) (l (k + 1)) (D k z) f (A k z f)) ∧ ∀ f, IsGenuineInducedSection M 𝔣 (l 0) z f →
      IsIntertwiningIntegral M 𝔣 (l 0) (l N) (∏ k ∈ Finset.range N, D k z) f (cmp A N z f) := by
  obtain ⟨N, l, e, h0, hN, adj, X, hX⟩ := hF du
  have : ∀ k, ∃ D A, k < N → IsRationalIntertwiner M 𝔣 (l k) (l (k + 1)) D A := fun k => by
    by_cases h : k < N
    · obtain ⟨D, A, r, -⟩ := hR _ _ _ _ (adj ⟨k, h⟩); exact ⟨D, A, fun _ => r⟩
    · exact ⟨0, 0, fun h' => (h h').elim⟩
  choose D A r using this
  have sg' : ∀ t : ℕ, ∀ k : Fin N, t ≤ k → 0 < sg du * (l t (e k).1.1 + l t (e k).1.2) := by
    intro t k
    induction t with
    | zero => intro _; rw [h0]; cases du <;> simp [sg, Fam.l0] <;> omega
    | succ t ih =>
      intro ht
      have ih := ih (by omega)
      have a := adj ⟨t, by omega⟩
      have ne : s((e k).1.1, (e k).1.2) ≠ s((e ⟨t, by omega⟩).1.1, (e ⟨t, by omega⟩).1.2) := fun h => by
        have : e k = e ⟨t, by omega⟩ := by
          have h1 := (e k).2
          have h2 := (e ⟨t, by omega⟩).2
          rcases Sym2.eq_iff.1 h with ⟨b, c⟩ | ⟨b, c⟩
          · exact Subtype.ext (Prod.ext b c)
          · exact Subtype.ext (Prod.ext (by omega) (by omega))
        have := congrArg Fin.val (e.injective this)
        simp at this; omega
      have b := a.2.2.2.2 _ _ ne
      have c := (a.2.1 (e k).1.1 (e k).1.2).1
      cases du <;> simp [sg] at ih b c ⊢ <;> omega
  choose Y hY using fun k : Fin N => (r k k.2).2.2.2.2
  refine ⟨N, l, e, D, A, h0, hN, fun k => ⟨adj k, sg' k k le_rfl⟩, r, |X| + ∑ k, |Y k|, fun z hz => ?_⟩
  have b : 0 ≤ ∑ k, |Y k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have J : ∀ k < N, ∀ f, IsGenuineInducedSection M 𝔣 (l k) z f → IsIntertwiningIntegral M 𝔣 (l k) (l (k + 1)) (D k z) f (A k z f) := fun k hk =>
    hY ⟨k, hk⟩ z (far_adj (adj ⟨k, hk⟩) (sg' k ⟨k, hk⟩ le_rfl) (le_add_of_nonneg_of_le (abs_nonneg _)
      (Finset.single_le_sum (f := fun k => |Y k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _))) hz)
  have o := cmp_op fun k hk => Op.of (r k hk)
  exact ⟨J, fun f hf => hX z (by rw [h0, hN]; exact far_l0 (by linarith) hz) (fun k => D k z)
    (fun k => cmp A k z f) (fun k hk => ((o k hk).1 z f hf).1) fun k hk => J k hk _ ((o k hk.le).1 z f hf).1⟩
variable (M 𝔣) in
def Tot (Λ : 𝔣.Lam) (du du' : Bool) (D : 𝔣.Z → ℂ) (c : ℂ) (A : OpT M 𝔣) : Prop :=
  Laurent (qv v) D ∧ NonzeroOnDiagonalLines D ∧ c ≠ 0 ∧ Op M 𝔣 (𝔣.l0 du) (𝔣.l0 du') A ∧ ∃ X, ∀ z ∈ LocalZetaIntegrals.half _ du X, ∀ f g,
    IsInducedSection M 𝔣 du z f → IsInducedSection M 𝔣 du' z g → toG M 𝔣 du' g = A z (toG M 𝔣 du f) → ∀ x a,
    Integrable (fun b => Λ z (rt a (f ((w0 M)⁻¹ * M.nt b * x)))) (volU n v) ∧
    D z * ∫ b, Λ z (rt a (f ((w0 M)⁻¹ * M.nt b * x))) ∂volU n v = c * Λ z (rt a (g x))
theorem tot_of (hS : StStage M 𝔣) (hW : WhittakerIntertwiningConvergence M 𝔣) {Λ} (hΛ : 𝔣.Jac ψ Λ) {du} {N} {l : ℕ → 𝔣.Ch}
    {D : ℕ → 𝔣.Z → ℂ} {A : ℕ → OpT M 𝔣} (h0 : l 0 = 𝔣.l0 du) (hN : l N = 𝔣.l0 (!du))
    (r : ∀ k < N, IsRationalIntertwiner M 𝔣 (l k) (l (k + 1)) (D k) (A k)) {X} (hX : ∀ z ∈ LocalZetaIntegrals.half _ du X, ∀ f,
      IsGenuineInducedSection M 𝔣 (l 0) z f → IsIntertwiningIntegral M 𝔣 (l 0) (l N) (∏ k ∈ Finset.range N, D k z) f (cmp A N z f)) :
    ∃ c, (du = false → c = 1) ∧ Tot M 𝔣 Λ du (!du) (fun z => ∏ k ∈ Finset.range N, D k z) c (cmp A N) := by
  obtain ⟨c, Y, c0, c1, hY⟩ := hW Λ hΛ du
  have o := cmp_op (fun k hk => Op.of (r k hk)) N le_rfl
  rw [h0, hN] at o hX
  refine ⟨c, c1, LC.laurent_finset_prod₂ _ fun k hk => (r k (Finset.mem_range.1 hk)).1, ?_, c0, o, max X Y,
    fun z hz f g hf hg e => hY z (fun i => (le_max_right _ _).trans_lt (hz i)) _ f g hf hg ?_⟩
  · simp only [← Fin.prod_univ_eq_prod_range (fun k => D k _)]
    exact LocalZetaIntegrals.nonzeroOnDiagonalLines_prod (one_lt_residueCard₇ v) _ (fun k => (r k k.2).1) fun k _ => (r k k.2).2.1
  · rw [e]; exact hX z (fun i => (le_max_left _ _).trans_lt (hz i)) _ (((hS.2 du).1 z).1 f hf)
theorem tot (hS : StStage M 𝔣) (hI : StIrrG M 𝔣) (hR : StRank1 M 𝔣) (hF : StFact M 𝔣) (hW : WhittakerIntertwiningConvergence M 𝔣)
    (hM : StMu M 𝔣) {Λ} (hΛ : 𝔣.Jac ψ Λ) (du) : ∃ D c A μ, Tot M 𝔣 Λ du (!du) D c A ∧ Laurent (qv v) μ ∧ NonzeroOnDiagonalLines μ ∧
      ∀ z, μ z ≠ 0 → ∀ f, IsGenuineInducedSection M 𝔣 (𝔣.l0 du) z f → A z f = 0 → f = 0 := by
  obtain ⟨N, l, e, D, A, h0, hN, adj, r, X, hX⟩ := gal hR hF du
  obtain ⟨c, -, T⟩ := tot_of hS hW hΛ h0 hN r fun z hz => (hX z hz).2
  have : ∀ k : Fin N, ∃ a, Laurent (qv v) a ∧ NonzeroOnDiagonalLines a ∧ ∀ z, a z ≠ 0 → ∀ f, IsGenuineInducedSection M 𝔣 (l k) z f →
      A k z f = 0 → f = 0 := fun k => by
    obtain ⟨D', A', r', -⟩ := hR _ _ _ _ (adj_symm (adj k).1)
    obtain ⟨a, a1, a2, a3⟩ := hM _ _ _ _ _ _ _ _ (adj k).1 (r k k.2) r'
    exact ⟨a, a1, a2, fun z hz f hf e => by simpa [e, hz] using (a3 z f hf).symm⟩
  choose a a1 a2 a3 using this
  refine ⟨_, c, _, fun z => ∏ k, a k z, T, LC.laurent_finset_prod₂ _ fun k _ => a1 k,
    LocalZetaIntegrals.nonzeroOnDiagonalLines_prod (one_lt_residueCard₇ v) _ a1 fun k _ => a2 k, fun z hz f hf => ?_⟩
  have o := cmp_op fun k hk => Op.of (r k hk)
  rw [← h0] at hf
  have : ∀ k ≤ N, cmp A k z f = 0 → f = 0 := by
    intro k
    induction k with
    | zero => exact fun _ h => h
    | succ k ih => exact fun hk h => ih (by omega) (a3 ⟨k, hk⟩ z
        (Finset.prod_ne_zero_iff.1 hz _ (Finset.mem_univ _)) _ ((o k (by omega)).1 z f hf).1 h)
  exact this N le_rfl
end SymplecticTransfer.PolynomialSectionFamilies
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.PolynomialSectionFamilies
open AdelicSymplecticBasics LocalFactorsTheory
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v} {l l' l'' : 𝔣.Ch}
theorem inductionInStages_sum {m} (du) (ρ : Fin m → ℂ) (f : Fin m → M.G → 𝔣.Fn) :
    toG M 𝔣 du (∑ j, ρ j • f j) = ∑ j, ρ j • toG M 𝔣 du (f j) := funext fun x => by simp [toG]
theorem flat_inductionInStages (hS : StStage M 𝔣) {du f} (h : FlatSec M 𝔣 du f) :
    IsFlatGenuineSection M 𝔣 (𝔣.l0 du) fun z => toG M 𝔣 du (f z) := ((hS.2 du).2 f h.1).1 h
theorem exists_laurent_flat_lift_polynomialFamily (hS : StStage M 𝔣) {du g} (h : IsPolynomialFamily M 𝔣 (𝔣.l0 du) g) : ∃ (m : ℕ) (ρ : Fin m → 𝔣.Z → ℂ)
    (f : Fin m → 𝔣.Z → M.G → 𝔣.Fn), (∀ j, Laurent (qv v) (ρ j) ∧ FlatSec M 𝔣 du (f j)) ∧ ∀ z,
    IsInducedSection M 𝔣 du z (∑ j, ρ j z • f j z) ∧ toG M 𝔣 du (∑ j, ρ j z • f j z) = g z := by
  obtain ⟨m, ρ, g', a, e⟩ := h
  choose f h1 h2 using fun j z => (((hS.2 du).1 z).2 _ ((a j).2.1 z)).exists
  refine ⟨m, ρ, f, fun j => ⟨(a j).1, ((hS.2 du).2 _ (h1 j)).2 ?_⟩, fun z => ⟨?_, ?_⟩⟩
  · simp only [h2]; exact (a j).2
  · exact mem_sectionSpace.1 (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (mem_sectionSpace.2 (h1 j z)))
  · simp only [inductionInStages_sum, h2, e]
theorem lam_sum (Λ : 𝔣.Fn →ₗ[ℂ] ℂ) {m} (ρ : Fin m → ℂ) (f : Fin m → M.G → 𝔣.Fn) (x a) :
    Λ (rt a ((∑ j, ρ j • f j) x)) = ∑ j, ρ j * Λ (rt a (f j x)) := by
  have : rt a ((∑ j, ρ j • f j) x) = ∑ j, ρ j • rt a (f j x) := funext fun g => by simp [rt]
  rw [this]; simp
theorem exists_isIntertwiningExpansion (hS : StStage M 𝔣) {Λ du D c A} (T : Tot M 𝔣 Λ du (!du) D c A) {f} (hf : FlatSec M 𝔣 du f) :
    ∃ m, ∃ (ρ : Fin m → 𝔣.Z → ℂ), ∃ f', IsIntertwiningExpansion M 𝔣 Λ du f D ρ f' := by
  obtain ⟨h1, h2, h3, o, X, hX⟩ := T
  obtain ⟨m, ρ, g, a, e⟩ := exists_laurent_flat_lift_polynomialFamily hS (o.2 _ (flat_inductionInStages hS hf))
  refine ⟨m, fun j z => c * ρ j z, g, h1, h2, fun j => ⟨(Laurent.const c).mul (a j).1, (a j).2⟩, X,
    fun z hz x b => ?_⟩
  have := hX z hz _ _ (hf.1 z) (e z).1 (e z).2 x b
  refine ⟨this.1, this.2.trans ?_⟩
  simp only [lam_sum, Finset.mul_sum, mul_assoc]
variable (M 𝔣) in
def IsIntertwiningExpansionBetween (Λ : 𝔣.Lam) (du du' : Bool) (f : 𝔣.Z → M.G → 𝔣.Fn) (D : 𝔣.Z → ℂ) {m : ℕ}
    (ρ : Fin m → 𝔣.Z → ℂ) (f' : Fin m → 𝔣.Z → M.G → 𝔣.Fn) : Prop :=
  LocalFactorsTheory.Laurent (qv v) D ∧ NonzeroOnDiagonalLines D ∧ (∀ l, LocalFactorsTheory.Laurent (qv v) (ρ l) ∧ FlatSec M 𝔣 du' (f' l)) ∧
  ∃ X : ℝ, ∀ z ∈ LocalZetaIntegrals.half _ du X, ∀ x a,
    Integrable (fun b => Λ z (rt a (f z ((w0 M)⁻¹ * M.nt b * x)))) (volU n v) ∧
    D z * ∫ b, Λ z (rt a (f z ((w0 M)⁻¹ * M.nt b * x))) ∂volU n v =
      ∑ l, ρ l z * Λ z (rt a (f' l z x))
theorem half_mono {σ : Type} {du} {X Y : ℝ} (h : X ≤ Y) {z} (hz : z ∈ LocalZetaIntegrals.half σ du Y) : z ∈ LocalZetaIntegrals.half σ du X :=
  fun i => h.trans_lt (hz i)
theorem inv_main (hS : StStage M 𝔣) (hF : StFlat M 𝔣) {Λ} (hΛ : 𝔣.Jac ψ Λ) {du du' D0 c A D0' c' A' a}
    (T : Tot M 𝔣 Λ du du' D0 c A) (T' : Tot M 𝔣 Λ du' du D0' c' A') (la : Laurent (qv v) a)
    (ha : ∀ z f, IsGenuineInducedSection M 𝔣 (𝔣.l0 du) z f → A' z (A z f) = a z • f) (f D m) (ρ : Fin m → 𝔣.Z → ℂ) (f' D' m')
    (ρ' : Fin m → Fin m' → 𝔣.Z → ℂ) (f'' : Fin m → Fin m' → 𝔣.Z → M.G → 𝔣.Fn) (hf : FlatSec M 𝔣 du f)
    (h : IsIntertwiningExpansionBetween M 𝔣 Λ du du' f D ρ f') (h' : ∀ l, IsIntertwiningExpansionBetween M 𝔣 Λ du' du (f' l) D' (ρ' l) (f'' l))
    (lD : Laurent (qv v) D') (z x g) :
    D0 z * D0' z * ∑ l, ∑ l', ρ l z * ρ' l l' z * Λ z (rt g (f'' l l' z x)) =
      c * c' * a z * D z * D' z * Λ z (rt g (f z x)) := by
  have q := one_lt_residueCard₇ v
  have lau := (hF.2.2.2.2.2.2 Λ hΛ).2
  obtain ⟨h1, -, -, o, X, hX⟩ := T
  obtain ⟨h1', -, -, o', X', hX'⟩ := T'
  obtain ⟨k, σ, s, b, e⟩ := exists_laurent_flat_lift_polynomialFamily hS (o.2 _ (flat_inductionInStages hS hf))
  obtain ⟨d1, d2, d3, Y, hY⟩ := h
  have sA : ∀ x g z, D0 z * ∑ l, ρ l z * Λ z (rt g (f' l z x)) =
      D z * c * Λ z (rt g ((∑ j, σ j z • s j z) x)) := fun x g => by
    simp only [lam_sum]
    refine LocalZetaIntegrals.laurent_eq_of_eqOn_open q (h1.mul (LC.lsum _ fun l _ => (d3 l).1.mul (lau _ _ (d3 l).2 x g)))
      ((d1.mul (.const c)).mul (LC.lsum _ fun l _ => (b l).1.mul (lau _ _ (b l).2 x g)))
      (LocalZetaIntegrals.half_open du (max X Y)) (LocalZetaIntegrals.half_ne _ _) fun z hz => ?_
    have := (hX z (half_mono (le_max_left _ _) hz) _ _ (hf.1 z) (e z).1 (e z).2 x g).2
    rw [lam_sum] at this
    rw [← (hY z (half_mono (le_max_right _ _) hz) x g).2, mul_assoc, ← this]; ring
  choose W hW using fun l => (h' l).2.2.2
  obtain ⟨B, hB⟩ := (Set.finite_range W).bddAbove
  refine LocalZetaIntegrals.laurent_eq_of_eqOn_open q ((h1.mul h1').mul (LC.lsum _ fun l _ => LC.lsum _ fun l' _ =>
    (((d3 l).1.mul ((h' l).2.2.1 l').1).mul (lau _ _ ((h' l).2.2.1 l').2 x g))))
    (((((Laurent.const (c * c')).mul la).mul d1).mul lD).mul (lau _ _ hf x g))
    (LocalZetaIntegrals.half_open du' (max X' B)) (LocalZetaIntegrals.half_ne _ _) (fun z hz => ?_) z
  have hW := fun l => hW l z (half_mono ((hB ⟨l, rfl⟩).trans (le_max_right _ _)) hz) x g
  have := (hX' z (half_mono (le_max_left _ _) hz) _ (a z • f z) (e z).1
    (mem_sectionSpace.1 (Submodule.smul_mem _ _ (mem_sectionSpace.2 (hf.1 z))))
    (by rw [(e z).2, ha _ _ ((flat_inductionInStages hS hf).1 z)]; rfl) x g).2
  have e2 := congrArg (fun φ => ∫ b, φ b ∂volU n v) (funext fun b => sA ((w0 M)⁻¹ * M.nt b * x) g z)
  simp only [integral_const_mul, integral_finsetSum _ fun l _ => (hW l).1.const_mul (ρ l z)] at e2
  have e3 : ∑ l, ∑ l', ρ l z * ρ' l l' z * Λ z (rt g (f'' l l' z x)) = D' z * ∑ l, ρ l z *
      ∫ b, Λ z (rt g (f' l z ((w0 M)⁻¹ * M.nt b * x))) ∂volU n v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_left_comm, (hW l).2, Finset.mul_sum]; simp only [mul_assoc]
  rw [Pi.smul_apply, rightTranslate_smul, map_smul, smul_eq_mul] at this
  rw [e3]
  linear_combination D0' z * D' z * e2 + D z * D' z * c * this
theorem t5Inv : IntertwinerInversionObligation := by
  intro F _ _ n v ψ M hn hc hψ iw i5 B 𝔣 ad se ja ir r1 fa wh
  have mu := stMu B.2.1 ir r1
  have S := B.2.2.2 𝔣
  refine ⟨mu, fun Λ hΛ du => ?_, fun Λ hΛ du => ?_⟩
  · obtain ⟨D, c, A, μ, T, -⟩ := tot S ir r1 fa wh mu hΛ du
    exact ⟨D, fun f hf => exists_isIntertwiningExpansion S T hf⟩
  have q := one_lt_residueCard₇ v
  obtain ⟨D, c, A, μ, T, m1, m2, m3⟩ := tot S ir r1 fa wh mu hΛ du
  obtain ⟨D', c', A', μ', T', m1', m2', m3'⟩ := tot S ir r1 fa wh mu hΛ !du
  rw [Bool.not_not] at T'
  obtain ⟨a, la, ha, h1⟩ := (T.2.2.2.1.comp T'.2.2.2.1).scalar (reg_l0 du) ir
  have na : NonzeroOnDiagonalLines a := by
    by_cases h0 : ∀ z f, IsGenuineInducedSection M 𝔣 (𝔣.l0 du) z f → f = 0
    · rw [h1 h0]; exact fun _ => ⟨0, one_ne_zero⟩
    push Not at h0
    obtain ⟨z₀, f₀, s0, n0⟩ := h0
    intro z
    obtain ⟨s, hs⟩ := LocalZetaIntegrals.nonzeroOnDiagonalLines_mul q m1 m1' m2 m2' z
    obtain ⟨f, hf, nf⟩ := ne_all (reg_l0 du) s0 n0 fun i => z i + s
    exact ⟨s, fun e => nf (m3 _ (left_ne_zero_of_mul hs) f hf (m3' _ (right_ne_zero_of_mul hs) _
      (T.2.2.2.1.1 _ f hf).1 ((ha _ f hf).trans (by rw [e, zero_smul]))))⟩
  refine ⟨fun z => c * c' * a z, fun z => D z * D' z, (Laurent.const _).mul la, T.1.mul T'.1,
    fun z => (na z).imp fun s hs => mul_ne_zero (mul_ne_zero T.2.2.1 T'.2.2.1) hs,
    LocalZetaIntegrals.nonzeroOnDiagonalLines_mul q T.1 T'.1 T.2.1 T'.2.1, ?_⟩
  intro f D₁ m ρ f' D₂ m' ρ' f'' hf h h' z x g
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have := inv_main S (se.2.2 𝔣).1 hΛ T T' la ha f D₁ 0 ρ f' (fun _ => 1) m' ρ' f'' hf h (fun l => l.elim0)
      (.const 1) z x g
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at this ⊢
    linear_combination D₂ z * this
  · cases du <;> exact inv_main S (se.2.2 𝔣).1 hΛ T T' la ha f D₁ m ρ f' D₂ m' ρ' f'' hf h h' (h' ⟨0, hm⟩).1 z x g
end SymplecticTransfer.PolynomialSectionFamilies
end
end
section
open MeasureTheory Metric Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SymplecticTransfer.PolynomialSectionFamilies.K
variable {k : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k]
  [MeasurableSpace k] [BorelSpace k] {μ : Measure k} [μ.IsAddHaarMeasure] {q : ℝ} {ψ : AddChar k Circle}
theorem gl2 (h : LocalFactorsTheory.LF μ q ψ) (z : ℂ) (hz : 0 < z.re) :
    ∫ b, ((max 1 ‖b‖ : ℝ) : ℂ) ^ (-(z + 1)) ∂μ = (1 - (q : ℂ) ^ (-z) / q) / (1 - (q : ℂ) ^ (-z)) := by
  have hq := h.hq
  have h1 := h.val
  have h3 := h.vol
  have q0 := zero_lt_one.trans hq
  have qc : (q : ℂ) ≠ 0 := by exact_mod_cast q0.ne'
  set F : k → ℂ := fun b => ((max 1 ‖b‖ : ℝ) : ℂ) ^ (-(z + 1))
  have cF : Continuous F := Continuous.cpow (by fun_prop) continuous_const fun b =>
      Complex.ofReal_mem_slitPlane.2 (lt_max_of_lt_left one_pos)
  let S : ℕ → Set k := fun n => sphere 0 (q ^ (n + 1))
  have one : ∀ n : ℕ, 1 < q ^ (n + 1) := fun n => one_lt_pow₀ hq n.succ_ne_zero
  set w : ℂ := (q : ℂ) ^ (-(z + 1))
  have FS : ∀ n, ∀ b ∈ S n, F b = w ^ (n + 1) := fun n b hb => by
    simp only [F, mem_sphere_zero_iff_norm.1 hb, max_eq_right (one n).le, w]
    rw [← Complex.cpow_nat_mul, Complex.cpow_def_of_ne_zero qc,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast (pow_pos q0 _).ne'),
      ← Complex.ofReal_log (pow_pos q0 _).le, ← Complex.ofReal_log q0.le, Real.log_pow]
    push_cast; ring_nf
  have iS : ∀ n, IntegrableOn F (S n) μ := fun n =>
    cF.continuousOn.integrableOn_compact (isCompact_sphere _ _)
  have mS : ∀ n, MeasurableSet (S n) := fun n => isClosed_sphere.measurableSet
  have wq : q * ‖w‖ < 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos q0, ← Real.rpow_one_add' q0.le (by simp; linarith)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by simp; linarith)
  have vS : ∀ n, μ.real (S n) = q ^ (n + 1) - q ^ n := fun n => by
    have a := h3 (n + 1 : ℕ)
    have b := h3 (n : ℕ)
    rw [zpow_natCast] at a b
    have e : S n = closedBall 0 (q ^ (n + 1)) \ closedBall 0 (q ^ n) := by
      ext x
      simp only [S, mem_sphere_zero_iff_norm, mem_diff, mem_closedBall_zero_iff, not_le]
      refine ⟨fun e => ⟨e.le, e ▸ pow_lt_pow_right₀ hq n.lt_succ_self⟩, fun ⟨c, d⟩ => c.antisymm ?_⟩
      have := h.step (j := n) (x := x) (by rwa [zpow_natCast])
      exact_mod_cast this
    rw [e, measureReal_diff (closedBall_subset_closedBall (pow_le_pow_right₀ hq.le n.le_succ))
      measurableSet_closedBall measure_closedBall_lt_top.ne, a, b]
  have iU : IntegrableOn F (⋃ n, S n) μ := by
    refine integrableOn_iUnion_of_summable_integral_norm iS (Summable.of_nonneg_of_le
      (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by positivity) wq)))
    have := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := S n) (C := ‖w‖ ^ (n + 1))
      (f := fun b => ‖F b‖) (isCompact_sphere _ _).measure_lt_top fun b hb => by
        rw [norm_norm, FS n b hb, norm_pow]
    have h2 : μ.real (S n) ≤ q ^ (n + 1) := by rw [vS]; have := pow_pos q0 n; linarith
    rw [mul_pow, mul_comm]
    exact (le_abs_self _).trans (this.trans (by gcongr))
  have iB : IntegrableOn F (closedBall 0 1) μ :=
    cF.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have cpl : (closedBall (0 : k) 1)ᶜ = ⋃ n, S n := by
    ext x
    simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_iUnion, S, mem_sphere_zero_iff_norm]
    refine ⟨fun hx => ?_, fun ⟨n, hn⟩ => hn ▸ one n⟩
    obtain ⟨i, hi⟩ := h1 x (norm_pos_iff.1 (zero_lt_one.trans hx))
    have := (one_lt_zpow_iff_right₀ hq).1 (hi ▸ hx)
    exact ⟨(i - 1).toNat, by rw [hi, ← zpow_natCast]; congr 1; omega⟩
  have iF : Integrable F μ := by
    rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : k) 1), cpl]; exact iB.union iU
  have eB : ∫ b in closedBall (0 : k) 1, F b ∂μ = 1 := by
    rw [setIntegral_congr_fun measurableSet_closedBall (g := fun _ => 1) fun b hb => by
      simp [F, max_eq_left (mem_closedBall_zero_iff.1 hb)], setIntegral_const]
    have := h3 0
    rw [zpow_zero] at this; simp [this]
  have hs := hasSum_integral_iUnion mS (fun a b hab => Set.disjoint_left.2 fun x ha hb => hab (by
    have := (mem_sphere_zero_iff_norm.1 ha).symm.trans (mem_sphere_zero_iff_norm.1 hb)
    simpa using pow_right_injective₀ q0 hq.ne' this)) iU
  set X : ℂ := (q : ℂ) ^ (-z)
  have hX : q * w = X := by
    rw [show X = (q : ℂ) ^ (1 + (-(z + 1))) by simp only [X]; congr 1; ring,
      Complex.cpow_add _ _ qc, Complex.cpow_one]
  have nX : ‖X‖ < 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos q0]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by simp; linarith)
  have hs2 : HasSum (fun n => ∫ b in S n, F b ∂μ) ((1 - (q : ℂ)⁻¹) * X * (1 - X)⁻¹) := by
    refine (funext fun m => ?_ : (fun m => ∫ b in S m, F b ∂μ) = _) ▸
      (hasSum_geometric_of_norm_lt_one nX).mul_left ((1 - (q : ℂ)⁻¹) * X)
    rw [setIntegral_congr_fun (mS m) (FS m), setIntegral_const, vS, ← hX, Complex.real_smul]
    push_cast; field_simp; ring
  have X1 : 1 - X ≠ 0 := fun e => by rw [← sub_eq_zero.1 e] at nX; simp at nX
  rw [← integral_add_compl measurableSet_closedBall iF, eB, cpl, hs.unique hs2]
  field_simp; ring
end SymplecticTransfer.PolynomialSectionFamilies.K
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace SymplecticTransfer.PolynomialSectionFamilies.K
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}

section mat
variable {A : Type} [CommRing A] (α β : Fin n)
def SymmetricElementaryMatrix : Matrix (Fin n) (Fin n) A := of fun a b => if (a = α ∧ b = β) ∨ (a = β ∧ b = α) then 1 else 0
def PP : Matrix (Fin n) (Fin n) A := diagonal fun a => if a = α ∨ a = β then 1 else 0
theorem transpose_EE : (SymmetricElementaryMatrix α β : Matrix _ _ A)ᵀ = SymmetricElementaryMatrix α β := by
  ext a b; simp only [SymmetricElementaryMatrix, transpose_apply, of_apply]; congr 1; exact propext (by tauto)
theorem symmetricElementaryMatrix_mul_self : (SymmetricElementaryMatrix α β : Matrix _ _ A) * SymmetricElementaryMatrix α β = PP α β := by
  ext a b
  simp only [SymmetricElementaryMatrix, PP, mul_apply, of_apply, diagonal_apply]
  by_cases h1 : a = α
  · subst h1
    rw [Finset.sum_eq_single β (fun c _ hc => by
      rw [if_neg, zero_mul]; rintro (h | h); exact hc h.2; exact hc (h.2.trans h.1)) (by simp)]
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg h, if_neg (c := (β = a ∧ b = β) ∨ _), mul_zero]
      rintro (h' | h'); exact h (h'.1.symm.trans h'.2.symm); exact h h'.2.symm
  · by_cases h2 : a = β
    · subst h2
      rw [Finset.sum_eq_single α (fun c _ hc => by simp [h1, hc]) (by simp)]
      by_cases h : a = b
      · subst h; simp
      · simp [h, Ne.symm h, Ne.symm h1]
    · simp [h1, h2]
def bE (t : A) : Sym n A := ⟨t • SymmetricElementaryMatrix α β, by
  change (t • SymmetricElementaryMatrix α β)ᵀ = _; rw [transpose_smul, transpose_EE]⟩
def uu (t : A) : Sp n A := wSp n A * nS (bE α β t) * (wSp n A)⁻¹
theorem lowerUnipotent_val₂ (t : A) : (uu α β t).val = fromBlocks 1 0 (-(t • SymmetricElementaryMatrix α β)) 1 := by
  simp [uu, wSp_val, wSp_inv_val, siegelUnipotent_val, fromBlocks_multiply, bE]
theorem lowerUnipotent_add₂ (s t : A) : uu α β (s + t) = uu α β s * uu α β t := by
  have : bE α β (s + t) = bE α β s + bE α β t := Subtype.ext (add_smul _ _ _)
  rw [uu, this, siegelUnipotent_add₂, uu, uu]; group
def aa (τ : Aˣ) : GL (Fin n) A := dg fun a => if a = α ∨ a = β then τ else 1
theorem aa_mul_EE (τ : Aˣ) : (aa α β τ).val * SymmetricElementaryMatrix α β = τ.val • SymmetricElementaryMatrix α β := by
  ext a b
  simp only [aa, diagonalGL_val, diagonal_mul, SymmetricElementaryMatrix, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp_all
theorem aa_mul_one_sub_PP (τ : Aˣ) : (aa α β τ).val * (1 - PP α β) = 1 - PP α β := by
  ext a b
  simp only [aa, diagonalGL_val, diagonal_mul, PP, Matrix.sub_apply, diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp_all
theorem inv_aa_eq_aa_inv (τ : Aˣ) : (aa α β τ)⁻¹ = aa α β τ⁻¹ := by
  rw [aa, ← diagonalGL_inv₃, aa]; congr 1; ext a : 1; simp only [Pi.inv_apply]; split_ifs <;> simp
theorem transpose_aa (τ : Aˣ) : (aa α β τ).valᵀ = (aa α β τ).val := by simp [aa, diagonalGL_val]
theorem iwasawaCompactPart_val (τ : Aˣ) : ((nS (bE α β τ.val) * mS (aa α β τ))⁻¹ * uu α β (-(τ⁻¹).val)).val =
    fromBlocks (1 - PP α β) (-SymmetricElementaryMatrix α β) (SymmetricElementaryMatrix α β) (aa α β τ).val := by
  rw [_root_.mul_inv_rev, ← siegelLevi_inv, ← siegelUnipotent_neg₂, mul_assoc, Submonoid.coe_mul, Submonoid.coe_mul, lowerUnipotent_val₂,
    siegelLevi_val, siegelUnipotent_val, inv_inv, inv_aa_eq_aa_inv, transpose_aa]
  have h1 := aa_mul_EE α β τ
  have h2 := aa_mul_EE α β τ⁻¹
  have h3 := aa_mul_one_sub_PP α β τ⁻¹
  simp only [fromBlocks_multiply, bE, AddSubgroup.coe_neg, smul_neg, smul_zero, neg_smul, neg_neg, Matrix.mul_one, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul,
    Matrix.mul_smul, symmetricElementaryMatrix_mul_self, smul_smul, h1, h2, Units.mul_inv, Units.inv_mul, one_smul, neg_zero]
  rw [← sub_eq_add_neg, h3]
end mat
variable (α β : Fin n)
theorem intM_EE : IsIntegralMatrix₃ v (SymmetricElementaryMatrix α β : Matrix _ _ (Fv F v)) := fun a b => by
  simp only [SymmetricElementaryMatrix, of_apply]; split_ifs <;> simp
theorem fromBlocks_integralMatrix {a b c d : Matrix (Fin n) (Fin n) (Fv F v)} (ha : IsIntegralMatrix₃ v a) (hb : IsIntegralMatrix₃ v b) (hc : IsIntegralMatrix₃ v c)
    (hd : IsIntegralMatrix₃ v d) : IsIntegralMatrix₃ v (fromBlocks a b c d) := by
  rintro (i | i) (j | j)
  exacts [ha i j, hb i j, hc i j, hd i j]
theorem iwasawaCompactPart_mem_maximalCompact (τ : (Fv F v)ˣ) (h : ‖τ.val‖ ≤ 1) :
    (nS (bE α β τ.val) * mS (aa α β τ))⁻¹ * uu α β (-(τ⁻¹).val) ∈ Kv n v := by
  rw [mem_integralSp_iff, iwasawaCompactPart_val]
  refine fromBlocks_integralMatrix (fun a b => ?_) (intM_EE α β).neg (intM_EE α β) fun a b => ?_
  · simp only [PP, Matrix.sub_apply, diagonal_apply, Matrix.one_apply]; split_ifs <;> simp
  · simp only [aa, diagonalGL_val, diagonal_apply]; split_ifs <;> simp [h]
theorem neg_uu_apply_inr_inl (t : Fv F v) : -(uu α β t).val (.inr α) (.inl β) = t := by simp [lowerUnipotent_val₂, SymmetricElementaryMatrix]
theorem uu_mem_Kv_iff_norm_le_one {t : Fv F v} : uu α β t ∈ Kv n v ↔ ‖t‖ ≤ 1 := by
  rw [mem_integralSp_iff]
  refine ⟨fun h => by rw [← neg_uu_apply_inr_inl α β t, norm_neg]; exact h _ _, fun h => ?_⟩
  rw [lowerUnipotent_val₂]
  refine fromBlocks_integralMatrix IsIntegralMatrix₃.one (fun _ _ => by simp) (IsIntegralMatrix₃.neg fun a b => ?_) IsIntegralMatrix₃.one
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_one₀ h (norm_nonneg _) (intM_EE α β a b)
theorem isEmbedding_uu : IsEmbedding (uu α β : Fv F v → _) := by
  refine Function.LeftInverse.isEmbedding (f := fun g : Sp n (Fv F v) => -g.val (.inr α) (.inl β))
    (neg_uu_apply_inr_inl α β) (continuous_symplectic_entry _ _).neg ?_
  refine (continuous_const.mul (continuous_siegelUnipotent.comp ?_)).mul continuous_const
  exact Continuous.subtype_mk (continuous_id.smul continuous_const) _
theorem mem_S {lam lam' : Fin n → ℤ} (H : ∀ a b, (wtL lam' b < wtL lam' a ∧ wtL lam a < wtL lam b) ↔
    (a = .inr α ∧ b = .inl β) ∨ (a = .inr β ∧ b = .inl α)) (g : Sp n (Fv F v)) :
    g ∈ localUnipotentRadicalSp v lam' ⊓ localUnipotentRadicalSp v (-lam) ↔ ∃ t, uu α β t = g := by
  have ng : ∀ a, wtL (-lam) a = -wtL lam a := by rintro (a | a) <;> simp [wtL]
  rw [Subgroup.mem_inf, mem_uSp, mem_uSp]
  constructor
  · rintro ⟨h1, h2⟩
    have h : ∀ a b, ¬((a = .inr α ∧ b = .inl β) ∨ (a = .inr β ∧ b = .inl α)) →
        g.val a b = (1 : Matrix _ _ (Fv F v)) a b := fun a b h => by
      rw [← H, not_and_or, not_lt, not_lt] at h
      rcases h with h | h
      exacts [h1 a b h, h2 a b (by rw [ng, ng]; omega)]
    have e : g.val = fromBlocks 1 0 g.val.toBlocks₂₁ 1 := by
      refine Matrix.ext ?_
      rintro (a | a) (b | b)
      · simpa [Matrix.one_apply] using h (.inl a) (.inl b) (by simp)
      · simpa using h (.inl a) (.inr b) (by simp)
      · rfl
      · simpa [Matrix.one_apply] using h (.inr a) (.inr b) (by simp)
    have s := SymplecticGroup.mem_iff.1 g.2
    rw [e] at s
    simp [Matrix.J, fromBlocks_transpose, fromBlocks_multiply] at s
    have s' : g.val (.inr β) (.inl α) = g.val (.inr α) (.inl β) := by
      have := congrFun (congrFun s β) α
      simp [toBlocks₂₁] at this
      linear_combination -this
    refine ⟨-g.val (.inr α) (.inl β), Subtype.ext ?_⟩
    rw [lowerUnipotent_val₂, e]
    congr 1
    refine Matrix.ext fun a b => ?_
    simp only [SymmetricElementaryMatrix, neg_smul, neg_neg, Matrix.smul_apply, of_apply, smul_eq_mul, toBlocks₂₁]
    split_ifs with c
    · rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [s']
    · simpa using (h (.inr a) (.inl b) (by simpa using c)).symm
  · rintro ⟨t, rfl⟩
    have h : ∀ a b, ¬(wtL lam' b < wtL lam' a ∧ wtL lam a < wtL lam b) →
        (uu α β t).val a b = (1 : Matrix _ _ (Fv F v)) a b := by
      rw [lowerUnipotent_val₂]
      rintro (a | a) (b | b) h
      · simp [Matrix.one_apply]
      · simp
      · rw [H] at h; simp at h; simp [SymmetricElementaryMatrix]; tauto
      · simp [Matrix.one_apply]
    exact ⟨fun a b c => h a b fun d => by omega, fun a b c => h a b fun d => by rw [ng, ng] at c; omega⟩
theorem int_S {lam lam' : Fin n → ℤ} (H : ∀ a b, (wtL lam' b < wtL lam' a ∧ wtL lam a < wtL lam b) ↔
    (a = .inr α ∧ b = .inl β) ∨ (a = .inr β ∧ b = .inl α)) (φ : Sp n (Fv F v) → ℂ) :
    ∫ u : (localUnipotentRadicalSp v lam' ⊓ localUnipotentRadicalSp v (-lam) : Subgroup _), φ u.1 ∂normalizedHaar _ {u | u.1 ∈ Kv n v} =
      ∫ t, φ (uu α β t) ∂localFieldHaar v := by
  have : LocallyCompactSpace (localUnipotentRadicalSp v lam' ⊓ localUnipotentRadicalSp v (-lam) : Subgroup _) :=
    ((uSp_closed lam').inter (uSp_closed (-lam))).locallyCompactSpace
  exact (IntertwiningOperatorMajorants.transport (localFieldHaar v) (isEmbedding_uu α β) (lowerUnipotent_add₂ α β) (mem_S α β H) (Kv n v)
    (by simp only [uu_mem_Kv_iff_norm_le_one]; exact localVolume_unitBall) φ).2
theorem nS_bE_mem_uSp {lam : Fin n → ℤ} (h : 0 < lam α + lam β) (t : Fv F v) : nS (bE α β t) ∈ localUnipotentRadicalSp v lam := by
  rw [mem_uSp, siegelUnipotent_val]
  rintro (a | a) (b | b) c
  · simp [Matrix.one_apply]
  · simp only [wtL, Sum.elim_inl, Sum.elim_inr] at c
    simp only [fromBlocks_apply₁₂, bE, SymmetricElementaryMatrix, Matrix.smul_apply, of_apply]
    rw [if_neg]; · simp
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega
  · simp
  · simp [Matrix.one_apply]
end SymplecticTransfer.PolynomialSectionFamilies.K
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace SymplecticTransfer.PolynomialSectionFamilies.K
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle}
theorem lf (hc : Continuous ψ) (h : OddUnram v ψ) : LocalFactorsTheory.LF (localFieldHaar v) (qv v) ψ :=
  ⟨one_lt_residueCard₇ v, fun b => exists_norm_zpow, fun j => by
      have : Metric.closedBall (0 : Fv F v) (qv v ^ j) = {x | ‖x‖ ≤ qv v ^ j} := by ext; simp
      rw [this, Measure.real, localVolume_ball, ENNReal.toReal_ofReal (zpow_pos (residueCard_pos₃ v) _).le],
    h.1, hc, h.2.1, by
      obtain ⟨b, h1, h2⟩ := h.2.2
      exact ⟨b, h1.antisymm ((one_lt_norm_iff b).1 (not_le.1 fun h' => h2 (h.2.1 b h'))), h2⟩⟩
variable (ψ) in
def GG (α β : Fin n) (t : Fv F v) : ℂ :=
  ∫ x in {x | ‖x‖ ≤ 1}, (ψ ((x ᵥ* (bE α β t).1) ⬝ᵥ x / 2) : ℂ) ∂integralVectorHaar n v
theorem quad (α β : Fin n) (t : Fv F v) (x : Fin n → Fv F v) : (x ᵥ* (bE α β t).1) ⬝ᵥ x / 2 =
    if α = β then t * x α ^ 2 / 2 else t * x α * x β := by
  have e : (SymmetricElementaryMatrix α β : Matrix _ _ (Fv F v)) = if α = β then single α α 1 else single α β 1 + single β α 1 := by
    refine Matrix.ext fun a b => ?_
    split_ifs with h
    · subst h; simp [SymmetricElementaryMatrix, single, eq_comm]
    · simp only [SymmetricElementaryMatrix, single, of_apply, Matrix.add_apply, eq_comm (a := a), eq_comm (a := b)]
      split_ifs <;> simp_all
  have s : ∀ a b : Fin n, (x ᵥ* single a b (1 : Fv F v)) ⬝ᵥ x = x a * x b := fun a b => by
    rw [← dotProduct_mulVec, single_mulVec, one_mul]; exact dotProduct_single _ _ _
  simp only [bE, vecMul_smul, smul_dotProduct, e]
  split_ifs
  · rw [s, smul_eq_mul]; ring
  · rw [vecMul_add, add_dotProduct, s, s]; simp; ring
theorem gaussIntegral_diag (α : Fin n) (t : Fv F v) : GG ψ α α t = LocalFactorsTheory.gg (localFieldHaar v) ψ t := by
  have : GG ψ α α t = ∫ x : Fin n → Fv F v, ∏ a, (Metric.closedBall (0 : Fv F v) 1).indicator
      (fun y => if a = α then (ψ (t * y ^ 2 / 2) : ℂ) else 1) (x a) ∂Measure.pi fun _ => localFieldHaar v := by
    rw [GG, ← integral_indicator (meas_ball _), vectorVolume_eq_pi]
    congr 1; ext x
    simp only [quad, if_true]
    by_cases h : ‖x‖ ≤ 1
    · rw [Set.indicator_of_mem (by exact h), Finset.prod_congr rfl fun a _ => Set.indicator_of_mem
        (mem_closedBall_zero_iff.2 ((norm_le_pi_norm x a).trans h)) _]
      rw [Finset.prod_eq_single α (fun b _ hb => if_neg hb) (by simp), if_pos rfl]
    · rw [Set.indicator_of_notMem (by exact h)]
      obtain ⟨a, ha⟩ := not_forall.1 (mt (pi_norm_le_iff_of_nonneg zero_le_one).2 h)
      refine (Finset.prod_eq_zero (Finset.mem_univ a) ?_).symm
      exact Set.indicator_of_notMem (mt mem_closedBall_zero_iff.1 ha) _
  rw [this, integral_fintype_prod_eq_prod, Finset.prod_eq_single α _ (by simp)]
  · simp only [if_true, integral_indicator measurableSet_closedBall, LocalFactorsTheory.gg]
  · intro b _ hb
    have : Metric.closedBall (0 : Fv F v) 1 = {x | ‖x‖ ≤ 1} := by ext; simp
    simp only [if_neg hb]
    rw [integral_indicator measurableSet_closedBall, this, setIntegral_const, Measure.real, localVolume_unitBall]; simp
theorem gaussIntegral_offDiag_nonneg (hc : Continuous ψ) (h : OddUnram v ψ) {α β : Fin n} (hab : α ≠ β) (t : Fv F v) :
    ∃ r : ℝ, 0 ≤ r ∧ GG ψ α β t = r := by
  let B : Set (Fin n → Fv F v) := {x | ‖x‖ ≤ 1}
  let φ : (Fin n → Fv F v) → ℂ := fun x => ψ (t * x α * x β)
  have e0 : GG ψ α β t = ∫ x in B, φ x ∂integralVectorHaar n v := by simp only [GG, quad, if_neg hab, B, φ]
  have e1 : ∀ y ∈ Metric.closedBall (0 : Fv F v) 1,
      ∫ x in B, φ x * ψ (t * x α * y) ∂integralVectorHaar n v = GG ψ α β t := fun y hy => by
    rw [e0, ← integral_indicator (meas_ball _), ← integral_indicator (meas_ball _),
      ← integral_add_right_eq_self (B.indicator φ) (Pi.single β y)]
    congr 1; ext x
    have hy' : ‖(Pi.single β y : Fin n → Fv F v)‖ ≤ 1 := by
      rw [Pi.norm_single]; exact mem_closedBall_zero_iff.1 hy
    have hb : ∀ x z : Fin n → Fv F v, ‖x‖ ≤ 1 → ‖z‖ ≤ 1 → ‖x + z‖ ≤ 1 := fun x z a b =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
        norm_add_le_of_le_local ((norm_le_pi_norm x i).trans a) ((norm_le_pi_norm z i).trans b)
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (s := B) (hb _ _ hx hy')]
      simp only [φ, Pi.add_apply, Pi.single_eq_of_ne hab, Pi.single_eq_same, add_zero, mul_add,
        AddChar.map_add_eq_mul, Circle.coe_mul]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem]
      intro h'
      have := hb _ (-Pi.single β y) h' (by rw [norm_neg]; exact hy')
      rw [add_neg_cancel_right] at this
      exact hx this
  have L := lf hc h
  have v1 := L.vol 0
  rw [zpow_zero] at v1
  have cφ : Continuous fun p : Fv F v × (Fin n → Fv F v) => φ p.2 * (ψ (t * p.2 α * p.1) : ℂ) :=
    (continuous_subtype_val.comp (hc.comp (by fun_prop))).mul
      (continuous_subtype_val.comp (hc.comp (by fun_prop)))
  have e2 : GG ψ α β t = ∫ x in B, (if ‖t * x α‖ ≤ 1 then (1 : ℝ) else 0 : ℝ) ∂integralVectorHaar n v := by
    rw [← integral_complex_ofReal]
    trans ∫ y in Metric.closedBall (0 : Fv F v) 1, (∫ x in B, φ x * ψ (t * x α * y) ∂integralVectorHaar n v) ∂localFieldHaar v
    · rw [setIntegral_congr_fun measurableSet_closedBall e1, setIntegral_const, v1, one_smul]
    rw [integral_integral_swap]
    · refine setIntegral_congr_fun (meas_ball _) fun x hx => ?_
      have := L.orth (t * x α) 0
      simp only [zpow_zero, neg_zero] at this
      simp only [integral_const_mul, this]
      split_ifs with c
      · have : ψ (t * x α * x β) = 1 := h.2.1 _ (by
          rw [norm_mul]; exact mul_le_one₀ c (norm_nonneg _) ((norm_le_pi_norm x β).trans hx))
        simp [φ, this]
      · simp
    · rw [Measure.prod_restrict]
      exact cφ.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod (vec_ball_compact 1))
  exact ⟨_, integral_nonneg fun x => by dsimp only; split_ifs <;> simp, e2⟩
theorem siegelCharacter_canonicalLift_lowerUnipotent (M : Mp n v ψ) (h : OddUnram v ψ) (α β : Fin n) (t : Fv F v) :
    e M (can M (uu α β t)) = starRingEnd ℂ (GG ψ α β t) := by
  obtain ⟨hK, h0, -, hs⟩ := M.good h
  let w : M.K' := ⟨wSp n _, hK ▸ weylElement_mem_integralSp⟩
  have iw : ∀ Φ : SchwartzBruhatSpace n v, (M.ω M.wt Φ).1 0 = ∫ x, Φ.1 x ∂integralVectorHaar n v := fun Φ => by simp [M.ω_w, h0]
  have io : ∀ g : (Fin n → Fv F v) → ℂ, ∫ x, g x * (LA.oS n v).1 x ∂integralVectorHaar n v =
      ∫ x in {x | ‖x‖ ≤ 1}, g x ∂integralVectorHaar n v := fun g => by
    rw [← integral_indicator (meas_ball _)]
    congr 1; ext x
    simp only [LA.oS_val_eq_oneO, integralVectorIndicator, Set.indicator, Set.mem_ofPred_eq]; split_ifs <;> simp
  have ew : M.wt = M.s w := eq_of_e M (by rw [M.proj_weylLift, M.projSection]) (by rw [e_fix M (hs _ _ LA.oS_val_eq_oneO)]; simp) (by
    rw [e_fix M (hs _ _ LA.oS_val_eq_oneO), e, LA.θ, iw]
    have := io fun _ => 1
    simp only [one_mul] at this
    rw [this, setIntegral_const, Measure.real, vectorVolume_unitBall]; simp)
  have ec : can M (uu α β t) = M.wt * M.nt (bE α β t) * M.wt⁻¹ := by
    rw [← can_eq M (can_conj M M.wt (isCanonicalLift_unipotentLift M _))]; simp [uu, M.proj_weylLift, M.proj_unipotentLift]
  have : M.ω M.wt⁻¹ (LA.oS n v) = LA.oS n v := by rw [ew, ← map_inv]; exact hs _ _ LA.oS_val_eq_oneO
  rw [ec, e, LA.θ, LA.ω_mul, LA.ω_mul, this, iw]
  simp only [M.ω_n, io, GG]
end SymplecticTransfer.PolynomialSectionFamilies.K
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace SymplecticTransfer.PolynomialSectionFamilies.K
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {𝔣 : Fam n v} {i j : Fin 𝔣.β.r} {l l' : 𝔣.Ch}
theorem adj_H (hu : Function.Injective 𝔣.β.blk) (hA : 𝔣.Adj i j l l') (hp : 0 < l i + l j) {α β}
    (ha : 𝔣.β.blk α = i) (hb : 𝔣.β.blk β = j) (a b) :
    (wtL (𝔣.up l') b < wtL (𝔣.up l') a ∧ wtL (𝔣.up l) a < wtL (𝔣.up l) b) ↔
    (a = .inr α ∧ b = .inl β) ∨ (a = .inr β ∧ b = .inl α) := by
  obtain ⟨r, r', h1, h2, h3⟩ := hA
  have h2 := h2.1 hp
  rcases a with a | a <;> rcases b with b | b <;> simp only [wtL, Fam.up, Sum.elim_inl, Sum.elim_inr,
    reduceCtorEq, false_and, and_false, or_self, iff_false, Sum.inr.injEq, Sum.inl.injEq]
  · have := h1 (𝔣.β.blk a) (𝔣.β.blk b); omega
  · by_cases c : s(𝔣.β.blk a, 𝔣.β.blk b) = s(i, j)
    · rcases Sym2.eq_iff.1 c with ⟨c, d⟩ | ⟨c, d⟩ <;> rw [c, d] <;> omega
    · have := h3 _ _ c; omega
  · constructor
    · intro h
      by_cases c : s(𝔣.β.blk a, 𝔣.β.blk b) = s(i, j)
      · rcases Sym2.eq_iff.1 c with ⟨c, d⟩ | ⟨c, d⟩
        · exact .inl ⟨hu (c.trans ha.symm), hu (d.trans hb.symm)⟩
        · exact .inr ⟨hu (c.trans hb.symm), hu (d.trans ha.symm)⟩
      · have := h3 _ _ c; omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rw [ha, hb] <;> omega
  · have := h1 (𝔣.β.blk b) (𝔣.β.blk a); omega
theorem sg3 (x : ℤ) : (0 < x ∧ x.sign = 1) ∨ (x = 0 ∧ x.sign = 0) ∨ (x < 0 ∧ x.sign = -1) := by
  rcases lt_trichotomy x 0 with h | h | h
  · exact .inr (.inr ⟨h, Int.sign_eq_neg_one_of_neg h⟩)
  · exact .inr (.inl ⟨h, by simp [h]⟩)
  · exact .inl ⟨h, Int.sign_eq_one_of_pos h⟩
@[reducible] def uB (hu : Function.Injective 𝔣.β.blk) (k) : Unique (𝔣.β.B k) :=
  ⟨⟨⟨(𝔣.β.surj k).choose, (𝔣.β.surj k).choose_spec⟩⟩, fun a =>
    Subtype.ext (hu (a.2.trans (𝔣.β.surj k).choose_spec.symm))⟩
theorem rho_eq (hu : Function.Injective 𝔣.β.blk) (l : 𝔣.Ch) (k) : 𝔣.rhoL l k =
    ((∑ c, ((l k - l c).sign + (l k + l c).sign) + (l k).sign : ℤ) : ℂ) / 2 := by
  have := uB hu k
  rw [Fam.rhoL, Fintype.card_unique, Finset.sum_filter]
  congr 2
  simp only [Fam.up]
  rw [Fintype.sum_bijective 𝔣.β.blk ⟨hu, 𝔣.β.surj⟩ _
    (fun c => if c ≠ k then (l k - l c).sign + (l k + l c).sign else 0) fun _ => rfl,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    Finset.sum_congr rfl fun c hc => if_pos (Finset.ne_of_mem_erase hc)]
  have := sg3 (l k); have := sg3 (l k + l k)
  simp only [ne_eq, not_true_eq_false, if_false, sub_self, Int.sign_zero]
  push_cast; omega
theorem leviRho_eq_one_of_adjacent_self (hu : Function.Injective 𝔣.β.blk) (hA : 𝔣.Adj i i l l') (hp : 0 < l i + l i) :
    𝔣.rhoL l i = 1 := by
  obtain ⟨r, r', h1, h2, h3⟩ := hA
  have h2 := h2.1 hp
  rw [rho_eq hu, Finset.sum_eq_single i (fun c _ hc => ?_) (by simp), sub_self, Int.sign_eq_one_of_pos hp,
    Int.sign_eq_one_of_pos (show 0 < l i by omega)]
  · norm_num
  · have := h1 c i; have := h3 i c (by simp [hc]); have := r i c; have := this.2 hc.symm
    have := sg3 (l i - l c); have := sg3 (l i + l c)
    omega
theorem leviRho_add_eq_one_of_adjacent (hu : Function.Injective 𝔣.β.blk) (hA : 𝔣.Adj i j l l') (hp : 0 < l i + l j) (hij : i ≠ j) :
    𝔣.rhoL l i + 𝔣.rhoL l j = 1 := by
  obtain ⟨r, r', h1, h2, h3⟩ := hA
  have h2 := h2.1 hp
  rw [rho_eq hu, rho_eq hu, ← add_div, ← Int.cast_add, add_add_add_comm, ← Finset.sum_add_distrib,
    ← Finset.sum_subset (Finset.subset_univ {i, j}) fun c _ hc => ?_, Finset.sum_pair hij]
  · have := h3 i i (by simp [hij]); have := h3 j j (by simp [hij.symm])
    have := (r i i).1; have := (r j j).1; have := (r i j).2 hij
    have := sg3 (l i); have := sg3 (l j); have := sg3 (l i + l i); have := sg3 (l j + l j)
    have := sg3 (l i - l j); have := sg3 (l j - l i)
    have e : (l i - l i).sign + (l i + l i).sign + ((l j - l i).sign + (l j + l i).sign) +
      ((l i - l j).sign + (l i + l j).sign + ((l j - l j).sign + (l j + l j).sign)) +
      ((l i).sign + (l j).sign) = 2 := by
      rw [sub_self, sub_self, add_comm (l j) (l i), Int.sign_eq_one_of_pos hp, Int.sign_zero]; omega
    rw [e]; norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    have := h1 c i; have := h1 c j
    have := h3 i c (by simp [hc.1, hc.2, hij]); have := h3 j c (by simp [hc.1, hc.2, hij.symm])
    have := (r i c).1; have := (r j c).1; have := (r i c).2 (Ne.symm hc.1); have := (r j c).2 (Ne.symm hc.2)
    have a : (l i - l c).sign + (l j + l c).sign = 0 := by
      have := sg3 (l i - l c); have := sg3 (l j + l c); omega
    have b : (l j - l c).sign + (l i + l c).sign = 0 := by
      have := sg3 (l j - l c); have := sg3 (l i + l c); omega
    omega
theorem q_cpow (m : ℤ) (σ : ℂ) : ((qv v ^ m : ℝ) : ℂ) ^ σ = ((qv v : ℂ) ^ σ) ^ m := by
  have q0 := residueCard_pos₃ v
  have qc : (qv v : ℂ) ≠ 0 := by exact_mod_cast q0.ne'
  rw [← Complex.cpow_int_mul, Complex.cpow_def_of_ne_zero qc,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast (zpow_pos q0 _).ne'),
    ← Complex.ofReal_log (zpow_pos q0 _).le, ← Complex.ofReal_log q0.le, Real.log_zpow]
  push_cast; ring_nf
theorem sat_pow (hu : 𝔣.Unr) {χ} (hχ : 𝔣.IsSat χ) {k} {σ : ℂ} (h : (qv v : ℂ) ^ (-σ) = χ k)
    (g : GL (𝔣.β.B k) (Fv F v)) : (𝔣.δ k).π g = ((‖g.val.det‖ : ℝ) : ℂ) ^ σ • 1 := by
  have := uB hu.1 k
  have h0 : χ k ≠ 0 := by rw [← h, Ne, Complex.cpow_eq_zero_iff]; exact fun c => residueCard_ne_zero₄ v (by exact_mod_cast c.1)
  let g₀ : GL (𝔣.β.B k) (Fv F v) := ⟨diagonal fun _ => (unif v).val, diagonal fun _ => ((unif v)⁻¹).val,
    by simp, by simp⟩
  have d₀ : GeneralLinearGroup.det g₀ = unif v := Units.ext (by simp [g₀])
  obtain ⟨m, u, hu1, e⟩ := exists_unif_zpow (GeneralLinearGroup.det g)
  have d : ((g₀ ^ m)⁻¹ * g).val.det = u.val := by
    rw [← GeneralLinearGroup.val_det_apply, map_mul, map_inv, map_zpow, d₀, e, inv_mul_cancel_left]
  have hk : (g₀ ^ m)⁻¹ * g ∈ IntegralGLSubgroup v _ := mem_integralGL_iff_norm_det.2 ⟨fun a b => by
    rw [Subsingleton.elim a default, Subsingleton.elim b default, ← det_unique ((g₀ ^ m)⁻¹ * g).val, d, hu1], by rw [d, hu1]⟩
  have e1 : (𝔣.δ k).π.toHomUnits g₀ =
      Units.map (algebraMap ℂ (Module.End ℂ (𝔣.δ k).V)).toMonoidHom (Units.mk0 _ h0) :=
    Units.ext (by
      rw [MonoidHom.coe_toHomUnits, hχ k g₀ (by rw [← GeneralLinearGroup.val_det_apply, d₀])]
      simp [Algebra.algebraMap_eq_smul_one])
  have e2 : (𝔣.δ k).π (g₀ ^ m) = χ k ^ m • 1 := by
    rw [← MonoidHom.coe_toHomUnits, map_zpow, e1, ← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val]
    simp [Algebra.algebraMap_eq_smul_one]
  rw [← mul_inv_cancel_left (g₀ ^ m) g, map_mul, hu.2 k _ hk, e2, mul_one, mul_inv_cancel_left,
    ← GeneralLinearGroup.val_det_apply, e, Units.val_mul, norm_mul, hu1, mul_one, norm_unif_zpow, q_cpow,
    ← h, Complex.cpow_neg, _root_.inv_zpow']
theorem map_sc (c : Fin 𝔣.β.r → ℂ) (y : 𝔣.Y) :
    PiTensorProduct.map (fun k => c k • (1 : Module.End ℂ (𝔣.δ k).V)) y = (∏ k, c k) • y := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    rw [map_smul, PiTensorProduct.map_tprod, smul_comm]
    simp only [LinearMap.smul_apply, Module.End.one_apply]
    rw [MultilinearMap.map_smul_univ, smul_comm]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]
end SymplecticTransfer.PolynomialSectionFamilies.K
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace SymplecticTransfer.PolynomialSectionFamilies.K
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {𝔣 : Fam n v} {i j : Fin 𝔣.β.r} {l l' : 𝔣.Ch} {ψ : AddChar (Fv F v) Circle} {M : Mp n v ψ}
theorem pt_small (hL : StLift M) (h : OddUnram v ψ) {X : Type} {f : M.G → X} (hs : ∀ x k, f (x * M.s k) = f x)
    {lam} {u} (hu : u ∈ localUnipotentRadicalSp v lam) (hK : u ∈ Kv n v) : f (can M u) = f 1 := by
  let k : M.K' := ⟨u, (M.good h).1 ▸ hK⟩
  have : can M u = M.s k := by
    rw [← can_eq M (can_s M h k (u_nil hu)), M.projSection]
  rw [this, ← one_mul (M.s k), hs]
theorem pt_big (hL : StLift M) (hg : 𝔣.Good ψ) {χ} (hχ : 𝔣.IsSat χ) (hp : 0 < l i + l j) {α β}
    (ha : 𝔣.β.blk α = i) (hb : 𝔣.β.blk β = j) {z σ : 𝔣.Z} (hσ : ∀ k, (qv v : ℂ) ^ (-σ k) = χ k) {f}
    (hf : IsGenuineInducedSection M 𝔣 l z f) (hs : ∀ x k, f (x * M.s k) = f x) (τ : (Fv F v)ˣ) (hτ : ‖τ.val‖ ≤ 1)
    {x} (hx : M.pr x = uu α β (-(τ⁻¹).val)) :
    ((‖(aa α β τ).val.det‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) • f x =
      (e M x * ∏ k ∈ {i, j}, ((‖τ.val‖ : ℝ) : ℂ) ^ (z k + σ k + 𝔣.rhoL l k)) • f 1 ∧
    ‖e M x‖ = ‖(aa α β τ).val.det‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨hK, -, -, ho⟩ := M.good hg.1
  set p := aa α β τ
  have off : ∀ a b, a ≠ b → p.val a b = 0 := fun a b h => by simp [p, aa, diagonalGL_val, h]
  obtain ⟨b, hb'⟩ := 𝔣.β.exists_hasLeviComponent (p := p) fun a b h => off a b fun c => by simp [c] at h
  have db : ∀ k, (b k).val.det = if k ∈ ({i, j} : Finset _) then τ.val else 1 := fun k => by
    have := uB hg.2.1 k
    rw [det_unique, ← hb'.2 k]
    have e := (default : 𝔣.β.B k).2
    generalize (default : 𝔣.β.B k).1 = a at e
    subst e ha hb
    simp only [p, aa, diagonalGL_val, diagonal_apply_eq, Finset.mem_insert, Finset.mem_singleton, hg.2.1.eq_iff]
    split_ifs <;> rfl
  let k : M.K' := ⟨_, hK ▸ iwasawaCompactPart_mem_maximalCompact α β τ hτ⟩
  let x0 := M.nt (bE α β τ.val) * (M.mt p * M.s k)
  have px : M.pr x = M.pr x0 := by simp [hx, x0, M.proj_unipotentLift, M.proj_auxMap_eq, M.projSection, k, p, mul_assoc]
  have e0 : e M x0 = M.γψ p.val.det * ((‖p.val.det‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
    rw [e_mul M (by rw [M.proj_unipotentLift]; simpa using siegelLevi_mul_unipotent_mem_siegelParabolic 1 _), e_mul M (by rw [M.proj_auxMap_eq]; exact siegelLevi_mem_siegelParabolic _),
      siegelCharacter_unipotentLift, siegelCharacter_leviLift, e_fix M (ho _ _ LA.oS_val_eq_oneO), one_mul, mul_one]
  have f0 : f x0 = (M.γψ p.val.det * ∏ k ∈ {i, j}, ((‖τ.val‖ : ℝ) : ℂ) ^ (z k + σ k + 𝔣.rhoL l k)) • f 1 := by
    have h1 := hf.2.2.1 _ (nS_bE_mem_uSp α β (lam := 𝔣.up l) (by simpa [Fam.up, ha, hb] using hp) τ.val) (M.mt p * M.s k)
    rw [IntertwiningOperatorMajorants.canonicalLift_siegelUnipotent hL] at h1
    rw [h1, hf.2.1 b p _ hb' fun a c h => off a c fun e => h (e ▸ rfl), ← one_mul (M.s k), hs,
      funext fun k => sat_pow hg.2 hχ (hσ k) (b k), map_sc, smul_smul, mul_assoc, ← Finset.prod_mul_distrib,
      ← Finset.prod_subset (Finset.subset_univ {i, j}) fun c _ hc => by simp [db, hc]]
    congr 2
    refine Finset.prod_congr rfl fun c hc => ?_
    rw [db, if_pos hc, ← Complex.cpow_add _ _ (by simp), add_right_comm]
  have n0 : ‖e M x0‖ = ‖p.val.det‖ ^ (1 / 2 : ℝ) := by
    rw [e0, norm_mul, M.γψ_norm _ (LA.det_ne _), one_mul, ← LA.half_cast, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rcases M.eq_or_eq_central_mul_of_proj_eq px with rfl | rfl
  · exact ⟨by rw [f0, e0, smul_smul]; congr 1; ring, n0⟩
  · exact ⟨by rw [hf.1, f0, siegelCharacter_central_mul, e0, smul_neg, smul_smul, ← neg_smul]; congr 1; ring, by rw [siegelCharacter_central_mul, norm_neg, n0]⟩
theorem det_diagonalScaling (α β : Fin n) (τ : (Fv F v)ˣ) : (aa α β τ).val.det = ∏ a ∈ {α, β}, τ.val := by
  rw [aa, det_diagonalGL₂, ← Finset.prod_subset (Finset.subset_univ {α, β}) fun c _ hc => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc; simp [hc]]
  exact Finset.prod_congr rfl fun c hc => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc; simp [hc]
theorem unit_of {t : Fv F v} (h : 1 < ‖t‖) : ∃ τ : (Fv F v)ˣ, ‖τ.val‖ ≤ 1 ∧ t = -(τ⁻¹).val ∧
    ∀ s : ℂ, ((‖τ.val‖ : ℝ) : ℂ) ^ s = ((max 1 ‖t‖ : ℝ) : ℂ) ^ (-s) := by
  have h0 : t ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans h)
  refine ⟨(Units.mk0 (-t) (neg_ne_zero.2 h0))⁻¹, by simpa using inv_le_one_of_one_le₀ h.le, by simp, fun s => ?_⟩
  rw [max_eq_right h.le, Units.val_inv_eq_inv_val, Units.val_mk0, norm_inv, norm_neg, Complex.ofReal_inv,
    Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg (norm_nonneg _)]; exact Real.pi_pos.ne),
    Complex.cpow_neg]
end SymplecticTransfer.PolynomialSectionFamilies.K
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.PolynomialSectionFamilies
open AdelicSymplecticBasics G1 K
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v}
theorem rankOne_intertwining_spherical (hc : Continuous ψ) (hL : StLift M) (hg : 𝔣.Good ψ) {χ} (hχ : 𝔣.IsSat χ)
    (h1 : ∀ i, ‖χ i‖ = 1) {i j l l'} (hA : 𝔣.Adj i j l l') (hp : 0 < l i + l j) {z : 𝔣.Z}
    (hi : 1 < (z i).re) (hj : 1 < (z j).re) {f} (hf : IsGenuineInducedSection M 𝔣 l z f) (hs : ∀ x k, f (x * M.s k) = f x) (y) :
    ∫ u : 𝔣.S l l', 𝔣.cof y (f (can M u.1 * 1)) ∂normalizedHaar _ {u | u.1 ∈ Kv n v} =
      (1 - χ i * (qv v : ℂ) ^ (-z i) * (χ j * (qv v : ℂ) ^ (-z j)) / (qv v : ℂ)) /
        (1 - χ i * (qv v : ℂ) ^ (-z i) * (χ j * (qv v : ℂ) ^ (-z j))) * 𝔣.cof y (f 1) := by
  have q1 := one_lt_residueCard₇ v
  have qc : (qv v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (residueCard_ne_zero₄ v)
  have lq : Complex.log (qv v) ≠ 0 := by
    rw [← Complex.ofReal_log (residueCard_pos₃ v).le]; exact_mod_cast (Real.log_pos q1).ne'
  let σ : 𝔣.Z := fun k => -(Complex.log (χ k) / Complex.log (qv v))
  have hσ : ∀ k, (qv v : ℂ) ^ (-σ k) = χ k := fun k => by
    rw [neg_neg, Complex.cpow_def_of_ne_zero qc, mul_div_cancel₀ _ lq,
      Complex.exp_log (norm_pos_iff.1 (h1 k ▸ one_pos))]
  have rσ : ∀ k, (σ k).re = 0 := fun k => by
    have := h1 k
    rw [← hσ, Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v), ← Real.rpow_zero (qv v)] at this
    simpa using (Real.rpow_right_inj (residueCard_pos₃ v) q1.ne').1 this
  have hy : χ i * (qv v : ℂ) ^ (-z i) * (χ j * (qv v : ℂ) ^ (-z j)) =
      (qv v : ℂ) ^ (-(z i + σ i + (z j + σ j))) := by
    rw [← hσ, ← hσ, ← Complex.cpow_add _ _ qc, ← Complex.cpow_add _ _ qc, ← Complex.cpow_add _ _ qc]
    congr 1; ring
  obtain ⟨α, ha⟩ := 𝔣.β.surj i
  obtain ⟨β, hb⟩ := 𝔣.β.surj j
  have H := adj_H hg.2.1 hA hp ha hb
  have mu : ∀ t : Fv F v, uu α β t ∈ localUnipotentRadicalSp v (𝔣.up l') := fun t => ((mem_S α β H _).2 ⟨t, rfl⟩).1
  have L := lf hc hg.1
  have small : ∀ t : Fv F v, ‖t‖ ≤ 1 → f (can M (uu α β t)) = f 1 := fun t h =>
    pt_small hL hg.1 hs (mu t) ((uu_mem_Kv_iff_norm_le_one α β).2 h)
  have big := fun (τ : (Fv F v)ˣ) h => pt_big hL hg hχ hp ha hb hσ hf hs τ h (can_spec M (u_nil (mu _))).1
  rw [hy]
  simp only [mul_one]
  refine (int_S α β H fun u => 𝔣.cof y (f (can M u))).trans ?_
  by_cases hij : i = j
  · subst hij
    obtain rfl : α = β := hg.2.1 (ha.trans hb.symm)
    have mp := LocalFactorsTheory.mp2 (Fv F v) (localFieldHaar v) (qv v) ψ q1 L.val
      (fun j => ⟨_, by rw [norm_unif_zpow v (-j), neg_neg]⟩) L.vol L.two hc L.triv L.ntriv
    have pt : ∀ t, 𝔣.cof y (f (can M (uu α α t))) = starRingEnd ℂ (LocalFactorsTheory.gg (localFieldHaar v) ψ t) *
        ((max 1 ‖t‖ : ℝ) : ℂ) ^ (-(z i + σ i + 1 / 2)) * 𝔣.cof y (f 1) := fun t => by
      rcases le_or_gt ‖t‖ 1 with h | h
      · rw [small t h, show LocalFactorsTheory.gg (localFieldHaar v) ψ t = 1 from mp.1 t h, max_eq_left h]; simp
      · obtain ⟨τ, h1, rfl, h2⟩ := unit_of h
        have b := congrArg (𝔣.cof y) (big τ h1).1
        have t0 : ((‖τ.val‖ : ℝ) : ℂ) ≠ 0 := by simp
        rw [map_smul, map_smul, siegelCharacter_canonicalLift_lowerUnipotent M hg.1, gaussIntegral_diag, det_diagonalScaling, Finset.pair_eq_singleton, Finset.pair_eq_singleton,
          Finset.prod_singleton, Finset.prod_singleton, leviRho_eq_one_of_adjacent_self hg.2.1 hA hp,
          show z i + σ i + 1 = 1 / 2 + (z i + σ i + 1 / 2) by ring, Complex.cpow_add _ _ t0] at b
        rw [← h2]
        refine mul_left_cancel₀ (a := ((‖τ.val‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ)) (by simp) ?_
        simp only [smul_eq_mul] at b
        rw [b]; ring
    simp only [pt]
    rw [integral_mul_const]
    congr 1
    refine (mp.2.2.2 (z i + σ i) (by simp [rσ]; linarith)).2.trans ?_
    rw [inv_div_inv, show -(1 + 2 * (z i + σ i)) = -(z i + σ i + (z i + σ i)) - 1 by ring,
      Complex.cpow_sub _ _ qc, Complex.cpow_one, two_mul]
  · have hab : α ≠ β := fun c => hij (by rw [← ha, ← hb, c])
    have pt : ∀ t, 𝔣.cof y (f (can M (uu α β t))) =
        ((max 1 ‖t‖ : ℝ) : ℂ) ^ (-(z i + σ i + (z j + σ j) + 1)) * 𝔣.cof y (f 1) := fun t => by
      rcases le_or_gt ‖t‖ 1 with h | h
      · rw [small t h, max_eq_left h]; simp
      · obtain ⟨τ, h1, rfl, h2⟩ := unit_of h
        obtain ⟨b, b'⟩ := big τ h1
        have b := congrArg (𝔣.cof y) b
        have t0 : ((‖τ.val‖ : ℝ) : ℂ) ≠ 0 := by simp
        obtain ⟨r, hr, e⟩ := gaussIntegral_offDiag_nonneg hc hg.1 hab (-(τ⁻¹).val)
        rw [siegelCharacter_canonicalLift_lowerUnipotent M hg.1, e, Complex.conj_ofReal] at b b'
        rw [Complex.norm_real, Real.norm_of_nonneg hr] at b'
        rw [b', LA.half_cast, map_smul, map_smul, Finset.prod_pair hij, ← Complex.cpow_add _ _ t0,
          add_add_add_comm, leviRho_add_eq_one_of_adjacent hg.2.1 hA hp hij, smul_eq_mul, smul_eq_mul, mul_assoc] at b
        rw [← h2]
        exact mul_left_cancel₀ (hp_ne _ _) b
    simp only [pt]
    rw [integral_mul_const, gl2 L _ (by simp [rσ]; linarith)]
end SymplecticTransfer.PolynomialSectionFamilies
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.PolynomialSectionFamilies
open AdelicSymplecticBasics LocalFactorsTheory
def C2 {ι : Type} [Fintype ι] [LinearOrder ι] (g : ι → ι → ℂ) : ℂ := ∏ p : {p : ι × ι // p.1 ≤ p.2}, g p.1.1 p.1.2
theorem C2_sym {ι : Type} [Fintype ι] [LinearOrder ι] (g : ι → ι → ℂ) (h : ∀ a b, g a b = g b a) :
    C2 g = ∏ s : Sym2 ι, Sym2.lift ⟨g, h⟩ s :=
  (Fintype.prod_equiv Sym2.sortEquiv.symm _ _ fun p => by simp [Sym2.sortEquiv])
theorem C2_equiv {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ] (e : ι ≃ κ)
    (g : κ → κ → ℂ) (h : ∀ a b, g a b = g b a) : C2 (fun a b => g (e a) (e b)) = C2 g := by
  rw [C2_sym g h, C2_sym _ fun a b => h _ _]
  refine Fintype.prod_bijective (Sym2.map e) ⟨Sym2.map.injective e.injective, fun s => ⟨s.map e.symm, ?_⟩⟩ _ _ ?_
  · simp [Sym2.map_map]
  · rintro ⟨a, b⟩; rfl
theorem C2_eq {n : ℕ} (g : Fin n → Fin n → ℂ) : C2 g = (∏ i, ∏ j ∈ Finset.Ioi i, g i j) * ∏ i, g i i := by
  rw [C2, ← Finset.prod_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2) (by simp)
    fun p => g p.1 p.2, Finset.prod_filter, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter, mul_comm, ← Finset.prod_insert (f := fun j => g i j) Finset.notMem_Ioi_self,
    Finset.Ioi_insert]
  congr 1; ext; simp
theorem cancel_line {D I R : ℂ → ℂ} (hD : Differentiable ℂ D) (h0 : ∃ s, D s ≠ 0) (hI : ContinuousAt I 0)
    (hR : ContinuousAt R 0) (e : ∀ᶠ s in 𝓝 0, D s * I s = D s * R s) : I 0 = R 0 := by
  have a := hD.differentiableOn.analyticOnNhd isOpen_univ
  rcases (a 0 trivial).eventually_eq_zero_or_eventually_ne_zero with h | h
  · obtain ⟨s, hs⟩ := h0
    exact (hs (a.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial h trivial)).elim
  · refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] 0) (hI.tendsto.mono_left nhdsWithin_le_nhds)
      (hR.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [h, e.filter_mono nhdsWithin_le_nhds] with s a b using mul_left_cancel₀ a b
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v} {l l' l'' : 𝔣.Ch}
variable (v) in
def gf (Y : ℂ) : ℂ := (1 - Y / (qv v : ℂ)) / (1 - Y)
def PairFactorProduct (χ z : 𝔣.Z) : ℂ := C2 fun i j => gf v (χ i * (qv v : ℂ) ^ (-z i) * (χ j * (qv v : ℂ) ^ (-z j)))
theorem w0_s (h : OddUnram v ψ) : ∃ k, w0 M = M.s k := by
  obtain ⟨h1, h2, h3, h4⟩ := M.good h
  refine ⟨⟨IntertwiningOperatorMajorants.π0 n v, h1 ▸ IntertwiningOperatorMajorants.π0_K⟩, G1.eq_of_e M (by rw [M.projSection, metaplectic_pr_w0_eq]; rfl) ?_ ?_⟩
  · rw [G1.e_fix M (h4 _ _ LA.oS_val_eq_oneO)]; exact one_ne_zero
  have d := norm_det_K (Jn_mem_integralGL (n := n) (v := v))
  rw [G1.e_fix M (h4 _ _ LA.oS_val_eq_oneO), w0, G1.e_mul M (M.proj_auxMap_eq _ ▸ G1.siegelLevi_mem_siegelParabolic _), G1.siegelCharacter_leviLift, h3 _ d, d]
  have : ∫ x, integralVectorIndicator n v x ∂integralVectorHaar n v = 1 := by
    have : integralVectorIndicator n v = Set.indicator {x | ‖x‖ ≤ 1} fun _ => 1 := funext fun x => by simp [integralVectorIndicator, Set.indicator]
    rw [this, integral_indicator_const _ (meas_ball _), Measure.real, vectorVolume_unitBall]; simp
  simp [G1.e, LA.θ, M.ω_w, h2, LA.oS_val_eq_oneO, this]
theorem sph_ext (h : OddUnram v ψ) (hl : 𝔣.Reg l) {z f g} (hf : IsGenuineInducedSection M 𝔣 l z f) (hg : IsGenuineInducedSection M 𝔣 l z g)
    (sf : ∀ x k, f (x * M.s k) = f x) (sg : ∀ x k, g (x * M.s k) = g x) (e : f 1 = g 1) : f = g :=
  G4.gluedSection_ext hl hf hg fun x hx => by
    rcases M.eq_or_eq_central_mul_of_proj_eq (M.projSection ⟨_, (M.good h).1 ▸ hx⟩).symm with c | c
    · rw [c, ← one_mul (M.s _), sf, sg, e]
    · rw [c, hf.1, hg.1, ← one_mul (M.s _), sf, sg, e]
theorem gindikinKarpelevich_flatSection (hc : Continuous ψ) (hL : StLift M) (hS : StStage M 𝔣) (hR : StRank1 M 𝔣) (hF : StFact M 𝔣)
    (hW : WhittakerIntertwiningConvergence M 𝔣) (hg : 𝔣.Good ψ) {χ} (hχ : 𝔣.IsSat χ) (h1 : ∀ i, ‖χ i‖ = 1) {Λ} (hΛ : 𝔣.Jac ψ Λ)
    {f f' : 𝔣.Z → M.G → 𝔣.Fn} (hf : ∀ z, IsInducedSection M 𝔣 false z (f z)) (hf' : ∀ z, IsInducedSection M 𝔣 true z (f' z))
    (s : ∀ z x k, f z (x * M.s k) = f z x) (s' : ∀ z x k, f' z (x * M.s k) = f' z x) (e1 : ∀ z, f z 1 = f' z 1) :
    ∃ D X, Laurent (qv v) D ∧ NonzeroOnDiagonalLines D ∧ ∀ z ∈ LocalZetaIntegrals.half _ false X, ∀ x a,
      Integrable (fun b => Λ z (rt a (f z ((w0 M)⁻¹ * M.nt b * x)))) (volU n v) ∧
      D z * ∫ b, Λ z (rt a (f z ((w0 M)⁻¹ * M.nt b * x))) ∂volU n v = D z * (PairFactorProduct χ z * Λ z (rt a (f' z x))) := by
  obtain ⟨N, l, e, D, A, h0, hN, adj, r, X, hX⟩ := gal hR hF false
  obtain ⟨c, c1, d1, d2, -, o, Y, hY⟩ := tot_of hS hW hΛ h0 hN r fun z hz => (hX z hz).2
  obtain rfl := c1 rfl
  refine ⟨_, max 1 (max X Y), d1, d2, fun z hz x a => ?_⟩
  have z1 : ∀ i, 1 < (z i).re := fun i => by simpa using half_mono (le_max_left _ _) hz i
  have hX := (hX z (half_mono ((le_max_left _ _).trans (le_max_right _ _)) hz)).1
  have g0 := ((hS.2 false).1 z).1 _ (hf z)
  have g1 := ((hS.2 true).1 z).1 _ (hf' z)
  have oo := cmp_op fun k hk => Op.of (r k hk)
  let c : ℕ → ℂ := fun k => if h : k < N then gf v (χ (e ⟨k, h⟩).1.1 * (qv v : ℂ) ^ (-z (e ⟨k, h⟩).1.1) *
    (χ (e ⟨k, h⟩).1.2 * (qv v : ℂ) ^ (-z (e ⟨k, h⟩).1.2))) else 1
  have sp : ∀ k ≤ N, ∀ x κ, cmp A k z (toG M 𝔣 false (f z)) (x * M.s κ) = cmp A k z (toG M 𝔣 false (f z)) x :=
    fun k hk x κ => by
      have := ((oo k hk).1 z _ (h0 ▸ g0)).2 (M.s κ)
      rw [show rt (M.s κ) (toG M 𝔣 false (f z)) = toG M 𝔣 false (f z) from funext fun y => congrFun (s z y κ) 1] at this
      exact (congrFun this x).symm
  have ind : ∀ k ≤ N, cmp A k z (toG M 𝔣 false (f z)) 1 = (∏ j ∈ Finset.range k, D j z * c j) • f z 1 1 := by
    intro k
    induction k with
    | zero => intro _; simp [cmp, toG]
    | succ k ih =>
      intro hk
      have gs := ((oo k (by omega)).1 z _ (h0 ▸ g0)).1
      refine sub_eq_zero.1 (G1.cof_sep 𝔣 _ fun y => ?_)
      have := (hX k hk _ gs 1 y).2
      rw [rankOne_intertwining_spherical hc hL hg hχ h1 (adj ⟨k, hk⟩).1 (by simpa [sg] using (adj ⟨k, hk⟩).2) (z1 _) (z1 _) gs
        (sp k (by omega)), ih (by omega)] at this
      rw [map_sub, sub_eq_zero]
      refine this.symm.trans ?_
      simp only [map_smul, smul_eq_mul, Finset.prod_range_succ, c, dif_pos (show k < N from hk), gf]
      ring
  have cz : ∏ j ∈ Finset.range N, c j = PairFactorProduct χ z := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Fintype.prod_equiv e _ _ fun k => dif_pos k.2
  obtain ⟨k0, hk0⟩ := w0_s (M := M) hg.1
  have := hY z (half_mono ((le_max_right _ _).trans (le_max_right _ _)) hz) (f z)
    (((∏ j ∈ Finset.range N, D j z) * PairFactorProduct χ z) • f' z) (hf z)
    (mem_sectionSpace.1 (Submodule.smul_mem _ _ (mem_sectionSpace.2 (hf' z)))) (sph_ext hg.1 (reg_l0 true)
      (mem_GSp.1 (Submodule.smul_mem _ _ (mem_GSp.2 g1))) (o.1 z _ g0).1
      (fun x k => by simp [toG, ← mul_assoc, s']) (sp N le_rfl) (by
        rw [ind N le_rfl, Finset.prod_mul_distrib, cz, e1]
        simp only [toG, hk0, Pi.smul_apply]
        rw [← s' z 1 k0]; simp)) x a
  refine ⟨this.1, this.2.trans ?_⟩
  rw [Pi.smul_apply, rightTranslate_smul, map_smul, smul_eq_mul]; ring
theorem flat_line (iw : IwasawaDecompositionMeasure n v) (hF : StFlat M 𝔣) {Λ} (hΛ : 𝔣.Jac ψ Λ) {f} (hf : FlatSec M 𝔣 false f) (x a) :
    ∃ h : ℝ, 0 < h ∧ ∀ z (s : ℂ), Λ (fun i => z i + s) (rt a (f (fun i => z i + s) x)) =
      (h : ℂ) ^ s * Λ z (rt a (f z x)) := by
  obtain ⟨p, b, x', hx, rfl⟩ := LA.metaplectic_iwasawa_decomposition iw.2.1 M x
  refine ⟨_, LA.norm_det_pos₂ (a * p), fun z s => ?_⟩
  have m : (‖(a * p).val.det‖ : ℂ) ^ s • rt a (f z (M.mt p * M.nt b * x')) ∈ 𝔣.InducedFamilySpace z :=
    Submodule.smul_mem _ _ (𝔣.isRightInvariantSpace_inducedFamilySpace z _ _ ((hf.1 z).1 _))
  rw [← smul_eq_mul _ (Λ z _), ← map_smul, ← hΛ.2.2 z s _ m]
  congr 1; funext g
  simp only [(hf.1 _).2.2.1, tw, rt, Pi.smul_apply, Bool.false_eq_true, if_false, smul_smul]
  have := (hF.2.1 _ (hf.2 x' hx)).1 z s (g * a * p)
  rw [this, smul_smul, mul_assoc g, LA.cpow_det_mul]
  congr 1; ring
end SymplecticTransfer.PolynomialSectionFamilies
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.PolynomialSectionFamilies
open AdelicSymplecticBasics LocalFactorsTheory
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v} {l l' l'' : 𝔣.Ch}
theorem ny {χ : 𝔣.Z} (h1 : ∀ i, ‖χ i‖ = 1) (z : 𝔣.Z) (i) : ‖χ i * (qv v : ℂ) ^ (-z i)‖ = qv v ^ (-(z i).re) := by
  simp [h1, Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v)]
theorem one_sub_ne {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : 1 - a * b ≠ 0 := fun h => by
  have := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ha hb.le
  rw [← norm_mul, ← sub_eq_zero.1 h] at this
  simp at this
theorem gindikinKarpelevich_without_denominator (iw : IwasawaDecompositionMeasure n v) (hF : StFlat M 𝔣) {Λ} (hΛ : 𝔣.Jac ψ Λ) {f f'} (hf : FlatSec M 𝔣 false f)
    (hf' : FlatSec M 𝔣 true f') {χ : 𝔣.Z} (h1 : ∀ i, ‖χ i‖ = 1) {D X} (d1 : Laurent (qv v) D) (d2 : NonzeroOnDiagonalLines D)
    (H : ∀ z ∈ LocalZetaIntegrals.half _ false X, ∀ x a,
      Integrable (fun b => Λ z (rt a (f z ((w0 M)⁻¹ * M.nt b * x)))) (volU n v) ∧
      D z * ∫ b, Λ z (rt a (f z ((w0 M)⁻¹ * M.nt b * x))) ∂volU n v = D z * (PairFactorProduct χ z * Λ z (rt a (f' z x))))
    {z} (hz : z ∈ LocalZetaIntegrals.half _ false (max X 0 + 1)) (x a) :
    ∫ b, Λ z (rt a (f z ((w0 M)⁻¹ * M.nt b * x))) ∂volU n v = PairFactorProduct χ z * Λ z (rt a (f' z x)) := by
  have q := one_lt_residueCard₇ v
  have lau := (hF.2.2.2.2.2.2 Λ hΛ).2
  have m : ∀ s : ℂ, -1 ≤ s.re → (fun i => z i + s) ∈ LocalZetaIntegrals.half _ false X := fun s hs i => by
    have h := hz i
    have := le_max_left X 0
    simp at h ⊢; linarith
  have b : ∀ᶠ s : ℂ in 𝓝 0, -1 ≤ s.re ∧ s.re ≤ 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with s hs
    exact abs_le.1 ((Complex.abs_re_le_norm s).trans (by simpa using hs))
  choose h h0 hh using fun b => flat_line iw hF hΛ hf ((w0 M)⁻¹ * M.nt b * x) a
  have := cancel_line (I := fun s => ∫ b, Λ (fun i => z i + s) (rt a (f (fun i => z i + s)
      ((w0 M)⁻¹ * M.nt b * x))) ∂volU n v)
    (R := fun s => PairFactorProduct χ (fun i => z i + s) * Λ (fun i => z i + s) (rt a (f' (fun i => z i + s) x)))
    (LocalZetaIntegrals.ldiff q d1 z) (d2 z) ?_ ?_ (b.mono fun s hs => (H _ (m s hs.1) x a).2)
  · simpa using this
  · refine continuousAt_of_dominated (b.mono fun s hs => (H _ (m s hs.1) x a).1.1) (b.mono fun s hs =>
      .of_forall fun u => ?_) ((H _ (m 1 (by simp)) x a).1.norm.add (H _ (m (-1) (by simp)) x a).1.norm)
      (.of_forall fun u => (LocalZetaIntegrals.ldiff q (lau _ _ hf _ a) z).continuous.continuousAt)
    simp only [hh, Pi.add_apply, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (h0 u), ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have p := fun t => Real.rpow_pos_of_pos (h0 u) t
    rcases le_total 1 (h u) with c | c
    · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le c (by simpa using hs.2)) (p _).le
    · exact le_add_of_nonneg_of_le (p _).le (Real.rpow_le_rpow_of_exponent_ge (h0 u) c (by simpa using hs.1))
  · refine ContinuousAt.mul ?_ (LocalZetaIntegrals.ldiff q (lau _ _ hf' x a) z).continuous.continuousAt
    have c : ∀ i, Continuous fun s : ℂ => χ i * (qv v : ℂ) ^ (-(z i + s)) := fun i => continuous_const.mul
      (Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.2 (residueCard_ne_zero₄ v))))
    have l : ∀ i, ‖χ i * (qv v : ℂ) ^ (-(z i + 0))‖ < 1 := fun i => by
      have h := hz i
      have := le_max_right X 0
      rw [add_zero, ny h1]
      exact Real.rpow_lt_one_of_one_lt_of_neg q (by simp at h; linarith)
    refine tendsto_finsetProd _ fun p _ => ContinuousAt.div ?_ ?_ (one_sub_ne (l _) (l _))
    · exact (continuous_const.sub (((c _).mul (c _)).div_const _)).continuousAt
    · exact (continuous_const.sub ((c _).mul (c _))).continuousAt
theorem cs_uniq {y} {W W' : GL (Fin n) (Fv F v) → ℂ} (h : IsCasselmanShalika ψ y W) (h' : IsCasselmanShalika ψ y W') : W = W' :=
  funext fun g => by
    obtain ⟨u, μ, k, hk, hu, rfl⟩ := iwasawa_GL g
    rw [h u μ k hk hu, h' u μ k hk hu]
theorem schur_perm (π : Equiv.Perm (Fin n)) (μ) (y : Fin n → ℂ) : schur μ (y ∘ π) = schur μ y := by
  have : ∀ k, hc (y ∘ π) k = hc y k := fun k => by
    simp only [hc, ← MvPolynomial.eval_rename, MvPolynomial.rename_hsymm]
  simp only [schur, this]
  rw [← Equiv.prod_comp π y]; rfl
theorem whittakerSection_eq_smul_spherical (hS : StSph M) (hF : StFlat M 𝔣) (h : OddUnram v ψ) {Λ} (hΛ : 𝔣.Jac ψ Λ) {du z g}
    (hg : IsInducedSection M 𝔣 du z g) (s : ∀ x k, g (x * M.s k) = g x) {W f} (hW : IsNormalizedSphericalGL W) (hf : IsSph M W f) {κ : ℂ}
    (e : ∀ a, Λ z (rt (signedDualTwist du a) (g 1)) = κ * W a) : wh M 𝔣 Λ du z g = κ • f :=
  ((hS h).1 0 (κ • W) fun k hk => by rw [rightTranslate_smul, hW.2 k hk]).unique
    ⟨((hF.2.2.2.2.2.2 Λ hΛ).1 du z g hg).1, funext e, fun x k => funext fun a => by simp only [wh, s]⟩
    ⟨hf.1.smul κ, by simp [hf.2.1], fun x k => by simp [hf.2.2]⟩
theorem gindikinKarpelevich_spherical_section (hc : Continuous ψ) (iw : IwasawaDecompositionMeasure n v) (B : MetaplecticBasicProperties M) (ad : InAdm 𝔣) (se : SecAll M) (hd : InSchurDual n)
    (ja : InJac 𝔣 ψ) (cs : CasselmanShalikaGL 𝔣 ψ) (hR : StRank1 M 𝔣) (hF : StFact M 𝔣) (hW : WhittakerIntertwiningConvergence M 𝔣) (hg : 𝔣.Good ψ) :
    ∃ X : ℝ, ∀ y : Fin n → ℂ, (∀ a, y a ≠ 0 ∧ ‖y a‖ < qv v ^ (-X)) → ∀ W f f', IsCasselmanShalika ψ y W → IsSph M W f →
      IsSph M (dualWhittaker₂ W) f' → ∀ x a, ∫ b, f ((w0 M)⁻¹ * M.nt b * x) (dSign n _ * starGL a) ∂volU n v =
        C2 (fun i j => gf v (y i * y j)) * f' x a := by
  obtain ⟨⟨χ, hχ, h1⟩, ξ, x1, x2, x3, -, x4⟩ := (se.2.1 hg.1).2 𝔣 hg.2 ad
  obtain ⟨Λ, hΛ⟩ := ja
  obtain ⟨g, g1, g2⟩ := x4 false
  obtain ⟨g', g1', g2'⟩ := x4 true
  have fl := (se.2.2 𝔣).1
  have q := one_lt_residueCard₇ v
  obtain ⟨D, X, d1, d2, H⟩ := gindikinKarpelevich_flatSection hc B.2.1 (B.2.2.2 𝔣) hR hF hW hg hχ h1 hΛ g1.1 g1'.1
    (fun z => (g2 z).2) (fun z => (g2' z).2) fun z => (g2 z).1.trans (g2' z).1.symm
  obtain ⟨c, e, c0, hc⟩ := (cs hg χ hχ Λ hΛ ξ x1 x2 x3).1
  refine ⟨max X 0 + 1, fun y hy W f f' hW hf hf' x a => ?_⟩
  let π := Tuple.sort fun a => ‖y a‖
  let β := Equiv.ofBijective _ ⟨hg.2.1, 𝔣.β.surj⟩
  have χ0 : ∀ i, χ i ≠ 0 := fun i => norm_pos_iff.1 (by simp [h1])
  choose z hz using fun i => q_surj q (div_ne_zero (χ0 i) (hy (π (β.symm i))).1)
  have ez : ∀ i, χ i * (qv v : ℂ) ^ (-z i) = y (π (β.symm i)) := fun i => by
    rw [Complex.cpow_neg, hz]; field_simp [χ0 i]
  have ey : 𝔣.y χ z = y ∘ π := funext fun a => (ez _).trans (congrArg (fun t => y (π t)) (β.symm_apply_apply a))
  have zh : z ∈ LocalZetaIntegrals.half _ false (max X 0 + 1) := fun i => by
    have := (hy (π (β.symm i))).2
    rw [← ez, ny h1, Real.rpow_lt_rpow_left_iff q] at this
    simpa using this
  obtain ⟨W', w1, w2⟩ := hc z
  obtain rfl : W = W' := cs_uniq (fun u μ k hk hu => by rw [ey, schur_perm]; exact hW u μ k hk hu) w1
  generalize hκ : c * _ * _ = κ at w2
  have κ0 : κ ≠ 0 := by
    rw [← hκ]
    refine mul_ne_zero (mul_ne_zero c0 (Finset.prod_ne_zero_iff.2 fun i _ => q_ne q _))
      (Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj h => ?_)
    have m : ‖y (π i)‖ ≤ ‖y (π j)‖ := Tuple.monotone_sort (fun a => ‖y a‖) (Finset.mem_Ioi.1 hj).le
    have := congrArg norm (sub_eq_zero.1 h)
    have p := norm_pos_iff.2 (hy (π j)).1
    simp only [ey, Function.comp, norm_one, norm_div, Complex.norm_real, Real.norm_of_nonneg (residueCard_pos₃ v).le] at this
    field_simp at this
    nlinarith
  have sd := (LC.stCSd 𝔣 hg.1 hd).1
  have s1 := sd _ _ (fun i => (hy i).1) hW
  have e1 := whittakerSection_eq_smul_spherical se.2.1 fl hg.1 hΛ (g1.1 z) (g2 z).2 s1.1 hf fun a => by rw [(g2 z).1]; exact w2 a
  have e2 := whittakerSection_eq_smul_spherical se.2.1 fl hg.1 hΛ (g1'.1 z) (g2' z).2 (sd _ _ (fun i => inv_ne_zero (hy i).1) s1.2).1 hf'
    fun a => by rw [(g2' z).1]; exact w2 _
  have := gindikinKarpelevich_without_denominator iw fl hΛ g1 g1' h1 d1 d2 H zh x (dSign n _ * starGL a)
  have f1 : ∀ x a, Λ z (rt a (g z x)) = κ * f x a := fun x a => congrFun (congrFun e1 x) a
  have f2 : Λ z (rt (dSign n _ * starGL a) (g' z x)) = κ * f' x a := congrFun (congrFun e2 x) a
  simp only [f1, f2, integral_const_mul, PairFactorProduct, ez] at this
  rw [← C2_equiv (β.symm.trans π) _ fun a b => by rw [mul_comm]]
  exact mul_left_cancel₀ κ0 (this.trans (mul_left_comm _ _ _))
theorem dual_dual {W : GL (Fin n) (Fv F v) → ℂ} {y} (h : IsCasselmanShalika ψ y W) : dualWhittaker₂ (dualWhittaker₂ W) = W := funext fun g => by
  obtain ⟨u, μ, k, hk, hu, rfl⟩ := iwasawa_GL g
  have : dSign n (Fv F v) * starGL (dSign n _) = dg fun _ => (-1) ^ (n + 1) := by
    rw [dSign, starGL_diagonalGL, ← diagonalGL_mul₂]; congr 1; funext i
    have := i.2
    rw [Pi.mul_apply, mul_inv_eq_iff_eq_mul, ← pow_add, Fin.val_rev,
      show n + 1 + (n - (i + 1) + 1) = i + 1 + 2 * (n - i) by omega, pow_add _ _ (2 * _), pow_mul]; simp
  have c : ∀ g : GL (Fin n) (Fv F v), (dg fun _ => (-1) ^ (n + 1)) * g = g * dg fun _ => (-1) ^ (n + 1) :=
    fun g => Units.ext (by ext i j; simp [diagonalGL_val, mul_comm])
  simp only [dualWhittaker₂, starGL_mul (dSign n _), starGL_starGL]
  rw [← mul_assoc, this, c, mul_assoc _ k, h u μ k hk hu, h u μ _ (mul_mem hk ?_) hu]
  rw [← this]; exact mul_mem dSign_mem_integralGLSubgroup (starGL_mem_integralGLSubgroup.2 dSign_mem_integralGLSubgroup)
theorem gindikinKarpelevichOfRankOne_holds : GindikinKarpelevichOfRankOne := by
  intro F _ _ n v ψ M hn hc hψ iw i5 B 𝔣 ad se _ hd ja cs r1 fa wh hg χ hχ du
  obtain ⟨X, hX⟩ := gindikinKarpelevich_spherical_section hc iw B ad se hd ja cs r1 fa wh hg
  obtain ⟨χ', h1, h2⟩ := ((se.2.1 hg.1).2 𝔣 hg.2 ad).1
  obtain rfl := LC.sat_unique hχ h1
  refine ⟨max X 1, fun z hz W f f' a1 a2 a3 x a => ?_⟩
  intro y s hs
  have q1 := one_lt_residueCard₇ v
  have q0 : (qv v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (residueCard_ne_zero₄ v)
  have ny : ∀ i, y i ≠ 0 ∧ ‖y i‖ < qv v ^ (-max X 1) := fun i => by
    have := hz (𝔣.β.blk i)
    have e : ‖y i‖ = qv v ^ (-((if du then -1 else 1) * (z (𝔣.β.blk i)).re)) := by
      cases du <;>
        simp [y, Fam.y, h2, Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v), Real.rpow_neg (residueCard_pos₃ v).le]
    exact ⟨norm_pos_iff.1 (e ▸ Real.rpow_pos_of_pos (residueCard_pos₃ v) _),
      e ▸ Real.rpow_lt_rpow_of_exponent_lt q1 (by linarith)⟩
  have H := hX y (fun i => ⟨(ny i).1, (ny i).2.trans_le
    (Real.rpow_le_rpow_of_exponent_le q1.le (neg_le_neg (le_max_left _ _)))⟩) (if du then dualWhittaker₂ W else W) f f'
    (by cases du
        · exact a1
        · exact ((LC.stCSd 𝔣 hg.1 hd).1 _ _ (fun i h => (ny i).1 (by simp [y, h])) a1).2) a2
    (by cases du
        · exact a3
        · simpa [dual_dual a1] using a3) x a
  have mp := (mp2 (Fv F v) (localFieldHaar v) (qv v) ψ q1 (fun b => exists_norm_zpow)
    (fun j => ⟨_, by rw [norm_unif_zpow v (-j), neg_neg]⟩) (fun j => by
      have : Metric.closedBall (0 : Fv F v) (qv v ^ j) = {x | ‖x‖ ≤ qv v ^ j} := by ext; simp
      rw [this, Measure.real, localVolume_ball, ENNReal.toReal_ofReal (zpow_pos (residueCard_pos₃ v) _).le])
    hg.1.1 hc hg.1.2.1 (by
      obtain ⟨b, h1, h2⟩ := hg.1.2.2
      exact ⟨b, h1.antisymm ((one_lt_norm_iff b).1 (not_le.1 fun h => h2 (hg.1.2.1 b h))), h2⟩)).2.2.2
  have e : ∀ i, ((1 : ℂ) - (qv v : ℂ) ^ (-(2 * s i)))⁻¹ / (1 - (qv v : ℂ) ^ (-(1 + 2 * s i)))⁻¹ =
      gf v (y i * y i) := fun i => by
    rw [show -(1 + 2 * s i) = -s i + -s i - 1 by ring, show -(2 * s i) = -s i + -s i by ring,
      Complex.cpow_sub _ _ q0, Complex.cpow_add _ _ q0, hs, Complex.cpow_one, inv_div_inv, gf]
  have r : ∀ i, 1 / 2 < (s i).re := fun i => by
    have h := (ny i).2
    have := le_max_right X 1
    rw [← hs, Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v), Real.rpow_lt_rpow_left_iff q1] at h
    simp only [Complex.neg_re] at h; linarith
  simp only [fun i => (mp _ (r i)).2, e]
  rw [H, C2_eq]; rfl
end SymplecticTransfer.PolynomialSectionFamilies
end
end
