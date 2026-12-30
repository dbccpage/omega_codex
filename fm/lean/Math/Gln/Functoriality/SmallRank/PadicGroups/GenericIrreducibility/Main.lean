import Gln.Functoriality.SmallRank.PadicGroups.GenericIrreducibility.AdmissibleUnitary
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.GeometricLemmaOnCover
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.SphericalFunctionalEquation
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GenericIrreducibility
open AdelicSymplecticBasics G1 G4
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {M : Mp n v ψ} {𝔣 : Fam n v} {l : 𝔣.Ch} {lam : Fin n → ℤ}
theorem exists_bruhat_representatives (h : LeviBruhatDecomposition v n) (lam lam' : Fin n → ℤ) : ∃ (N : ℕ) (w : Fin N → Sp n (Fv F v)),
    let Z := fun j => (parabolicSp v lam : Set (Sp n (Fv F v))) * {w j} * (parabolicSp v lam' : Set (Sp n (Fv F v)))
    (∀ j, IsSignedPermutation v (w j)) ∧ (∀ i j, i ≠ j → w i ∉ Z j) ∧ (∀ g, ∃ j, g ∈ Z j) ∧
    ∀ j : ℕ, IsOpen (⋃ i : Fin N, ⋃ _ : (i : ℕ) < j, Z i) := by
  obtain ⟨N, w, h1, h2, h3, h4⟩ := h 0 lam lam'
  have m : ∀ g, g ∈ leviSp v (0 : Fin n → ℤ) := fun g => mem_leviSp.2 fun a b e => by
    rcases a with a | a <;> rcases b with b | b <;> simp [wtL] at e
  have e : ∀ j g, g ∈ (parabolicSp v lam : Set (Sp n (Fv F v))) * {(w j).1} * (parabolicSp v lam' : Set (Sp n (Fv F v))) ↔
      (⟨g, m g⟩ : leviSp v 0) ∈ (((parabolicSp v lam).subgroupOf (leviSp v 0) : Subgroup _) : Set (leviSp v 0)) * {w j} *
      (((parabolicSp v lam').subgroupOf (leviSp v 0) : Subgroup _) : Set (leviSp v 0)) := fun j g => by
    constructor
    · rintro ⟨_, ⟨p, hp, _, rfl, rfl⟩, q, hq, rfl⟩
      exact ⟨_, ⟨⟨p, m p⟩, hp, _, rfl, rfl⟩, ⟨q, m q⟩, hq, rfl⟩
    · rintro ⟨_, ⟨p, hp, _, rfl, rfl⟩, q, hq, e⟩
      exact ⟨_, ⟨p, hp, _, rfl, rfl⟩, q, hq, congrArg Subtype.val e⟩
  refine ⟨N, fun j => w j, h1, fun i j ij h => h2 i j ij ((e j _).1 h), fun g => (h3 ⟨g, m g⟩).imp fun j => (e j g).2,
    fun j => ?_⟩
  convert (h4 j).preimage (continuous_id.subtype_mk m) using 1
  ext g; simp only [Set.mem_iUnion, Set.mem_preimage, e]; rfl
theorem pre_Z (lam lam' : Fin n → ℤ) (w : M.G) : (PP M lam : Set M.G) * {w} * (PP M lam' : Set M.G) =
    M.pr ⁻¹' ((parabolicSp v lam : Set (Sp n (Fv F v))) * {M.pr w} * (parabolicSp v lam' : Set (Sp n (Fv F v)))) := by
  ext x
  constructor
  · rintro ⟨_, ⟨p, hp, _, rfl, rfl⟩, q, hq, rfl⟩
    exact ⟨_, ⟨_, hp, _, rfl, rfl⟩, _, hq, by simp⟩
  · rintro ⟨_, ⟨p, hp, _, rfl, rfl⟩, q, hq, e⟩
    refine ⟨_, ⟨M.lift p, by simpa [M.proj_lift₂] using hp, _, rfl, rfl⟩, (M.lift p * w)⁻¹ * x, ?_, mul_inv_cancel_left _ _⟩
    show M.pr _ ∈ parabolicSp v lam'
    rw [map_mul, ← e]; simpa [M.proj_lift₂, mul_assoc] using hq
variable (𝔣) in
def bs (μ : Fin n → ℤ) (i : Fin 𝔣.β.r) : ℤ := ∑ x with 𝔣.β.blk x = i, μ x
theorem sum_blockSum_mul {R : Type} [CommRing R] (μ : Fin n → ℤ) (z : Fin 𝔣.β.r → R) :
    ∑ i, bs 𝔣 μ i * z i = ∑ x, μ x * z (𝔣.β.blk x) := by
  rw [← Finset.sum_fiberwise (g := 𝔣.β.blk)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bs, Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
theorem len {w : Sp n (Fv F v)} {π ε} (h : IsSignedPermutationOf w π ε) (e : bs 𝔣 (pw π (𝔣.up l) - 𝔣.up l) = 0) :
    w ∈ parabolicSp v (𝔣.up l) := by
  have h1 := sum_blockSum_mul (𝔣 := 𝔣) (pw π (𝔣.up l) - 𝔣.up l) l
  have h2 : ∑ a, wtL (pw π (𝔣.up l)) a ^ 2 = ∑ a, wtL (𝔣.up l) a ^ 2 := by
    simp only [doubledWeight_permWeight h]; exact Equiv.sum_comp π fun a => wtL (𝔣.up l) a ^ 2
  have h0 := signedPerm_conj_torusElement h (𝔣.up l)
  generalize pw π (𝔣.up l) = μ at *
  simp only [e, Pi.zero_apply, Int.cast_id, zero_mul, Finset.sum_const_zero, Pi.sub_apply] at h1
  simp only [Fintype.sum_sum_type, wtL, Sum.elim_inl, Sum.elim_inr, neg_sq] at h2
  have h3 : ∑ x, (μ x - 𝔣.up l x) ^ 2 = 0 := by
    have : ∑ x, (μ x - 𝔣.up l x) ^ 2 = ∑ x, μ x ^ 2 - ∑ x, 𝔣.up l x ^ 2 - 2 * ∑ x, (μ x - 𝔣.up l x) * l (𝔣.β.blk x) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by simp only [Fam.up]; ring
    omega
  obtain rfl : μ = 𝔣.up l := funext fun x => sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h3 x (Finset.mem_univ _)))
  exact leviSp_le _ (lev_of_comm (mul_inv_eq_iff_eq_mul.1 h0).symm)
theorem nz_poly {r : ℕ} {e : Fin r → ℤ} (he : e ≠ 0) {p : Polynomial ℂ} (hp : p ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    (fun z => p.eval (c * LA.mono v e z)) ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 he
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (insert 0 p.roots.toFinset)
  simp only [Finset.mem_insert, Multiset.mem_toFinset, Polynomial.mem_roots hp, not_or] at ha
  have q1 := one_lt_residueCard₇ v
  have lq : Complex.log (qv v : ℝ) ≠ 0 := by
    rw [← Complex.ofReal_log (by linarith)]; exact_mod_cast (Real.log_pos q1).ne'
  refine Function.ne_iff.2 ⟨Pi.single i (Complex.log (a / c) / (e i * Complex.log (qv v : ℝ))), ?_⟩
  have hi' : (e i : ℂ) ≠ 0 := by exact_mod_cast hi
  rw [mono_eq, Finset.sum_eq_single i (fun j _ h => by simp [h]) (by simp), Pi.single_eq_same,
    Complex.cpow_def_of_ne_zero LA.ofReal_residueCard_ne_zero, show Complex.log (qv v : ℝ) * (e i * (Complex.log (a / c) /
      (e i * Complex.log (qv v : ℝ)))) = Complex.log (a / c) by field_simp, Complex.exp_log (div_ne_zero ha.1 hc),
    mul_div_cancel₀ _ hc]
  exact ha.2
theorem aeval_eig {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (A : Module.End ℂ V)
    (φ : V →ₗ[ℂ] W) {S : Set V} (hS : ∀ f ∈ S, A f ∈ S) {a : ℂ} (h : ∀ f ∈ S, φ (A f) = a • φ f)
    (p : Polynomial ℂ) {f} (hf : f ∈ S) : φ (Polynomial.aeval A p f) = p.eval a • φ f := by
  have : ∀ k : ℕ, ∀ f ∈ S, φ ((A ^ k) f) = a ^ k • φ f := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro f hf; rw [pow_succ, Module.End.mul_apply, ih _ (hS f hf), h f hf, smul_smul, pow_succ]
  rw [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range, LinearMap.sum_apply, _root_.map_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ => by rw [LinearMap.smul_apply, map_smul, this k f hf, smul_smul]
variable (M 𝔣) in
def Fro (l : 𝔣.Ch) (z : 𝔣.Z) (φ : (M.G → 𝔣.Y) →ₗ[ℂ] 𝔣.Y) : Prop :=
  ∀ p ∈ PP M (𝔣.up l), ∀ f, IsGenuineInducedSection M 𝔣 l z f → φ (rt p f) = E M 𝔣 l z p (φ f)
variable [TopologicalSpace M.G] [IsTopologicalGroup M.G] [T2Space M.G] [SecondCountableTopology M.G]
theorem kill (T : Tp M) (I : PrimitiveLocalInputs v n) (hm : StMod n v) (hl : 𝔣.Reg l) : ∃ G : 𝔣.Z → ℂ, LocalFactorsTheory.Laurent (qv v) G ∧ G ≠ 0 ∧
    ∀ z, G z ≠ 0 → ∀ φ, Fro M 𝔣 l z φ → ∀ f, IsGenuineInducedSection M 𝔣 l z f → f 1 = 0 → φ f = 0 := by
  obtain ⟨N, w, h1, h2, h3, h4⟩ := exists_bruhat_representatives I.2.1 (𝔣.up l) (𝔣.up l)
  set P := (parabolicSp v (𝔣.up l) : Set (Sp n (Fv F v))) with hP
  let O : ℕ → Set M.G := fun j => M.pr ⁻¹' ((⋃ i : Fin N, ⋃ _ : (i : ℕ) < j, P * {w i} * P) ∩ Pᶜ)
  have oO : ∀ j, IsOpen (O j) := fun j => ((h4 j).inter (parabolicSp_closed _).isOpen_compl).preimage T.2
  have mO : ∀ j x, x ∈ O j ↔ (∃ i : Fin N, (i : ℕ) < j ∧ M.pr x ∈ P * {w i} * P) ∧ M.pr x ∉ P := fun j x => by
    simp [O]
  have zP : ∀ {i g}, g ∈ P * {w i} * P → (g ∈ P ↔ w i ∈ P) := by
    rintro i _ ⟨_, ⟨p, hp, _, rfl, rfl⟩, q, hq, rfl⟩
    exact (Subgroup.mul_mem_cancel_right _ hq).trans (Subgroup.mul_mem_cancel_left _ hp)
  obtain ⟨ω, ω0, hω⟩ := exists_tensorRep_central_scalar 𝔣 I.2.2.1 hm l
  have key : ∀ j ≤ N, ∃ G : 𝔣.Z → ℂ, LocalFactorsTheory.Laurent (qv v) G ∧ G ≠ 0 ∧
      ∀ z, G z ≠ 0 → ∀ φ, Fro M 𝔣 l z φ → ∀ f ∈ Sec M 𝔣 l z (O j), φ f = 0 := by
    intro j
    induction j with
    | zero =>
      refine fun _ => ⟨fun _ => 1, LocalFactorsTheory.Laurent.const _, fun h => by simpa using congrFun h 0, fun z _ φ _ f hf => ?_⟩
      rw [show f = 0 from funext fun x => by_contra fun h => by simpa [mO] using hf.2 x h, map_zero]
    | succ j ih =>
      intro hj
      obtain ⟨G, g1, g2, g3⟩ := ih (by omega)
      let k : Fin N := ⟨j, hj⟩
      have lt : ∀ i : Fin N, (i : ℕ) < j + 1 ↔ (i : ℕ) < j ∨ i = k := fun i => by simp [k, Fin.ext_iff]; omega
      by_cases c : w k ∈ P
      · refine ⟨G, g1, g2, fun z a φ b f hf => g3 z a φ b f ⟨hf.1, fun x hx => ?_⟩⟩
        obtain ⟨⟨i, hi, a⟩, b⟩ := (mO _ _).1 (hf.2 x hx)
        exact (mO _ _).2 ⟨⟨i, ((lt i).1 hi).resolve_right fun e => b ((zP a).2 (e ▸ c)), a⟩, b⟩
      obtain ⟨π, ε, hw⟩ := SPerm.sp (h1 k)
      have eO : O j ∪ (PP M (𝔣.up l) : Set M.G) * {M.lift (w k)} * (PP M (𝔣.up l) : Set M.G) = O (j + 1) := by
        ext x
        rw [pre_Z, M.proj_lift₂, Set.mem_union, mO, mO, Set.mem_preimage]
        constructor
        · rintro (⟨⟨i, hi, a⟩, b⟩ | a)
          · exact ⟨⟨i, by omega, a⟩, b⟩
          · exact ⟨⟨k, (lt k).2 (.inr rfl), a⟩, fun b => c ((zP a).1 b)⟩
        · rintro ⟨⟨i, hi, a⟩, b⟩
          rcases (lt i).1 hi with h | rfl
          exacts [.inl ⟨⟨i, h, a⟩, b⟩, .inr a]
      obtain ⟨p, c', pm, c0, hp⟩ := T.geo I.1 I.2.2.1 hm hl hl (w := M.lift (w k)) (π := π) (ε := ε)
        (by rwa [M.proj_lift₂]) (oO j)
        (fun p hp q hq g hg => by
          obtain ⟨⟨i, hi, _, ⟨p', hp', _, rfl, rfl⟩, q', hq', e⟩, b⟩ := (mO _ _).1 hg
          refine (mO _ _).2 ⟨⟨i, hi, _, ⟨_, mul_mem hp hp', _, rfl, rfl⟩, _, mul_mem hq' hq, ?_⟩, fun h => b ?_⟩
          · simp [← e, mul_assoc]
          · exact (Subgroup.mul_mem_cancel_left (PP M _) hp).1 ((Subgroup.mul_mem_cancel_right (PP M _) hq).1 h))
        (fun h => by
          obtain ⟨⟨i, hi, a⟩, -⟩ := (mO _ _).1 h
          exact h2 k i (fun e => by simp [← e, k] at hi) (M.proj_lift₂ (w k) ▸ a)) (eO ▸ oO _)
      rw [eO] at hp
      set t := tM M 𝔣 l
      have tP : t ∈ PP M (𝔣.up l) := tM_mem_PP l
      have pt : M.pr t = tt v (𝔣.up l) := M.proj_auxMap_eq _
      have g0 : gam M (𝔣.up l) t ≠ 0 := fun e => by simpa [e] using gam_norm M (gam_spec hl tP)
      set e := bs 𝔣 (pw π (𝔣.up l) - 𝔣.up l)
      set c₁ := c' * gam M (𝔣.up l) t * ch 𝔣 (𝔣.rhoL l) (tt v (𝔣.up l)) * ω
      have c1 : c₁ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero c0 g0) ((isCh_ch_of_reg hl _).ne (tt_par _))) ω0
      have la : LocalFactorsTheory.Laurent (qv v) fun z => p.eval (c₁ * LA.mono v e z) :=
        SphericalLaurentFactors.lpoly ((LocalFactorsTheory.Laurent.const _).mul (LA.mono_laurent e)) p
      refine ⟨fun z => G z * p.eval (c₁ * LA.mono v e z), g1.mul la,
        LocalZetaIntegrals.lne (one_lt_residueCard₇ v) g1 la g2 (nz_poly (fun h => c (len hw h)) pm.ne_zero c1), fun z a φ b f hf => ?_⟩
      have k0 : Submodule.span ℂ (Sec M 𝔣 l z (O j)) ⊔ NN M 𝔣 l l z ≤ LinearMap.ker φ :=
        sup_le (Submodule.span_le.2 fun f hf => g3 z (left_ne_zero_of_mul a) φ b f hf) (Submodule.span_le.2 (by
          rintro _ ⟨y, hy, h, hh, rfl⟩
          show φ _ = 0
          rw [map_sub, b y (liftedRadical_le_liftedParabolic hy) h hh, E_u hl z hy]; simp))
      have := k0 (hp z f hf)
      rw [LinearMap.mem_ker, aeval_eig _ φ (S := GSp M 𝔣 l z) (a := c₁ * LA.mono v e z)
        (fun f hf => Submodule.smul_mem _ _ ((gluedSection_span hl).2 (gSec_rt_of_gSec hl ((gluedSection_span hl).1 hf) t)))
        (fun f hf => ?_) p ((gluedSection_span hl).2 hf.1)] at this
      · exact (smul_eq_zero.1 this).resolve_left (right_ne_zero_of_mul a)
      rw [LinearMap.smul_apply, map_smul]
      refine (congrArg _ (b t tP f ((gluedSection_span hl).1 hf))).trans ?_
      rw [E, pt, bl_tt_eq_tB, LinearMap.smul_apply, hω, smul_smul, smul_smul, blockCharacter_add hl (tt_par _), blockCharacter_torusElement (-z), blockCharacter_torusElement z,
        mono_eq, sum_blockSum_mul]
      congr 1
      simp only [c₁, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, Pi.neg_apply, mul_neg,
        Finset.sum_neg_distrib, neg_neg, sub_eq_add_neg (∑ _, _), Complex.cpow_add _ _ LA.ofReal_residueCard_ne_zero]
      ring
  obtain ⟨G, g1, g2, g3⟩ := key N le_rfl
  refine ⟨G, g1, g2, fun z a φ b f hf h => g3 z a φ b f ⟨hf, fun x hx => (mO _ _).2 ⟨?_, fun c => hx ?_⟩⟩⟩
  · exact (h3 (M.pr x)).imp fun i a => ⟨i.2, a⟩
  · simpa [h] using ((gluedSection_iff hl).1 hf).2 x c 1
end SymplecticTransfer.GenericIrreducibility
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GenericIrreducibility
open AdelicSymplecticBasics G1 G4
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {M : Mp n v ψ} {𝔣 : Fam n v} {l : 𝔣.Ch} {lam : Fin n → ℤ}
theorem frob (hA : InAdm 𝔣) (hl : 𝔣.Reg l) {z} {φ : (M.G → 𝔣.Y) →ₗ[ℂ] 𝔣.Y} (h : Fro M 𝔣 l z φ)
    (h0 : ∀ f, IsGenuineInducedSection M 𝔣 l z f → f 1 = 0 → φ f = 0) : ∃ c : ℂ, ∀ f, IsGenuineInducedSection M 𝔣 l z f → φ f = c • f 1 := by
  obtain ⟨c, hc⟩ := graph hA ((GSp M 𝔣 l z).map ((LinearMap.proj 1).prod φ)) (by
    rintro b _ ⟨f, hf, rfl⟩
    replace hf := (gluedSection_span hl).1 hf
    have hp : M.mt (𝔣.β.levi b) ∈ PP M (𝔣.up l) := by
      simpa [M.proj_auxMap_eq] using leviSp_le _ (mS_mem_leviSp_of_blockDiagonal (levi_off b) l)
    have e := inducingRep_leviLift (M := M) hl z (𝔣.β.hasLeviComponent_levi b) (levi_off b)
    set κ := M.γψ (𝔣.β.levi b).val.det * ∏ i, (‖(b i).val.det‖ : ℂ) ^ (z i + 𝔣.rhoL l i)
    have κ0 : κ ≠ 0 := mul_ne_zero (LA.γ_ne M _) (Finset.prod_ne_zero_iff.2 fun i _ => by
      simp [(b i).det_ne_zero])
    refine ⟨κ⁻¹ • rt (M.mt (𝔣.β.levi b)) f, Submodule.smul_mem _ _ ((gluedSection_span hl).2 (gSec_rt_of_gSec hl hf _)), ?_⟩
    have e1 := ((gluedSection_iff hl).1 hf).2 _ hp 1
    rw [mul_one] at e1
    simp [h _ hp f hf, rt, e1, e, κ0, tensorRep_apply₂]) (by
    rintro y ⟨f, hf, e⟩
    rw [← h0 f ((gluedSection_span hl).1 hf) (congrArg Prod.fst e)]; exact (congrArg Prod.snd e).symm)
  exact ⟨c, fun f hf => hc _ ⟨f, (gluedSection_span hl).2 hf, rfl⟩⟩
theorem stIrrG (I : PrimitiveLocalInputs v n) (B : MetaplecticBasicProperties M) (hA : InAdm 𝔣) : StIrrG M 𝔣 := by
  intro l hl
  obtain ⟨τ, _, _, _, h1, h2⟩ := B.1
  have T : Tp M := ⟨h1, h2.continuous⟩
  obtain ⟨G, g1, g2, g3⟩ := kill T I B.2.2.1 hl
  refine ⟨G, g1, g2, fun z hz => ?_⟩
  have en : ∀ T : (M.G → 𝔣.Y) →ₗ[ℂ] (M.G → 𝔣.Y), (∀ f, IsGenuineInducedSection M 𝔣 l z f → IsGenuineInducedSection M 𝔣 l z (T f) ∧
      ∀ x, T (rt x f) = rt x (T f)) → ∃ c : ℂ, ∀ f, IsGenuineInducedSection M 𝔣 l z f → T f = c • f := fun A hT => by
    have fr : Fro M 𝔣 l z (LinearMap.proj 1 ∘ₗ A) := fun p hp f hf => by
      have := ((gluedSection_iff hl).1 (hT f hf).1).2 p hp 1
      rw [mul_one] at this
      simp [(hT f hf).2, rt, this]
    obtain ⟨c, hc⟩ := frob hA hl fr (g3 z hz _ fr)
    refine ⟨c, fun f hf => funext fun x => ?_⟩
    simpa [(hT f hf).2, rt] using hc _ (gSec_rt_of_gSec hl hf x)
  refine ⟨en, fun hi W hW hW' => ?_⟩
  obtain ⟨H, p1, p2⟩ := unit (M := M) I.2.2.2.2.2 B.2.2.1 hl hi
  have sm : ∀ f : GSp M 𝔣 l z, IsOpen {h | (rinv hl z).rep h f = f} := fun f => by
    convert T.smooth.2 ((gluedSection_span hl).1 f.2).2.2.2 using 1
    simp [FSmooth, Subtype.ext_iff]
  have := compl (rinv hl z).rep (MonoidHom.id _) sm (fun f => by
    obtain ⟨J, a, b, c⟩ := T.basis ((sm f).mem_nhds (by simp))
    exact ⟨J, b, c, adm T hA hl z a⟩) H p1 p2 (fun A hA => by
      obtain ⟨A', e⟩ := LinearMap.exists_extend ((GSp M 𝔣 l z).subtype ∘ₗ A)
      have e' : ∀ f : GSp M 𝔣 l z, A' f = A f := fun f => congrArg (fun φ => φ f) e
      obtain ⟨c, hc⟩ := en A' fun f hf => by
        have hf' := (gluedSection_span hl).2 hf
        refine ⟨(gluedSection_span hl).1 (e' ⟨f, hf'⟩ ▸ (A _).2), fun x => ?_⟩
        rw [e' ⟨f, hf'⟩]
        exact (e' ((rinv hl z).rep x ⟨f, hf'⟩)).trans (congrArg Subtype.val (hA x _))
      exact ⟨c, fun f => Subtype.ext ((e' f).symm.trans (hc _ ((gluedSection_span hl).1 f.2)))⟩)
    (W.comap (GSp M 𝔣 l z).subtype) fun h ξ hξ => hW' h _ hξ
  refine this.imp (fun h => eq_bot_iff.2 fun f hf => ?_) fun h => le_antisymm hW fun f hf => ?_
  · exact congrArg Subtype.val ((Submodule.eq_bot_iff _).1 h ⟨f, hW hf⟩ hf)
  · exact (h ▸ Submodule.mem_top : (⟨f, hf⟩ : GSp M 𝔣 l z) ∈ W.comap (GSp M 𝔣 l z).subtype)
theorem imag_dense {σ : Type} [Fintype σ] {q : ℝ} (hq : 1 < q) {G : (σ → ℂ) → ℂ} (h : LocalFactorsTheory.Laurent q G)
    (h0 : ∀ z, (∀ i, (z i).re = 0) → G z = 0) : G = 0 := by
  obtain ⟨P, N, hP⟩ := h
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hq).ne'
  have lq : Real.log q ≠ 0 := (Real.log_pos hq).ne'
  have hs : (Set.range fun t : ℝ => (q : ℂ) ^ (t * Complex.I)).Infinite := by
    refine ((Set.Ioo_infinite Real.pi_pos).image (f := fun t : ℝ => Complex.exp (t * Complex.I)) ?_).mono ?_
    · intro a ha b hb e
      have := congrArg Complex.re e
      simp only [Complex.exp_ofReal_mul_I_re] at this
      exact Real.injOn_cos ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩ this
    · rintro _ ⟨t, -, rfl⟩
      refine ⟨t / Real.log q, ?_⟩
      have : (Real.log q : ℂ) ≠ 0 := by exact_mod_cast lq
      simp only []
      rw [Complex.cpow_def_of_ne_zero q0, ← Complex.ofReal_log (by linarith)]
      congr 1; rw [Complex.ofReal_div]; field_simp
  obtain rfl : P = 0 := MvPolynomial.funext_set (fun _ => _) (fun _ => hs) fun x hx => by
    choose t ht using fun i => hx i trivial
    obtain rfl : x = LocalFactorsTheory.powerPoint q fun i => t i * Complex.I := funext fun i => (ht i).symm
    rw [← hP, h0 _ fun i => by simp]; simp
  funext z
  have := hP z
  rw [map_zero] at this
  exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => by simp [LocalFactorsTheory.powerPoint, q0]))
theorem reg_l0 : 𝔣.Reg (𝔣.l0 false) := fun i j => by
  have := i.2; have := j.2
  simp only [Fam.l0, Fin.ext_iff, ne_eq]; simp; omega
theorem inIrr (B : StStage M 𝔣) (h : StIrrG M 𝔣) : InIrr M 𝔣 := by
  intro G hG h0
  obtain ⟨G₀, g1, g2, g3⟩ := h _ reg_l0
  by_contra c
  refine LocalZetaIntegrals.lne (one_lt_residueCard₇ v) hG g1 c g2 (imag_dense (one_lt_residueCard₇ v) (hG.mul g1) fun z hz => ?_)
  by_cases a : G₀ z = 0
  · simp [a]
  rw [h0 z hz fun W hW hW' => ?_, zero_mul]
  obtain ⟨s1, s2⟩ := (B.2 false).1 z
  let t : (M.G → 𝔣.Fn) →ₗ[ℂ] (M.G → 𝔣.Y) :=
    { toFun := toG M 𝔣 false, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have inj : ∀ f g, IsInducedSection M 𝔣 false z f → IsInducedSection M 𝔣 false z g → t f = t g → f = g := fun f g a b e =>
    (s2 _ (s1 f a)).unique ⟨a, rfl⟩ ⟨b, e.symm⟩
  refine ((g3 z a).2 hz (W.map t) ?_ ?_).imp (fun e => eq_bot_iff.2 fun f hf => ?_)
    fun e => le_antisymm hW fun f hf => ?_
  · rintro _ ⟨f, hf, rfl⟩; exact Submodule.subset_span (s1 f ((mem_sectionSpace).1 (hW hf)))
  · rintro x _ ⟨f, hf, rfl⟩; exact ⟨rt x f, hW' x f hf, rfl⟩
  · exact inj f 0 ((mem_sectionSpace).1 (hW hf)) ((mem_sectionSpace).1 (zero_mem _))
      (((Submodule.eq_bot_iff _).1 e _ ⟨f, hf, rfl⟩).trans (map_zero t).symm)
  · obtain ⟨g, hg, e'⟩ : t f ∈ W.map t := e ▸ Submodule.subset_span (s1 f ((mem_sectionSpace).1 hf))
    exact inj g f ((mem_sectionSpace).1 (hW hg)) ((mem_sectionSpace).1 hf) e' ▸ hg
end SymplecticTransfer.GenericIrreducibility
namespace SymplecticTransfer
theorem generic_irreducibility_induced : IrreducibilityObligation := fun _ _ _ _ _ _ _ _ _ _ _ I B 𝔣 hA =>
  ⟨GenericIrreducibility.stIrrG I B hA, GenericIrreducibility.inIrr (B.2.2.2 𝔣) (GenericIrreducibility.stIrrG I B hA)⟩
end SymplecticTransfer
end
end
