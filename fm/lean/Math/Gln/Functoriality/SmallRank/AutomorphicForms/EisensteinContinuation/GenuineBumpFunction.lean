import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.AdelicCoverTopology
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.MetaplecticBasic
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.Basic
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.D
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover E4 GlobalWeilRepresentation EisensteinContinuation.C
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n} {m : SymplecticMeasureData F S0 n}
  {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
variable (S0 n) in
def AdelicMaximalCompactSubgroup : Subgroup (GA F S0 n) where
  carrier := AdelicMaximalCompactSp S0 n
  one_mem' := one_mem_KA
  mul_mem' := mul_mem_KA
  inv_mem' := inv_mem_KA
instance : CompactSpace (AdelicMaximalCompactSubgroup (F := F) S0 n) := isCompact_iff_compactSpace.1 isCompact_adelicMaximalCompact
variable (S0 n) in
def νK : Measure (AdelicMaximalCompactSubgroup (F := F) S0 n) := Measure.haar
instance : (νK (F := F) S0 n).IsHaarMeasure := inferInstanceAs (Measure.haar).IsHaarMeasure
variable (C M) in
def lk (k : AdelicMaximalCompactSubgroup (F := F) S0 n) : AdelicMetaplecticGroup C M := liftH C M k.1
theorem prH_lk (k) : prH C M (lk C M k) = k.1 := metaplecticProjection_lift _
theorem prH_lk_mem_KA (k) : prH C M (lk C M k) ∈ AdelicMaximalCompactSp S0 n := by rw [prH_lk]; exact k.2
theorem K_shift {a b : AdelicMetaplecticGroup C M → ℂ} (ha : Gen a) (hb : Gen b) {k0 : AdelicMetaplecticGroup C M} (h : prH C M k0 ∈ AdelicMaximalCompactSp S0 n) :
    ∫ k, a (k0 * lk C M k) * b (k0 * lk C M k) ∂νK S0 n = ∫ k, a (lk C M k) * b (lk C M k) ∂νK S0 n := by
  rw [← integral_mul_left_eq_self (fun k => a (lk C M k) * b (lk C M k)) (⟨_, h⟩ : AdelicMaximalCompactSubgroup S0 n)]
  exact integral_congr_ae (.of_forall fun k => ha.mul_eq hb (by rw [metaplecticProjection_mul, prH_lk, prH_lk]; rfl))
theorem gen_conj {a : AdelicMetaplecticGroup C M → ℂ} (ha : Gen a) : Gen fun x => starRingEnd ℂ (a x) := fun z x hz => by
  have := isKernelSign_mul_self (C := C) (M := M) (z := z) ⟨hz, rfl⟩
  change (eR z.1 * eF z.2) * (eR z.1 * eF z.2) = 1 at this
  dsimp only
  rw [ha z x hz, smul_eq_mul, smul_eq_mul, map_mul]
  rcases mul_self_eq_one_iff.1 this with e | e <;> simp [e]
theorem gen_inv {a : AdelicMetaplecticGroup C M → ℂ} (ha : Gen a) (y) : Gen fun x => a (x⁻¹ * y) := fun z x hz => by
  have hz' : prH C M z⁻¹ = 1 := by rw [metaplecticProjection_inv, hz, inv_one]
  have h1 := ha z (z⁻¹ * (x⁻¹ * y)) hz
  have := isKernelSign_mul_self (C := C) (M := M) (z := z) ⟨hz, rfl⟩
  change (eR z.1 * eF z.2) * (eR z.1 * eF z.2) = 1 at this
  rw [mul_inv_cancel_left] at h1
  dsimp only
  rw [_root_.mul_inv_rev, ker_comm hz', mul_assoc, h1, smul_smul, this, one_smul]
theorem K_cont {T : Type} [TopologicalSpace T] {a b : T → AdelicMetaplecticGroup C M → ℂ} (ha : ∀ t, Gen (a t)) (hb : ∀ t, Gen (b t))
    (c : Continuous fun p : T × AdelicMetaplecticGroup C M => a p.1 p.2 * b p.1 p.2) :
    Continuous fun p : T × AdelicMaximalCompactSubgroup (F := F) S0 n => a p.1 (lk C M p.2) * b p.1 (lk C M p.2) :=
  (desc (Φ := fun t x => a t x * b t x) c fun t _ _ h => (ha t).mul_eq (hb t) h).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
theorem continuous_mul_genuine_maximalCompact {a b : AdelicMetaplecticGroup C M → ℂ} (ha : Gen a) (hb : Gen b) (c : Continuous a) (c' : Continuous b) :
    Continuous fun k : AdelicMaximalCompactSubgroup (F := F) S0 n => a (lk C M k) * b (lk C M k) :=
  (K_cont (T := Unit) (a := fun _ => a) (b := fun _ => b) (fun _ => ha) (fun _ => hb) (by fun_prop)).comp
    (Continuous.prodMk_right ())
variable [NeZero n]
theorem T_ext (hf : GenFn C M f) {τ} (h : τ ∈ 𝒯 f) : ∃ G, GenFn C M G ∧ onK G 1 = τ ∧
    ∀ k0, prH C M k0 ∈ AdelicMaximalCompactSp S0 n → onK G k0 ∈ 𝒯 f := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨x, k⟩, rfl⟩ := h
    exact ⟨_, GlobalIntertwining.gen_left (genuine_rightTranslation hf k.1) x, funext fun _ => by simp [onK], fun k0 _ =>
      Submodule.subset_span ⟨(x * k0, k), funext fun _ => by simp [onK, mul_assoc]⟩⟩
  | zero => exact ⟨0, genFn_zero, rfl, fun _ _ => zero_mem _⟩
  | add _ _ _ _ a b =>
    obtain ⟨G, a1, rfl, a2⟩ := a
    obtain ⟨G', b1, rfl, b2⟩ := b
    exact ⟨G + G', genFn_add a1 b1, rfl, fun k h => add_mem (a2 k h) (b2 k h)⟩
  | smul c _ _ a =>
    obtain ⟨G, a1, rfl, a2⟩ := a
    exact ⟨c • G, genFn_smul c a1, rfl, fun k h => Submodule.smul_mem _ c (a2 k h)⟩
theorem exists_idem {du} (hf : Sec C M ρ du f) : ∃ e : AdelicMetaplecticGroup C M → ℂ, Gen e ∧ Continuous e ∧
    (∀ φ x, onK φ x ∈ 𝒯 f → ∫ k, e (lk C M k) * φ (x * lk C M k) ∂νK S0 n = φ x) ∧
    ∀ k, prH C M k ∈ AdelicMaximalCompactSp S0 n → (fun k' : MetaplecticMaximalCompact C M => e (k'.1⁻¹ * k)) ∈ 𝒯 f := by
  have := T_fd hf
  let κ : AdelicMaximalCompactSubgroup (F := F) S0 n → MetaplecticMaximalCompact C M := fun k => ⟨_, prH_lk_mem_KA k⟩
  have ci : ∀ a b : 𝒯 f, Continuous fun k => a.1 (κ k) * starRingEnd ℂ (b.1 (κ k)) := fun a b => by
    obtain ⟨G, a1, a2, -⟩ := T_ext hf.1 a.2
    obtain ⟨G', b1, b2, -⟩ := T_ext hf.1 b.2
    rw [← a2, ← b2]
    simp only [onK, one_mul]
    exact continuous_mul_genuine_maximalCompact (GenFn.gen a1) (gen_conj (GenFn.gen b1)) (genFn_cont a1)
      (Complex.continuous_conj.comp (genFn_cont b1))
  obtain ⟨e1, he⟩ := riesz (V := 𝒯 f) (fun a b => ∫ k, a.1 (κ k) * starRingEnd ℂ (b.1 (κ k)) ∂νK S0 n)
    (fun a b c => by
      simp only [Submodule.coe_add, Pi.add_apply, add_mul]
      exact integral_add (cont_int _ (ci a c)) (cont_int _ (ci b c)))
    (fun z a c => by simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul])
    (fun a b => by
      rw [← _root_.integral_conj]
      exact integral_congr_ae (.of_forall fun k => by
        dsimp only; rw [map_mul, Complex.conj_conj, mul_comm]))
    (fun a h => by
      have h0 := Data.ae_eq_zero_of_integral_mul_conj_eq_zero (cont_int _ (ci a a)) h
      have h1 := (Continuous.ae_eq_iff_eq (νK S0 n) (ci a a) continuous_zero).1
        (h0.mono fun k hk => by simp [hk])
      obtain ⟨G, a1, a2, -⟩ := T_ext hf.1 a.2
      refine Subtype.ext (funext fun k => ?_)
      have h2 : a.1 (κ ⟨_, k.2⟩) = 0 := by simpa using congrFun h1 ⟨_, k.2⟩
      rw [← a2] at h2 ⊢
      simp only [onK, one_mul] at h2 ⊢
      rw [Submodule.coe_zero, Pi.zero_apply, ← norm_eq_zero, (GenFn.gen a1).norm_eq (y := (κ ⟨_, k.2⟩).1)
        (prH_lk ⟨_, k.2⟩).symm, h2, norm_zero])
    (LinearMap.proj (⟨1, by rw [metaplecticProjection_one]; exact one_mem_KA⟩ : MetaplecticMaximalCompact C M) ∘ₗ (𝒯 f).subtype)
  obtain ⟨E, a1, a2, a3⟩ := T_ext hf.1 e1.2
  have g := GenFn.gen a1
  have rep : ∀ φ x, onK φ x ∈ 𝒯 f → ∫ k, starRingEnd ℂ (E (lk C M k)) * φ (x * lk C M k) ∂νK S0 n = φ x :=
    fun φ x h => by
      have := he ⟨_, h⟩
      simp only [← a2, onK, one_mul, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply,
        mul_one] at this
      exact (integral_congr_ae (.of_forall fun k => mul_comm _ _)).trans this.symm
  have sym : ∀ k, prH C M k ∈ AdelicMaximalCompactSp S0 n → starRingEnd ℂ (E k⁻¹) = E k := fun k hk => by
    have hk' : prH C M k⁻¹ ∈ AdelicMaximalCompactSp S0 n := by rw [metaplecticProjection_inv]; exact inv_mem_KA hk
    have := K_shift (a := fun y => starRingEnd ℂ (E (k⁻¹ * y))) (b := E) (gen_conj (gen_lt g _)) g hk
    simp only [inv_mul_cancel_left] at this
    rw [rep E k (a3 k hk)] at this
    rw [this, ← rep E k⁻¹ (a3 _ hk'), ← _root_.integral_conj]
    exact integral_congr_ae (.of_forall fun k => by
      dsimp only; rw [map_mul, Complex.conj_conj, mul_comm])
  refine ⟨_, gen_conj g, Complex.continuous_conj.comp (genFn_cont a1), rep, fun k hk => ?_⟩
  have hk' : prH C M k⁻¹ ∈ AdelicMaximalCompactSp S0 n := by rw [metaplecticProjection_inv]; exact inv_mem_KA hk
  convert a3 _ hk' using 2 with k'
  have := sym (k⁻¹ * k'.1) (by rw [metaplecticProjection_mul]; exact mul_mem_KA hk' k'.2)
  rwa [_root_.mul_inv_rev, inv_inv] at this
abbrev RealPlaceMatrixEntries (F : Type) [Field F] (n : ℕ) := InfinitePlace F → Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ
def mat (g : InfinitePlace F → Sp n ℝ) : RealPlaceMatrixEntries F n := fun w i j => (g w).val i j
def realPlaceMatrixMul (A B : RealPlaceMatrixEntries F n) : RealPlaceMatrixEntries F n := fun w i j => ∑ l, A w i l * B w l j
theorem mat_mul (g g' : InfinitePlace F → Sp n ℝ) : mat (g * g') = realPlaceMatrixMul (mat g) (mat g') := by
  funext w i j; simp [mat, realPlaceMatrixMul, Matrix.mul_apply]
theorem mat_emb : IsInducing (mat : (InfinitePlace F → Sp n ℝ) → RealPlaceMatrixEntries F n) :=
  IsInducing.piMap (f := fun w (g : Sp n ℝ) => (g.val : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ))
    fun _ => IsInducing.subtypeVal
theorem exists_J {V2 : Set (GS F S0 n)} (h2 : V2 ∈ 𝓝 1) {V3 : Set (FiniteAdelicSymplecticGroup F S0 n)} (h3 : V3 ∈ 𝓝 1) :
    ∃ J : Subgroup (GA F S0 n), IsOpen (J : Set (GA F S0 n)) ∧ (∀ t, ((t, 1), 1) ∈ J) ∧
      ∀ g ∈ J, g.1.2 ∈ V2 ∧ g.2 ∈ V3 := by
  obtain ⟨m3, b1, b2⟩ := exists_adelicCongruenceSp_subset_of_nhds_one h3
  rw [nhds_pi, mem_pi] at h2
  obtain ⟨I, -, t, ht, h2⟩ := h2
  choose m2 _ hm2 using fun v => Kvc_basis.mem_iff.1 (ht v)
  exact ⟨((⊤ : Subgroup _).prod (Subgroup.pi Set.univ fun v => Kvc n v.1 (m2 v))).prod (KfG S0 n m3),
    by
      rw [Subgroup.coe_prod, Subgroup.coe_prod, Subgroup.coe_pi]
      exact (isOpen_univ.prod (isOpen_set_pi Set.finite_univ fun v _ => Kvc_open _)).prod (isOpen_adelicCongruenceSp b1),
    fun t => ⟨⟨trivial, fun v _ => (Kvc n v.1 (m2 v)).one_mem⟩, (KfG S0 n m3).one_mem⟩,
    fun g gJ => ⟨h2 fun v _ => hm2 v (gJ.1.2 v trivial), b2 _ gJ.2⟩⟩
theorem ind_J {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (J : Subgroup G)
    (Jo : IsOpen (J : Set G)) : ∃ β : G → ℝ, Continuous β ∧ (∀ g, 0 ≤ β g) ∧ β 1 = 1 ∧ (∀ g, β g ≠ 0 → g ∈ J) ∧
    ∀ j ∈ J, ∀ g, β (g * j) = β g := by
  classical
  exact ⟨(J : Set G).indicator fun _ => 1,
    IsClopen.continuous_indicator ⟨Subgroup.isClosed_of_isOpen _ Jo, Jo⟩ continuous_const,
    fun g => Set.indicator_nonneg (fun _ _ => zero_le_one) _, Set.indicator_of_mem (one_mem J) _,
    fun g hg => Set.mem_of_indicator_ne_zero hg, fun j hj g => by
      simp [Set.indicator, Subgroup.mul_mem_cancel_right _ hj]⟩
theorem exists_η {V1 : Set (InfinitePlace F → Sp n ℝ)} (h1 : V1 ∈ 𝓝 1) : ∃ η : RealPlaceMatrixEntries F n → ℝ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η ∧ (∀ A, 0 ≤ η A) ∧ η (mat 1) = 1 ∧ ∀ g, η (mat g) ≠ 0 → g ∈ V1 := by
  rw [mat_emb.nhds_eq_comap, mem_comap] at h1
  obtain ⟨s, hs, h1⟩ := h1
  obtain ⟨η, a1, -, a2, a3, a4⟩ := exists_contDiff_tsupport_subset (n := ⊤) hs
  exact ⟨η, a2, fun A => (a3 ⟨A, rfl⟩).1, a4, fun g hg => h1 (a1 (subset_tsupport _ hg))⟩
theorem bump {V : Set (GA F S0 n)} (hV : V ∈ 𝓝 1) : ∃ (η : RealPlaceMatrixEntries F n → ℝ) (β : GA F S0 n → ℝ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η ∧ Continuous β ∧ (∀ A, 0 ≤ η A) ∧ (∀ g, 0 ≤ β g) ∧ η (mat 1) * β 1 = 1 ∧
    (∀ g, η (mat g.1.1) * β g ≠ 0 → g ∈ V) ∧ (∀ g t, β (g * ((t, 1), 1)) = β g) ∧
    ∀ᶠ j in 𝓝 (1 : GA F S0 n), ∀ g, β (g * j) = β g := by
  obtain ⟨V12, h12, V3, h3, h⟩ := mem_nhds_prod_iff.1 hV
  obtain ⟨V1, h1, V2, h2, h'⟩ := mem_nhds_prod_iff.1 h12
  obtain ⟨η, a1, a2, a3, a4⟩ := exists_η h1
  obtain ⟨J, Jo, J1, J2⟩ := exists_J h2 h3
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := ind_J J Jo
  refine ⟨η, β, a1, b1, a2, b2, by rw [a3, b3, mul_one], fun g hg => ?_, fun g t => b5 _ (J1 t) g,
    mem_of_superset (Jo.mem_nhds (one_mem _)) b5⟩
  have := J2 g (b4 g (right_ne_zero_of_mul hg))
  exact h ⟨h' ⟨a4 _ (left_ne_zero_of_mul hg), this.1⟩, this.2⟩
theorem exists_sgn (hn : 1 ≤ n) : ∃ s : AdelicMetaplecticGroup C M → ℂ, Gen s ∧ Continuous s ∧ ∀ᶠ u in 𝓝 (1 : AdelicMetaplecticGroup C M), s u = 1 := by
  obtain ⟨θ, h1, h2, -⟩ := exists_θ (C := C) (M := M) hn 1
  have c := genFn_cont h1
  refine ⟨fun x => (max (-1) (min 1 (2 * (θ x).re)) : ℝ), fun z x hz => ?_, by fun_prop, ?_⟩
  · have := isKernelSign_mul_self (C := C) (M := M) (z := z) ⟨hz, rfl⟩
    change (eR z.1 * eF z.2) * (eR z.1 * eF z.2) = 1 at this
    dsimp only
    rw [GenFn.gen h1 z x hz]
    rcases mul_self_eq_one_iff.1 this with e | e
    · simp [e]
    · rw [e, neg_one_smul, neg_one_smul, ← Complex.ofReal_neg, Complex.neg_re]
      congr 1
      simp only [max_def, min_def]; split_ifs <;> linarith
  · filter_upwards [(Complex.continuous_re.comp c).continuousAt.eventually_const_lt
      (show (1 / 2 : ℝ) < (θ 1).re by rw [h2]; norm_num)] with u hu
    have : 1 ≤ 2 * (θ u).re := by simp only [Function.comp] at hu; linarith
    simp [min_eq_left this]
end EisensteinContinuation.D
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.D
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover E4 GlobalWeilRepresentation EisensteinContinuation.C
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n} {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}
  {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
variable [NeZero n]
theorem genFn_of {h : AdelicMetaplecticGroup C M → ℂ} (g : Gen h) (c : Continuous h)
    (hl : ∀ᶠ j in 𝓝 (1 : AdelicMetaplecticGroup C M), j.1.1 = 1 → rt j h = h) : GenFn C M h := by
  refine ⟨g.isZ, fun x => by fun_prop, ?_⟩
  obtain ⟨V12, h12, V3, h3, h⟩ := mem_nhds_prod_iff.1 hl
  obtain ⟨V1, h1, V2, h2, h'⟩ := mem_nhds_prod_iff.1 h12
  obtain ⟨m3, -, b⟩ := basisF.mem_iff.1 h3
  rw [nhds_pi, mem_pi] at h2
  obtain ⟨I, -, t, ht, h2⟩ := h2
  choose m2 _ hm2 using fun v => (basisL (C.fin v)).mem_iff.1 (ht v)
  refine ⟨fun v => (Kvc n v.1 (m2 v)).comap (C.fin v).K'.subtype,
    fun v => (Kvc n v.1 (m3.1 v)).comap (M v).K'.subtype, fun v => (Kvc_open _).preimage continuous_subtype_val,
    fun v => (Kvc_open _).preimage continuous_subtype_val, ?_, fun k k1 k2 k3 => ?_⟩
  · filter_upwards [ae_good ψ, m3.2] with v a c
    refine eq_top_iff.2 fun j _ => ?_
    rw [c, Subgroup.mem_comap, Kvc_zero, ← ((M v).good a).1]; exact j.2
  · exact h (a := k) ⟨h' ⟨k1 ▸ mem_of_mem_nhds h1, h2 fun v _ => hm2 v ((mem_liftedCongruenceSubgroup_iff _).2 (k2 v))⟩,
      b fun v => (mem_liftedCongruenceSubgroup_iff _).2 (k3 v)⟩ k1
theorem exists_h0 (hn : 1 ≤ n) {U : Set (AdelicMetaplecticGroup C M)} (hU : U ∈ 𝓝 1) : ∃ (s : AdelicMetaplecticGroup C M → ℂ) (η : RealPlaceMatrixEntries F n → ℝ)
    (β B : GA F S0 n → ℝ) (K : Set (GA F S0 n)), Gen s ∧ Continuous s ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η ∧
    Continuous β ∧ Continuous B ∧ (∀ g, 0 ≤ B g) ∧ B 1 = 1 ∧ IsCompact K ∧ (∀ g, B g ≠ 0 → g ∈ K) ∧
    (∀ y, B (prH C M y) ≠ 0 → ∃ u ∈ U, prH C M u = prH C M y ∧ s u = 1) ∧
    (∀ᶠ j in 𝓝 (1 : AdelicMetaplecticGroup C M), j.1.1 = 1 → ∀ z, s (z * j) * B (prH C M (z * j)) = s z * B (prH C M z)) ∧
    ∀ᶠ t in 𝓝 (1 : ∀ w, (C.re w).G), ∀ z, s (z * ((t, 1), 1)) * B (prH C M (z * ((t, 1), 1))) =
      s z * β (prH C M z) * η (realPlaceMatrixMul (mat (prH C M z).1.1) fun w i j => ((C.re w).pr (t w)).val i j) := by
  obtain ⟨s, g, c, hs⟩ := exists_sgn (C := C) (M := M) hn
  have : ∀ᶠ p : AdelicMetaplecticGroup C M × AdelicMetaplecticGroup C M in 𝓝 (1, 1), s (p.1 * p.2⁻¹) = 1 :=
    (Continuous.tendsto' (f := fun p : AdelicMetaplecticGroup C M × AdelicMetaplecticGroup C M => p.1 * p.2⁻¹) (by fun_prop) (1, 1) 1 (by simp)).eventually hs
  obtain ⟨U0, h0, W, hW, hUW⟩ := mem_nhds_prod_iff.1 this
  obtain ⟨K, hK, K1⟩ := exists_compact_mem_nhds (1 : GA F S0 n)
  have im := isOpenQuotientMap_adelicProj.isOpenMap.image_mem_nhds (inter_mem h0 hU)
  rw [metaplecticProjection_one] at im
  obtain ⟨η, β, a1, a2, a3, a4, a5, a6, a7, a8⟩ := bump (inter_mem im K1)
  have s1 : ∀ u ∈ U0, s u = 1 := fun u hu => by simpa using hUW (a := (u, 1)) ⟨hu, mem_of_mem_nhds hW⟩
  have key : ∀ j ∈ W, ∀ z, η (mat (prH C M (z * j)).1.1) * β (prH C M (z * j)) ≠ 0 → s (z * j) = s z :=
    fun j hj z hz => by
      obtain ⟨u, hu, e⟩ := (a6 _ hz).1
      have p : prH C M (z * j * u⁻¹) = 1 := by rw [metaplecticProjection_mul, metaplecticProjection_inv, e, mul_inv_cancel]
      have e1 := g _ u p
      have e2 := g _ (u * j⁻¹) p
      have e3 : s (u * j⁻¹) = 1 := hUW (a := (u, j)) ⟨hu.1, hj⟩
      rw [inv_mul_cancel_right, s1 u hu.1] at e1
      rw [← mul_assoc, inv_mul_cancel_right, mul_inv_cancel_right, e3] at e2
      rw [e1, e2]
  have key2 : ∀ j ∈ W, ∀ z, s (z * j) * (η (mat (prH C M (z * j)).1.1) * β (prH C M (z * j)) : ℝ) =
      s z * (η (mat (prH C M (z * j)).1.1) * β (prH C M (z * j)) : ℝ) := fun j hj z => by
    by_cases h : η (mat (prH C M (z * j)).1.1) * β (prH C M (z * j)) = 0
    · simp only [h, Complex.ofReal_zero, mul_zero]
    · rw [key j hj z h]
  refine ⟨s, η, β, fun g => η (mat g.1.1) * β g, K, g, c, a1, a2,
    (a1.continuous.comp (mat_emb.continuous.comp (by fun_prop))).mul a2, fun g => mul_nonneg (a3 _) (a4 _), a5,
    hK, fun g hg => (a6 g hg).2, fun y hy => ?_, ?_, ?_⟩
  · obtain ⟨u, hu, e⟩ := (a6 _ hy).1
    exact ⟨u, hu.2, e, s1 u hu.1⟩
  · filter_upwards [hW, (continuous_adelicProj.tendsto' 1 1 metaplecticProjection_one).eventually a8] with j h1 h2 h3 z
    rw [key2 j h1, metaplecticProjection_mul, h2]
    have : (prH C M z * prH C M j).1.1 = (prH C M z).1.1 := by
      funext w; simp [← proj_real_component_eq, h3]
    rw [this]
  · filter_upwards [(Continuous.tendsto' (f := fun t : ∀ w, (C.re w).G => (((t, 1), 1) : AdelicMetaplecticGroup C M)) (by fun_prop)
      1 1 rfl).eventually hW] with t ht z
    have e : prH C M ((t, 1), 1) = ((fun w => (C.re w).pr (t w), 1), 1) :=
      Prod.ext (Prod.ext rfl (funext fun v => map_one _)) rfl
    rw [key2 _ ht, metaplecticProjection_mul, e, a7, Prod.fst_mul, Prod.fst_mul, mat_mul]
    push_cast
    rw [mul_assoc, mul_comm (β _ : ℂ)]; rfl
theorem K_unif {φ : AdelicMetaplecticGroup C M → ℂ} (h : GenFn C M φ) (x) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ u in 𝓝 (1 : AdelicMetaplecticGroup C M),
    ∀ k, ‖φ (x * lk C M k * u) - φ (x * lk C M k)‖ ≤ δ := by
  have c := genFn_cont h
  have gs : ∀ u, Gen fun w => φ (x * w * u) - φ (x * w) := fun u z w hz => by
    have a := gen_lt (GenFn.gen (genuine_rightTranslation h u)) x z w hz
    have b := gen_lt (GenFn.gen h) x z w hz
    simp only [rt] at a b ⊢
    rw [a, b, smul_sub]
  have cN := desc (Φ := fun (u : AdelicMetaplecticGroup C M) w => ‖φ (x * w * u) - φ (x * w)‖) (by fun_prop)
    fun k x y p => (gs k).norm_eq p
  filter_upwards [(isCompact_adelicMaximalCompact (S0 := S0) (n := n)).eventually_forall_of_forall_eventually
    (P := fun u y => ‖φ (x * liftH C M y * u) - φ (x * liftH C M y)‖ < δ) fun y _ =>
      cN.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)] with u hu k
  exact (hu k.1 k.2).le
theorem par_cont' {X : Type} [TopologicalSpace X] {g : X → AdelicMaximalCompactSubgroup (F := F) S0 n → ℂ} (hf : Continuous g.uncurry) :
    Continuous fun x => ∫ k, g x k ∂νK S0 n :=
  continuousOn_univ.1 (continuousOn_integral_of_compact_support isCompact_univ hf.continuousOn
    fun _ _ _ h => (h trivial).elim)
def eH (e h0 : AdelicMetaplecticGroup C M → ℂ) (y : AdelicMetaplecticGroup C M) : ℂ := ∫ k, e (lk C M k) * h0 ((lk C M k)⁻¹ * y) ∂νK S0 n
variable {e h0 : AdelicMetaplecticGroup C M → ℂ} {K : Set (GA F S0 n)}
theorem continuous_eH_integrand (ge : Gen e) (ce : Continuous e) (g0 : Gen h0) (c0 : Continuous h0) :
    Continuous fun p : AdelicMetaplecticGroup C M × AdelicMaximalCompactSubgroup (F := F) S0 n => e (lk C M p.2) * h0 ((lk C M p.2)⁻¹ * p.1) :=
  K_cont (a := fun _ => e) (b := fun y k => h0 (k⁻¹ * y)) (fun _ => ge) (fun y => gen_inv g0 y) (by fun_prop)
theorem prH_mem_KA_mul_of_ne_zero (s0 : ∀ z, h0 z ≠ 0 → prH C M z ∈ K) (k y) (hy : h0 ((lk C M k)⁻¹ * y) ≠ 0) :
    prH C M y ∈ AdelicMaximalCompactSp S0 n * K := ⟨_, k.2, _, s0 _ hy, by
  dsimp only; rw [metaplecticProjection_mul, metaplecticProjection_inv, prH_lk, mul_inv_cancel_left]⟩
theorem genFn_eH (ge : Gen e) (ce : Continuous e) (h : GenFn C M h0) : GenFn C M (eH e h0) := by
  have g0 := GenFn.gen h
  have gh : Gen (eH e h0) := fun z y hz => by
    rw [eH, eH, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun k => ?_)
    have := gen_lt g0 (lk C M k)⁻¹ z y hz
    dsimp only at this ⊢
    rw [this, smul_eq_mul]; ring
  have c : Continuous (eH e h0) := par_cont' (continuous_eH_integrand ge ce g0 (genFn_cont h))
  refine ⟨gh.isZ, fun x => by fun_prop, h.2.2.imp
    fun J0 => Exists.imp fun J hJ => ⟨hJ.1, hJ.2.1, hJ.2.2.1, fun k a b c => funext fun y => ?_⟩⟩
  refine integral_congr_ae (.of_forall fun k' => ?_)
  have := congrFun (hJ.2.2.2 k a b c) ((lk C M k')⁻¹ * y)
  rw [rt, mul_assoc] at this
  dsimp only
  rw [this]
theorem idempotentConv_left_mem_kType {du} (hf : Sec C M ρ du f) (ge : Gen e) (ce : Continuous e) (g0 : Gen h0) (c0 : Continuous h0)
    (lef : ∀ k, prH C M k ∈ AdelicMaximalCompactSp S0 n → (fun k' : MetaplecticMaximalCompact C M => e (k'.1⁻¹ * k)) ∈ 𝒯 f) (y) :
    (fun k' : MetaplecticMaximalCompact C M => eH e h0 (k'.1⁻¹ * y)) ∈ 𝒯 f := by
  have : (fun k' : MetaplecticMaximalCompact C M => eH e h0 (k'.1⁻¹ * y)) =
      fun k' => ∫ k, e (k'.1⁻¹ * lk C M k) * h0 ((lk C M k)⁻¹ * y) ∂νK S0 n := funext fun k' => by
    rw [← K_shift (a := fun w => e (k'.1⁻¹ * w)) (gen_lt ge _) (gen_inv g0 y) k'.2, eH]
    refine integral_congr_ae (.of_forall fun k => ?_)
    dsimp only
    rw [inv_mul_cancel_left, _root_.mul_inv_rev, mul_assoc]
  rw [this]
  refine T_int hf (g := fun k k' => e (k'.1⁻¹ * lk C M k) * h0 ((lk C M k)⁻¹ * y)) (fun k => ?_) fun k' =>
    cont_int _ (continuous_mul_genuine_maximalCompact (gen_lt ge _) (gen_inv g0 y) (by fun_prop) (by fun_prop))
  convert Submodule.smul_mem _ (h0 ((lk C M k)⁻¹ * y)) (lef _ (prH_lk_mem_KA k)) using 2 with k'
  exact mul_comm _ _
theorem eH_eventually_eq_contDiff (ge : Gen e) (ce : Continuous e) {s : AdelicMetaplecticGroup C M → ℂ} (gs : Gen s) (cs : Continuous s)
    {η : RealPlaceMatrixEntries F n → ℝ} {β : GA F S0 n → ℝ} (sη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (cβ : Continuous β)
    (smo : ∀ᶠ t in 𝓝 (1 : ∀ w, (C.re w).G), ∀ z, h0 (z * ((t, 1), 1)) =
      s z * β (prH C M z) * η (realPlaceMatrixMul (mat (prH C M z).1.1) fun w i j => ((C.re w).pr (t w)).val i j)) (x) :
    ∃ a : RealPlaceMatrixEntries F n → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a ∧ ∀ᶠ y in 𝓝 (1 : ∀ w, (C.re w).G),
      eH e h0 (x * ((y, 1), 1)) = a fun w i j => ((C.re w).pr (y w)).val i j := by
  have c1 : Continuous fun k : AdelicMaximalCompactSubgroup (F := F) S0 n => (k.1⁻¹ * prH C M x : GA F S0 n) := by fun_prop
  have cp : Continuous fun k : AdelicMaximalCompactSubgroup (F := F) S0 n => ((e (lk C M k) * s ((lk C M k)⁻¹ * x) * β (k.1⁻¹ * prH C M x),
      mat (k.1⁻¹ * prH C M x).1.1) : ℂ × RealPlaceMatrixEntries F n) :=
    ((continuous_mul_genuine_maximalCompact ge (gen_inv gs x) ce (by fun_prop)).mul (Complex.continuous_ofReal.comp (cβ.comp c1))).prodMk
      (mat_emb.continuous.comp (continuous_fst.comp (continuous_fst.comp c1)))
  have sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : (ℂ × RealPlaceMatrixEntries F n) × RealPlaceMatrixEntries F n =>
      q.1.1 * (η (realPlaceMatrixMul q.1.2 q.2) : ℂ) :=
    (contDiff_fst.comp contDiff_fst).mul (Complex.ofRealCLM.contDiff.comp (sη.comp (by unfold realPlaceMatrixMul; fun_prop)))
  refine ⟨_, contDiff_infty.2 fun N => par_smooth (νK S0 n) cp N ℂ _ (contDiff_infty.1 sm N), ?_⟩
  filter_upwards [smo] with y hy
  refine integral_congr_ae (.of_forall fun k => ?_)
  dsimp only
  rw [← mul_assoc (lk C M k)⁻¹, hy, metaplecticProjection_mul, metaplecticProjection_inv, prH_lk]
  ring
theorem rightConv_idempotentConv_eq_integral (ge : Gen e) (ce : Continuous e) (g0 : Gen h0) (c0 : Continuous h0) (hK : IsCompact K)
    (s0 : ∀ z, h0 z ≠ 0 → prH C M z ∈ K) {φ} (hφ : GenFn C M φ) (x) :
    Integrable (fun k => e (lk C M k) * Rop m.μ h0 φ (x * lk C M k)) (νK S0 n) ∧
    Rop m.μ (eH e h0) φ x = ∫ k, e (lk C M k) * Rop m.μ h0 φ (x * lk C M k) ∂νK S0 n := by
  have := m.haar
  have gφ := GenFn.gen hφ
  have cφ := genFn_cont hφ
  have c3 : Continuous fun p : AdelicMaximalCompactSubgroup (F := F) S0 n × GA F S0 n => e (lk C M p.1) *
      h0 ((lk C M p.1)⁻¹ * liftH C M p.2) * φ (x * liftH C M p.2) :=
    desc (Φ := fun k y => e (lk C M k) * h0 ((lk C M k)⁻¹ * y) * φ (x * y))
      (((continuous_eH_integrand ge ce g0 c0).comp continuous_swap).mul (by fun_prop)) fun k a b p => by
        rw [mul_assoc, mul_assoc, (gen_lt g0 _).mul_eq (gen_lt gφ _) p]
  have i3 : Integrable (fun p : AdelicMaximalCompactSubgroup (F := F) S0 n × GA F S0 n => e (lk C M p.1) *
      h0 ((lk C M p.1)⁻¹ * liftH C M p.2) * φ (x * liftH C M p.2)) ((νK S0 n).prod m.μ) :=
    c3.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_univ.prod (isCompact_adelicMaximalCompact.mul hK))
      fun p hp => by
        rw [not_not.1 (mt (prH_mem_KA_mul_of_ne_zero s0 p.1 _) fun h => hp ⟨trivial, by rwa [metaplecticProjection_lift] at h⟩), mul_zero, zero_mul])
  have e0 : ∀ k, ∫ y, e (lk C M k) * h0 ((lk C M k)⁻¹ * liftH C M y) * φ (x * liftH C M y) ∂m.μ =
      e (lk C M k) * Rop m.μ h0 φ (x * lk C M k) := fun k => by
    rw [R_shift g0 gφ, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ => mul_assoc _ _ _)
  refine ⟨i3.integral_prod_left.congr (.of_forall e0), ?_⟩
  rw [← funext e0, integral_integral_swap i3, Rop]
  exact integral_congr_ae (.of_forall fun y => (integral_mul_const _ _).symm)
theorem R0_near {s : AdelicMetaplecticGroup C M → ℂ} {B : GA F S0 n → ℝ} (hh0 : ∀ z, h0 z = s z * B (prH C M z)) (g0 : Gen h0)
    (c0 : Continuous h0) (hK : IsCompact K) (s0 : ∀ z, h0 z ≠ 0 → prH C M z ∈ K) (B0 : ∀ g, 0 ≤ B g)
    (Bi : Integrable B m.μ) {φ} (hφ : GenFn C M φ) (x) {δ : ℝ}
    (BU : ∀ y, B (prH C M y) ≠ 0 → ∃ u, ‖φ (x * u) - φ x‖ ≤ δ ∧ prH C M u = prH C M y ∧ s u = 1) :
    ‖Rop m.μ h0 φ x - (∫ g, B g ∂m.μ : ℝ) * φ x‖ ≤ δ * ∫ g, B g ∂m.μ := by
  have := m.haar
  have gφ := GenFn.gen hφ
  have cφ := genFn_cont hφ
  have i5 : Integrable (fun y => h0 (liftH C M y) * φ (x * liftH C M y)) m.μ :=
    ((desc (T := Unit) (Φ := fun _ y => h0 y * φ (x * y)) (by fun_prop) fun _ a b p =>
      g0.mul_eq (gen_lt gφ _) p).comp (Continuous.prodMk_right ())).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun y hy => by
        simp [not_not.1 (mt (s0 (liftH C M y)) (by rwa [metaplecticProjection_lift]))])
  have i6 : Integrable (fun y => (B y : ℂ) * φ x) m.μ := Bi.ofReal.mul_const _
  rw [← integral_complex_ofReal, ← integral_mul_const, Rop, ← integral_sub i5 i6,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (Bi.const_mul _) (.of_forall fun y => ?_)
  by_cases hy : B y = 0
  · simp [hh0, metaplecticProjection_lift, hy]
  · obtain ⟨u, hu, p, su⟩ := BU (liftH C M y) (by rwa [metaplecticProjection_lift])
    rw [g0.mul_eq (gen_lt gφ _) p.symm, hh0, su, p, metaplecticProjection_lift, one_mul, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (B0 y), mul_comm]
    exact mul_le_mul_of_nonneg_right hu (B0 y)
theorem approx (hn : 1 ≤ n) {du} (hf : Sec C M ρ du f) {ι : Type} (t : Finset ι) (φ : ι → AdelicMetaplecticGroup C M → ℂ)
    (x : ι → AdelicMetaplecticGroup C M) (hφ : ∀ i, φ i ∈ 𝒢 f) {δ : ℝ} (hδ : 0 < δ) : ∃ (h : AdelicMetaplecticGroup C M → ℂ) (I : ℝ), IsTest f h ∧ 0 < I ∧
    ∀ i ∈ t, ‖Rop m.μ h (φ i) (x i) - I * φ i (x i)‖ ≤ δ * I := by
  have := m.haar
  obtain ⟨e, ge, ce, rep, lef⟩ := exists_idem hf
  have cen : Continuous fun k : AdelicMaximalCompactSubgroup (F := F) S0 n => ‖e (lk C M k)‖ := ((continuous_mul_genuine_maximalCompact ge ge ce ce).norm.sqrt).congr
    fun k => by rw [norm_mul, Real.sqrt_mul_self (norm_nonneg _)]
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ k, ‖e (lk C M k)‖ ∂νK S0 n + 1 := ⟨_, rfl⟩
  have A0 : 0 < A := hA ▸ add_pos_of_nonneg_of_pos (integral_nonneg fun _ => norm_nonneg _) one_pos
  obtain ⟨s, η, β, B, K, gs, cs, sη, cβ, cB, B0, B1, hK, BK, BU, lev, smo⟩ := exists_h0 hn
    ((eventually_all_finset t).2 fun i _ => K_unif (hφ i).1 (x i) (δ := δ / A) (by positivity))
  obtain ⟨h0, hh0⟩ : ∃ h0 : AdelicMetaplecticGroup C M → ℂ, ∀ z, h0 z = s z * B (prH C M z) := ⟨_, fun _ => rfl⟩
  have cp := continuous_adelicProj (C := C) (M := M)
  have g0 : Gen h0 := fun z y hz => by rw [hh0, hh0, gs z y hz, metaplecticProjection_mul, hz, one_mul, smul_mul_assoc]
  have c0 : Continuous h0 := by rw [funext hh0]; fun_prop
  have s0 : ∀ z, h0 z ≠ 0 → prH C M z ∈ K := fun z hz => BK _ fun h => hz (by simp [hh0, h])
  have G0 : GenFn C M h0 := genFn_of g0 c0 (lev.mono fun j hj h1 => funext fun z => by
    rw [rt, hh0, hh0]; exact hj h1 z)
  have Bc : HasCompactSupport B := HasCompactSupport.intro hK fun y hy => not_not.1 (mt (BK y) hy)
  have Bi : Integrable B m.μ := cB.integrable_of_hasCompactSupport Bc
  refine ⟨eH e h0, ∫ g, B g ∂m.μ, ⟨genFn_eH ge ce G0, ⟨_, isCompact_adelicMaximalCompact.mul hK, fun y hy => ?_⟩,
    eH_eventually_eq_contDiff ge ce gs cs sη cβ (smo.mono fun t ht z => (hh0 _).trans (ht z)), idempotentConv_left_mem_kType hf ge ce g0 c0 lef⟩,
    cB.integral_pos_of_hasCompactSupport_nonneg_nonzero Bc B0 (x := 1) (by rw [B1]; exact one_ne_zero),
    fun i hi => ?_⟩
  · by_contra hn
    exact hy (by simp [eH, fun k => not_not.1 (mt (prH_mem_KA_mul_of_ne_zero s0 k y) hn)])
  have gφ := GenFn.gen (hφ i).1
  have cφ := genFn_cont (hφ i).1
  obtain ⟨i4, e1⟩ := rightConv_idempotentConv_eq_integral (m := m) ge ce g0 c0 hK s0 (hφ i).1 (x i)
  have e2 := fun k => R0_near hh0 g0 c0 hK s0 B0 Bi (hφ i).1 (x i * lk C M k) (δ := δ / A) fun y hy =>
    let ⟨u, a, b⟩ := BU y hy; ⟨u, a i hi k, b⟩
  have I0 : 0 ≤ ∫ g, B g ∂m.μ := integral_nonneg B0
  rw [e1, ← rep (φ i) (x i) ((hφ i).2 _), ← integral_const_mul, ← integral_sub i4
    ((cont_int _ (continuous_mul_genuine_maximalCompact ge (gen_lt gφ _) ce (by fun_prop))).const_mul _)]
  refine (norm_integral_le_of_norm_le ((cont_int _ cen).mul_const (δ / A * ∫ g, B g ∂m.μ))
    (.of_forall fun k => ?_)).trans ?_
  · rw [mul_left_comm, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (e2 k) (norm_nonneg _)
  · rw [integral_mul_const, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ I0
    rw [← mul_div_assoc, div_le_iff₀ A0, mul_comm δ, hA]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
omit [NeZero n] in
theorem inApprox (hd : AutomorphicSpaceFiniteDimensional m l ε) : InApprox m l ε := by
  intro ρ hρ du f hf S s₀
  have : NeZero n := ⟨by have := S.hn; omega⟩
  have := hd ρ hρ du f hf S
  set d := dataOf m l ε ρ f S
  let L : ℂ → (AdelicMetaplecticGroup C M → ℂ) →ₗ[ℂ] (AdelicMetaplecticGroup C M → ℂ) := fun s => ⟨⟨d.flatSection s, Data.flatSection_add s⟩, Data.flatSection_smul s⟩
  let V := d.𝒲.map (L s₀) ⊔ d.𝒲.map (L (-s₀))
  have WG : ∀ s, d.𝒲.map (L s) ≤ 𝒢 f := fun s => by
    rintro _ ⟨w, hw, rfl⟩
    exact mul_heightFunction_mem_ambientSpace (b := fun t => Complex.exp (s * t)) (by fun_prop)
      (W_ind (P := (· ∈ 𝒢 f)) (fun _ _ => W_G) (fun _ _ => add_mem) hw)
  have VG : V ≤ 𝒢 f := sup_le (WG _) (WG _)
  obtain ⟨t, δ, hδ, ht⟩ := inj_of_close V
  obtain ⟨h, I, hh, I0, hI⟩ := approx (m := m) S.hn hf t (fun p => p.1.1) (fun p => p.2) (fun p => VG p.1.2) hδ
  have I1 : (I : ℂ) ≠ 0 := by exact_mod_cast I0.ne'
  have inj := ht ⟨⟨fun φ => (I : ℂ)⁻¹ • Rop m.μ h φ.1, fun a b => by
    rw [Submodule.coe_add, R_add hh (VG a.2).1 (VG b.2).1, smul_add]⟩, fun c a => by
    simp only [Submodule.coe_smul, R_smul, RingHom.id_apply]; rw [smul_comm]⟩ fun p hp => by
      have := hI p hp
      change ‖(I : ℂ)⁻¹ * Rop m.μ h p.1.1 p.2 - p.1.1 p.2‖ ≤ δ
      rw [← inv_mul_cancel_left₀ I1 (p.1.1 p.2), ← mul_sub, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg I0.le, inv_mul_le_iff₀ I0, mul_comm I δ]
      exact this
  have fin : ∀ s w, L s w ∈ V → Rop m.μ h (d.flatSection s w) = 0 → w = 0 := fun s w hw h0 => by
    have := congrArg (fun v : V => d.flatSection (-s) v.1) (inj ⟨_, hw⟩ (by
      change (I : ℂ)⁻¹ • Rop m.μ h (d.flatSection s w) = 0
      rw [h0, smul_zero]))
    change d.flatSection (-s) (d.flatSection s w) = L (-s) 0 at this
    rwa [Data.flatSection_flatSection, neg_add_cancel, Data.flatSection_zero, map_zero] at this
  exact ⟨⟨h, hh⟩, fun w hw h0 => h0.elim (fin _ w (Submodule.mem_sup_left ⟨w, hw, rfl⟩))
    (fin _ w (Submodule.mem_sup_right ⟨w, hw, rfl⟩))⟩
end EisensteinContinuation.D
end
end
