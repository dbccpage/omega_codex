import Gln.ArtinConjecture.AllFieldsProofs.HarmonicAnalysis.LocalFourierInversion.AdditiveCharacter
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology MeasureTheory
open scoped Classical Pointwise

namespace ArtinAllFieldsLemmas.LocalFourierInversion
variable {K : Type} [Field K] [NumberField K] (w : ArtinSoluble.Z.K.Pl K)
local notation3 "Kw" => HeightOneSpectrum.adicCompletion K w
local notation3 "Og" => Subring.toAddSubgroup (ValuationSubring.toSubring (HeightOneSpectrum.adicCompletionIntegers K w))

local instance msK : MeasurableSpace Kw := borel _
local instance bsK : BorelSpace Kw := ⟨rfl⟩

theorem isOpen_localIntegerGroup : IsOpen (Og : Set Kw) := Valued.isOpen_valuationSubring Kw

theorem isCompact_localIntegerGroup : IsCompact (Og : Set Kw) :=
  isCompact_iff_compactSpace.2 (inferInstanceAs (CompactSpace (w.adicCompletionIntegers K : Set Kw)))

instance lcK : LocallyCompactSpace Kw :=
  (isCompact_localIntegerGroup w).locallyCompactSpace_of_mem_nhds_of_addGroup ((isOpen_localIntegerGroup w).mem_nhds (zero_mem _))

def mu : Measure Kw :=
  .addHaarMeasure ⟨⟨(Og : Set Kw), isCompact_localIntegerGroup w⟩, 0, (isOpen_localIntegerGroup w).interior_eq.ge (zero_mem _)⟩

instance muHaar : (mu w).IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure _

def I (h : Kw → ℂ) : ℂ := ∫ x, h x ∂(mu w)

variable {w}

theorem integrable {h : Kw → ℂ} (s : ArtinAllFieldsProofs.Z.IsLocalSchwartz w h) : Integrable h (mu w) :=
  s.1.continuous.integrable_of_hasCompactSupport s.2

theorem I_sum {ι : Type} (S : Finset ι) {f : ι → Kw → ℂ} (s : ∀ i ∈ S, ArtinAllFieldsProofs.Z.IsLocalSchwartz w (f i)) :
    I w (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, I w (f i) :=
  integral_finsetSum _ fun i hi => integrable (s i hi)

theorem I_mul (c : ℂ) (h : Kw → ℂ) : I w (fun x => c * h x) = c * I w h := integral_const_mul c _

theorem I_trans (y : Kw) (h : Kw → ℂ) : I w (fun x => h (x + y)) = I w h := integral_add_right_eq_self h y

theorem localSchwartz_mul_locallyConstant {h g : Kw → ℂ} (s : ArtinAllFieldsProofs.Z.IsLocalSchwartz w h) (l : IsLocallyConstant g) : ArtinAllFieldsProofs.Z.IsLocalSchwartz w (fun x => h x * g x) :=
  ⟨s.1.comp₂ l (· * ·), s.2.mul_right⟩

theorem localSchwartz_finset_sum {ι : Type} (S : Finset ι) {f : ι → Kw → ℂ} (s : ∀ i ∈ S, ArtinAllFieldsProofs.Z.IsLocalSchwartz w (f i)) :
    ArtinAllFieldsProofs.Z.IsLocalSchwartz w (fun x => ∑ i ∈ S, f i x) := by
  induction S using Finset.induction with
  | empty => simpa using ⟨IsLocallyConstant.const (0 : ℂ), HasCompactSupport.zero⟩
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨(s i (Finset.mem_insert_self i S)).1.comp₂ (ih fun j hj => s j (Finset.mem_insert_of_mem hj)).1 (· + ·),
      (s i (Finset.mem_insert_self i S)).2.add (ih fun j hj => s j (Finset.mem_insert_of_mem hj)).2⟩

theorem localSchwartz_indicator_of_isClopen {S : Set Kw} (o : IsClopen S) (c : IsCompact S) : ArtinAllFieldsProofs.Z.IsLocalSchwartz w (S.indicator 1) :=
  ⟨(LocallyConstant.charFn ℂ o).2, .intro c fun _ n => Set.indicator_of_notMem n _⟩

theorem localSchwartz_comp_sub {h : Kw → ℂ} (s : ArtinAllFieldsProofs.Z.IsLocalSchwartz w h) (r : Kw) : ArtinAllFieldsProofs.Z.IsLocalSchwartz w (fun x => h (x - r)) := by
  simp only [sub_eq_add_neg]
  exact ⟨s.1.comp_continuous (continuous_add_const _), s.2.comp_homeomorph (Homeomorph.addRight (-r))⟩

theorem localSchwartz_comp_inv_mul {h : Kw → ℂ} (s : ArtinAllFieldsProofs.Z.IsLocalSchwartz w h) {a : Kw} (ha : a ≠ 0) : ArtinAllFieldsProofs.Z.IsLocalSchwartz w (fun x => h (a⁻¹ * x)) :=
  ⟨s.1.comp_continuous (continuous_const_mul _), s.2.comp_homeomorph (Homeomorph.mulLeft₀ a⁻¹ (inv_ne_zero ha))⟩

variable (w) in
def ball (a : Kw) : AddSubgroup Kw := (Og).comap (AddMonoidHom.mulLeft a⁻¹)

theorem mem_ball {a x : Kw} : x ∈ ball w a ↔ Valued.v (a⁻¹ * x) ≤ 1 := Iff.rfl

theorem ball_open (a : Kw) : IsOpen (ball w a : Set Kw) := (isOpen_localIntegerGroup w).preimage (continuous_const_mul a⁻¹)

theorem ball_clopen (a : Kw) : IsClopen (ball w a : Set Kw) := ⟨(ball w a).isClosed_of_isOpen (ball_open a), ball_open a⟩

theorem ball_compact {a : Kw} (ha : a ≠ 0) : IsCompact (ball w a : Set Kw) :=
  (Homeomorph.mulLeft₀ a⁻¹ (inv_ne_zero ha)).isCompact_preimage.2 (isCompact_localIntegerGroup w)

variable (w) in
def one (a : Kw) : Kw → ℂ := (ball w a : Set Kw).indicator 1

theorem one_apply (a x : Kw) : one w a x = if Valued.v (a⁻¹ * x) ≤ 1 then 1 else 0 :=
  (Set.indicator_apply _ _ _).trans (if_congr mem_ball rfl rfl)

theorem localSchwartz_one_of_ne_zero {a : Kw} (ha : a ≠ 0) : ArtinAllFieldsProofs.Z.IsLocalSchwartz w (one w a) := localSchwartz_indicator_of_isClopen (ball_clopen a) (ball_compact ha)

theorem decomp {h : Kw → ℂ} (s : ArtinAllFieldsProofs.Z.IsLocalSchwartz w h) {Λ : AddSubgroup Kw} (o : IsOpen (Λ : Set Kw))
    (inv : ∀ x, ∀ y ∈ Λ, h (x + y) = h x) : ∃ S : Finset (Kw ⧸ Λ), (∑ᶠ q : Kw ⧸ Λ, h q.out) = ∑ q ∈ S, h q.out ∧
      ∀ x, h x = ∑ q ∈ S, h q.out * (Λ : Set Kw).indicator 1 (x - q.out) := by
  have := QuotientAddGroup.discreteTopology o
  have out (x : Kw) : h (x : Kw ⧸ Λ).out = h x := by
    obtain ⟨y, e⟩ := QuotientAddGroup.mk_out_eq_add Λ x
    rw [e, inv _ _ y.2]
  have fin : (Function.support fun x : Kw ⧸ Λ => h x.out).Finite :=
    (IsCompact.image s.2 (QuotientAddGroup.continuous_mk (N := Λ))).finite_of_discrete.subset fun x n => ⟨x.out, subset_closure n, x.out_eq'⟩
  refine ⟨fin.toFinset, finsum_eq_sum _ fin, fun x => ?_⟩
  have m (q : Kw ⧸ Λ) : x - q.out ∈ Λ ↔ q = (x : Kw ⧸ Λ) := by
    conv_rhs => rw [← QuotientAddGroup.out_eq' q]
    rw [QuotientAddGroup.eq, sub_eq_neg_add]
  simp only [Set.indicator_apply, SetLike.mem_coe, m, Pi.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Set.Finite.mem_toFinset, Function.mem_support, out]
  split_ifs with n
  · rfl
  · exact not_not.1 n

theorem riemann {h : Kw → ℂ} (s : ArtinAllFieldsProofs.Z.IsLocalSchwartz w h) {Λ : AddSubgroup Kw} (o : IsOpen (Λ : Set Kw))
    (c : IsCompact (Λ : Set Kw)) (inv : ∀ x, ∀ y ∈ Λ, h (x + y) = h x) {a : Kw} (ha : a ≠ 0) :
    I w (fun x => h (a⁻¹ * x)) = (∑ᶠ q : Kw ⧸ Λ, h q.out) * I w (fun x => (Λ : Set Kw).indicator 1 (a⁻¹ * x)) := by
  obtain ⟨S, e1, e2⟩ := decomp s o inv
  have si := localSchwartz_indicator_of_isClopen ⟨Λ.isClosed_of_isOpen o, o⟩ c
  rw [e1, Finset.sum_mul, funext fun x => e2 (a⁻¹ * x)]
  rw [I_sum _ fun q _ => ?_]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [I_mul, ← I_trans (-(a * q.out)) fun x => (Λ : Set Kw).indicator 1 (a⁻¹ * x)]
    congr 2 with x
    rw [mul_add, mul_neg, inv_mul_cancel_left₀ ha, sub_eq_add_neg]
  · exact ⟨(localSchwartz_comp_inv_mul (localSchwartz_comp_sub si q.out) ha).1.comp (h q.out * ·), (localSchwartz_comp_inv_mul (localSchwartz_comp_sub si q.out) ha).2.mul_left⟩

theorem finsum_one_indicator {Λ : AddSubgroup Kw} (le : Λ ≤ Og) :
    (∑ᶠ q : Kw ⧸ Λ, (Og : Set Kw).indicator (1 : Kw → ℂ) q.out) = (Λ.relIndex Og : ℂ) := by
  let Q := (Og).map (QuotientAddGroup.mk' Λ)
  have e (q : Kw ⧸ Λ) : (Og : Set Kw).indicator (1 : Kw → ℂ) q.out = (Q : Set (Kw ⧸ Λ)).indicator (fun _ => 1) q := by
    have h : (q.out ∈ Og) ↔ q ∈ Q := by
      conv_lhs => rw [← AddSubgroup.comap_map_eq_self (f := QuotientAddGroup.mk' Λ) (H := Og) (by simpa using le)]
      rw [AddSubgroup.mem_comap, QuotientAddGroup.mk'_apply, QuotientAddGroup.out_eq']
    simp only [Set.indicator_apply, Pi.one_apply, SetLike.mem_coe]
    exact if_congr h rfl rfl
  have r : Λ.relIndex Og = Nat.card Q := by rw [← AddSubgroup.relIndex_ker, QuotientAddGroup.ker_mk']
  have c (α : Type) : ∑ᶠ _ : α, (1 : ℂ) = Nat.card α := by
    cases fintypeOrInfinite α
    · simp [finsum_eq_sum_of_fintype]
    · rw [finsum_of_infinite_support (by simpa [Function.support] using Set.infinite_univ)]; simp
  rw [finsum_congr e, ← finsum_mem_def, ← finsum_set_coe_eq_finsum_mem, c, r]; rfl

theorem exists_period {h : Kw → ℂ} (s : ArtinAllFieldsProofs.Z.IsLocalSchwartz w h) :
    ∃ Λ ≤ Og, IsOpen (Λ : Set Kw) ∧ ∀ x, ∀ y ∈ Λ, h (x + y) = h x := by
  let P : AddSubgroup Kw := ⟨⟨⟨{y | h.Periodic y}, Function.Periodic.add_period⟩, Function.periodic_with_period_zero h⟩, Function.Periodic.neg⟩
  refine ⟨Og ⊓ P, inf_le_left, (isOpen_localIntegerGroup w).inter (P.isOpen_of_mem_nhds (g := 0) ?_), fun x y m => m.2 x⟩
  have u : ∀ᶠ y in 𝓝 (0 : Kw), ∀ x ∈ tsupport h, h (x + y) = h (x + 0) :=
    IsCompact.eventually_forall_of_forall_eventually s.2 fun x _ => by
      have l : IsLocallyConstant fun z : Kw × Kw => h (z.2 + z.1) := s.1.comp_continuous (continuous_snd.add continuous_fst)
      have l' : IsLocallyConstant fun z : Kw × Kw => h (z.2 + 0) := s.1.comp_continuous (continuous_snd.add continuous_const)
      filter_upwards [l.eventually_eq (0, x), l'.eventually_eq (0, x)] with z p q using p.trans q.symm
  filter_upwards [u, (continuous_neg.tendsto' 0 0 neg_zero).eventually u] with y a b x
  by_cases p : x ∈ tsupport h
  · simpa using a x p
  by_cases q : x + y ∈ tsupport h
  · simpa using (b _ q).symm
  rw [image_eq_zero_of_notMem_tsupport p, image_eq_zero_of_notMem_tsupport q]

theorem exists_ball {h : Kw → ℂ} (s : ArtinAllFieldsProofs.Z.IsLocalSchwartz w h) :
    ∃ a : Kw, a ≠ 0 ∧ ∀ x, ∀ y ∈ ball w a, h (x + y) = h x := by
  obtain ⟨Λ, -, o, inv⟩ := exists_period s
  have E : ∀ᶠ a in 𝓝 (0 : Kw), ∀ y ∈ (Og : Set Kw), a * y ∈ Λ :=
    (isCompact_localIntegerGroup w).eventually_forall_of_forall_eventually fun y _ =>
      continuous_mul.tendsto' ((0 : Kw), y) 0 (zero_mul _) (o.mem_nhds Λ.zero_mem)
  obtain ⟨r, hr, r0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  obtain ⟨j, hj⟩ := ((ArtinSoluble.Z.K.Ad.tendsto_pow hr).eventually E).exists
  have ne : algebraMap K Kw ((r ^ j : 𝓞 K) : K) ≠ 0 := by simp [r0]
  refine ⟨_, ne, fun x y hy => inv x y ?_⟩
  have := hj _ hy
  simpa only [AddMonoidHom.coe_mulLeft, mul_inv_cancel_left₀ ne] using this

theorem I_one : I w ((Og : Set Kw).indicator 1) = 1 := by
  show ∫ x, (Og : Set Kw).indicator (fun _ => (1 : ℂ)) x ∂(mu w) = 1
  rw [integral_indicator_const _ (isOpen_localIntegerGroup w).measurableSet, Measure.real,
    show mu w (Og : Set Kw) = 1 from Measure.addHaarMeasure_self]
  simp

theorem ind_inv (x : Kw) {y : Kw} (hy : y ∈ Og) :
    (Og : Set Kw).indicator (1 : Kw → ℂ) (x + y) = (Og : Set Kw).indicator 1 x := by
  simp only [Set.indicator_apply, SetLike.mem_coe]
  exact if_congr (add_mem_cancel_right hy) rfl rfl

theorem index_mul {Λ : AddSubgroup Kw} (o : IsOpen (Λ : Set Kw)) (le : Λ ≤ Og) {a : Kw} (ha : a ≠ 0) :
    I w (one w a) = (Λ.relIndex Og : ℂ) * I w (fun x => (Λ : Set Kw).indicator 1 (a⁻¹ * x)) := by
  rw [← finsum_one_indicator le, ← riemann (localSchwartz_indicator_of_isClopen ⟨(Og).isClosed_of_isOpen (isOpen_localIntegerGroup w), isOpen_localIntegerGroup w⟩ (isCompact_localIntegerGroup w)) o
    ((isCompact_localIntegerGroup w).of_isClosed_subset (Λ.isClosed_of_isOpen o) le) (fun x y hy => ind_inv x (le hy)) ha]
  rfl

theorem index_ball {Λ : AddSubgroup Kw} (o : IsOpen (Λ : Set Kw)) (le : Λ ≤ Og) :
    (Λ.relIndex Og : ℂ) * I w ((Λ : Set Kw).indicator 1) = 1 := by
  have := index_mul o le (one_ne_zero' Kw)
  simp only [inv_one, one_mul] at this
  rw [← this]
  refine Eq.trans (congrArg (I w) (funext fun x => ?_)) I_one
  simp [one, ball, Set.indicator_apply]

theorem mean_eq {h : Kw → ℂ} (s : ArtinAllFieldsProofs.Z.IsLocalSchwartz w h) : ArtinAllFieldsProofs.Z.mean w h = I w h := by
  have key : ∀ Λ : AddSubgroup Kw, IsOpen (Λ : Set Kw) → Λ ≤ (w.adicCompletionIntegers K).toAddSubgroup →
      (∀ x, ∀ y ∈ Λ, h (x + y) = h x) →
      (Λ.relIndex (w.adicCompletionIntegers K).toAddSubgroup : ℂ) * I w h = ∑ᶠ x : Kw ⧸ Λ, h x.out := fun Λ o le inv => by
    have := riemann s o ((isCompact_localIntegerGroup w).of_isClosed_subset (Λ.isClosed_of_isOpen o) le) inv (one_ne_zero' Kw)
    simp only [inv_one, one_mul] at this
    rw [this, mul_left_comm]
    exact (congrArg _ (index_ball o le)).trans (mul_one _)
  obtain ⟨Λ, le, o, inv⟩ := exists_period s
  have spec := Classical.epsilon_spec (p := fun c : ℂ => ∀ Λ : AddSubgroup Kw, IsOpen (Λ : Set Kw) →
    Λ ≤ (w.adicCompletionIntegers K).toAddSubgroup → (∀ x, ∀ y ∈ Λ, h (x + y) = h x) →
    (Λ.relIndex (w.adicCompletionIntegers K).toAddSubgroup : ℂ) * c = ∑ᶠ x : Kw ⧸ Λ, h x.out) ⟨_, key⟩
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (index_ball o le)) ((spec Λ o le inv).trans (key Λ o le inv).symm)

theorem scale {h : Kw → ℂ} (s : ArtinAllFieldsProofs.Z.IsLocalSchwartz w h) {a : Kw} (ha : a ≠ 0) :
    I w (fun x => h (a⁻¹ * x)) = I w (one w a) * I w h := by
  obtain ⟨Λ, le, o, inv⟩ := exists_period s
  have c := (isCompact_localIntegerGroup w).of_isClosed_subset (Λ.isClosed_of_isOpen o) le
  have h1 := riemann s o c inv (one_ne_zero' Kw)
  simp only [inv_one, one_mul] at h1
  rw [riemann s o c inv ha, h1, index_mul o le ha]
  linear_combination -((∑ᶠ q : Kw ⧸ Λ, h q.out) * I w (fun x => (Λ : Set Kw).indicator 1 (a⁻¹ * x))) * index_ball o le

theorem one_mul_one {a b : Kw} (ha : a ≠ 0) (hb : b ≠ 0) : I w (one w (a * b)) = I w (one w a) * I w (one w b) := by
  rw [← scale (localSchwartz_one_of_ne_zero hb) ha]
  congr 1 with x
  simp only [one_apply, mul_inv, mul_assoc, mul_left_comm]

theorem one_one : I w (one w 1) = 1 := by
  refine Eq.trans (congrArg (I w) (funext fun x => ?_)) I_one
  simp [one, ball, Set.indicator_apply]

theorem key {D : Kw} (hD : ∀ u : Kw, (∀ x : Kw, Valued.v x ≤ 1 → chi w (u * x) = 1) ↔ Valued.v (u * D) ≤ 1)
    {a : Kw} (ha : a ≠ 0) (u : Kw) :
    I w (fun x => one w a x * chi w (u * x)) = if Valued.v (u * a * D) ≤ 1 then I w (one w a) else 0 := by
  split_ifs with h
  · congr 1 with x
    rw [one_apply]
    split_ifs with m
    · have := (hD _).2 h _ m
      rw [mul_assoc u, mul_inv_cancel_left₀ ha] at this
      simp [this]
    · simp
  · rw [← hD] at h
    push Not at h
    obtain ⟨z, hz, ne⟩ := h
    have e : I w (fun x => one w a x * chi w (u * x)) = chi w (u * a * z) * I w (fun x => one w a x * chi w (u * x)) := by
      rw [← I_mul]
      refine (I_trans (a * z) _).symm.trans (congrArg (I w) (funext fun x => ?_))
      rw [one_apply, one_apply, mul_add u, AddChar.map_add_eq_mul, mul_add, inv_mul_cancel_left₀ ha, ← mul_assoc u a z]
      have m : Valued.v (a⁻¹ * x + z) ≤ 1 ↔ Valued.v (a⁻¹ * x) ≤ 1 := add_mem_cancel_right (H := Og) hz
      simp only [m]
      ring
    exact (mul_eq_zero.1 (show (chi w (u * a * z) - 1) * I w (fun x => one w a x * chi w (u * x)) = 0 by
      linear_combination -e)).resolve_left (sub_ne_zero.2 ne)

end ArtinAllFieldsLemmas.LocalFourierInversion
