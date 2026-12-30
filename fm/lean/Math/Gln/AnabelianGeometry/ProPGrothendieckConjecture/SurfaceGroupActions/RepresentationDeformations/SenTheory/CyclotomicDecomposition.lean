import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.Density

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter NormedSpace Polynomial
open scoped Topology
section
variable {p : ℕ} [hp : Fact p.Prime] {T : Subgroup (padicInertiaSubgroup p)} {γ : T}
theorem galois_rootOfUnity_eq_mul_pow (hγ : (cH γ : ℤ_[p]) = 1 + p) {j : ℕ} {μ : ℂ_[p]} (h : μ ^ p ^ j = 1) : galoisExtendCompletion γ.1.1 μ = μ * μ ^ p := by
  rw [galois_rootOfUnity_eq_pow (c := 1 + p) (by rw [hγ]; simp) h, pow_add, pow_one]
theorem norm_eq_one_of_pow_prime_pow_eq_one₂ {j : ℕ} {μ : ℂ_[p]} (h : μ ^ p ^ j = 1) : ‖μ‖ = 1 := AbsoluteGrothendieck.GaussFields.H1.af1_norm_root_one (pow_ne_zero _ hp.out.ne_zero) h
theorem norm_galois_sub_le_of_mem_cyclotomicLayer (hT : Tm T) (hγ : (cH γ : ℤ_[p]) = 1 + p) {l : ℕ} {x : ℂ_[p]} (h : x ∈ cyclotomicLayer₂ T (l + 1)) : ‖galoisExtendCompletion γ.1.1 x - x‖ ≤ (p : ℝ) ^ (-1 / (p : ℝ) ^ l) * ‖x‖ := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have p0 : (0 : ℝ) < p := by positivity
  have g1 : γ ∈ cyclotomicCongruenceSubgroup T (0 + 1) := mem_cyclotomicCongruenceSubgroup_iff.2 (by simpa using hT.2.2.2 _)
  rcases l with _ | l
  · rw [mem_cyclotomicLayer_iff.1 h _ g1, sub_self, norm_zero]; positivity
  obtain ⟨μ, hμ⟩ := exists_isPrimitiveRoot_prime_pow₄ (p := p) (l + 1 + 0 + 1)
  obtain ⟨S, a, e, ha⟩ := exists_orthogonal_expansion_primitiveRoot (m := 0) (d := l + 1) hT hμ h
  have n1 := norm_primitiveRoot_sub_one₂ hμ
  have π0 : μ - 1 ≠ 0 := by rw [← norm_ne_zero_iff, n1]; positivity
  set u := galoisExtendCompletion γ.1.1 (μ - 1) / (μ - 1) with hu
  have u1 : ‖u‖ = 1 := by rw [norm_div, norm_galoisExtendCompletion_apply, div_self (norm_ne_zero_iff.2 π0)]
  have u2 : ‖1 - u‖ = (p : ℝ) ^ (-1 / (p : ℝ) ^ (l + 1)) := by
    have : 1 - u = -(μ * (μ ^ p - 1)) / (μ - 1) := by
      rw [hu, map_sub, map_one, galois_rootOfUnity_eq_mul_pow hγ hμ.pow_eq_one]; field_simp; ring
    rw [this, norm_div, norm_neg, norm_mul, norm_eq_one_of_pow_prime_pow_eq_one₂ hμ.pow_eq_one, one_mul, n1, norm_primitiveRoot_sub_one₂ (k := l) (hμ.pow (pow_pos hp.out.pos _) (by ring)), ← Real.rpow_sub p0]
    congr 1
    have := (sub_pos.2 p1).ne'
    field_simp; ring
  have : galoisExtendCompletion γ.1.1 x - x = ∑ i ∈ S, -(1 - u ^ i) * (a i * (μ - 1) ^ i) := by
    rw [e, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := mem_cyclotomicLayer_iff.1 (ha i hi).1 γ g1
    rw [map_mul, map_pow, hi', hu, div_pow]
    field_simp; ring
  rw [this]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
  rw [norm_mul, norm_neg, ← u2]
  exact mul_le_mul (AbsoluteGrothendieck.GaussFields.H1.af1_norm_one_sub_pow_le u1.le i) (ha i hi).2.2 (norm_nonneg _) (norm_nonneg _)
variable (T) in
def cyclotomicKernelFixedField : Subfield ℂ_[p] := FixedPoints.subfield ((inertiaCyclotomicChar p).comp T.subtype).ker ℂ_[p]
theorem mem_cyclotomicKernelFixedField_iff {x : ℂ_[p]} : x ∈ cyclotomicKernelFixedField T ↔ x ∈ Lw T := ⟨fun h s hs => h ⟨s, hs⟩, fun h s => h s.1 s.2⟩
theorem cyclotomicLayer_le_cyclotomicKernelFixedField {m : ℕ} : cyclotomicLayer₂ T m ≤ cyclotomicKernelFixedField T := fun _ hx => mem_cyclotomicKernelFixedField_iff.2 fun s hs => mem_cyclotomicLayer_iff_mem_level.1 hx s (by simp [hs])
theorem isClosed_fixedPoints_subfield (U : Subgroup T) : IsClosed (FixedPoints.subfield U ℂ_[p] : Set ℂ_[p]) := by
  have : (FixedPoints.subfield U ℂ_[p] : Set ℂ_[p]) = ⋂ s : U, {x | galoisExtendCompletion s.1.1.1 x = x} := Set.ext fun x => by rw [Set.mem_iInter]; rfl
  rw [this]
  exact isClosed_iInter fun s => isClosed_eq (galoisExtendCompletion_continuous _) continuous_id
theorem isUltrametricDist_prod_padicComplex : IsUltrametricDist (ℂ_[p] × ℂ_[p]) := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b =>
  max_le ((IsUltrametricDist.norm_add_le_max a.1 b.1).trans (max_le_max (norm_fst_le a) (norm_fst_le b)))
    ((IsUltrametricDist.norm_add_le_max a.2 b.2).trans (max_le_max (norm_snd_le a) (norm_snd_le b)))
attribute [local instance] isUltrametricDist_prod_padicComplex
variable (T) in
def layerProdKernelFixedField (m : ℕ) : AddSubgroup (ℂ_[p] × ℂ_[p]) := (cyclotomicLayer₂ T m).toAddSubgroup.prod (cyclotomicKernelFixedField T).toAddSubgroup
variable (γ) in
def addGaloisDifferenceHom : ℂ_[p] × ℂ_[p] →+ ℂ_[p] := AddMonoidHom.mk' (fun w => w.1 + (galoisExtendCompletion γ.1.1 w.2 - w.2)) fun a b => by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
variable (γ) in
def hasBoundedDecomposition (m : ℕ) (c : ℝ) (f : ℂ_[p]) : Prop := ∃ w ∈ layerProdKernelFixedField T m, ‖w‖ ≤ c ∧ f = addGaloisDifferenceHom γ w
theorem hasBoundedDecomposition_add {m : ℕ} {c : ℝ} {f g : ℂ_[p]} (h : hasBoundedDecomposition γ m c f) (h' : hasBoundedDecomposition γ m c g) : hasBoundedDecomposition γ m c (f + g) := by
  obtain ⟨a, h1, h2, rfl⟩ := h
  obtain ⟨b, h3, h4, rfl⟩ := h'
  exact ⟨a + b, add_mem h1 h3, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2 h4), (map_add _ _ _).symm⟩
theorem hasBoundedDecomposition_of_approximation (m : ℕ) (F : Set ℂ_[p]) (C θ : ℝ) (hC : 0 ≤ C) (h0 : 0 ≤ θ) (h1 : θ < 1)
    (h : ∀ f ∈ F, ∃ g, hasBoundedDecomposition γ m (C * ‖f‖) g ∧ f - g ∈ F ∧ ‖f - g‖ ≤ θ * ‖f‖) : ∀ f ∈ F, hasBoundedDecomposition γ m (C * ‖f‖) f :=
  exists_preimage_norm_le_of_approximation _ ((isClosed_fixedPoints_subfield _).prod (isClosed_fixedPoints_subfield _)) _ (continuous_fst.add (((galoisExtendCompletion_continuous γ.1.1).comp continuous_snd).sub continuous_snd)) F C θ hC h0 h1 fun f hf => by
    obtain ⟨_, ⟨w, a, b, rfl⟩, c⟩ := h f hf
    exact ⟨w, a, b, c⟩
theorem hasBoundedDecomposition_mul_rootOfUnity (hT : Tm T) (hγ : (cH γ : ℤ_[p]) = 1 + p) {m j : ℕ} {μ b : ℂ_[p]} (h : μ ^ p ^ j = 1) (hb : b ∈ cyclotomicLayer₂ T (m + 1)) :
    hasBoundedDecomposition γ (m + 1) ((p : ℝ) ^ (1 / ((p : ℝ) ^ m * (p - 1))) * ‖b‖) (b * μ) := by
  have p2 : (2 : ℝ) < p := by exact_mod_cast lt_of_le_of_ne hp.out.two_le hT.1.symm
  have p1 : (1 : ℝ) < p := by linarith
  have p0 : (0 : ℝ) < p := by positivity
  have q0 := sub_pos.2 p1
  have nm : ∀ b, ‖b * μ‖ = ‖b‖ := fun b => by rw [norm_mul, norm_eq_one_of_pow_prime_pow_eq_one₂ h, mul_one]
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one h)
  have hμ := hk ▸ IsPrimitiveRoot.orderOf μ
  by_cases hm : k ≤ m + 1
  · refine ⟨(b * μ, 0), ⟨Subfield.mul_mem _ hb (cyclotomicLayer_mono₂ hm (rootOfUnity_mem_cyclotomicLayer hμ.pow_eq_one)), zero_mem _⟩, ?_, by simp [addGaloisDifferenceHom]⟩
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), nm]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow p1.le (by positivity))
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 + 1 := ⟨k - 2, by omega⟩
  have hν : IsPrimitiveRoot (μ ^ p) (p ^ (k + 1)) := hμ.pow (pow_pos hp.out.pos _) (by ring)
  have n1 := norm_primitiveRoot_sub_one₂ hν
  have n0 : 0 < ‖μ ^ p - 1‖ := by rw [n1]; positivity
  have ν0 := norm_pos_iff.1 n0
  have νK : μ ^ p ∈ cyclotomicLayer₂ T (k + 1) := rootOfUnity_mem_cyclotomicLayer hν.pow_eq_one
  rw [← nm]
  refine hasBoundedDecomposition_of_approximation _ {f | ∃ b ∈ cyclotomicLayer₂ T (k + 1), f = b * μ} _ ((p : ℝ) ^ (-1 / (p : ℝ) ^ k) / ‖μ ^ p - 1‖) (by positivity) (by positivity) ?_ ?_ _
    ⟨b, cyclotomicLayer_mono₂ (by omega) hb, rfl⟩
  · rw [div_lt_one n0, n1, Real.rpow_lt_rpow_left_iff p1, neg_div, neg_div, neg_lt_neg_iff]
    exact one_div_lt_one_div_of_lt (by positivity) (lt_mul_of_one_lt_right (by positivity) (by linarith))
  rintro _ ⟨b, hb, rfl⟩
  have xK := div_mem hb (sub_mem νK (one_mem _))
  set x := b / (μ ^ p - 1) with hx
  have e : b * μ - addGaloisDifferenceHom γ (0, x * μ) = -(μ ^ p * (galoisExtendCompletion γ.1.1 x - x)) * μ := by
    have : b = x * (μ ^ p - 1) := (div_mul_cancel₀ _ ν0).symm
    show b * μ - (0 + (galoisExtendCompletion γ.1.1 (x * μ) - x * μ)) = _
    rw [map_mul, galois_rootOfUnity_eq_mul_pow hγ h]
    linear_combination μ * this
  refine ⟨_, ⟨(0, x * μ), ⟨zero_mem _, Subfield.mul_mem _ (cyclotomicLayer_le_cyclotomicKernelFixedField xK) (cyclotomicLayer_le_cyclotomicKernelFixedField (rootOfUnity_mem_cyclotomicLayer h))⟩, ?_, rfl⟩, ⟨_, neg_mem (mul_mem νK (sub_mem (galois_mem_cyclotomicLayer xK γ) xK)), e⟩, ?_⟩
  · rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), nm, nm, norm_div, div_eq_inv_mul, n1, neg_div, Real.rpow_neg p0.le, inv_inv]
    gcongr
    · exact p1.le
    · exact p1.le
    · omega
  · rw [e, nm, nm, norm_neg, norm_mul, norm_eq_one_of_pow_prime_pow_eq_one₂ hν.pow_eq_one, one_mul]
    refine (norm_galois_sub_le_of_mem_cyclotomicLayer hT hγ xK).trans_eq ?_
    rw [norm_div]; ring
theorem hasBoundedDecomposition_of_mem_cyclotomicLayer (hT : Tm T) (hγ : (cH γ : ℤ_[p]) = 1 + p) {m d : ℕ} {f : ℂ_[p]} (hf : f ∈ cyclotomicLayer₂ T (d + m + 1)) :
    hasBoundedDecomposition γ (m + 1) (((p : ℝ) ^ (1 / ((p : ℝ) ^ m * (p - 1)))) ^ 2 * ‖f‖) f := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have p0 : (0 : ℝ) < p := by positivity
  have q0 := sub_pos.2 p1
  obtain ⟨μ, hμ⟩ := exists_isPrimitiveRoot_prime_pow₄ (p := p) (d + m + 1)
  obtain ⟨S, a, e, ha⟩ := exists_orthogonal_expansion_primitiveRoot hT hμ hf
  set C := (p : ℝ) ^ (1 / ((p : ℝ) ^ m * (p - 1))) with hC
  have key : ∀ i j, ∀ b ∈ cyclotomicLayer₂ T (m + 1), hasBoundedDecomposition γ (m + 1) (C * ‖b‖) (b * μ ^ j * (μ - 1) ^ i) := fun i => by
    induction i with
    | zero =>
      intro j b hb
      rw [pow_zero, mul_one]
      exact hasBoundedDecomposition_mul_rootOfUnity hT hγ (j := d + m + 1) (by rw [← pow_mul, mul_comm, pow_mul, hμ.pow_eq_one, one_pow]) hb
    | succ i ih =>
      intro j b hb
      have := hasBoundedDecomposition_add (ih (j + 1) b hb) (norm_neg b ▸ ih j _ (neg_mem hb))
      convert this using 1; ring
  suffices hasBoundedDecomposition γ (m + 1) (C ^ 2 * ‖f‖) (∑ i ∈ S, a i * (μ - 1) ^ i) by rwa [← e] at this
  refine Finset.sum_induction _ _ (fun _ _ => hasBoundedDecomposition_add) ⟨0, zero_mem _, by rw [norm_zero]; positivity, (map_zero _).symm⟩ fun i hi => ?_
  obtain ⟨w, h1, h2, h3⟩ := key i 0 _ (ha i hi).1
  refine ⟨w, h1, h2.trans ?_, by simpa using h3⟩
  have h4 := (ha i hi).2.2
  have h5 : 1 ≤ C * ‖μ - 1‖ ^ i := by
    have : (i : ℝ) ≤ p ^ d := by exact_mod_cast (ha i hi).2.1.le
    rw [norm_primitiveRoot_sub_one₂ hμ, ← Real.rpow_mul_natCast p0.le, hC, ← Real.rpow_add p0]
    refine Real.one_le_rpow p1.le (le_of_le_of_eq (div_nonneg (sub_nonneg.2 this) (show 0 ≤ (p : ℝ) ^ (d + m) * (p - 1) by positivity)) ?_)
    field_simp; ring
  rw [norm_mul, norm_pow] at h4
  have C0 : 0 ≤ C := by positivity
  rw [sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (norm_nonneg _) h5).trans ?_) C0
  rw [mul_assoc, mul_comm _ ‖a i‖]
  exact mul_le_mul_of_nonneg_left h4 C0
end
theorem l1_holds : L1 := by
  intro p hp T hT
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have p0 : (0 : ℝ) < p := by positivity
  have q0 := sub_pos.2 p1
  obtain ⟨γ, hγ⟩ := exists_cyclotomicChar_eq_one_add T hT.2.2.1
  refine ⟨γ, 2 * p / (p - 1), hγ, (eventually_ge_atTop 1).mono fun m hm => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  refine ⟨fun x hx => (norm_galois_sub_le_of_mem_cyclotomicLayer hT hγ (mem_cyclotomicLayer_iff_mem_level.2 hx)).trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le p1.le ?_) (norm_nonneg _)), fun f hf => ?_⟩
  · rw [neg_div, neg_div, neg_le_neg_iff]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ p1.le (by omega))
  have e : (p : ℝ) ^ (2 * p / (p - 1) / (p : ℝ) ^ (m + 1)) = ((p : ℝ) ^ (1 / ((p : ℝ) ^ m * (p - 1)))) ^ 2 := by
    rw [← Real.rpow_mul_natCast p0.le]
    congr 1
    push_cast; field_simp; ring
  rw [e]
  obtain ⟨w, ⟨h1, h2⟩, h3, h4⟩ := hasBoundedDecomposition_of_approximation (γ := γ) (m + 1) (Lw T) (((p : ℝ) ^ (1 / ((p : ℝ) ^ m * (p - 1)))) ^ 2) (1 / 2) (by positivity) (by positivity) (by norm_num) (fun f hf => by
    by_cases f0 : f = 0
    · exact ⟨0, ⟨0, zero_mem _, by simp [f0], (map_zero _).symm⟩, by simpa using hf, by simp [f0]⟩
    obtain ⟨l, y, hy, hn⟩ := exists_mem_cyclotomicLayer_norm_sub_lt hT hf (ε := 1 / 2 * ‖f‖) (by positivity)
    obtain ⟨w, a, b, c⟩ := hasBoundedDecomposition_of_mem_cyclotomicLayer hT hγ (m := m) (d := l) (cyclotomicLayer_mono₂ (by omega) hy)
    refine ⟨y, ⟨w, a, b.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)), c⟩, mem_cyclotomicKernelFixedField_iff.1 (sub_mem (mem_cyclotomicKernelFixedField_iff.2 hf) (cyclotomicLayer_le_cyclotomicKernelFixedField hy)), hn.le⟩
    have := IsUltrametricDist.norm_add_le_max f (-(f - y))
    rw [norm_neg, max_eq_left (by linarith [norm_nonneg f])] at this
    simpa using this) f hf
  exact ⟨w.1, mem_cyclotomicLayer_iff_mem_level.1 h1, w.2, mem_cyclotomicKernelFixedField_iff.1 h2, h4, (norm_fst_le w).trans h3, (norm_snd_le w).trans h3⟩
end ProPGrothendieck.SurfaceGroupOuterActions.C
