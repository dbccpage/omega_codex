import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EquivariantTriangularForm
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TateTheorem
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.CentreMap
section

open scoped Matrix
open PadicHodge AutomorphyLiftingStatement Filter Topology

namespace LarsenPink.TameInertiaTriangularForm
variable {p : ℕ} [Fact p.Prime]

theorem root_one {F : Type} [NormedField F] [IsUltrametricDist F] {N : ℕ} (hN : ‖(N : F)‖ = 1) {ζ : F}
    (h : ζ ^ N = 1) (h1 : ‖ζ - 1‖ < 1) : ζ = 1 := by
  by_contra ne
  have e : ∑ i ∈ Finset.range N, ζ ^ i = 0 := by rw [geom_sum_eq ne, h, sub_self, zero_div]
  have : ‖∑ i ∈ Finset.range N, (ζ ^ i - 1)‖ < 1 := by
    rcases N.eq_zero_or_pos with rfl | h0
    · simp
    · obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
        (Finset.nonempty_range_iff.2 h0.ne') fun i => ζ ^ i - 1
      exact hi.trans_lt (near_pow h1 i)
  simp [e, hN] at this

theorem norm_cop {N : ℕ} (h : N.Coprime p) : ‖(N : Qp p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (Qp p)), norm_algebraMap']
  exact Padic.norm_natCast_eq_one_iff.2 h.symm

def Inert (g : Γ p) : Prop := ∀ x : Qp p, ‖x‖ ≤ 1 → ‖g x - x‖ < 1

theorem Inert.mul {g h : Γ p} (a : Inert g) (b : Inert h) : Inert (g * h) := fun x hx => by
  rw [show (g * h) x - x = g (h x - x) + (g x - x) by simp]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rw [norm_gal]; exact b x hx) (a x hx))
theorem Inert.pow {g : Γ p} (a : Inert g) (n : ℕ) : Inert (g ^ n) := by
  induction n with
  | zero => intro x _; simp
  | succ n ih => rw [pow_succ]; exact ih.mul a

theorem Inert.fix {g : Γ p} (a : Inert g) {N : ℕ} (h : N.Coprime p) {ζ : Qp p} (hζ : ζ ^ N = 1) :
    g ζ = ζ := by
  have N0 : N ≠ 0 := by rintro rfl; exact (Fact.out : p.Prime).ne_one (by simpa using h)
  have n1 : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) N0).1 (by rw [← norm_pow, hζ, norm_one])
  have z0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by simp [n1])
  refine (div_eq_one_iff_eq z0).1 (root_one (norm_cop h) (by rw [div_pow, ← map_pow, hζ]; simp) ?_)
  rw [div_sub_one z0, norm_div, n1, div_one]; exact a ζ n1.le

theorem Inert.C {g : Γ p} (a : Inert g) (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) : ‖σC g x - x‖ < 1 := by
  obtain ⟨y, hy⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt x one_pos
  rw [dist_eq_norm] at hy
  have n : ‖y‖ ≤ 1 := by
    rw [← PadicComplex.norm_extends, show (y : ℂ_[p]) = x + -(x - y) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rw [norm_neg]; exact hy.le))
  have := a y n
  rw [← PadicComplex.norm_extends, UniformSpace.Completion.coe_sub] at this
  rw [show σC g x - x = σC g (x - y) + (((g y : Qp p) : ℂ_[p]) - y + -(x - y)) by
    rw [map_sub, σC_coe]; ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_σC])
    ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt this (by rwa [norm_neg]))))

theorem norm_untilt_sub_sub_lt_one (x y : Fl p) :
    ‖((x - y).untilt : ℂ_[p]) - ((x.untilt : ℂ_[p]) - y.untilt)‖ < 1 := by
  have : (x - y).untilt - (x.untilt - y.untilt) ∈ Ideal.span {(p : PadicComplexIntegers₃ p)} ^ 1 := by
    rw [pow_one, ← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_sub, RingHom.map_sub]
    simp only [PreTilt.mk_untilt_eq_coeff_zero, map_sub, sub_self]
  rw [mem_span_p_pow_iff_norm_le, pow_one] at this
  exact lt_of_le_of_lt (by exact_mod_cast this) norm_p_lt

theorem tiltNorm_sub_lt_one_iff (x y : Fl p) : nF (x - y) < 1 ↔ ‖(x.untilt : ℂ_[p]) - y.untilt‖ < 1 := by
  have := norm_untilt_sub_sub_lt_one x y
  unfold nF
  constructor <;> intro h
  · rw [show (x.untilt : ℂ_[p]) - y.untilt = (x - y).untilt + -((x - y).untilt -
      ((x.untilt : ℂ_[p]) - y.untilt)) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h (by rwa [norm_neg]))
  · rw [← sub_add_cancel ((x - y).untilt : ℂ_[p]) ((x.untilt : ℂ_[p]) - y.untilt)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt this h)

theorem fix_pow {δ : Γ p} {a : Qp p} (h : δ a = a) (n : ℕ) : (δ ^ n) a = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, h, ih]

theorem step_root (δ : Γ p) {a : Qp p} (h : δ a = a) : ∃ y, y ^ p = a ∧ (δ ^ p) y = y := by
  have pp : p.Prime := Fact.out
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq a pp.pos
  by_cases y0 : y = 0
  · exact ⟨y, hy, by simp [y0]⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qp p) p
  obtain ⟨b, -, hb⟩ := hζ.eq_pow_of_pow_eq_one (ξ := δ y / y) (by
    rw [div_pow, ← map_pow, hy, h, div_self (hy ▸ pow_ne_zero _ y0)])
  obtain ⟨s, -, hs⟩ := hζ.eq_pow_of_pow_eq_one (ξ := δ ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
  have hb : δ y = ζ ^ b * y := by rw [hb, div_mul_cancel₀ _ y0]
  by_cases e : (s : ZMod p) = 1
  · have z : δ ζ = ζ := by
      rw [← hs, pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff s 1 p).1 (by simpa using e))
        hζ.pow_eq_one, pow_one]
    have : ∀ n : ℕ, (δ ^ n) y = (ζ ^ b) ^ n * y := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, map_pow, z, hb]; ring
    exact ⟨y, hy, by rw [this, ← pow_mul, mul_comm b, pow_mul, hζ.pow_eq_one]; simp⟩
  · let i := ((b : ZMod p) / (1 - s)).val
    have : δ (ζ ^ i * y) = ζ ^ i * y := by
      rw [map_mul, map_pow, ← hs, hb, ← mul_assoc, ← pow_mul, ← pow_add]
      congr 1
      refine pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ p).1 ?_) hζ.pow_eq_one
      have : (1 - s : ZMod p) ≠ 0 := sub_ne_zero.2 (Ne.symm e)
      simp only [i, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
      field_simp; ring
    refine ⟨ζ ^ i * y, by rw [mul_pow, ← pow_mul, mul_comm i, pow_mul, hζ.pow_eq_one, hy]; simp, ?_⟩
    exact fix_pow this p

theorem clopen_val (x y : Qp p) : IsOpen {δ : Γ p | δ x = y} := by
  rw [isOpen_iff_mem_nhds]
  intro δ hδ
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {x}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have o := (IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin ℚ_[p] {x})).preimage
    (continuous_const_mul δ⁻¹)
  refine mem_of_superset (o.mem_nhds (by simp)) fun ε hε => ?_
  have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hε x (IntermediateField.mem_adjoin_simple_self _ _)
  rw [Set.mem_ofPred_eq, ← hδ, ← mul_inv_cancel_left δ ε, AlgEquiv.mul_apply, this]

theorem limit (g : Γ p) {π : Qp p} (h : g π = π) (hπ : ‖π‖ ≤ 1) : ∃ (g' : Γ p) (u : Fl p),
    (u.untilt : ℂ_[p]) = π ∧ σF g' u = u ∧ ∀ U ∈ 𝓝 g', ∃ n, g ^ p ^ n ∈ U := by
  have pp : p.Prime := Fact.out
  choose f f1 f2 using fun (n : ℕ) (a : {a : Qp p // (g ^ p ^ n) a = a}) => step_root _ a.2
  let s : ∀ n : ℕ, {a : Qp p // (g ^ p ^ n) a = a} := fun n =>
    Nat.rec ⟨π, by simpa using h⟩ (fun n a => ⟨f n a, by rw [pow_succ, pow_mul]; exact f2 n a⟩) n
  have s1 : ∀ n, (s (n + 1)).1 ^ p = (s n).1 := fun n => f1 n _
  have s2 : ∀ n, (s n).1 ^ p ^ n = π := fun n => by
    induction n with
    | zero => exact pow_one π
    | succ n ih => exact (congrArg ((s (n + 1)).1 ^ ·) (pow_succ' p n)).trans (by rw [pow_mul, s1, ih])
  obtain ⟨g', hg'⟩ := exists_clusterPt_of_compactSpace (map (fun n => g ^ p ^ n) atTop)
  have fr : ∀ U ∈ 𝓝 g', ∃ᶠ n in atTop, g ^ p ^ n ∈ U := mapClusterPt_iff_frequently.1 hg'
  have fx : ∀ n, g' (s n).1 = (s n).1 := fun n => by
    obtain ⟨j, a, b⟩ := ((fr _ ((clopen_val (s n).1 _).mem_nhds rfl)).and_eventually
      (eventually_ge_atTop n)).exists
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le b
    rw [← show (g ^ p ^ (n + d)) (s n).1 = _ from a, pow_add, pow_mul]
    exact fix_pow (s n).2 _
  let t : ℕ → PadicComplexIntegers₃ p := fun n => ⟨((s n).1 : ℂ_[p]), (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by
    rw [PadicComplex.norm_extends, ← pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero n pp.ne_zero),
      ← norm_pow, s2]; exact hπ)⟩
  have cp : ∀ (x : Qp p) (n : ℕ), ((x ^ n : Qp p) : ℂ_[p]) = (x : ℂ_[p]) ^ n := fun x n =>
    map_pow (UniformSpace.Completion.coeRingHom (α := Qp p)) x n
  let u : Fl p := ⟨fun n => Ideal.Quotient.mk _ (t n), fun n => by
    rw [← map_pow]; congr 1; exact Subtype.ext ((cp _ _).symm.trans (congrArg _ (s1 n)))⟩
  refine ⟨g', u, ?_, Perfection.ext fun n => ?_, fun U hU => (fr U hU).exists⟩
  · have : u.untilt = t 0 := Perfection.teichmuller_spec (I := Ideal.span {(p : PadicComplexIntegers₃ p)}) fun n =>
      ⟨t n, rfl, by
        rw [show t n ^ p ^ n = t 0 from Subtype.ext ((cp _ _).symm.trans (congrArg _ (s2 n)))]⟩
    rw [this]; rfl
  · exact congrArg (Ideal.Quotient.mk _) (Subtype.ext ((σC_coe g' _).trans (congrArg _ (fx n))))

theorem gen_C {g : Γ p} (a : Inert g) {π : Qp p} (π0 : π ≠ 0)
    (hg : ∀ N : ℕ, N.Coprime p → ∀ z : Qp p, z ^ N = π → IsPrimitiveRoot (g z / z) N)
    {y : ℂ_[p]} {N c : ℕ} {z : ℤ} (y0 : y ≠ 0) (hN : N.Coprime p) (h : ‖y‖ ^ N = ‖π‖ ^ z)
    (h1 : ‖(σC g y / y) ^ c - 1‖ < 1) : (N : ℤ) ∣ z * c := by
  have N0 : N ≠ 0 := by rintro rfl; exact (Fact.out : p.Prime).ne_one (by simpa using hN)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq π (Nat.pos_of_ne_zero N0)
  have w0 : w ≠ 0 := by rintro rfl; exact π0 (by rw [← hw, zero_pow N0])
  have pr := hg N hN w hw
  let ι : Qp p →+* ℂ_[p] := UniformSpace.Completion.coeRingHom
  have nι : ∀ x, ‖ι x‖ = ‖x‖ := PadicComplex.norm_extends p
  have ι0 : ι (w ^ z) ≠ 0 := (map_ne_zero ι).2 (zpow_ne_zero _ w0)
  have n1 : ‖ι (w ^ z) / y‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) N0).1 (by
    rw [norm_div, div_pow, h, nι, norm_zpow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      ← norm_pow, hw, div_self (zpow_ne_zero _ (norm_ne_zero_iff.2 π0))])
  have n2 : ‖σC g (ι (w ^ z) / y) / (ι (w ^ z) / y) - 1‖ < 1 := by
    rw [div_sub_one (div_ne_zero ι0 y0), norm_div, n1, div_one]; exact a.C _ n1.le
  have := near_mul h1 (near_pow n2 c)
  rw [← mul_pow, show σC g y / y * (σC g (ι (w ^ z) / y) / (ι (w ^ z) / y)) = ι ((g w / w) ^ z) by
    have : σC g y ≠ 0 := (map_ne_zero _).2 y0
    rw [map_div₀, show σC g (ι (w ^ z)) = ι (g (w ^ z)) from σC_coe _ _, div_zpow, map_div₀, map_zpow₀ g]
    field_simp, ← map_pow, ← map_one ι, ← map_sub, nι, ← zpow_natCast, ← zpow_mul] at this
  refine (pr.zpow_eq_one_iff_dvd _).1 (root_one (norm_cop hN) ?_ this)
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pr.pow_eq_one, one_zpow]

end LarsenPink.TameInertiaTriangularForm
end
section

open scoped Matrix TensorProduct NNReal
open PadicHodge PadicHodge.T AutomorphyLiftingStatement

namespace LarsenPink.TameInertiaTriangularForm
variable {p : ℕ} [Fact p.Prime]

noncomputable def vF (F : TiltProperties p) : Valuation (Fl p) ℝ≥0 where
  toFun x := ‖(x.untilt : ℂ_[p])‖₊
  map_zero' := Subtype.ext ((F.zero 0).2 rfl)
  map_one' := by simp
  map_mul' x y := Subtype.ext (F.mul x y)
  map_add_le_max' x y := by
    rw [← NNReal.coe_le_coe, NNReal.coe_max]; exact F.add x y

theorem nonZeroDivisors_le_primeCompl_supp_vF (F : TiltProperties p) : nonZeroDivisors (Fl p) ≤ (vF F).supp.primeCompl := fun x hx h =>
  nonZeroDivisors.ne_zero hx ((F.zero x).1 (congrArg Subtype.val ((Valuation.mem_supp_iff _ _).1 h)))

noncomputable def aC (F : TiltProperties p) : AbsoluteValue (Cfl p) ℝ where
  toFun x := (vF F).extendToLocalization (nonZeroDivisors_le_primeCompl_supp_vF F) (Cfl p) x
  map_mul' x y := by simp
  nonneg' x := NNReal.coe_nonneg _
  eq_zero' x := by simp
  add_le' x y := by
    have := ((vF F).extendToLocalization (nonZeroDivisors_le_primeCompl_supp_vF F) (Cfl p)).map_add x y
    exact_mod_cast this.trans (max_le_add_of_nonneg zero_le zero_le)

theorem aC_alg (F : TiltProperties p) (x : Fl p) : aC F (algebraMap _ _ x) = nF x :=
  congrArg NNReal.toReal ((vF F).extendToLocalization_apply_map_apply (nonZeroDivisors_le_primeCompl_supp_vF F) (Cfl p) x)

theorem aC_add (F : TiltProperties p) (x y : Cfl p) : aC F (x + y) ≤ max (aC F x) (aC F y) := by
  have := ((vF F).extendToLocalization (nonZeroDivisors_le_primeCompl_supp_vF F) (Cfl p)).map_add x y
  rw [← NNReal.coe_le_coe, NNReal.coe_max] at this; exact this

theorem aC_int (F : TiltProperties p) {x : Cfl p} (h : aC F x ≤ 1) : ∃ y : Fl p, algebraMap _ _ y = x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Fl p) x
  have b0 := nonZeroDivisors.ne_zero hb
  have : 0 < nF b := lt_of_le_of_ne (norm_nonneg _) fun e => b0 ((F.zero b).1 e.symm)
  rw [map_div₀, aC_alg, aC_alg, div_le_one this] at h
  obtain ⟨y, rfl⟩ := (F.dvd b a).2 h
  exact ⟨y, by rw [map_mul, mul_div_cancel_left₀ _ (by simpa using b0)]⟩

theorem tiltNorm_le_one₂ (x : Fl p) : nF x ≤ 1 := (mem_padicComplexInt_iff_norm_le_one₃ _).1 x.untilt.2

theorem closed_C (F : TiltProperties p) : IsAlgClosed (Cfl p) := by
  refine IsAlgClosed.of_exists_root _ fun P hP hi => ?_
  obtain ⟨b, hb, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (Fl p)) P
  set Q := IsLocalization.integerNormalization (nonZeroDivisors (Fl p)) P
  have b0 : algebraMap (Fl p) (Cfl p) b ≠ 0 := by simpa using nonZeroDivisors.ne_zero hb
  rw [← IsScalarTower.algebraMap_smul (Cfl p)] at e
  have d : 0 < Q.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective (Fl p) (Cfl p)), e,
      Polynomial.natDegree_smul _ b0]
    exact hi.natDegree_pos
  have Q0 : Q ≠ 0 := by rintro h; simp [h] at d
  obtain ⟨x, hx⟩ := F.root _ (Polynomial.monic_integralNormalization Q0)
    (by rwa [Polynomial.natDegree_integralNormalization])
  have l0 : algebraMap (Fl p) (Cfl p) Q.leadingCoeff ≠ 0 := by simpa using Q0
  have := Polynomial.integralNormalization_eval₂_leadingCoeff_mul d (algebraMap (Fl p) (Cfl p))
    (algebraMap _ _ x / algebraMap _ _ Q.leadingCoeff)
  rw [mul_div_cancel₀ _ l0, Polynomial.eval₂_at_apply, hx, map_zero, Polynomial.eval₂_eq_eval_map, e,
    Polynomial.eval_smul] at this
  exact ⟨_, by simpa [l0, b0, Q0] using this.symm⟩

theorem padicInt_ringHom_ext_of_charP {R : Type} [CommRing R] [CharP R p] (f g : ℤ_[p] →+* R) : f = g := by
  ext a
  have := PadicInt.toZMod_spec a
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at this
  obtain ⟨b, hb⟩ := this
  rw [← sub_add_cancel a (ZMod.cast (PadicInt.toZMod a)), ← hb, ZMod.cast_eq_val]
  simp

theorem exists_T {A : Type} [CommRing A] [Algebra ℤ_[p] A] (f : A →+* Cfl p) :
    ∃ T : A ⊗[ℤ_[p]] WittVectorsOfTilt p →+* Cfl p, ∀ a w, T (a ⊗ₜ w) = f a * w.coeff 0 := by
  let _ : Algebra ℤ_[p] (Cfl p) := (f.comp (algebraMap _ _)).toAlgebra
  let f' : A →ₐ[ℤ_[p]] Cfl p := ⟨f, fun _ => rfl⟩
  let g' : WittVectorsOfTilt p →ₐ[ℤ_[p]] Cfl p := ⟨WittVector.constantCoeff, fun a =>
    RingHom.congr_fun (padicInt_ringHom_ext_of_charP (WittVector.constantCoeff.comp (algebraMap ℤ_[p] (WittVectorsOfTilt p)))
      (f.comp (algebraMap _ _))) a⟩
  exact ⟨(Algebra.TensorProduct.productMap f' g').toRingHom, fun _ _ => rfl⟩

noncomputable def σL (g : Γ p) : Cfl p →+* Cfl p := IsFractionRing.map (σF_injective g)
theorem σL_alg (g : Γ p) (x : Fl p) : σL g (algebraMap _ _ x) = algebraMap _ _ (σF g x) :=
  by simp [σL, IsFractionRing.map]

theorem tiltNorm_galois₂ (g : Γ p) (x : Fl p) : nF (σF g x) = nF x := by
  rw [nF, untilt_σF]; exact norm_σC g _

theorem aC_σ (F : TiltProperties p) (g : Γ p) (x : Cfl p) : aC F (σL g x) = aC F x := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Fl p) x
  simp only [map_div₀, σL_alg, aC_alg, tiltNorm_galois₂]

theorem gen_L (F : TiltProperties p) {g : Γ p} (a : Inert g) {π : Qp p} (π0 : π ≠ 0)
    (hg : ∀ N : ℕ, N.Coprime p → ∀ z : Qp p, z ^ N = π → IsPrimitiveRoot (g z / z) N)
    {y : Cfl p} {N c : ℕ} {z : ℤ} (y0 : y ≠ 0) (hN : N.Coprime p) (h : aC F y ^ N = ‖π‖ ^ z)
    (h1 : aC F ((σL g y / y) ^ c - 1) < 1) : (N : ℤ) ∣ z * c := by
  obtain ⟨r, hr⟩ := aC_int F (x := σL g y / y) (by
    rw [map_div₀, aC_σ, div_self ((aC F).ne_zero y0)])
  obtain ⟨s, t, ht, rfl⟩ := IsFractionRing.div_surjective (A := Fl p) y
  have t0 := nonZeroDivisors.ne_zero ht
  have s0 : s ≠ 0 := by rintro rfl; simp at y0
  have ne : ∀ x : Fl p, x ≠ 0 → (x.untilt : ℂ_[p]) ≠ 0 := fun x hx e =>
    hx ((F.zero x).1 (by rw [nF, e, norm_zero]))
  have e : r * (s * σF g t) = σF g s * t := IsFractionRing.injective (Fl p) (Cfl p) (by
    have : algebraMap (Fl p) (Cfl p) t ≠ 0 := by simpa using t0
    have : algebraMap (Fl p) (Cfl p) s ≠ 0 := by simpa using s0
    have : σL g (algebraMap (Fl p) (Cfl p) t) ≠ 0 := by simpa using t0
    simp only [map_mul, hr, map_div₀, ← σL_alg]; field_simp)
  have e' := congrArg (fun x : Fl p => (x.untilt : ℂ_[p])) e
  simp only [map_mul, untilt_σF] at e'
  push_cast at e'
  rw [← hr, ← map_pow, ← map_one (algebraMap (Fl p) (Cfl p)), ← map_sub, aC_alg, tiltNorm_sub_lt_one_iff, map_pow,
    map_one] at h1
  refine gen_C a π0 hg (y := (s.untilt : ℂ_[p]) / t.untilt) (div_ne_zero (ne s s0) (ne t t0)) hN
    (by rw [← h, map_div₀, aC_alg, aC_alg, norm_div]; rfl) ?_
  have : σC g (t.untilt : ℂ_[p]) ≠ 0 := (map_ne_zero _).2 (ne t t0)
  have := ne s s0
  have := ne t t0
  rw [show σC g ((s.untilt : ℂ_[p]) / t.untilt) / (s.untilt / t.untilt) = r.untilt by
    rw [map_div₀]; field_simp; exact e'.symm.trans (by rw [mul_comm, mul_comm (s.untilt : ℂ_[p])]; rfl)]
  exact_mod_cast h1

end LarsenPink.TameInertiaTriangularForm
end
section

open scoped Matrix TensorProduct NNReal
open PadicHodge PadicHodge.T AutomorphyLiftingStatement

namespace LarsenPink.TameInertiaTriangularForm
variable {p : ℕ} [Fact p.Prime]

theorem exists_frobenius_period (x : kl p) : ∃ N, 0 < N ∧ ∀ j, x ^ p ^ (N * j) = x := by
  obtain ⟨⟨N, a, b⟩, -⟩ := periodic GaloisComparison.fin_order_kl fun _ : Unit => x
  exact ⟨N, a, b ()⟩

theorem exists_c (F : TiltProperties p) : Nonempty (kl p →+* Cfl p) := by
  have := closed_C F
  let _ : Algebra (ZMod p) (kl p) := (ZMod.castHom (dvd_refl p) (kl p)).toAlgebra
  let _ : Algebra (ZMod p) (Cfl p) := ZMod.algebra _ _
  have : Algebra.IsIntegral (ZMod p) (kl p) := ⟨GaloisComparison.alg_kl⟩
  exact ⟨(IsAlgClosed.lift : kl p →ₐ[ZMod p] Cfl p).toRingHom⟩

variable (F : TiltProperties p) (c : kl p →+* Cfl p)
theorem c_one (x : kl p) (hx : x ≠ 0) : aC F (c x) = 1 := by
  obtain ⟨N, a, b⟩ := GaloisComparison.fin_order_kl (Units.mk0 x hx)
  have N0 : N ≠ 0 := by rintro rfl; exact (Fact.out : p.Prime).ne_one (by simpa using a)
  refine (pow_eq_one_iff_of_nonneg ((aC F).nonneg _) N0).1 ?_
  rw [← map_pow, ← map_pow, show x ^ N = 1 from congrArg Units.val b]; simp
theorem c_le (x : kl p) : aC F (c x) ≤ 1 := by by_cases hx : x = 0 <;> simp [hx, c_one]
theorem c_mem (x : Fl p) (f : ℕ) (a : 0 < f) (b : x ^ p ^ f = x) : ∃ b, c b = algebraMap _ _ x :=
  const_mem (l := p) c a (by rw [← map_pow, b])
include F in
theorem c_fix {g : Γ p} (a : Inert g) (x : kl p) : σL g (c x) = c x := by
  obtain ⟨N, N0, hN⟩ := exists_frobenius_period x
  obtain ⟨b, hb⟩ := const_mem (l := p) c N0 (x := σL g (c x)) (by
    rw [← map_pow, ← map_pow, ← mul_one N, hN])
  obtain ⟨y, hy⟩ := aC_int F (c_le F c x)
  have : aC F (c (b - x)) < 1 := by
    rw [map_sub, hb, ← hy, σL_alg, ← map_sub, aC_alg, tiltNorm_sub_lt_one_iff, untilt_σF]
    exact a.C _ ((mem_padicComplexInt_iff_norm_le_one₃ _).1 y.untilt.2)
  rw [← hb, sub_eq_zero.1 (by_contra fun x => (c_one F c _ x ▸ this).false : b - x = 0)]

variable {c} {A : Type} [CommRing A] [Algebra ℤ_[p] A] {T T' : A ⊗[ℤ_[p]] WittVectorsOfTilt p →+* Cfl p}
  {f f' : A → kl p}

theorem T1 (hT : ∀ a w, T (a ⊗ₜ w) = c (f a) * w.coeff 0) (hT' : ∀ a w, T' (a ⊗ₜ w) = c (f' a) * w.coeff 0)
    (h : ∀ a, f' a = f a ^ p) (x) : frobenius (Cfl p) p (T x) = T' (coeffTensorMap _ φW x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | tmul x w => rw [coeffTensorMap, Algebra.TensorProduct.map_tmul, hT, hT', map_mul]; erw [h]; rw [map_pow]; rfl
include F in
theorem T2 (hT : ∀ a w, T (a ⊗ₜ w) = c (f a) * w.coeff 0) {g : Γ p} (a : Inert g) (x) :
    σL g (T x) = T (coeffTensorMap _ (σW g) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | tmul x w => rw [coeffTensorMap, Algebra.TensorProduct.map_tmul, hT, hT, map_mul, c_fix F c a]; rfl
theorem T3 (hT : ∀ a w, T (a ⊗ₜ w) = c (f a) * w.coeff 0) (x : A) (w : Ainf p) :
    T (coeffTensorMap _ ainfToWittTilt (x ⊗ₜ w)) = c (f x) * algebraMap _ _ (w.coeff 0) := by
  rw [coeffTensorMap, Algebra.TensorProduct.map_tmul, hT]; rfl
theorem T4 (hT : ∀ a w, T (a ⊗ₜ w) = c (f a) * w.coeff 0) (x) : aC F (T (coeffTensorMap _ ainfToWittTilt x)) ≤ 1 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y a b => simp only [map_add]; exact (aC_add F _ _).trans (max_le a b)
  | tmul x w =>
    rw [T3 hT, map_mul, aC_alg]; exact mul_le_one₀ (c_le F c _) (norm_nonneg _) (tiltNorm_le_one₂ _)
theorem T5 {T : ℕ → A ⊗[ℤ_[p]] WittVectorsOfTilt p →+* Cfl p}
    (hT : ∀ i a w, T i (a ⊗ₜ w) = c (f a ^ p ^ i) * w.coeff 0) (x) :
    ∃ N, 0 < N ∧ ∀ j i, T (i + N * j) x = T i x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨1, one_pos, by simp⟩
  | add x y a b =>
    obtain ⟨N, a1, a2⟩ := a
    obtain ⟨M, b1, b2⟩ := b
    exact ⟨N * M, mul_pos a1 b1, fun j i => by
      rw [map_add, map_add, mul_assoc, a2, mul_left_comm, b2]⟩
  | tmul x w =>
    obtain ⟨N, a1, a2⟩ := exists_frobenius_period (f x)
    exact ⟨N, a1, fun j i => by rw [hT, hT, add_comm, pow_add, pow_mul, a2]⟩

theorem T7 (hT : ∀ a w, T (a ⊗ₜ w) = c (f a) * w.coeff 0) (o : A) (x) :
    T (coeffTensorMap _ ainfToWittTilt (o • x)) = c (f o) * T (coeffTensorMap _ ainfToWittTilt x) := by
  rw [Algebra.smul_def, map_mul, map_mul, Algebra.TensorProduct.algebraMap_apply, T3 hT]
  simp

theorem exists_polynomial_approx_of_mem_Sfr {K : PadicCoeffField p} {u : Fl p} (hu : nF u < 1) {x : Ainf p} (hx : x ∈ Sfr K u) {ε : ℝ}
    (hε : 0 < ε) : ∃ P : Polynomial (kl p),
      aC F (algebraMap _ _ (x.coeff 0) - P.eval₂ c (algebraMap _ _ u)) < ε := by
  obtain ⟨b, b1, b2⟩ := hx
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε hu
  choose β hβ using fun j => ((b1 j 0).1.elim fun f hf => c_mem c _ f hf.1 hf.2 :
    ∃ β, c β = algebraMap _ _ ((b j).coeff 0))
  refine ⟨∑ j ∈ Finset.range M, Polynomial.monomial j (β j), lt_of_le_of_lt ?_ hM⟩
  have := (F.dvd _ _).1 (map_dvd (WittVector.constantCoeff (p := p)) (b2 M))
  rw [← aC_alg F, ← aC_alg F] at this
  simp only [map_pow, map_sub, map_sum, map_mul, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero] at this
  rw [← aC_alg F]
  simpa [Polynomial.eval₂_finsetSum, hβ] using this

theorem T6 {K E : PadicCoeffField p} {T : OE E ⊗[ℤ_[p]] WittVectorsOfTilt p →+* Cfl p} {f : OE E → kl p}
    (hT : ∀ a w, T (a ⊗ₜ w) = c (f a) * w.coeff 0) (f1 : f 1 = 1) {u : Fl p} (hu : nF u < 1) (x)
    (hx : x ∈ BreuilKisinCoeffSubmodule K E u) : ∀ ε > 0, ∃ P : Polynomial (kl p),
      aC F (T (coeffTensorMap _ ainfToWittTilt x) - P.eval₂ c (algebraMap _ _ u)) < ε := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    intro ε hε
    rw [T3 hT, f1, map_one, one_mul]
    exact exists_polynomial_approx_of_mem_Sfr F hu hx hε
  | zero => exact fun ε hε => ⟨0, by simpa using hε⟩
  | add x y _ _ a b =>
    intro ε hε
    obtain ⟨P, a⟩ := a ε hε
    obtain ⟨Q, b⟩ := b ε hε
    refine ⟨P + Q, ?_⟩
    rw [map_add, map_add, Polynomial.eval₂_add, add_sub_add_comm]
    exact (aC_add F _ _).trans_lt (max_lt a b)
  | smul o x _ a =>
    intro ε hε
    obtain ⟨P, a⟩ := a ε hε
    refine ⟨Polynomial.C (f o) * P, ?_⟩
    rw [show T (coeffTensorMap _ ainfToWittTilt (o • x)) = _ from T7 hT o x, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      ← mul_sub, map_mul]
    exact (mul_le_of_le_one_left ((aC F).nonneg _) (c_le F c _)).trans_lt a

end LarsenPink.TameInertiaTriangularForm
end
