import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.PowerFixesFiniteSet
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Pairing.CongruenceSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.IntegralIndex
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SurfaceGroups.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part01.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.AbelianCoordinates

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Topology Module ProPGrothendieck.IR ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
theorem lifting_the_exponent_norm_pow_sub_one (h2 : p ≠ 2) {a : ℂ_[p]} (h : ‖a - 1‖ ≤ (p : ℝ)⁻¹) (n : ℕ) : ‖a ^ n - 1‖ = ‖(n : ℂ_[p])‖ * ‖a - 1‖ := by
  have k {b : ℂ_[p]} (h : ‖b - 1‖ ≤ (p : ℝ)⁻¹) : ‖b - 1‖ = ‖HyperbolicCurves.padicLogNearOne b‖ := by
    obtain ⟨s, t⟩ := HyperbolicCurves.padicLogNearOne_spec h2 h
    exact (congrArg (‖· - 1‖) t).symm.trans (exp_norm ex_holds₂ h2 (by simp) s)
  rw [k (HyperbolicCurves.norm_pow_sub_one_le_and_padicLogNearOne_pow h2 h n).1, (HyperbolicCurves.norm_pow_sub_one_le_and_padicLogNearOne_pow h2 h n).2, norm_mul, ← k h]
theorem norm_prime_padicComplex₁₁ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (zC p), norm_zC, PadicInt.norm_p]
theorem w1_tr {K V W : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (j : W →ₗ[K] V) (i : Function.Injective j) (s : End K V)
    (m : ∀ w, s (j w) ∈ j.range) {N : ℕ} (N0 : 0 < N) (u : ∀ w, (s ^ N) (j w) = j w) {a : K} (h : ∀ v β, v ∉ j.range → s v - β • v ∈ j.range → β ^ N = a) :
    LinearMap.trace K V (s ^ N) - a * LinearMap.trace K V 1 = (1 - a) * finrank K W := by
  have := FiniteDimensional.of_injective j i
  obtain ⟨g, e⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  have z : LinearMap.trace K V ((s ^ N - a • 1) * (1 - j ∘ₗ g)) = 0 := by
    rw [LinearMap.trace_eq_matrix_trace K (finBasis K V), Matrix.trace_eq_sum_roots_charpoly, LinearMap.charpoly_toMatrix]
    refine Multiset.sum_eq_zero fun μ o => by_contra fun n => ?_
    obtain ⟨v, e1, e2⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (Polynomial.isRoot_of_mem_roots o)).exists_hasEigenvector
    rw [End.mem_eigenspace_iff] at e1
    have st : j.range ≤ j.range.comap s := by rintro _ ⟨w, rfl⟩; exact m w
    have := End.hasEigenvalue_iff_mem_spectrum.1 (End.hasEigenvalue_of_hasEigenvector (f := j.range.mapQ _ s st ^ N) (μ := μ + a) (x := j.range.mkQ v) ⟨End.mem_eigenspace_iff.2 (by
      rw [← Submodule.mapQ_pow, ← map_smul, add_smul, ← e1]
      exact (Submodule.Quotient.eq _).2 ⟨(1 - a) • g v, by simp [u, sub_smul, smul_sub]; abel⟩), fun o => by
      obtain ⟨w, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 o
      exact e2 ((smul_eq_zero_iff_right n).1 (by simpa [show g (j w) = w from LinearMap.congr_fun e w] using e1.symm))⟩)
    rw [spectrum.map_pow_of_pos _ N0] at this
    obtain ⟨β, b, c⟩ := this
    obtain ⟨w, w1, w2⟩ := (End.hasEigenvalue_iff_mem_spectrum.2 b).exists_hasEigenvector
    obtain ⟨w, rfl⟩ := j.range.mkQ_surjective w
    exact n (add_right_cancel (c.symm.trans ((h w β (mt (Submodule.Quotient.mk_eq_zero _).2 w2) ((Submodule.Quotient.eq _).1 (End.mem_eigenspace_iff.1 w1))).trans (zero_add a).symm)))
  rw [mul_sub, mul_one, show (s ^ N - a • 1) * (j ∘ₗ g) = (1 - a) • (j ∘ₗ g) from LinearMap.ext fun v => by simp [u, sub_smul], map_sub, map_sub, map_smul, map_smul, LinearMap.trace_comp_comm', e, LinearMap.trace_id, sub_eq_zero] at z
  exact z
variable {F I : Type} [Group F] (O : Subgroup F) [O.Normal]
def padicWreathProduct (p : ℕ) [Fact p.Prime] : Type := (F ⧸ O → ℤ_[p]) × F
instance w1G : Group (padicWreathProduct O p) where
  mul a b := (fun γ => a.1 γ + b.1 (γ * a.2), a.2 * b.2)
  one := (0, 1)
  inv a := (fun γ => -a.1 (γ * ↑a.2⁻¹), a.2⁻¹)
  mul_assoc a b c := Prod.ext (funext fun γ => show a.1 γ + b.1 (γ * a.2) + c.1 (γ * ↑(a.2 * b.2)) = a.1 γ + (b.1 (γ * a.2) + c.1 (γ * a.2 * b.2)) by rw [QuotientGroup.mk_mul, mul_assoc, add_assoc]) (mul_assoc a.2 b.2 c.2)
  one_mul a := Prod.ext (funext fun γ => show 0 + a.1 (γ * 1) = a.1 γ by simp) (one_mul a.2)
  mul_one a := Prod.ext (funext fun γ => add_zero (a.1 γ)) (mul_one a.2)
  inv_mul_cancel a := Prod.ext (funext fun _ => neg_add_cancel _) (inv_mul_cancel a.2)
variable [TopologicalSpace F]
instance w1T : TopologicalSpace (padicWreathProduct O p) := inferInstanceAs (TopologicalSpace (_ × F))
variable [IsTopologicalGroup F] [CompactSpace F] {O}
omit [O.Normal] [IsTopologicalGroup F] in
theorem norm_eigenvalue_sub_one_le_inv {l : F → ℂ_[p]} (h : IsZeroExtendedHom O l) (l0 : l ≠ 0) {u : F → F} {β : ℂ_[p]} (e : l ∘ u = β • l) (t : ∀ f : F → ZMod p, IsZeroExtendedHom O f → f ∘ u = f) : ‖β - 1‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨y, -, m⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty h.1.norm.continuousOn
  have y0 : 0 < ‖l y‖ := norm_pos_iff.2 fun z => l0 (funext fun v => norm_le_zero_iff.1 (by simpa [z] using m (Set.mem_univ v)))
  let B := IsUltrametricDist.closedBall_openAddSubgroup ℂ_[p] (mul_pos (inv_pos.2 (Nat.cast_pos.2 hp.1.pos)) y0 : 0 < (p : ℝ)⁻¹ * _)
  have := QuotientAddGroup.discreteTopology (N := B.toAddSubgroup) B.isOpen
  let := AddSubgroup.torsionBy.zmodModule (A := ℂ_[p] ⧸ B.toAddSubgroup) (n := p)
  let L (v : F) : AddSubgroup.torsionBy (ℂ_[p] ⧸ B.toAddSubgroup) p := ⟨l v, AddSubgroup.torsionBy.nsmul_iff.2 ((QuotientAddGroup.eq_zero_iff (p • l v)).2 (mem_closedBall_zero_iff.2 (by
    rw [nsmul_eq_mul, norm_mul, norm_prime_padicComplex₁₁]; exact mul_le_mul_of_nonneg_left (m (Set.mem_univ v)) (by positivity))))⟩
  have := (forall_dual_apply_eq_zero_iff (ZMod p) (L (u y) - L y)).1 fun φ => (map_sub ..).trans (sub_eq_zero.2 (congrFun (t (φ ∘ L) ⟨continuous_of_discreteTopology.comp ((QuotientAddGroup.continuous_mk.comp h.1).subtype_mk _),
    fun v n => (congrArg φ (Subtype.ext (congrArg QuotientAddGroup.mk (h.2.1 v n)) : L v = 0)).trans φ.map_zero, fun a b c d => (congrArg φ (Subtype.ext (congrArg QuotientAddGroup.mk (h.2.2 a b c d)) : L (a * c) = L a + L c)).trans (φ.map_add (L a) (L c))⟩) y))
  have := mem_closedBall_zero_iff.1 ((QuotientAddGroup.eq_zero_iff (l (u y) - l y)).1 (congrArg Subtype.val this))
  rw [show l (u y) = β * l y from congrFun e y, ← sub_one_mul, norm_mul] at this
  exact le_of_mul_le_mul_right this y0
variable [TotallyDisconnectedSpace F] {x : I → F} (hF : AbsoluteGrothendieck.SecondMomentDistributions.ProP p F) (fr : HyperbolicCurves.njF p x)
include hF fr
omit O in
theorem w1_c {A : Type} [TopologicalSpace A] [T2Space A] {φ : F → A} (c : Continuous φ) (h : ∀ y i, φ (y * x i) = φ y) (y) : φ y = φ 1 := by
  let D : Subgroup F := ⟨⟨⟨{z | ∀ y, φ (y * z) = φ y}, fun a b y => by rw [← mul_assoc, b, a]⟩, by simp⟩, fun {z} a y => by rw [← a, inv_mul_cancel_right]⟩
  simpa using closure_minimal ((Subgroup.closure_le D).2 (Set.range_subset_iff.2 fun i y => h y i)) (by
    change IsClosed {z | ∀ y, _}
    rw [Set.ofPred_forall]; exact isClosed_iInter fun y => isClosed_eq (by fun_prop) continuous_const) (HyperbolicCurves.dense_closure_range_of_proP fr (ProPGrothendieck.MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ hF) y) 1
omit O in
theorem additive_eq_zero_of_generators {A : Type} [TopologicalSpace A] [T2Space A] [AddCommGroup A] {φ : F → A} (c : Continuous φ) (a : ∀ y z, φ (y * z) = φ y + φ z) (h : ∀ i, φ (x i) = 0) (y) : φ y = 0 :=
  (w1_c hF fr c (fun y i => by rw [a, h, add_zero]) y).trans (by simpa using a 1 1)
theorem w1_ex (o : IsOpen (O : Set F)) (w : I → F ⧸ O → ℤ_[p]) : ∃ c : F → F ⧸ O → ℤ_[p], Continuous c ∧ (∀ u v γ, c (u * v) γ = c u γ + c v (γ * u)) ∧ ∀ i, c (x i) = w i := by
  have := QuotientGroup.discreteTopology o
  have c1 : Continuous fun a : padicWreathProduct O p => a.1 := continuous_fst
  have c2 : Continuous fun a : padicWreathProduct O p => a.2 := continuous_snd
  have ev : Continuous fun z : (F ⧸ O → ℤ_[p]) × (F ⧸ O) => z.1 z.2 := continuous_prod_of_discrete_right.2 fun γ => continuous_apply γ
  have : IsTopologicalGroup (padicWreathProduct O p) :=
    { continuous_mul := (continuous_pi fun γ => ((continuous_apply γ).comp (c1.comp continuous_fst)).add (ev.comp ((c1.comp continuous_snd).prodMk (continuous_const.mul (QuotientGroup.continuous_mk.comp (c2.comp continuous_fst)))))).prodMk
        ((c2.comp continuous_fst).mul (c2.comp continuous_snd))
      continuous_inv := (continuous_pi fun γ => (ev.comp (c1.prodMk (continuous_const.mul (QuotientGroup.continuous_mk.comp c2.inv)))).neg).prodMk c2.inv }
  have : CompactSpace (padicWreathProduct O p) := inferInstanceAs (CompactSpace (_ × F))
  have : TotallyDisconnectedSpace (padicWreathProduct O p) := inferInstanceAs (TotallyDisconnectedSpace (_ × F))
  let π : padicWreathProduct O p →* F := .mk' (·.2) fun _ _ => rfl
  let ι : F →* padicWreathProduct O p := .mk' (fun v => (0, v)) fun u v => Prod.ext (funext fun _ => (add_zero 0).symm) rfl
  let κ : Multiplicative (F ⧸ O → ℤ_[p]) →* padicWreathProduct O p := .mk' (fun a => (a.toAdd, 1)) fun u v => Prod.ext (funext fun γ => show u.toAdd γ + v.toAdd γ = u.toAdd γ + v.toAdd (γ * 1) by simp) (mul_one _).symm
  have hG : AbsoluteGrothendieck.SecondMomentDistributions.ProP p (padicWreathProduct O p) := fun N o n => by
    have := N.quotient_finite_of_isOpen o
    refine IsPGroup.iff_card.1 fun q => ?_
    obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective N q
    obtain ⟨e, he⟩ := hF (N.comap ι) (o.preimage (continuous_const.prodMk continuous_id)) inferInstance
    have a : ι (π (q ^ p ^ e)) ∈ N := map_pow π q _ ▸ he ▸ (N.comap ι).pow_index_mem (π q)
    obtain ⟨b, hb⟩ : ∃ b, q ^ p ^ e = κ b * ι (π (q ^ p ^ e)) := ⟨.ofAdd (q ^ p ^ e).1, Prod.ext (funext fun _ => (add_zero _).symm) (one_mul _).symm⟩
    have t : Tendsto (fun n => κ (b ^ p ^ n)) atTop (𝓝 1) := Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun γ => by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (by simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.1.one_lt))).mul_const (b.toAdd γ)) tendsto_const_nhds
    obtain ⟨m, hm⟩ := (t.eventually (o.mem_nhds N.one_mem)).exists
    refine ⟨e + m, ?_⟩
    rw [pow_add, pow_mul, ← map_pow, hb, map_mul, show QuotientGroup.mk' N (ι _) = 1 from (QuotientGroup.eq_one_iff _).2 a, mul_one, ← map_pow, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 hm
  have up {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (hG : AbsoluteGrothendieck.SecondMomentDistributions.ProP p G) (α : I → G) : ∃! s : F →* G, Continuous s ∧ s ∘ x = α :=
    HyperbolicCurves.em_up _ _ fun N => have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen; have := N.isNormal'; fr _ ((hG _ N.isOpen N.isNormal').elim fun _ => .of_card) _
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := up hG fun i => (w i, x i)
  have s3 : ∀ i, s (x i) = (w i, x i) := congrFun s2
  have s4 : π.comp s = .id F := (up hF _).unique ⟨c2.comp s1, funext fun i => congrArg π (s3 i)⟩ ⟨continuous_id, rfl⟩
  exact ⟨fun v => (s v).1, c1.comp s1, fun u v γ => (congrArg (·.1 γ) (map_mul s u v)).trans (congrArg (fun z : F => (s u).1 γ + (s v).1 (γ * z)) (DFunLike.congr_fun s4 u)), fun i => congrArg (·.1) (s3 i)⟩
omit [O.Normal] in
theorem w1_key [Fintype I] (cr : IsOpenCharacteristicSubgroup O) {s : MulAut F} (cs : Continuous s) {N : ℕ} (N0 : 0 < N) (t : ∀ y, y⁻¹ * (s ^ N) y ∈ O) {a : ℂ_[p]} (a1 : ‖a‖ ≤ 1)
    (h : ∀ (l : F → ℂ_[p]) β, IsZeroExtendedHom O l → l ≠ 0 → l ∘ s = β • l → β ^ N = a) : ‖1 - a‖ ≤ ‖(O.index : ℂ_[p])‖ := by
  have := normal_of_Cr cr
  have := O.quotient_finite_of_isOpen cr.1
  have := Fintype.ofFinite (F ⧸ O)
  have := QuotientGroup.discreteTopology cr.1
  have ke := (Ke_of_Cr cr cs).2
  let A : Submodule ℂ_[p] (F → ℂ_[p]) := ⟨⟨⟨{φ | Continuous φ ∧ ∀ o ∈ O, ∀ y, φ (o * y) + φ 1 = φ o + φ y}, fun a b => ⟨a.1.add b.1, fun o m y => by simp only [Pi.add_apply]; linear_combination a.2 o m y + b.2 o m y⟩⟩,
    continuous_const, by simp⟩, fun c _ a => ⟨a.1.const_smul c, fun o m y => by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * a.2 o m y⟩⟩
  have mk o (m : o ∈ O) (y : F) : ((o * y : F) : F ⧸ O) = y := by rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff o).2 m, one_mul]
  have ou (y : F) : ∃ o ∈ O, (y : F ⧸ O).out = o * y := ⟨_, Subgroup.Normal.mem_comm ‹_› (QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm), (inv_mul_cancel_right _ _).symm⟩
  let S : End ℂ_[p] A := (LinearMap.funLeft _ _ s).restrict fun φ m => ⟨m.1.comp cs, fun o n y => by simpa using m.2 _ ((ke o).2 n) (s y)⟩
  have Sp n φ : ((S ^ n) φ).1 = φ.1 ∘ ⇑(s ^ n) := n.rec rfl fun n q => by rw [pow_succ', pow_succ]; exact congrArg (· ∘ s) q
  let j : (F ⧸ O → ℂ_[p]) →ₗ[ℂ_[p]] A := (LinearMap.funLeft _ _ QuotientGroup.mk).codRestrict A fun ψ => ⟨(continuous_of_discreteTopology (f := ψ)).comp QuotientGroup.continuous_mk, fun o m y => by
    simp [mk o m, (QuotientGroup.eq_one_iff o).2 m, add_comm]⟩
  have jr (φ : A) (e : ∀ o ∈ O, φ.1 o = φ.1 1) : φ ∈ j.range := ⟨φ.1 ∘ Quotient.out, Subtype.ext (funext fun y => by
    obtain ⟨o, m, q⟩ := ou y
    exact (congrArg φ.1 q).trans (by linear_combination φ.2.2 o m y + e o m))⟩
  let ι : A →ₗ[ℂ_[p]] I × (F ⧸ O) → ℂ_[p] := (LinearMap.funLeft _ _ (fun z => z.2.out * x z.1) - LinearMap.funLeft _ _ fun z => z.2.out) ∘ₗ A.subtype
  have hι (φ : A) i (y : F) : ι φ (i, ↑y) = φ.1 (y * x i) - φ.1 y := by
    obtain ⟨o, m, q⟩ := ou y
    change φ.1 ((y : F ⧸ O).out * x i) - φ.1 (y : F ⧸ O).out = _
    rw [q, mul_assoc]; linear_combination φ.2.2 o m (y * x i) - φ.2.2 o m y
  choose d d1 d2 d3 using fun i => w1_ex hF fr cr.1 fun k γ => if (k, γ) = (i, 1) then 1 else 0
  have d0 i γ : d i 1 γ = 0 := by simpa using d2 i 1 1 γ
  let c (z : I × (F ⧸ O)) : A := ⟨fun y => zC p (d z.1 y z.2⁻¹), SurfaceActionWeightCriterion.continuous_zC.comp ((continuous_apply _).comp (d1 _)), fun o m y => by simp [d2, d0, (QuotientGroup.eq_one_iff o).2 m]⟩
  let e : A := ⟨1, continuous_const, by simp⟩
  have dc (φ : A) : ∑ z, ι φ z • c z = φ - φ.1 1 • e := Subtype.ext (funext fun y => by
    have := w1_c hF fr (φ - ∑ z, ι φ z • c z).2.1 (fun y i => by
      simp only [AddSubgroupClass.coe_sub, Submodule.coe_sum, Pi.sub_apply, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, c, d2, d3, map_add, mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single (i, ↑y) (f := fun z => ι φ z * zC p (ite _ _ _)) (fun z _ n => by rw [if_neg, map_zero, mul_zero]; exact fun o => n (Prod.ext (Prod.mk.inj o).1.symm (inv_mul_eq_one.1 (Prod.mk.inj o).2))) (by simp), hι]
      simp; ring) y
    simp only [AddSubgroupClass.coe_sub, Submodule.coe_sum, Pi.sub_apply, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, c, e, d0, map_zero, mul_zero, Finset.sum_const_zero, Pi.one_apply] at this ⊢
    linear_combination -this)
  let v : A →ₗ[ℂ_[p]] ℂ_[p] := LinearMap.proj 1 ∘ₗ A.subtype
  have := FiniteDimensional.of_injective (ι.prod v) ((injective_iff_map_eq_zero _).2 fun φ o => by simpa [show ι φ = 0 from congrArg Prod.fst o, show φ.1 1 = 0 from congrArg Prod.snd o] using (dc φ).symm)
  have tr n (t : ∀ y, y⁻¹ * (s ^ n) y ∈ O) : ∃ b, LinearMap.trace _ _ (S ^ n) = 1 + O.index * zC p b := by
    have := VirtuallySolubleAction.trace_matrix_eq_trace_sum_smulRight_mul ι c (S ^ n)
    rw [show ∑ z, (LinearMap.proj z ∘ₗ ι).smulRight (c z) = 1 - v.smulRight e from LinearMap.ext fun φ => by simpa [v] using dc φ, sub_mul, one_mul, map_sub,
      show v.smulRight e * S ^ n = v.smulRight e from LinearMap.ext fun φ => by simp [v, Sp], LinearMap.trace_smulRight] at this
    refine ⟨∑ i, d i ((s ^ n) (x i)) 1, (eq_add_of_sub_eq' this.symm).trans (congrArg _ ?_)⟩
    rw [Matrix.trace, Fintype.sum_prod_type, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun γ _ => ?_).trans ((Finset.sum_const (zC p (d i ((s ^ n) (x i)) 1))).trans (by simp [Subgroup.index])) 
    change ((S ^ n) _).1 _ - ((S ^ n) _).1 _ = _
    simp only [Sp, Function.comp, c, map_mul, d2, map_add, add_sub_cancel_left]
    rw [← QuotientGroup.eq.2 (t _), QuotientGroup.out_eq', inv_mul_cancel]
  obtain ⟨b, t1⟩ := tr N t
  obtain ⟨b', t2⟩ := tr 0 (by simp)
  have := w1_tr j (fun _ _ o => funext fun γ => γ.induction_on (congrFun (congrArg Subtype.val o))) S (fun ψ => jr _ fun o m => congrArg ψ ((QuotientGroup.eq_one_iff _).2 ((ke o).2 m) |>.trans (by simp))) N0
    (fun ψ => Subtype.ext ((Sp _ _).trans (funext fun y => congrArg ψ (QuotientGroup.eq.2 (t y)).symm))) (a := a) fun φ β n ⟨ψ, q⟩ => by
    refine h (Set.indicator O (φ.1 · - φ.1 1)) β ⟨(IsClopen.continuous_indicator ⟨O.isClosed_of_isOpen cr.1, cr.1⟩ (φ.2.1.sub continuous_const)), fun y m => Set.indicator_of_notMem m _, fun y a z b => ?_⟩
      (fun o => n (jr φ fun y m => sub_eq_zero.1 ((Set.indicator_of_mem m _).symm.trans (congrFun o y)))) (funext fun y => ?_)
    · rw [Set.indicator_of_mem a, Set.indicator_of_mem b, Set.indicator_of_mem (O.mul_mem a b)]; linear_combination φ.2.2 y a z
    by_cases m : y ∈ O
    · have r (y : F) : ψ ↑y = φ.1 (s y) - β * φ.1 y := congrFun (congrArg Subtype.val q) y
      have := r 1
      rw [← mul_one (1 : F), ← mk y m, mul_one, mul_one, r, map_one] at this
      rw [Function.comp, Pi.smul_apply, Set.indicator_of_mem m, Set.indicator_of_mem ((ke y).2 m), smul_eq_mul]; linear_combination this
    · rw [Function.comp, Pi.smul_apply, Set.indicator_of_notMem m, Set.indicator_of_notMem (mt (ke y).1 m), smul_zero]
  rw [← pow_zero S, t1, t2, finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, ← Subgroup.index] at this
  rw [show 1 - a = O.index * zC p 1 * (1 - a) - O.index * zC p b + a * (O.index * zC p b') by rw [map_one]; linear_combination this, sub_eq_add_neg]
  have k z : ‖O.index * zC p z‖ ≤ ‖(O.index : ℂ_[p])‖ := by rw [norm_mul, norm_zC]; exact mul_le_of_le_one_right (norm_nonneg _) z.norm_le_one
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (by rw [norm_neg]; exact k _))) ?_) <;> rw [norm_mul]
  · exact (mul_le_of_le_one_right (norm_nonneg _) (by rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simpa using a1))).trans (k _)
  · exact (mul_le_of_le_one_left (norm_nonneg _) a1).trans (k _)
omit hF fr [O.Normal]
theorem w1_of (dp : ProfiniteDepthStatement) : W1 := by
  intro p hp F _ _ _ _ _ s q h2 hF ⟨h, a, fs⟩ cs hq H l m hl hm
  have fr : HyperbolicCurves.njF p fun i => (a i).1 := fun P _ _ g α => by
    obtain ⟨t, ⟨t1, t2⟩, t3⟩ := fs P g α
    refine ⟨t.comp ((MonoidHom.id F).codRestrict ⊤ fun _ => trivial), ⟨t1.comp_continuous (continuous_id.subtype_mk _), funext t2⟩, fun u o => ?_⟩
    rw [← t3 (u.comp (Subgroup.subtype _)) ⟨o.1.comp_continuous continuous_subtype_val, congrFun o.2⟩]; rfl
  generalize (fun i => (a i).1) = x at fr
  have ad {A : Type} [AddGroup A] [TopologicalSpace A] {l : F → A} (o : IsZeroExtendedHom ⊤ l) y z := o.2.2 y trivial z trivial
  by_cases ss : ∀ i j : Fin h, i = j
  · have k y z (o : ∀ i, l (x i) * m z = l z * m (x i)) : l y * m z = l z * m y := sub_eq_zero.1 (additive_eq_zero_of_generators hF fr (φ := fun y => l y * m z - l z * m y) ((hl.1.mul continuous_const).sub (continuous_const.mul hm.1))
      (fun u v => by rw [ad hl, ad hm]; ring) (fun i => sub_eq_zero.2 (o i)) y)
    exact fun y z => k y z fun i => (k z (x i) fun j => by rw [ss i j]).symm
  exfalso
  push Not at ss
  obtain ⟨i, j, ij⟩ := ss
  have fin : Finite {f : F → ZMod p // IsZeroExtendedHom ⊤ f} := .of_injective (fun f => f.1 ∘ x) fun f g e => Subtype.ext (funext fun y => sub_eq_zero.1 (additive_eq_zero_of_generators hF fr (f.2.1.sub g.2.1)
    (fun u v => by simp only [Pi.sub_apply, ad f.2, ad g.2]; ring) (fun i => sub_eq_zero.2 (congrFun e i)) y))
  obtain ⟨c, dp⟩ := dp p F ⊤ hF fin ⟨isOpen_univ, fun _ _ _ _ => trivial⟩
  obtain ⟨M, M0, pp, q1⟩ : ∃ M, 0 < M ∧ IsFrattiniTrivial p (s ^ M) ∧ ‖zC p q ^ M - 1‖ ≤ (p : ℝ)⁻¹ := by
    obtain ⟨n, n', lt, e⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => (PadicInt.toZMod q.1 ^ n, fun f : {f : F → ZMod p // IsZeroExtendedHom ⊤ f} => f.1 ∘ ⇑(s ^ n) ∘ x)) fun _ => Set.mem_univ _
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' lt.le
    refine ⟨M, by omega, ⟨continuous_coe_pow cs M, fun f o => funext fun y => ?_⟩, ?_⟩
    · obtain ⟨y, rfl⟩ := (s ^ n).surjective y
      exact sub_eq_zero.1 (additive_eq_zero_of_generators hF fr (φ := fun y => f ((s ^ M) ((s ^ n) y)) - f ((s ^ n) y)) ((o.1.comp ((continuous_coe_pow cs _).comp (continuous_coe_pow cs _))).sub (o.1.comp (continuous_coe_pow cs _))) (fun u v => by simp only [map_mul, ad o]; ring)
        (fun i => sub_eq_zero.2 (by simpa [pow_add] using (congrFun (congrFun (congrArg Prod.snd e) ⟨f, o⟩) i).symm)) y)
    · have : PadicInt.toZMod (q.1 ^ M - 1) = 0 := by simpa [pow_add, sub_eq_zero, (q.isUnit.map PadicInt.toZMod).ne_zero] using (congrArg Prod.fst e).symm
      rw [← map_pow, ← map_one (zC p), ← map_sub, norm_zC]
      simpa using (PadicInt.norm_le_pow_iff_mem_span_pow _ 1).2 (by rwa [pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod])
  have q0 : zC p q ≠ 0 := (q.isUnit.map _).ne_zero
  have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.1.one_lt)
  have p0 : 0 < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hp.1.pos)
  have r0 : 0 < ‖zC p q ^ M - 1‖ := norm_pos_iff.2 fun o => hq (isOfFinOrder_iff_pow_eq_one.2 ⟨M, M0, Units.ext (zC_injective (by simpa [sub_eq_zero] using o))⟩)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (mul_pos (pow_pos p0 c) r0) p1
  choose d d1 d2 d3 using fun i => w1_ex (O := ⊤) hF fr isOpen_univ fun k _ => if i = k then 1 else 0
  have L i : IsZeroExtendedHom ⊤ (d i · 1) := ⟨(continuous_apply _).comp (d1 i), by simp, fun u _ v _ => (d2 ..).trans (congrArg _ (congrArg _ (QuotientGroup.subsingleton_quotient_top.elim _ _)))⟩
  have z {l : F → ℤ_[p]} (o : IsZeroExtendedHom ⊤ l) : l 1 = 0 := by simpa using ad o 1 1
  let O : Subgroup F := ⟨⟨⟨{y | ∀ l : F → ℤ_[p], IsZeroExtendedHom ⊤ l → (p : ℤ_[p]) ^ n ∣ l y}, fun a b l o => ad o _ _ ▸ (a l o).add (b l o)⟩, fun l o => z o ▸ dvd_zero _⟩,
    fun {y} a l o => by rw [eq_neg_of_add_eq_zero_left ((ad o _ _).symm.trans ((congrArg l (inv_mul_cancel y)).trans (z o)))]; exact (a l o).neg_right⟩
  let t i : F →* Multiplicative (ZMod (p ^ n)) := .mk' (fun y => .ofAdd (PadicInt.toZModPow n (d i y 1))) fun u v => by rw [ad (L i), map_add]; rfl
  have kt i y : y ∈ (t i).ker ↔ (p : ℤ_[p]) ^ n ∣ d i y 1 := by rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]; rfl
  have cr : IsOpenCharacteristicSubgroup O := ⟨Subgroup.isOpen_mono (H₁ := ⨅ i, (t i).ker) (fun y a l o => by
    rw [show l y = ∑ i, d i y 1 * l (x i) from sub_eq_zero.1 (additive_eq_zero_of_generators hF fr (φ := fun y => l y - ∑ i, d i y 1 * l (x i)) (o.1.sub (continuous_finsetSum _ fun i _ => (L i).1.mul continuous_const))
      (fun u v => by simp only [ad o, fun i => ad (L i) u v, add_mul, Finset.sum_add_distrib]; ring) (by simp [d3]) y)]
    exact Finset.dvd_sum fun i _ => ((kt i y).1 (Subgroup.mem_iInf.1 a i)).mul_right _) (by
      rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun i => (isOpen_discrete {0}).preimage ((ProPGrothendieck.SurfaceGroupOuterActions.A.continuous_toZModPow_reduction (p := p) n).comp (L i).1)),
    fun k ck y a l o => a (l ∘ k) (isForm_comp_of_isOpenInvariant o ck ⟨isOpen_univ, by simp⟩)⟩
  obtain ⟨u1, u2⟩ := dp _ pp n O (by simp [O])
  rw [← pow_mul] at u1 u2
  have q2 := (HyperbolicCurves.norm_pow_sub_one_le_and_padicLogNearOne_pow h2 q1 (p ^ (n + c))).1
  have := w1_key hF fr cr cs (mul_pos M0 (pow_pos hp.1.pos _)) u1 (a := (zC p q ^ M) ^ p ^ (n + c)) (by rw [← map_pow, ← map_pow, norm_zC]; exact PadicInt.norm_le_one _) fun l β o l0 e => by
    obtain ⟨k, k0, b⟩ := isOfFinOrder_iff_pow_eq_one.1 (H O cr l β o l0 e)
    have w N : l ∘ ⇑(s ^ N) = β ^ N • l := N.rec (by simp) fun N i => by rw [pow_succ, pow_succ, mul_smul, ← e]; exact congrArg (· ∘ s) i
    refine HyperbolicCurves.pow_injective_of_norm_sub_one_le h2 (norm_eigenvalue_sub_one_le_inv o l0 (w _) u2) q2 k0.ne' ?_
    rw [← pow_mul (zC p q), pow_right_comm, pow_right_comm (zC p q), show β ^ k = zC p q ^ k from (div_eq_one_iff_eq (pow_ne_zero _ q0)).1 ((div_pow ..).symm.trans b)]
  obtain ⟨e, he⟩ : (p ^ n * p ^ n) ∣ O.index := by
    have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.1.ne_zero⟩
    refine .trans (Eq.dvd ?_) (Subgroup.index_dvd_of_le (K := ((t i).prod (t j)).ker) fun y a => Prod.ext ((kt i y).2 (a _ (L i))) ((kt j y).2 (a _ (L j))))
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 fun w => ⟨x i ^ w.1.toAdd.val * x j ^ w.2.toAdd.val, by
      simp only [map_mul, map_pow]; simp [t, d3, ij, ij.symm, ← ofAdd_nsmul]⟩]
    simp
  rw [norm_sub_rev, lifting_the_exponent_norm_pow_sub_one h2 q1, he] at this
  simp only [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, norm_prime_padicComplex₁₁, pow_add, mul_assoc] at this
  exact (hn.trans_le (le_of_mul_le_mul_left this (pow_pos p0 n))).not_ge (mul_le_of_le_one_right (pow_pos p0 n).le (IsUltrametricDist.norm_natCast_le_one _ _))
end ProPGrothendieck.SO.C
