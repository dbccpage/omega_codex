import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasure.ThetaCocycle
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.MixedLevelCochains.Level
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.HaarCosetSums
noncomputable section
namespace ArtinAllFields.Kron.KroneckerKatzMeasure
open Matrix NumberField Filter Topology ArtinSoluble.Z.K.Ad
open ArtinSoluble.Z.K (Af Pl idem cob box CMTypeData Witt psi schwartz coset gauss herm Induces)
local notation:10000 n "!" => Nat.factorial n
open ArtinSoluble.L.Op (IsThetaAdmissible IsForm frac)
open ArtinSoluble.L.Op.Ker (kr sqf isForm_squareForm herm_squareForm)
open ArtinSoluble.Z.K.Katz (bx pe padicEmb_eq_padicEmbHom padicEmbHom_algebraMap)
open ArtinSoluble.C.Zeta (UnitsAt hecke)
open ArtinSoluble.C.Zeta.MixedLevelCochains (Setup IsFund GlobalUnits)
open ArtinSoluble.C.Zeta.Flip (transform)
open ArtinSoluble.C.Zeta.Cones (unit kuhnInt)
variable {E K J : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] [Fintype J] [DecidableEq J] {O U : Set (J → Af E)}
  {p r : ℕ} [hp : Fact p.Prime] {X : CMTypeData E p} {χ : Eˣ →* Witt p} {V Mx : Set (ArtinSoluble.Z.K.Pl K)} (S : Setup (K := K) X r V Mx) (β : Module.Basis J E K) {u : Fin r → Kˣ}

structure IsInv (φ : K × UnitsAt V → ℂ) : Prop where
  test : ArtinSoluble.C.Zeta.IsTest V ∅ 0 φ
  inv : ∀ g : UnitsAt V, g.1 ∈ GlobalUnits K → ArtinSoluble.C.Zeta.pull g φ = φ

open ArtinSoluble.C.Zeta ArtinSoluble.C.Zeta.Cones in
theorem exists_unfold (hu : IsFund u) : ∃ (l : _) (s : ℤˣ), (∀ m i, unit l m i = (‖S.σ i (∏ j, u j ^ m j : Kˣ).val‖ ^ 2)⁻¹) ∧
    ∀ w ≥ 2, 2 * Units.torsionOrder E ∣ w + 1 → ∀ φ, IsInv φ →
      kuhnInt l (fun h => ∑' x, transform V φ x * term w (S.σ · x) h) = (s : ℤ) * (Units.torsionOrder K * hecke V S.σ φ (w + 1)) := by
  obtain ⟨l, hl⟩ : ∃ l : Fin r → Fin (r + 1) → ℝ, ∀ j i, l j i = Real.log ‖S.σ i (u j)‖ * -2 := ⟨_, fun _ _ => rfl⟩
  have un (m : Fin r → ℤ) : ∏ j, u j ^ m j ∈ GlobalUnits K := prod_mem fun j _ => zpow_mem (hu.un j) _
  have eq (m i) : unit l m i = (‖S.σ i (∏ j, u j ^ m j : Kˣ).val‖ ^ 2)⁻¹ := by
    refine (congrArg Real.exp ?_).trans (Real.exp_log (inv_pos.2 (pow_pos (norm_pos_iff.2 ((map_ne_zero _).2 (Units.ne_zero _))) _)))
    rw [Real.log_inv, Real.log_pow, Units.coe_prod, map_prod, norm_prod, Real.log_prod fun _ _ => norm_ne_zero_iff.2 ((map_ne_zero _).2 (Units.ne_zero _)),
      ← neg_mul, Finset.mul_sum]
    exact Fintype.sum_congr _ _ fun j => by simp [hl]; ring
  have one (m) : ∏ i, unit l m i = 1 := by simp only [eq, Finset.prod_inv_distrib, Finset.prod_pow, ← norm_prod, S.norm_prod_embeddings_unit (un m), one_pow, inv_one]
  have ind : LinearIndependent ℝ (vecCons 1 l) := by
    refine linearIndependent_finCons.2 ⟨Fintype.linearIndependent_iff.2 fun c e => hu.indep c (S.bij.2.forall.2 fun i => ?_), fun h => ?_⟩
    · obtain i | i := i <;> simpa [hl, ← mul_assoc, ← Finset.sum_mul] using congrFun e i
    obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h
    have z (j) : ∑ i, l j i = 0 := by simpa [unit, ← Real.exp_sum, Pi.single_apply] using one (Pi.single j 1)
    have := congrArg (∑ i, · i) e
    simp only [Finset.sum_apply] at this
    rw [Finset.sum_comm] at this
    exact r.cast_add_one_ne_zero (R := ℝ) (by simpa [← Finset.mul_sum, z] using this.symm)
  obtain ⟨s, H⟩ := exists_unfolds ind one
  refine ⟨l, s, eq, fun w w2 dv φ hφ => ?_⟩
  obtain ⟨G, le, idx, mem⟩ : ∃ G ≤ GlobalUnits K, G.relIndex (GlobalUnits K) = Units.torsionOrder K ∧ ∀ x, x ∈ G ↔ ∃ m : Fin r → ℤ, x = ∏ j, u j ^ m j :=
    ⟨_, hu.le 1, (hu.index 1).trans (by simp), fun x => by simp only [pow_one, Subgroup.mem_closure_range_iff_of_fintype]⟩
  obtain ⟨η, hη⟩ : ∃ η : (Fin r → ℤ) → Kˣ, ∀ m, ∏ j, u j ^ m j = η m := ⟨_, fun _ => rfl⟩
  simp only [hη] at un eq mem
  have fin := idx.trans_ne (Units.torsionOrder_ne_zero K)
  have per : GlobalUnits K ≤ periods fun x : Kˣ => MixedLevelCochains.term S.σ φ (w + 1) x := fun g hg => S.term_per hφ.1 dv ⟨g, fun v _ => hg v trivial⟩ hg (hφ.2 _ hg)
  have sum := (MixedLevelCochains.hasSum_sub le fin per (S.summable hφ.1 (by omega) le_rfl (by simp))).mul_left ((w ! : ℂ) ^ (r + 1) * vol V)
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable (Kˣ ⧸ G) := (Units.val_injective.comp Quotient.out_injective).countable
  have int (x : K) : transform V φ x * ∫ h in orth _, term w (S.σ · x) h = (w ! : ℂ) ^ (r + 1) * vol V * MixedLevelCochains.term S.σ φ (w + 1) x := by
    rw [(integral_term w _).2.1, transform, MixedLevelCochains.term, MixedLevelCochains.ft]; ring
  refine (congrArg (kuhnInt l) (funext fun h => ?_)).trans ((H (fun (x : Kˣ ⧸ G) h => transform V φ x.out * term w (S.σ · x.out) h)
    (fun x => (integral_term w _).1.const_mul _) (sum.summable.norm.congr fun x => ?_)).trans ?_)
  rotate_left
  · simp only [← int, norm_mul, MeasureTheory.integral_const_mul, (integral_term w _).2.2]
  · simp only [MeasureTheory.integral_const_mul, int]; rw [sum.tsum_eq, idx, MixedLevelCochains.hecke_eq, Nat.add_sub_cancel]; ring
  have inj : Function.Injective fun z : (Kˣ ⧸ G) × (Fin r → ℤ) => ((η z.2)⁻¹ * z.1.out).1 := fun ⟨x, m⟩ ⟨y, n⟩ e => by
    replace e := Units.val_injective e
    obtain rfl : x = y := by
      simpa [fun m => (QuotientGroup.eq_one_iff _).2 ((mem _).2 ⟨m, rfl⟩)] using congrArg (QuotientGroup.mk (s := G)) e
    exact congrArg _ (unit_injective ind (funext fun i => by rw [eq, eq, show η m = η n by simpa using e]))
  rw [← inj.tsum_eq fun x hx => ?_]
  swap
  · have x0 : x ≠ 0 := fun e => hx (by simp [e, term])
    obtain ⟨g, e⟩ := QuotientGroup.mk_out_eq_mul G (.mk0 x x0)
    obtain ⟨m, k⟩ := (mem g).1 g.2
    exact ⟨(QuotientGroup.mk (.mk0 x x0), m), by simp only [e, k, inv_mul_cancel_comm_assoc]; rfl⟩
  refine tsum_congr fun ⟨x, m⟩ => congrArg₂ _ ?_ ?_
  · have hg := inv_mem (un m)
    refine congrArg ((vol V : ℂ) * ·) ((MixedLevelCochains.fourier_unit_mul S.finite (MixedLevelCochains.test_periods hφ.1 _) ⟨_, fun v _ => hg v trivial⟩).trans ?_)
    conv_rhs => rw [← hφ.2 ⟨_, fun v _ => hg v trivial⟩ hg]
    rfl
  simp only [term, Units.val_mul, _root_.map_mul, ← star_pow, Pi.mul_apply, Finset.prod_mul_distrib, mul_pow, S.prod_pow (inv_mem (un m)) dv, Finset.prod_pow, one,
    one_pow, one_mul, norm_mul]
  simp only [eq, Units.val_inv_eq_inv_val, map_inv₀, norm_inv, inv_pow, mul_assoc, mul_left_comm (_ ^ 2 : ℝ)⁻¹]

def sumOfSquaresForm (a : K) : Matrix J J ℂ := ∑ i, ((‖S.σ i a‖ ^ 2)⁻¹ : ℝ) • sqf (S.σ i) β

def nm : MvPolynomial J ℂ := ∏ i, ∑ j, .X j * .C (S.σ i (β.traceDual j))

theorem hermitian_metric_eq_sum (a z w) : herm (sumOfSquaresForm S β a) z w = ∑ i, ((‖S.σ i a‖ ^ 2)⁻¹ : ℝ) * (S.σ i ∘ β ⬝ᵥ z) * star (S.σ i ∘ β ⬝ᵥ w) := by
  have := β.index_nonempty
  simp only [mul_assoc, ← herm_squareForm]
  simp only [herm, sumOfSquaresForm, sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, Complex.real_smul]

variable (q : IsQuad X χ)
include q

theorem res_eq (i) : S.res i = ⟨_, auxElement_mem X⟩ := Subtype.ext (Finset.mem_singleton.1 (Φ_eq (X := X) q.rank ▸ S.mem i))

theorem σ_alg (i a) : S.σ i (algebraMap E K a) = sg X a := by rw [← S.res_apply, res_eq S q]

theorem trace_norm (x : K) : sg X (Algebra.trace E K x) = ∑ i, S.σ i x ∧ sg X (Algebra.norm E x) = ∏ i, S.σ i x := by
  simpa [res_eq S q] using S.trace_norm ⟨_, auxElement_mem X⟩ x

theorem σ_repr (i) (x : K) : S.σ i ∘ β ⬝ᵥ sg X ∘ β.equivFun x = S.σ i x := by
  conv_rhs => rw [← β.sum_equivFun x]
  simp only [map_sum, Algebra.smul_def, _root_.map_mul, σ_alg S q]; exact dotProduct_comm ..

theorem exists_eigen : ∃ v : Module.Basis (Fin (r + 1)) ℂ (J → ℂ), (∀ i, v i = S.σ i ∘ β.traceDual) ∧ ∀ z i, v.repr z i = S.σ i ∘ β ⬝ᵥ z := by
  have sum (z : J → ℂ) : ∑ i, (S.σ i ∘ β ⬝ᵥ z) • (S.σ i ∘ β.traceDual) = z := funext fun j => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul, Function.comp_apply, mul_right_comm _ (z _), ← _root_.map_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← (trace_norm S q _).1]; simp
  obtain ⟨v, e⟩ : ∃ v : Module.Basis (Fin (r + 1)) ℂ (J → ℂ), ∀ i, v i = S.σ i ∘ β.traceDual :=
    ⟨basisOfTopLeSpanOfCardEqFinrank (S.σ · ∘ β.traceDual) (fun z _ => (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨_, sum z⟩)
      (by simpa [Module.finrank_eq_card_basis β, Φ_eq q.rank] using S.card), by simp⟩
  refine ⟨v, e, fun z i => ?_⟩
  simp only [← e] at sum
  conv_lhs => rw [← sum z, v.repr_sum_self]

omit q in
variable (X) in
structure Reads (U : Set (J → Af E)) (φ : K × UnitsAt V → ℂ) : Prop where
  unit : ∀ x l, pt X.conn (β.traceDual.equivFun x, β.equivFun l) ∈ U → ∀ v ∈ V, v.valuation K x = 1
  eq : ∀ z, φ z = U.indicator 1 (pt X.conn (β.traceDual.equivFun (z.2.1 : K)⁻¹, β.equivFun z.1))

variable (hV : ∀ v, v ∈ V ↔ v.under (𝓞 E) ∈ X.conn)
include hV

open ArtinSoluble.C.Zeta.Flip.ThetaClass in
include S in
theorem four_eq (t : IsTest O U) {φ} (h : Reads X β U φ) (l) :
    four X.conn U (β.equivFun l) = √(FinitePlace.mk (pr X) (Algebra.discr E β)) * transform V φ l := by
  obtain ⟨V, rfl⟩ := S.finite.exists_finset_coe
  obtain ⟨j, e, k⟩ := ((eventually_sum (four_dist (P := X.conn)) t).and (eventually_sum (m := fun U => U.indicator (1 : (J → Af E) → ℂ))
    (fun _ _ _ _ d => Set.indicator_union_of_disjoint d _) t)).exists
  have P : (({pr X} : Finset (Pl E)) : Set (Pl E)) = X.conn := by simp [conn_eq q.rank]
  have c (z) : cd β 1 X.conn z = pt X.conn (β.traceDual.equivFun z.2, β.equivFun z.1) := funext fun i => by simp [cd, scaledAdelicCoordinates, pt, add_comm]
  have := HaarVolumes.sum_schwartz (P := {pr X}) (V := V) β 1 (by simpa [conn_eq q.rank] using hV) (fun v m => HaarVolumes.dif_eq X.unr <|
      (v.valuation_lt_one_iff_mem (K := K) _).1 (by simpa using S.lt v m)) one_ne_zero (by simp) (A := cells j U) (a := fun _ => 1) (x := Subtype.val)
    (G := fun z => U.indicator 1 (cd β 1 X.conn z)) j.factorial_ne_zero one_ne_zero
    (fun z => by rw [P, ← k, Finset.sum_apply, ← Finset.sum_coe_sort (cells j U)]; rfl)
    (fun z n => by rw [one_mul]; exact h.unit _ _ (c z ▸ Set.mem_of_indicator_ne_zero n)) l
  rw [← e, Finset.sum_apply, ← Finset.sum_coe_sort, funext h.eq]
  refine ((Fintype.sum_congr _ _ fun x => ?_).trans this).trans ?_
  · rw [four_box _ j.factorial_ne_zero, P, one_mul]; exact congrArg _ (funext fun i => by simp [scaledAdelicCoordinates])
  · simp [c, nrm, ArtinSoluble.C.Zeta.ord, HaarVolumes.ab]

theorem theta_cube (hu : IsFund u) (o : Fin (r + 1) ≃ J) : ∃ C : ℂ, C ^ 2 = FinitePlace.mk (pr X) (Algebra.discr E β) * sg X (Algebra.discr E β) ∧
    ∀ w ≥ 2, 2 * Units.torsionOrder E ∣ w + 1 → ∀ U φ, IsTest .univ U → Reads X β U φ → IsInv φ →
      ∑ π : Equiv.Perm (Fin r), (π.sign : ℤ) * theta X (fun a => sumOfSquaresForm S β (∏ j, u j ^ ArtinSoluble.C.Zeta.kuhn 0 π (o.symm a) j : Kˣ)) (nm S β ^ w) 1 U =
        C * (Units.torsionOrder K * hecke V S.σ φ (w + 1)) := by
  obtain ⟨l, s, hl, H⟩ := exists_unfold S hu
  obtain ⟨v, v1, v2⟩ := exists_eigen S β q
  have gram (a b : J → K) : (of fun i j => S.σ i (a (o j))).det * (of fun i j => S.σ i (b (o j))).det =
      sg X (of fun i j => Algebra.trace E K (a i * b j)).det := by
    rw [← det_transpose, ← det_mul, RingHom.map_det, ← det_submatrix_equiv_self o]
    congr 1; ext i j; simp [mul_apply, (trace_norm S q _).1]
  have g1 : (of fun i j => S.σ i (β (o j))).det * ArtinSoluble.C.Zeta.EisensteinKronecker.basisDeterminant o v = 1 := by
    simp only [ArtinSoluble.C.Zeta.EisensteinKronecker.basisDeterminant, v1, Function.comp_apply, gram]
    rw [show (of fun i j => Algebra.trace E K (β i * β.traceDual j)) = 1 by ext; simp [one_apply]]; simp
  have g2 : _ = sg X (Algebra.discr E β) := gram β β
  generalize (of fun i j => S.σ i (β (o j))).det = Δ at g1 g2
  refine ⟨√(FinitePlace.mk (pr X) (Algebra.discr E β)) * (Δ * (s : ℤ)), ?_, fun w w2 dv U φ t h hφ => ?_⟩
  · rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (apply_nonneg _ _), ← g2]
    obtain rfl | rfl := Int.units_eq_one_or s <;> simp [sq]
  have four := four_eq S β q hV t h
  generalize (√(FinitePlace.mk (pr X) (Algebra.discr E β)) : ℂ) = c at four
  have := congrArg (Δ * ·) (ArtinSoluble.C.Zeta.EisensteinKronecker.sum_gauss_eq o v (u := l) (H := fun m => sumOfSquaresForm S β (∏ j, u j ^ m j : Kˣ)) (by simp only [hermitian_metric_eq_sum, hl, v2, implies_true])
    fun l t => Function.extend (sg X ∘ ·) (KroneckerKatzMeasure.four X.conn U) 0 l * (∏ i, t i) ^ w)
  simp only [← mul_assoc Δ, g1, one_mul] at this
  refine ((Fintype.sum_congr _ _ fun π => congrArg _ (congrArg (gauss _) (funext₂ fun l t => ?_))).trans this).trans ?_
  · simp [frac, nm, v1, dotProduct]
  have lin (f) : c * kuhnInt l f = kuhnInt l (c * f ·) := by simp only [kuhnInt, MeasureTheory.integral_const_mul, Finset.mul_sum, mul_left_comm c]
  rw [mul_assoc, mul_assoc, ← H w w2 dv φ hφ, mul_left_comm, lin]
  refine congrArg _ (congrArg _ (funext fun h => ?_))
  have inj : Function.Injective fun l : J → E => sg X ∘ l := (sg X).injective.comp_left
  rw [← inj.tsum_eq (Function.support_subset_iff'.2 fun l hl => by simp [Function.extend_apply' _ _ _ hl]), ← β.equivFun.toEquiv.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  simp only [inj.extend_apply, LinearEquiv.coe_toEquiv, four, v2, σ_repr S β q, ArtinSoluble.C.Zeta.Cones.term, Finset.prod_mul_distrib, Finset.prod_pow, star_prod]
  push_cast; ring

end ArtinAllFields.Kron.KroneckerKatzMeasure
