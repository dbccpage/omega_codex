import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TestFunctions.LargestPole
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TestFunctions.Chart
import Gln.AnabelianGeometry.Foundations.LieTheory.LarsenAlternative.TangentVectors
import Gln.AnabelianGeometry.Foundations.Curves.PointsOverFiniteFields.FrobeniusElements
noncomputable section
open Classical MvPolynomial Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.TestFunctionFixedPoints
open HE TestFunctionExceptionalSet IsCompactTestForm
variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} [hp : Fact C.p.Prime] {S : ValuationSubringSet K} (h : IsAdmissibleCurveCoordinates C ka S)
theorem t_mem {s z} (hz : ValuationLiesOverPoint C s z) (i) : C.t i ∈ below s := by
  show algebraMap K (Cl K) (C.t i) ∈ s
  rw [← sub_add_cancel (algebraMap K (Cl K) (C.t i)) (z i)]
  exact add_mem ((s.valuation_le_one_iff _).1 (hz.2 i).2.le) ((s.valuation_le_one_iff _).1 (k_le s (hz.2 i).1))
theorem k_zero : (0 : Cl K) ∈ kSet (K := K) C.p := ⟨1, le_rfl, by simp [hp.out.ne_zero]⟩
include h
omit hp in
theorem f_pos : 1 ≤ C.f := by
  have := h.2.2.1
  have h1 : 1 < Nat.card ka := Finite.one_lt_card
  rw [h.2.1] at h1
  exact Nat.pos_of_ne_zero fun e => by simp [e] at h1
theorem charP_constantField₄ : CharP ka C.p := by
  have := h.2.2.1
  have := Fintype.ofFinite ka
  exact charP_of_card_eq_prime_pow (by rw [← Nat.card_eq_fintype_card, h.2.1])
theorem cK : CharP K C.p := by
  have := charP_constantField₄ h
  exact charP_of_injective_algebraMap (algebraMap ka K).injective _
omit hp in
theorem Fx_algebraMap (n : ℕ) (a : ka) : Fx C n (algebraMap ka (Cl K) a) := by
  have := h.2.2.1
  have := Fintype.ofFinite ka
  rw [Fx, ← map_pow, pow_mul, ← h.2.1, Nat.card_eq_fintype_card, FiniteField.pow_card_pow]
theorem fixed_aeval_of_fixed {σ : Type} {n : ℕ} {z : σ → Cl K} (hz : ∀ i, Fx C n (z i)) (P : MvPolynomial σ ka) : Fx C n (aeval z P) := by
  have := cK h
  have := cp (p := C.p) (K := K)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using Fx_algebraMap h n a
  | add p q hp hq => rw [Fx, map_add, add_pow_char_pow, hp, hq]
  | mul_X p i hp => rw [Fx, map_mul, aeval_X, mul_pow, hp, hz i]
theorem r_ev {s z} (hz : ValuationLiesOverPoint C s z) (r : s →+* Cl K) (hr : ∀ (x : s) c, c ∈ kSet (K := K) C.p → (r x = c ↔ s.valuation (x - c) < 1))
    (P : MvPolynomial (Fin C.m) ka) : ∃ x : s, x.1 = algebraMap K _ (aeval C.t P) ∧ r x = aeval z P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hk : algebraMap ka (Cl K) a ∈ kSet (K := K) C.p := ⟨C.f * 1, by simpa using f_pos h, Fx_algebraMap h 1 a⟩
    exact ⟨⟨_, (s.valuation_le_one_iff _).1 (k_le s hk)⟩, by simp [← IsScalarTower.algebraMap_apply], by rw [aeval_C, hr _ _ hk]; simp⟩
  | add p q hp hq =>
    obtain ⟨x, h1, h2⟩ := hp; obtain ⟨y, h3, h4⟩ := hq
    exact ⟨x + y, by simp [h1, h3], by simp [h2, h4]⟩
  | mul_X p i hp =>
    obtain ⟨x, h1, h2⟩ := hp
    exact ⟨x * ⟨_, t_mem hz i⟩, by simp [h1], by rw [map_mul, map_mul, h2, aeval_X, (hr _ _ (hz.2 i).1).2 (hz.2 i).2]⟩
theorem ev_zero (hl : l ≠ C.p) {s z} (hz : ValuationLiesOverPoint C s z) (P : MvPolynomial (Fin C.m) ka) : aeval z P = 0 ↔ (below s).valuation (aeval C.t P) < 1 := by
  have := h.2.2.1
  have := cK h
  obtain ⟨r, hr⟩ := res hl.symm h.2.2.2.1 s hz.1
  obtain ⟨x, h1, h2⟩ := r_ev h hz r hr P
  rw [← h2, hr _ _ k_zero, sub_zero, h1, (equiv s).lt_one_iff_lt_one]; rfl

theorem frob (hl : l ≠ C.p) {s z} (hz : ValuationLiesOverPoint C s z) (hs : below s ∉ S) {n : ℕ} (hn : 1 ≤ n) (hx : ∀ i, Fx C n (z i)) : ∃ g, Fr C.p g s (C.f * n) := by
  have := h.2.2.1
  have := cK h
  have := charP_constantField₄ h
  have := cp (p := C.p) (K := K)
  obtain ⟨r, hr⟩ := res hl.symm h.2.2.2.1 s hz.1
  obtain ⟨F, hF⟩ := CapGL1AConvA.exists_frob h.1 h.2.2.2.1 s hz.1
  obtain ⟨-, hc : Nat.card (IsLocalRing.ResidueField (below s)) = _⟩ := (FunctionFieldLFunctionRoots.base_holds ka K h.2.2.2.1).2.2.2.2.2.2.1 (pl ka _ (CapGL1AConvA.below_ne_top s hz.1))
  rw [h.2.1, ← pow_mul] at hc
  obtain ⟨d, hc⟩ : ∃ d, Nat.card (IsLocalRing.ResidueField (below s)) = C.p ^ d := ⟨_, hc⟩
  have hfin : Finite (IsLocalRing.ResidueField (below s)) := Nat.finite_of_card_ne_zero (hc ▸ pow_ne_zero _ h.1.ne_zero)
  have := Fintype.ofFinite (IsLocalRing.ResidueField (below s))
  have h1 : ∀ x : IsLocalRing.ResidueField (below s), x ^ C.p ^ (C.f * n) = x := by
    intro x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    rw [← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff, (equiv s).lt_one_iff_lt_one]
    obtain ⟨b, hb, c, hc, e1, e2⟩ := (h.2.2.2.2.2.1 _ hs).2 a a.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hb hc
    obtain ⟨b, rfl⟩ := hb; obtain ⟨c, rfl⟩ := hc
    obtain ⟨b', b1, b2⟩ := r_ev h hz r hr b
    obtain ⟨c', c1, c2⟩ := r_ev h hz r hr c
    let a' : s := ⟨algebraMap K _ a.1, a.2⟩
    have e3 : a' * c' = b' := Subtype.ext (by rw [MulMemClass.coe_mul, b1, c1, ← map_mul]; exact congrArg _ e2)
    have c0 : aeval z c ≠ 0 := fun e => ((ev_zero h hl hz c).1 e).ne e1
    have e4 : r a' = aeval z b / aeval z c := by rw [eq_div_iff c0, ← b2, ← c2, ← map_mul, e3]
    have e5 : r (a' ^ C.p ^ (C.f * n) - a') = 0 := by rw [map_sub, map_pow, e4, div_pow, fixed_aeval_of_fixed h hx b, fixed_aeval_of_fixed h hx c, sub_self]
    simpa [a'] using (hr _ _ k_zero).1 e5
  have hp1 : ∀ k, 1 ≤ C.p ^ k := fun k => Nat.one_le_pow _ _ h.1.pos
  have h2 : C.p ^ d - 1 ∣ C.p ^ (C.f * n) - 1 := by
    rw [← hc, Nat.card_eq_fintype_card, ← FiniteField.forall_pow_eq_one_iff]
    intro x
    apply mul_right_cancel (b := x)
    rw [← pow_succ, Nat.sub_add_cancel (hp1 _), one_mul]
    exact Units.ext (h1 x)
  have h3 := Nat.gcd_eq_left h2
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at h3
  have h4 : d.gcd (C.f * n) = d := Nat.pow_right_injective h.1.two_le (by have := hp1 d; have := hp1 (d.gcd (C.f * n)); simp only; omega)
  obtain ⟨a, ha⟩ : d ∣ C.f * n := h4 ▸ Nat.gcd_dvd_right _ _
  rw [FrobAt, hc] at hF
  exact ⟨F ^ a, Nat.mul_pos (f_pos h) hn, ha ▸ FrobeniusElementsAtPlace.isFrobeniusAtPlace_pow C.p hF a⟩

theorem finite_setOf_fixed_of_one_le {n : ℕ} (hn : 1 ≤ n) : {x : Cl K | Fx C n x}.Finite := by
  have := Polynomial.finite_setOfPred_isRoot (FiniteField.X_pow_card_pow_sub_X_ne_zero (Cl K) (Nat.mul_pos (f_pos h) hn).ne' hp.out.one_lt)
  simpa [Polynomial.IsRoot, sub_eq_zero, Fx] using this
theorem gc_open {n : ℕ} (hn : 1 ≤ n) : IsOpen (ConstantExtensionFixingSubgroup C n : Set (GK K)) := by
  have : (ConstantExtensionFixingSubgroup C n : Set (GK K)) = ⋂ x ∈ {x : Cl K | Fx C n x}, {g | g x = x} := by
    ext g; simp [ConstantExtensionFixingSubgroup, mem_fixingSubgroup_iff]
  rw [this]
  exact (finite_setOf_fixed_of_one_le h hn).isOpen_biInter fun x _ => InertiaClosedness.isOpen_eval x (· = x)
theorem kill {S' : ValuationSubringSet K} (R : Sys C l S') : ∀ᶠ γ in 𝓝 (1 : GK K), ∀ δ, MapClusterPt δ atTop (fun k => γ ^ l ^ k) → ∀ hδ, R.ρ ⟨δ, hδ⟩ = 1 := by
  have hr : (l : PadicAlgCl l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have h1 : ‖(l : PadicAlgCl l)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[l] (PadicAlgCl l)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have h2 : ∀ᶠ g in 𝓝 (1 : ConstantExtensionFixingSubgroup C R.c), ∀ a b, ‖((R.ρ g).val - 1) a b‖ < ‖(l : PadicAlgCl l)‖ := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    refine ((R.cont a b).sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const ?_
    simpa using (Fact.out : l.Prime).ne_zero
  filter_upwards [(gc_open h R.hc).isOpenMap_subtype_val.image_mem_nhds h2]
  rintro _ ⟨g, hg, rfl⟩ δ hδ hm
  have h3 : MapClusterPt (⟨δ, hm⟩ : ConstantExtensionFixingSubgroup C R.c) atTop fun k => g ^ l ^ k := IsInducing.subtypeVal.mapClusterPt_iff.1 hδ
  ext a b
  have h4 := h3.continuousAt_comp (R.cont a b).continuousAt
  have h5 : Tendsto (fun k => (R.ρ (g ^ l ^ k)).val a b) atTop (𝓝 ((1 : Matrix _ _ (PadicAlgCl l)) a b)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h1)
    have := LarsenFirstOrderApproach.bound _ l hr hg k a b
    rw [norm_div, norm_pow, div_le_one (pow_pos (norm_pos_iff.2 hr) _)] at this
    simpa using this
  exact eq_of_nhds_neBot (ClusterPt.mono h4 h5)
omit h hp in
theorem open_normal {W : Set (GK K)} (hW : W ∈ 𝓝 (1 : GK K)) : ∃ N : Subgroup (GK K), N.FiniteIndex ∧ N.Normal ∧ (N : Set _) ⊆ W := by
  have := absoluteGaloisCompact_holds K
  obtain ⟨E, hE, h1⟩ := (krullTopology_mem_nhds_one_iff K (Cl K) W).1 hW
  have := E.fixingSubgroup.quotient_finite_of_isOpen E.fixingSubgroup_isOpen
  have := E.fixingSubgroup.finiteIndex_of_finite_quotient
  exact ⟨E.fixingSubgroup.normalCore, inferInstance, inferInstance, fun g hg => h1 (Subgroup.normalCore_le _ hg)⟩
theorem fix_fp (g : GK K) {x : Cl K} (hx : x ^ C.p = x) : g x = x := by
  have := cK h
  have := cp (p := C.p) (K := K)
  exact (bot_le (a := RingHom.eqLocusField (g : Cl K →+* Cl K) (RingHom.id _)) ((Subfield.mem_bot_iff_pow_eq_self _ C.p).2 hx) :)
theorem cluster (hl : l ≠ C.p) {γ : GK K} {s} (hγ : InertAt γ s) {y : Cl K} (h1 : γ (y ^ C.p - y) = y ^ C.p - y) (h2 : γ y ≠ y) :
    ∃ δ, MapClusterPt δ atTop (fun k => γ ^ l ^ k) ∧ InertAt δ s ∧ δ y ≠ y := by
  have := absoluteGaloisCompact_holds K
  have := cK h
  have := cp (p := C.p) (K := K)
  have hc : γ (γ y - y) = γ y - y := fix_fp h γ (by rw [map_sub, map_pow] at h1; rw [sub_pow_char]; linear_combination h1)
  have hn : ∀ n : ℕ, (γ ^ n) y = y + n * (γ y - y) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_add, map_mul, hc, map_natCast]; push_cast; ring
  obtain ⟨δ, hδ, h3⟩ := ((InertiaClosedness.isClosed_inert s).inter (InertiaClosedness.isClosed_eval y (· ≠ y))).isCompact.exists_mapClusterPt (f := atTop)
    (u := fun k => γ ^ l ^ k) (by
      rw [le_principal_iff, mem_map]
      refine Eventually.of_forall fun k => ⟨InertiaClosedness.inert_pow hγ _, ?_⟩
      show (γ ^ l ^ k) y ≠ y
      rw [hn, Ne, add_eq_left, mul_eq_zero, sub_eq_zero, CharP.cast_eq_zero_iff _ C.p]
      exact not_or.2 ⟨fun e => hl ((Nat.prime_dvd_prime_iff_eq h.1 Fact.out).1 (h.1.dvd_of_dvd_pow e)).symm, h2⟩)
  exact ⟨δ, h3, hδ⟩
end PadicSections.G.FunctionFieldLanglands.TestFunctionFixedPoints
