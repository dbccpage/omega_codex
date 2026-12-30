import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Dimensions
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.Basic
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra
noncomputable section
namespace ArtinSoluble.C.Lev
open Lines Module
set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : LimitField p} {S T X : Set (Place p)} {v w : Place p}
  {R ι : Type} [NormedCommRing R] {q : Marked p} {Q : ι → Marked p}

def Zero (h : K.toSubgroup → R) (D : Subgroup (𝔾 p)) : Prop := ∀ g : K.toSubgroup, ↑g ∈ D → h g = 0

structure IsHom (S : Set (Place p)) (h : K.toSubgroup → R) : Prop where
  mul : ∀ a b, h (a * b) = h a + h b
  cont : Continuous h
  unr : ∀ w ∉ S, Zero h w.I

variable (K R) in
def homs (S : Set (Place p)) : Submodule R (K.toSubgroup → R) where
  carrier := {h | IsHom S h}
  zero_mem' := ⟨by simp, continuous_const, by simp [Zero]⟩
  add_mem' a b := ⟨fun x y => by simp [a.mul, b.mul]; ring, a.cont.add b.cont,
    fun w hw g hg => by simp [a.unr w hw g hg, b.unr w hw g hg]⟩
  smul_mem' r _ a := ⟨fun x y => by simp [a.mul, mul_add], a.cont.const_smul r,
    fun w hw g hg => by simp [a.unr w hw g hg]⟩

theorem exists_pow_mem (K : LimitField p) (g : 𝔾 p) : ∃ k : ℕ, k ≠ 0 ∧ g ^ k ∈ K.toSubgroup :=
  (K.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero g).imp
    fun _ h => ⟨h.1.ne', h.2.2⟩

theorem zpFinite (h : IsPrimeSet K S) : IsFiniteZpModule p (Cl K.toSubgroup S) :=
  ⟨Fact.out, inferInstance, inferInstance, inferInstance, fun U g => (Cl.exists_pow_mem U).imp fun _ e => e g,
    (Cl.fg h).imp fun _ e => by first | exact e | exact dense_iff_closure_eq.2 (congrArg SetLike.coe e)⟩

namespace IsHom
variable {h : K.toSubgroup → R}

def hom (a : IsHom S h) : K.toSubgroup →ₜ* Multiplicative R := ⟨.mk' (fun g => .ofAdd (h g)) a.mul, a.cont⟩

theorem inv (a : IsHom S h) (g) : h g⁻¹ = -h g := map_inv a.hom g
theorem pow (a : IsHom S h) (g) (n : ℕ) : h (g ^ n) = n • h g := map_pow a.hom g n

theorem shrink (a : IsHom S h) (e : ∀ w ∈ S, w ∉ T → Zero h w.I) : IsHom T h :=
  ⟨a.mul, a.cont, fun w hw => (em _).elim (e w · hw) (a.unr w)⟩

theorem mono (a : IsHom S h) (e : S ⊆ T) : IsHom T h := a.shrink fun _ x y => (y (e x)).elim

theorem zeros (a : IsHom S h) : ∃ N : Subgroup (𝔾 p), IsClosed (N : Set (𝔾 p)) ∧
    ∀ g : K.toSubgroup, ↑g ∈ N ↔ h g = 0 :=
  ⟨_, isClosed_map_subtype (H := a.hom.toMonoidHom.ker) (show IsClosed {g | h g = 0} from isClosed_eq a.cont continuous_const),
    fun _ => Subgroup.mem_map_iff_mem (f := K.toSubgroup.subtype) Subtype.val_injective⟩

theorem prime_I (a : IsHom S h) (hw : w ∈ v.prime K) (e : Zero h v.I) : Zero h w.I :=
  Aux.unram_of_mem_prime a.hom hw e

theorem tau (a : IsHom S h) (hq : q.IsDeep K) (e : h (inK K q.τ) = 0) (hw : w ∈ q.w.prime K) : Zero h w.I := by
  obtain ⟨N, hc, hN⟩ := a.zeros
  exact a.prime_I hw fun g hg => (hN g).1 (hq.isTau.I_le hq.moving hc (Bundle.coe_τ hq ▸ (hN _).2 e) ⟨hg, g.2⟩)

theorem tau_eq (a : IsHom S h) (hq : q.IsDeep K) (e : q.w ∉ S) : h (inK K q.τ) = 0 :=
  a.unr _ e _ ((Bundle.coe_τ hq).symm ▸ hq.isTau.1.1)

theorem drop (a : IsHom (S ∪ primes K Q) h) (hQ : ∀ i, (Q i).IsDeep K) (e : ∀ i, h (inK K (Q i).τ) = 0) :
    IsHom S h := a.shrink fun _ x y => (Set.mem_iUnion.1 (x.resolve_left y)).elim fun i => a.tau (hQ i) (e i)

theorem frob (a : IsHom S h) {φ : K.toSubgroup} (hφ : w.IsFrob K φ) (hI : Zero h w.I) (e : h φ = 0) :
    Zero h w.D := by
  obtain ⟨N, hc, hN⟩ := a.zeros
  exact fun g hg => (hN g).1 (hφ.D_le hc (fun x hx => (hN ⟨x, hx.2⟩).2 (hI _ hx.1)) ((hN φ).2 e) ⟨hg, g.2⟩)

variable {h : K.toSubgroup → ℚ_[p]}

theorem eq_zero (a : IsHom S h) (hv : v ∈ pPlaces p) (hS : v ∉ S) (e : Zero h (epsKer p)) : h = 0 := by
  ext g
  obtain ⟨j, hj, he⟩ := exists_mem_I_eps_eq hv (eps p g)⁻¹
  obtain ⟨k, hk, hm⟩ := exists_pow_mem K j
  simpa [a.mul, a.pow, hk, a.unr v hS ⟨_, hm⟩ (pow_mem hj k)] using e (g ^ k * ⟨_, hm⟩) (by simp [he])

theorem scale (a : IsHom S h) : ∃ d : ℚ_[p], d ≠ 0 ∧ ∃ l : Cl K S →ₜ* Multiplicative ℤ_[p],
    ∀ g, h g = ((l (toCl K.toSubgroup S g)).toAdd : ℤ_[p]) * d := by
  obtain ⟨r, hr, hb⟩ := (isCompact_range a.cont).isBounded.exists_pos_norm_le
  obtain ⟨d, hd⟩ := NormedField.exists_lt_norm ℚ_[p] r
  have d0 : d ≠ 0 := norm_pos_iff.1 (hr.trans hd)
  let k (x) : ℤ_[p] := ⟨h x / d, by rw [norm_div, div_le_one (hr.trans hd)]; exact (hb _ ⟨x, rfl⟩).trans hd.le⟩
  have hk (x) : (k x : ℚ_[p]) = h x / d := rfl
  have b : IsHom S k := ⟨fun x y => PadicInt.ext (by simp [hk, a.mul, add_div]),
    (a.cont.div_const d).subtype_mk _, fun w hw g hg => PadicInt.ext (by simp [hk, a.unr w hw g hg])⟩
  obtain ⟨l, hl⟩ := Aux.exists_cl b.hom b.unr
  exact ⟨d, d0, l, fun g => by rw [← cl_coe, hl g g.2]; exact (div_mul_cancel₀ _ d0).symm⟩

end IsHom

theorem isHom_dir (l : Cl K S →ₜ* Multiplicative ℤ_[p]) : IsHom S fun g => (l (toCl K.toSubgroup S g)).toAdd :=
  ⟨by simp, l.continuous.comp (toCl _ S).continuous, fun w hw g hg => by simp [toCl_inertia hw hg]⟩

theorem IsHom.coe {h : K.toSubgroup → ℤ_[p]} (a : IsHom S h) : IsHom S fun g => (h g : ℚ_[p]) :=
  ⟨by simp [a.mul], continuous_subtype_val.comp a.cont, fun w hw g hg => by simp [a.unr w hw g hg]⟩

theorem continuous_of_dvd {α : Type} [TopologicalSpace α] {f : α → ℤ_[p]}
    (h : ∀ (n : ℕ) a, ∀ᶠ b in nhds a, (p : ℤ_[p]) ^ n ∣ f b - f a) : Continuous f :=
  Metric.continuous_iff'.2 fun a _ hδ => (PadicInt.exists_pow_neg_lt p hδ).elim fun k hk => (h k a).mono fun _ e =>
    (Aux.toZModPow_eq_iff.1 (by rwa [← sub_eq_zero, ← map_sub, Aux.toZModPow_eq_zero])).trans_lt hk

theorem continuous_of_isCont {α : Type} [TopologicalSpace α] {f : α → ℚ_[p]} (h : IsCont ℤ_[p] f) :
    Continuous f := by
  obtain ⟨d, hd, hi⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors ℤ_[p]) h.fg_span
  choose k hk using fun a => hi _ (Submodule.subset_span ⟨a, rfl⟩)
  have c : IsCont ℤ_[p] k := .of_injective (Algebra.linearMap ℤ_[p] ℚ_[p]) Subtype.val_injective
    ((h.const_smul d).congr fun a => (hk a).symm)
  simp only [isCont_self_iff, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at c
  refine ((continuous_subtype_val.comp (continuous_of_dvd c)).div_const (d : ℚ_[p])).congr fun a => ?_
  rw [div_eq_iff (PadicInt.coe_ne_zero.2 (nonZeroDivisors.ne_zero hd)), mul_comm]
  exact hk a

theorem exists_marked (hX : IsPrimeSet K X) (hd : ∀ w ∈ X, w.IsDeep K) (hS : ∀ w ∈ X, w ∉ S) :
    ∃ (n : ℕ) (Q : Fin n → Marked p), IsNew K S Q ∧ primes K Q = X := by
  obtain ⟨n, v, hv⟩ := hX.exists_reps
  choose Q e hQ using fun i => (hd _ (hv.mem i)).1.exists_marked K
  obtain rfl := funext e
  exact ⟨n, Q, ⟨fun i => ⟨hQ i, hd _ (hv.mem i)⟩, fun i => hS _ (hv.mem i), hv.inj⟩, Set.ext fun w =>
    Set.mem_iUnion.trans ⟨fun ⟨i, g, hg, e⟩ => e ▸ hX.stable g hg _ (hv.mem i), hv.surj w⟩⟩

theorem exists_eps_ne_one (K : LimitField p) (hv : v ∈ pPlaces p) : ∃ z : K.toSubgroup, ↑z ∈ v.I ∧
    ((eps p z : ℤ_[p]) : ℚ_[p]) - 1 ≠ 0 := by
  have hu : IsUnit ((p + 1 : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simp))
  obtain ⟨g, hI, hg⟩ := exists_mem_I_eps_eq hv hu.unit
  obtain ⟨k, hk, hm⟩ := exists_pow_mem K g
  refine ⟨⟨_, hm⟩, pow_mem hI k, ?_⟩
  rw [sub_ne_zero, map_pow, hg, Units.val_pow_eq_pow_val, hu.unit_spec, PadicInt.coe_pow, PadicInt.coe_natCast]
  exact_mod_cast (Nat.one_lt_pow hk (Nat.succ_lt_succ (Fact.out : p.Prime).pos)).ne'

scoped instance : CA.IsCNL ℤ_[p] := {}

variable (K) in
def one : MatRep K.toSubgroup Unit ℚ_[p] := 1

theorem isRep_one : (one K).IsRep ℤ_[p] S := .one PadicInt.p_nonunit

theorem one_lin (g x) : (one K).lin g x = x := by simp [one]

theorem tate_lin (g : K.toSubgroup) (x) : ((one K).tate ℤ_[p]).lin g x = ((eps p g : ℤ_[p]) : ℚ_[p]) • x := by
  simp [one, MatRep.tate_apply, epsChar_eq (A := ℤ_[p]) PadicInt.p_nonunit (.id _), Matrix.smul_mulVec]

variable (K S) in
def homsEquiv : homs K ℚ_[p] S ≃ₗ[ℚ_[p]] (one K).cocycles ℤ_[p] S where
  toFun h := ⟨fun g _ => h.1 g, fun a b => by rw [one_lin, h.2.mul]; rfl, .pi fun _ => by
    obtain ⟨d, -, l, hl⟩ := IsHom.scale h.2
    exact ((IsCont.padic PadicInt.p_nonunit (.id _) (isHom_dir l).cont).smul (.const d)).congr fun g => (hl g).symm,
    fun g ⟨w, hw, hg⟩ => funext fun _ => h.2.unr w hw g hg⟩
  invFun h := ⟨fun g => h.1 g (), fun a b => by rw [h.2.mul, one_lin]; rfl,
    continuous_of_isCont (h.2.cont.apply ()), fun w hw g hg => congrFun (h.2.unr g ⟨w, hw, hg⟩) ()⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finite_homs (hK : K ≤ E.E) (hS : IsPrimeSet K S) : FiniteDimensional ℚ_[p] (homs K ℚ_[p] S) := by
  have := Selmer.finite_cocycles (K := K) (E.complex.mono hK) ((isLevel_pPlaces _).union hS) isRep_one
  have := (homsEquiv K (pPlaces p ∪ S)).symm.finiteDimensional
  exact Submodule.finiteDimensional_of_le (S₂ := homs K ℚ_[p] (pPlaces p ∪ S))
    fun _ h => IsHom.mono h Set.subset_union_right

theorem one_lt_finrank (hK : K ≤ E.E) (hS : IsLevel K S) : 1 < finrank ℚ_[p] (homs K ℚ_[p] S) := by
  have hc : TotallyComplex K.toSubgroup := E.complex.mono hK
  obtain ⟨m, n, D, u, _, P, -, e⟩ := isRep_one.exists_presents_Z1 hc hS
  have h1 : D.rank + finrank ℚ_[p] ((one K).cocycles ℤ_[p] S) = n := Selmer.finrank_of_presents P
  have := D.rank_le_height
  have := Selmer.two_dvd_index hc
  have := K.finiteIndex.1
  rw [(homsEquiv K S).finrank_eq]
  simp only [Fintype.card_unique] at e
  omega

theorem exists_detect (hK : K ≤ E.E) (hS : IsLevel K S) : ∃ X, IsPrimeSet K X ∧ (∀ w ∈ X, Place.IsDeep K.toSubgroup w) ∧
    ((one K).tate ℤ_[p]).selmerCocyclesTrivialOn ℤ_[p] S X ≤ LinearMap.range (cobd ((one K).tate ℤ_[p]).lin) := by
  have := Selmer.finite_cocycles (K := K) (E.complex.mono hK) hS (isRep_one.tate hS.pPlaces_subset)
  obtain ⟨X, ⟨hX, hd⟩, hm⟩ := (measure fun X => finrank ℚ_[p] (((one K).tate ℤ_[p]).selmerCocyclesTrivialOn ℤ_[p] S X)).wf.has_min
    {X | IsPrimeSet K X ∧ ∀ w ∈ X, w.IsDeep K} ⟨∅, isPrimeSet_empty _, by simp⟩
  refine ⟨X, hX, hd, fun h hh => ?_⟩
  have c : IsContCocycle _ _ _ h := hh.1
  have h0 (g : K.toSubgroup) (hg : eps p g = 1) : h g = 0 := by
    obtain ⟨q, hq, -, -, -, hr, he, -⟩ := chebotarev hS.toIsPrimeSet (g := g.1) g.2 Set.countable_empty
    have le : ((one K).tate ℤ_[p]).selmerCocyclesTrivialOn ℤ_[p] S (X ∪ q.w.prime K) ≤ ((one K).tate ℤ_[p]).selmerCocyclesTrivialOn ℤ_[p] S X :=
      fun h a => ⟨a.1, fun w hw => a.2 w (.inl hw)⟩
    have := Submodule.eq_of_le_of_finrank_le le
      (not_lt.1 (hm (X ∪ q.w.prime K) ⟨hX.union (q.w.isPrimeSet_prime _), by
        rintro w (hw | ⟨k, hk, rfl⟩)
        exacts [hd w hw, ((hq.isFrob.isDeep_iff hq.moving.not_mem_pPlaces).2 (he.trans hg)).smul hk]⟩))
    obtain ⟨x, hx⟩ := (this.ge hh).2 q.w (.inr (q.w.mem_prime_self _))
    have e := c.mul g (g⁻¹ * ⟨_, hq.isFrob.mem⟩)
    rw [c.ramKer hS.stable (g := g⁻¹ * _) hr, map_zero, mul_inv_cancel_left, hx ⟨_, hq.isFrob.mem⟩ hq.isFrob.mem_D, tate_lin] at e
    simpa [he, hg] using e.symm
  obtain ⟨z, -, hz⟩ := exists_eps_ne_one K E.v_mem
  refine ⟨(((eps p z : ℤ_[p]) : ℚ_[p]) - 1)⁻¹ • h z, funext fun g => funext fun i => ?_⟩
  have e : eps p (z * g * z⁻¹ * g⁻¹ : K.toSubgroup) = 1 := by simp
  have := c.mul (z * g * z⁻¹ * g⁻¹) (g * z)
  rw [h0 _ e, tate_lin, e, show z * g * z⁻¹ * g⁻¹ * (g * z) = z * g by group, c.mul, c.mul, tate_lin, tate_lin] at this
  replace this := congrFun this i
  rw [cobd_apply, tate_lin]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Units.val_one, PadicInt.coe_one] at this ⊢
  field_simp
  linear_combination -this

theorem exists_bound (hK : K ≤ E.E) : ∃ X, IsPrimeSet K X ∧ (∀ w ∈ X, Place.IsDeep K.toSubgroup w) ∧
    ∀ (ι : Type) [Fintype ι] (Q : ι → Marked p), IsNew K (pPlaces p) Q → X ⊆ primes K Q →
      finrank ℚ_[p] (homs K ℚ_[p] (E.P ∪ primes K Q)) ≤ Fintype.card ι + 1 := by
  have hp := isLevel_pPlaces K.toSubgroup
  have hc : TotallyComplex K.toSubgroup := E.complex.mono hK
  obtain ⟨X, hX, hd, h0⟩ := exists_detect hK hp
  refine ⟨X, hX, hd, fun ι _ Q hQ hXQ => ?_⟩
  have hS := Bundle.level hp Q
  have hb := IsBalanced.tilde hK hS
  have np {w} := Bundle.not_mem_of_primes hQ hp.stable (v := w)
  have es : (pPlaces p ∪ primes K Q) \ E.ConjugatePlaces = E.P ∪ primes K Q := by
    ext w; have := @np w; have := fun h : w ∈ E.P => E.P_subset h
    simp only [ImagQuad.ConjugatePlaces, Set.mem_sdiff, Set.mem_union]; tauto
  obtain ⟨n, v, hv⟩ := hb.isPrimeSet.exists_reps
  obtain ⟨m, u, hu⟩ := IsPrimeSet.exists_reps (K := K) (E.isPrimeSet_P hK)
  have count := Selmer.finrank_selmerCocyclesTrivialOn hc hS hb.stable (fun w h => .inl h.1) isRep_one hv
    (es ▸ Aux.AuxiliaryPrimeExistence₃.reps_sum hu (Bundle.isReps_iUnion hQ.inj) (E.isPrimeSet_P hK).stable
      (Set.disjoint_right.2 fun w a b => np a (E.P_subset b)))
  have l1 (w : Place p) : finrank ℚ_[p] (localInv (one K).lin w) = 1 := by
    rw [show localInv (one K).lin w = ⊤ from top_unique fun x _ g _ => one_lin g x]; simp
  have l2 : ∑ i, finrank ℚ_[p] (localInv ((one K).tate ℤ_[p]).lin (Sum.elim u (fun i => (Q i).w) i)) ≤ Fintype.card ι := by
    refine (Finset.sum_le_sum (g := Sum.elim 0 1) ?_).trans (by simp)
    rintro (i | i) -
    · obtain ⟨z, hI, hz⟩ := exists_eps_ne_one K (E.P_subset (hu.mem i))
      refine (Submodule.finrank_eq_zero.2 (bot_unique fun x hx => (smul_eq_zero_iff_right hz).1 ?_)).le
      rw [sub_smul, ← tate_lin, hx z ((u i).I_le_D hI)]; simp
    · exact (Submodule.finrank_le _).trans (by simp)
  have l3 : finrank ℚ_[p] (((one K).tate ℤ_[p]).selmerCocyclesTrivialOn ℤ_[p] (pPlaces p ∪ primes K Q) (E.P ∪ primes K Q)) ≤ 1 := by
    refine (Submodule.finrank_mono (le_trans ?_ h0)).trans ((LinearMap.finrank_range_le _).trans (by simp))
    refine fun h hh => ⟨⟨hh.1.mul, hh.1.cont, fun g ⟨w, hw, hg⟩ => ?_⟩, fun w hw => hh.2 w (.inr (hXQ hw))⟩
    by_cases hq : w ∈ primes K Q
    · obtain ⟨x, hx⟩ := hh.2 w (.inr hq)
      rw [hx g (w.I_le_D hg), tate_lin, Place.eps_eq_one_of_mem_I hw hg]; simp
    · exact hh.1.unr g ⟨w, not_or_intro hw hq, hg⟩
  rw [Selmer.sum_pDeg_balanced hb hv, es] at count
  simp only [l1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at count
  choose φ hφ using fun i => (v i).exists_isFrob K
  have := finite_homs hK ((E.isPrimeSet_P hK).union (Bundle.isPrimeSet_iUnion K.toSubgroup fun i => (Q i).w))
  have := Selmer.finite_cocycles hc hS isRep_one
  let f : homs K ℚ_[p] (E.P ∪ primes K Q) →ₗ[ℚ_[p]] Fin n → ℚ_[p] :=
    { toFun h i := h.1 ⟨_, (hφ i).mem⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have co (h : LinearMap.ker f) := (homsEquiv K _ ⟨_, IsHom.mono h.1.2 (Set.union_subset_union_left _ E.P_subset)⟩).2
  let j : LinearMap.ker f →ₗ[ℚ_[p]] (one K).selmerCocyclesTrivialOn ℤ_[p] (pPlaces p ∪ primes K Q) E.ConjugatePlaces :=
    { toFun h := ⟨_, co h, Bundle.trivialOn_of_reps hv (co h) fun i => ⟨0, fun g hg => by
        rw [Matrix.mulVec_zero, sub_zero]
        exact funext fun _ => IsHom.frob h.1.2 (φ := ⟨_, (hφ i).mem⟩) (hφ i)
          (h.1.2.unr _ fun e => (es.ge e).2 (hv.mem i)) (congrFun h.2 i) g hg⟩⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have h1 := LinearMap.finrank_le_finrank_of_injective (f := j) fun a b e => by ext g; exact congr(($e).1 g ())
  have h2 := f.finrank_range_add_finrank_ker
  have h3 := (LinearMap.range f).finrank_le
  rw [finrank_fin_fun] at h3
  omega

end ArtinSoluble.C.Lev
