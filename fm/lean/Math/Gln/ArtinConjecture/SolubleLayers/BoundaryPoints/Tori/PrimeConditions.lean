import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Tame
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
namespace ArtinSoluble.D
open Lines Filter
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {g : 𝔾 p} {S T Q Z : Set (Place p)} {P P' : K.toSubgroup → Prop}
  {l : K.toSubgroup → ℤ_[p]} {q : Marked p} {J : Finset (Marked p)} {w : Place p}

variable (K) in
noncomputable abbrev Thick.Deep : Subgroup K.toSubgroup := (epsKer p).subgroupOf K.toSubgroup

instance Thick.compactSpace : CompactSpace (Thick.Deep K) := isCompact_iff_compactSpace.1
  (isClosed_eq ((eps p).continuous.comp (continuous_subtype_val (p := (· ∈ K.toSubgroup)))) (continuous_const (y := 1))).isCompact

variable (K) in
structure Thick (P : K.toSubgroup → Prop) : Prop where
  conj : ∀ k x, P x → P (k * x * k⁻¹)
  level : ∃ S, IsPrimeSet K S ∧ ∀ x r : K.toSubgroup, r.1 ∈ ramKer K.toSubgroup S → P x → P (x * r)
  residual : ∀ᶠ x in residual (Thick.Deep K), P x.1

namespace Thick
theorem top : Thick K fun _ => True := ⟨by simp, ⟨∅, isPrimeSet_empty _, by simp⟩, by simp⟩

theorem and (h : Thick K P) (h' : Thick K P') : Thick K fun x => P x ∧ P' x := by
  obtain ⟨S, hS, a⟩ := h.level
  obtain ⟨T, hT, b⟩ := h'.level
  exact ⟨fun k x e => ⟨h.conj k x e.1, h'.conj k x e.2⟩, ⟨_, hS.union hT, fun x r hr e =>
    ⟨a x r (ramKer_mono le_rfl Set.subset_union_left hr) e.1, b x r (ramKer_mono le_rfl Set.subset_union_right hr) e.2⟩⟩,
    h.residual.and h'.residual⟩

theorem θ (h : Thick K P) (c : IsConj K g) : Thick K fun x => P (c.θ x) := by
  obtain ⟨S, hS, a⟩ := h.level
  have hT := (isPrimeSet_primesOf ⊤ hS.finite).mono (L := K.toSubgroup) le_top
  refine ⟨fun k x e => by simpa using h.conj (c.θ k) _ e, ⟨_, hT, fun x r hr e => ?_⟩, ?_⟩
  · rw [map_mul]
    refine a _ _ ((ramKer_le_iff (L := (ramKer K S).comap (MulAut.conj g).toMonoidHom) hT.stable
      ((isClosed_ramKer _ _).preimage (IsTopologicalGroup.continuous_conj g))).2 (fun w hw x hx => ?_) hr) e
    exact I_le_ramKer (w := g • w) _ (fun h => hw ⟨_, h, g⁻¹, trivial, by simp⟩) ⟨Place.conj_mem_I_smul.2 hx.1, (c.conj x).2 hx.2⟩
  · have he (x : Deep K) : eps p x.1.1 = 1 := x.2
    let e : Deep K ≃ₜ Deep K :=
      { toFun x := ⟨⟨g * x.1 * g⁻¹, (c.conj _).2 x.1.2⟩, by simp [Subgroup.mem_subgroupOf, he]⟩
        invFun x := ⟨⟨g⁻¹ * x.1 * g, (c.conj _).1 (by simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]; exact x.1.2)⟩,
          by simp [Subgroup.mem_subgroupOf, he]⟩
        left_inv x := by ext; simp [mul_assoc]
        right_inv x := by ext; simp [mul_assoc]
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact e.residual_map_eq.le h.residual

theorem residual_of (ho : IsOpen {x | P x}) {σ : K.toSubgroup} (hσ : eps p σ = 1) (h : ∀ x, {n : ℕ | ¬ P (x * σ ^ n)}.Finite) :
    ∀ᶠ x in _root_.residual (Deep K), P x.1 := by
  refine residual_of_dense_open (ho.preimage continuous_subtype_val) fun x => ?_
  have ht : Tendsto (fun n : ℕ => (⟨σ, hσ⟩ : Deep K) ^ n.factorial) atTop (nhds 1) := by
    rw [tendsto_subtype_rng]
    intro t ht
    obtain ⟨U, hU⟩ := Aux.AuxiliaryPrimeExistence₃.exists_open ht
    obtain ⟨k, h0, -, hk⟩ := U.toSubgroup.exists_pow_mem_of_index_ne_zero (LimitField.finiteIndex U.toOpenSubgroup).1 σ.1
    refine (eventually_ge_atTop k).mono fun n hn => hU _ ?_
    obtain ⟨m, hm⟩ := Nat.dvd_factorial h0 hn
    change σ.1 ^ n.factorial ∈ U
    rw [hm, pow_mul]; exact pow_mem hk m
  have h1 : ∀ᶠ n : ℕ in atTop, P (x.1 * σ ^ n) := Nat.cofinite_eq_atTop ▸ h x.1
  have := ht.const_mul x
  rw [mul_one] at this
  exact mem_closure_of_tendsto this (factorial_tendsto_atTop.eventually h1)

theorem hom {G : Type} [CommGroup G] [TopologicalSpace G] [T1Space G] [IsMulTorsionFree G] (f : K.toSubgroup →* G) (hf : Continuous f)
    (hS : IsPrimeSet K S) (hu : ∀ x ∈ inertiaOff K.toSubgroup S, f x = 1) {σ : K.toSubgroup} (hσ : eps p σ = 1) (h : f σ ≠ 1) :
    Thick K fun x => f x ≠ 1 := by
  refine ⟨by simp, ⟨S, hS, fun x r hr => ?_⟩, residual_of (P := fun x => f x ≠ 1) (isOpen_ne.preimage hf) hσ fun x => Set.Subsingleton.finite ?_⟩
  · have : f r = 1 := mem_of_mem_ramKer hS.stable (H := f.ker) (isClosed_singleton.preimage hf) hu hr
    simp [this]
  · intro n hn m hm
    refine injective_pow_iff_not_isOfFinOrder.2 (not_isOfFinOrder_of_isMulTorsionFree h) ?_
    simpa using (not_not.1 hn).trans (not_not.1 hm).symm

theorem ne_zero (hl : l ∈ Homs K S) (hS : IsPrimeSet K S) {σ : K.toSubgroup} (hσ : eps p σ = 1) (h : l σ ≠ 0) :
    Thick K fun x => l x ≠ 0 :=
  have : T1Space (Multiplicative ℤ_[p]) := inferInstanceAs (T1Space ℤ_[p])
  hom (.mk' (fun x => Multiplicative.ofAdd (l x)) hl.1) hl.2.1 hS (fun x ⟨w, hw, hx⟩ => hl.2.2 w hw x hx) hσ h

theorem det {A R κ ν : Type} [CommRing A] [IsNoetherianRing A] [CommRing R] [Algebra A R] [CommRing κ] [IsDomain κ] [Fintype ν]
    [DecidableEq ν] {U : MatRep K.toSubgroup ν R} (hU : U.IsRep A S) (hS : IsPrimeSet K S) (f : R →+* κ) {σ : K.toSubgroup}
    (hσ : eps p σ = 1) {ζ : κˣ} (h : (U σ).map f = ζ.1 • 1) (hζ : ¬ IsOfFinOrder ζ) :
    Thick K fun x => ∀ m : ℕ, m ≠ 0 → (1 - (U x).map f ^ m).det ≠ 0 := by
  change Thick K fun x => ∀ m : ℕ, m ≠ 0 → (1 - U.map f x ^ m).det ≠ 0
  refine ⟨fun k x e m hm => ?_, ⟨S, hS, fun x r hr => by simp [hU.ramKer hS.stable hr]⟩,
    eventually_countable_forall.2 fun m => eventually_imp_distrib_left.2 fun hm =>
      residual_of (P := fun x => (1 - U.map f x ^ m).det ≠ 0) ?_ hσ fun x => ?_⟩
  · rw [← map_pow, conj_pow, map_mul, Matrix.det_one_sub_mul_comm, ← map_mul, inv_mul_cancel_left, map_pow]; exact e m hm
  · have hc : IsCont A fun x => (1 - U (x ^ m)).det := IsCont.det fun i j => (IsCont.const _).sub ((hU.cont i j).comp (continuous_pow m))
    have e x : (1 - U.map f x ^ m).det = f (1 - U (x ^ m)).det := by rw [f.map_det, map_sub, map_one, ← map_pow]; rfl
    simp only [e]
    exact (hc.isClosed_mem ((RingHom.ker f).restrictScalars A)).isOpen_compl
  · have h0 : (U.map f x ^ m).charpolyRev ≠ 0 := fun e => by simpa using congrArg (Polynomial.eval 0) e
    have hi : Function.Injective fun n : ℕ => (ζ ^ (n * m)).1 :=
      Units.val_injective.comp ((injective_pow_iff_not_isOfFinOrder.2 hζ).comp (mul_left_injective₀ hm))
    refine ((Polynomial.finite_setOf_isRoot h0).preimage hi.injOn).subset fun n hn => Eq.trans ?_ (not_not.1 hn)
    rw [map_mul, map_pow, show U.map f σ = _ from h, smul_pow, one_pow, mul_smul_one, smul_pow, Matrix.charpolyRev,
      ← Polynomial.coe_evalRingHom, RingHom.map_det, map_sub, map_one]
    generalize U.map f x ^ m = M
    congr 2; ext i j; simp [pow_mul]; ring

omit [Fact p.Prime] in
theorem det_twist {κ ν : Type} [CommRing κ] [Fintype ν] [DecidableEq ν] {M : Matrix ν ν κ} (h : ∀ m : ℕ, m ≠ 0 → (1 - M ^ m).det ≠ 0)
    {s : κ} (hs : IsOfFinOrder s) {n : ℕ} (hn : n ≠ 0) : (1 - s • M ^ n).det ≠ 0 := fun e => by
  obtain ⟨m, hm, hs⟩ := hs.exists_pow_eq_one
  refine h (n * m) (by positivity) ?_
  have := congrArg Matrix.det (mul_neg_geom_sum (s • M ^ n) m)
  rwa [Matrix.det_mul, e, zero_mul, smul_pow, hs, one_smul, ← pow_mul, eq_comm] at this

theorem rich_of_thick (h : Thick K P) : Aux.Rich K {x | ∃ hx : x ∈ K, P ⟨x, hx⟩} :=
  .of_dense fun x hx => map_mem_closure (f := fun x : Deep K => x.1.1) (by fun_prop)
    (dense_of_mem_residual h.residual ⟨⟨x, hx.1⟩, hx.2⟩) fun y hy => ⟨⟨y.1.2, hy⟩, y.1.2, y.2⟩
end Thick
end ArtinSoluble.D
