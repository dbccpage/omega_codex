import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main

namespace ArtinSoluble.Lines
open Matrix

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {E : ImagQuad p} {S T Z : Set (Place p)} {q : Marked p}
  {ι ι' A R X : Type} {Q : ι → Marked p}

theorem coe_τ (h : q.IsDeep K) : (inK K q.τ : 𝔾 p) = q.τ := by rw [inK_of_mem h.isTau.1.2]

theorem coe_φ (h : q.IsDeep K) : (inK K q.φ : 𝔾 p) = q.φ := by rw [inK_of_mem h.isFrob.1]

theorem τ_mem_I (h : q.IsDeep K) : (inK K q.τ : 𝔾 p) ∈ q.w.I := by rw [coe_τ h]; exact h.isTau.1.1

theorem τ_mem_D (h : q.IsDeep K) : (inK K q.τ : 𝔾 p) ∈ q.w.D := q.w.I_le_D (τ_mem_I h)

theorem φ_mem_D (h : q.IsDeep K) : (inK K q.φ : 𝔾 p) ∈ q.w.D := by rw [coe_φ h]; exact h.isFrob.mem_D

theorem commute (h : q.IsDeep K) : Commute (inK K q.τ) (inK K q.φ) :=
  Subtype.ext (h.deep.commute ⟨τ_mem_D h, Subtype.prop _⟩ ⟨φ_mem_D h, Subtype.prop _⟩)

theorem τ_mem_inertiaOff (h : q.IsDeep K) (hS : q.w ∉ S) : inK K q.τ ∈ inertiaOff K S := ⟨_, hS, τ_mem_I h⟩

omit [Fact p.Prime] in
theorem mem_primes {w : Place p} : w ∈ primes K Q ↔ ∃ i, ∃ g : K.toSubgroup, g • (Q i).w = w := by
  simp [Place.prime]

omit [Fact p.Prime] in
theorem isPrimeSet_primes [Finite ι] (K : Subgroup (𝔾 p)) (Q : ι → Marked p) : IsPrimeSet K (primes K Q) :=
  ⟨fun g hg w hw => Set.mem_iUnion.2 ((Set.mem_iUnion.1 hw).imp fun _ => (Place.isPrimeSet_prime K _).stable g hg w),
    by rw [Set.image_iUnion]; exact Set.finite_iUnion fun i => (Place.isPrimeSet_prime K _).finite⟩

theorem IsNew.isReps (h : IsNew K S Q) : IsReps K (primes K Q) fun i => (Q i).w :=
  ⟨fun i => Set.mem_iUnion.2 ⟨i, Place.mem_prime_self _ _⟩, fun _ hw => Set.mem_iUnion.1 hw, h.inj⟩

theorem IsNew.comp (h : IsNew K S Q) (e : ι' ↪ ι) : IsNew K S (Q ∘ e) :=
  ⟨fun _ => h.deep _, fun _ => h.not_mem _, fun _ _ g hg a => e.injective (h.inj _ _ g hg a)⟩

theorem IsNew.anti (h : IsNew K S Q) (hZ : Z ⊆ S) : IsNew K Z Q := ⟨h.deep, fun i a => h.not_mem i (hZ a), h.inj⟩

theorem IsNew.disjoint (h : IsNew K S Q) (hS : IsStable K S) {w : Place p} (hw : w ∈ primes K Q) : w ∉ S := by
  obtain ⟨i, g, hg, rfl⟩ := Set.mem_iUnion.1 hw
  rw [hS.smul_mem_iff hg]; exact h.not_mem i

omit [Fact p.Prime] in
theorem balanced_relaxed [Finite ι] (hb : IsBalanced E K S Z) (Q : ι → Marked p) : IsBalanced E K (S ∪ primes K Q) Z :=
  ⟨hb.le, hb.level.union (isPrimeSet_primes _ _), hb.stable, hb.lower, fun _ h => ⟨.inl (hb.upper h).1, (hb.upper h).2⟩⟩

omit [Fact p.Prime] in
theorem balanced_union (hb : IsBalanced E K S Z) (hT : IsPrimeSet K T) (hd : ∀ w ∈ T, w ∉ S) :
    IsBalanced E K (S ∪ T) (Z ∪ T) :=
  ⟨hb.le, hb.level.union hT, (hb.isPrimeSet.union hT).stable, fun _ h => .inl (hb.lower h), fun w h => h.elim
    (fun h => ⟨.inl (hb.upper h).1, (hb.upper h).2⟩) fun h => ⟨.inr h, fun a => hd w h (hb.level.pPlaces_subset (E.P_subset a))⟩⟩

variable [CommRing A] [CommRing R] [AddCommGroup X] [Module R X] [Module A X] {π : Representation R K.toSubgroup X}
  {k : K.toSubgroup → X} {J : Set K.toSubgroup}

theorem rel (a : IsContCocycle A π J k) (h : q.IsDeep K) :
    π (inK K q.τ) (k (inK K q.φ)) - k (inK K q.φ) = π (inK K q.φ) (k (inK K q.τ)) - k (inK K q.τ) := by
  have := congrArg k (commute h).eq
  rw [a.mul, a.mul] at this
  linear_combination (norm := abel) this

variable [IsNoetherianRing A]

theorem trivial_iff (a : IsContCocycle A π J k) {x : X} (hx : IsContCocycle A π J (cobd π x)) (h : q.IsDeep K) :
    (∀ g : K.toSubgroup, g • q.w = q.w → k g = π g x - x) ↔
      k (inK K q.τ) = π (inK K q.τ) x - x ∧ k (inK K q.φ) = π (inK K q.φ) x - x := by
  refine ⟨fun e => ⟨e _ (Place.mem_D.1 (τ_mem_D h)), e _ (Place.mem_D.1 (φ_mem_D h))⟩, fun e g hg => ?_⟩
  rw [inK_of_mem h.isTau.1.2, inK_of_mem h.isFrob.1] at e
  exact a.eq_on_D hx h.toIsOver e.1 e.2 hg

theorem lower (a : IsContCocycle A π (inertiaOff K T) k) (hπ : ∀ g ∈ inertiaOff K.toSubgroup S, ∀ x, π g x = x)
    (h : ∀ w ∈ T, w ∉ S → ∃ q : Marked p, q.IsDeep K ∧ q.w ∉ S ∧ w ∈ q.w.prime K ∧ k (inK K q.τ) = 0) :
    IsContCocycle A π (inertiaOff K S) k := by
  refine ⟨a.mul, a.cont, fun x ⟨w, hw, hx⟩ => ?_⟩
  by_cases hT : w ∈ T
  swap; exact a.unr x ⟨w, hT, hx⟩
  obtain ⟨q, hq, hS, ⟨g, hg, rfl⟩, h0⟩ := h w hT hw
  have hx' := Place.mem_I_smul.1 hx
  obtain ⟨y, hy : k y = 0, e : (y : 𝔾 p) = _⟩ := hq.isTau.I_le hq.moving (isClosed_map_subtype (H := a.zeros) a.cont.isClosed_zero)
    ⟨_, h0, coe_τ hq⟩ ⟨hx', K.mul_mem (K.mul_mem (K.inv_mem hg) x.2) hg⟩
  have : x = ⟨g, hg⟩ * y * ⟨g, hg⟩⁻¹ := Subtype.ext (by simp [e, mul_assoc])
  rw [this, a.conj _ (hπ y ⟨_, hS, e ▸ hx'⟩), hy, map_zero]

end ArtinSoluble.Lines
