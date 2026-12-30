import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.DualGraphs.DoubleCosetsCharacters

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.AtPlace
open Subgroup

variable {A E G : Type} [Group A] [Group E] [Group G] [TopologicalSpace A]

structure Matches (j : E →* A) (f : E →* G) (U : Subgroup A) (U' : Subgroup G) : Prop where
  le_range : U ≤ j.range
  isClosed : IsClosed (U : Set A)
  comap_eq : U'.comap f = U.comap j

variable {q ℓ : ℕ} [Fact ℓ.Prime] {j : E →* A} {f : E →* G} {U Δ : Subgroup A} {U' P : Subgroup G}
  {S : Set A} {S' : Set G}

theorem Matches.mem_iff (M : Matches j f U U') {x : E} : f x ∈ U' ↔ j x ∈ U :=
  SetLike.ext_iff.1 M.comap_eq x

theorem mem_homs_of_periodic [IsTopologicalGroup A] (hU : U.Normal) {e : A} {k a : ℕ} (ha : 0 < a)
    (fix : ∀ φ ∈ homs ℚ_[ℓ] U S, φ ∘ MulAut.conj ((e ^ k) ^ a) = φ)
    (h : ∀ n > 0, ∀ φ ∈ homs ℚ_[ℓ] U ∅, φ ∘ MulAut.conj ((e ^ k) ^ n) - φ ∈ homs ℚ_[ℓ] U S →
      φ ∈ homs ℚ_[ℓ] U S) :
    ∀ n > 0, ∀ φ ∈ homs ℚ_[ℓ] U ∅, φ ∘ MulAut.conj (e ^ n) - φ ∈ homs ℚ_[ℓ] U S →
      φ ∈ homs ℚ_[ℓ] U S := by
  intro n hn φ hφ hsub
  have comp (ψ : A → ℚ_[ℓ]) (x y : A) :
      (ψ ∘ MulAut.conj x) ∘ MulAut.conj y = ψ ∘ MulAut.conj (x * y) := by rw [map_mul]; rfl
  have stable (ψ) (hψ : ψ ∈ homs ℚ_[ℓ] U S) : ψ ∘ MulAut.conj (e ^ n) ∈ homs ℚ_[ℓ] U S := by
    refine h a ha _ (comp_conj_mem_homs hU (mem_homs_empty hψ) _) ?_
    rw [comp, ((Commute.pow_pow_self e n k).pow_right a).eq, ← comp, fix ψ hψ, sub_self]
    exact zero_mem _
  refine h n hn φ hφ ?_
  rw [pow_right_comm]
  clear fix h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← comp, ← sub_add_sub_cancel _ (φ ∘ MulAut.conj (e ^ n))]
    exact add_mem (stable _ ih) hsub

variable [TopologicalSpace E] [TopologicalSpace G]

structure IsSubquotient (q : ℕ) (j : E →* A) (f : E →* G) : Prop where
  continuous_left : Continuous j
  injective : Function.Injective j
  continuous_right : Continuous f
  surjective : Function.Surjective f
  isQuasi : IsQuasi q f.ker

namespace IsSubquotient
variable (R : IsSubquotient q j f)
include R

theorem le_range : P ≤ f.range := fun x _ => R.surjective x

theorem map_comap (M : Matches j f U U') : (U.comap j).map f = U' :=
  M.comap_eq ▸ map_comap_eq_self R.le_range

theorem le_iff (M : Matches j f U U') (N : Matches j f Δ P) : U' ≤ P ↔ U ≤ Δ := by
  rw [← comap_le_comap_of_surjective R.surjective, M.comap_eq, N.comap_eq,
    comap_le_comap_of_le_range M.le_range]

theorem fixedCosets_eq (M : Matches j f U U') (N : Matches j f Δ P) (H : Subgroup E) (g : E) :
    fixedCosets U' P (H.map f) (f g) = fixedCosets U Δ (H.map j) (j g) := by
  rw [fixedCosets_map R.le_range, fixedCosets_map N.le_range, M.comap_eq, N.comap_eq]

theorem matches_of_pow_mem (N : Matches j f Δ P) (hle : U ≤ Δ) (hU : IsClosed (U : Set A)) {m : ℕ}
    (hm : ¬ q ∣ m) (h : ∀ x ∈ Δ, x ^ m ∈ U) : Matches j f U ((U.comap j).map f) :=
  ⟨hle.trans N.le_range, hU, comap_map_eq_self (R.isQuasi m hm _ (hU.preimage R.continuous_left)
    fun x hx => by simpa using h _ (N.mem_iff.1 (ker_le_comap f P hx)))⟩

variable [CompactSpace E]

theorem isClosed [T2Space G] (M : Matches j f U U') : IsClosed (U' : Set G) :=
  R.map_comap M ▸ R.continuous_right.isClosedMap _ (M.isClosed.preimage R.continuous_left)

theorem exists_matches [IsTopologicalGroup A] [CompactSpace A] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] (N : Matches j f Δ P) (ho : IsOpenIn U Δ) (hU : U.Normal) (hq : ¬ q ∣ U.relIndex Δ) :
    ∃ U', Matches j f U U' ∧ IsOpenIn U' P ∧ U'.Normal := by
  obtain ⟨hle, hc, hi⟩ := (isOpenIn_iff N.isClosed).1 ho
  have M := R.matches_of_pow_mem N hle hc hq fun _ => U.pow_relIndex_mem
  refine ⟨_, M, (isOpenIn_iff (R.isClosed N)).2 ⟨(R.le_iff M N).2 hle, R.isClosed M, ?_⟩,
    (hU.comap j).map f R.surjective⟩
  rwa [← R.map_comap N, ← relIndex_comap, M.comap_eq, relIndex_comap, map_comap_eq_self N.le_range]

variable [T2Space A]

theorem matches_preimage (h : IsClosed (P : Set G)) : Matches j f ((P.comap f).map j) P :=
  ⟨map_le_range _ _, R.continuous_left.isClosedMap _ (h.preimage R.continuous_right),
    (comap_map_eq_self_of_injective R.injective _).symm⟩

theorem exists_lift {k : Type} [CommRing k] [TopologicalSpace k] [IsTopologicalRing k]
    (M : Matches j f U U') {ψ : G → k} (h : ψ ∈ homs k U' ∅) : ∃ φ ∈ homs k U ∅, φ ∘ j = ψ ∘ f :=
  exists_comp_eq R.continuous_left M.le_range (M.isClosed.preimage R.continuous_left)
    (M.comap_eq ▸ comp_mem_homs R.continuous_right h) fun x hx => by
      simpa [(map_eq_one_iff j R.injective).1 hx] using h.2.1 1 (one_mem _) 1 (one_mem _)

variable [T2Space G] [Fact q.Prime]

theorem matches_squares [IsTopologicalGroup A] [IsTopologicalGroup E] [IsTopologicalGroup G]
    (N : Matches j f Δ P) (hq : q ≠ 2) : Matches j f (squares Δ) (squares P) := by
  convert R.matches_of_pow_mem N (squares_le N.isClosed) isClosed_closure
    (mt (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 hq) fun _ => sq_mem_squares
  rw [← map_comap_eq_self N.le_range, ← map_squares R.continuous_left,
    comap_map_eq_self_of_injective R.injective, map_squares R.continuous_right, R.map_comap N]

variable (M : Matches j f U U') (hℓ : ℓ ≠ q) (hS : f ⁻¹' S' = j ⁻¹' S)
include M hℓ hS

theorem exists_equiv :
    ∃ e : homs ℚ_[ℓ] U S ≃ₗ[ℚ_[ℓ]] homs ℚ_[ℓ] U' S', ∀ φ x, (e φ).1 (f x) = φ.1 (j x) := by
  obtain ⟨e, he⟩ := exists_pullback (A := ℚ_[ℓ]) R.continuous_left M.le_range
    (M.isClosed.preimage R.continuous_left) S fun ψ h x hx => by
      simpa [(map_eq_one_iff j R.injective).1 hx] using h.2.1 1 (one_mem _) 1 (one_mem _)
  have le (x : f.ker) := ker_le_comap f U' x.2
  have := exists_pullback (A := ℚ_[ℓ]) R.continuous_right R.le_range
    ((R.isClosed M).preimage R.continuous_right) S' fun ψ h x hx =>
      R.isQuasi.eq_zero (isClosed_singleton.preimage R.continuous_right) hℓ (ψ ∘ Subtype.val)
        (h.1.comp_continuous continuous_subtype_val le) (fun x y => h.2.1 _ (le x) _ (le y)) ⟨x, hx⟩
  rw [M.comap_eq, hS] at this
  obtain ⟨e', he'⟩ := this
  exact ⟨e.trans e'.symm, fun φ x => by simp [← he', he]⟩

theorem exists_trace_eq {g : E} {T : Module.End ℚ_[ℓ] (homs ℚ_[ℓ] U S)}
    (hT : ∀ φ x, (T φ).1 x = φ.1 (j g * x * (j g)⁻¹)) : ∃ T' : Module.End ℚ_[ℓ] (homs ℚ_[ℓ] U' S'),
      (∀ φ x, (T' φ).1 x = φ.1 (f g * x * (f g)⁻¹)) ∧
      LinearMap.trace _ _ T' = LinearMap.trace _ _ T := by
  obtain ⟨e, he⟩ := R.exists_equiv M hℓ hS
  refine ⟨e.conj T, e.surjective.forall.2 fun φ => R.surjective.forall.2 fun x => ?_,
    LinearMap.trace_conj' T e⟩
  simpa [he, hT] using (he φ (g * x * g⁻¹)).symm

theorem exists_character [IsTopologicalGroup A] [IsTopologicalGroup G] (hU : U.Normal)
    (hU' : U'.Normal) {φ : A → ℚ_[ℓ]} (hφ : φ ∈ homs ℚ_[ℓ] U ∅) :
    ∃ ψ ∈ homs ℚ_[ℓ] U' ∅, (ψ ∈ homs ℚ_[ℓ] U' S' ↔ φ ∈ homs ℚ_[ℓ] U S) ∧ ∀ z (n : ℕ),
      (ψ ∘ MulAut.conj (f z ^ n) = ψ → φ ∘ MulAut.conj (j z ^ n) = φ) ∧
      (ψ ∘ MulAut.conj (f z ^ n) - ψ ∈ homs ℚ_[ℓ] U' S' ↔
        φ ∘ MulAut.conj (j z ^ n) - φ ∈ homs ℚ_[ℓ] U S) := by
  obtain ⟨ψ, hψ, he⟩ : ∃ ψ ∈ homs ℚ_[ℓ] U' ∅, ∀ x, ψ (f x) = φ (j x) :=
    let ⟨e, he⟩ := R.exists_equiv (S := ∅) (S' := ∅) M hℓ rfl
    ⟨_, (e ⟨φ, hφ⟩).2, he _⟩
  have conj (z x) (n : ℕ) : (ψ ∘ MulAut.conj (f z ^ n)) (f x) = (φ ∘ MulAut.conj (j z ^ n)) (j x) := by
    simpa only [Function.comp, MulAut.conj_apply, map_mul, map_inv, f.map_pow, j.map_pow]
      using he (z ^ n * x * (z ^ n)⁻¹)
  refine ⟨ψ, hψ, ?_, fun z n => ⟨fun h => ?_, ?_⟩⟩
  · simp only [mem_homs_iff R.le_range hψ, mem_homs_iff M.le_range hφ, hS, he]
  · exact eq_of_comp_eq M.le_range (comp_conj_mem_homs hU hφ _) hφ fun x => by rw [← conj, h, he]
  · rw [mem_homs_iff R.le_range (sub_mem (comp_conj_mem_homs hU' hψ _) hψ),
      mem_homs_iff M.le_range (sub_mem (comp_conj_mem_homs hU hφ _) hφ)]
    simp only [Pi.sub_apply, conj, he, hS]

end IsSubquotient
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.AtPlace
