import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.EulerFactors

namespace ArtinSoluble.C
open Finset
variable {p : ℕ} {E : ImagQuad p} {K L : LimitField p} {S T Z : Set (Place p)} {w v : Place p} {M κ ι : Type} [CommGroup M] [Field κ]

theorem TrivOn.of_mem {K : Subgroup (𝔾 p)} {χ : K →* M} (h : TrivOn χ w.D) (hv : v ∈ w.prime K) : TrivOn χ v.D := by
  obtain ⟨g, hg, rfl⟩ := hv
  intro x hx
  simpa using h ((⟨g, hg⟩ : K)⁻¹ * x * ⟨g, hg⟩) (Place.mem_D_smul.1 hx)

theorem mem_prime_comm {K : Subgroup (𝔾 p)} (h : v ∈ w.prime K) : w ∈ v.prime K :=
  Place.prime_eq_of_mem h ▸ w.mem_prime_self K

theorem image_prime {K : Subgroup (𝔾 p)} {u : ι → Place p} (h : IsReps K Z u) :
    Place.prime K '' Z = Set.range fun i => (u i).prime K := by
  ext P; constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨i, hi⟩ := h.surj w hw
    exact ⟨i, (Place.prime_eq_of_mem hi).symm⟩
  · rintro ⟨i, rfl⟩; exact ⟨_, h.mem i, rfl⟩

theorem finite_primes (h : IsPrimeSet K T) (hZ : Z ⊆ T) : (Place.prime K.toSubgroup '' Z).Finite := by
  obtain ⟨n, u, hu⟩ := h.exists_reps
  exact ((image_prime hu).symm ▸ Set.finite_range _ : (Place.prime K.toSubgroup '' T).Finite).subset (Set.image_mono hZ)

theorem nPrimes_eq [Fintype ι] {K : Subgroup (𝔾 p)} {u : ι → Place p} (h : IsReps K Z u) : nPrimes K Z = Fintype.card ι := by
  rw [nPrimes, image_prime h, Set.ncard_range_of_injective, Nat.card_eq_fintype_card]
  intro i j (e : (u i).prime K = (u j).prime K)
  obtain ⟨g, hg, e⟩ : u j ∈ (u i).prime K := e ▸ Place.mem_prime_self _ _
  exact h.inj i j g hg e

theorem nTriv_one {K : Subgroup (𝔾 p)} : nTriv E T (1 : K →* M) = nPrimes K (T \ E.P) := by
  unfold nTriv; congr 1; ext; simp [TrivOn]

theorem nTriv_congr {K : Subgroup (𝔾 p)} {χ χ' : K →* M} (h : ∀ g, χ' g = 1 ↔ χ g = 1) : nTriv E T χ' = nTriv E T χ := by
  simp only [nTriv, TrivOn, h]

open Classical in
theorem nTriv_insert (hT : IsLevel K T) (hw : w ∉ T) (χ : K.toSubgroup →* M) :
    nTriv E (T ∪ w.prime K) χ = (if TrivOn χ w.D then 1 else 0) + nTriv E T χ := by
  unfold nTriv nPrimes
  split_ifs with h
  · rw [add_comm, ← Set.ncard_insert_of_notMem (a := w.prime K) _ (finite_primes hT.toIsPrimeSet fun _ h => h.1.1)]
    · congr 1; ext P; constructor
      · rintro ⟨v, ⟨⟨a | a, b⟩, c⟩, rfl⟩
        exacts [.inr ⟨v, ⟨⟨a, b⟩, c⟩, rfl⟩, .inl (Place.prime_eq_of_mem a)]
      · rintro (rfl | ⟨v, ⟨⟨a, b⟩, c⟩, rfl⟩)
        exacts [⟨w, ⟨⟨.inr (w.mem_prime_self _), fun h => hw (hT.pPlaces_subset (E.P_subset h))⟩, h⟩, rfl⟩, ⟨v, ⟨⟨.inl a, b⟩, c⟩, rfl⟩]
    · rintro ⟨v, hv, e⟩
      exact hw (System.prime_subset hT.stable hv.1.1 (e ▸ w.mem_prime_self _))
  · rw [zero_add]; congr 2; ext v
    exact ⟨fun a => ⟨⟨a.1.1.resolve_right fun b => h (a.2.of_mem (mem_prime_comm b)), a.1.2⟩, a.2⟩, fun a => ⟨⟨.inl a.1.1, a.1.2⟩, a.2⟩⟩

theorem sum_nTriv_le (hK : K ≤ E.E) (hT : IsLevel K T) (hL : L.toSubgroup ≤ K.toSubgroup) (χ : L.toSubgroup →* κˣ) (s : Finset ι)
    (ν : ι → K.toSubgroup →* κˣ) (inj : Set.InjOn ν s) (hν : ∀ i g, ν i (Subgroup.inclusion hL g) = χ g) :
    ∑ i ∈ s, nTriv E T (ν i) ≤ nTriv E T χ := by
  classical
  have : Nonempty (Place p) := ⟨E.v⟩
  let I := fun i : s => Place.prime K.toSubgroup '' {w ∈ T \ E.P | TrivOn (ν i) w.D}
  let J := Place.prime L.toSubgroup '' {w ∈ T \ E.P | TrivOn χ w.D}
  have : ∀ i, Fintype (I i) := fun i => (finite_primes hT.toIsPrimeSet fun _ h => h.1.1).fintype
  have : Fintype J := (finite_primes (hT.mono hL).toIsPrimeSet fun _ h => h.1.1).fintype
  obtain ⟨r, hr⟩ : ∃ r : Set (Place p) → Place p, ∀ K (w : Place p), r (w.prime K) ∈ w.prime K :=
    ⟨fun P => Classical.epsilon (· ∈ P), fun K w => Classical.epsilon_spec (p := (· ∈ w.prime K)) ⟨w, w.mem_prime_self K⟩⟩
  choose σ hσ eσ using fun w => mem_prime_comm (hr K w)
  have li : LinearIndependent κ fun (a : Σ i, I i) (j : J) =>
      (if (r j).prime K = a.2.1 then 1 else 0) * (ν a.1 ⟨_, hσ (r j)⟩ : κ) := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    rintro ⟨i₀, P⟩
    obtain ⟨w, ⟨hw, ht⟩, hP⟩ := P.2
    have ded := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom K.toSubgroup κ).comp
      (fun i : s => (Units.coeHom κ).comp (ν i)) fun i j h =>
        Subtype.ext (inj i.2 j.2 (MonoidHom.ext fun g => Units.ext (DFunLike.congr_fun h g))))
      (fun i => ∑ P' : I i, if w.prime K = P'.1 then c ⟨i, P'⟩ else 0) ?_ i₀
    · simpa [hP, Subtype.val_inj] using ded
    ext g
    set w₀ := r (w.prime K)
    have m : ∀ x ∈ K.toSubgroup, x • w₀ ∈ w.prime K := fun x hx => Place.prime_eq_of_mem (hr K w) ▸ ⟨x, hx, rfl⟩
    have hJ : ((g : 𝔾 p) • w₀).prime L ∈ J := by
      refine ⟨_, ⟨⟨System.prime_subset hT.stable hw.1 (m g g.2), fun h => hw.2 ?_⟩, fun x hx => ?_⟩, rfl⟩
      · exact System.prime_subset (E.isPrimeSet_P hK).stable h (mem_prime_comm (m g g.2))
      · rw [← hν i₀]; exact ht.of_mem (m g g.2) _ hx
    obtain ⟨h, hh, e⟩ := hr L ((g : 𝔾 p) • w₀)
    rw [← mul_smul] at e
    have e' := Place.prime_eq_of_mem (m (h * g) (mul_mem (hL hh) g.2))
    have key := congrFun hc ⟨_, hJ⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← e, e', Pi.zero_apply, Fintype.sum_sigma] at key ⊢
    refine (mul_eq_zero.1 (Eq.trans ?_ key)).resolve_right (χ ⟨h, hh⟩).ne_zero
    simp only [sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun P' _ => ?_
    split_ifs with hP'
    · obtain ⟨w', ⟨-, ht'⟩, e3⟩ := P'.2
      have := ht'.of_mem (v := w₀) (by rw [e3, ← hP']; exact hr _ _)
        ((Subgroup.inclusion hL ⟨h, hh⟩ * g)⁻¹ * ⟨_, hσ ((h * g) • w₀)⟩) (Place.mem_D.2 (by
          have := eσ ((h * g) • w₀)
          rw [e'] at this
          change ((h * g)⁻¹ * σ _) • w₀ = w₀
          rw [mul_smul, this, inv_smul_smul]))
      rw [map_mul, map_inv, inv_mul_eq_one, map_mul, hν] at this
      simp [← this]; ring
    · simp
  have := li.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma] at this
  simp only [← Nat.card_eq_fintype_card] at this
  rw [← sum_coe_sort]; exact this

variable [Fact p.Prime]

inductive Chain (K : Subgroup (𝔾 p)) : Set (Place p) → Set (Place p) → Prop
  | refl (T : _) : Chain K T T
  | step {S T : _} (hS : IsLevel K S) {w : Place p} (hw : w ∉ S) {φ : K} (hφ : w.IsFrob K φ)
      {l : Cl K S →ₜ* Multiplicative ℤ_[p]} (hl : l (toCl K S φ) ≠ 1) : Chain K (S ∪ w.prime K) T → Chain K S T

theorem Chain.trans {K : Subgroup (𝔾 p)} (h : Chain K S T) (k : Chain K T Z) : Chain K S Z := by
  induction h with
  | refl => exact k
  | step hS hw hφ hl _ ih => exact .step hS hw hφ hl (ih k)

theorem Chain.of_reach (hS : IsLevel K S) (hT : IsLevel K T) (k : S ⊆ T)
    (h : ∀ U, IsLevel K U → S ⊆ U → U ⊂ T → ∃ w ∈ T \ U, ∃ (φ : K.toSubgroup) (l : Cl K.toSubgroup U →ₜ* Multiplicative ℤ_[p]),
      w.IsFrob K φ ∧ l (toCl _ U φ) ≠ 1) : Chain K.toSubgroup S T := by
  induction hn : nPrimes K.toSubgroup (T \ S) using Nat.strong_induction_on generalizing S with | _ n ih => ?_
  obtain rfl | lt := k.eq_or_ssubset
  · exact .refl _
  obtain ⟨w, hw, φ, l, hφ, hl⟩ := h S hS le_rfl lt
  refine .step hS hw.2 hφ hl (ih _ (hn ▸ ?_) (hS.union (w.isPrimeSet_prime _))
    (Set.union_subset k (System.prime_subset hT.stable hw.1)) (fun U a b => h U a (Set.subset_union_left.trans b)) rfl)
  refine Set.ncard_lt_ncard ⟨Set.image_mono (Set.diff_subset_diff_right Set.subset_union_left), fun hs => ?_⟩
    (finite_primes hT.toIsPrimeSet Set.diff_subset)
  obtain ⟨v, hv, e⟩ := hs ⟨w, hw, rfl⟩
  exact hv.2 (.inr (e ▸ v.mem_prime_self _))

theorem Ample.chain (hT : Ample K.toSubgroup T) (hS : IsLevel K S) (k : S ⊆ T) : Chain K.toSubgroup S T :=
  .of_reach hS hT.level k fun U a _ => hT.reach U a

end ArtinSoluble.C
