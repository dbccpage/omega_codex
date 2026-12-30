import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.LinesChart
noncomputable section
namespace ArtinSoluble.C.Gal
open Matrix Lines

variable {p : ℕ} [Fact p.Prime] {A R ι σ : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R] [Fintype ι] [DecidableEq ι]
  [Fintype σ] [DecidableEq σ] {K L : LimitField p} {S T Z : Set (Place p)} {z : Place p} {Q : σ → Marked p}
  {κ : Type} [Field κ] [Algebra A κ] {H : Subgroup K.toSubgroup}
open Density MatRep LineConditions GenPos

theorem exists_num_ne_zero (hp : p ≠ 2) (hT : IsLevel K T) (hH : IsDeepCoset T H 1) {ρ : MatRep K.toSubgroup Unit κ}
    {c : ι → 𝔾 p →₀ κ} (hc : Point A ρ S Z z c Empty.elim) (hST : S ⊆ T) (h1 : SahLemmaHypotheses ρ.lin H) (h2 : SahLemmaHypotheses (ρ.tate A).lin H) :
    ∃ (n : ℕ) (Q : Fin n → Marked p), IsNew K T Q ∧ (∀ j, Q j ∈ coset H 1) ∧
      ∀ Δ, IsGal A ρ (S ∪ primes K Q) Z z Δ → num Δ c Q .univ ≠ 0 :=
  let ⟨n, R, ok, t⟩ := exists_triv hH hT subset_rfl hc hST h1 h2
  ⟨n, R, ok.1, ok.2, fun _ h => (num_ne_iff (ok.point hc hST h1) h _).2 t⟩

theorem exists_general_position [CharZero κ] (hp : p ≠ 2) (hT : IsLevel K T) (hH : IsDeepCoset T H 1) {I : Type} [Finite I]
    {ι σ : I → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
    (ρ : I → MatRep K.toSubgroup Unit κ) (S Z : I → Set (Place p)) (z : I → Place p) (c : ∀ i, ι i → 𝔾 p →₀ κ)
    (Q : ∀ i, σ i → Marked p) (hST : ∀ i, S i ∪ primes K (Q i) ⊆ T) (hc : ∀ i, Point A (ρ i) (S i) (Z i) (z i) (c i) (Q i))
    (hS : ∀ i, SahLemmaHypotheses (Sum.elim ρ (fun i => (ρ i).tate A) i).lin H)
    (hD : Density.Distinct fun i => (Sum.elim ρ (fun i => (ρ i).tate A) i).lin) :
    ∃ (n : ℕ) (Q' : Fin (n + 1) → Marked p), IsNew K T Q' ∧ (∀ j, Q' j ∈ coset H 1) ∧
      let q := fun i => Sum.elim (Q i) Q'
      ∀ Δ : ∀ i, (ι i ⊕ σ i ⊕ Fin (n + 1) → 𝔾 p) → κ, (∀ i, IsGal A (ρ i) (S i ∪ primes K (q i)) (Z i) (z i) (Δ i)) →
        let N := fun i => num (Δ i) (c i) (q i)
        (∀ i, Irreducible (Expansion.form (fun J => MvPolynomial.C (N i J)) (MvPolynomial.X ∘ Sum.inl) (MvPolynomial.X ∘ Sum.inr))) ∧
        ∀ i j (u : κ), (∀ x y : Marked p → ℕ, Expansion.form (N i) (fun w => x (q i w)) (fun w => y (q i w)) =
          u * Expansion.form (N j) (fun w => x (q j w)) (fun w => y (q j w))) → i = j := by
  have hST' := fun i => Set.subset_union_left.trans (hST i)
  have L1 : ∀ {n} {R : Fin n → _}, Ok T H R → ∀ i, Point A (ρ i) (S i) (Z i) (z i) (c i) R := fun h i => h.point (hc i) (hST' i) (hS (.inl i))
  have L2 : ∀ {n} {R : Fin n → _}, Ok T H R → ∀ i, Point A (ρ i) (S i) (Z i) (z i) (c i) (Sum.elim (Q i) R) := fun h i =>
    { hc i with new := new_sum (hc i).new (h.1.anti (hST i)), line := Sum.rec (hc i).line (L1 h i).line }
  have first : ∀ s : Set I, ∃ (n : ℕ) (R : Fin n → Marked p) (_ : Fin n), Ok T H R ∧ ∀ i ∈ s, ∃ J, Triv A (ρ i) (S i) (Z i) (c i) R J := fun s => by
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty =>
      obtain ⟨z, a, b, -⟩ := exists_new hH hT le_rfl H.one_mem
      exact ⟨1, _, 0, ⟨b, fun _ => a⟩, by simp⟩
    | @insert i s _ _ ih =>
      obtain ⟨n, R, w, hR, ih⟩ := ih
      obtain ⟨m, R', h1, h2⟩ := exists_triv hH (Bundle.level hT R) Set.subset_union_left (hc i) ((hST' i).trans Set.subset_union_left)
        (hS (.inl i)) (hS (.inr i))
      have ok := hR.append h1
      exact ⟨_, _, w.castAdd m, ok, Set.forall_mem_insert.2
        ⟨⟨_, (triv_iff (L1 ok i) (Fin.natAddEmb n) (Fin.append_right R R') _).1 h2⟩, fun j hj =>
          (ih j hj).elim fun J hJ => ⟨_, (triv_iff (L1 ok j) (Fin.castAddEmb m) (Fin.append_left R R') _).1 hJ⟩⟩⟩
  obtain ⟨n, R, w₀, hR, hne⟩ := first Set.univ
  let e : ∀ i, σ i ⊕ Fin n ↪ σ i ⊕ Fin (n + 1) := fun i => (Function.Embedding.refl _).sumMap Fin.castSuccEmb
  have hs : ∀ i, ∀ a ≠ Sum.inr (Fin.last n), ∃ b, e i b = a := by
    rintro i (a | a) h
    exacts [⟨.inl a, rfl⟩, ⟨.inr (a.castPred (by simpa using h)), rfl⟩]
  choose k k' hk hk' key using fun i J (hJ : Triv A (ρ i) (S i) (Z i) (c i) R J) w =>
    LineConditions.exists_cross hp (L2 hR i) ((triv_iff (Q := R) (L2 hR i) .inr (fun _ => rfl) J).1 hJ) w (e i) (.inr (Fin.last n)) (by simp [e]) (hs i)
  have hsub : ∀ i, S i ∪ primes K (Sum.elim (Q i) R) ⊆ T ∪ primes K R := fun i => by
    rw [primes, Set.iUnion_sum, ← Set.union_assoc]; exact Set.union_subset_union_left _ (hST i)
  obtain ⟨γ, hγ, g1, g2⟩ := exists_of_generic (κ := κ) (H := H)
    (P := fun γ => (∀ i J hJ w, k i J hJ w γ () ≠ 0 ∧ k' i J hJ w γ () ≠ 0) ∧ ∀ i j J hi hj, i ≠ j →
      k i J hi (.inr w₀) γ () * k' i J hi (.inr w₀) γ () - k j J hj (.inr w₀) γ () * k' j J hj (.inr w₀) γ () ≠ 0) (by
    simp only [Filter.eventually_and, Filter.eventually_all]
    refine ⟨fun i J hJ w => ⟨(hk i J hJ w).eventually (hS (.inl i)), (hk' i J hJ w).eventually (hS (.inr i))⟩, fun i j J hi hj hij => ?_⟩
    refine eventually_four (A := A) (T := T ∪ primes K R) (fun a => Sum.elim ρ (fun i => (ρ i).tate A) (![.inl i, .inr i, .inl j, .inr j] a))
      (fun _ => hS _) (fun a b f hf => ?_) ![k i J hi (.inr w₀), k' i J hi (.inr w₀), k j J hj (.inr w₀), k' j J hj (.inr w₀)] fun a => ?_
    · exact List.nodup_ofFn.1 (by simp [hij]) (hD _ _ f hf)
    · fin_cases a
      exacts [(hk i J hi _).mono (hsub i), (hk' i J hi _).mono (hsub i), (hk j J hj _).mono (hsub j), (hk' j J hj _).mono (hsub j)])
  obtain ⟨R', ok, eR, new⟩ := hR.exists_succ A κ hH hT subset_rfl hγ
  refine ⟨n, R', ok.1, ok.2, ?_⟩
  intro q Δ gal N
  have hN : ∀ i J, Triv A (ρ i) (S i) (Z i) (c i) R J ↔ N i ((J.map Fin.castSuccEmb).map .inr) ≠ 0 := fun i J =>
    ((triv_iff (L1 ok i) Fin.castSuccEmb eR J).trans (triv_iff (Q := R') (L2 ok i) .inr (fun _ => rfl) _)).trans
      (num_ne_iff (L2 ok i) (gal i) _).symm
  have key' : ∀ i J hJ w, cross (N i) ((J.map Fin.castSuccEmb).map .inr) (e i w) (.inr (Fin.last n)) =
      N i ((J.map Fin.castSuccEmb).map .inr) ^ 2 * (k i J hJ w γ () * k' i J hJ w γ ()) := fun i J hJ w => by
    obtain ⟨std, val⟩ := new _ (hsub i)
    have := key i J hJ w _ _ (L2 ok i) (gal i) (Sum.rec (fun _ => rfl) eR) std
    rw [Sum.elim_inr, val (hk i J hJ w), val (hk' i J hJ w), Finset.map_map] at this
    rw [Finset.map_map]
    exact this (g1 i J hJ w).2
  refine ⟨fun i => ?_, fun i j u h => by_contra fun hij => ?_⟩ <;> obtain ⟨J, hJ⟩ := hne i trivial
  · refine irreducible_form ((hN i J).1 hJ) (.inr (Fin.last n)) fun a ha => ?_
    obtain ⟨w, rfl⟩ := hs i a ha
    exact (key' i J hJ w).trans_ne (mul_ne_zero (pow_ne_zero _ ((hN i J).1 hJ)) (mul_ne_zero_iff.2 (g1 i J hJ w)))
  have prop : ∀ X : Finset (Fin (n + 1)), N i (X.map .inr) = u * N j (X.map .inr) := fun X => by
    have mem : ∀ i w, (∃ a ∈ X, R' a = q i w) ↔ w ∈ X.map .inr := fun i w => by
      rw [Finset.mem_map]
      exact exists_congr fun a => and_congr_right fun _ =>
        ⟨fun h => (L2 ok i).new.inj (.inr a) w 1 (one_mem _) ((one_smul _ _).trans (congrArg Marked.w h)), fun h => congrArg (q i) h⟩
    have := open Classical in h (fun z => if ∃ a ∈ X, R' a = z then 1 else 0) fun z => if ∃ a ∈ X, R' a = z then 0 else 1
    simpa only [mem, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Expansion.form_indicator] using this
  have h0 := prop _ ▸ (hN i J).1 hJ
  have hJ' := (hN j J).2 (right_ne_zero_of_mul h0)
  have last : ∀ i hJ, cross (fun X => N i (X.map .inr)) (J.map Fin.castSuccEmb) w₀.castSucc (Fin.last n) =
      N i ((J.map Fin.castSuccEmb).map .inr) ^ 2 * (k i J hJ (.inr w₀) γ () * k' i J hJ (.inr w₀) γ ()) := fun i hJ => by
    rw [← key', ← cross_map]; rfl
  have a := last i hJ
  have b := last j hJ'
  simp only [cross, prop] at a b
  exact mul_ne_zero (pow_ne_zero 2 h0) (g2 i j J hJ hJ' hij) (by linear_combination u ^ 2 * b - a)

end ArtinSoluble.C.Gal
