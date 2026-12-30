import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.GeneralPosition.CrossProduct
namespace ArtinSoluble.GenPos
open Matrix Lines Charts Density MatRep Filter Function

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S T : Set (Place p)} {H : Subgroup K.toSubgroup} {σ σ' : Type}
  {Q : σ → Marked p} {Q' : σ' → Marked p}

theorem new_sum (h : IsNew K S Q) (h' : IsNew K (S ∪ primes K Q) Q') : IsNew K S (Sum.elim Q Q') := by
  have key : ∀ i j, ∀ g ∈ K.toSubgroup, g • (Q i).w ≠ (Q' j).w := fun i j g hg e =>
    h'.not_mem j (.inr (Set.mem_iUnion.2 ⟨i, g, hg, e⟩))
  refine ⟨Sum.rec h.deep h'.deep, Sum.rec h.not_mem fun j hj => h'.not_mem j (.inl hj), ?_⟩
  rintro (i | i) (j | j) g hg e
  exacts [congrArg _ (h.inj i j g hg e), (key i j g hg e).elim,
    (key j i g⁻¹ (inv_mem hg) (inv_smul_eq_iff.2 e.symm)).elim, congrArg _ (h'.inj i j g hg e)]

theorem exists_new (hH : IsDeepCoset S H 1) (hT : IsLevel K T) (hST : S ⊆ T) {γ : K.toSubgroup} (hγ : γ ∈ H) :
    ∃ z ∈ coset H 1, IsNew K T (fun _ : Fin 1 => z) ∧ z.w.I ≤ K ∧ z.w.tame z.τ = 1 ∧
      ∃ r : K.toSubgroup, ↑r ∈ ramKer K T ∧ inK K z.φ = γ * r := by
  obtain ⟨z, hz, hD, h1, hn, hr, he, -⟩ := chebotarev hT.toIsPrimeSet γ.2 Set.countable_empty
  let r : K.toSubgroup := ⟨_, ramKer_le K T hr⟩
  have e : z.φ = (γ * r : K.toSubgroup) := by simp [r]
  exact ⟨z, ⟨γ * r, mul_mem hγ (hH.ramKer_le r (ramKer_mono le_rfl hST hr)), by rwa [mul_one]⟩,
    ⟨fun _ => ⟨hz, (hz.isFrob.isDeep_iff hz.moving.not_mem_pPlaces).2 (he.trans (hH.eps_H γ hγ))⟩,
      fun _ => by simpa using hn 1, fun _ _ _ _ _ => Subsingleton.elim _ _⟩,
    z.w.I_le_D.trans hD, h1, r, hr, (congrArg _ e).trans (inK_coe _ _)⟩

variable {A κ I : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [Field κ] [CharZero κ] [Algebra A κ] {E : ImagQuad p}

section
variable {ρ : MatRep K.toSubgroup Unit κ} {k : K.toSubgroup → Unit → κ}

theorem line_one : IsLineMat 1 1 (1 : Unit → κ) 0 0 :=
  ⟨by simp, by simp, 1, by simp, by simp [Matrix.isUnit_iff_isUnit_det]⟩

theorem line_of_coset (h : SahLemmaHypotheses ρ.lin H) {z : Marked p} (hz : z ∈ coset H 1) :
    IsLineMat 1 (ρ (inK K z.φ)) (1 : Unit → κ) 0 0 := by
  obtain ⟨γ, hγ, e⟩ := hz
  rw [e, inK_coe, mul_one, show ρ γ = 1 from Matrix.ext_iff_mulVec.2 fun x => by
    simpa using LinearMap.congr_fun (h.trivial γ hγ) x]
  exact line_one

theorem Nonzero.isPoly (hk : Nonzero A ρ T k) (h : SahLemmaHypotheses ρ.lin H) : IsPoly H fun g => k g () :=
  .of_add fun _ hδ g => congrFun (h.cocycle_mul (IsContCocycle.mul hk.mem) hδ g) ()

theorem proj_ne : (LinearMap.proj () : (Unit → κ) →ₗ[κ] κ) ≠ 0 := fun h => by simpa using LinearMap.congr_fun h 1

theorem Nonzero.eventually (hk : Nonzero A ρ T k) (h : SahLemmaHypotheses ρ.lin H) : ∀ᶠ γ in generic κ H, k γ () ≠ 0 :=
  (hk.isPoly h).eventually (h.exists_ne_zero (IsContCocycle.mul hk.mem) (mt Bundle.mem_range_iff.2 hk.ne) proj_ne)

theorem Nonzero.mono (hk : Nonzero A ρ S k) (h : S ⊆ T) : Nonzero A ρ T k := ⟨cocycles_mono h hk.mem, hk.ne⟩

theorem eventually_four (π : Fin 4 → MatRep K.toSubgroup Unit κ) (hS : ∀ i, SahLemmaHypotheses (π i).lin H)
    (hD : Distinct fun i => (π i).lin) (k : Fin 4 → K.toSubgroup → Unit → κ) (hk : ∀ i, Nonzero A (π i) T (k i)) :
    ∀ᶠ γ in generic κ H, k 0 γ () * k 1 γ () - k 2 γ () * k 3 γ () ≠ 0 := by
  have P := fun i => (hk i).isPoly (hS i)
  refine (((P 0).mul (P 1)).sub ((P 2).mul (P 3))).eventually ?_
  simpa only [map_sub, map_mul, MvPolynomial.eval_X, mul_one, LinearMap.proj_apply] using
    exists_eval_line_ne_zero (J := fun _ => Unit) hS hD (.of_charZero _) (fun i _ => k i)
      (fun i _ => IsContCocycle.mul (hk i).mem) (fun i c h => funext fun _ => by_contra fun hc => (hk i).ne
        ((Submodule.smul_mem_iff _ (show c () ≠ 0 from hc)).1 (Bundle.mem_range_iff.2 (by simpa using h))))
      (fun _ => LinearMap.proj ()) (fun _ => proj_ne) 1
      (P := .X ⟨0, ()⟩ * .X ⟨1, ()⟩ - .X ⟨2, ()⟩ * .X ⟨3, ()⟩) fun h => by
        simpa using congrArg (MvPolynomial.eval fun s : Σ _ : Fin 4, Unit => if s.1 = 2 then (0 : κ) else 1) h
end

variable [Finite I] {ι : I → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]

theorem main (hT : IsLevel K T) (hH : IsDeepCoset T H 1) (ρ : I → MatRep K.toSubgroup Unit κ)
    (S Z : I → Set (Place p)) (Q : ∀ i, ι i → Marked p) (hST : ∀ i, S i ∪ primes K (Q i) ⊆ T)
    (hL : ∀ i, (ρ i).Lined A E (S i) (Z i) (Q i) 1)
    (reg : ∀ i, ∀ v ∈ Z i, localInv (ρ i).lin v = ⊥)
    (reg' : ∀ i, ∀ v ∈ S i \ Z i, localInv ((ρ i).tate A).lin v = ⊥)
    (hS : ∀ i, SahLemmaHypotheses (Sum.elim ρ (fun i => (ρ i).tate A) i).lin H)
    (hD : Distinct fun i => (Sum.elim ρ (fun i => (ρ i).tate A) i).lin) :
    ∃ (n : ℕ) (Q' : Fin (n + 1) → Marked p), IsNew K T Q' ∧ (∀ j, Q' j ∈ coset H 1) ∧
      let q := fun i => Sum.elim (Q i) Q'
      let Δ := fun i J => (ρ i).galVec A (S i) (Z i) (q i) 1 (sel J)
      (∀ i, Irreducible (Expansion.form (fun J => MvPolynomial.C (Δ i J)) (MvPolynomial.X ∘ Sum.inl) (MvPolynomial.X ∘ Sum.inr))) ∧
      ∀ i j (u : κ), (∀ x y : Marked p → ℕ, Expansion.form (Δ i) (fun w => x (q i w)) (fun w => y (q i w)) =
        u * Expansion.form (Δ j) (fun w => x (q j w)) (fun w => y (q j w))) → i = j := by
  have hST' := fun i => Set.subset_union_left.trans (hST i)
  let Ok : ∀ {n : ℕ}, (Fin n → Marked p) → Prop := fun R => IsNew K T R ∧ ∀ j, R j ∈ coset H 1 ∧ (R j).w.I ≤ K
  have L1 : ∀ {n} {R : Fin n → _}, Ok R → ∀ i, (ρ i).Lined A E (S i) (Z i) R 1 := fun h i =>
    ⟨(hL i).odd, (hL i).bal, (hL i).rep, h.1.anti (hST' i), fun j => line_of_coset (hS (.inl i)) (h.2 j).1⟩
  have L2 : ∀ {n} {R : Fin n → _}, Ok R → ∀ i, (ρ i).Lined A E (S i) (Z i) (Sum.elim (Q i) R) 1 := fun h i =>
    ⟨(hL i).odd, (hL i).bal, (hL i).rep, new_sum (hL i).new (h.1.anti (hST i)), Sum.rec (hL i).line (L1 h i).line⟩
  have app : ∀ {n m} {R : Fin n → _} {R' : Fin m → _}, Ok R → IsNew K (T ∪ primes K R) R' →
      (∀ j, R' j ∈ coset H 1 ∧ (R' j).w.I ≤ K) → Ok (Fin.append R R') := fun h h1 h2 => by
    refine ⟨?_, Fin.addCases (by simpa using h.2) (by simpa using h2)⟩
    convert (new_sum h.1 h1).comp finSumFinEquiv.symm.toEmbedding
    exact funext (Fin.addCases (by simp) (by simp))
  have first : ∀ s : Set I, ∃ (n : ℕ) (R : Fin n → Marked p) (_ : Fin n), Ok R ∧
      ∀ i ∈ s, ∃ J, (ρ i).galVec A (S i) (Z i) R 1 (sel J) ≠ 0 := fun s => by
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty =>
      obtain ⟨z, a, b, c, -⟩ := exists_new hH hT le_rfl H.one_mem
      exact ⟨1, _, 0, ⟨b, fun _ => ⟨a, c⟩⟩, by simp⟩
    | @insert i s _ _ ih =>
      obtain ⟨n, R, w, hR, ih⟩ := ih
      obtain ⟨T₀, hT₀, hI⟩ := K.exists_level
      have sees : (ρ i).SeesPairs A (S i) {z | z.w ∉ T ∪ primes K R ∧ z ∈ coset H 1 ∧ z.w.I ≤ K} 1 :=
        fun T' hT' _ h hh h' hh' h0 h0' => by
          obtain ⟨z, a, b, c, d⟩ := seesPairs_coset (ℓ := 1) (hL i).odd ((hL i).rep.mono (hST' i)) hH (hS (.inl i))
            (hS (.inr i)) (by rw [map_one]; exact line_one) _
            (((Bundle.level hT R).union hT'.toIsPrimeSet).union (hT₀.mono le_top).toIsPrimeSet)
            (fun _ h => .inl (.inl (.inl h))) h (cocycles_mono (hST' i) hh) h' (cocycles_mono (hST' i) hh') h0 h0'
          exact ⟨z, ⟨fun h => c (.inl (.inl h)), a, hI _ fun h => c (.inr h)⟩, b, fun h => c (.inl (.inr h)), d⟩
      obtain ⟨m, R', h1, h2, h3⟩ := sees.exists_galVec_ne_zero (hL i).odd (hL i).bal (hL i).rep (reg i) (reg' i)
      have ok := app hR ⟨h2.new.deep, fun j => (h1 j).1, h2.new.inj⟩ fun j => (h1 j).2
      exact ⟨_, _, w.castAdd m, ok, Set.forall_mem_insert.2
        ⟨⟨_, (galVec_ne_iff (L1 ok i) (Fin.natAddEmb n) (Fin.append_right R R') _).1 h3⟩, fun j hj =>
          (ih j hj).elim fun J hJ => ⟨_, (galVec_ne_iff (L1 ok j) (Fin.castAddEmb m) (Fin.append_left R R') _).1 hJ⟩⟩⟩
  obtain ⟨n, R, w₀, hR, hne⟩ := first Set.univ
  let e : ∀ i, ι i ⊕ Fin n ↪ ι i ⊕ Fin (n + 1) := fun i => (Embedding.refl _).sumMap Fin.castSuccEmb
  have hs : ∀ i, ∀ a ≠ Sum.inr (Fin.last n), ∃ b, e i b = a := by
    rintro i (a | a) h
    exacts [⟨.inl a, rfl⟩, ⟨.inr (a.castPred (by simpa using h)), rfl⟩]
  choose k k' hk hk' key using fun i J (hJ : (ρ i).galVec A (S i) (Z i) R 1 (sel J) ≠ 0) w =>
    exists_cross (L2 hR i) (reg' i) ((galVec_ne_iff (Q := R) (L2 hR i) Embedding.inr (fun _ => rfl) J).1 hJ)
      (Finset.forall_mem_map.2 fun j _ => (hR.2 j).2) w (e i) (.inr (Fin.last n)) (by simp [e]) (hs i)
  have hsub : ∀ i, S i ∪ primes K (Sum.elim (Q i) R) ⊆ T ∪ primes K R := fun i => by
    rw [primes, Set.iUnion_sum, ← Set.union_assoc]; exact Set.union_subset_union_left _ (hST i)
  replace hk := fun i J hJ w => (hk i J hJ w).mono (hsub i)
  replace hk' := fun i J hJ w => (hk' i J hJ w).mono (hsub i)
  obtain ⟨γ, hγ, g1, g2⟩ := exists_of_generic (κ := κ) (H := H)
    (P := fun γ => (∀ i J hJ w, k i J hJ w γ () ≠ 0 ∧ k' i J hJ w γ () ≠ 0) ∧ ∀ i j J hi hj, i ≠ j →
      k i J hi (.inr w₀) γ () * k' i J hi (.inr w₀) γ () - k j J hj (.inr w₀) γ () * k' j J hj (.inr w₀) γ () ≠ 0) (by
    simp only [eventually_and, eventually_all]
    refine ⟨fun i J hJ w => ⟨(hk i J hJ w).eventually (hS (.inl i)), (hk' i J hJ w).eventually (hS (.inr i))⟩,
      fun i j J hi hj hij => ?_⟩
    refine eventually_four (A := A) (T := T ∪ primes K R) (fun a => Sum.elim ρ (fun i => (ρ i).tate A) (![.inl i, .inr i, .inl j, .inr j] a))
      (fun _ => hS _) (fun a b f hf => ?_)
      ![k i J hi (.inr w₀), k' i J hi (.inr w₀), k j J hj (.inr w₀), k' j J hj (.inr w₀)] fun a => ?_
    · exact List.nodup_ofFn.1 (by simp [hij]) (hD _ _ f hf)
    · fin_cases a
      exacts [hk i J hi _, hk' i J hi _, hk j J hj _, hk' j J hj _])
  obtain ⟨z, hz, hnew, hI, h1, r, hr, hφ⟩ := exists_new hH (Bundle.level hT R) Set.subset_union_left hγ
  have val : ∀ {π : MatRep K.toSubgroup Unit κ} {h}, Nonzero A π (T ∪ primes K R) h → h (inK K z.φ) = h γ := fun hh => by
    rw [hφ, IsContCocycle.mul hh.mem, IsContCocycle.ramKer hh.mem (Bundle.level hT R).stable hr, map_zero, add_zero]
  obtain ⟨R', ok, eR, ez⟩ : ∃ R' : Fin (n + 1) → _, Ok R' ∧ (∀ j : Fin n, R' j.castSucc = R j) ∧ R' (Fin.last n) = z :=
    ⟨_, app hR hnew fun _ => ⟨hz, hI⟩, Fin.append_left _ _, Fin.append_right R (fun _ : Fin 1 => z) 0⟩
  refine ⟨n, R', ok.1, fun j => (ok.2 j).1, ?_⟩
  intro q Δ
  have hΔ : ∀ i J, (ρ i).galVec A (S i) (Z i) R 1 (sel J) ≠ 0 ↔ Δ i ((J.map Fin.castSuccEmb).map .inr) ≠ 0 := fun i J =>
    (galVec_ne_iff (L1 ok i) Fin.castSuccEmb eR J).trans (galVec_ne_iff (Q := R') (L2 ok i) .inr (fun _ => rfl) _)
  have key' : ∀ i J hJ w, ∃ t ≠ 0, ((Sum.elim (Q i) R w).w.I ≤ K → t = k' i J hJ w γ ()) ∧
      cross (Δ i) ((J.map Fin.castSuccEmb).map .inr) (e i w) (.inr (Fin.last n)) =
        Δ i ((J.map Fin.castSuccEmb).map .inr) ^ 2 * (k i J hJ w γ () * t) := fun i J hJ w => by
    have := key i J hJ w _ (L2 ok i) (Sum.rec (fun _ => rfl) eR) z ez hI h1
    rw [val (hk i J hJ w), val (hk' i J hJ w), Finset.map_map] at this
    rw [Finset.map_map]
    exact this (g1 i J hJ w).2
  refine ⟨fun i => ?_, fun i j u h => by_contra fun hij => ?_⟩ <;> obtain ⟨J, hJ⟩ := hne i trivial
  · refine irreducible_form ((hΔ i J).1 hJ) (.inr (Fin.last n)) fun a ha => ?_
    obtain ⟨w, rfl⟩ := hs i a ha
    obtain ⟨t, ht, -, h⟩ := key' i J hJ w
    exact h.trans_ne (mul_ne_zero (pow_ne_zero _ ((hΔ i J).1 hJ)) (mul_ne_zero (g1 i J hJ w).1 ht))
  have prop : ∀ X : Finset (Fin (n + 1)), Δ i (X.map .inr) = u * Δ j (X.map .inr) := fun X => by
    have mem : ∀ i w, (∃ a ∈ X, R' a = q i w) ↔ w ∈ X.map .inr := fun i w => by
      rw [Finset.mem_map]
      exact exists_congr fun a => and_congr_right fun _ =>
        ⟨fun h => (L2 ok i).new.inj (.inr a) w 1 (one_mem _) ((one_smul _ _).trans (congrArg Marked.w h)),
          fun h => congrArg (q i) h⟩
    have := open Classical in h (fun z => if ∃ a ∈ X, R' a = z then 1 else 0) fun z => if ∃ a ∈ X, R' a = z then 0 else 1
    simpa only [mem, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Expansion.form_indicator] using this
  have h0 := prop _ ▸ (hΔ i J).1 hJ
  have hJ' := (hΔ j J).2 (right_ne_zero_of_mul h0)
  have last : ∀ i hJ, cross (fun X => Δ i (X.map .inr)) (J.map Fin.castSuccEmb) w₀.castSucc (Fin.last n) =
      Δ i ((J.map Fin.castSuccEmb).map .inr) ^ 2 * (k i J hJ (.inr w₀) γ () * k' i J hJ (.inr w₀) γ ()) := fun i hJ => by
    obtain ⟨t, -, ht, h⟩ := key' i J hJ (.inr w₀)
    rw [← ht (hR.2 w₀).2, ← h, ← cross_map]; rfl
  have a := last i hJ
  have b := last j hJ'
  simp only [cross, prop] at a b
  exact mul_ne_zero (pow_ne_zero 2 h0) (g2 i j J hJ hJ' hij) (by linear_combination u ^ 2 * b - a)

end ArtinSoluble.GenPos
