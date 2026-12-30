import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.LimitCocycleStatement

universe v' w'

namespace PadicSections
namespace B

private theorem exists_infinite_subset_const_of_finite {β : Type*} (s : Set ℕ) (hs : s.Infinite) (k : ℕ → β)
    (T : Set β) (hT : T.Finite) (hk : ∀ i, k i ∈ T) :
    ∃ s' : Set ℕ, s' ⊆ s ∧ s'.Infinite ∧ ∀ i ∈ s', ∀ j ∈ s', k i = k j := by
  by_contra hne
  push Not at hne
  apply hs
  have hfin : ∀ t ∈ T, (s ∩ k ⁻¹' {t}).Finite := by
    intro t _
    by_contra hinf
    obtain ⟨i, hi, j, hj, hij⟩ := hne _ Set.inter_subset_left hinf
    have hi' : k i = t := hi.2
    have hj' : k j = t := hj.2
    exact hij (hi'.trans hj'.symm)
  refine (hT.biUnion hfin).subset ?_
  intro i hi
  exact Set.mem_biUnion (hk i) ⟨hi, rfl⟩

private theorem exists_nested_infinite_const {β : ℕ → Type*} (k : ∀ m, ℕ → β m) (T : ∀ m, Set (β m))
    (hT : ∀ m, (T m).Finite) (hk : ∀ m i, k m i ∈ T m) :
    ∃ A : ℕ → Set ℕ, (∀ n, (A n).Infinite) ∧ (∀ n, A (n+1) ⊆ A n) ∧
      ∀ n, ∀ i ∈ A n, ∀ j ∈ A n, k n i = k n j := by
  let step : ∀ n, {s : Set ℕ // s.Infinite} → {s : Set ℕ // s.Infinite} := fun n s =>
    ⟨Classical.choose (exists_infinite_subset_const_of_finite s.1 s.2 (k n) (T n) (hT n) (hk n)),
     (Classical.choose_spec (exists_infinite_subset_const_of_finite s.1 s.2 (k n) (T n) (hT n) (hk n))).2.1⟩
  let B : ℕ → {s : Set ℕ // s.Infinite} := fun n =>
    Nat.rec (motive := fun _ => {s : Set ℕ // s.Infinite})
      (step 0 ⟨Set.univ, Set.infinite_univ⟩) (fun n s => step (n+1) s) n
  refine ⟨fun n => (B n).1, fun n => (B n).2, ?_, ?_⟩
  · intro n
    exact (Classical.choose_spec
      (exists_infinite_subset_const_of_finite (B n).1 (B n).2 (k (n+1)) (T (n+1)) (hT _) (hk _))).1
  · intro n
    cases n with
    | zero => exact (Classical.choose_spec
        (exists_infinite_subset_const_of_finite _ Set.infinite_univ (k 0) (T 0) (hT 0) (hk 0))).2.2
    | succ n => exact (Classical.choose_spec
        (exists_infinite_subset_const_of_finite (B n).1 (B n).2 (k (n+1)) (T (n+1)) (hT _) (hk _))).2.2

theorem cocycleDiagonalLimit_holds : CocycleDiagonalLimit.{v', w'} := by
  intro F _ _ _ _ S hS hN hO hI Γ _ α hα c hc hfin
  obtain ⟨A, hAi, hAs, hAk⟩ := exists_nested_infinite_const (fun m i => fun g : Γ => (c i g : F ⧸ S m))
    (fun m => {t : Γ → F ⧸ S m | ∃ i, t = fun g => (c i g : F ⧸ S m)}) hfin
    (fun m i => ⟨i, rfl⟩)
  have hAa : ∀ m n, m ≤ n → A n ⊆ A m := by
    intro m n hmn
    induction hmn with
    | refl => exact fun _ h => h
    | step _ ih => exact (hAs _).trans ih
  obtain ⟨φ, hφ, hφA⟩ := Filter.extraction_forall_of_frequently (P := fun n k => k ∈ A n)
    (fun n => Nat.frequently_atTop_iff_infinite.2 (hAi n))
  have hkey : ∀ m i, m ≤ i → ∀ g, c (φ i) g / c (φ m) g ∈ S m := by
    intro m i hmi g
    have h1 := hAk m (φ i) (hAa m i hmi (hφA i)) (φ m) (hφA m)
    have h2 : (c (φ i) g : F ⧸ S m) = (c (φ m) g : F ⧸ S m) := congrFun h1 g
    have := hN m
    exact QuotientGroup.eq_iff_div_mem.1 h2
  have hlim : ∀ g, ∃ y : F, ∀ m, y / c (φ m) g ∈ S m := by
    intro g
    let C : ℕ → Set F := fun m => {y | y / c (φ m) g ∈ S m}
    have hCc : ∀ m, IsClosed (C m) := fun m =>
      (Subgroup.isClosed_of_isOpen (S m) (hO m)).preimage (continuous_id.div' continuous_const)
    have hCs : ∀ m, C (m+1) ⊆ C m := by
      intro m y hy
      have hy' : y / c (φ (m+1)) g ∈ S (m+1) := hy
      have h := hS (Nat.le_succ m) hy'
      have h' := hkey m (m+1) (Nat.le_succ m) g
      have e : y / c (φ (m+1)) g * (c (φ (m+1)) g / c (φ m) g) = y / c (φ m) g := by
        simp [div_eq_mul_inv, mul_assoc]
      show y / c (φ m) g ∈ S m
      rw [← e]
      exact (S m).mul_mem h h'
    have hCn : ∀ m, (C m).Nonempty := fun m => ⟨c (φ m) g, by
      show c (φ m) g / c (φ m) g ∈ S m
      rw [div_self']
      exact (S m).one_mem⟩
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hCs hCn
      (hCc 0).isCompact hCc
    exact ⟨y, fun m => Set.mem_iInter.1 hy m⟩
  choose c₀ hc₀ using hlim
  have hconv : ∀ m i, m ≤ i → ∀ g, rel (c (φ i)) c₀ g ∈ S m := by
    intro m i hmi g
    have h := (S m).mul_mem (hkey m i hmi g) ((S m).inv_mem (hc₀ g m))
    have e : c (φ i) g / c (φ m) g * (c₀ g / c (φ m) g)⁻¹ = rel (c (φ i)) c₀ g := by
      simp [rel, div_eq_mul_inv, mul_assoc]
    rwa [e] at h
  refine ⟨c₀, ?_, φ, hφ, fun m => ⟨m, fun i hi g => hconv m i hi g⟩⟩
  intro g h
  rw [← div_eq_one]
  have hmem : c₀ (g * h) / (c₀ g * α g (c₀ h)) ∈ ⨅ m, S m := by
    rw [Subgroup.mem_iInf]
    intro m
    have := hN m
    rw [← QuotientGroup.eq_iff_div_mem]
    have e : ∀ x, (c₀ x : F ⧸ S m) = (c (φ m) x : F ⧸ S m) := fun x =>
      QuotientGroup.eq_iff_div_mem.2 (hc₀ x m)
    have eα : ((α g (c₀ h)) : F ⧸ S m) = (α g (c (φ m) h) : F ⧸ S m) := by
      apply QuotientGroup.eq_iff_div_mem.2
      rw [← map_div]
      exact hα g m _ (hc₀ h m)
    rw [QuotientGroup.mk_mul, e, e, eα, ← QuotientGroup.mk_mul, ← hc (φ m) g h]
  rw [hI] at hmem
  exact Subgroup.mem_bot.1 hmem

theorem twistClassClosed_holds : TwistClassClosed.{v', w'} := by
  intro F _ _ _ _ _ S hN hB Γ _ α hαc c c₀ g x hc hconv
  have hK : IsCompact (Set.range fun b : F => b⁻¹ * x * α g b) :=
    isCompact_range ((continuous_inv.mul continuous_const).mul (hαc g))
  have hT : Filter.Tendsto (fun i => c i g) Filter.atTop (nhds (c₀ g)) := by
    intro U hU
    have hU' : (fun y : F => y * c₀ g) ⁻¹' U ∈ nhds (1 : F) := by
      apply (continuous_mul_const (c₀ g)).continuousAt.preimage_mem_nhds
      simpa using hU
    obtain ⟨m, hm⟩ := hB _ hU'
    obtain ⟨i₀, hi₀⟩ := hconv m
    rw [Filter.mem_map, Filter.mem_atTop_sets]
    refine ⟨i₀, fun i hi => ?_⟩
    have h := hm (hi₀ i hi)
    simpa [rel] using h
  have hev : ∀ᶠ i in Filter.atTop, c i g ∈ Set.range fun b : F => b⁻¹ * x * α g b :=
    Filter.Eventually.of_forall fun i => by
      obtain ⟨a, ha⟩ := hc i
      exact ⟨a, ha.symm⟩
  obtain ⟨b, hb⟩ := hK.isClosed.mem_of_tendsto hT hev
  exact ⟨b, hb.symm⟩

end B
end PadicSections
