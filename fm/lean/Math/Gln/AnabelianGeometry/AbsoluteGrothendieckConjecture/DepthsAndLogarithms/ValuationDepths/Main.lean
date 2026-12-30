import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.ValuationDepths.OrderedGroupValuations

namespace AbsoluteGrothendieck.ConfigurationProductFibres.A
open AbsoluteGrothendieck.ConfigurationProductFibres Filter

theorem a_val (hT : DepthSumLemma) {K : Type} [Field K] (V : ValuationSubring K) {e m : ℕ}
    (X : Fin e → Fin (m + 2) → K) (h0 : ∀ s, X s 0 = 0) (h1 : ∀ s, X s 1 = 1)
    (hX : ∀ s, Function.Injective (X s))
    (hd : ∀ i j, i < j → V.valuation (∏ s, (X s j - X s i)) = 1) (hn : ∃ s j, X s j ∉ V) :
    ¬ Big e (m + 3) := by
  classical
  let lg : K → Additive V.ValueGroupˣ := fun a =>
    if h : a = 0 then 0 else Additive.ofMul (Units.mk0 (V.valuation a) ((map_ne_zero _).2 h))
  have hlg : ∀ a, a ≠ 0 → ((Additive.toMul (lg a) : V.ValueGroupˣ) : V.ValueGroup) = V.valuation a :=
    fun a h => by simp only [lg, dif_neg h, toMul_ofMul, Units.val_mk0]
  have hinj : ∀ a b : Additive V.ValueGroupˣ,
      ((Additive.toMul a : V.ValueGroupˣ) : V.ValueGroup) = (Additive.toMul b : V.ValueGroupˣ) → a = b :=
    fun a b h => Additive.toMul.injective (Units.ext h)
  have hle : ∀ a b, a ≠ 0 → b ≠ 0 → V.valuation a ≤ V.valuation b → lg a ≤ lg b := fun a b ha hb h => by
    rw [← hlg a ha, ← hlg b hb] at h
    exact Units.val_le_val.1 h
  have hne : ∀ s i j, i ≠ j → X s j - X s i ≠ 0 := fun s i j h h' => h (hX s (sub_eq_zero.1 h')).symm
  have hs : ∀ s i j, lg (X s j - X s i) = lg (X s i - X s j) := fun s i j => by
    by_cases h : i = j
    · rw [h]
    · apply hinj
      rw [hlg _ (hne s i j h), hlg _ (hne s j i (Ne.symm h)), Valuation.map_sub_swap]
  have hsum : ∀ i j, i < j → ∑ s, lg (X s j - X s i) = 0 := fun i j h => by
    apply hinj
    rw [toMul_sum, Units.coe_prod, Finset.prod_congr rfl fun s _ => hlg _ (hne s i j h.ne), ← map_prod,
      hd i j h]
    rfl
  refine a_group hT (fun s i j => lg (X s j - X s i)) 0 1 Fin.zero_ne_one hs
    (fun s i j k a b c => ?_) (fun s => ?_) (fun i j h => ?_) ?_
  · have := V.valuation.map_add (X s j - X s i) (X s k - X s j)
    rw [show X s j - X s i + (X s k - X s j) = X s k - X s i by ring] at this
    rcases le_max_iff.1 this with h | h
    · exact le_max_of_le_left (hle _ _ (hne s i k c) (hne s i j a) h)
    · exact le_max_of_le_right (hle _ _ (hne s i k c) (hne s j k b) h)
  · apply hinj
    show ((Additive.toMul (lg (X s 1 - X s 0)) : V.ValueGroupˣ) : V.ValueGroup) = _
    rw [hlg _ (hne s 0 1 Fin.zero_ne_one), h0, h1, sub_zero, map_one]
    rfl
  · rcases lt_or_gt_of_ne h with h | h
    · exact hsum i j h
    · rw [← hsum j i h]
      exact Finset.sum_congr rfl fun s _ => hs s i j
  · obtain ⟨s, j, hj⟩ := hn
    have hj0 : (0 : Fin (m + 2)) ≠ j := fun h => hj (by rw [← h, h0]; exact V.zero_mem)
    refine ⟨s, 0, j, hj0, fun h => hj ?_⟩
    have := hlg _ (hne s 0 j hj0)
    rw [show lg (X s j - X s 0) = 0 from h, h0, sub_zero] at this
    exact (V.valuation_le_one_iff _).1 (le_of_eq this.symm)

theorem a_subring {Ω K : Type} [Field Ω] [IsAlgClosed Ω] [Field K] (ι : Ω →+* K) {u : K}
    (hu : u ∉ ι.range) : ∃ V : ValuationSubring K, (∀ a, ι a ∈ V) ∧ u ∉ V := by
  have : IsIntegrallyClosedIn ι.range K := by
    refine Subring.isIntegrallyClosedIn_iff.2 fun x hx => ?_
    letI : Algebra Ω K := ι.toAlgebra
    letI : Algebra Ω ι.range := ι.rangeRestrict.toAlgebra
    haveI : IsScalarTower Ω ι.range K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : Algebra.IsIntegral Ω ι.range := Algebra.isIntegral_of_surjective ι.rangeRestrict_surjective
    have hx' : IsIntegral Ω x := isIntegral_trans x hx
    exact minpoly.mem_range_of_degree_eq_one Ω x
      (IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible hx'))
  obtain ⟨V, h1, h2⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hu
  exact ⟨V, fun a => h1 ⟨a, rfl⟩, h2⟩

theorem a_main_of (hT : DepthSumLemma) : ConfigurationProductFiniteFibres := by
  intro Ω _ _ e m d hB
  set Z := {x : Fin e → Fin (m + 2) → Ω | (∀ s, x s 0 = 0 ∧ x s 1 = 1 ∧ Function.Injective (x s)) ∧
    ∀ i j, i < j → ∏ s, (x s j - x s i) = d i j} with hZ
  by_contra hinf
  obtain ⟨s0, j0, h⟩ : ∃ s j, ((fun x : Fin e → Fin (m + 2) → Ω => x s j) '' Z).Infinite := by
    by_contra hc
    have hf : ∀ s j, ((fun x : Fin e → Fin (m + 2) → Ω => x s j) '' Z).Finite := fun s j =>
      Set.not_infinite.1 fun h => hc ⟨s, j, h⟩
    exact hinf ((Set.Finite.pi' fun s => Set.Finite.pi' fun j => hf s j).subset
      fun x hx s j => ⟨x, hx, rfl⟩)
  choose xs hxs hxe using fun n : ℕ => (h.natEmbedding _ n).2
  have hxi : Function.Injective fun n => xs n s0 j0 := fun n k hnk =>
    (h.natEmbedding _).injective (Subtype.ext ((hxe n).symm.trans (hnk.trans (hxe k))))
  let c : (ℕ → Ω) →+* Germ (hyperfilter ℕ : Filter ℕ) Ω := Germ.coeRingHom _
  let ι : Ω →+* Germ (hyperfilter ℕ : Filter ℕ) Ω := c.comp (Pi.constRingHom ℕ Ω)
  have hc : ∀ f g : ℕ → Ω, c f = c g → ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n = g n :=
    fun f g h => Germ.coe_eq.1 h
  have hu : c (fun n => xs n s0 j0) ∉ ι.range := by
    rintro ⟨a, ha⟩
    have h1 := hc _ _ ha
    have h2 : {n | a = xs n s0 j0}.Finite := Set.Subsingleton.finite fun n hn k hk =>
      hxi (Eq.trans (Eq.symm hn) hk)
    exact h2.notMem_hyperfilter h1
  obtain ⟨V, hV, huV⟩ := a_subring ι hu
  refine a_val hT V (fun s j => c fun n => xs n s j) (fun s => ?_) (fun s => ?_) (fun s i j hij => ?_)
    (fun i j hij => ?_) ⟨s0, j0, huV⟩ hB
  · rw [show (fun n => xs n s 0) = 0 from funext fun n => ((hxs n).1 s).1, map_zero]
  · rw [show (fun n => xs n s 1) = 1 from funext fun n => ((hxs n).1 s).2.1, map_one]
  · obtain ⟨n, hn⟩ := (hc _ _ hij).exists
    exact ((hxs n).1 s).2.2 hn
  · have e1 : ∏ s, (c (fun n => xs n s j) - c fun n => xs n s i) = ι (d i j) := by
      simp only [← map_sub, ← map_prod]
      show c _ = c _
      congr 1
      funext n
      rw [Finset.prod_apply]
      exact (hxs n).2 i j hij
    have hd0 : d i j ≠ 0 := by
      rw [← (hxs 0).2 i j hij]
      exact Finset.prod_ne_zero_iff.2 fun s _ h' =>
        hij.ne' (((hxs 0).1 s).2.2 (sub_eq_zero.1 h'))
    rw [e1]
    have h1 := (V.valuation_le_one_iff _).2 (hV (d i j))
    have h2 := (V.valuation_le_one_iff _).2 (hV (d i j)⁻¹)
    rw [map_inv₀, map_inv₀] at h2
    have h3 : V.valuation (ι (d i j)) ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 hd0)
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h3)).1 h2)

end AbsoluteGrothendieck.ConfigurationProductFibres.A
