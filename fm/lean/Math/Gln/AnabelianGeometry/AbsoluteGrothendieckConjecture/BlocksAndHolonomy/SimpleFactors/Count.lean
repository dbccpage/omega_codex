import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.SimpleFactors.MinimalStableStep

namespace AbsoluteGrothendieck.HolonomyTower.IsSubquotientOf
open AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.HolonomyTower.SimpleObjectsUpToShift
noncomputable section
variable {k : Type} [Field k] {E : k → k} {V : Type} [AddCommGroup V] [Module k V] {Θ : V → V}

theorem leib_map_sum (hL : Leib E Θ) {t : ℕ} (f : Fin t → V) : Θ (∑ i, f i) = ∑ i, Θ (f i) :=
  map_sum (AddMonoidHom.mk' Θ hL.1) f _

theorem exists_simple_quotient_of_minimal_step (hL : Leib E Θ) {U' U : Submodule k V} {N : ℕ} (hs' : IsStableSubmodule₈ Θ U') (hs : IsStableSubmodule₈ Θ U) (hle : U' ≤ U)
    (hne : ¬ U ≤ U') (hb : Bdd U' U N) (hmin : ∀ W, IsStableSubmodule₈ Θ W → U' ≤ W → W ≤ U → W ≤ U' ∨ U ≤ W) :
    ∃ (S : Sm E) (π : V →ₗ[k] (Fin S.t → k)), U.map π = ⊤ ∧ (∀ a ∈ U, π (Θ a) = nb E S.B (π a)) ∧
      ∀ a ∈ U, π a = 0 ↔ a ∈ U' := by
  obtain ⟨t, v, hv, hi, hsp, -⟩ := exists_basis_modulo_of_bdd hb
  let φ : (Fin t → k) →ₗ[k] V ⧸ U' := U'.mkQ.comp (Fintype.linearCombination k v)
  obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective (by
    rw [LinearMap.ker_eq_bot']
    intro a ha
    exact hi a ((Submodule.Quotient.mk_eq_zero U').mp ha))
  let π : V →ₗ[k] (Fin t → k) := ψ.comp U'.mkQ
  have hπ : ∀ (w : V) (a : Fin t → k), w - ∑ i, a i • v i ∈ U' → π w = a := by
    intro w a h
    have h1 : U'.mkQ w = φ a := (Submodule.Quotient.eq U').mpr h
    change ψ (U'.mkQ w) = a
    rw [h1]; exact LinearMap.congr_fun hψ a
  choose Bt hB using fun j => hsp (Θ (v j)) (hs _ (hv j))
  let B : Matrix (Fin t) (Fin t) k := fun i j => Bt j i
  have hsur : U.map π = ⊤ := by
    rw [eq_top_iff]
    intro a _
    exact ⟨∑ i, a i • v i, U.sum_mem fun i _ => U.smul_mem _ (hv i), hπ _ _ (by simp)⟩
  have heq : ∀ a ∈ U, π (Θ a) = nb E B (π a) := by
    intro w hw
    obtain ⟨a, ha⟩ := hsp w hw
    rw [hπ w a ha]
    apply hπ
    have h4 : Θ w = Θ (∑ i, a i • v i) + Θ (w - ∑ i, a i • v i) := by rw [← hL.1]; congr 1; abel
    have h5 := U'.add_mem (hs' _ ha) (U'.sum_mem (t := Finset.univ) fun j _ => U'.smul_mem (a j) (hB j))
    convert h5 using 1
    rw [h4, leib_map_sum hL]
    simp only [hL.2, nb, Matrix.mulVec, dotProduct, B, add_smul, Finset.sum_add_distrib, smul_sub,
      Finset.sum_sub_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm (f := fun i j => (Bt j i * a j) • v i)]
    simp only [mul_comm]
    abel
  have hker : ∀ a ∈ U, π a = 0 ↔ a ∈ U' := by
    intro w hw
    refine ⟨fun h => ?_, fun h => hπ w 0 (by simpa using h)⟩
    obtain ⟨a, ha⟩ := hsp w hw
    rw [hπ w a ha] at h
    simpa [h] using ha
  have hpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      exact absurd (fun w hw => (hker w hw).mp (Subsingleton.elim _ _)) hne
    · exact h
  refine ⟨⟨t, B, hpos, fun A hA => ?_⟩, π, hsur, heq, hker⟩
  rcases hmin (U ⊓ A.comap π) (fun w hw => ⟨hs w hw.1, by
    change π (Θ w) ∈ A
    rw [heq w hw.1]; exact hA _ hw.2⟩) (fun w hw => ⟨hle hw, by
    change π w ∈ A
    rw [(hker w (hle hw)).mpr hw]; exact A.zero_mem⟩) inf_le_left with h | h
  · left
    rw [eq_bot_iff]
    intro a ha
    have : a ∈ U.map π := by rw [hsur]; trivial
    obtain ⟨w, hw, rfl⟩ := this
    exact (hker w hw).mpr (h ⟨hw, ha⟩)
  · right
    rw [eq_top_iff, ← hsur]
    rintro _ ⟨w, hw, rfl⟩
    exact (h hw).2

theorem eq_cl_of_isSubquotientOf (hL : Leib E Θ) {U' U : Submodule k V} (hs' : IsStableSubmodule₈ Θ U') (hle : U' ≤ U)
    (hmin : ∀ W, IsStableSubmodule₈ Θ W → U' ≤ W → W ≤ U → W ≤ U' ∨ U ≤ W) (S : Sm E) (π : V →ₗ[k] (Fin S.t → k))
    (h1 : U.map π = ⊤) (h2 : ∀ a ∈ U, π (Θ a) = nb E S.B (π a)) (h3 : ∀ a ∈ U, π a = 0 ↔ a ∈ U') {y : SimpleObjectsUpToShift E}
    (h : IsSubquotientOf E Θ y U' U) : y = S.cl := by
  obtain ⟨S', A, π', rfl, hAU, hAs, hAt, hπ, hπ0⟩ := h
  have hn : ¬ A ≤ U' := fun hh => not_isSubquotientOf_of_le hh ⟨S', A, π', rfl, le_rfl, hAs, hAt, hπ, hπ0⟩
  have hU : U ≤ A ⊔ U' := by
    refine (hmin (A ⊔ U') ?_ le_sup_right (sup_le hAU hle)).resolve_left fun hh => hn (le_sup_left.trans hh)
    intro w hw
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
    rw [hL.1]; exact Submodule.add_mem_sup (hAs a ha) (hs' b hb)
  have hsur : ∀ x, ∃ a ∈ A, π a = x := by
    intro x
    have : x ∈ U.map π := by rw [h1]; trivial
    obtain ⟨w, hw, rfl⟩ := this
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hU hw)
    exact ⟨a, ha, by rw [map_add, (h3 b (hle hb)).mpr hb, add_zero]⟩
  obtain ⟨σ, hσ⟩ := (π.comp A.subtype).exists_rightInverse_of_surjective (by
    rw [LinearMap.range_eq_top]
    intro x
    obtain ⟨a, ha, rfl⟩ := hsur x
    exact ⟨⟨a, ha⟩, rfl⟩)
  let L := π'.comp (A.subtype.comp σ)
  have hLπ : ∀ a ∈ A, L (π a) = π' a := by
    intro a ha
    have h4 : π (σ (π a)) = π a := LinearMap.congr_fun hσ (π a)
    have h5 := A.sub_mem (σ (π a)).2 ha
    have := hπ0 _ h5 ((h3 _ (hAU h5)).mp (by rw [map_sub, h4, sub_self]))
    rwa [map_sub, sub_eq_zero] at this
  have hLn : ∀ x, L (nb E S.B x) = nb E S'.B (L x) := by
    intro x
    obtain ⟨a, ha, rfl⟩ := hsur x
    rw [← h2 a (hAU ha), hLπ _ (hAs a ha), hLπ a ha, hπ a ha]
  have hLs : Function.Surjective L := by
    intro x
    have : x ∈ A.map π' := by rw [hAt]; trivial
    obtain ⟨a, ha, rfl⟩ := this
    exact ⟨π a, hLπ a ha⟩
  have h0 : nb E S'.B 0 = 0 := by
    have h7 : Θ 0 = 0 := by simpa using hL.1 0 0
    simpa [h7] using (hπ 0 A.zero_mem).symm
  rcases S.simple (LinearMap.ker L) (fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hLn, hx, h0]) with h6 | h6
  · exact (Quot.sound ⟨0, LinearEquiv.ofBijective L ⟨LinearMap.ker_eq_bot.mp h6, hLs⟩, fun v => by
      rw [Int.cast_zero, zero_smul, add_zero]; exact hLn v⟩ : S.cl = S'.cl).symm
  · obtain ⟨x, hx⟩ := hLs (Pi.single ⟨0, S'.pos⟩ 1)
    have : x ∈ LinearMap.ker L := by rw [h6]; trivial
    rw [LinearMap.mem_ker.mp this] at hx
    simpa using congrFun hx ⟨0, S'.pos⟩

theorem exists_stable_step_unique_subquotient (hL : Leib E Θ) {U' U : Submodule k V} {N : ℕ} (hs' : IsStableSubmodule₈ Θ U') (hs : IsStableSubmodule₈ Θ U) (hle : U' ≤ U)
    (hb : Bdd U' U N) (hne : ¬ U ≤ U') : ∃ U'', IsStableSubmodule₈ Θ U'' ∧ U' ≤ U'' ∧ ¬ U'' ≤ U' ∧ U'' ≤ U ∧ ∃ y0 : SimpleObjectsUpToShift E,
      ∀ y, IsSubquotientOf E Θ y U' U'' ↔ y = y0 := by
  obtain ⟨U'', a1, a2, a3, a4, a5⟩ := exists_minimal_stable_step N U hs hle hne hb
  obtain ⟨S, π, b1, b2, b3⟩ := exists_simple_quotient_of_minimal_step hL hs' a1 a2 a3 (bdd_of_le_of_bdd a4 hb) a5
  refine ⟨U'', a1, a2, a3, a4, S.cl, fun y => ⟨eq_cl_of_isSubquotientOf hL hs' a2 a5 S π b1 b2 b3, ?_⟩⟩
  rintro rfl
  exact ⟨S, U'', π, rfl, le_rfl, a1, b1, b2, fun a ha ha' => (b3 a ha).mpr ha'⟩

theorem exists_finset_isSubquotientOf_card_le (hL : Leib E Θ) {U : Submodule k V} (hs : IsStableSubmodule₈ Θ U) : ∀ (N : ℕ) (U' : Submodule k V), IsStableSubmodule₈ Θ U' →
    U' ≤ U → Bdd U' U N → ∃ Y : Finset (SimpleObjectsUpToShift E), Y.card ≤ N ∧ ∀ y, IsSubquotientOf E Θ y U' U ↔ y ∈ Y := by
  classical
  intro N
  induction N with
  | zero => intro U' _ _ hb; exact ⟨∅, le_rfl, fun y => by simpa using not_isSubquotientOf_of_le (le_of_bdd_zero hb)⟩
  | succ N ih =>
    intro U' hs' hle hb
    by_cases hne : U ≤ U'
    · exact ⟨∅, Nat.zero_le _, fun y => by simpa using not_isSubquotientOf_of_le hne⟩
    obtain ⟨U'', a1, a2, a3, a4, y0, hy⟩ := exists_stable_step_unique_subquotient hL hs' hs hle hb hne
    obtain ⟨Y, hY, hY'⟩ := ih U'' a1 a4 (bdd_of_bdd_succ_of_lt a2 a3 a4 hb)
    refine ⟨insert y0 Y, (Finset.card_insert_le _ _).trans (by omega), fun y => ?_⟩
    rw [Finset.mem_insert, ← hy, ← hY']
    exact ⟨isSubquotientOf_or_of_stable a1, fun h => h.elim (isSubquotientOf_mono le_rfl a4) (isSubquotientOf_mono a2 le_rfl)⟩

theorem subquotientProperties_of_count : SubquotientProperties := by
  intro k _ _ E V _ _ Θ _ hL
  refine ⟨fun y U'' U' U => isSubquotientOf_or_of_stable, fun U' U N hs' hs hle hb => ⟨fun hne => ?_, exists_finset_isSubquotientOf_card_le hL hs N U' hs' hle hb,
    fun y => exists_rank_le_of_isSubquotientOf hb⟩⟩
  obtain ⟨U'', -, -, -, a4, y0, hy⟩ := exists_stable_step_unique_subquotient hL hs' hs hle hb hne
  exact ⟨y0, isSubquotientOf_mono le_rfl a4 ((hy y0).mpr rfl)⟩

end
end AbsoluteGrothendieck.HolonomyTower.IsSubquotientOf
