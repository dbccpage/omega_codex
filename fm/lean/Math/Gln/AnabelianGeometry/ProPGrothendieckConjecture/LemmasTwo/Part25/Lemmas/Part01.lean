import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part07

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.S
open Module Function ProPGrothendieck.AbsoluteGenusZero.N LinearMap
variable {p : ℕ} [Fact p.Prime] {G E V V₁ X : Type} [Group G] [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup V] [Module ℚ_[p] V] [AddCommGroup V₁] [Module ℚ_[p] V₁] [AddCommGroup X] [Module ℚ_[p] X]
set_option maxHeartbeats 1000000 in
theorem exists_ne_zero_map_comp_proj_mem [FiniteDimensional ℚ_[p] X] [FiniteDimensional ℚ_[p] V₁] (t3 : T3) {C : Cy p G E} {g : G → End ℚ_[p] V} {L d δ m N} (so : C.DeterminantHypotheses g L {d, δ} d m N) (j0 : ∃ j ∈ L, j ≠ 0 ∧ j ∘ₗ g δ = C.t δ ∘ₗ j)
    (top : ∀ W : Submodule ℚ_[p] V, (∀ σ ∈ C.H, ∀ x ∈ W, g σ x ∈ W) → (∀ j ∈ C.EquivariantMaps₂ g, (∀ x ∈ W, j x = 0) → j = 0) → W = ⊤) (ρ : G → End ℚ_[p] X) {J D : Set G} (jH : J ⊆ C.H) (dH : D ⊆ C.H) (nz : ∀ y, (∀ σ ∈ J, C.t σ y = y) → y = 0)
    {U : Submodule ℚ_[p] X} (m9 : ∀ σ ∈ J, ∀ σ' ∈ J, ∀ v, (ρ σ - 1) ((ρ σ' - 1) v) ∈ U) (L' : Submodule (RationalSubfieldOfPadics p) (U →ₗ[ℚ_[p]] E)) (b1 : IndependenceExtendsToPadics L') (b2 : ∀ j ∈ L', ∀ i, C.q i ∘ₗ j ∈ L')
    (b3 : ∀ γ ∈ C.H, Injective (ρ γ) ∧ (∀ σ ∈ J, ∃ σ' ∈ J, ρ γ * ρ σ = ρ σ' * ρ γ) ∧ ∃ f : End ℚ_[p] U, (∀ v, (f v).1 = ρ γ v) ∧ ∀ j ∈ L', j ∘ₗ f = C.t γ ∘ₗ j) {r : ℕ} (Ψ : Submodule ℚ_[p] (V × V₁ →ₗ[ℚ_[p]] Fin r → X)) (g₁ : G → End ℚ_[p] V₁) (g1 : g₁ 1 = 1)
    (n0 : ∃ ψ ∈ Ψ, ψ ∘ₗ inl _ _ _ ≠ 0) (hΨ : ∀ ψ ∈ Ψ, ψ ∘ₗ (g d).prodMap (g₁ d) ∈ Ψ ∧ ∀ i, (∀ γ ∈ C.H, ∀ v, ψ (g γ v, 0) i = ρ γ (ψ (v, 0) i)) ∧ (∀ γ ∈ D, ∀ v, ψ (0, g₁ γ v) i = ρ γ (ψ (0, v) i)) ∧
      ∀ v h, (∀ j ∈ L', j ⟨ψ (v, 0) i, h⟩ = 0) → ψ (v, 0) i = 0) (B : G → Fin r → Fin r → End ℚ_[p] X) (hB : ∀ γ ∈ insert 1 ({d, δ} : Set G), (∀ i k, (∀ σ ∈ J, ∃ σ' ∈ J, B γ i k * ρ σ = ρ σ' * B γ i k) ∧
      ∀ j ∈ L', ∃ j' ∈ L', ∀ v v' : U, v'.1 = B γ i k v → j' v = C.t γ⁻¹ (j v')) ∧ (∀ ψ ∈ Ψ, ∀ v i, ψ ((g γ).prodMap (g₁ γ) v) i = ∑ k, B γ i k (ψ v k)) ∧ ∀ y k, (fun i => B γ i k y) ∈ ⨆ ψ ∈ Ψ, range ψ)
    (nh : NoPairEquivariantMap {a | ∃ γ, (γ = δ ∨ γ ∈ D) ∧ a = (C.t γ, g₁ γ)} (g₁ d)) : ∃ ψ₀ ∈ Ψ, ∃ ψ : V →ₗ[ℚ_[p]] Fin r → U, U.subtype.compLeft _ ∘ₗ ψ = ψ₀ ∘ₗ inl _ _ _ ∧ ψ ≠ 0 ∧ ∀ j ∈ L', ∀ i, j ∘ₗ proj i ∘ₗ ψ ∈ L := by
  classical
  have := so.ac.1
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Submodule.span ℚ_[p] {x | ∃ σ ∈ J, ∃ σ' ∈ J, ∃ v, x = (ρ σ - 1) ((ρ σ' - 1) v)} := ⟨_, rfl⟩
  have le : Y ≤ U := hY ▸ Submodule.span_le.2 (by rintro _ ⟨σ, a, σ', b, v, rfl⟩; exact m9 σ a σ' b v)
  have my : ∀ σ ∈ J, ∀ σ' ∈ J, ∀ v, (ρ σ - 1) ((ρ σ' - 1) v) ∈ Y := fun σ a σ' b v => hY ▸ Submodule.subset_span ⟨σ, a, σ', b, v, rfl⟩
  have st : ∀ A : End ℚ_[p] X, (∀ σ ∈ J, ∃ σ' ∈ J, A * ρ σ = ρ σ' * A) → ∀ x ∈ Y, A x ∈ Y := fun A h => hY.le.trans (Submodule.span_le (p := Y.comap A) |>.2 (by
    rintro _ ⟨σ, a, σ', b, v, rfl⟩
    obtain ⟨s, c, e⟩ := h σ a
    obtain ⟨s', c', e'⟩ := h σ' b
    simpa [show ∀ x, A (ρ σ x) = ρ s (A x) from LinearMap.congr_fun e, show ∀ x, A (ρ σ' x) = ρ s' (A x) from LinearMap.congr_fun e'] using my s c s' c' (A v)))
  have z2 : ∀ {M : Type} [AddCommGroup M] [Module ℚ_[p] M] (f : G → End ℚ_[p] M) (j : M →ₗ[ℚ_[p]] E), j ∈ C.EquivariantMaps₂ f → (∀ σ ∈ J, ∀ σ' ∈ J, ∀ v, j ((f σ - 1) ((f σ' - 1) v)) = 0) → j = 0 := fun f j a b =>
    have e : ∀ σ ∈ J, ∀ v, j ((f σ - 1) v) = C.t σ (j v) - j v := fun σ o v => (j.map_sub _ _).trans (congrArg (· - j v) (LinearMap.congr_fun (a σ (jH o)) v))
    LinearMap.ext fun v => nz _ fun σ' o => sub_eq_zero.1 ((e σ' o v).symm.trans (nz _ fun σ q => sub_eq_zero.1 ((e σ q _).symm.trans (b σ q σ' o v))))
  choose! b3 b4 f f1 f2 using b3
  let ι := Submodule.inclusion le
  let R : (U →ₗ[ℚ_[p]] E) →ₗ[ℚ_[p]] Y →ₗ[ℚ_[p]] E := lcomp _ _ ι
  have eq : ∀ j ∈ Submodule.span ℚ_[p] (L' : Set (U →ₗ[ℚ_[p]] E)), j ∈ C.EquivariantMaps₂ f := fun j o σ q => Submodule.span_induction (f2 σ q) (by simp) (fun a b _ _ s t => by rw [add_comp, comp_add, s, t]) (fun c a _ s => by rw [smul_comp, comp_smul, s]) o
  have := Module.Free.of_divisionRing (RationalSubfieldOfPadics p) L'
  have : FiniteDimensional (RationalSubfieldOfPadics p) L' := rank_lt_aleph0_iff.1 ((rank_le (n := 2 * finrank ℚ_[p] U) fun s o => C.rb U f s.card (fun i => (s.equivFin.symm i).1.1) (fun σ q => have i : Injective (f σ) := fun a b e => Subtype.ext (b3 σ q (by rw [← f1 σ q, ← f1 σ q, e]))
    ⟨⟨i, injective_iff_surjective.1 i⟩, fun i => f2 σ q _ (s.equivFin.symm i).1.2⟩) (b1 _ _ (fun i => (s.equivFin.symm i).1.2) ((o.map' L'.subtype L'.ker_subtype).comp _ s.equivFin.symm.injective))).trans_lt Cardinal.natCast_lt_aleph0)
  have mv : ∀ ψ ∈ Ψ, ∀ v i, ψ (v, 0) i ∈ Y := fun ψ o v i => have e := ((hΨ ψ o).2 i).1
    (top (Y.comap (proj i ∘ₗ ψ ∘ₗ inl _ _ _)) (fun σ q x n => show ψ (g σ x, 0) i ∈ Y from e σ q x ▸ st _ (b4 σ q) _ n) fun j a b => z2 g j a fun σ q σ' q' v => b _ (by
      have k : ∀ σ ∈ J, ∀ v, (proj i ∘ₗ ψ ∘ₗ inl ℚ_[p] V V₁ :) ((g σ - 1) v) = (ρ σ - 1) ((proj i ∘ₗ ψ ∘ₗ inl ℚ_[p] V V₁ :) v) := fun σ q v => (map_sub _ _ _).trans (congrArg (· - _) (e σ (jH q) v))
      rw [Submodule.mem_comap, k σ q, k σ' q']; exact my σ q σ' q' _)).ge trivial
  let up : (Fin r → Y) →ₗ[ℚ_[p]] Fin r → X := Y.subtype.compLeft _
  have ui : Injective up := fun y y' o => funext fun i => Subtype.ext (congrFun o i)
  let u₁ : (V × V₁ →ₗ[ℚ_[p]] Fin r → X) →ₗ[ℚ_[p]] V →ₗ[ℚ_[p]] Fin r → X := lcomp _ _ (inl ℚ_[p] V V₁)
  let u₂ : (V →ₗ[ℚ_[p]] Fin r → Y) →ₗ[ℚ_[p]] V →ₗ[ℚ_[p]] Fin r → X := llcomp _ _ _ _ up
  let Ψ' := (Ψ.map u₁).comap u₂
  have lift : ∀ ψ ∈ Ψ, ∃ ψ' ∈ Ψ', ∀ v i, (ψ' v i).1 = ψ (v, 0) i := fun ψ o => ⟨.pi fun i => (proj i ∘ₗ ψ ∘ₗ inl _ _ _).codRestrict Y fun v => mv ψ o v i, ⟨ψ, o, rfl⟩, fun _ _ => rfl⟩
  have dn : ∀ ψ' ∈ Ψ', ∃ ψ ∈ Ψ, ∀ v i, (ψ' v i).1 = ψ (v, 0) i := fun ψ' ⟨ψ, o, e⟩ => ⟨ψ, o, fun v i => (congrFun (LinearMap.congr_fun e v) i).symm⟩
  let b := finBasis ℚ_[p] Ψ
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin (finrank ℚ_[p] Ψ) → V₁) →ₗ[ℚ_[p]] Fin r → X, ∀ v i, Φ v i = ∑ a, (b a).1 (0, v a) i := ⟨∑ a, (b a).1 ∘ₗ inr _ _ _ ∘ₗ proj a, fun v i => by simp⟩
  have pB : ∀ γ ∈ insert 1 ({d, δ} : Set G), ∀ v i, Φ (g₁ γ ∘ v) i = ∑ k, B γ i k (Φ v k) := fun γ o v i => by
    simp only [hΦ, map_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => by simpa using (hB γ o).2.1 _ (b a).2 (0, v a) i
  have : ∀ γ i k, ∃ A : End ℚ_[p] Y, γ ∈ insert 1 ({d, δ} : Set G) → ∀ y, (A y).1 = B γ i k y := fun γ i k => (em _).elim (fun o => ⟨(B γ i k).restrict (st _ ((hB γ o).1 i k).1), fun _ _ => rfl⟩) fun o => ⟨0, (absurd · o)⟩
  choose B' hB' using this
  have sB : ∀ γ ∈ insert 1 ({d, δ} : Set G), ∀ (w : Fin r → Y) v, Φ v = up w → Φ (g₁ γ ∘ v) = up fun i => ∑ k, B' γ i k (w k) := fun γ o w v e => funext fun i => by
    rw [pB γ o, e]; exact ((AddSubmonoidClass.coe_finsetSum _ _).trans (Finset.sum_congr rfl fun k _ => hB' γ i k o _)).symm
  obtain ⟨ψ, p1, p0, p2⟩ := t3 p G E V C g L _ d m N so δ rfl j0 Y r (L'.map (R.restrictScalars _)) Ψ' ((range Φ).comap up) B' (fun n x a o => by
      choose x' a e using a
      obtain rfl : R ∘ x' = x := funext e
      exact (b1 n x' a (.of_comp (R.restrictScalars _) o)).map (Submodule.disjoint_def.2 fun j s t => z2 f j (eq j (Submodule.span_mono (Set.range_subset_iff.2 a) s)) fun σ q σ' q' v =>
        (congrArg j (Subtype.ext (by simp [ι, f1 σ (jH q), f1 σ' (jH q')]))).trans (LinearMap.congr_fun t ⟨_, my σ q σ' q' v⟩))) inferInstance (by rintro _ ⟨j, o, rfl⟩ i; exact ⟨_, b2 j o i, rfl⟩) (fun o => by
      obtain ⟨ψ, a, n⟩ := n0
      obtain ⟨ψ', c, e⟩ := lift ψ a
      exact n (LinearMap.ext fun v => funext fun i => (e v i).symm.trans (by rw [show ψ' = 0 from o.le c]; rfl))) (fun ψ' o => by
      obtain ⟨ψ, a, e⟩ := dn ψ' o
      refine ⟨⟨_, (hΨ ψ a).1, LinearMap.ext fun v => funext fun i => (congrArg (fun x => ψ (g d v, x) i) (g₁ d).map_zero).trans (e (g d v) i).symm⟩, fun i => ⟨fun v u => Subtype.ext ((e v i).trans (((hΨ ψ a).2 i).2.2 v (le (mv ψ a v i)) fun j q =>
        (congrArg j (Subtype.ext (e v i).symm)).trans (u _ ⟨j, q, rfl⟩))), ?_⟩⟩
      rintro _ ⟨j, q, rfl⟩ γ u
      exact LinearMap.ext fun v => (congrArg j (Subtype.ext ((e _ i).trans ((((hΨ ψ a).2 i).1 γ u v).trans ((congrArg _ (e v i).symm).trans (f1 γ u (ι _)).symm))))).trans (LinearMap.congr_fun (f2 γ u j q) _)) (fun γ o => ⟨by
      rintro i k _ ⟨j, q, rfl⟩
      obtain ⟨j', q', e⟩ := ((hB γ o).1 i k).2 j q
      exact ⟨j', q', LinearMap.ext fun y => e _ _ (hB' γ i k o y)⟩, fun ψ' q v i => by
      obtain ⟨ψ, a, e⟩ := dn ψ' q
      refine Subtype.ext ((e _ i).trans ?_)
      simpa [hB' γ _ _ o, e] using (hB γ o).2.1 ψ a (v, 0) i, fun w ⟨v, e⟩ => ⟨_, sB γ o w v e⟩, fun y k => by
      have : ⨆ ψ ∈ Ψ, range ψ ≤ (⨆ ψ ∈ Ψ', range ψ).map up ⊔ range Φ := iSup₂_le fun ψ a => by
        rintro _ ⟨⟨v, v₁⟩, rfl⟩
        obtain ⟨ψ', c, e⟩ := lift ψ a
        rw [← Prod.fst_add_snd (v, v₁), map_add]
        refine Submodule.add_mem_sup ⟨ψ' v, Submodule.mem_iSup_of_mem ψ' (Submodule.mem_iSup_of_mem c ⟨v, rfl⟩), funext (e v)⟩ ⟨fun n => b.repr ⟨ψ, a⟩ n • v₁, funext fun i => ?_⟩
        rw [hΦ]
        simpa [← Prod.smul_zero_mk, -Prod.smul_mk, -Basis.sum_repr] using congrArg (fun x : Ψ => x.1 (0, v₁) i) (b.sum_repr ⟨ψ, a⟩)
      obtain ⟨_, ⟨x, a, rfl⟩, w, c, e⟩ := Submodule.mem_sup.1 (this ((hB γ o).2.2 y k))
      exact Submodule.mem_sup.2 ⟨x, a, _ - x, show up _ ∈ range Φ by rwa [map_sub, show up _ = _ from (funext fun i => hB' γ i k o y).trans e.symm, add_sub_cancel_left], add_sub_cancel _ _⟩⟩)
    (fun w ⟨v, e⟩ => congrFun (ui ((sB 1 (.inl rfl) w v e).symm.trans (by rw [g1]; exact e)))) fun j hj w ⟨v, e⟩ => by
      obtain ⟨q, hq⟩ := up.exists_leftInverse_of_injective (ker_eq_bot.2 ui)
      have k : ∀ v w, up w = Φ v → ((∑ i, (j i).1 ∘ₗ proj i) ∘ₗ q ∘ₗ Φ :) v = ∑ i, (j i).1 (w i) := fun v w e => by simp [← e, show q (up w) = w from LinearMap.congr_fun hq w]
      refine (k v w e.symm).symm.trans (nh _ ((range up).comap Φ) _ (fun v ⟨w, e⟩ => ⟨⟨_, (sB d (by simp) w v e.symm).symm⟩, ?_⟩) v ⟨w, e.symm⟩)
      rintro _ ⟨γ, rfl | o, rfl⟩
      · have := (sB γ (by simp) w v e.symm).symm
        exact ⟨⟨_, this⟩, by rw [k _ _ this, k _ _ e]; exact hj w ⟨v, e.symm⟩⟩
      have : up (fun i => (ρ γ).restrict (st _ (b4 γ (dH o))) (w i)) = Φ (g₁ γ ∘ v) := funext fun i => (congrArg (ρ γ) (congrFun e i)).trans (by
        rw [hΦ, hΦ, map_sum]; exact Finset.sum_congr rfl fun a _ => (((hΨ _ (b a).2).2 i).2.1 γ o _).symm)
      refine ⟨⟨_, this⟩, ?_⟩
      rw [k _ _ this, k _ _ e, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨y, a, c⟩ := (Submodule.map_span R _).ge (j i).2
      rw [← c]
      exact (congrArg y (Subtype.ext (f1 γ (dH o) (ι _)).symm)).trans (LinearMap.congr_fun (eq y a γ (dH o)) _)
  obtain ⟨ψ₀, a, e⟩ := dn ψ p1
  exact ⟨ψ₀, a, ι.compLeft _ ∘ₗ ψ, LinearMap.ext fun v => funext (e v), fun o => p0 (LinearMap.ext fun v => funext fun i => Subtype.ext (congrArg Subtype.val (congrFun (LinearMap.congr_fun o v) i) :)), fun j q i => p2 _ ⟨j, q, rfl⟩ i⟩
end ProPGrothendieck.MotivicMarkedExtensions.S
