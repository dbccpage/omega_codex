import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DegreeBounds.NewtonSuccessiveApproximation
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DegreeBounds.CompletedRing
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.AdicCompletion.FrobeniusLift
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DiscMatrix.Completions

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.T
open M (chartSubring_le chG_le transition_mem_chartRing chartRing_mono₂ baseRing_le_chartRing_of_gen)
variable {A κ v Λ : Type} [CommRing A] [CommRing Λ] [Fintype κ] {n g : ℕ} {X : Dat A n g κ} {γ : v → A} {O : Set A}
variable {q : ℕ} [Fact q.Prime] {Y : Amb q n g κ} {π : A →+* Y.A} {ρ : X.L →+* Λ} {e : Λ ≃+* Y.X.L}

theorem CompletionMapConditions.nπ (h : CompletionMapConditions X γ O Y π) (x) : ‖π x‖ ≤ 1 :=
  chG_le (B := X.B Set.univ) (ph := X.ph) (s := Set.univ) (S := (ub h.ok.odd.2.1).comap π)
    (fun _ hy => (h.ok.sat.2 Set.univ ⟨h.fx.rules.coc.1.some, trivial⟩).1.2.1 _ (h.πB hy)) (fun i _ k => (h.ph i k ▸ norm_phi_le_one h.ok i k :))
    (by rw [← (h.fx.gen.1 _).2, h.fx.gen.2]; trivial)

theorem ext_alg (h : CompletionMapConditions X γ O Y π) (i : κ) (F0 : X.B {i} →+* Y.A) (c0 : ∀ x, ‖F0 x‖ ≤ 1 ∧ ‖F0 x - π x ^ q‖ ≤ qi q) :
    ∃ f : A →+* Y.A, (∀ x, ‖f x‖ ≤ 1) ∧ (∀ x : X.B {i}, f x = F0 x) ∧ (∀ k, f (X.ph i k) = 0) ∧ ∀ a b, ‖f (X.u a b) - π (X.u a b) ^ q‖ ≤ qi q := by
  have o := h.ok.odd.2.1
  have hG := h.fx.gen
  have hR := h.fx.rules
  have mu := fun j => transition_mem_chartRing hG (Set.mem_singleton i) j
  have le := chartRing_mono₂ hG (Set.subset_univ {i})
  obtain ⟨F1, hF1⟩ := M.loc_ext (M := ub o) le (F0.codRestrict _ fun x => (c0 x).1) fun T h2 h3 => by
    rw [(hG.1 _).1]
    refine chartSubring_le ((baseRing_le_chartRing_of_gen hG _).trans h2) fun j _ k => ?_
    rw [← hR.coc.2.2 j i k]
    refine mul_mem (h3 ⟨_, mu j⟩ ⟨_, transition_mem_chartRing hG (Set.mem_univ j) i⟩ ?_ (M.uu hR j i)) (h2 (mu k))
    obtain ⟨w, hw, h4⟩ := M.unit_near o.le (h.nπ (X.u j i ^ q)) (by rw [← map_pow, ← map_mul, ← mul_pow, M.uu hR, one_pow, map_one])
      ((c0 ⟨_, mu j⟩).2.trans_lt qi1)
    exact isUnit_iff_exists_inv'.2 ⟨⟨w, hw⟩, Subtype.ext h4⟩
  obtain ⟨F2, h2, h3⟩ := M.poly_ext hG hR i (fun N hN (x : ub o) hx => Subtype.ext (M.eq_zero_of_natCast_mul_eq_zero q hN (by
    rw [← nsmul_eq_mul]; exact congrArg Subtype.val hx))) F1
  have h4 : ∀ x : X.B {i}, (ub o).subtype.comp F2 x = F0 x := fun x => congrArg Subtype.val ((h2 ⟨x, le x.2⟩).trans (hF1 x))
  have h5 : ∀ x, ‖(ub o).subtype.comp F2 x‖ ≤ 1 := fun x => (F2 x).2
  refine ⟨(ub o).subtype.comp F2, h5, h4, fun k => congrArg Subtype.val (h3 k), fun j k => ?_⟩
  generalize (ub o).subtype.comp F2 = f at h4 h5
  have h6 : ∀ j, X.u i j ∈ frS f π o h.ok.odd.1 := fun j => ⟨h5 _, h.nπ _, h4 ⟨_, mu j⟩ ▸ (c0 ⟨_, mu j⟩).2⟩
  rw [← hR.coc.2.2 j i k]
  refine ((frS f π o h.ok.odd.1).mul_mem ⟨h5 _, h.nπ _, ?_⟩ (h6 k)).2.2
  have h7 : f (X.u i j) * f (X.u j i) = 1 := by rw [← map_mul, M.uu hR, map_one]
  have h8 : π (X.u i j) ^ q * π (X.u j i) ^ q = 1 := by rw [← mul_pow, ← map_mul, M.uu hR, map_one, one_pow]
  rw [norm_sub_rev]
  convert norm_mul_le_of_right_le_one (h6 j).2.2 (nml (h5 (X.u j i)) (h.nπ (X.u j i ^ q))) using 2
  rw [map_pow]
  linear_combination f (X.u j i) * h8 - π (X.u j i) ^ q * h7

theorem ext_fr (h : CompletionMapConditions X γ O Y π) (hY : Y.Hat X 1 ρ π e) (σ : Λ →+* Y.A) (hs : ∀ x, σ x ∈ Y.X.L ∧ ‖σ x - e x ^ q‖ ≤ qi q)
    (F0 : ∀ i, X.B {i} →+* Y.A) (c0 : ∀ i x, F0 i x ∈ Y.X.B {i} ∧ ‖F0 i x - π x ^ q‖ ≤ qi q) (c1 : ∀ i (x : X.L) k, F0 i ⟨x, k⟩ = σ (ρ x)) :
    ∃ F : κ → Amb.Hm Y Y, Amb.Fr F ∧ ∀ i (x : X.B {i}), F i (π x) = F0 i x := by
  have ok := h.ok
  have o := ok.odd.2.1
  have hL : ∀ {P : Y.A → Prop}, (∀ x, P (e x)) → ∀ x ∈ Y.X.L, P x := fun {P} h x hx => by
    simpa using h (e.symm ⟨x, hx⟩)
  have key : ∀ i, ∃ F : Amb.Hm Y Y, (∀ x, ‖F x‖ ≤ ‖x‖) ∧ (∀ x, F (e x) = σ x) ∧ (∀ k, F (Y.X.ph i k) = 0) ∧
      (∀ x ∈ Y.X.G {i}, F x ∈ Y.X.B {i}) ∧ (∀ x ∈ Y.X.B Set.univ, ‖F x - x ^ q‖ ≤ qi q) ∧ ∀ x : X.B {i}, F (π x) = F0 i x := by
    intro i
    obtain ⟨f, h1, h2, h4, h5⟩ := ext_alg h i (F0 i) fun x => ⟨(saturated_chartRing_singleton ok i).2.1 _ (c0 i x).1, (c0 i x).2⟩
    obtain ⟨F, h6, h7, h8⟩ := hY.univ n Y f σ h1 (fun x => ynL ok (hs x).1) (fun x => (h2 ⟨x, h.fx.datum_base_le_chartRing _ x.2⟩).trans (c1 i x _)) ⟨1, o.le, by simp⟩
    have h9 : ∀ x, F (π x) = f x := DFunLike.congr_fun h7
    have hc := M.cont F h6
    have h10 : ∀ k, F (Y.X.ph i k) = 0 := fun k => by rw [← h.ph, h9, h4]
    refine ⟨F, h6, h8, h10, fun x hx => ?_, fun x hx => ?_, fun x => (h9 x).trans (h2 x)⟩
    · have cl : IsClosed ((Y.X.B {i}).comap F : Set Y.A) := (saturated_chartRing_singleton ok i).1.preimage hc
      rw [(ok.gen _).2] at hx
      refine Subring.topologicalClosure_minimal _ (chG_le ((ok.gen _).1.le.trans (Subring.topologicalClosure_minimal _
        (chartSubring_le (hL fun y => ?_) ?_) cl)) ?_) cl hx
      · rw [Subring.mem_comap, h8]; exact baseRing_le_chartRing₂ ok _ (hs y).1
      · rintro _ rfl j
        rw [Subring.mem_comap, ← h.u, h9]
        exact h2 ⟨_, h.fx.uB (Set.mem_singleton _) j⟩ ▸ (c0 _ _).1
      · rintro _ rfl k
        rw [Subring.mem_comap, h10]; exact zero_mem _
    · rw [(ok.gen _).1] at hx
      refine (Subring.topologicalClosure_minimal _ (t := frS F (RingHom.id _) o ok.odd.1)
        (chartSubring_le (hL fun y => ⟨(h6 _).trans (ynL ok (e y).2), ynL ok (e y).2, ?_⟩) fun a _ b => ⟨(h6 _).trans (norm_chartCoordinate_le_one ok _ _), norm_chartCoordinate_le_one ok _ _, ?_⟩) ?_ hx).2.2
      · rw [h8]; exact (hs y).2
      · rw [← h.u, h9]; exact h5 a b
      · exact (isClosed_le hc.norm continuous_const).inter ((isClosed_le continuous_norm continuous_const).inter
          (isClosed_le (hc.sub (continuous_pow q)).norm continuous_const))
  choose F h1 h2 h3 h4 h5 h6 using key
  refine ⟨F, ⟨fun i => ⟨⟨h1 i, hL fun y => h2 i y ▸ (hs y).1⟩, fun x hx => chartRing_le_extendedChartRing ok _ (h4 i x hx), fun j => ⟨hL fun y => by rw [h2, h2], fun a b => ?_⟩⟩,
    fun i => ⟨h3 i, fun x hx => h4 i x (chartRing_le_extendedChartRing ok _ hx), fun x hx => (h5 i x hx).trans_lt qi1⟩⟩, h6⟩
  have hu := chartCoordinates_subset_chartRing ok _ ⟨a, Set.mem_univ a, b, rfl⟩
  simpa using (ultrametric_norm_sub_le₁₀ (h5 i _ hu) (h5 j _ hu)).trans_lt qi1

theorem dvd_iff (h : Y.Ok) (e : Λ ≃+* Y.X.L) (N : ℕ) (x : Λ) : (q : Λ) ^ N ∣ x ↔ ‖(e x : Y.A)‖ ≤ qi q ^ N := by
  constructor
  · rintro ⟨c, rfl⟩
    simpa using norm_prime_pow_mul_le (q := q) N (ynL h (e c).2)
  · intro a
    obtain ⟨y, b, c⟩ := exists_eq_prime_pow_mul_of_norm_le₃ N a
    exact ⟨e.symm ⟨y, mem_of_prime_pow_mul_mem_of_saturated h h.sat.1 N b (c ▸ (e x).2)⟩, e.injective (Subtype.ext (by simpa using c))⟩

theorem FilteredDatumConditions.top (fx : FilteredDatumConditions X γ O) (r : X.L) : r ∈ Subring.closure (X.L.subtype ⁻¹' O ∪ X.L.subtype ⁻¹' Set.range γ) := by
  have h : Subring.closure (O ∪ Set.range γ) ≤ (Subring.closure (X.L.subtype ⁻¹' O ∪ X.L.subtype ⁻¹' Set.range γ)).map X.L.subtype :=
    Subring.closure_le.2 fun y a => ⟨⟨y, fx.L.ge (Subring.subset_closure a)⟩, Subring.subset_closure a, rfl⟩
  obtain ⟨y, a, b⟩ := h (fx.L.le r.2)
  exact (Subtype.ext b : y = r) ▸ a

theorem exists_frobeniusLift_degree_le (fx : FilteredDatumConditions X γ O) (m : ℕ) : ∃ K, ∀ q [Fact q.Prime] (Y : Amb q n g κ) π (h : CompletionMapConditions X γ O Y π) (Λ : Type) [CommRing Λ] (ρ : X.L →+* Λ) e,
    Y.Hat X 1 ρ π e → (∀ (N : ℕ) x, ∃ x', (q : Λ) ^ N ∣ x - ρ x') → ∀ (σ : X.L →+* Y.A) D, (∀ x, σ x ∈ Y.X.L ∧ ‖σ x - π x ^ q‖ ≤ qi q) →
    (∀ N x, (q : Λ) ^ N ∣ ρ x → ‖σ x‖ ≤ qi q ^ N) → (∀ t, σ ⟨γ t, fx.γL t⟩ ∈ (h.lv m ∅).S D) →
    ∃ F : κ → Amb.Hm Y Y, Amb.Fr F ∧ ∀ i, (∀ x : X.L, F i (π x) = σ x) ∧ ∀ j, F i (Y.X.u i j) ∈ (h.lv m {i}).S (K * D) := by
  let s : ∀ i, κ → X.B {i} := fun i j => ⟨X.u i j, fx.uB (Set.mem_singleton _) j⟩
  let ε := fun i => MvPolynomial.eval₂Hom (Subring.inclusion (fx.datum_base_le_chartRing {i})) (s i)
  have hs : ∀ i, Function.Surjective (ε i) := fun i x => by
    obtain ⟨p, hp⟩ : x.1 ∈ ((X.B {i}).subtype.comp (ε i)).range := ((fx.gen.1 _).1.le.trans (chartSubring_le (S := ((X.B {i}).subtype.comp (ε i)).range)
      (fun y a => ⟨.C ⟨y, a⟩, by simp [ε]⟩) (by rintro _ rfl j; exact ⟨.X j, by simp [ε, s]⟩))) x.2
    exact ⟨p, Subtype.ext hp⟩
  choose K hK using fun i => newton_exists_root_of_bounded_degree (newton_ker_of_smooth _ (fx.smo.2 i _) (s i) (hs i)) fx.top m
  refine ⟨∑ i, K i, fun q _ Y π h Λ _ ρ e hY hd σ D h1 h2 h3 => ?_⟩
  have m1 := hY.map.1
  have o := h.ok.odd.2.1
  obtain ⟨σ', a1, a2⟩ := S.ext_ring ρ q hd qi0 qi1 σ h2
  have a3 : ∀ N x, ∃ x' : X.L, ‖σ' x - σ x'‖ ≤ qi q ^ N ∧ ‖π x' - e x‖ ≤ qi q ^ N := fun N x => by
    obtain ⟨x', k⟩ := hd N x
    refine ⟨x', ?_, by simpa [m1, norm_sub_rev] using (dvd_iff h.ok e N _).1 k⟩
    obtain ⟨c, k⟩ := k
    rw [← a1, ← map_sub, k, map_mul, map_pow, map_natCast]
    exact norm_prime_pow_mul_le N (a2 c)
  have e1 : ∀ i, MvPolynomial.eval₂Hom (π.comp X.L.subtype) (Y.X.u i) = (π.comp (X.B {i}).subtype).comp (ε i) := fun i =>
    MvPolynomial.ringHom_ext (by simp [ε]) (by simp [ε, s, h.u])
  choose x b1 b2 b3 using fun i => hK i q Y.A (h.lv m {i}) (Y.X.B {i}) σ (π.comp X.L.subtype) (Y.X.u i) D h.ok.odd.1 le_rfl (saturated_chartRing_singleton h.ok i).1
    (saturated_chartRing_singleton h.ok i).2.1 (fun r => ⟨baseRing_le_chartRing₂ h.ok _ (h1 r).1, ynL h.ok (h1 r).1, h.nπ _, (h1 r).2⟩)
    (by rintro ⟨_, _⟩ ⟨t, rfl⟩; exact CompletionMapConditions.sub (h3 t) (by simp) le_rfl) (fun r a => by
      obtain ⟨k, hk⟩ := h.O _ a m
      refine Lev.near (Lev.int k) ?_
      rw [← map_intCast σ, ← map_sub]
      exact h2 m _ ((dvd_iff h.ok e m _).2 (by rw [← m1]; simpa using hk)))
    (fun j => ⟨chartCoordinates_subset_chartRing h.ok _ ⟨i, rfl, j, rfl⟩, Lev.up (Lev.pow (D := 0) (CompletionMapConditions.chartCoordinate_mem_degreeFiltration (Set.mem_singleton _) j) q) (by simp)⟩)
    fun f a => by rw [e1, RingHom.comp_apply, show ε i f = 0 from a, map_zero]
  choose F0 c0 using fun i => M.lift_surj (ε i) (hs i) (MvPolynomial.eval₂Hom σ (x i)) (b2 i)
  have c1 : ∀ i (x : X.L) k, F0 i ⟨x, k⟩ = σ x := fun i y k =>
    show F0 i (Subring.inclusion (fx.datum_base_le_chartRing {i}) y) = _ by simpa [ε] using c0 i (.C y)
  have key := ext_fr h hY σ' (fun y => ⟨h.ok.sat.1.1.closure_subset (Metric.mem_closure_iff.2 fun r hr => ?_), ?_⟩) F0
    (fun i y => ?_) fun i y k => by rw [c1, a1]
  · obtain ⟨F, d1, d2⟩ := key
    refine ⟨F, d1, fun i => ⟨fun y => (d2 i ⟨y, fx.datum_base_le_chartRing _ y.2⟩).trans (c1 i y _), fun j => ?_⟩⟩
    have := (d2 i (s i j)).trans (by simpa [ε] using c0 i (.X j))
    rw [← h.u]
    exact this ▸ Lev.up (b1 i j).2 (Nat.mul_le_mul_right _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
  · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hr (qi1 (q := q))
    obtain ⟨z, k, -⟩ := a3 N y
    exact ⟨_, (h1 z).1, by rw [dist_eq_norm]; exact k.trans_lt hN⟩
  · obtain ⟨z, k, k'⟩ := a3 1 y
    rw [pow_one] at k k'
    exact ntr (ntr k (h1 z).2) (pow_cg o (h.nπ _) (ynL h.ok (e y).2) k' q)
  · obtain ⟨p, rfl⟩ := hs i y
    rw [c0]
    refine ⟨mp_top ((Y.X.B {i}).comap _) (fun r => by simpa using baseRing_le_chartRing₂ h.ok _ (h1 r).1) (fun j => by simpa using (b1 i j).1) p, ?_⟩
    have := (b3 i p).2.2
    rwa [e1] at this

end MumfordTateTateForms.LG.LevelRing.T
