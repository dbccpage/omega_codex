import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part08

noncomputable section
namespace ProPGrothendieck.CurveTowers.W.X
open Finset Module ProPGrothendieck.CurveTowers.S
open ProPGrothendieck.CurveTowers.A.H (HasOrderAt₂ PlacesInDistinctOrbits PlaceCondition HasDivisor₂ IsLevelMapOver)
open scoped Pointwise
variable {p : ℕ} {X : CharPTower p} {V : OpenSubgroup X.F}
theorem distinct_orbits_pair_of_smul_ne {A B : ValuationSubring X.E} (a : IsPlaceTrivialOnConstants X.k A) (b : IsPlaceTrivialOnConstants X.k B) (h : ∀ v ∈ V, v • B ≠ A) : PlacesInDistinctOrbits X V ![A, B] :=
  Fin.forall_fin_two.2 ⟨⟨a, Fin.forall_fin_two.2 ⟨fun _ _ _ => rfl, fun v m e => absurd (show v⁻¹ • B = A by rw [← show v • A = B from e, inv_smul_smul]) (h _ (inv_mem m))⟩⟩,
    ⟨b, Fin.forall_fin_two.2 ⟨fun v m e => absurd e (h v m), fun _ _ _ => rfl⟩⟩⟩
theorem x2_c1 {W : ValuationSubring X.E} {a φ : X.E} {c : X.F → X.k} (h : X.HasPolarPartOnOrbit V W a φ c) : c 1 = 0 := by
  have := h.2 1 (one_mem _)
  rw [one_smul] at this
  exact (map_eq_zero _).1 (left_eq_add.1 this)
theorem ev_add_algebraMap {W : ValuationSubring X.E} {u : X.E} {a b : X.k} (h : X.HasValueAtPlace₈ W u a) : X.HasValueAtPlace₈ W (u + algebraMap X.k X.E b) (a + b) := by
  unfold CharPTower.HasValueAtPlace₈ at h ⊢
  rwa [map_add, add_sub_add_right_eq_sub]
variable (p1 : P1) (hp : p.Prime) (ok : X.IsUnramifiedOrdinary)
include p1 hp ok
theorem x2_pair [Fact p.Prime] [Algebra (ZMod p) X.k] (r : placesWithParameter X → X.E →ₗ[X.k] X.k) (hr : ∀ z : placesWithParameter X, p2L z.1.1 z.1.2 (r z)) {I : Type} {S : I → ValuationSubring X.E} (gv : HasTwoPoleForms X S) (i j : I) (γ δ : X.F) :
    ∃ m ∈ LogFormsWithPolesInOrbits X V ![γ • S i, δ • S j] V, ∀ z : placesWithParameter X, PlaceCondition X V ![γ • S i, δ • S j] z.1.1 → ∀ n φ c a b, X.HasPolarPartOnOrbit V z.1.1 (z.1.2⁻¹ ^ (n + 1)) φ c → X.HasValueAtPlace₈ (γ • S i) φ a → X.HasValueAtPlace₈ (δ • S j) φ b →
      a - b = r z (z.1.2⁻¹ ^ (n + 1) * (m / X.d z.1.2)) := by
  have plA := place_smul_group_element γ (gv.1 i).1
  have plB := place_smul_group_element δ (gv.1 j).1
  have G0 := gv.2 V i j γ δ
  generalize γ • S i = A at *
  generalize δ • S j = B at *
  by_cases h : ∃ v ∈ V, v • B = A
  · obtain ⟨v, mv, rfl⟩ := h
    obtain ⟨M, hM, -, ⟨μ, μ1, μ2⟩, -⟩ := x2_pt p1 hp ok r hr (V := V) (J := Empty) (fun _ => B) (fun _ => ⟨plB, fun _ _ _ _ => Subsingleton.elim _ _⟩) fun e => e.elim
    have om : ∀ W, PlaceCondition X V ![v • B, B] W → PlaceCondition X V (fun _ : Option Empty => B) W := fun W => Of_of_eq_smul fun _ => ⟨1, 1, one_mem _, by simp⟩
    have mm : μ (⟨v⁻¹, inv_mem mv⟩, fun e => e.elim) ∈ LogFormsWithPolesInOrbits X V (fun _ : Option Empty => B) V := hM ▸ μ1.le ⟨_, rfl⟩
    refine ⟨_, ⟨mm.1, fun W o => mm.2 W (om W o)⟩, fun z oz n φ c a b po ea eb => ?_⟩
    rw [← μ2 (⟨v⁻¹, inv_mem mv⟩, fun e => e.elim) z (om _ oz) n φ c (fun _ => b) po fun _ => eb]
    rw [ev_smul_place_iff_inv_smul, po.2 _ (inv_mem mv)] at ea
    have := ev_unique_of_place plB ea (ev_add_algebraMap eb)
    simp [this]
  · push Not at h
    let P : Option Unit → ValuationSubring X.E := fun o => o.elim B fun _ => A
    obtain ⟨M, hM, -, ⟨μ, μ1, μ2⟩, -⟩ := x2_pt p1 hp ok r hr (V := V) P (by
      rintro (_ | _)
      · refine ⟨plB, ?_⟩
        rintro (_ | _) v m e
        exacts [rfl, absurd e (h v m)]
      · refine ⟨plA, ?_⟩
        rintro (_ | _) v m e
        exacts [absurd (show v⁻¹ • B = A by rw [← show v • A = B from e, inv_smul_smul]) (h _ (inv_mem m)), rfl]) fun _ => G0 (distinct_orbits_pair_of_smul_ne plA plB h)
    have om : ∀ W, PlaceCondition X V ![A, B] W → PlaceCondition X V P W := fun W => Of_of_eq_smul (by
      rintro (_ | _)
      exacts [⟨1, 1, one_mem _, by simp [P]⟩, ⟨0, 1, one_mem _, by simp [P]⟩])
    have mm : μ (1, fun _ => 1) ∈ LogFormsWithPolesInOrbits X V P V := hM ▸ μ1.le ⟨_, rfl⟩
    refine ⟨_, ⟨mm.1, fun W o => mm.2 W (om W o)⟩, fun z oz n φ c a b po ea eb => ?_⟩
    rw [← μ2 (1, fun _ => 1) z (om _ oz) n φ c (fun o => o.elim b fun _ => a) po (by
      rintro (_ | _)
      exacts [eb, ea])]
    simp [x2_c1 po]
omit hp ok in
theorem x2_of (_ : P2) : X2 := by
  intro p X V hp ok rr S _ gv
  classical
  have := Fact.mk hp
  let _ := ZMod.algebra X.k p
  obtain ⟨h1, h2, -⟩ := p1 p X V hp ok
  choose r hr using fun z : placesWithParameter X => p2_loc z.2 (h1 _ z.2.1).2.1
  have pr := fun i j γ δ => x2_pair (V := V) p1 hp ok r hr gv i j γ δ
  have du : ∀ A B m, m ∈ LogFormsWithPolesInOrbits X V ![A, B] V → (∀ z : placesWithParameter X, PlaceCondition X V ![A, B] z.1.1 → ∀ n φ c a b, X.HasPolarPartOnOrbit V z.1.1 (z.1.2⁻¹ ^ (n + 1)) φ c → X.HasValueAtPlace₈ A φ a → X.HasValueAtPlace₈ B φ b → a - b = r z (z.1.2⁻¹ ^ (n + 1) * (m / X.d z.1.2))) → IsDualToPair X V A B m :=
    fun A B m hm dm W s h o => ⟨.mk fun n => r ⟨(W, s), h⟩ (s⁻¹ ^ (n + 1) * (m / X.d s)), fun N => by
      rw [Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range]
      simpa only [PowerSeries.coeff_mk, Algebra.smul_def] using (hr ⟨(W, s), h⟩).tay N (hm.2 W o s h), fun n φ c a b po ea eb => by
      rw [PowerSeries.coeff_mk]
      exact dm ⟨(W, s), h⟩ o n φ c a b po ea eb⟩
  have : Finite (X.F ⧸ V.toSubgroup) := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  let σ : X.F ⧸ V.toSubgroup → X.F := Function.update Quotient.out ((1 : X.F) : X.F ⧸ V.toSubgroup) 1
  have hσ : ∀ q, ((σ q : X.F) : X.F ⧸ V.toSubgroup) = q := fun q => by
    by_cases e : q = ((1 : X.F) : X.F ⧸ V.toSubgroup)
    · rw [e]
      simp [σ]
    · simp only [σ, Function.update_of_ne e]
      exact q.out_eq'
  let Pt : (X.F ⧸ V.toSubgroup) × Fin (rr + 1) → ValuationSubring X.E := fun j => (σ j.1)⁻¹ • S j.2
  let j₀ : (X.F ⧸ V.toSubgroup) × Fin (rr + 1) := (((1 : X.F) : X.F ⧸ V.toSubgroup), 0)
  have P0 : Pt j₀ = S 0 := by simp [Pt, j₀, σ]
  have st := ok.2.2.2.2.2.2.2.1
  have D : ∀ j j', ∀ v ∈ V, v • Pt j = Pt j' → j = j' := fun j j' v m e => by
    have e1 : (σ j'.1 * v * (σ j.1)⁻¹) • S j.2 = S j'.2 := by
      rw [mul_smul, mul_smul]
      exact (congrArg (σ j'.1 • ·) e).trans (smul_inv_smul _ _)
    have e2 : j.2 = j'.2 := (gv.1 j.2).2 j'.2 _ trivial e1
    have e3 : σ j.1 = σ j'.1 * v := (mul_inv_eq_one.1 (st _ _ (gv.1 j.2).1 (by rw [e1, e2]))).symm
    refine Prod.ext ?_ e2
    rw [← hσ j.1, ← hσ j'.1]
    exact QuotientGroup.eq.2 (by rw [e3, mul_inv_rev, inv_mul_cancel_right]; exact inv_mem m)
  let J := {j : (X.F ⧸ V.toSubgroup) × Fin (rr + 1) // j ≠ j₀}
  let _ : Fintype J := Fintype.ofFinite J
  let idx : Option J → (X.F ⧸ V.toSubgroup) × Fin (rr + 1) := fun o => o.elim j₀ (·.1)
  let P : Option J → ValuationSubring X.E := fun o => o.elim (S 0) fun j => Pt j.1
  have hP : ∀ o, P o = Pt (idx o) := by
    rintro (_ | j)
    exacts [P0.symm, rfl]
  have ii : Function.Injective idx := by
    rintro (_ | j) (_ | j') e
    exacts [rfl, absurd e.symm j'.2, absurd e j.2, congrArg some (Subtype.ext e)]
  have plP : ∀ j, IsPlaceTrivialOnConstants X.k (Pt j) := fun j => place_smul_group_element _ (gv.1 _).1
  have ds : PlacesInDistinctOrbits X V P := fun o => ⟨hP o ▸ plP _, fun o' v m e => ii (D _ _ v m (by rw [← hP, ← hP]; exact e))⟩
  have G : ∀ j : J, ∃ m ∈ LogFormsWithPolesInOrbits X V ![P (some j), P none] V, ¬ IsRegularFormAt X (P (some j)) m := fun j => by
    have := gv.2 V j.1.2 0 (σ j.1.1)⁻¹ 1
    rw [one_smul] at this
    exact this (distinct_orbits_pair_of_smul_ne (plP _) (gv.1 0).1 fun v m e => j.2 (D j₀ j.1 v m (by rw [P0]; exact e)).symm)
  have sur : ∀ j, ∃ o, idx o = j := fun j => by
    by_cases e : j = j₀
    exacts [⟨none, e.symm⟩, ⟨some ⟨j, e⟩, rfl⟩]
  have ofi : ∀ W, PlaceCondition X V P W ↔ PlaceCondition X ⊤ S W := fun W => ⟨fun o => ⟨o.1, fun i γ _ e => by
      obtain ⟨o', ho'⟩ := sur (((γ⁻¹ : X.F) : X.F ⧸ V.toSubgroup), i)
      have mv : γ * σ ((γ⁻¹ : X.F) : X.F ⧸ V.toSubgroup) ∈ V := by
        have := inv_mem (QuotientGroup.eq.1 (hσ ((γ⁻¹ : X.F) : X.F ⧸ V.toSubgroup)))
        rwa [mul_inv_rev, inv_inv, inv_inv] at this
      refine o.2 o' _ mv ?_
      rw [hP, ho', mul_smul]
      exact (congrArg (γ • ·) (smul_inv_smul _ _)).trans e⟩,
    fun o => ⟨o.1, fun o' v _ e => o.2 (idx o').2 (v * (σ (idx o').1)⁻¹) trivial (by
      rw [mul_smul]
      rw [hP] at e
      exact e)⟩⟩
  have LE : LogFormsWithPolesInOrbits X V P V = LogFormsWithPolesInOrbits X V S ⊤ := Set.ext fun m => and_congr_right fun _ => forall_congr' fun W => by rw [ofi]
  obtain ⟨M, hM, fin, ⟨μ, μ1, μ2⟩, μ3⟩ := x2_pt p1 hp ok r hr P ds G
  refine ⟨LE ▸ hM ▸ fin, fun i j γ δ => let ⟨m, hm, dm⟩ := pr i j γ δ; ⟨m, hm, du _ _ m hm dm⟩, fun m hm => ?_⟩
  obtain ⟨g, rfl⟩ := μ1.ge (show m ∈ (M : Set X.E) by rw [hM, LE]; exact hm)
  have pr0 : ∀ i γ, ∃ m ∈ LogFormsWithPolesInOrbits X V ![γ • S i, S 0] V, ∀ z : placesWithParameter X, PlaceCondition X V ![γ • S i, S 0] z.1.1 → ∀ n φ c a b, X.HasPolarPartOnOrbit V z.1.1 (z.1.2⁻¹ ^ (n + 1)) φ c → X.HasValueAtPlace₈ (γ • S i) φ a → X.HasValueAtPlace₈ (S 0) φ b →
      a - b = r z (z.1.2⁻¹ ^ (n + 1) * (m / X.d z.1.2)) := fun i γ => by
    have := pr i 0 γ 1
    rwa [one_smul] at this
  choose Dm d1 d2 using pr0
  have o2 : ∀ W, PlaceCondition X ⊤ S W → ∀ i γ, PlaceCondition X V ![γ • S i, S 0] W := fun W o i γ =>
    ⟨o.1, Fin.forall_fin_two.2 ⟨fun v _ e => o.2 i (v * γ) trivial (by rw [mul_smul]; exact e), fun v _ e => o.2 0 v trivial e⟩⟩
  have sub : ∀ i γ, Dm i γ ∈ LogFormsWithPolesInOrbits X V S ⊤ := fun i γ => ⟨(d1 i γ).1, fun W o => (d1 i γ).2 W (o2 W o i γ)⟩
  have inM : ∀ i γ, Dm i γ ∈ M := fun i γ => by
    rw [← SetLike.mem_coe, hM, LE]
    exact sub i γ
  have gen : ∀ i γ, Dm i γ ∈ AddSubgroup.closure {m | ∃ (i : _) (γ : X.F), IsDualToPair X V (γ • S i) (S 0) m ∧ m ∈ LogFormsWithPolesInOrbits X V S ⊤} := fun i γ =>
    AddSubgroup.subset_closure ⟨i, γ, du _ _ _ (d1 i γ) (d2 i γ), sub i γ⟩
  have key : μ g = Dm 0 g.1.1⁻¹ + ∑ j : J, (g.2 j).val • Dm j.1.2 (σ j.1.1)⁻¹ := by
    obtain ⟨z₀, hz₀⟩ := x2_inf p1 hp ok V P fun o => (ds o).1
    have oz : PlaceCondition X V P z₀.1.1 := ⟨z₀.2.1, fun o v _ => hz₀ o v⟩
    refine μ3 z₀ oz _ (μ1.le ⟨g, rfl⟩) _ (add_mem (inM _ _) (sum_mem fun j _ => nsmul_mem (inM _ _) _)) fun n => ?_
    obtain ⟨φ, c, po⟩ := exists_pole_cocycle_of_fixed (V := V) (a := z₀.1.2⁻¹ ^ (n + 1)) z₀.1.1 p1 hp ok fun γ _ => by rw [smul_pow', smul_inv'', z₀.2.2.1 γ trivial]
    choose a ha using fun o => (h1 (P o) (ds o).1).2.1 φ ((po.1 _ (ds o).1).2 fun γ m e => oz.2 o γ⁻¹ (inv_mem m) (by rw [e, inv_smul_smul]))
    have oS := (ofi _).1 oz
    have x := μ2 g z₀ oz n φ c a po ha
    have y : ∀ j : J, a (some j) - a none = r z₀ (z₀.1.2⁻¹ ^ (n + 1) * (Dm j.1.2 (σ j.1.1)⁻¹ / X.d z₀.1.2)) := fun j => d2 _ _ z₀ (o2 _ oS _ _) n φ c _ _ po (ha (some j)) (ha none)
    have w : (a none + c g.1.1) - a none = r z₀ (z₀.1.2⁻¹ ^ (n + 1) * (Dm 0 g.1.1⁻¹ / X.d z₀.1.2)) := d2 _ _ z₀ (o2 _ oS _ _) n φ c _ _ po (by
      rw [ev_smul_place_iff_inv_smul, inv_inv, po.2 _ g.1.2]
      exact ev_add_algebraMap (ha none)) (ha none)
    have av : ∀ t : ZMod p, algebraMap (ZMod p) X.k t = (t.val : X.k) := fun t => by
      conv_lhs => rw [← ZMod.natCast_zmod_val t]
      exact map_natCast _ _
    have sm : ∑ j : J, r z₀ (z₀.1.2⁻¹ ^ (n + 1) * ((g.2 j).val • Dm j.1.2 (σ j.1.1)⁻¹ / X.d z₀.1.2)) = ∑ j : J, algebraMap (ZMod p) X.k (g.2 j) * (a (some j) - a none) :=
      sum_congr rfl fun j _ => by rw [smul_div_assoc, mul_smul_comm, map_nsmul, nsmul_eq_mul, ← y j, av]
    rw [sub_div, add_div, sum_div, mul_sub, mul_add, mul_sum, map_sub, map_add, map_sum, sm, ← x, ← w]
    ring
  rw [key]
  exact add_mem (gen _ _) (sum_mem fun j _ => nsmul_mem (gen _ _) _)
end ProPGrothendieck.CurveTowers.W.X
