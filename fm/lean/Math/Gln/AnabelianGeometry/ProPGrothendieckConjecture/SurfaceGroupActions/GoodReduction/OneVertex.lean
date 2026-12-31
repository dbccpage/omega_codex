import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Graphs.Coverings

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open ProPGrothendieck.NodalCurveReduction
open scoped Classical
section
variable {Y Z : GenusWeightedGraph} {Γ : Type} [Group Γ] [Finite Γ] {A : Y.Ac Γ} {G : Subgroup Γ} {q : Y.V → Z.V} {r : Y.H → Z.H}

omit [Finite Γ] in
theorem ncard_stabilizer_eq_one_of_free (hf : ∀ γ η, A.H γ η = η → γ = 1) (η : Y.H) : {γ ∈ G | A.H γ η = η}.ncard = 1 := by
  rw [Set.ncard_eq_one]
  refine ⟨1, Set.ext fun γ => ⟨fun h => hf γ η h.2, fun h => ?_⟩⟩
  rw [Set.mem_singleton_iff.1 h]
  exact ⟨G.one_mem, by simp⟩

theorem card_halfEdges_eq_card_mul (hf : ∀ γ η, A.H γ η = η → γ = 1) (hC : GenusWeightedGraph.IsGraphQuotient A G Z q r) :
    Fintype.card Y.H = Nat.card G * Fintype.card Z.H := by
  have h := cov_sum A.H G r hC.sr (fun _ => 1)
  simp only [ncard_stabilizer_eq_one_of_free hf] at h
  simp only [Nat.cast_one, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact_mod_cast h

theorem ncard_source_fiber_eq_card_filter (Y : GenusWeightedGraph) (v : Y.V) : {η | Y.s η = v}.ncard = (Finset.univ.filter fun η => Y.s η = v).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext γ
  simp

theorem ncard_source_fiber_eq_stabilizer_mul (hf : ∀ γ η, A.H γ η = η → γ = 1) (hC : GenusWeightedGraph.IsGraphQuotient A G Z q r) (v : Y.V) :
    {η | Y.s η = v}.ncard = {γ ∈ G | A.V γ v = v}.ncard * {η | Z.s η = q v}.ncard := by
  rw [ncard_source_fiber_eq_card_filter, ncard_source_fiber_eq_card_filter, Finset.card_eq_sum_card_fiberwise (f := r) (t := Finset.univ.filter fun η => Z.s η = q v)]
  · rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun ζ hζ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hζ
    rw [← cov_loc hC v ζ hζ, Finset.filter_filter]
    simp only [ncard_stabilizer_eq_one_of_free hf]
    rw [Finset.card_eq_sum_ones]
  · intro θ hθ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hθ ⊢
    rw [(hC.s θ).1, hθ]

theorem eu_eq_two_mul_sum_genus_sub_card_add_card (Z : GenusWeightedGraph) : Z.eu = 2 * ∑ v, (Z.g v : ℤ) - 2 * Fintype.card Z.V + Fintype.card Z.H := by
  unfold GenusWeightedGraph.eu GenusWeightedGraph.dg
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [ncard_source_fiber_eq_card_filter]
  rw [← Nat.cast_sum, ← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (f := Z.s) (fun _ _ => by simp)]
  simp [mul_comm]

theorem two_mul_card_vertices_eq_card_halfEdges_add_two (hF : FlowExistence) (Z : GenusWeightedGraph) (hZ : Z.IsConnectedGraph) (hb : ∀ η, Z.Br η) : 2 * Fintype.card Z.V = Fintype.card Z.H + 2 := by
  have h := (hF Z ℚ).2.2 hZ
  have e : Submodule.span ℚ {a : Z.H → ℚ | Z.HalfEdgeWeightCondition a} = ⊥ := by
    rw [Submodule.span_eq_bot]
    intro a ha
    funext η
    exact ((hF Z ℚ).1 η).1 (hb η) a ha
  rw [e] at h
  simpa using h

omit [Finite Γ] in
theorem exists_fixed_vertex_of_isPGroup {p : ℕ} (pp : p.Prime) (hP : IsPGroup p Γ) [hN : G.Normal] (hC : GenusWeightedGraph.IsGraphQuotient A G Z q r) (hd : ¬ p ∣ Fintype.card Z.V) :
    ∃ v, ∀ γ, q (A.V γ v) = q v := by
  haveI := Fact.mk pp
  have k : ∀ γ v w, q v = q w → q (A.V γ v) = q (A.V γ w) := by
    intro γ v w h
    obtain ⟨g, hg, rfl⟩ := (hC.sq.2 v w).1 h
    refine (hC.sq.2 _ _).2 ⟨γ * g * γ⁻¹, hN.conj_mem g hg γ, ?_⟩
    simp
  let s := Function.surjInv hC.sq.1
  have hs : ∀ u, q (s u) = u := Function.surjInv_eq hC.sq.1
  letI : MulAction Γ Z.V :=
    { smul := fun γ u => q (A.V γ (s u))
      one_smul := fun u => by
        change q (A.V 1 (s u)) = u
        simp [hs]
      mul_smul := fun a b u => by
        change q (A.V (a * b) (s u)) = q (A.V a (s (q (A.V b (s u)))))
        rw [map_mul, Equiv.Perm.mul_apply]
        exact k _ _ _ (hs _).symm }
  obtain ⟨u, hu⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card Z.V (by rwa [Nat.card_eq_fintype_card])
  exact ⟨s u, fun γ => by rw [hs]; exact hu γ⟩
end

theorem freeEdgeActionFixesVertex_of_flowExistence : NodalCurveReduction.FlowExistence → NodalCurveReduction.CoveringStatement₂ → NodalCurveReduction.QuotientStatement → SurfaceActionLimitTower.J.SharpCount₂ → FreeEdgeActionFixesVertex := by
  intro hF hc hq h2 k _ _ _ p X Γ _ A hX hD hf
  obtain ⟨pp, p2, hfin, hP, h0, m, n, e1, -, c1, c2, r1, r2⟩ := hD
  have p0 : (p : ℤ) ≠ 0 := by exact_mod_cast pp.ne_zero
  have m2 : (2 : ℤ) < m := by
    by_contra hn
    have : X.G.eu ≤ 0 := r1 ▸ mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (Int.natCast_nonneg p) m) (by linarith)
    linarith
  have n0 : n ≠ 0 := by
    rintro rfl
    simp at r2
    linarith
  obtain ⟨Z, q, r, hw, hk, -⟩ := hq k p X Γ A (frattini Γ) pp p2 hP
  obtain ⟨W, q', r', hw', -, -⟩ := hq k p X Γ A ⊤ pp p2 hP
  obtain ⟨hZ, eZ, -⟩ := hc p X.G Γ A.toAc _ Z.G q r pp p2 hP hX hw
  have eZ' : Z.G.eu = m - 2 := by
    rw [r1, c1] at eZ
    push_cast at eZ
    exact (mul_left_cancel₀ (pow_ne_zero _ p0) eZ).symm
  have sh := (h2 p X.G Γ A.toAc _ Z.G q r pp p2 hP hX hw m e1 (hk e1) c1 eZ').1
  have hb : ∀ ζ, Z.G.Br ζ := by
    intro ζ
    obtain ⟨η, rfl⟩ := hw.sr.1 ζ
    by_contra hn
    obtain ⟨γ, -, h1, h⟩ := sh η hn
    exact h1 (hf γ η h)
  have tr := two_mul_card_vertices_eq_card_halfEdges_add_two hF Z.G hZ hb
  have a1 := card_halfEdges_eq_card_mul hf hw
  have a2 := card_halfEdges_eq_card_mul hf hw'
  rw [Subgroup.card_top, c2, a1, c1, pow_add, mul_assoc] at a2
  have a3 := Nat.eq_of_mul_eq_mul_left (pow_pos pp.pos _) a2
  have hd : ¬ p ∣ Fintype.card Z.G.V := by
    intro h
    have h1 : p ∣ Fintype.card Z.G.H := a3 ▸ (dvd_pow_self p n0).mul_right _
    have h3 : p ∣ Fintype.card Z.G.H + 2 := tr ▸ h.mul_left 2
    exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 ((Nat.dvd_add_right h1).1 h3))
  obtain ⟨v, hv⟩ := exists_fixed_vertex_of_isPGroup pp hP hw hd
  have fv : ∀ γ, A.V γ v = v := by
    have e : (MulAction.stabilizer (Equiv.Perm X.G.V) v).comap A.V = ⊤ := by
      apply frattini_nongenerating
      rw [eq_top_iff]
      intro γ _
      obtain ⟨g, hg, h⟩ := (hw.sq.2 _ _).1 (hv γ)
      have h1 : g * γ ∈ (MulAction.stabilizer (Equiv.Perm X.G.V) v).comap A.V := by
        change A.V (g * γ) v = v
        rw [map_mul]
        exact h
      have h3 : γ = g⁻¹ * (g * γ) := by group
      rw [h3]
      exact mul_mem (Subgroup.mem_sup_right (inv_mem hg)) (Subgroup.mem_sup_left h1)
    intro γ
    have : γ ∈ (MulAction.stabilizer (Equiv.Perm X.G.V) v).comap A.V := e ▸ Subgroup.mem_top γ
    exact this
  have st : ∀ w, (∀ γ, A.V γ w = w) → {γ ∈ frattini Γ | A.toAc.V γ w = w}.ncard = p ^ m := by
    intro w h
    rw [← c1, ← Nat.card_coe_set_eq]
    have : {γ ∈ frattini Γ | A.toAc.V γ w = w} = (frattini Γ : Set Γ) := Set.ext fun γ => ⟨fun a => a.1, fun a => ⟨a, h γ⟩⟩
    rw [this]
    rfl
  have lb : ∀ w, (∀ γ, A.V γ w = w) → (m : ℤ) ≤ 2 * Z.G.g (q w) := by
    intro w h
    obtain ⟨x, x1, -, x3⟩ := hk e1
    have e : Subgroup.closure (x '' {θ | Z.G.s θ = q w}) = ⊥ := by
      rw [Subgroup.closure_eq_bot_iff]
      rintro _ ⟨ζ, -, rfl⟩
      obtain ⟨η, rfl⟩ := hw.sr.1 ζ
      exact Subtype.ext (hf _ η ((x1 η _).1 (Subgroup.mem_zpowers _)))
    have h1 := x3 w
    rw [st w h, e, Subgroup.card_bot, mul_one] at h1
    exact_mod_cast (Nat.pow_le_pow_iff_right pp.one_lt).1 h1
  have sg : 2 * ∑ u, (Z.G.g u : ℤ) = m := by
    have h := eu_eq_two_mul_sum_genus_sub_card_add_card Z.G
    have t : (2 * Fintype.card Z.G.V : ℤ) = Fintype.card Z.G.H + 2 := by exact_mod_cast tr
    linarith
  refine ⟨v, fun w => ⟨fun h => ?_, fun h => h ▸ fv⟩, ?_⟩
  · have e : q v = q w := by
      by_contra hn
      have h1 := Finset.add_le_sum (f := fun u => (Z.G.g u : ℤ)) (s := Finset.univ) (fun _ _ => Int.natCast_nonneg _) (Finset.mem_univ _) (Finset.mem_univ _) hn
      linarith [lb v fv, lb w h]
    obtain ⟨g, -, hg⟩ := (hw.sq.2 _ _).1 e
    exact hg.symm.trans (fv g)
  · have h1 := Finset.single_le_sum (f := fun u => (Z.G.g u : ℤ)) (s := Finset.univ) (fun _ _ => Int.natCast_nonneg _) (Finset.mem_univ (q v))
    have h3 : 2 * (Z.G.g (q v) : ℤ) = m := by linarith [lb v fv]
    have h4 := hw.hu v
    unfold GenusWeightedGraph.dg at h4
    rw [ncard_source_fiber_eq_stabilizer_mul hf hw v, st v fv, h3] at h4
    push_cast at h4
    rw [r1]
    linarith
end ProPGrothendieck.CurveFamilyReduction
