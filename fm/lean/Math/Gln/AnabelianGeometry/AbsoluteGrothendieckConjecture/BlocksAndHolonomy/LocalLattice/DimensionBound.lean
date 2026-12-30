import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.LocalLattice.Lattice

namespace AbsoluteGrothendieck.HolonomyTower.LocalLattice
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h R f n b : ℕ}
  {L : LeafModule₂ p CC 1 h R f} {r : Fin 2 → ℝ} {Q : Rg L.β r b} {O O' : Subring (LeafSeriesFractionField 1 CC)}
  {red : LeafSeriesFractionField 1 CC →ₗ[Q.k] Q.k} {wt : Fin n → ℤ}

theorem exists_red_dK_ne_zero {io : ℂ_[p] →+* CC} (E : la_Env L r Q O O' red) (hN : Nice io L r) :
    ∃ j, red (L.dK j) ≠ 0 := by
  obtain ⟨j, hj⟩ := hN.d_res
  refine ⟨j, fun h0 => hj ?_⟩
  have := E.hlred _ (hN.d_hol j)
  rw [show (ik (L.d j) : LeafSeriesFractionField 1 CC) = L.dK j from rfl, h0, map_zero] at this
  exact toFraction_injective₂ (this.symm.trans (map_zero _).symm)

theorem red_algebraMap_mul_of_mem (E : la_Env L r Q O O' red) (a : Q.k) {x : LeafSeriesFractionField 1 CC} (hx : x ∈ O) :
    red (algebraMap Q.k (LeafSeriesFractionField 1 CC) a * x) = a * red x := by
  rw [red_mul_of_mem E.D E.hr (E.D.alg a) hx, red_algebraMap_eq_self E.D E.hr]

theorem bdd_cap_localLattice_finrank {io : ℂ_[p] →+* CC} (E : la_Env L r Q O O' red) (hN : Nice io L r) (c : EigenbasisCoordinates L wt)
    (W : Submodule (LeafSeriesFractionField 1 CC) (Fin n → LeafSeriesFractionField 1 CC)) :
    Bdd (sm (sK 1 CC) (cap (localLatticeSubspace E c) W)) (cap (localLatticeSubspace E c) W) (Module.finrank (LeafSeriesFractionField 1 CC) W) := by
  intro t v hv hind
  by_contra ht
  push Not at ht
  have hvW : ∀ i, v i ∈ W := fun i => (hv i).2
  have hvL : ∀ i, v i ∈ localLatticeSubspace E c := fun i => (hv i).1
  have hnli : ¬ LinearIndependent (LeafSeriesFractionField 1 CC) (fun i => (⟨v i, hvW i⟩ : W)) := fun hli => by
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 hnli
  have hg' : ∑ i, g i • v i = 0 := by
    have := congrArg Subtype.val hg
    simpa using this
  choose ψ hψW hψO hψc using fun i => (mem_localLattice_iff E c _).1 (hvL i)
  have hker : ∑ i, g i • ψ i ∈ L.W0 := by
    refine (c.ker _ (Submodule.sum_mem _ fun i _ => L.W1.smul_mem _ (hψW i))).1 ?_
    rw [map_sum]
    simp_rw [map_smul, hψc]
    exact hg'
  obtain ⟨g0, hg0⟩ := Submodule.mem_span_singleton.1 hker
  set Ψ : Fin (t + 1) → Fin R → LeafSeriesFractionField 1 CC := Fin.cons L.dK ψ with hΨ
  set C : Fin (t + 1) → LeafSeriesFractionField 1 CC := Fin.cons (-g0) g with hC
  have hrel : ∀ r', ∑ i, C i * Ψ i r' = 0 := by
    intro r'
    rw [Fin.sum_univ_succ]
    simp only [hC, hΨ, Fin.cons_zero, Fin.cons_succ]
    have := congrFun hg0 r'
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at this
    rw [← this]; ring
  have hC0 : C ≠ 0 := by
    intro h0
    apply hi0
    have := congrFun h0 i0.succ
    simpa [hC] using this
  have hΨO : ∀ i r', Ψ i r' ∈ O := by
    intro i r'
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [hΨ, Fin.cons_zero]
      exact E.hl _ (hN.d_hol r')
    · simpa [hΨ] using hψO i r'
  obtain ⟨a, ha, hred⟩ := exists_reduced_relation_of_relation E.D E.hr E.OO E.s0 E.val E.zero Ψ hΨO C hC0 hrel
  have ha' : (fun i : Fin t => a i.succ) ≠ 0 := by
    intro h0
    apply ha
    have h0' : ∀ i : Fin t, a i.succ = 0 := fun i => congrFun h0 i
    obtain ⟨j, hj⟩ := exists_red_dK_ne_zero E hN
    have hr0 := hred j
    rw [Fin.sum_univ_succ] at hr0
    simp only [h0', zero_mul, Finset.sum_const_zero, add_zero, hΨ, Fin.cons_zero] at hr0
    have ha0 : a 0 = 0 := (mul_eq_zero.1 hr0).resolve_right hj
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ha0
    · exact h0' i
  apply ha'
  apply hind
  set φ : Fin R → LeafSeriesFractionField 1 CC := ∑ i, algebraMap Q.k (LeafSeriesFractionField 1 CC) (a i) • Ψ i with hφ
  have hφr : ∀ r', φ r' = ∑ i, algebraMap Q.k (LeafSeriesFractionField 1 CC) (a i) * Ψ i r' := by
    intro r'; simp only [hφ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hφO : ∀ r', φ r' ∈ O := fun r' => by
    rw [hφr]; exact O.sum_mem fun i _ => O.mul_mem (E.D.alg _) (hΨO i r')
  have hφ0 : ∀ r', red (φ r') = 0 := fun r' => by
    rw [hφr, map_sum]
    rw [Finset.sum_congr rfl fun i _ => red_algebraMap_mul_of_mem E (a i) (hΨO i r')]
    exact hred r'
  choose y hy hφy using fun r' => exists_eq_mul_of_red_eq_zero E.D E.hr (hφO r') (hφ0 r')
  have hφs : φ = sK 1 CC • y := by funext r'; rw [hφy r']; rfl
  have hΨW : ∀ i, Ψ i ∈ L.W1 := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [hΨ] using hN.d_W1
    · simpa [hΨ] using hψW i
  have hφW : φ ∈ L.W1 := Submodule.sum_mem _ fun i _ => L.W1.smul_mem _ (hΨW i)
  have hyW : y ∈ L.W1 := by
    have : y = (sK 1 CC)⁻¹ • φ := by rw [hφs, smul_smul, inv_mul_cancel₀ E.s0, one_smul]
    rw [this]; exact L.W1.smul_mem _ hφW
  have hcod : c.co L.dK = 0 := (c.ker _ hN.d_W1).2 (Submodule.mem_span_singleton_self _)
  have hco : c.co φ = ∑ i : Fin t, a i.succ • v i := by
    rw [hφ, map_sum, Fin.sum_univ_succ]
    simp only [map_smul, hΨ, Fin.cons_zero, Fin.cons_succ, hcod, smul_zero, zero_add, hψc]
    exact Finset.sum_congr rfl fun i _ => algebraMap_smul _ _ _
  refine Submodule.mem_map.2 ⟨c.co y, ⟨(mem_localLattice_iff E c _).2 ⟨y, hyW, hy, rfl⟩, ?_⟩, ?_⟩
  · have : c.co y = (sK 1 CC)⁻¹ • ∑ i : Fin t, a i.succ • v i := by
      rw [← hco, hφs, map_smul, smul_smul, inv_mul_cancel₀ E.s0, one_smul]
    show c.co y ∈ W
    rw [this]
    refine W.smul_mem _ (Submodule.sum_mem _ fun i _ => ?_)
    rw [← algebraMap_smul (LeafSeriesFractionField 1 CC) (a i.succ) (v i)]
    exact W.smul_mem _ (hvW i)
  · simp only [LinearMap.restrictScalars_apply, LinearMap.lsmul_apply]
    rw [← map_smul, ← hφs, hco]

end
end AbsoluteGrothendieck.HolonomyTower.LocalLattice
