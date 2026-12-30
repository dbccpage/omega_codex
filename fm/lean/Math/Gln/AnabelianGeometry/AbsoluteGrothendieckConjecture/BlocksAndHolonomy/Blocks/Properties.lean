import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.Blocks.Symmetries

namespace AbsoluteGrothendieck.HolonomyTower.PlaneBlocks
open AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h R f n b : ℕ}

def hasBlockProperties (io : ℂ_[p] →+* CC) (L : LeafModule₂ p CC 1 h R f) (μ : ℝ) (r : Fin 2 → ℝ) (b cnt : ℕ) (mul : CC → ℕ) : Prop :=
    ∃ (Ω : Type) (tn : CC → Ω → Ω) (ac : (CC ≃+* CC) → CC → Ω → Ω) (ed : CC → Ω → Prop)
      (ν : Set CC → ℕ),
      (∀ y, tn 0 y = y) ∧ (∀ a a' y, tn (a + a') y = tn a (tn a' y)) ∧
      (∀ x x' y, Near (L.β 0) μ x x' → ed x y → ed x' y) ∧
      (∀ x, ∃ Y : Finset Ω, Y.card ≤ mul x ∧ (∀ y, ed x y ↔ y ∈ Y) ∧ (0 < mul x → Y.Nonempty)) ∧
      (∀ x y a, ed x y → tn a y = y → ∃ (t : ℕ) (a' : Fin h → ℤ_[p]), 1 ≤ t ∧ t ≤ mul x ∧
        ‖(t : CC) * a + (b : CC) * L.β 1 a'‖ * r 1 ≤ 1) ∧
      (∀ j j' : L.Iso, ∀ y, ac (j'.γ.trans j.γ) (j.u 1 * j.γ (j'.u 1)) y = ac j.γ (j.u 1) (ac j'.γ (j'.u 1) y)) ∧
      (∀ j : L.Iso, Function.Bijective (ac j.γ (j.u 1)) ∧
        (∀ a y, ac j.γ (j.u 1) (tn a y) = tn (j.u 1 * j.γ a) (ac j.γ (j.u 1) y)) ∧
        ((∀ x, j.γ (io x) = io x) → j.u 1 = 1 → ∀ x y, ed x y → ac j.γ (j.u 1) y = y) ∧
        (‖j.a 1‖ * r 1 ≤ μ * r 0 → (∀ x y, ed (j.map x) (tn (j.a 1) (ac j.γ (j.u 1) y)) ↔ ed x y) ∧
          ∀ S, Closed p (L.β 0) μ ed S → ν (j.map '' S) = ν S)) ∧
      ν Set.univ = cnt ∧
      (∀ S S', Closed p (L.β 0) μ ed S → Closed p (L.β 0) μ ed S' → Disjoint S S' → ν (S ∪ S') = ν S + ν S') ∧
      ∀ S, (∀ x ∈ S, mul x = 0) → ν S = 0

open Classical in
theorem nicePlane_block_properties (hOM : TwistsAndConjugatesExist) (hOCC : SubquotientProperties) (hPU : SubquotientTransport) (hD : SimpleFactorDescent) (hLB : GenericPointBlockLemma)
    (hRG : ResidueFieldExists p) (hOC : LocalRingsAtZero p) (hCR : BlockCoordinatesExist p) (hN : WeightNumberNu) (hLA : BlockLatticeExists p) (hIN : IntegralityStatement p)
    [IsUltrametricDist CC] [CompleteSpace CC] [IsAlgClosed CC] [CharZero CC] (io : ℂ_[p] →+* CC)
    (hF : ∀ x : CC, (∀ γ : CC ≃+* CC, (∀ a, ‖γ a‖ = ‖a‖) → (∀ a, γ (io a) = io a) → γ x = x) → ∃ a, x = io a)
    (L : LeafModule₂ p CC 1 h R f) (μ : ℝ) (r : Fin 2 → ℝ) (wt : Fin n → ℤ) (mul : CC → ℕ) (XX : Finset CC) (l : ℕ)
    (hb : 1 ≤ b) (hLin : Lin io L.β r) (hw : L.w = ![1, -(b : ℤ)]) (hNi : Nice io L r) (hLoc : L.Loc wt)
    (hβ : ∀ a, ∃ c, L.β 1 a = io c)
    (hX : ∀ x, Module.finrank (LeafSeriesFractionField 1 CC) (L.GrowthClassSpan r μ x) = mul x + 1 ∧ L.W0 ≤ L.GrowthClassSpan r μ x ∧
      (∀ ψ ∈ L.GrowthClassSpan r μ x, L.LeafThetaConnection ψ ∈ L.GrowthClassSpan r μ x) ∧ ∀ x', Near (L.β 0) μ x x' → L.GrowthClassSpan r μ x = L.GrowthClassSpan r μ x')
    (hI : ∀ y : L.Iso, ‖y.a 1‖ * r 1 ≤ μ * r 0 → ∀ x ψ,
      (fun i => ∑ l, y.γK (ψ l) * ik (y.J' l i)) ∈ L.GrowthClassSpan r μ (y.map x) ↔ ψ ∈ L.GrowthClassSpan r μ x)
    (hR : ∀ x, 0 < mul x → ∃ x0 ∈ XX, Near (L.β 0) μ x0 x) (hsum : ∑ x ∈ XX, mul x = n)
    (hsup : L.W0 ⊔ ⨆ x ∈ XX, L.GrowthClassSpan r μ x = L.W1)
    (hl : ∀ ψ ∈ L.KernelPreservingRows (HolomorphicFunctions L.β r), ∃ φ : CC → Fin R → LeafSeriesFractionField 1 CC,
      (∀ x ∈ XX, φ x ∈ L.GrowthClassSpan r μ x ∧ φ x ∈ L.KernelPreservingRows (HolomorphicFunctions L.β r)) ∧ sK 1 CC ^ l • ψ - ∑ x ∈ XX, φ x ∈ L.W0) :
    hasBlockProperties io L μ r b (Finset.univ.filter fun k => wt k = b).card mul := by
  obtain ⟨Q⟩ := hRG CC io h L.β r b hLin hb
  obtain ⟨tn, ac, hA, hdet⟩ := hOM Q.k Q.E Q.der
  obtain ⟨c, hOv, hFam⟩ := hCR CC h R f n L wt hNi.th_d hNi.d_W1 hLoc
  obtain ⟨hind, htop, hrk⟩ := hFam XX (fun x => L.GrowthClassSpan r μ x.1) (fun x => mul x.1)
    (fun x => ⟨(hX x).2.1, Wc_le_W1 r μ _, (hX x).1⟩) (by rw [Finset.sum_coe_sort XX mul, hsum])
    (by rw [← hsup, iSup_subtype'])
  obtain ⟨La, hLa, hSt, hOc, hBd, hGL, B, hB, hred⟩ := hLA hOC hPU CC io h R f n b L r Q wt c hLin hw hNi
  obtain ⟨hI1, hI2, hI3⟩ := hIN hOC CC io h R f n b L r Q wt c La XX (fun x => L.GrowthClassSpan r μ x.1) l hLin hNi hLa
    (fun x => Wc_le_W1 r μ _) hind fun ψ hψ => by
      obtain ⟨φ, h1, h2⟩ := hl ψ hψ
      exact ⟨fun x => φ x, fun x => h1 x x.2, by rwa [Finset.sum_coe_sort XX φ]⟩
  obtain ⟨-, -, hC, hXi, -, -, -, -, -, -, -, -, -, -, -, -, -, hJ⟩ := hOC CC io h L.β r b Q hLin
  have hs : sK 1 CC ∈ MeromorphicLocalRing L.β r := ⟨_, hXi 0, _, hC 1, fun h0 => by
    have h1 : res (MvPowerSeries.C (1 : CC)) 0 = 0 := congrFun h0 0
    simp [res] at h1, by simp [sK]⟩
  have hd : L.dK ≠ 0 := by
    obtain ⟨v, -, hv, -⟩ := hLoc
    exact hv.ne_zero 0
  have hE : ∀ a, EulerDerivationFractionField L.w (algebraMap Q.k (LeafSeriesFractionField 1 CC) a) = algebraMap Q.k (LeafSeriesFractionField 1 CC) (Q.E a) := by
    rw [hw]; exact Q.E_eq
  have hEs : EulerDerivationFractionField L.w (sK 1 CC) = sK 1 CC := fractionEuler_sK _ (by rw [hw]; rfl)
  have hΘ : Leib Q.E (ThK (CC := CC) L.w wt) := leibniz_of_leibniz_extension (leibniz_euler_ThK L.w wt) hE
  obtain ⟨V, hV⟩ : ∃ V : CC → Submodule (LeafSeriesFractionField 1 CC) (Fin n → LeafSeriesFractionField 1 CC), ∀ x, (L.GrowthClassSpan r μ x).map c.co = V x :=
    ⟨_, fun _ => rfl⟩
  have hVst : ∀ x, ∀ g ∈ V x, ThK L.w wt g ∈ V x := fun x => by
    rw [← hV]; exact ThK_mem_map_coord c (Wc_le_W1 r μ x) (hX x).2.2.1
  have hV0 : ∀ x, mul x = 0 → V x = ⊥ := fun x hx => by
    rw [← hV]; exact map_coord_eq_bot_of_finrank_eq_one c hd (hX x).2.1 (Wc_le_W1 r μ x) (by rw [(hX x).1, hx])
  have hVN : ∀ x x', Near (L.β 0) μ x x' → V x = V x' := fun x x' hx => by
    rw [← hV, ← hV, (hX x).2.2.2 x' hx]
  have hVG : ∀ (j : L.Iso) G, c.IsCoordinateMapOf j G → ‖j.a 1‖ * r 1 ≤ μ * r 0 → ∀ x g, G g ∈ V (j.map x) ↔ g ∈ V x :=
    fun j G hG hj x g => by
      rw [← hV, ← hV]
      exact symmetry_mem_map_coord_iff c hG (hX x).2.1 (Wc_le_W1 r μ x) (hX _).2.1 (Wc_le_W1 r μ _) (hI j hj x) g
  simp only [hV] at hind htop hI1 hI2 hI3
  have hVr : ∀ x, Module.finrank (LeafSeriesFractionField 1 CC) (V x) = mul x := fun x => by
    rcases Nat.eq_zero_or_pos (mul x) with h0 | h0
    · rw [hV0 x h0, h0, finrank_bot]
    · obtain ⟨x0, h1, h2⟩ := hR x h0
      have h3 := (hX x).1
      rw [← (hX x0).2.2.2 x h2, (hX x0).1] at h3
      rw [← hVN x0 x h2, ← hV, hrk ⟨x0, h1⟩]
      exact Nat.add_right_cancel h3
  have s1 : ∀ x, IsStableSubmodule₈ (ThK L.w wt) (cap La (V x)) := fun x => stable_cap hSt (hVst x)
  have s2 : ∀ x, IsStableSubmodule₈ (ThK L.w wt) (sm (sK 1 CC) (cap La (V x))) := fun x => stable_scaledSubmodule (leibniz_euler_ThK L.w wt) hEs (s1 x)
  have s3 : ∀ W : Submodule (LeafSeriesFractionField 1 CC) (Fin n → LeafSeriesFractionField 1 CC), sm (sK 1 CC) (cap La W) ≤ cap La W :=
    scaledSubmodule_cap_le (hOc _ hs)
  have hO := fun x => (hOCC Q.k Q.E _ _ Q.der hΘ).2 _ _ (mul x) (s2 x) (s1 x) (s3 _) (hVr x ▸ hBd (V x))
  have hAd : ∀ j : L.Iso, Adm (L.β 1) j.γ (j.u 1) := fun j => (hJ R f L j rfl).1
  have hred2 : ∀ S : Set CC, (∀ x ∈ S, ∀ x', Near (L.β 0) μ x x' → x' ∈ S) →
      ⨆ x ∈ S, V x = ⨆ x ∈ {x : XX | x.1 ∈ S}, V x.1 := fun S hS => biSup_eq_biSup_finset_representatives V XX S fun x hx => by
    rcases Nat.eq_zero_or_pos (mul x) with h0 | h0
    · exact Or.inl (hV0 x h0)
    · obtain ⟨x0, h1, h2⟩ := hR x h0
      exact Or.inr ⟨x0, h1, hS x hx x0 (near_symm₂ (hLin.2.1 0) h2), (hVN x0 x h2).symm⟩
  refine ⟨SimpleObjectsUpToShift Q.E, fun a => tn (Q.cst a * Q.s1), fun γ u => ac (Q.τ γ u),
    fun x y => IsSubquotientOf Q.E (ThK L.w wt) y (sm (sK 1 CC) (cap La (V x))) (cap La (V x)),
    fun S => nu wt b (⨆ x ∈ S, V x), fun y => ?_, fun a a' y => ?_, fun x x' y hx hy => ?_, fun x => ?_,
    fun x y a hy ha => ?_, fun j j' y => ?_, fun j => ⟨classAction_bijective hA (Q.τ_comm _ _ (hAd j)), fun a y => ?_,
      fun h1 h2 x y hy => ?_, fun hj => ⟨fun x y => ?_, fun S _ => ?_⟩⟩, ?_, fun S S' hS hS' hdj => ?_,
    fun S hS => ?_⟩
  · simp only [map_zero, zero_mul, hA.additiveActionZero]
  · simp only [map_add, add_mul, hA.additiveActionAdd]
  · beta_reduce
    rwa [← hVN x x' hx]
  · obtain ⟨h1, ⟨Y, h2, h3⟩, -⟩ := hO x
    refine ⟨Y, h2, h3, fun h0 => ?_⟩
    obtain ⟨x0, k1, k2⟩ := hR x h0
    obtain ⟨y, hy⟩ := h1 (by
      rw [← hVN x0 x k2]
      refine hI2 ⟨x0, k1⟩ fun e => ?_
      have := hVr x
      rw [← hVN x0 x k2, show V x0 = ⊥ from e, finrank_bot] at this
      omega)
    exact ⟨y, (h3 y).1 hy⟩
  · obtain ⟨S, rfl, hS⟩ := (hO x).2.2 y hy
    obtain ⟨g, i, hg, he⟩ := hdet S _ ha
    obtain ⟨a', h'⟩ := Q.expo g (S.t * a) i hg (by rw [he, map_mul, map_natCast, mul_assoc])
    exact ⟨S.t, a', S.pos, hS, h'⟩
  · simp only [Q.τ_mul _ _ _ _ (hAd j) (hAd j')]
    exact hA.ac_mul _ _ _ (Q.τ_comm _ _ (hAd j)) (Q.τ_comm _ _ (hAd j'))
  · simp only [hA.action_twist _ _ _ (Q.τ_comm _ _ (hAd j)), tau_const_mul_s1 Q (hAd j)]
  · rw [h2]
    exact fixed_by_isometric_aut_of_isSubquotientOf Q hD io hF hβ hA B L.T hB hNi.T_res y (hred tn ac hA y (occurs_lattice_of_occurs_cap sK_ne_zero hy)) _ j.γ_norm h1
  · obtain ⟨G, hG⟩ := hOv j
    exact occurs_twist_action_iff hPU Q.der hA hΘ (Q.τ_comm _ _ (hAd j))
      (semilinearSymmetry_of_iso c Q hG (hGL j G hG) (hJ R f L j rfl).2.2.1 (hJ R f L j rfl).2.2.2) (hVG j G hG hj x) (s2 _) (s3 _)
      (s2 _) (s3 _) y
  · obtain ⟨G, hG⟩ := hOv j
    refine (hN CC 1 n L.w wt b).2.2.2 j.γ j.u j.γK j.a G _ _ j.γK_eq hG.2.1 hG.2.2.1 hG.2.2.2 fun g => ?_
    rw [iSup_image, iSup_subtype', iSup_subtype']
    exact map_mem_iSup_iff G _ _ (fun x : S => hVG j G hG hj x.1) g
  · have e : ⨆ x ∈ Set.univ, V x = ⊤ := by
      rw [iSup_univ, eq_top_iff, ← htop]
      exact iSup_le fun x => le_iSup V x.1
    simp only [e]
    convert (hN CC 1 n L.w wt b).1
  · have hsp : ∀ T, Closed p (L.β 0) μ (fun x y => IsSubquotientOf Q.E (ThK L.w wt) y (sm (sK 1 CC) (cap La (V x)))
        (cap La (V x))) T → Spl (⨆ x ∈ {x : XX | x.1 ∈ T}, V x.1) (⨆ x ∉ {x : XX | x.1 ∈ T}, V x.1) := fun T hT => by
      have e : cap La (⊤ : Submodule (LeafSeriesFractionField 1 CC) (Fin n → LeafSeriesFractionField 1 CC)) = La := by simp [cap]
      have b1 := hBd ⊤
      have b2 := s3 ⊤
      rw [e] at b1 b2
      exact hI3 _ (hLB hOM hOCC hPU Q.k (LeafSeriesFractionField 1 CC) _ XX Q.E (EulerDerivationFractionField L.w) (ThK L.w wt) (sK 1 CC) La (fun x => V x.1) l _
        {x : XX | x.1 ∈ T} Q.der (der_euler L.w) hE (leibniz_euler_ThK L.w wt) sK_ne_zero hEs hSt b2 b1 (fun x => hVst x) hind htop
        hI1 fun x hx x' hx' y k1 k2 => hx' (hT x hx x' (Or.inr ⟨y, k1, k2⟩)))
    have n1 := fun x hx x' (k : Near (L.β 0) μ x x') => hS x hx x' (Or.inl k)
    have n2 := fun x hx x' (k : Near (L.β 0) μ x x') => hS' x hx x' (Or.inl k)
    simp only [hred2 S n1, hred2 S' n2,
      hred2 (S ∪ S') fun x hx x' k => hx.imp (fun q => n1 x q x' k) fun q => n2 x q x' k]
    exact nu_biSup_union hN L.w b (fun x : XX => V x.1) (fun x => hVst x) hind htop _ _
      (Set.disjoint_left.2 fun x k1 k2 => Set.disjoint_left.1 hdj k1 k2) (hsp S hS) (hsp S' hS')
  · have e : ⨆ x ∈ S, V x = ⊥ := eq_bot_iff.2 (iSup₂_le fun x hx => (hV0 x (hS x hx)).le)
    simp only [e]
    exact (hN CC 1 n L.w wt b).2.1

end
end AbsoluteGrothendieck.HolonomyTower.PlaneBlocks
