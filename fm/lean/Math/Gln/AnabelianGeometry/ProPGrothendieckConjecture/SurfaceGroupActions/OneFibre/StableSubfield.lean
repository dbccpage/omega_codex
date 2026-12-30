import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.ActionRestriction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Descent.Lift

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
theorem ideal_eq_top_of_sum_mul_sub_eq_one {K N N' : Type} [Field K] [Field N] [Field N'] [Algebra K N] [Algebra K N'] {d : ℕ} (f : N →ₐ[K] N') (t : Fin d → N)
    (s : N ≃ₐ[K] N) (s' : N' → N') (hs : ∀ z, f (s z) = s' (f z)) (ht : ∀ i, s (t i) = t i) (D : Set N') (hD : ∀ z ∈ D, z ∈ Set.range f ∧ z ∈ CoordinateIntegralClosure K (f ∘ t))
    {n : ℕ} (a y : Fin n → N') (h : ∀ l, a l ∈ D ∧ y l ∈ D) (e : ∑ l, a l * (s' (y l) - y l) = 1) (m : Ideal (CoordinateIntegralClosure K t))
    (hm : ∀ y z : CoordinateIntegralClosure K t, z.1 = s y → z - y ∈ m) : m = ⊤ := by
  have : ∀ z ∈ D, ∃ w : CoordinateIntegralClosure K t, f w = z := fun z hz => by
    obtain ⟨⟨w, rfl⟩, h⟩ := hD z hz
    exact ⟨⟨w, mem_integralElements_of_map_mem f (fun _ => rfl) h⟩, rfl⟩
  choose a' ha using fun l => this _ (h l).1
  choose y' hy using fun l => this _ (h l).2
  let v : Fin n → CoordinateIntegralClosure K t := fun l => ⟨s (y' l), map_mem_integralElements_of_eq (RingHom.id _) s.toRingEquiv.toRingHom s.commutes ht (y' l).2⟩
  have : ∑ l, a' l * (v l - y' l) = 1 := Subtype.ext (f.toRingHom.injective (by simp [v, hs, ha, hy, e]))
  rw [Ideal.eq_top_iff_one, ← this]
  exact m.sum_mem fun l _ => m.mul_mem_left _ (hm _ _ rfl)
theorem exists_algEquiv_extension_fixing_finset {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {E : Type} [Group E] [TopologicalSpace E] {j : Y.Q →* E} {κ : E →* MulAut Y.Q} (W : Ba Y E j κ)
    (D : Set W.N) (hDe : ∀ e, (∃ q, κ e = MulAut.conj q) ∨ ∃ (n : ℕ) (a y : Fin n → W.N), (∀ l, a l ∈ D ∧ y l ∈ D) ∧ ∑ l, a l * (W.Φ e (y l) - y l) = 1)
    (K₀ : Subfield W.K) (hK : Countable K₀) (hcl : ∀ y : W.K, IsAlgebraic K₀ y → ∃ z, algebraMap K₀ W.K z = y) (C : Set W.k)
    (hA : ∀ a ∈ C ∪ Set.range fun i => W.x (tA W.K W.t i), a ∈ algebraicClosure K₀ W.k) (N₀ : IntermediateField K₀ W.N)
    (hDN : D ∪ (Set.range W.t ∪ W.S) ⊆ N₀) (hD0 : ∀ z ∈ D, z ∈ CoordinateIntegralClosure K₀ W.t)
    (hN0 : ∀ z ∈ N₀, (∀ e, W.Φ e z ∈ N₀) ∧ IsAlgebraic (adjoin K₀ (Set.range W.t)) z ∧ ((∀ e, W.Φ e z = z) → z ∈ adjoin K₀ (Set.range W.t ∪ W.S))) :
    ∃ (W₀ : Ba Y E j κ) (f : W₀.N →+* W.N) (_ : W₀.K →+* W.K) (ι : W₀.k →+* W.k) (u : CoordinateIntegralClosure W₀.K W₀.t → CoordinateIntegralClosure W.K W.t), Countable W₀.K ∧ (∀ a ∈ C, a ∈ ι.range) ∧
      (∀ e z, f (W₀.Φ e z) = W.Φ e (f z)) ∧ (∀ y, (u y).1 = f y ∧ ι (W₀.x y) = W.x (u y)) ∧ ∀ c : Finset W.k, ∃ c₀ : Finset W₀.k,
        ∀ σ₀ : W₀.k ≃ₐ[W₀.K] W₀.k, (∀ x ∈ c₀, σ₀ x = x) → ∃ σ : W.k ≃ₐ[W.K] W.k, (∀ x ∈ c, σ x = x) ∧ ∀ x, σ (ι x) = ι (σ₀ x) := by
  classical
  have : CharZero W.K := (algebraMap W.K W.k).charZero
  have : IsAlgClosure K₀ (algebraicClosure K₀ W.k) := algebraicClosure.isAlgClosure K₀ W.k
  have hk : IsAlgClosed (algebraicClosure K₀ W.k) := IsAlgClosure.isAlgClosed K₀
  let t₀ : Fin W.d → N₀ := fun i => ⟨W.t i, hDN (Or.inr (Or.inl ⟨i, rfl⟩))⟩
  let S₀ : Finset N₀ := W.S.preimage (↑) Subtype.val_injective.injOn
  have eS : N₀.val '' (Set.range t₀ ∪ S₀) = Set.range W.t ∪ W.S := by
    ext z
    constructor
    · rintro ⟨y, ⟨i, rfl⟩ | hy, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr (Finset.mem_preimage.1 hy)
    · rintro (⟨i, rfl⟩ | hz)
      · exact ⟨t₀ i, Or.inl ⟨i, rfl⟩, rfl⟩
      · exact ⟨⟨z, hDN (Or.inr (Or.inr hz))⟩, Or.inr (Finset.mem_preimage.2 hz), rfl⟩
  have eA : ∀ z : N₀, z ∈ adjoin K₀ (Set.range t₀ ∪ S₀) ↔ z.1 ∈ adjoin K₀ (Set.range W.t ∪ W.S) := fun z => by
    rw [← eS, ← adjoin_map]
    exact ⟨fun h => ⟨z, h, rfl⟩, fun ⟨y, h, e⟩ => (Subtype.ext e : y = z) ▸ h⟩
  let Φ₀ := restrictActionToSubfield W.Φ N₀ fun z hz => (hN0 z hz).1
  have hΦ : ∀ e z, (Φ₀ e z : W.N) = W.Φ e z := fun _ _ => rfl
  have hu : ∀ z : N₀, z ∈ CoordinateIntegralClosure K₀ t₀ → N₀.val.toRingHom z ∈ CoordinateIntegralClosure W.K W.t := fun z hz =>
    map_mem_integralElements_of_eq (t := t₀) (t' := W.t) K₀.subtype N₀.val.toRingHom (fun _ => rfl) (fun _ => rfl) hz
  let u : CoordinateIntegralClosure K₀ t₀ →+* CoordinateIntegralClosure W.K W.t := (N₀.val.toRingHom.comp (CoordinateIntegralClosure K₀ t₀).val.toRingHom).codRestrict (CoordinateIntegralClosure W.K W.t) fun z => hu z.1 z.2
  let φ : CoordinateIntegralClosure K₀ t₀ →ₐ[K₀] W.k := { W.x.toRingHom.comp u with commutes' := fun a => W.x.commutes a.1 }
  have hφ : ∀ z, φ z ∈ algebraicClosure K₀ W.k := algHom_mem_algebraicClosure_of_generators φ fun i => hA _ (Or.inr ⟨i, rfl⟩)
  have ht : ∀ e i, W.Φ e (W.t i) = W.t i := fun e i => (W.fix _).2 (subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)) e
  let W₀ : Ba Y E j κ :=
    { K := K₀, k := algebraicClosure K₀ W.k, N := N₀, Φ := Φ₀, d := W.d, t := t₀, S := S₀
      x := φ.codRestrict (algebraicClosure K₀ W.k).toSubalgebra hφ
      tb := isTranscendenceBasis_of_comp_algebraicIndependent N₀.val (W.tb.1.restrictScalars Subtype.val_injective) fun z => (hN0 z z.2).2.1
      fix := fun z => by
        rw [eA]
        refine ⟨fun h => (hN0 z z.2).2.2 fun e => congrArg Subtype.val (h e), fun h e => Subtype.ext ((W.fix _).2 ?_ e)⟩
        exact (adjoin_le_iff (T := (adjoin W.K (Set.range W.t ∪ W.S)).restrictScalars K₀)).2 (subset_adjoin W.K _) h
      opn := fun z => by simpa only [Subtype.ext_iff, hΦ] using W.opn z.1
      trivialOnSurfaceGroup := fun q => AlgEquiv.ext fun z => Subtype.ext (by rw [hΦ, W.trivialOnSurfaceGroup]; rfl)
      un := fun m hm e he => (hDe e).resolve_right fun ⟨n, a, y, hay, hs⟩ => hm (ideal_eq_top_of_sum_mul_sub_eq_one N₀.val t₀ (Φ₀ e) (W.Φ e) (hΦ e)
        (fun i => Subtype.ext (ht e i)) D (fun z hz => ⟨⟨⟨z, hDN (Or.inl hz)⟩, rfl⟩, hD0 z hz⟩) a y hay hs m he) }
  exact ⟨W₀, N₀.val.toRingHom, K₀.subtype, algebraMap (algebraicClosure K₀ W.k) W.k, u, hK, fun a ha => ⟨⟨a, hA a (Or.inl ha)⟩, rfl⟩, hΦ,
    fun _ => ⟨rfl, rfl⟩, exists_algEquiv_lift_of_algebraicClosure (k := W.k) hcl⟩
theorem pointLifting_X2 : CountableDetectingSet → SubfieldOverSmallConstants → FieldOfDefinitionStatement → X2 := by
  intro hCT hSB hDF p _ Y E _ _ _ _ _ _ j κ W hj hi hκ hS T B ⟨hF, hB, c, hc⟩
  classical
  obtain ⟨D, hD, hDA, hDe⟩ := hCT p Y E j κ W hj hi hκ
  obtain ⟨c', hc', hN⟩ := hSB p Y E j κ W hj hi hκ D hD
  obtain ⟨C, hC⟩ := hDF p Y W.k T hF (emb p W.k W.K hS).1 B
  obtain ⟨K₀, hK, hcK, hcl, hA⟩ := exists_countable_relatively_closed_subfield c' hc' (C ∪ Set.range fun i => W.x (tA W.K W.t i))
    (C.countable_toSet.union (Set.countable_range _))
  obtain ⟨N₀, hDN, hD0, hN0⟩ := hN K₀ hcK
  obtain ⟨W₀, f, g₀, ι, u, hK₀, hι, hΦ, hu, hl⟩ := exists_algEquiv_extension_fixing_finset W D hDe K₀ hK hcl C hA N₀ hDN (fun z hz => hD0 z hz (hDA z hz)) hN0
  obtain ⟨T₀, J, hE, hF₀, hBJ, hτ⟩ := hC W₀.k ι hι
  obtain ⟨c₀, hc₀⟩ := hl c
  obtain ⟨F, _, _, hFG, ⟨g⟩⟩ := hS
  refine ⟨W₀, f, T₀, B.preimage J J.injective.injOn, hK₀, ⟨F, _, _, hFG, ⟨g.comp g₀⟩⟩, ⟨hF₀, ?_, c₀, fun σ₀ h₀ => ?_⟩, hΦ⟩
  · obtain ⟨-, -, h3, h4, -⟩ := glu_holds₂ _ _ _ _ T₀ T₀ T T J J hE hE
    ext z
    refine (h3 _ z).symm.trans (Iff.trans ?_ (h3 _ z))
    rw [← h4 ⊤ isOpen_univ, ← hB]
    refine (congrArg (J z ∈ ·) ((adjoin_image_adjoin_eq_adjoin_image _ J hE.cst _).trans ?_)).to_iff
    rw [Finset.coe_preimage, Set.image_preimage_eq_of_subset fun y hy => hBJ y hy]
  · obtain ⟨σ, hσ, hr⟩ := hc₀ σ₀ h₀
    obtain ⟨e, τ, h1, h2⟩ := hc σ hσ
    obtain ⟨τ₀, h3, h4⟩ := hτ σ₀.toRingEquiv σ.toRingEquiv τ (κ e) (fun a => (hr a).symm) ⟨h2.1, h2.2.1, by simp⟩
    refine ⟨e, τ₀, fun y z h => ι.injective ?_, h3.1, h3.2.1, fun z hz => J.injective ((h4 z).trans (h2.2.2 _ (Finset.mem_preimage.1 hz)))⟩
    rw [← hr, (hu z).2, (hu y).2]
    exact h1 _ _ (by rw [(hu z).1, (hu y).1, h, hΦ])
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
