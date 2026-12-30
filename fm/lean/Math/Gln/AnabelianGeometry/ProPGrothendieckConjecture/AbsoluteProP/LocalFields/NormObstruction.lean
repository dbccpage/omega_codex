import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.DefectCoboundary
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.CharacterExtension

namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
variable {p : ℕ} [hp : Fact p.Prime]
theorem finite_quotient_subgroupOf_of_isOpen₃ {G D : Subgroup (G0 p)} (hG : IsOpen (G : Set (G0 p))) (h : G ≤ D) : Finite (D ⧸ G.subgroupOf D) := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 (D.isClosed_of_isOpen (Subgroup.isOpen_mono h hG)).isCompact
  exact Subgroup.quotient_finite_of_isOpen _ (hG.preimage continuous_subtype_val)
theorem nm_multiplicative_and_fx_nm {G D : Subgroup (G0 p)} (hG : IsOpen (G : Set (G0 p))) (h : G ≤ D) : (∀ y z, nm G D (y * z) = nm G D y * nm G D z) ∧ (∀ z n, nm G D (z ^ n) = nm G D z ^ n) ∧ ∀ z, IsFixedBySubgroup₅ G z → IsFixedBySubgroup₅ D (nm G D z) := by
  have := finite_quotient_subgroupOf_of_isOpen₃ hG h
  have := Fintype.ofFinite (D ⧸ G.subgroupOf D)
  simp only [nm, finprod_eq_prod_of_fintype]
  refine ⟨fun y z => by simp [Finset.prod_mul_distrib], fun z n => by simp [Finset.prod_pow], fun z f d m => ?_⟩
  rw [map_prod]
  refine Fintype.prod_equiv (MulAction.toPerm (⟨d, m⟩ : D)) _ _ fun c => ?_
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul (G.subgroupOf D) (⟨d, m⟩ * c.out)
  have : (((⟨d, m⟩ : D) * c.out : D) : D ⧸ G.subgroupOf D) = (⟨d, m⟩ : D) • c := MulAction.Quotient.mk_smul_out _ (⟨d, m⟩ : D) c
  rw [MulAction.toPerm_apply, ← this, e]
  exact (congrArg (fun w => d (c.out.1 w)) (f _ k.2)).symm
theorem exists_continuous_section_of_projective (l1 : L1) (l4 : L4) (bu : BU) {G : Subgroup (G0 p)} (hG : IsOpen (G : Set (G0 p))) {E : Type} [Group E] [TopologicalSpace E] {N : Subgroup G} (cN : IsClosed (N : Set G))
    (hN : ∀ n ∈ N, n.1 ∈ WildInertia₂ p) (π : G →* E) (c : Continuous π) (pj : ProjectiveWithCharacterBasis (N.map π) p) : ∃ σ : N.map π →* G, Continuous σ ∧ ∀ u, σ u ∈ N ∧ π (σ u) = u := by
  have : CompactSpace G := isCompact_iff_compactSpace.1 (G.isClosed_of_isOpen hG).isCompact
  have : CompactSpace N := isCompact_iff_compactSpace.1 cN.isCompact
  obtain ⟨σ, a, b⟩ := pj N (π.comp N.subtype) (by
    have := ((bu p N ⊤ isClosed_univ).2.2.2.2.2.2 _ (G.subtype.comp N.subtype) (continuous_subtype_val.comp continuous_subtype_val)).1
    refine (Subgroup.map_eq_bot_iff_of_injective (f := G.subtype.comp N.subtype) _ (G.subtype_injective.comp N.subtype_injective)).1
      (eq_bot_iff.2 (this ▸ l4 p ▸ ((bu p _ _ ((l1 p).2.2.2.2 (WildInertia₂ p) (by simp)).2).2.2.2.2.1 _ ?_).1))
    rintro _ ⟨t, -, rfl⟩
    exact hN _ t.2) (c.comp continuous_subtype_val) (by rw [MonoidHom.range_comp, Subgroup.range_subtype])
  exact ⟨N.subtype.comp σ, continuous_subtype_val.comp a, fun u => ⟨(σ u).2, b u⟩⟩
theorem liftingObstruction_of (l1 : L1) (l4 : L4) (bu : BU) (_ : TM) (o2 : O2) (o3 : O3) (rc : NormOneSymbolStatement) (lf : LF) : LiftingObstruction := by
  intro p hp G hG D hD hW E S _ _ _ _ Γ π κ c hΓ ba eq pj
  have o3 := o3 p G hG D hD hW E S Γ π κ c hΓ ba eq
  subst hΓ
  obtain ⟨nN, kN, ⟨m, hm⟩, ex, -⟩ := o2 p G hG D hD hW
  have cN := isClosed_wildInertia_inf_proPResidual (G := G) l1 bu (Subgroup.isOpen_mono hD hG)
  obtain ⟨σ, c', hσ⟩ := exists_continuous_section_of_projective l1 l4 bu hG cN (fun n h => h.1) π c pj
  refine ⟨2 + m, fun π' c₁ h1 h2 => ?_⟩
  have mm := fun g => f3_le _ _ (f3_le _ _ (h1 g).1)
  refine exists_aut_of_defect_coboundary l1 l4 bu lf hG cN (fun n h => ⟨h.1, kN h⟩) π π' c c₁ σ c' hσ _ rfl (fun g => ⟨_, mm g⟩) (fun g => ⟨rfl, f3_le _ _ (h1 g).1⟩) fun f hf => ?_
  obtain ⟨n, θ, t1, t2⟩ := o3 σ _ f c' hσ rfl hf
  obtain ⟨-, n2, n3⟩ := nm_multiplicative_and_fx_nm hG hD
  have : ∀ a, ∃ b : G → (Qb p)ˣ, IsLocallyConstant b ∧ ∀ x y, b (x * y) = b x * x • b y * (x • κ a (n + 2) (π' y * (π y)⁻¹)) ^ (θ a x).toAdd.val := fun a => by
    obtain ⟨α, a1, a2⟩ := h2 a (n + 2 + m)
    obtain ⟨θ', b1, b2⟩ := ex n (θ a) (t1 a).1 (t1 a).2
    have fx : IsFixedBySubgroup₅ G (α.1 ^ p ^ n) := fun g h => by
      have := compatibleSystem_add_pow_eq ba a (2 + m) n (mm ⟨g, h⟩)
      rw [(h1 _).2, show 2 + m + n = n + 2 + m by ring, a2, div_pow, div_eq_one, ← smul_pow'] at this
      exact congrArg Units.val this
    have e : ((α ^ p ^ m : (Qb p)ˣ) : Qb p) ^ p ^ n = (α.1 ^ p ^ n) ^ p ^ m := by rw [Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul, mul_comm]
    obtain ⟨b, c1, c2⟩ := rc p G hG D hD n θ' (α ^ p ^ m) b1 (fun g h => by rw [e, map_pow, fx g h])
      (by rw [e, n2]; exact hm _ (2 + m) (n3 _ fx) (by rw [← n2, ← pow_mul, ← pow_add, ← add_assoc, a1]))
    exact ⟨b, c1, fun x y => by rw [c2, b2 x _ rfl, ← compatibleSystem_add_pow_eq ba a (n + 2) m (mm y), a2, div_pow, ← smul_pow' y]⟩
  choose b c1 c2 using this
  refine ⟨fun g => ∏ a, b a g, (IsLocallyConstant.iff_eventually_eq _).2 fun g => (Filter.eventually_all.2 fun a => (c1 a).eventually_eq g).mono fun h e => Finset.prod_congr rfl fun a _ => e a, fun x y => ?_⟩
  rw [o3_D, t2 x ⟨_, mm y⟩ _ (h1 y).1 rfl, Finset.smul_prod', ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ => c2 a x y
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
