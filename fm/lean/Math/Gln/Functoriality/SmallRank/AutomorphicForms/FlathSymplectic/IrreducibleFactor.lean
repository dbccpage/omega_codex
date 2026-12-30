import Gln.Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.Lemmas
import Gln.Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.SchurOrthogonality
open MeasureTheory Filter Topology
open scoped InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer
namespace GlobalFlathSymplectic
variable {H G : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
theorem gelfandGraevPiatetskiShapiro_finiteDimensional_stable (π : UnitaryContinuousRep H) (L : Submodule ℂ π.E) [FiniteDimensional ℂ L] (h0 : L ≠ ⊥)
    (hB : ∀ B : π.E →L[ℂ] π.E, (∀ g y, B (π.ρ g y) = π.ρ g (B y)) → ∀ y ∈ L, B y ∈ L) : ∃ V, π.IrrSub V := by
  classical
  have ex : ∃ k, ∃ V, π.IsClosedInvariant V ∧ V ⊓ L ≠ ⊥ ∧ Module.finrank ℂ (V ⊓ L : Submodule ℂ π.E) = k :=
    ⟨_, ⊤, ⟨isClosed_univ, fun _ _ _ => trivial⟩, by simpa using h0, rfl⟩
  obtain ⟨V, hV, V0, Vk⟩ := Nat.find_spec ex
  have mn : ∀ V' ≤ V, π.IsClosedInvariant V' → V' ⊓ L ≠ ⊥ → V' ⊓ L = V ⊓ L := fun V' le h h0 =>
    have := Submodule.finiteDimensional_of_le (inf_le_right : V ⊓ L ≤ L)
    Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ le) (Vk ▸ Nat.find_min' ex ⟨V', h, h0, rfl⟩)
  obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff _).1 V0
  have cV := UnitaryContinuousRep.cyc_le hV hv.1
  refine ⟨π.cyc v, π.cyc_ci v, (Submodule.ne_bot_iff _).2 ⟨v, π.mem_cyc v, v0⟩, fun V' le h => ?_⟩
  have := h.hop
  by_cases z : V'.starProjection v = 0
  · have := (UnitaryContinuousRep.cyc_le h.orth ((Submodule.starProjection_apply_eq_zero_iff _).1 z))
    exact .inl (eq_bot_iff.2 ((le_inf le_rfl (le.trans this)).trans (V'.inf_orthogonal_eq_bot).le))
  · have := mn V' (le.trans cV) h ((Submodule.ne_bot_iff _).2 ⟨_, ⟨V'.starProjection_apply_mem v,
      hB _ h.proj v hv.2⟩, z⟩)
    exact .inr (le_antisymm le (UnitaryContinuousRep.cyc_le h (this.ge hv).1))
theorem ex_kf [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] (σ : URep H)
    (K : Subgroup H) (hK : IsCompact (K : Set H)) : ∃ u, u ≠ 0 ∧ σ.IsKFiniteVector K u := by
  borelize H
  have := σ.nontriv
  obtain ⟨u, a, b⟩ := (WhittakerFunctionals.dense_kFinite_vectors σ K hK).inter_open_nonempty {0}ᶜ isOpen_compl_singleton
    (Set.nonempty_compl.2 (Set.singleton_ne_univ 0))
  exact ⟨u, a, b⟩
theorem ex_fd (π : UnitaryContinuousRep G) {x} (x0 : x ≠ 0) (h : IsKFiniteVector₂ π Set.univ x) :
    ∃ A : URep G, FiniteDimensional ℂ A.E ∧ BoundedIntertwiners A π (MonoidHom.id G) ≠ ⊥ := by
  set U := Submodule.span ℂ ((fun k => π.ρ k x) '' Set.univ)
  have : FiniteDimensional ℂ U := h
  have ci : π.IsClosedInvariant U := ⟨U.closed_of_finiteDimensional, fun g => (Submodule.span_le (p := U.comap (π.L g).toLinearMap)).2 (by
    rintro _ ⟨k, -, rfl⟩; exact Submodule.subset_span ⟨g * k, trivial, π.mul _ _ _⟩)⟩
  have : Nontrivial U := ⟨⟨x, Submodule.subset_span ⟨1, trivial, π.one x⟩⟩, 0, fun e => x0 (congrArg Subtype.val e)⟩
  obtain ⟨V, hV⟩ := gelfandGraevPiatetskiShapiro_finiteDimensional_stable (π.sub ci) ⊤ top_ne_bot fun _ _ _ _ => trivial
  refine ⟨hV.irreducibleSubrep, inferInstance, (Submodule.ne_bot_iff _).2
    ⟨U.subtypeL ∘L V.subtypeL, fun g u => rfl, fun e => hV.2.1 (eq_bot_iff.2 fun v hv => ?_)⟩⟩
  have := DFunLike.congr_fun e ⟨v, hv⟩
  exact Subtype.ext this
theorem factor2 {G1 K2 : Type} [Group G1] [TopologicalSpace G1] [IsTopologicalGroup G1] [LocallyCompactSpace G1]
    [T2Space G1] [SecondCountableTopology G1] [Group K2] [TopologicalSpace K2] [IsTopologicalGroup K2] [CompactSpace K2]
    [T2Space K2] [SecondCountableTopology K2] (V : URep (G1 × K2)) (K1 : Subgroup G1) (hK : IsCompact (K1 : Set G1)) :
    ∃ (B : URep G1) (T : B.E →L[ℂ] V.E) (b : B.E), T ∈ BoundedIntertwiners B (ur V) (MonoidHom.inl _ _) ∧ T b ≠ 0 ∧
      IsKFiniteVector₂ (ur V) (K1 ×ˢ Set.univ) (T b) := by
  have c2 : Continuous (MonoidHom.inr G1 K2) := Continuous.prodMk_right 1
  obtain ⟨x, x0, hx⟩ := ex_kf V ((⊥ : Subgroup G1).prod ⊤) (isCompact_singleton.prod isCompact_univ)
  obtain ⟨A, fd, hA⟩ := ex_fd ((ur V).comp _ c2) x0 (IsKFiniteVector₂.map (π := ur V) (π' := (ur V).comp _ c2) hx LinearMap.id
    fun k _ => ⟨(1, k), ⟨rfl, trivial⟩, rfl⟩)
  obtain ⟨B, Φ, h1, h2⟩ := multiplicitySpaceIrreducible_holds K2 G1 (MonoidHom.inr _ _) (MonoidHom.inl _ _)
    ⟨c2, Continuous.prodMk_left 1, fun a b => by simp, fun h => ⟨h.2, h.1, by simp⟩⟩ V A
    (show BoundedIntertwiners A (ur V) (MonoidHom.inr G1 K2) ≠ ⊥ from hA)
  have := A.nontriv
  obtain ⟨a, a0⟩ := exists_ne (0 : A.E)
  obtain ⟨b, b0, hb⟩ := ex_kf B K1 hK
  let β : B.E →ₗ[ℂ] A.E →ₗ[ℂ] V.E := LinearMap.mk₂ ℂ (fun b a => (Φ b).1 a) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => map_add _ _ _) fun _ _ _ => map_smul _ _ _
  have nm : ∀ b, ‖(Φ b).1 a‖ = ‖a‖ * ‖b‖ := fun b => by
    have := congrArg norm (h2 b b a a)
    simp only [inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, norm_algebraMap', norm_norm] at this
    rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero, this]; ring
  refine ⟨B, (β.flip a).mkContinuous ‖a‖ fun b => (nm b).le, b, fun g u => h1 g u a, fun e => ?_, ?_⟩
  · have := nm b
    rw [show (Φ b).1 a = 0 from e, norm_zero, eq_comm, mul_eq_zero, norm_eq_zero, norm_eq_zero] at this
    exact this.elim a0 b0
  · set W := Submodule.span ℂ ((fun k => B.ρ k b) '' K1)
    have : FiniteDimensional ℂ W := hb
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (TensorProduct.lift (β ∘ₗ W.subtype)))
      (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨(⟨_, Submodule.subset_span ⟨k.1, hk.1, rfl⟩⟩ : W) ⊗ₜ A.ρ k.2 a, ?_⟩
    show (Φ (B.ρ k.1 b)).1 (A.ρ k.2 a) = V.ρ k ((Φ b).1 a)
    rw [h1, (Φ b).2, ← (ur V).mul]; simp
theorem factor {G1 : Type} [Group G1] [TopologicalSpace G1] [IsTopologicalGroup G1] [LocallyCompactSpace G1]
    [T2Space G1] [SecondCountableTopology G1] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [SecondCountableTopology H] {K : Subgroup H} (cK : IsCompact (K : Set H)) (ad : Adm H K) (E : URep H)
    (j1 : G1 →* H) (c1 : Continuous j1) (K1 : Subgroup G1) (hK : IsCompact (K1 : Set G1)) (K2 : Subgroup H)
    (hK2 : IsCompact (K2 : Set H)) (cm : ∀ a (b : K2), Commute (j1 a) (K2.subtype b))
    (hs : ∀ k ∈ K, ∃ a ∈ K1, ∃ b ∈ K2, k = j1 a * b) :
    ∃ (B : URep G1) (T : B.E →L[ℂ] E.E) (b : B.E), T ∈ BoundedIntertwiners B (ur E) j1 ∧ T b ≠ 0 ∧ IsKFiniteVector₂ (ur E) K (T b) := by
  have := isCompact_iff_compactSpace.1 hK2
  let p := j1.noncommCoprod K2.subtype cm
  have pc : Continuous p := (c1.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  obtain ⟨u, u0, hu⟩ := ex_kf E K cK
  obtain ⟨W, fd, hW⟩ := (ad E).2.2 u hu
  let L := Submodule.span ℂ {y | ∃ c : E.E →L[ℂ] E.E, (∀ k ∈ K, ∀ x, c (E.ρ k x) = E.ρ k (c x)) ∧ y = c u}
  have : FiniteDimensional ℂ L := Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.2 (by
    rintro _ ⟨c, hc, rfl⟩; exact hW c hc))
  obtain ⟨V, hV⟩ := gelfandGraevPiatetskiShapiro_finiteDimensional_stable ((ur E).comp p pc) L ((Submodule.ne_bot_iff _).2
    ⟨u, Submodule.subset_span ⟨1, fun _ _ _ => rfl, rfl⟩, u0⟩) fun B hB =>
    (Submodule.span_le (p := L.comap B.toLinearMap)).2 (by
      rintro _ ⟨c, hc, rfl⟩
      refine Submodule.subset_span ⟨B ∘L c, fun k hk x => (congrArg B (hc k hk x)).trans ?_, rfl⟩
      obtain ⟨a, -, b, hb, rfl⟩ := hs k hk
      exact hB (a, ⟨b, hb⟩) _)
  obtain ⟨B, T, b, h1, h2, h3⟩ := factor2 hV.irreducibleSubrep K1 hK
  refine ⟨B, V.subtypeL ∘L T, b, fun g u => (congrArg Subtype.val (h1 g u)).trans ?_, fun e => h2 (Subtype.ext e),
    h3.map (π' := ur E) V.subtype fun k hk => ?_⟩
  · show E.ρ (j1 g * 1) _ = _
    rw [mul_one]; rfl
  · obtain ⟨a, ha, b, hb, rfl⟩ := hs k hk
    exact ⟨(a, ⟨b, hb⟩), ⟨ha, trivial⟩, rfl⟩
end GlobalFlathSymplectic
end LocalHarmonicAnalysis
