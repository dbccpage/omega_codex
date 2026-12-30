import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Defs
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Statements
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top.CocompactCochainFiniteness
section gen
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]

theorem neg_anti {U V : Set (S × D)} (h : U ⊆ V) (q : ℕ) : neg Λ Γ V q ≤ neg Λ Γ U q :=
  fun _ hf => ⟨hf.1, fun p hp => hf.2 p (h hp)⟩

theorem coboundaries_mono₂ {P Q : Fam S D Λ} (h : ∀ q, P q ≤ Q q) (q : ℕ) : coboundaryFamily₂ P q ≤ coboundaryFamily₂ Q q := by
  cases q with
  | zero => exact bot_le
  | succ q => exact Submodule.map_mono (h q)

theorem neg_le_cpt {C : Set (S × D)} (hC : Cpc C) (q : ℕ) :
    neg Λ Γ (sat Γ C)ᶜ q ≤ cpt Λ Γ (Set.univ : Set (S × D)) q :=
  le_iSup₂_of_le (f := fun C (_ : C ∈ {C : Set (S × D) | Cpc C ∧ C ⊆ Set.univ}) => neg Λ Γ (sat Γ C)ᶜ q)
    C ⟨hC, Set.subset_univ _⟩ le_rfl

theorem compactModLattice_union {C C' : Set (S × D)} (h : Cpc C) (h' : Cpc C') : Cpc (C ∪ C') :=
  ⟨by rw [Set.image_union]; exact h.1.union h'.1, fun σ => h.2 σ |>.union (h'.2 σ)⟩

theorem sat_sub {C C' : Set (S × D)} (h : C ⊆ C') : sat Γ C ⊆ sat Γ C' :=
  fun _ ⟨γ, hγ⟩ => ⟨γ, h hγ⟩

theorem cpt_support {q : ℕ} {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ cpt Λ Γ (Set.univ : Set (S × D)) q) :
    ∃ C, Cpc C ∧ c ∈ neg Λ Γ (sat Γ C)ᶜ q := by
  let N : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q) :=
    { carrier := {c | ∃ C, Cpc C ∧ c ∈ neg Λ Γ (sat Γ C)ᶜ q}
      add_mem' := fun {a b} ⟨C, hC, ha⟩ ⟨C', hC', hb⟩ => ⟨C ∪ C', compactModLattice_union hC hC',
        add_mem (neg_anti (Set.compl_subset_compl.2 (sat_sub Set.subset_union_left)) q ha)
          (neg_anti (Set.compl_subset_compl.2 (sat_sub Set.subset_union_right)) q hb)⟩
      zero_mem' := ⟨∅, ⟨by simp, by simp⟩, zero_mem _⟩
      smul_mem' := fun r a ⟨C, hC, ha⟩ => ⟨C, hC, Submodule.smul_mem _ r ha⟩ }
  have h : cpt Λ Γ (Set.univ : Set (S × D)) q ≤ N := iSup₂_le fun C hC f hf => ⟨C, hC.1, hf⟩
  exact h hc

theorem exists_nbhd [ContinuousConstSMul Γ D] [WeaklyLocallyCompactSpace D] {C : Set (S × D)} (hC : Cpc C) :
    ∃ C' W : Set (S × D), Cpc C' ∧ IsFibrewiseOpen W ∧ sat Γ C ⊆ W ∧ W ⊆ sat Γ C' := by
  choose K hK hsub using fun σ => exists_compact_superset (hC.2 σ)
  let A : Set S := Prod.fst '' C
  refine ⟨{p | p.1 ∈ A ∧ p.2 ∈ K p.1}, sat Γ {p | p.1 ∈ A ∧ p.2 ∈ interior (K p.1)}, ⟨?_, fun σ => ?_⟩, fun σ => ?_, ?_, ?_⟩
  · exact hC.1.subset (by rintro _ ⟨p, hp, rfl⟩; exact hp.1)
  · by_cases h : σ ∈ A
    · simpa [h] using hK σ
    · simp [h]
  · have : {x | (σ, x) ∈ sat Γ {p : S × D | p.1 ∈ A ∧ p.2 ∈ interior (K p.1)}} =
        ⋃ γ : Γ, {x | γ • σ ∈ A ∧ γ • x ∈ interior (K (γ • σ))} := by
      ext x; simp [sat]
    rw [this]
    refine isOpen_iUnion fun γ => ?_
    by_cases h : γ • σ ∈ A
    · have hh : {x : D | γ • σ ∈ A ∧ γ • x ∈ interior (K (γ • σ))} = (fun x => γ • x) ⁻¹' interior (K (γ • σ)) := by
        ext x; simp [h]
      rw [hh]; exact isOpen_interior.preimage (continuous_const_smul γ)
    · simp [h]
  · rintro p ⟨γ, hγ⟩
    exact ⟨γ, ⟨_, hγ, rfl⟩, hsub _ (show ((γ • p).1, (γ • p).2) ∈ C from hγ)⟩
  · rintro p ⟨γ, h1, h2⟩
    exact ⟨γ, h1, interior_subset h2⟩
end gen
theorem fin_of_span {R M : Type} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    (Z B : Submodule R M) (F : Finset M) (h : Z ≤ Submodule.span R (F : Set M) ⊔ B) :
    Module.Finite R (Z ⧸ B.comap Z.subtype) := by
  let N := (Submodule.span R (F : Set M)).map B.mkQ
  have hN : IsNoetherian R N :=
    isNoetherian_of_fg_of_noetherian N ((Submodule.fg_span F.finite_toSet).map _)
  let φ : (Z ⧸ B.comap Z.subtype) →ₗ[R] M ⧸ B := Submodule.mapQ _ _ Z.subtype le_rfl
  have hr : ∀ x, φ x ∈ N := by
    intro x
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (h z.2)
    refine ⟨a, ha, ?_⟩
    have : (z : M) - a ∈ B := by rw [← hab]; simpa using hb
    exact ((Submodule.Quotient.eq B).2 this).symm
  refine Module.Finite.of_injective (φ.codRestrict N hr) fun x y hxy => ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  have : (x : M) - y ∈ B := (Submodule.Quotient.eq B).1 (congrArg Subtype.val hxy)
  exact (Submodule.Quotient.eq _).2 (by simpa using this)
end ArithmeticGroupCohomology.Top.CocompactCochainFiniteness
end
end
section
open Topology Filter
noncomputable section
namespace ArithmeticGroupCohomology.Top
namespace CocompactCochainFiniteness
theorem setB_mono {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ} (X : Geom ι K n)
    {a b : ℝ} (h : a ≤ b) : thinPart X a ⊆ thinPart X b :=
  fun _ ⟨ℓ, hℓ⟩ => ⟨ℓ, lt_of_lt_of_le hℓ h⟩

theorem core (hW : Wild) (hE : EpsSurj) (hN : GeometricDatumNice) {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢)
    (n : ℕ) (X : Geom ι K n) (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] (q : ℕ) :
    ∃ F : Finset (AlexanderSpanierCochain₂ (Cos ι K) X.D Λ q), cyc (cpt Λ Γ (Set.univ : Set (Cos ι K × X.D))) q ≤
      Submodule.span Λ (F : Set (AlexanderSpanierCochain₂ (Cos ι K) X.D Λ q)) ⊔ coboundaryFamily₂ (cpt Λ Γ (Set.univ : Set (Cos ι K × X.D))) q := by
  obtain ⟨hNi, -, h3, h4⟩ := hN Γ 𝒢 ι K n X
  obtain ⟨C₁, hC₁, hs₁⟩ := h4 1 one_pos
  obtain ⟨e⟩ := X.cell
  have : WeaklyLocallyCompactSpace X.D := e.isClosedEmbedding.weaklyLocallyCompactSpace
  obtain ⟨C', W, hC', hW', h1, h2⟩ := exists_nbhd (Γ := Γ) hC₁
  obtain ⟨F, hF⟩ := hW _ _ Λ Γ n hNi C₁ C' W hC₁ hC' hW' h1 h2 q
  refine ⟨F, fun c hc => ?_⟩
  obtain ⟨hcp, hck⟩ := Submodule.mem_inf.1 hc
  obtain ⟨C, hC, hcC⟩ := cpt_support hcp
  obtain ⟨ε, hε, hd⟩ := h3 C hC
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨C₂, hC₂, hs₂⟩ := h4 _ hε'
  have hsub : thinPart X (min ε 1) ⊆ (sat Γ C)ᶜ := fun p hp hpc =>
    Set.eq_empty_iff_forall_notMem.1 hd p ⟨hpc, setB_mono X (min_le_left _ _) hp⟩
  obtain ⟨c₁, hc₁, hd₁⟩ := hE Γ 𝒢 ι K n X Λ _ hε' (min_le_right _ _) q c
    (Submodule.mem_inf.2 ⟨neg_anti hsub q hcC, hck⟩)
  obtain ⟨hp₁, hk₁⟩ := Submodule.mem_inf.1 hc₁
  have h5 := hF c₁ (Submodule.mem_inf.2 ⟨neg_anti (Set.compl_subset_comm.1 hs₁) q hp₁, hk₁⟩)
  have a1 := coboundaries_mono₂ (fun q => neg_le_cpt (Λ := Λ) (Γ := Γ) hC' q) q
  have a2 := coboundaries_mono₂ (fun q => (neg_anti (Λ := Λ) (Γ := Γ) (Set.compl_subset_comm.1 hs₂) q).trans (neg_le_cpt hC₂ q)) q hd₁
  have := add_mem (sup_le_sup_left a1 _ h5) (Submodule.mem_sup_right a2)
  simpa using this
end CocompactCochainFiniteness
theorem rawFin_of (hW : Wild) (hE : EpsSurj) (hN : GeometricDatumNice) : CompactCohomologyFinite := by
  intro Γ 𝒢 _ _ ι K n X Λ _ _ q
  obtain ⟨F, hF⟩ := CocompactCochainFiniteness.core hW hE hN ι K n X Λ q
  exact CocompactCochainFiniteness.fin_of_span _ _ F hF
end ArithmeticGroupCohomology.Top
end
end
section
open Topology Filter CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.StratumCocycleAnnihilation
open ArithmeticGroupCohomology ArithmeticGroupCohomology.Top
variable {S S' D Λ Γ : Type} [CommRing Λ]

theorem kernelOperator_eq_sum (φ : S → S' → Λ) (h : ∀ σ, {τ | φ σ τ ≠ 0}.Finite) {q : ℕ} (f : AlexanderSpanierCochain₂ S' D Λ q) (σ : S)
    (x : Fin (q + 1) → D) : kernelOperator₂ φ f σ x = ∑ τ ∈ (h σ).toFinset, φ σ τ * f τ x := by
  refine finsum_eq_sum_of_support_subset _ fun τ hτ => ?_
  simp only [Function.mem_support] at hτ
  simpa using left_ne_zero_of_mul hτ

def kernelOperatorLinear₂ (φ : S → S' → Λ) (h : ∀ σ, {τ | φ σ τ ≠ 0}.Finite) (q : ℕ) : AlexanderSpanierCochain₂ S' D Λ q →ₗ[Λ] AlexanderSpanierCochain₂ S D Λ q where
  toFun := kernelOperator₂ φ
  map_add' f g := by funext σ x; simp [kernelOperator_eq_sum φ h, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by funext σ x; simp [kernelOperator_eq_sum φ h, Finset.mul_sum, mul_left_comm]

theorem kernelOperator_mem_invariants [Group Γ] [MulAction Γ S] [MulAction Γ S'] [MulAction Γ D] {φ : S → S' → Λ}
    (hi : ∀ (γ : Γ) σ τ, φ (γ • σ) (γ • τ) = φ σ τ) {q : ℕ} {f : AlexanderSpanierCochain₂ S' D Λ q} (hf : f ∈ invt Λ Γ q) :
    kernelOperator₂ φ f ∈ invt Λ Γ q := fun γ σ x => by
  show (∑ᶠ τ, φ (γ • σ) τ * f τ fun i => γ • x i) = ∑ᶠ τ, φ σ τ * f τ x
  rw [← finsum_comp_equiv (MulAction.toPerm γ)]
  exact finsum_congr fun τ => by
    show φ (γ • σ) (γ • τ) * f (γ • τ) (fun i => γ • x i) = _
    rw [hi, hf γ τ x]

theorem kernelOperator_mem_cocycles [Group Γ] [MulAction Γ S] [MulAction Γ S'] [MulAction Γ D] {φ : S → S' → Λ}
    (hi : ∀ (γ : Γ) σ τ, φ (γ • σ) (γ • τ) = φ σ τ) (h : ∀ σ, {τ | φ σ τ ≠ 0}.Finite) {q : ℕ}
    {c : AlexanderSpanierCochain₂ S' D Λ q} (hc : c ∈ cyc (invt Λ Γ) q) : kernelOperator₂ φ c ∈ cyc (invt Λ Γ) q := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hc
  refine Submodule.mem_inf.2 ⟨kernelOperator_mem_invariants hi h1, LinearMap.mem_ker.2 ?_⟩
  rw [(alg S S' D D Λ).2.2.2.2.2.2 φ q c h, LinearMap.mem_ker.1 h2]
  exact (kernelOperatorLinear₂ φ h (q + 1)).map_zero

theorem kernelOperator_mem_negligible₂ [Group Γ] [MulAction Γ S] [MulAction Γ D] [TopologicalSpace D] {φ : S → S → Λ}
    (h : IsKer Γ φ) {C : Set (S × D)} {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ neg Λ Γ (sat Γ C)ᶜ q) :
    kernelOperator₂ φ f ∈ neg Λ Γ (sat Γ {p : S × D | ∃ τ, φ p.1 τ ≠ 0 ∧ (τ, p.2) ∈ C})ᶜ q := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hf
  refine Submodule.mem_inf.2 ⟨kernelOperator_mem_invariants h.inv h1, fun p hp => ?_⟩
  have h3 : ∀ τ ∈ {τ | φ p.1 τ ≠ 0}, ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), f τ x = 0 := fun τ hτ =>
    h2 (τ, p.2) fun ⟨γ, hγ⟩ => hp ⟨γ, γ • τ, by
      show φ (γ • p.1) (γ • τ) ≠ 0
      rw [h.inv]; exact hτ, hγ⟩
  filter_upwards [(Filter.eventually_all_finite (h.row p.1)).2 h3] with x hx
  refine finsum_eq_zero_of_forall_eq_zero fun τ => ?_
  by_cases e : φ p.1 τ = 0
  · rw [e, zero_mul]
  · rw [hx τ e, mul_zero]

theorem kernelOperator_mem_compact [Group Γ] [MulAction Γ S] [MulAction Γ D] [TopologicalSpace D] {φ : S → S → Λ}
    (h : IsKer Γ φ) {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ cpt Λ Γ (Set.univ : Set (S × D)) q) :
    kernelOperator₂ φ f ∈ cpt Λ Γ (Set.univ : Set (S × D)) q := by
  have key : cpt Λ Γ (Set.univ : Set (S × D)) q ≤ (cpt Λ Γ Set.univ q).comap (kernelOperatorLinear₂ φ h.row q) := by
    refine iSup₂_le fun C hC f hf => ?_
    refine (le_iSup₂ (f := fun C (_ : C ∈ {C : Set (S × D) | Cpc C ∧ C ⊆ Set.univ}) => neg Λ Γ (sat Γ C)ᶜ q)
      {p : S × D | ∃ τ, φ p.1 τ ≠ 0 ∧ (τ, p.2) ∈ C} ⟨⟨?_, fun σ => ?_⟩, Set.subset_univ _⟩) (kernelOperator_mem_negligible₂ h hf)
    · refine (hC.1.1.biUnion fun τ _ => h.col τ).subset ?_
      rintro _ ⟨p, ⟨τ, h1, h2⟩, rfl⟩
      exact Set.mem_biUnion (⟨_, h2, rfl⟩ : τ ∈ Prod.fst '' C) h1
    · have e : {x : D | (σ, x) ∈ {p : S × D | ∃ τ, φ p.1 τ ≠ 0 ∧ (τ, p.2) ∈ C}} =
          ⋃ τ ∈ {τ | φ σ τ ≠ 0}, {x | (τ, x) ∈ C} := by
        ext x; simp
      rw [e]
      exact (h.row σ).isCompact_biUnion fun τ _ => hC.1.2 τ
  exact key hf

theorem kprod_inv [Group Γ] {Y : Type} [MulAction Γ Y] [MulAction Γ S] {φ : S → S → Λ}
    (h : IsKer Γ φ) (γ : Γ) (p p' : Y × S) : diagonalProductKernel Y φ (γ • p) (γ • p') = diagonalProductKernel Y φ p p' := by
  have e : (γ • p).1 = (γ • p').1 ↔ p.1 = p'.1 := (MulAction.injective γ).eq_iff
  simp only [diagonalProductKernel]
  by_cases c : p.1 = p'.1
  · rw [if_pos (e.2 c), if_pos c]; exact h.inv γ _ _
  · rw [if_neg (e.not.2 c), if_neg c]

theorem kprod_row [Group Γ] {Y : Type} [MulAction Γ S] {φ : S → S → Λ} (h : IsKer Γ φ) (p : Y × S) :
    {p' | diagonalProductKernel Y φ p p' ≠ 0}.Finite := by
  refine ((h.row p.2).image (Prod.mk p.1)).subset fun p' hp => ?_
  by_cases e : p.1 = p'.1
  · refine ⟨p'.2, ?_, by rw [e]⟩
    simpa [diagonalProductKernel, e] using hp
  · simp [diagonalProductKernel, e] at hp

theorem exists_F [Group Γ] [MulAction Γ S] {φ : S → S → Λ} (h : IsKer Γ φ) :
    ∃ F : Rep.ofMulAction Λ Γ S ⟶ Rep.ofMulAction Λ Γ S,
      ∀ τ σ, (F.hom (MonoidAlgebra.single τ (1 : Λ))).coeff σ = φ σ τ := by
  let col : S → S →₀ Λ := fun τ => Finsupp.onFinset (h.col τ).toFinset (fun σ => φ σ τ) (by simp)
  let L : MonoidAlgebra Λ S →ₗ[Λ] MonoidAlgebra Λ S := (MonoidAlgebra.coeffLinearEquiv Λ).symm.toLinearMap ∘ₗ
    Finsupp.linearCombination Λ col ∘ₗ (MonoidAlgebra.coeffLinearEquiv Λ).toLinearMap
  have hL : ∀ τ (c : Λ), L (MonoidAlgebra.single τ c) = MonoidAlgebra.ofCoeff (c • col τ) := fun τ c => by
    simp [L, Finsupp.linearCombination_single]
  have hI : ∀ (g : Γ) (v : MonoidAlgebra Λ S), L (Representation.ofMulAction Λ Γ S g v) =
      Representation.ofMulAction Λ Γ S g (L v) := by
    intro g v
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single τ c =>
      rw [Representation.ofMulAction_single, hL, hL]
      show MonoidAlgebra.ofCoeff (c • col (g • τ)) =
        MonoidAlgebra.ofCoeff (Finsupp.mapDomain (g • ·) (c • col τ))
      congr 1
      ext σ
      obtain ⟨s, rfl⟩ : ∃ s, σ = g • s := ⟨g⁻¹ • σ, by simp⟩
      rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective g)]
      simp [col, h.inv]
  have h1 : ∀ τ σ, (L (MonoidAlgebra.single τ (1 : Λ))).coeff σ = φ σ τ := fun τ σ => by
    rw [hL]; simp [col]
  exact ⟨Rep.ofHom ⟨L, fun g => LinearMap.ext fun v => hI g v⟩, h1⟩

theorem differential_kernelOperator_eq_zero {φ : S → S' → Λ} (h : ∀ σ, {τ | φ σ τ ≠ 0}.Finite) {q : ℕ} {c : AlexanderSpanierCochain₂ S' D Λ q}
    (hc : dif q c = 0) : dif q (kernelOperator₂ φ c) = 0 := by
  rw [(alg S S' D D Λ).2.2.2.2.2.2 φ q c h, hc]
  exact (kernelOperatorLinear₂ φ h (q + 1)).map_zero

theorem pull_invt [Group Γ] [MulAction Γ S] [MulAction Γ S'] [MulAction Γ D] {π : S' → S}
    (hπ : ∀ (γ : Γ) s, π (γ • s) = γ • π s) {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ invt Λ Γ q) :
    pull π q f ∈ invt Λ Γ q := fun γ s x => by
  show f (π (γ • s)) _ = f (π s) x
  rw [hπ]; exact hf γ _ x

theorem pull_cyc [Group Γ] [MulAction Γ S] [MulAction Γ S'] [MulAction Γ D] {π : S' → S}
    (hπ : ∀ (γ : Γ) s, π (γ • s) = γ • π s) {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ cyc (invt Λ Γ) q) :
    pull π q f ∈ cyc (invt Λ Γ) q := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hf
  refine Submodule.mem_inf.2 ⟨pull_invt hπ h1, LinearMap.mem_ker.2 ?_⟩
  rw [(alg S S' D D Λ).2.2.1 π q f, LinearMap.mem_ker.1 h2, map_zero]

theorem pull_mem_bnd_invt [Group Γ] [MulAction Γ S] [MulAction Γ S'] [MulAction Γ D] {π : S' → S}
    (hπ : ∀ (γ : Γ) s, π (γ • s) = γ • π s) {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ coboundaryFamily₂ (invt Λ Γ) q) :
    pull π q f ∈ coboundaryFamily₂ (invt Λ Γ) q := by
  cases q with
  | zero => rw [(Submodule.mem_bot Λ).1 hf, map_zero]; exact zero_mem _
  | succ q =>
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.1 hf
    exact Submodule.mem_map.2 ⟨_, pull_invt hπ hg, (alg S S' D D Λ).2.2.1 π q g⟩

theorem kernelOperator_pull_snd (φ : S → S → Λ) {q : ℕ} (f : AlexanderSpanierCochain₂ S D Λ q) :
    kernelOperator₂ (diagonalProductKernel Unit φ) (pull Prod.snd q f) = pull Prod.snd q (kernelOperator₂ φ f) := by
  funext p x
  refine Eq.trans (finsum_congr fun p' => ?_)
    (finsum_comp_equiv (Equiv.punitProd S) (f := fun τ => φ p.2 τ * f τ x))
  show diagonalProductKernel Unit φ p p' * f p'.2 x = φ p.2 p'.2 * f p'.2 x
  rw [diagonalProductKernel, if_pos (Subsingleton.elim _ _)]

theorem mk_eq_zero {M : Type} [AddCommGroup M] [Module Λ M] {P B : Submodule Λ M} {c : M} {hc : c ∈ P}
    (h : (B.comap P.subtype).mkQ ⟨c, hc⟩ = 0) : c ∈ B := by
  have h' : Submodule.Quotient.mk (p := B.comap P.subtype) (⟨c, hc⟩ : P) = 0 := h
  have h2 : (⟨c, hc⟩ : P) ∈ B.comap P.subtype := (Submodule.Quotient.mk_eq_zero (B.comap P.subtype)).1 h'
  exact h2

theorem mk_eq {M : Type} [AddCommGroup M] [Module Λ M] {P B : Submodule Λ M} {c c' : M} {hc : c ∈ P}
    {hc' : c' ∈ P} (h : c - c' ∈ B) : (B.comap P.subtype).mkQ ⟨c, hc⟩ = (B.comap P.subtype).mkQ ⟨c', hc'⟩ :=
  (Submodule.Quotient.eq (B.comap P.subtype) (x := ⟨c, hc⟩) (y := ⟨c', hc'⟩)).2 h

theorem noDiv_of_finite (k : Type) [Field k] [Finite k] : NoDiv k := fun u h => by
  obtain ⟨v, rfl⟩ := h (Nat.card kˣ) Nat.card_pos
  exact pow_card_eq_one'
end DerivedPatching.StratumCocycleAnnihilation
end
end
section
open Topology Filter CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.StratumCocycleAnnihilation
open ArithmeticGroupCohomology ArithmeticGroupCohomology.Top
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ}

theorem smul_cocycle_mem_coboundaries_of_annihilates (hB : GroupCohomologyComparison) (hK : HeckeKernelProperties) (X : Geom ι K n) {Λ T : Type} [CommRing Λ] [CommRing T] [Algebra Λ T]
    {a a' : (Level.triv Λ K).Act T} (htr : Transp a a') (Y : Type) [MulAction Γ Y] (j : ℕ) (t : T)
    (ht : ∀ x : groupCohomology (funRep Y (coef a Λ ι)) j, t • x = 0) :
    ∀ c ∈ cyc (invt Λ Γ (S := Y × Cos ι K) (D := X.D)) j, kernelOperator₂ (diagonalProductKernel Y (hk a t)) c ∈ coboundaryFamily₂ (invt Λ Γ) j := by
  intro c hc
  obtain ⟨e₀, e, -, h2, -⟩ := hB Γ 𝒢 ι K n X Λ T a Y j
  have hk' := (hK Γ 𝒢 ι K n X Λ T a a' htr t).1
  have hc' := kernelOperator_mem_cocycles (kprod_inv hk') (kprod_row hk') hc
  have h3 := h2 t (e.symm (Submodule.mkQ _ ⟨c, hc⟩)) c hc _ hc' rfl (by simp)
  rw [ht, map_zero] at h3
  exact mk_eq_zero h3.symm

theorem kill_hc (hP : PoincareDualityHomology₂) (hA : AlgDual) (hK : HeckeKernelProperties) (hN : GeometricDatumNice) (X : Geom ι K n) {Λ T : Type} [Field Λ]
    [Finite Λ] [CommRing T] [Algebra Λ T] {a a' : (Level.triv Λ K).Act T} (htr : Transp a a') (r m : ℕ)
    (hr : r ≤ n) (hm : n - r = m) (t : T) (ht : ∀ x : coh a' Λ ι r, t • x = 0) :
    ∀ c ∈ cyc (cpt Λ Γ (Set.univ : Set (Cos ι K × X.D))) m, kernelOperator₂ (hk a t) c ∈ coboundaryFamily₂ (cpt Λ Γ Set.univ) m := by
  subst hm
  intro c hc
  have hker := (hK Γ 𝒢 ι K n X Λ T a a' htr t).1
  obtain ⟨F, hF⟩ := exists_F hker
  obtain ⟨e, he⟩ := (hP (Cos ι K) X.D Λ Γ n (hN Γ 𝒢 ι K n X).1 (noDiv_of_finite Λ) r).2 hr
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hc
  have hc' : kernelOperator₂ (hk a t) c ∈ cyc (cpt Λ Γ (Set.univ : Set (Cos ι K × X.D))) (n - r) :=
    Submodule.mem_inf.2 ⟨kernelOperator_mem_compact hker h1, LinearMap.mem_ker.2 (differential_kernelOperator_eq_zero hker.row (LinearMap.mem_ker.1 h2))⟩
  have h3 := he (hk a t) F hker hF (e.symm (CompactSupportCohomology₂.mk (Λ := Λ) (Γ := Γ) Set.univ (n - r) ⟨c, hc⟩)) c _ hc hc' rfl (by simp)
  rw [hA Γ 𝒢 ι K Λ T a a' r t htr ht F hF, map_zero] at h3
  exact mk_eq_zero h3.symm

theorem top_coker (hB : GroupCohomologyComparison) (hK : HeckeKernelProperties) (X : Geom ι K n) {Λ T : Type} [CommRing Λ] [CommRing T] [Algebra Λ T]
    {a a' : (Level.triv Λ K).Act T} (htr : Transp a a') (q : ℕ) (t₁ t₃ : T)
    (hi : ∀ b ∈ cyc (invt Λ Γ (S := X.Pln × Cos ι K) (D := X.D)) q, ∃ f ∈ cyc (invt Λ Γ (S := Cos ι K) (D := X.D)) q,
      kernelOperator₂ (diagonalProductKernel X.Pln (hk a t₁)) (kernelOperator₂ (diagonalProductKernel X.Pln (hk a t₃)) b) - pull snd' q f ∈ coboundaryFamily₂ (invt Λ Γ) q)
    (x : groupCohomology (funRep X.Pln (coef a Λ ι)) q ⧸ LinearMap.range (toStr X.Pln (coef a Λ ι) q)) :
    (t₁ * t₃) • x = 0 := by
  obtain ⟨e₀, e, -, c2, c3⟩ := hB Γ 𝒢 ι K n X Λ T a X.Pln q
  have k₁ := (hK Γ 𝒢 ι K n X Λ T a a' htr t₁).1
  have k₃ := (hK Γ 𝒢 ι K n X Λ T a a' htr t₃).1
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨⟨b, hb⟩, hy⟩ := Submodule.mkQ_surjective _ (e y)
  have hb₃ := kernelOperator_mem_cocycles (kprod_inv k₃) (kprod_row k₃) hb
  have hb₁ := kernelOperator_mem_cocycles (kprod_inv k₁) (kprod_row k₁) hb₃
  have h3 := c2 t₃ y b hb _ hb₃ rfl hy.symm
  have h1 := c2 t₁ (t₃ • y) _ hb₃ _ hb₁ rfl h3
  obtain ⟨f, hf, hbf⟩ := hi b hb
  have hc := pull_cyc (π := (Prod.snd : Unit × Cos ι K → Cos ι K)) (fun _ _ => rfl) hf
  have hc' := pull_cyc (π := (snd' : X.Pln × Cos ι K → Cos ι K)) (fun _ _ => rfl) hf
  have h4 := c3 (e₀.symm (Submodule.mkQ _ ⟨_, hc⟩)) _ hc _ hc' rfl (by simp)
  have h5 : t₁ • t₃ • y = toStr X.Pln (coef a Λ ι) q (e₀.symm (Submodule.mkQ _ ⟨_, hc⟩)) :=
    e.injective (h1.trans ((mk_eq hbf).trans h4.symm))
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mul_smul, h5]
  exact ⟨_, rfl⟩

theorem top_ker (hB : GroupCohomologyComparison) (hK : HeckeKernelProperties) (X : Geom ι K n) {Λ T : Type} [CommRing Λ] [CommRing T] [Algebra Λ T]
    {a a' : (Level.triv Λ K).Act T} (htr : Transp a a') (q : ℕ) (t₁ t₂ t₃ : T)
    (hii : ∀ f ∈ cyc (invt Λ Γ (S := Cos ι K) (D := X.D)) (q + 1),
      pull (snd' (Y := X.Pln)) (q + 1) f ∈ coboundaryFamily₂ (invt Λ Γ) (q + 1) →
      kernelOperator₂ (hk a t₁) (kernelOperator₂ (hk a t₃) (kernelOperator₂ (hk a t₂) f)) ∈ coboundaryFamily₂ (invt Λ Γ) (q + 1))
    (x : coh a Λ ι (q + 1)) (hx : toStr X.Pln (coef a Λ ι) (q + 1) x = 0) : (t₁ * t₃ * t₂) • x = 0 := by
  obtain ⟨e₀, e, c1, -, c3⟩ := hB Γ 𝒢 ι K n X Λ T a X.Pln (q + 1)
  have k₁ := (hK Γ 𝒢 ι K n X Λ T a a' htr t₁).1
  have k₂ := (hK Γ 𝒢 ι K n X Λ T a a' htr t₂).1
  have k₃ := (hK Γ 𝒢 ι K n X Λ T a a' htr t₃).1
  obtain ⟨⟨c, hc⟩, hxc⟩ := Submodule.mkQ_surjective _ (e₀ x)
  have hf := pull_cyc (π := (Prod.mk () : Cos ι K → Unit × Cos ι K)) (fun _ _ => rfl) hc
  set f := pull (Prod.mk () : Cos ι K → Unit × Cos ι K) (q + 1) c with hfd
  have hcf : c = pull Prod.snd (q + 1) f := rfl
  have hp := pull_cyc (π := (fun p : X.Pln × Cos ι K => ((), p.2))) (fun _ _ => rfl) hc
  have h4 := c3 x c hc _ hp rfl hxc.symm
  rw [hx, map_zero] at h4
  have hb := hii f hf (mk_eq_zero h4.symm)
  have hb' := pull_mem_bnd_invt (π := (Prod.snd : Unit × Cos ι K → Cos ι K)) (fun _ _ => rfl) hb
  have u₂ := kernelOperator_mem_cocycles (kprod_inv (Y := Unit) k₂) (kprod_row k₂) hc
  have u₃ := kernelOperator_mem_cocycles (kprod_inv (Y := Unit) k₃) (kprod_row k₃) u₂
  have u₁ := kernelOperator_mem_cocycles (kprod_inv (Y := Unit) k₁) (kprod_row k₁) u₃
  have h2 := c1 t₂ x c hc _ u₂ rfl hxc.symm
  have h3 := c1 t₃ _ _ u₂ _ u₃ rfl h2
  have h1 := c1 t₁ _ _ u₃ _ u₁ rfl h3
  have e₁ : kernelOperator₂ (diagonalProductKernel Unit (hk a t₁)) (kernelOperator₂ (diagonalProductKernel Unit (hk a t₃)) (kernelOperator₂ (diagonalProductKernel Unit (hk a t₂)) c)) =
      pull Prod.snd (q + 1) (kernelOperator₂ (hk a t₁) (kernelOperator₂ (hk a t₃) (kernelOperator₂ (hk a t₂) f))) := by
    rw [hcf, kernelOperator_pull_snd, kernelOperator_pull_snd, kernelOperator_pull_snd]
  apply e₀.injective
  rw [mul_smul, mul_smul, h1, map_zero]
  have hz : kernelOperator₂ (diagonalProductKernel Unit (hk a t₁)) (kernelOperator₂ (diagonalProductKernel Unit (hk a t₃)) (kernelOperator₂ (diagonalProductKernel Unit (hk a t₂)) c)) ∈
      coboundaryFamily₂ (invt Λ Γ) (q + 1) := by rw [e₁]; exact hb'
  exact (Submodule.Quotient.mk_eq_zero _).2 hz
end DerivedPatching.StratumCocycleAnnihilation

open ArithmeticGroupCohomology.Top DerivedPatching.StratumCocycleAnnihilation in
theorem ArithmeticGroupCohomology.topBd_of (hR : BoundaryAnnihilatorChase) (hB : GroupCohomologyComparison) (hP : PoincareDualityHomology₂) (hA : AlgDual) (hK : HeckeKernelProperties) (hN : GeometricDatumNice) : ArithmeticGroupCohomology.TopBd := by
  intro Γ 𝒢 _ _ ι K n X Λ T _ _ _ _ a a' 𝔪 q r hp htr hqr ⟨t₁, h₁, k₁⟩ hL hF
  obtain ⟨t₂, h₂, k₂⟩ := hL (q + 1)
  obtain ⟨t₃, h₃, k₃⟩ := hF q
  have K₁ := hK Γ 𝒢 ι K n X Λ T a a' htr t₁
  have K₂ := hK Γ 𝒢 ι K n X Λ T a a' htr t₂
  have K₃ := hK Γ 𝒢 ι K n X Λ T a a' htr t₃
  obtain ⟨hi, hii⟩ := hR Γ 𝒢 ι K n X Λ (hk a t₁) (hk a t₂) (hk a t₃) q K₁.1 K₂.1 K₃.1
    (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro φ (rfl | rfl | rfl)
      exacts [K₁.2, K₂.2, K₃.2])
    (kill_hc hP hA hK hN X htr r (q + 1) (by omega) (by omega) t₁ k₁)
    (smul_cocycle_mem_coboundaries_of_annihilates hB hK X htr X.Lin (q + 1) t₂ k₂) (smul_cocycle_mem_coboundaries_of_annihilates hB hK X htr X.Flag q t₃ k₃)
  have m₁₃ : t₁ * t₃ ∉ 𝔪 := fun h => (hp.mem_or_mem h).elim h₁ h₃
  exact ⟨⟨_, m₁₃, top_coker hB hK X htr q t₁ t₃ hi⟩,
    ⟨t₁ * t₃ * t₂, fun h => (hp.mem_or_mem h).elim m₁₃ h₂, fun x => Subtype.ext
      (top_ker hB hK X htr q t₁ t₂ t₃ hii x.1 x.2)⟩⟩
end
end
