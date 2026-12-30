import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Defs
section
open Topology Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.DiagonalVanishingSplitting
open ArithmeticGroupCohomology.Top
section basic
variable {S D Λ : Type} [CommRing Λ] [TopologicalSpace D]
def VanishesNearDiagonal₂ {q : ℕ} (f : AlexanderSpanierCochain₂ S D Λ q) (p : S × D) : Prop := ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), f p.1 x = 0

theorem isOpen_vanishesNearDiagonal {q : ℕ} (f : AlexanderSpanierCochain₂ S D Λ q) (σ : S) : IsOpen {x : D | VanishesNearDiagonal₂ f (σ, x)} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hc : Continuous fun y : D => (fun _ : Fin (q + 1) => y) := continuous_pi fun _ => continuous_id
  exact (hc.tendsto x).eventually (Filter.Eventually.eventually_nhds hx)

def cut {q : ℕ} (χ : S × D → Prop) (f : AlexanderSpanierCochain₂ S D Λ q) : AlexanderSpanierCochain₂ S D Λ q :=
  fun σ x => if χ (σ, x 0) then f σ x else 0

theorem vanishesNearDiagonal_cut₂ {q : ℕ} {χ : S × D → Prop} {f : AlexanderSpanierCochain₂ S D Λ q} {p : S × D}
    (h : VanishesNearDiagonal₂ f p ∨ ∀ᶠ y in 𝓝 p.2, ¬ χ (p.1, y)) : VanishesNearDiagonal₂ (cut χ f) p := by
  rcases h with h | h
  · unfold VanishesNearDiagonal₂ at h ⊢
    filter_upwards [h] with x hx
    simp [cut, hx]
  · have h2 := ((continuous_apply (0 : Fin (q + 1))).tendsto (fun _ => p.2)).eventually h
    unfold VanishesNearDiagonal₂
    filter_upwards [h2] with x hx
    simp [cut, hx]

theorem cut_add {q : ℕ} (χ : S × D → Prop) (f : AlexanderSpanierCochain₂ S D Λ q) :
    f = cut χ f + cut (fun p => ¬ χ p) f := by
  funext σ x
  by_cases h : χ (σ, x 0) <;> simp [cut, h]
end basic
section act
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]

theorem cut_invt {q : ℕ} {χ : S × D → Prop} (hχ : ∀ (γ : Γ) p, χ (γ • p) ↔ χ p) {f : AlexanderSpanierCochain₂ S D Λ q}
    (hf : f ∈ invt Λ Γ q) : cut χ f ∈ invt Λ Γ q := by
  intro γ σ x
  have h := hχ γ (σ, x 0)
  have h' : χ (γ • σ, γ • x 0) ↔ χ (σ, x 0) := h
  simp only [cut, h']
  rw [hf γ σ x]

theorem vanishesNearDiagonal_smul [ContinuousConstSMul Γ D] {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ invt Λ Γ q) (γ : Γ) {p : S × D}
    (h : VanishesNearDiagonal₂ f p) : VanishesNearDiagonal₂ f (γ • p) := by
  have hc : Continuous fun x : Fin (q + 1) → D => (fun i => γ⁻¹ • x i) :=
    continuous_pi fun i => (continuous_const_smul γ⁻¹).comp (continuous_apply i)
  have ht := hc.tendsto (fun _ => (γ • p).2)
  have he : (fun _ : Fin (q + 1) => γ⁻¹ • (γ • p).2) = fun _ => p.2 := by
    funext _; simp
  rw [he] at ht
  unfold VanishesNearDiagonal₂
  filter_upwards [ht.eventually h] with x hx
  have := hf γ p.1 (fun i => γ⁻¹ • x i)
  simp only [smul_inv_smul] at this
  show f (γ • p.1) x = 0
  rw [this, hx]

def ret (s : S × D → Γ) (p : S × D) : S × D := (s p)⁻¹ • p

theorem ret_smul {s : S × D → Γ} (hs : IsSec Γ s) (γ : Γ) (p : S × D) : ret s (γ • p) = ret s p := by
  simp [ret, hs.1, mul_inv_rev, mul_smul]

theorem ret_event [ContinuousConstSMul Γ D] {s : S × D → Γ} {A : Set Γ} (hA : A.Finite) {p : S × D}
    (hsA : ∀ᶠ y in 𝓝 p.2, s (p.1, y) ∈ A) {B : S × D → Prop}
    (h : ∀ γ ∈ A, ∀ᶠ y in 𝓝 (γ⁻¹ • p).2, B ((γ⁻¹ • p).1, y)) : ∀ᶠ y in 𝓝 p.2, B (ret s (p.1, y)) := by
  have h2 : ∀ γ ∈ A, ∀ᶠ y in 𝓝 p.2, B (γ⁻¹ • (p.1, y)) := fun γ hγ =>
    ((continuous_const_smul γ⁻¹).tendsto p.2).eventually (h γ hγ)
  filter_upwards [hsA, (eventually_all_finite hA).2 h2] with y h1 h3
  exact h3 _ h1

theorem nice_t2 {n : ℕ} (hn : Nice S D Γ n) : T2Space D := by
  obtain ⟨e⟩ := hn.cell
  exact e.isEmbedding.t2Space
theorem nice_lc {n : ℕ} (hn : Nice S D Γ n) : LocallyCompactSpace D := by
  obtain ⟨e⟩ := hn.cell
  exact e.isClosedEmbedding.locallyCompactSpace
theorem nice_sc {n : ℕ} (hn : Nice S D Γ n) : SecondCountableTopology D := by
  obtain ⟨e⟩ := hn.cell
  exact e.isEmbedding.secondCountableTopology
theorem completelyNormalSpace_of_nice {n : ℕ} (hn : Nice S D Γ n) : CompletelyNormalSpace D := by
  obtain ⟨e⟩ := hn.cell
  exact e.isEmbedding.completelyNormalSpace

theorem sep {n : ℕ} (hn : Nice S D Γ n) {s : S × D → Γ} (hs : IsSec Γ s) {P Q : Set (S × D)}
    (hP : ∀ (γ : Γ) p, p ∈ P → γ • p ∈ P) (hQ : ∀ (γ : Γ) p, p ∈ Q → γ • p ∈ Q)
    (h₁ : ∀ σ, Disjoint (closure {x | (σ, x) ∈ P}) {x | (σ, x) ∈ Q})
    (h₂ : ∀ σ, Disjoint {x | (σ, x) ∈ P} (closure {x | (σ, x) ∈ Q})) :
    ∃ χ : S × D → Prop, (∀ (γ : Γ) p, χ (γ • p) ↔ χ p) ∧ (∀ p ∈ P, ∀ᶠ y in 𝓝 p.2, χ (p.1, y)) ∧
      ∀ p ∈ Q, ∀ᶠ y in 𝓝 p.2, ¬ χ (p.1, y) := by
  have := hn.cts
  have := completelyNormalSpace_of_nice hn
  have hsep : ∀ σ, SeparatedNhds {x | (σ, x) ∈ P} {x | (σ, x) ∈ Q} := fun σ =>
    separatedNhds_iff_disjoint.2 (CompletelyNormalSpace.completely_normal (h₁ σ) (h₂ σ))
  choose A B hA hB hPA hQB hAB using hsep
  refine ⟨fun p => (ret s p).2 ∈ A (ret s p).1, fun γ p => by simp only [ret_smul hs], ?_, ?_⟩
  · intro p hp
    obtain ⟨F, hF, hsF⟩ := hs.2 p.1 p.2
    refine ret_event (B := fun z => z.2 ∈ A z.1) hF hsF fun γ _ => ?_
    exact (hA _).mem_nhds (hPA _ (hP γ⁻¹ p hp))
  · intro p hp
    obtain ⟨F, hF, hsF⟩ := hs.2 p.1 p.2
    refine ret_event (B := fun z => ¬ z.2 ∈ A z.1) hF hsF fun γ _ => ?_
    have hm := (hB (γ⁻¹ • p).1).mem_nhds (hQB _ (hQ γ⁻¹ p hp))
    filter_upwards [hm] with y hy hy'
    exact Set.disjoint_left.1 (hAB _) hy' hy

theorem neg_anti {U V : Set (S × D)} (h : U ⊆ V) (q : ℕ) : neg Λ Γ V q ≤ neg Λ Γ U q :=
  fun _ hf => ⟨hf.1, fun p hp => hf.2 p (h hp)⟩

theorem neg_sup {n : ℕ} (hn : Nice S D Γ n) {s : S × D → Γ} (hs : IsSec Γ s) {U₁ U₂ : Set (S × D)}
    (h₁ : IsInvariantOpen Γ U₁) (h₂ : IsInvariantOpen Γ U₂) (q : ℕ) : neg Λ Γ (U₁ ∩ U₂) q ≤ neg Λ Γ U₁ q ⊔ neg Λ Γ U₂ q := by
  intro f hf
  obtain ⟨hi, hv⟩ := hf
  have := hn.cts
  have hZ : ∀ (γ : Γ) p, ¬ VanishesNearDiagonal₂ f p → ¬ VanishesNearDiagonal₂ f (γ • p) := fun γ p hp h => hp (by
    have := vanishesNearDiagonal_smul hi γ⁻¹ h
    simpa using this)
  have hno : ∀ {V W : Set (S × D)}, IsFibrewiseOpen W → (V = U₁ ∧ W = U₂ ∨ V = U₂ ∧ W = U₁) → ∀ σ,
      Disjoint (closure {x | (σ, x) ∈ {p | ¬ VanishesNearDiagonal₂ f p} ∩ V}) {x | (σ, x) ∈ {p | ¬ VanishesNearDiagonal₂ f p} ∩ W} := by
    intro V W hW hVW σ
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨y, hyW, hy⟩ := mem_closure_iff.1 hx _ (hW σ) hx'.2
    refine hy.1 (hv (σ, y) ?_)
    rcases hVW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hy.2, hyW⟩
    · exact ⟨hyW, hy.2⟩
  obtain ⟨χ, hχ, hP, hQ⟩ := sep hn hs (P := {p | ¬ VanishesNearDiagonal₂ f p} ∩ U₂) (Q := {p | ¬ VanishesNearDiagonal₂ f p} ∩ U₁)
    (fun γ p hp => ⟨hZ γ p hp.1, h₂.2 γ p hp.2⟩) (fun γ p hp => ⟨hZ γ p hp.1, h₁.2 γ p hp.2⟩)
    (hno h₁.1 (Or.inr ⟨rfl, rfl⟩))
    (fun σ => (hno h₂.1 (Or.inl ⟨rfl, rfl⟩) σ).symm)
  rw [cut_add χ f]
  refine Submodule.add_mem_sup ⟨cut_invt hχ hi, fun p hp => vanishesNearDiagonal_cut₂ ?_⟩
    ⟨cut_invt (fun γ p => not_congr (hχ γ p)) hi, fun p hp => vanishesNearDiagonal_cut₂ ?_⟩
  · by_cases h : VanishesNearDiagonal₂ f p
    · exact Or.inl h
    · exact Or.inr (hQ p ⟨h, hp⟩)
  · by_cases h : VanishesNearDiagonal₂ f p
    · exact Or.inl h
    · exact Or.inr (by simpa using hP p ⟨h, hp⟩)
end act
end ArithmeticGroupCohomology.DiagonalVanishingSplitting
end
end
section
open Topology Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.DiagonalVanishingSplitting
open ArithmeticGroupCohomology.Top
section act
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]

theorem sat_mono {C C' : Set (S × D)} (h : C ⊆ C') : sat Γ C ⊆ sat Γ C' :=
  fun _ ⟨γ, hγ⟩ => ⟨γ, h hγ⟩

theorem sat_smul {C : Set (S × D)} (γ : Γ) {p : S × D} (h : p ∈ sat Γ C) : γ • p ∈ sat Γ C := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g * γ⁻¹, by simpa [mul_smul] using hg⟩

theorem sat_closed {n : ℕ} (hn : Nice S D Γ n) {C : Set (S × D)} (hC : Cpc C) (τ : S) :
    IsClosed {x | (τ, x) ∈ sat Γ C} := by
  have := hn.cts
  have := nice_t2 hn
  have := nice_lc hn
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  have hfin : ∀ σ, {γ : Γ | (∃ y ∈ K ∪ {z | (σ, z) ∈ C}, γ • y ∈ K ∪ {z | (σ, z) ∈ C}) ∧ γ • τ = σ}.Finite :=
    fun σ => hn.prop _ (hK.union (hC.2 σ)) τ σ
  have hev : ∀ᶠ y in 𝓝 x, ∀ σ ∈ Prod.fst '' C, ∀ γ ∈ {γ : Γ | (∃ y ∈ K ∪ {z | (σ, z) ∈ C}, γ • y ∈ K ∪ {z | (σ, z) ∈ C}) ∧ γ • τ = σ},
      (σ, γ • y) ∉ C := by
    refine (eventually_all_finite hC.1).2 fun σ _ => (eventually_all_finite (hfin σ)).2 fun γ hγ => ?_
    have hcl : IsClosed {z | (σ, z) ∈ C} := (hC.2 σ).isClosed
    have hx' : γ • x ∉ {z | (σ, z) ∈ C} := fun h => hx ⟨γ, by
      show (γ • τ, γ • x) ∈ C
      rw [hγ.2]; exact h⟩
    exact ((continuous_const_smul γ).tendsto x).eventually (hcl.isOpen_compl.mem_nhds hx')
  filter_upwards [hev, hxK] with y hy hyK hys
  obtain ⟨γ, hγ⟩ := hys
  have hγ' : (γ • τ, γ • y) ∈ C := hγ
  exact hy (γ • τ) ⟨_, hγ', rfl⟩ γ ⟨⟨y, Or.inl hyK, Or.inr hγ'⟩, rfl⟩ hγ'

theorem isInvariantOpen_compl_sat {n : ℕ} (hn : Nice S D Γ n) {C : Set (S × D)} (hC : Cpc C) : IsInvariantOpen Γ (sat Γ C)ᶜ :=
  ⟨fun σ => (sat_closed hn hC σ).isOpen_compl, fun γ p hp h => hp (by
    have := sat_smul γ⁻¹ h
    simpa using this)⟩

theorem compactSupportSet_union₂ {C C' : Set (S × D)} (h : Cpc C) (h' : Cpc C') : Cpc (C ∪ C') := by
  refine ⟨?_, fun σ => (h.2 σ).union (h'.2 σ)⟩
  rw [Set.image_union]
  exact h.1.union h'.1

theorem compactSupportSet_empty₂ : Cpc (∅ : Set (S × D)) := ⟨by simp, fun σ => by simp⟩

def compactlySupportedModGroup (O : Set (S × D)) (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q) where
  carrier := {f | ∃ C, Cpc C ∧ C ⊆ O ∧ f ∈ neg Λ Γ (sat Γ C)ᶜ q}
  add_mem' := by
    rintro f g ⟨C, hC, hCO, hf⟩ ⟨C', hC', hCO', hg⟩
    refine ⟨C ∪ C', compactSupportSet_union₂ hC hC', Set.union_subset hCO hCO', Submodule.add_mem _ ?_ ?_⟩
    · exact neg_anti (Set.compl_subset_compl.2 (sat_mono Set.subset_union_left)) q hf
    · exact neg_anti (Set.compl_subset_compl.2 (sat_mono Set.subset_union_right)) q hg
  zero_mem' := ⟨∅, compactSupportSet_empty₂, Set.empty_subset _, Submodule.zero_mem _⟩
  smul_mem' := by
    rintro c f ⟨C, hC, hCO, hf⟩
    exact ⟨C, hC, hCO, Submodule.smul_mem _ c hf⟩

theorem mem_cpt {O : Set (S × D)} {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} :
    f ∈ cpt Λ Γ O q ↔ ∃ C, Cpc C ∧ C ⊆ O ∧ f ∈ neg Λ Γ (sat Γ C)ᶜ q := by
  constructor
  · intro hf
    have hle : cpt Λ Γ O q ≤ compactlySupportedModGroup (Λ := Λ) (Γ := Γ) O q :=
      iSup₂_le fun C hC g hg => ⟨C, hC.1, hC.2, hg⟩
    exact hle hf
  · rintro ⟨C, hC, hCO, hf⟩
    exact (le_iSup₂_of_le (f := fun C (_ : C ∈ {C | Cpc C ∧ C ⊆ O}) => neg Λ Γ (sat Γ C)ᶜ q) C ⟨hC, hCO⟩ le_rfl) hf

theorem cpt_mono {O O' : Set (S × D)} (h : O ⊆ O') (q : ℕ) : cpt Λ Γ O q ≤ cpt Λ Γ O' q := by
  intro f hf
  obtain ⟨C, hC, hCO, hf⟩ := mem_cpt.1 hf
  exact mem_cpt.2 ⟨C, hC, hCO.trans h, hf⟩

theorem exists_cpc_union_eq_of_subset_union {n : ℕ} (hn : Nice S D Γ n) {U₁ U₂ C : Set (S × D)} (h₁ : IsFibrewiseOpen U₁) (h₂ : IsFibrewiseOpen U₂)
    (hC : Cpc C) (hs : C ⊆ U₁ ∪ U₂) :
    ∃ C₁ C₂, Cpc C₁ ∧ Cpc C₂ ∧ C₁ ⊆ U₁ ∧ C₂ ⊆ U₂ ∧ C = C₁ ∪ C₂ := by
  have := nice_t2 hn
  have hcov := fun σ => IsCompact.binary_compact_cover (hC.2 σ) (h₁ σ) (h₂ σ) (fun x hx => hs hx)
  choose K₁ K₂ hK₁ hK₂ hs₁ hs₂ he using hcov
  have hE : C = {p | p.2 ∈ K₁ p.1} ∪ {p | p.2 ∈ K₂ p.1} := by
    ext ⟨σ, x⟩
    have : (σ, x) ∈ C ↔ x ∈ {x | (σ, x) ∈ C} := Iff.rfl
    rw [this, he σ]
    rfl
  refine ⟨{p | p.2 ∈ K₁ p.1}, {p | p.2 ∈ K₂ p.1}, ⟨hC.1.subset ?_, hK₁⟩, ⟨hC.1.subset ?_, hK₂⟩,
    fun p hp => hs₁ p.1 hp, fun p hp => hs₂ p.1 hp, hE⟩
  · exact Set.image_mono (by rw [hE]; exact Set.subset_union_left)
  · exact Set.image_mono (by rw [hE]; exact Set.subset_union_right)

theorem cpt_sup {n : ℕ} (hn : Nice S D Γ n) {s : S × D → Γ} (hs : IsSec Γ s) {U₁ U₂ : Set (S × D)}
    (h₁ : IsInvariantOpen Γ U₁) (h₂ : IsInvariantOpen Γ U₂) (q : ℕ) : cpt Λ Γ (U₁ ∪ U₂) q ≤ cpt Λ Γ U₁ q ⊔ cpt Λ Γ U₂ q := by
  intro f hf
  obtain ⟨C, hC, hCO, hf⟩ := mem_cpt.1 hf
  obtain ⟨C₁, C₂, hC₁, hC₂, hs₁, hs₂, rfl⟩ := exists_cpc_union_eq_of_subset_union hn h₁.1 h₂.1 hC hCO
  have hsub : (sat Γ C₁)ᶜ ∩ (sat Γ C₂)ᶜ ⊆ (sat Γ (C₁ ∪ C₂))ᶜ := by
    rintro p ⟨ha, hb⟩ ⟨γ, hγ | hγ⟩
    · exact ha ⟨γ, hγ⟩
    · exact hb ⟨γ, hγ⟩
  have h := neg_sup hn hs (isInvariantOpen_compl_sat hn hC₁) (isInvariantOpen_compl_sat hn hC₂) q (neg_anti hsub q hf)
  have hle : neg Λ Γ (sat Γ C₁)ᶜ q ⊔ neg Λ Γ (sat Γ C₂)ᶜ q ≤ cpt Λ Γ U₁ q ⊔ cpt Λ Γ U₂ q :=
    sup_le_sup (fun g hg => mem_cpt.2 ⟨C₁, hC₁, hs₁, hg⟩) (fun g hg => mem_cpt.2 ⟨C₂, hC₂, hs₂, hg⟩)
  exact hle h

theorem cpt_inf {n : ℕ} (hn : Nice S D Γ n) {U₁ U₂ : Set (S × D)}
    (h₁ : IsInvariantOpen Γ U₁) (h₂ : IsInvariantOpen Γ U₂) (q : ℕ) : cpt Λ Γ U₁ q ⊓ cpt Λ Γ U₂ q ≤ cpt Λ Γ (U₁ ∩ U₂) q := by
  intro f hf
  have := hn.cts
  have := nice_t2 hn
  obtain ⟨C₁, hC₁, hs₁, hf₁⟩ := mem_cpt.1 hf.1
  obtain ⟨C₂, hC₂, hs₂, hf₂⟩ := mem_cpt.1 hf.2
  have hi : f ∈ invt Λ Γ q := hf₁.1
  have hZ₁ : ∀ p, ¬ VanishesNearDiagonal₂ f p → p ∈ sat Γ C₁ := fun p hp => by
    by_contra h
    exact hp (hf₁.2 p h)
  have hZ₂ : ∀ p, ¬ VanishesNearDiagonal₂ f p → p ∈ sat Γ C₂ := fun p hp => by
    by_contra h
    exact hp (hf₂.2 p h)
  refine mem_cpt.2 ⟨C₁ ∩ {p | ¬ VanishesNearDiagonal₂ f p}, ⟨hC₁.1.subset (Set.image_mono Set.inter_subset_left), fun σ =>
    (hC₁.2 σ).inter_right (isOpen_vanishesNearDiagonal f σ).isClosed_compl⟩, ?_, hi, ?_⟩
  · rintro p ⟨hp, hv⟩
    refine ⟨hs₁ hp, ?_⟩
    obtain ⟨γ, hγ⟩ := hZ₂ p hv
    have := h₂.2 γ⁻¹ _ (hs₂ hγ)
    simpa using this
  · intro p hp
    by_contra hv
    obtain ⟨γ, hγ⟩ := hZ₁ p hv
    refine hp ⟨γ, hγ, fun h => hv ?_⟩
    have h' : VanishesNearDiagonal₂ f (γ⁻¹ • γ • p) := vanishesNearDiagonal_smul hi γ⁻¹ h
    rwa [inv_smul_smul] at h'

theorem cpt_iUnion {U : ℕ → Set (S × D)} (hU : Monotone U) (ho : ∀ j, IsInvariantOpen Γ (U j)) (q : ℕ) :
    cpt Λ Γ (⋃ j, U j) q = ⨆ j, cpt Λ Γ (U j) q := by
  refine le_antisymm ?_ (iSup_le fun j => cpt_mono (Set.subset_iUnion U j) q)
  intro f hf
  obtain ⟨C, hC, hCO, hf⟩ := mem_cpt.1 hf
  have hj : ∀ σ, ∃ j, {x | (σ, x) ∈ C} ⊆ {x | (σ, x) ∈ U j} := fun σ => by
    refine (hC.2 σ).elim_directed_cover (fun j => {x | (σ, x) ∈ U j}) (fun j => (ho j).1 σ) ?_ ?_
    · intro x hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hCO hx)
      exact Set.mem_iUnion.2 ⟨j, hj⟩
    · refine (Monotone.directed_le fun i j hij x hx => hU hij hx)
  choose j hj using hj
  obtain ⟨N, hN⟩ := (hC.1.image j).bddAbove
  have hCN : C ⊆ U N := fun p hp =>
    hU (hN ⟨p.1, ⟨p, hp, rfl⟩, rfl⟩) (hj p.1 (show p.2 ∈ {x | (p.1, x) ∈ C} from hp))
  exact (le_iSup (fun j => cpt Λ Γ (U j) q) N) (mem_cpt.2 ⟨C, hC, hCN, hf⟩)
end act
end ArithmeticGroupCohomology.DiagonalVanishingSplitting
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.ThickPartCocompact
open ArithmeticGroupCohomology.Top
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ}

def cosOf (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (g : 𝒢) : Cos ι K := (QuotientGroup.mk g : 𝒢 ⧸ K)

def repOf (σ : Cos ι K) : 𝒢 := Quotient.out (s := QuotientGroup.leftRel K) σ

theorem cos_rep (σ : Cos ι K) : cosOf ι K (repOf σ) = σ := QuotientGroup.out_eq' (s := K) σ

theorem smul_cos (γ : Γ) (g : 𝒢) : γ • cosOf ι K g = cosOf ι K (ι γ * g) := rfl

theorem cos_eq {g g' : 𝒢} : cosOf ι K g = cosOf ι K g' ↔ g⁻¹ * g' ∈ K := QuotientGroup.eq

theorem smul_eq_cos (γ : Γ) (σ : Cos ι K) : γ • σ = cosOf ι K (ι γ * repOf σ) := by
  rw [← smul_cos, cos_rep]

theorem ht_rep (X : Geom ι K n) (ℓ : X.Lin) (g : 𝒢) (x : X.D) :
    X.ht ℓ (repOf (cosOf ι K g)) x = X.ht ℓ g x := by
  have h : g⁻¹ * repOf (cosOf ι K g) ∈ K := cos_eq.1 (cos_rep _).symm
  have h' := X.invK ℓ g x _ h
  rwa [mul_inv_cancel_left] at h'

theorem short_smul (X : Geom ι K n) (ε : ℝ) (γ : Γ) (ℓ : X.Lin) (σ : Cos ι K) (x : X.D)
    (h : Short X ε ℓ σ x) : Short X ε (γ • ℓ) (γ • σ) (γ • x) := by
  show X.ht (γ • ℓ) (repOf (γ • σ)) (γ • x) < ε
  rw [smul_eq_cos, ht_rep, X.inv]
  exact h

theorem smul_mem_thinPart (X : Geom ι K n) (ε : ℝ) (γ : Γ) (p : Cos ι K × X.D) (h : p ∈ thinPart X ε) :
    γ • p ∈ thinPart X ε := by
  obtain ⟨ℓ, hℓ⟩ := h
  exact ⟨γ • ℓ, short_smul X ε γ ℓ _ _ hℓ⟩

theorem nice_geom (X : Geom ι K n) : Nice (Cos ι K) X.D Γ n where
  cts := X.cts
  cell := X.cell
  ori m hm γ := ⟨_, X.ori m hm γ, fun _ => rfl⟩
  cnt := by
    obtain ⟨s, hs⟩ := X.cls
    have hΓ := X.cnt
    have hsurj : Function.Surjective fun p : Γ × s => p.1⁻¹ • cosOf ι K p.2.1 := by
      intro σ
      obtain ⟨γ, y, hy, hk⟩ := hs (repOf σ)
      refine ⟨(γ, ⟨y, hy⟩), ?_⟩
      show γ⁻¹ • cosOf ι K y = σ
      rw [cos_eq.2 hk, ← smul_eq_cos, inv_smul_smul]
    exact hsurj.countable
  prop C hC σ σ' := by
    refine (X.prop C hC (repOf σ) (repOf σ')).subset ?_
    rintro γ ⟨h₁, h₂⟩
    refine ⟨h₁, (cos_eq (ι := ι)).1 ?_⟩
    rw [cos_rep, ← smul_eq_cos]
    exact h₂.symm
  free γ σ x h₁ h₂ := by
    refine X.free γ x (repOf σ) h₂ ((cos_eq (ι := ι)).1 ?_)
    rw [← smul_eq_cos, cos_rep]
    exact h₁.symm

theorem isInvariantOpen_setB (X : Geom ι K n) (ε : ℝ) : IsInvariantOpen Γ (thinPart X ε) := by
  refine ⟨fun σ => ?_, fun γ p => smul_mem_thinPart X ε γ p⟩
  have h : {x | (σ, x) ∈ thinPart X ε} = ⋃ ℓ, {x | X.ht ℓ (repOf σ) x < ε} := by
    ext x
    rw [Set.mem_iUnion]
    rfl
  rw [h]
  exact isOpen_iUnion fun ℓ => isOpen_lt (X.cont _ _) continuous_const

theorem fin_lower {α : Type} {s : Set α} (hs : s.Finite) (e : α → ℝ) (he : ∀ a ∈ s, 0 < e a) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ a ∈ s, ε ≤ e a := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨ε, h₀, h₁, h₂⟩ := ih fun b hb => he b (Or.inr hb)
    refine ⟨min ε (e a), lt_min h₀ (he a (Or.inl rfl)), (min_le_left _ _).trans h₁, ?_⟩
    rintro b (rfl | hb)
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h₂ b hb)

theorem ht_lower (X : Geom ι K n) (g : 𝒢) (C : Set X.D) (hC : IsCompact C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ℓ, ∀ x ∈ C, ε ≤ X.ht ℓ g x := by
  have key : ∀ ℓ, ∃ m : ℝ, 0 < m ∧ ∀ x ∈ C, m ≤ X.ht ℓ g x := by
    intro ℓ
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨x₀, -, hmin⟩ := hC.exists_isMinOn hne (X.cont ℓ g).continuousOn
      exact ⟨_, X.pos ℓ g x₀, fun x hx => hmin hx⟩
  choose m hm₀ hm using key
  obtain ⟨ε, h₀, h₁, h₂⟩ := fin_lower (X.heightLocallyFinite g C hC) m fun ℓ _ => hm₀ ℓ
  refine ⟨ε, h₀, fun ℓ x hx => ?_⟩
  by_cases h : X.ht ℓ g x < 1
  · exact (h₂ ℓ ⟨x, hx, h⟩).trans (hm ℓ x hx)
  · exact h₁.trans (not_lt.1 h)

theorem exists_sat_inter_thinPart_eq_empty (X : Geom ι K n) (C : Set (Cos ι K × X.D)) (hC : Cpc C) :
    ∃ ε : ℝ, 0 < ε ∧ sat Γ C ∩ thinPart X ε = ∅ := by
  have key : ∀ σ : Cos ι K, ∃ m : ℝ, 0 < m ∧ ∀ ℓ, ∀ x ∈ {x | (σ, x) ∈ C}, m ≤ X.ht ℓ (repOf σ) x :=
    fun σ => ht_lower X _ _ (hC.2 σ)
  choose m hm₀ hm using key
  obtain ⟨ε, h₀, -, h₂⟩ := fin_lower hC.1 m fun σ _ => hm₀ σ
  refine ⟨ε, h₀, Set.eq_empty_of_forall_notMem ?_⟩
  rintro p ⟨⟨γ, hγ⟩, hB⟩
  obtain ⟨ℓ, hℓ⟩ := smul_mem_thinPart X ε γ p hB
  have h₃ : ε ≤ m (γ • p).1 := h₂ _ ⟨_, hγ, rfl⟩
  have h₄ : m (γ • p).1 ≤ X.ht ℓ (repOf (γ • p).1) (γ • p).2 := hm (γ • p).1 ℓ (γ • p).2 hγ
  exact absurd hℓ (not_lt.2 (h₃.trans h₄))

theorem exists_cpc_compl_thinPart_subset_sat (X : Geom ι K n) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Set (Cos ι K × X.D), Cpc C ∧ (thinPart X ε)ᶜ ⊆ sat Γ C := by
  obtain ⟨C₀, hC₀, s, hs⟩ := X.core ε hε
  let A : Set (Cos ι K) := cosOf ι K '' (s : Set 𝒢)
  refine ⟨{p | p.1 ∈ A ∧ p.2 ∈ C₀}, ⟨?_, fun σ => ?_⟩, ?_⟩
  · refine (s.finite_toSet.image (cosOf ι K)).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hp.1
  · by_cases hσ : σ ∈ A
    · have h : {x | (σ, x) ∈ {p : Cos ι K × X.D | p.1 ∈ A ∧ p.2 ∈ C₀}} = C₀ := by
        ext x
        exact ⟨fun h => h.2, fun h => ⟨hσ, h⟩⟩
      rw [h]
      exact hC₀
    · have h : {x | (σ, x) ∈ {p : Cos ι K × X.D | p.1 ∈ A ∧ p.2 ∈ C₀}} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx => hσ hx.1
      rw [h]
      exact isCompact_empty
  · rintro ⟨σ, x⟩ hp
    have hall : ∀ ℓ, ε ≤ X.ht ℓ (repOf σ) x := fun ℓ => not_lt.1 fun hl => hp ⟨ℓ, hl⟩
    obtain ⟨γ, hγ, y, hy, hk⟩ := hs _ _ hall
    refine ⟨γ, ⟨y, hy, ?_⟩, hγ⟩
    show cosOf ι K y = γ • σ
    rw [smul_eq_cos]
    exact cos_eq.2 hk

end ArithmeticGroupCohomology.ThickPartCocompact
end
end
