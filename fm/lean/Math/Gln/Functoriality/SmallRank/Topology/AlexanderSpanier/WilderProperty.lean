import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.IncreasingUnionGluing
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Defs
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Statements
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.StarShapedExhaustion
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.WilderProperty
open ArithmeticGroupCohomology.Top
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]

variable (Λ Γ) in
def HasFGCompactCohomologyImage (q : ℕ) (U V : Set (S × D)) : Prop := ∃ F : Finset (AlexanderSpanierCochain₂ S D Λ q), ∀ c ∈ cpt Λ Γ U q,
  dif q c ∈ neg Λ Γ Set.univ (q + 1) →
    c ∈ Submodule.span Λ (F : Set (AlexanderSpanierCochain₂ S D Λ q)) ⊔ coboundaryFamily₂ (cpt Λ Γ V) q ⊔ neg Λ Γ Set.univ q

theorem boundaries_mono₂ {P Q : Fam S D Λ} (h : ∀ q, P q ≤ Q q) (q : ℕ) : coboundaryFamily₂ P q ≤ coboundaryFamily₂ Q q := by
  cases q with
  | zero => exact le_rfl
  | succ q => exact Submodule.map_mono (h q)

theorem dif_invt {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ invt Λ Γ q) : dif q f ∈ invt Λ Γ (q + 1) := by
  intro γ σ x
  simp only [dif, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finset.sum_congr rfl fun i _ => by rw [hf γ σ (fun j => x (i.succAbove j))]

theorem neg_dif {U : Set (S × D)} {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ neg Λ Γ U q) :
    dif q f ∈ neg Λ Γ U (q + 1) :=
  ⟨dif_invt hf.1, CoboundaryZigzag.dif_van hf.2⟩

theorem dif_cpt {U : Set (S × D)} {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ cpt Λ Γ U q) :
    dif q f ∈ cpt Λ Γ U (q + 1) := by
  obtain ⟨C, hC, hCU, hfC⟩ := DiagonalVanishingSplitting.mem_cpt.1 hf
  exact DiagonalVanishingSplitting.mem_cpt.2 ⟨C, hC, hCU, neg_dif hfC⟩

theorem nz_le_cpt (U : Set (S × D)) (q : ℕ) : neg Λ Γ Set.univ q ≤ cpt Λ Γ U q := fun f hf =>
  DiagonalVanishingSplitting.mem_cpt.2 ⟨∅, DiagonalVanishingSplitting.compactSupportSet_empty₂, Set.empty_subset _, by
    have : (sat Γ (∅ : Set (S × D)))ᶜ = Set.univ := by ext p; simp [sat]
    rw [this]; exact hf⟩

theorem fg_mono {q : ℕ} {U U' V V' : Set (S × D)} (hU : U ⊆ U') (hV : V' ⊆ V) (h : HasFGCompactCohomologyImage Λ Γ q U' V') :
    HasFGCompactCohomologyImage Λ Γ q U V := by
  obtain ⟨F, hF⟩ := h
  refine ⟨F, fun c hc hd => ?_⟩
  have := hF c (DiagonalVanishingSplitting.cpt_mono hU q hc) hd
  have hle : Submodule.span Λ (F : Set (AlexanderSpanierCochain₂ S D Λ q)) ⊔ coboundaryFamily₂ (cpt Λ Γ V') q ⊔ neg Λ Γ Set.univ q ≤
      Submodule.span Λ (F : Set (AlexanderSpanierCochain₂ S D Λ q)) ⊔ coboundaryFamily₂ (cpt Λ Γ V) q ⊔ neg Λ Γ Set.univ q :=
    sup_le_sup_right (sup_le_sup_left (boundaries_mono₂ (fun k => DiagonalVanishingSplitting.cpt_mono hV k) q) _) _
  exact hle this

theorem mv_step [IsNoetherianRing Λ] {q : ℕ} {U₁ U₂ U₁' U₂' V₁ V₂ V : Set (S × D)}
    (hsup : cpt Λ Γ (U₁ ∪ U₂) q ≤ cpt Λ Γ U₁ q ⊔ cpt Λ Γ U₂ q)
    (hinf : cpt Λ Γ U₁ (q + 1) ⊓ cpt Λ Γ U₂ (q + 1) ≤ cpt Λ Γ (U₁ ∩ U₂) (q + 1))
    (h₁ : U₁ ⊆ U₁') (h₂ : U₂ ⊆ U₂') (k₁ : V₁ ⊆ V) (k₂ : V₂ ⊆ V)
    (hI : HasFGCompactCohomologyImage Λ Γ (q + 1) (U₁ ∩ U₂) (U₁' ∩ U₂')) (hA : HasFGCompactCohomologyImage Λ Γ q U₁' V₁) (hB : HasFGCompactCohomologyImage Λ Γ q U₂' V₂) :
    HasFGCompactCohomologyImage Λ Γ q (U₁ ∪ U₂) V := by
  classical
  obtain ⟨G, hG⟩ := hI
  obtain ⟨F₁, hF₁⟩ := hA
  obtain ⟨F₂, hF₂⟩ := hB
  let N := neg Λ Γ (Set.univ : Set (S × D))
  let T : Submodule Λ (AlexanderSpanierCochain₂ S D Λ (q + 1)) :=
    { carrier := {g | ∃ a₁ ∈ cpt Λ Γ U₁' q, ∃ a₂ ∈ cpt Λ Γ U₂' q, dif q a₁ - g ∈ N (q + 1) ∧ dif q a₂ + g ∈ N (q + 1)}
      add_mem' := by
        rintro g g' ⟨a₁, ha₁, a₂, ha₂, h1, h2⟩ ⟨a₁', ha₁', a₂', ha₂', h1', h2'⟩
        refine ⟨a₁ + a₁', add_mem ha₁ ha₁', a₂ + a₂', add_mem ha₂ ha₂', ?_, ?_⟩
        · convert add_mem h1 h1' using 1; simp only [map_add]; abel
        · convert add_mem h2 h2' using 1; simp only [map_add]; abel
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp, by simp⟩
      smul_mem' := by
        rintro t g ⟨a₁, ha₁, a₂, ha₂, h1, h2⟩
        refine ⟨t • a₁, Submodule.smul_mem _ t ha₁, t • a₂, Submodule.smul_mem _ t ha₂, ?_, ?_⟩
        · convert Submodule.smul_mem _ t h1 using 1; simp only [map_smul, smul_sub]
        · convert Submodule.smul_mem _ t h2 using 1; simp only [map_smul, smul_add] }
  obtain ⟨H, hH⟩ : (T ⊓ Submodule.span Λ (G : Set (AlexanderSpanierCochain₂ S D Λ (q + 1)))).FG :=
    (isNoetherian_submodule.1 (isNoetherian_of_fg_of_noetherian _ ⟨G, rfl⟩)) _ inf_le_right
  have hHT : ∀ h ∈ H, ∃ a₁ ∈ cpt Λ Γ U₁' q, ∃ a₂ ∈ cpt Λ Γ U₂' q,
      dif q a₁ - h ∈ N (q + 1) ∧ dif q a₂ + h ∈ N (q + 1) := fun h hh =>
    (show h ∈ T ⊓ _ from hH ▸ Submodule.subset_span hh).1
  choose! a₁ ha₁ a₂ ha₂ hd₁ hd₂ using hHT
  let E : Finset (AlexanderSpanierCochain₂ S D Λ q) := H.image fun h => a₁ h + a₂ h
  let M := Submodule.span Λ ((F₁ ∪ F₂ ∪ E : Finset _) : Set (AlexanderSpanierCochain₂ S D Λ q)) ⊔ coboundaryFamily₂ (cpt Λ Γ V) q ⊔ N q
  have hM : ∀ (F : Finset (AlexanderSpanierCochain₂ S D Λ q)) (W : Set (S × D)), F ⊆ F₁ ∪ F₂ ∪ E → W ⊆ V →
      Submodule.span Λ (F : Set (AlexanderSpanierCochain₂ S D Λ q)) ⊔ coboundaryFamily₂ (cpt Λ Γ W) q ⊔ N q ≤ M := fun F W hF hW =>
    sup_le_sup_right (sup_le_sup (Submodule.span_mono (by exact_mod_cast hF))
      (boundaries_mono₂ (fun k => DiagonalVanishingSplitting.cpt_mono hW k) q)) _
  let Q : Submodule Λ (AlexanderSpanierCochain₂ S D Λ (q + 1)) :=
    { carrier := {g | ∃ b₁ ∈ cpt Λ Γ U₁' q, ∃ b₂ ∈ cpt Λ Γ U₂' q, dif q b₁ - g ∈ N (q + 1) ∧
        dif q b₂ + g ∈ N (q + 1) ∧ b₁ + b₂ ∈ M}
      add_mem' := by
        rintro g g' ⟨a₁, ha₁, a₂, ha₂, h1, h2, h3⟩ ⟨a₁', ha₁', a₂', ha₂', h1', h2', h3'⟩
        refine ⟨a₁ + a₁', add_mem ha₁ ha₁', a₂ + a₂', add_mem ha₂ ha₂', ?_, ?_, ?_⟩
        · convert add_mem h1 h1' using 1; simp only [map_add]; abel
        · convert add_mem h2 h2' using 1; simp only [map_add]; abel
        · convert add_mem h3 h3' using 1; abel
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp, by simp, by simp⟩
      smul_mem' := by
        rintro t g ⟨a₁, ha₁, a₂, ha₂, h1, h2, h3⟩
        refine ⟨t • a₁, Submodule.smul_mem _ t ha₁, t • a₂, Submodule.smul_mem _ t ha₂, ?_, ?_, ?_⟩
        · convert Submodule.smul_mem _ t h1 using 1; simp only [map_smul, smul_sub]
        · convert Submodule.smul_mem _ t h2 using 1; simp only [map_smul, smul_add]
        · convert Submodule.smul_mem _ t h3 using 1; simp only [smul_add] }
  have hHQ : Submodule.span Λ (H : Set (AlexanderSpanierCochain₂ S D Λ (q + 1))) ≤ Q := Submodule.span_le.2 fun h hh =>
    ⟨a₁ h, ha₁ h hh, a₂ h, ha₂ h hh, hd₁ h hh, hd₂ h hh, (hM {a₁ h + a₂ h} V
      (by intro x hx; simp only [Finset.mem_singleton] at hx; subst hx
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hh)) le_rfl)
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span (by simp))))⟩
  refine ⟨F₁ ∪ F₂ ∪ E, fun c hc hdc => ?_⟩
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.1 (hsup hc)
  have hz1 : dif q x₁ ∈ cpt Λ Γ U₁ (q + 1) := dif_cpt hx₁
  have hz2 : dif q x₁ ∈ cpt Λ Γ U₂ (q + 1) := by
    have := sub_mem (nz_le_cpt U₂ (q + 1) hdc) (dif_cpt hx₂)
    rwa [map_add, add_sub_cancel_right] at this
  have hdz : dif (q + 1) (dif q x₁) ∈ N (q + 2) := by rw [CoboundaryZigzag.dif_dif]; exact zero_mem _
  obtain ⟨gd, hgd, w, hw, hz⟩ := Submodule.mem_sup.1 (hG _ (hinf ⟨hz1, hz2⟩) hdz)
  obtain ⟨g, hg, d, hd, rfl⟩ := Submodule.mem_sup.1 hgd
  obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.1 hd
  have hbm₁ : b ∈ cpt Λ Γ U₁' q := DiagonalVanishingSplitting.cpt_mono Set.inter_subset_left q hb
  have hbm₂ : b ∈ cpt Λ Γ U₂' q := DiagonalVanishingSplitting.cpt_mono Set.inter_subset_right q hb
  have hgT : g ∈ T := ⟨x₁ - b, sub_mem (DiagonalVanishingSplitting.cpt_mono h₁ q hx₁) hbm₁, x₂ + b,
    add_mem (DiagonalVanishingSplitting.cpt_mono h₂ q hx₂) hbm₂,
    by convert hw using 1; rw [map_sub, ← hz]; abel,
    by convert sub_mem hdc hw using 1; rw [map_add, map_add, ← hz]; abel⟩
  have hgQ : g ∈ Q := hHQ (hH ▸ ⟨hgT, hg⟩)
  obtain ⟨b₁, hb₁, b₂, hb₂, k1, k2, k3⟩ := hgQ
  have he₁ : x₁ - b - b₁ ∈ M := by
    refine hM F₁ V₁ (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)) k₁ (hF₁ _
      (sub_mem (sub_mem (DiagonalVanishingSplitting.cpt_mono h₁ q hx₁) hbm₁) hb₁) ?_)
    convert sub_mem hw k1 using 1; rw [map_sub, map_sub, ← hz]; abel
  have he₂ : x₂ + b - b₂ ∈ M := by
    refine hM F₂ V₂ (fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)) k₂ (hF₂ _
      (sub_mem (add_mem (DiagonalVanishingSplitting.cpt_mono h₂ q hx₂) hbm₂) hb₂) ?_)
    convert sub_mem (sub_mem hdc hw) k2 using 1; rw [map_sub, map_add, map_add, ← hz]; abel
  convert add_mem (add_mem he₁ he₂) k3 using 1; abel

end ArithmeticGroupCohomology.WilderProperty
end
end
section
open Topology Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.WilderProperty
open ArithmeticGroupCohomology.Top
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]

def slice₄ (σ : S) (A : Set D) : Set (S × D) := {p | p.1 = σ ∧ p.2 ∈ A}

theorem cpc_slab_of_isCompact (σ : S) {A : Set D} (hA : IsCompact A) : Cpc (slice₄ σ A) := by
  refine ⟨(Set.finite_singleton σ).subset ?_, fun τ => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact hp.1
  · by_cases h : τ = σ
    · subst h; simpa [slice₄] using hA
    · convert isCompact_empty; ext x; simp [slice₄, h]

theorem mem_saturation_slab_iff {σ τ : S} {A : Set D} {y : D} :
    (τ, y) ∈ sat Γ (slice₄ σ A) ↔ ∃ γ : Γ, γ • σ = τ ∧ γ⁻¹ • y ∈ A := by
  constructor
  · rintro ⟨γ, h1, h2⟩
    refine ⟨γ⁻¹, ?_, by simpa using h2⟩
    rw [← h1]; simp
  · rintro ⟨γ, h1, h2⟩
    exact ⟨γ⁻¹, by simp [← h1], by simpa using h2⟩

variable {σ : S} {V₀ K : Set D}

theorem small_uniq (hS : Small Γ σ V₀) {τ : S} {x : D} {γ γ' : Γ} (h : γ • σ = τ) (h' : γ' • σ = τ)
    (hx : γ⁻¹ • x ∈ V₀) (hx' : γ'⁻¹ • x ∈ V₀) : γ = γ' := by
  have := hS.2 (γ'⁻¹ * γ) (by rw [mul_smul, h, ← h', inv_smul_smul])
    ⟨γ⁻¹ • x, hx, by rwa [mul_smul, smul_inv_smul]⟩
  exact (inv_mul_eq_one.1 this).symm

variable (Λ Γ) in
def translateExtension (σ : S) (K : Set D) (q : ℕ) : AlexanderSpanierCochain₂ Unit D Λ q →ₗ[Λ] AlexanderSpanierCochain₂ S D Λ q where
  toFun g τ x := if h : ∃ γ : Γ, γ • σ = τ ∧ γ⁻¹ • x 0 ∈ K then g () fun i => h.choose⁻¹ • x i else 0
  map_add' g g' := by funext τ x; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' t g := by funext τ x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem ext_eq (hS : Small Γ σ V₀) (hKV : K ⊆ V₀) {q : ℕ} {g : AlexanderSpanierCochain₂ Unit D Λ q} {τ : S} {x : Fin (q + 1) → D}
    {γ : Γ} (h : γ • σ = τ) (hx : γ⁻¹ • x 0 ∈ K) : translateExtension Λ Γ σ K q g τ x = g () fun i => γ⁻¹ • x i := by
  have h' : ∃ γ : Γ, γ • σ = τ ∧ γ⁻¹ • x 0 ∈ K := ⟨γ, h, hx⟩
  simp only [translateExtension, LinearMap.coe_mk, AddHom.coe_mk, dif_pos h']
  rw [small_uniq hS h'.choose_spec.1 h (hKV h'.choose_spec.2) (hKV hx)]

theorem ext_zero {q : ℕ} {g : AlexanderSpanierCochain₂ Unit D Λ q} {τ : S} {x : Fin (q + 1) → D}
    (h : ¬ ∃ γ : Γ, γ • σ = τ ∧ γ⁻¹ • x 0 ∈ K) : translateExtension Λ Γ σ K q g τ x = 0 := by
  simp only [translateExtension, LinearMap.coe_mk, AddHom.coe_mk, dif_neg h]

theorem ext_near {n : ℕ} (hn : Nice S D Γ n) (hS : Small Γ σ V₀) (hK : IsCompact K) (hKV : K ⊆ V₀) {q : ℕ}
    (g : AlexanderSpanierCochain₂ Unit D Λ q) (τ : S) (y : D)
    (hg : ∀ γ : Γ, γ • σ = τ → γ⁻¹ • y ∈ K → ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => γ⁻¹ • y), g () x = 0) :
    ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => y), translateExtension Λ Γ σ K q g τ x = 0 := by
  have := hn.cts
  have := DiagonalVanishingSplitting.nice_t2 hn
  have := DiagonalVanishingSplitting.nice_lc hn
  obtain ⟨N, hN, hyN⟩ := exists_compact_mem_nhds y
  have hfin := hn.prop _ (hN.union hK) τ σ
  have h0 : Tendsto (fun x : Fin (q + 1) → D => x 0) (𝓝 fun _ => y) (𝓝 y) := (continuous_apply 0).tendsto _
  have hev : ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => y),
      ∀ γ' ∈ {γ : Γ | (∃ z ∈ N ∪ K, γ • z ∈ N ∪ K) ∧ γ • τ = σ},
        γ' • x 0 ∉ K ∨ g () (fun i => γ' • x i) = 0 := by
    refine (hfin.eventually_all).2 fun γ' hγ' => ?_
    by_cases hy : γ' • y ∈ K
    · have hc : Continuous fun x : Fin (q + 1) → D => fun i => γ' • x i :=
        continuous_pi fun i => (continuous_const_smul γ').comp (continuous_apply i)
      have := hg γ'⁻¹ (by rw [← hγ'.2, inv_smul_smul]) (by simpa using hy)
      simp only [inv_inv] at this
      exact ((hc.tendsto _).eventually this).mono fun x hx => Or.inr hx
    · have ho : IsOpen {z : D | γ' • z ∉ K} := hK.isClosed.isOpen_compl.preimage (continuous_const_smul γ')
      exact (h0.eventually (ho.mem_nhds hy)).mono fun x hx => Or.inl hx
  filter_upwards [hev, h0.eventually hyN] with x hx hxN
  by_cases h : ∃ γ : Γ, γ • σ = τ ∧ γ⁻¹ • x 0 ∈ K
  · obtain ⟨γ, h1, h2⟩ := h
    rw [ext_eq hS hKV h1 h2]
    have hm : γ⁻¹ ∈ {γ : Γ | (∃ z ∈ N ∪ K, γ • z ∈ N ∪ K) ∧ γ • τ = σ} :=
      ⟨⟨x 0, Or.inl hxN, Or.inr h2⟩, by rw [← h1, inv_smul_smul]⟩
    rcases hx γ⁻¹ hm with h3 | h3
    · exact absurd h2 h3
    · exact h3
  · exact ext_zero h

theorem ext_invt (hS : Small Γ σ V₀) (hKV : K ⊆ V₀) {q : ℕ} (g : AlexanderSpanierCochain₂ Unit D Λ q) :
    translateExtension Λ Γ σ K q g ∈ invt Λ Γ q := by
  intro δ τ x
  by_cases h : ∃ γ : Γ, γ • σ = τ ∧ γ⁻¹ • x 0 ∈ K
  · obtain ⟨γ, h1, h2⟩ := h
    rw [ext_eq hS hKV h1 h2, ext_eq (γ := δ * γ) hS hKV (by rw [mul_smul, h1])
      (by simpa [mul_inv_rev, mul_smul] using h2)]
    simp [mul_inv_rev, mul_smul]
  · rw [ext_zero h, ext_zero]
    rintro ⟨γ, h1, h2⟩
    exact h ⟨δ⁻¹ * γ, by rw [mul_smul, h1, inv_smul_smul], by simpa [mul_inv_rev, mul_smul] using h2⟩

theorem ext_neg {n : ℕ} (hn : Nice S D Γ n) (hS : Small Γ σ V₀) (hK : IsCompact K) (hKV : K ⊆ V₀) {q : ℕ}
    {K₀ : Set D} {g : AlexanderSpanierCochain₂ Unit D Λ q} (hg : g ∈ locallyZeroCochains Λ K₀ᶜ q) :
    translateExtension Λ Γ σ K q g ∈ neg Λ Γ (sat Γ (slice₄ σ K₀))ᶜ q := by
  refine ⟨ext_invt hS hKV g, fun p hp => ?_⟩
  obtain ⟨τ, y⟩ := p
  refine ext_near hn hS hK hKV g τ y fun γ h1 _ => hg ((), γ⁻¹ • y) ?_
  show γ⁻¹ • y ∉ K₀
  intro h; exact hp (mem_saturation_slab_iff.2 ⟨γ, h1, h⟩)

theorem ext_nz {n : ℕ} (hn : Nice S D Γ n) (hS : Small Γ σ V₀) (hK : IsCompact K) (hKV : K ⊆ V₀) {q : ℕ}
    {g : AlexanderSpanierCochain₂ Unit D Λ q} (hg : g ∈ locallyZeroCochains Λ (Set.univ : Set D) q) :
    translateExtension Λ Γ σ K q g ∈ neg Λ Γ Set.univ q :=
  ⟨ext_invt hS hKV g, fun p _ => ext_near hn hS hK hKV g p.1 p.2 fun γ _ _ => hg ((), γ⁻¹ • p.2) trivial⟩

theorem dif_near {S' : Type} {q : ℕ} {f : AlexanderSpanierCochain₂ S' D Λ q} {σ' : S'} {y : D}
    (h : ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => y), f σ' x = 0) :
    ∀ᶠ x in 𝓝 (fun _ : Fin (q + 2) => y), dif q f σ' x = 0 := by
  have h1 : ∀ i : Fin (q + 2), ∀ᶠ x in 𝓝 (fun _ : Fin (q + 2) => y), f σ' (fun j => x (i.succAbove j)) = 0 :=
    fun i => ((continuous_pi fun j => continuous_apply _ :
      Continuous fun x : Fin (q + 2) → D => fun j => x (i.succAbove j)).tendsto (fun _ : Fin (q + 2) => y)).eventually h
  filter_upwards [eventually_all.2 h1] with x hx
  change ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) * f σ' (fun j => x (i.succAbove j)) = 0
  simp [hx]

theorem ext_dif {n : ℕ} (hn : Nice S D Γ n) (hS : Small Γ σ V₀) (hK : IsCompact K) (hKV : K ⊆ V₀) {q : ℕ}
    {K₀ A' : Set D} (hA' : IsOpen A') (h0 : K₀ ⊆ A') (hA'K : A' ⊆ K) {g : AlexanderSpanierCochain₂ Unit D Λ q}
    (hg : g ∈ locallyZeroCochains Λ K₀ᶜ q) :
    dif q (translateExtension Λ Γ σ K q g) - translateExtension Λ Γ σ K (q + 1) (dif q g) ∈ neg Λ Γ Set.univ (q + 1) := by
  have := hn.cts
  refine ⟨sub_mem (dif_invt (ext_invt hS hKV g)) (ext_invt hS hKV _), fun p _ => ?_⟩
  obtain ⟨τ, y⟩ := p
  by_cases hc : ∃ γ : Γ, γ • σ = τ ∧ γ⁻¹ • y ∈ K₀
  · obtain ⟨γ, h1, h2⟩ := hc
    have ho : IsOpen {z : D | γ⁻¹ • z ∈ A'} := hA'.preimage (continuous_const_smul γ⁻¹)
    have hev : ∀ i : Fin (q + 2), ∀ᶠ x in 𝓝 (fun _ : Fin (q + 2) => y), γ⁻¹ • x i ∈ A' := fun i =>
      ((continuous_apply i).tendsto (fun _ : Fin (q + 2) => y)).eventually_mem (ho.mem_nhds (h0 h2))
    filter_upwards [eventually_all.2 hev] with x hx
    have e1 : translateExtension Λ Γ σ K (q + 1) (dif q g) τ x = dif q g () (fun i => γ⁻¹ • x i) :=
      ext_eq hS hKV h1 (hA'K (hx 0))
    have e2 : ∀ i : Fin (q + 2), translateExtension Λ Γ σ K q g τ (fun j => x (i.succAbove j)) =
        g () (fun j => γ⁻¹ • x (i.succAbove j)) := fun i => ext_eq hS hKV h1 (hA'K (hx _))
    show dif q (translateExtension Λ Γ σ K q g) τ x - translateExtension Λ Γ σ K (q + 1) (dif q g) τ x = 0
    rw [e1, sub_eq_zero]
    simp only [dif, LinearMap.coe_mk, AddHom.coe_mk, e2]
  · simp only [not_exists, not_and] at hc
    have hg' : ∀ γ : Γ, γ • σ = τ → γ⁻¹ • y ∈ K →
        ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => γ⁻¹ • y), g () x = 0 := fun γ h1 _ =>
      hg ((), γ⁻¹ • y) (hc γ h1)
    have k1 := dif_near (σ' := τ) (ext_near hn hS hK hKV g τ y hg')
    have k2 := ext_near hn hS hK hKV (dif q g) τ y fun γ h1 h2 => dif_near (hg' γ h1 h2)
    filter_upwards [k1, k2] with x hx hx'
    show dif q (translateExtension Λ Γ σ K q g) τ x - translateExtension Λ Γ σ K (q + 1) (dif q g) τ x = 0
    rw [hx, hx', sub_zero]

end ArithmeticGroupCohomology.WilderProperty
end
end
section
open Topology Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.WilderProperty
open ArithmeticGroupCohomology.Top
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]

variable (Λ) in
def HasFGExactCompactCohomologyImage (q : ℕ) (A A' : Set D) : Prop := ∃ F : Finset (AlexanderSpanierCochain₂ Unit D Λ q),
  ∀ g ∈ cyc (compactSupportCochains Λ A) q, g ∈ Submodule.span Λ (F : Set (AlexanderSpanierCochain₂ Unit D Λ q)) ⊔ coboundaryFamily₂ (compactSupportCochains Λ A') q

theorem van_anti {S' : Type} {U U' : Set (S' × D)} (h : U' ⊆ U) (q : ℕ) : van Λ U q ≤ van Λ U' q :=
  fun _ hf p hp => hf p (h hp)

theorem mem_cpt0_iff_exists_isCompact {V : Set D} {q : ℕ} {g : AlexanderSpanierCochain₂ Unit D Λ q} :
    g ∈ compactSupportCochains Λ V q ↔ ∃ C, IsCompact C ∧ C ⊆ V ∧ g ∈ locallyZeroCochains Λ Cᶜ q := by
  constructor
  · intro hg
    let P : Submodule Λ (AlexanderSpanierCochain₂ Unit D Λ q) :=
      { carrier := {g | ∃ C, IsCompact C ∧ C ⊆ V ∧ g ∈ locallyZeroCochains Λ Cᶜ q}
        add_mem' := by
          rintro f g ⟨C, hC, hCV, hf⟩ ⟨C', hC', hCV', hg⟩
          exact ⟨C ∪ C', hC.union hC', Set.union_subset hCV hCV',
            add_mem (van_anti (U' := {p : Unit × D | p.2 ∈ (C ∪ C')ᶜ}) (fun p (hp : p.2 ∉ C ∪ C') (h : p.2 ∈ C) => hp (Or.inl h)) q hf)
              (van_anti (U' := {p : Unit × D | p.2 ∈ (C ∪ C')ᶜ}) (fun p (hp : p.2 ∉ C ∪ C') (h : p.2 ∈ C') => hp (Or.inr h)) q hg)⟩
        zero_mem' := ⟨∅, isCompact_empty, Set.empty_subset _, zero_mem _⟩
        smul_mem' := by rintro t f ⟨C, hC, hCV, hf⟩; exact ⟨C, hC, hCV, Submodule.smul_mem _ t hf⟩ }
    have hle : compactSupportCochains Λ V q ≤ P := iSup₂_le fun C hC f hf => ⟨C, hC.1, hC.2, hf⟩
    exact hle hg
  · rintro ⟨C, hC, hCV, hg⟩
    exact (le_iSup₂_of_le (f := fun C (_ : C ∈ {C | IsCompact C ∧ C ⊆ V}) => locallyZeroCochains Λ Cᶜ q) C ⟨hC, hCV⟩ le_rfl) hg

theorem sat_sat {p : S × D} {C B : Set (S × D)} (hp : p ∈ sat Γ C) (hC : C ⊆ sat Γ B) : p ∈ sat Γ B := by
  obtain ⟨γ, hγ⟩ := hp
  obtain ⟨γ', hγ'⟩ := hC hγ
  exact ⟨γ' * γ, by rwa [mul_smul]⟩

variable {σ : S} {V₀ K : Set D}

theorem small_mem (hS : Small Γ σ V₀) {A : Set D} (hAV : A ⊆ V₀) {y : D} (hy : y ∈ V₀)
    (h : (σ, y) ∈ sat Γ (slice₄ σ A)) : y ∈ A := by
  obtain ⟨γ, h1, h2⟩ := mem_saturation_slab_iff.1 h
  have := hS.2 γ⁻¹ (by rw [inv_smul_eq_iff, h1]) ⟨y, hy, hAV h2⟩
  rwa [this, one_smul] at h2

def rest (σ : S) (K : Set D) (q : ℕ) (f : AlexanderSpanierCochain₂ S D Λ q) : AlexanderSpanierCochain₂ Unit D Λ q := fun _ x => if x 0 ∈ K then f σ x else 0

theorem res_nz {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ van Λ (Set.univ : Set (S × D)) q) :
    rest σ K q f ∈ locallyZeroCochains Λ (Set.univ : Set D) q := fun p _ =>
  (hf (σ, p.2) trivial).mono fun x hx => by simp only [rest, hx, ite_self]

theorem res_supp {n : ℕ} (hn : Nice S D Γ n) (hS : Small Γ σ V₀) (hK : IsCompact K) (hKV : K ⊆ V₀)
    {A : Set D} (hAK : A ⊆ K) {C : Set (S × D)} (hC : Cpc C) (hCA : C ⊆ sat Γ (slice₄ σ A)) {q : ℕ}
    {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ van Λ (sat Γ C)ᶜ q) : rest σ K q f ∈ compactSupportCochains Λ A q := by
  have := DiagonalVanishingSplitting.nice_t2 hn
  refine mem_cpt0_iff_exists_isCompact.2 ⟨K ∩ {y | (σ, y) ∈ sat Γ C}, hK.inter_right (DiagonalVanishingSplitting.sat_closed hn hC σ),
    fun y hy => small_mem hS (hAK.trans hKV) (hKV hy.1) (sat_sat hy.2 hCA), fun p hp => ?_⟩
  have h0 : Tendsto (fun x : Fin (q + 1) → D => x 0) (𝓝 fun _ => p.2) (𝓝 p.2) := (continuous_apply 0).tendsto _
  by_cases hy : p.2 ∈ K
  · have h2 : (σ, p.2) ∉ sat Γ C := fun h => hp ⟨hy, h⟩
    exact (hf (σ, p.2) h2).mono fun x hx => by simp only [rest, hx, ite_self]
  · exact (h0.eventually (hK.isClosed.isOpen_compl.mem_nhds hy)).mono fun x hx => by
      simp only [rest, if_neg (show x 0 ∉ K from hx)]

theorem res_dif {n : ℕ} (hn : Nice S D Γ n) (hS : Small Γ σ V₀) (hK : IsCompact K) (hKV : K ⊆ V₀)
    {A : Set D} (hA : IsOpen A) (hAK : A ⊆ K) {C : Set (S × D)} (hCA : C ⊆ sat Γ (slice₄ σ A)) {q : ℕ}
    {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ van Λ (sat Γ C)ᶜ q) :
    dif q (rest σ K q f) - rest σ K (q + 1) (dif q f) ∈ locallyZeroCochains Λ (Set.univ : Set D) (q + 1) := by
  have := DiagonalVanishingSplitting.nice_t2 hn
  rintro ⟨_, y⟩ _
  by_cases hc : (σ, y) ∈ sat Γ C
  · by_cases hy : y ∈ K
    · have hyA := small_mem hS (hAK.trans hKV) (hKV hy) (sat_sat hc hCA)
      have hev : ∀ i : Fin (q + 2), ∀ᶠ x in 𝓝 (fun _ : Fin (q + 2) => y), x i ∈ A := fun i =>
        ((continuous_apply i).tendsto (fun _ : Fin (q + 2) => y)).eventually_mem (hA.mem_nhds hyA)
      filter_upwards [eventually_all.2 hev] with x hx
      show dif q (rest σ K q f) () x - rest σ K (q + 1) (dif q f) () x = 0
      simp only [dif, LinearMap.coe_mk, AddHom.coe_mk, rest, if_pos (hAK (hx 0)), if_pos (hAK (hx _)), sub_self]
    · have hev : ∀ i : Fin (q + 2), ∀ᶠ x in 𝓝 (fun _ : Fin (q + 2) => y), x i ∉ K := fun i =>
        ((continuous_apply i).tendsto (fun _ : Fin (q + 2) => y)).eventually_mem
          (hK.isClosed.isOpen_compl.mem_nhds hy)
      filter_upwards [eventually_all.2 hev] with x hx
      show dif q (rest σ K q f) () x - rest σ K (q + 1) (dif q f) () x = 0
      simp only [dif, LinearMap.coe_mk, AddHom.coe_mk, rest, if_neg (hx 0), if_neg (hx _), mul_zero,
        Finset.sum_const_zero, sub_self]
  · have h1 : ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => y), rest σ K q f () x = 0 :=
      (hf (σ, y) hc).mono fun x hx => by simp only [rest, hx, ite_self]
    have h2 : ∀ᶠ x in 𝓝 (fun _ : Fin (q + 2) => y), rest σ K (q + 1) (dif q f) () x = 0 :=
      (dif_near (σ' := σ) (hf (σ, y) hc)).mono fun x hx => by simp only [rest, hx, ite_self]
    filter_upwards [dif_near h1, h2] with x hx hx'
    show dif q (rest σ K q f) () x - rest σ K (q + 1) (dif q f) () x = 0
    rw [hx, hx', sub_zero]

theorem ext_res_apply (hS : Small Γ σ V₀) (hKV : K ⊆ V₀) {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hi : f ∈ invt Λ Γ q)
    (τ : S) (x : Fin (q + 1) → D) :
    translateExtension Λ Γ σ K q (rest σ K q f) τ x = if (∃ γ : Γ, γ • σ = τ ∧ γ⁻¹ • x 0 ∈ K) then f τ x else 0 := by
  by_cases h : ∃ γ : Γ, γ • σ = τ ∧ γ⁻¹ • x 0 ∈ K
  · obtain ⟨γ, h1, h2⟩ := h
    rw [ext_eq hS hKV h1 h2, if_pos ⟨γ, h1, h2⟩]
    dsimp only [rest]
    rw [if_pos h2, ← hi γ σ, h1]
    simp
  · rw [ext_zero h, if_neg h]

theorem ext_res (hS : Small Γ σ V₀) (hKV : K ⊆ V₀) {A : Set D} (hA : IsOpen A) (hAK : A ⊆ K)
    {C : Set (S × D)} (hCA : C ⊆ sat Γ (slice₄ σ A)) {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ neg Λ Γ (sat Γ C)ᶜ q)
    [ContinuousConstSMul Γ D] :
    translateExtension Λ Γ σ K q (rest σ K q f) - f ∈ neg Λ Γ Set.univ q := by
  refine ⟨sub_mem (ext_invt hS hKV _) hf.1, fun p _ => ?_⟩
  obtain ⟨τ, y⟩ := p
  by_cases hc : (τ, y) ∈ sat Γ C
  · obtain ⟨γ, h1, h2⟩ := mem_saturation_slab_iff.1 (sat_sat hc hCA)
    have ho : IsOpen {z : D | γ⁻¹ • z ∈ A} := hA.preimage (continuous_const_smul γ⁻¹)
    filter_upwards [((continuous_apply 0).tendsto (fun _ : Fin (q + 1) => y)).eventually_mem
      (ho.mem_nhds h2)] with x hx
    show translateExtension Λ Γ σ K q (rest σ K q f) τ x - f τ x = 0
    rw [ext_res_apply hS hKV hf.1, if_pos ⟨γ, h1, hAK hx⟩, sub_self]
  · filter_upwards [hf.2 (τ, y) hc] with x hx
    show translateExtension Λ Γ σ K q (rest σ K q f) τ x - f τ x = 0
    rw [ext_res_apply hS hKV hf.1]
    simp [hx]

theorem extn_mem_bnd_sup_neg {n : ℕ} (hn : Nice S D Γ n) (hS : Small Γ σ V₀) (hK : IsCompact K) (hKV : K ⊆ V₀)
    {A' : Set D} (hA' : IsOpen A') (hA'K : A' ⊆ K) :
    ∀ q, ∀ d ∈ coboundaryFamily₂ (compactSupportCochains Λ A') q, translateExtension Λ Γ σ K q d ∈
      coboundaryFamily₂ (cpt Λ Γ (sat Γ (slice₄ σ A'))) q ⊔ neg Λ Γ Set.univ q
  | 0, d, hd => by
    have : d = 0 := (Submodule.mem_bot Λ).1 hd
    rw [this, map_zero]; exact zero_mem _
  | k + 1, d, hd => by
    obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.1 hd
    obtain ⟨K₀, hK₀, hK₀A, hbK⟩ := mem_cpt0_iff_exists_isCompact.1 hb
    have e1 : translateExtension Λ Γ σ K k b ∈ cpt Λ Γ (sat Γ (slice₄ σ A')) k :=
      DiagonalVanishingSplitting.mem_cpt.2 ⟨slice₄ σ K₀, cpc_slab_of_isCompact σ hK₀, fun p hp => ⟨1, by simpa using ⟨hp.1, hK₀A hp.2⟩⟩,
        ext_neg hn hS hK hKV hbK⟩
    have e2 := ext_dif hn hS hK hKV hA' hK₀A hA'K hbK
    exact Submodule.mem_sup.2 ⟨dif k (translateExtension Λ Γ σ K k b), Submodule.mem_map_of_mem e1, _, neg_mem e2, by abel⟩

theorem transfer {n : ℕ} (hn : Nice S D Γ n) (hS : Small Γ σ V₀) (hK : IsCompact K) (hKV : K ⊆ V₀)
    (hE0 : IsExactFamily₂ (locallyZeroCochains Λ (Set.univ : Set D))) {A A' : Set D} (hA : IsOpen A) (hA' : IsOpen A') (hAA : A ⊆ A')
    (hA'K : A' ⊆ K) {q : ℕ} (h0 : HasFGExactCompactCohomologyImage Λ q A A') :
    HasFGCompactCohomologyImage Λ Γ q (sat Γ (slice₄ σ A)) (sat Γ (slice₄ σ A')) := by
  have := hn.cts
  obtain ⟨F, hF⟩ := h0
  refine ⟨F.image (translateExtension Λ Γ σ K q), fun c hc hdc => ?_⟩
  obtain ⟨C, hC, hCA, hcC⟩ := DiagonalVanishingSplitting.mem_cpt.1 hc
  have hAK := hAA.trans hA'K
  have hr : rest σ K q c ∈ compactSupportCochains Λ A q := res_supp hn hS hK hKV hAK hC hCA hcC.2
  have hdr : dif q (rest σ K q c) ∈ locallyZeroCochains Λ (Set.univ : Set D) (q + 1) := by
    have := add_mem (res_dif hn hS hK hKV hA hAK hCA hcC.2) (res_nz (K := K) (σ := σ) hdc.2)
    rwa [sub_add_cancel] at this
  obtain ⟨w, hw, hwr⟩ : ∃ w ∈ locallyZeroCochains Λ (Set.univ : Set D) q, dif q w = dif q (rest σ K q c) := by
    have hcy : dif q (rest σ K q c) ∈ cyc (locallyZeroCochains Λ (Set.univ : Set D)) (q + 1) :=
      ⟨hdr, LinearMap.mem_ker.2 (CoboundaryZigzag.dif_dif _ _)⟩
    exact Submodule.mem_map.1 (hE0 (q + 1) hcy)
  have hw0 : w ∈ compactSupportCochains Λ A q := mem_cpt0_iff_exists_isCompact.2 ⟨∅, isCompact_empty, Set.empty_subset _, by rwa [Set.compl_empty]⟩
  have hcyc : rest σ K q c - w ∈ cyc (compactSupportCochains Λ A) q :=
    ⟨sub_mem hr hw0, LinearMap.mem_ker.2 (by rw [map_sub, hwr, sub_self])⟩
  obtain ⟨s, hs, d, hd, hsd⟩ := Submodule.mem_sup.1 (hF _ hcyc)
  have hs' : translateExtension Λ Γ σ K q s ∈ Submodule.span Λ ((F.image (translateExtension Λ Γ σ K q) : Finset _) : Set (AlexanderSpanierCochain₂ S D Λ q)) := by
    rw [Finset.coe_image, ← Submodule.map_span]; exact Submodule.mem_map_of_mem hs
  have hd' := extn_mem_bnd_sup_neg hn hS hK hKV hA' hA'K q d hd
  have hwN := ext_nz hn hS hK hKV (σ := σ) hw
  have hER := ext_res hS hKV hA hAK hCA hcC
  have e : c = translateExtension Λ Γ σ K q s + translateExtension Λ Γ σ K q d + translateExtension Λ Γ σ K q w - (translateExtension Λ Γ σ K q (rest σ K q c) - c) := by
    rw [← map_add, hsd, ← map_add, sub_add_cancel, sub_sub_cancel]
  rw [e]
  refine sub_mem (add_mem (add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left hs')) ?_)
    (Submodule.mem_sup_right hwN)) (Submodule.mem_sup_right hER)
  exact (sup_le_sup_right le_sup_right _ :
    coboundaryFamily₂ (cpt Λ Γ (sat Γ (slice₄ σ A'))) q ⊔ neg Λ Γ Set.univ q ≤ _ ⊔ coboundaryFamily₂ (cpt Λ Γ (sat Γ (slice₄ σ A'))) q ⊔ _) hd'

end ArithmeticGroupCohomology.WilderProperty
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.WilderProperty
open ArithmeticGroupCohomology.Top
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]

section boxes
variable {m : ℕ} (e : D ≃ₜ (Fin m → ℝ))
abbrev BoxCorners (m : ℕ) : Type := (Fin m → ℝ) × (Fin m → ℝ)
def oBox (B : BoxCorners m) : Set D := {x | ∀ i, e x i ∈ Set.Ioo (B.1 i) (B.2 i)}
def Good (p : BoxCorners m × BoxCorners m) : Prop := ∀ i, p.2.1 i < p.1.1 i ∧ p.1.2 i < p.2.2 i
def meet (B C : BoxCorners m) : BoxCorners m := (B.1 ⊔ C.1, B.2 ⊓ C.2)
def midpointBox (B C : BoxCorners m) : BoxCorners m := (fun i => (B.1 i + C.1 i) / 2, fun i => (B.2 i + C.2 i) / 2)
def innerBoxUnion (L : List (BoxCorners m × BoxCorners m)) : Set D := {x | ∃ p ∈ L, x ∈ oBox e p.1}
def outerBoxUnion (L : List (BoxCorners m × BoxCorners m)) : Set D := {x | ∃ p ∈ L, x ∈ oBox e p.2}

theorem isOpen_openBox (B : BoxCorners m) : IsOpen (oBox e B) := by
  have : oBox e B = e ⁻¹' (Set.pi Set.univ fun i => Set.Ioo (B.1 i) (B.2 i)) := by ext x; simp [oBox]
  rw [this]; exact (isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioo).preimage e.continuous

theorem openBox_mono {B C : BoxCorners m} (h1 : ∀ i, C.1 i ≤ B.1 i) (h2 : ∀ i, B.2 i ≤ C.2 i) : oBox e B ⊆ oBox e C :=
  fun _ hx i => ⟨(h1 i).trans_lt (hx i).1, (hx i).2.trans_le (h2 i)⟩

theorem mem_openBox_meet {B C : BoxCorners m} {x : D} : x ∈ oBox e (meet B C) ↔ x ∈ oBox e B ∧ x ∈ oBox e C := by
  simp only [oBox, meet, Set.mem_ofPred_eq, Pi.sup_apply, Pi.inf_apply, Set.mem_Ioo, sup_lt_iff, lt_inf_iff]
  constructor
  · intro h; exact ⟨fun i => ⟨(h i).1.1, (h i).2.1⟩, fun i => ⟨(h i).1.2, (h i).2.2⟩⟩
  · rintro ⟨h, h'⟩ i; exact ⟨⟨(h i).1, (h' i).1⟩, (h i).2, (h' i).2⟩

theorem notMem_openBox_of_not_lt {B : BoxCorners m} (h : ¬ ∀ i, B.1 i < B.2 i) (x : D) : x ∉ oBox e B := fun hx =>
  h fun i => (hx i).1.trans (hx i).2

variable {e} in
theorem good_sub {p : BoxCorners m × BoxCorners m} (hp : Good p) : oBox e p.1 ⊆ oBox e p.2 :=
  openBox_mono e (fun i => (hp i).1.le) (fun i => (hp i).2.le)

theorem good_mid {p : BoxCorners m × BoxCorners m} (hp : Good p) : Good (midpointBox p.1 p.2, p.2) ∧ Good (p.1, midpointBox p.1 p.2) := by
  constructor <;> intro i <;> have := hp i <;> simp only [midpointBox] <;> constructor <;> linarith [this.1, this.2]

theorem good_meet {p r : BoxCorners m × BoxCorners m} (hp : Good p) (hr : Good r) :
    Good (meet r.1 p.1, meet (midpointBox r.1 r.2) (midpointBox p.1 p.2)) := by
  intro i
  have h1 := (good_mid hp).2 i
  have h2 := (good_mid hr).2 i
  simp only [meet, Pi.sup_apply, Pi.inf_apply]
  exact ⟨max_lt_max h2.1 h1.1, min_lt_min h2.2 h1.2⟩

theorem innerBoxUnion_cons (p : BoxCorners m × BoxCorners m) (L : List (BoxCorners m × BoxCorners m)) : innerBoxUnion e (p :: L) = innerBoxUnion e L ∪ oBox e p.1 := by
  ext x; simp only [innerBoxUnion, List.mem_cons, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨r, hr | hr, hx⟩
    · subst hr; exact Or.inr hx
    · exact Or.inl ⟨r, hr, hx⟩
  · rintro (⟨r, hr, hx⟩ | hx)
    · exact ⟨r, Or.inr hr, hx⟩
    · exact ⟨p, Or.inl rfl, hx⟩

theorem out_cons (p : BoxCorners m × BoxCorners m) (L : List (BoxCorners m × BoxCorners m)) : outerBoxUnion e (p :: L) = outerBoxUnion e L ∪ oBox e p.2 := by
  ext x; simp only [outerBoxUnion, List.mem_cons, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨r, hr | hr, hx⟩
    · subst hr; exact Or.inr hx
    · exact Or.inl ⟨r, hr, hx⟩
  · rintro (⟨r, hr, hx⟩ | hx)
    · exact ⟨r, Or.inr hr, hx⟩
    · exact ⟨p, Or.inl rfl, hx⟩
end boxes

variable {σ : S} {V₀ K : Set D}

theorem saturation_slab_mono {A B : Set D} (h : A ⊆ B) : sat Γ (slice₄ σ A) ⊆ sat Γ (slice₄ σ B) :=
  DiagonalVanishingSplitting.sat_mono fun _ hp => ⟨hp.1, h hp.2⟩

theorem saturation_slab_union (A B : Set D) : sat Γ (slice₄ σ (A ∪ B)) = sat Γ (slice₄ σ A) ∪ sat Γ (slice₄ σ B) := by
  ext ⟨τ, y⟩
  simp only [Set.mem_union, mem_saturation_slab_iff]
  constructor
  · rintro ⟨γ, h1, h2 | h2⟩
    · exact Or.inl ⟨γ, h1, h2⟩
    · exact Or.inr ⟨γ, h1, h2⟩
  · rintro (⟨γ, h1, h2⟩ | ⟨γ, h1, h2⟩)
    · exact ⟨γ, h1, Or.inl h2⟩
    · exact ⟨γ, h1, Or.inr h2⟩

theorem saturation_slab_inter (hS : Small Γ σ V₀) {A B : Set D} (hA : A ⊆ V₀) (hB : B ⊆ V₀) :
    sat Γ (slice₄ σ (A ∩ B)) = sat Γ (slice₄ σ A) ∩ sat Γ (slice₄ σ B) := by
  ext ⟨τ, y⟩
  simp only [Set.mem_inter_iff, mem_saturation_slab_iff]
  constructor
  · rintro ⟨γ, h1, h2, h3⟩; exact ⟨⟨γ, h1, h2⟩, ⟨γ, h1, h3⟩⟩
  · rintro ⟨⟨γ, h1, h2⟩, ⟨γ', h1', h3⟩⟩
    obtain rfl := small_uniq hS h1 h1' (hA h2) (hB h3)
    exact ⟨γ, h1, h2, h3⟩

theorem isInvariantOpen_saturation_slab [ContinuousConstSMul Γ D] {A : Set D} (hA : IsOpen A) : IsInvariantOpen Γ (sat Γ (slice₄ σ A)) := by
  refine ⟨fun τ => ?_, fun γ p hp => DiagonalVanishingSplitting.sat_smul γ hp⟩
  have : {y | (τ, y) ∈ sat Γ (slice₄ σ A)} = ⋃ γ : {γ : Γ // γ • σ = τ}, (fun y => (γ : Γ)⁻¹ • y) ⁻¹' A := by
    ext y; simp [mem_saturation_slab_iff]
  rw [this]; exact isOpen_iUnion fun γ => hA.preimage (continuous_const_smul _)

theorem fg_nil {q : ℕ} {U : Set (S × D)} (hU : ∀ p, p ∉ U) (V : Set (S × D)) : HasFGCompactCohomologyImage Λ Γ q U V := by
  refine ⟨∅, fun c hc _ => Submodule.mem_sup_right ?_⟩
  obtain ⟨C, _, hCU, hcC⟩ := DiagonalVanishingSplitting.mem_cpt.1 hc
  have : (sat Γ C)ᶜ = Set.univ := by
    ext p; simp only [Set.mem_compl_iff, Set.mem_univ, iff_true]
    rintro ⟨γ, h⟩; exact hU _ (hCU h)
  rwa [this] at hcC

theorem cpt0_mono {A A' : Set D} (h : A ⊆ A') (q : ℕ) : compactSupportCochains Λ A q ≤ compactSupportCochains Λ A' q := fun _ hg => by
  obtain ⟨C, hC, hCA, hgC⟩ := mem_cpt0_iff_exists_isCompact.1 hg
  exact mem_cpt0_iff_exists_isCompact.2 ⟨C, hC, hCA.trans h, hgC⟩

theorem hasFGExactCompactCohomologyImage_mono_right {q : ℕ} {A A' : Set D} (h0 : HasFGExactCompactCohomologyImage Λ q A A) (h : A ⊆ A') : HasFGExactCompactCohomologyImage Λ q A A' := by
  obtain ⟨F, hF⟩ := h0
  have hle : Submodule.span Λ (F : Set (AlexanderSpanierCochain₂ Unit D Λ q)) ⊔ coboundaryFamily₂ (compactSupportCochains Λ A) q ≤
      Submodule.span Λ (F : Set (AlexanderSpanierCochain₂ Unit D Λ q)) ⊔ coboundaryFamily₂ (compactSupportCochains Λ A') q :=
    sup_le_sup_left (boundaries_mono₂ (fun k => cpt0_mono h k) q) _
  exact ⟨F, fun g hg => hle (hF g hg)⟩

variable {m : ℕ} (e : D ≃ₜ (Fin m → ℝ))

theorem fg_box {n : ℕ} (hn : Nice S D Γ n) (hS : Small Γ σ V₀) (hK : IsCompact K) (hKV : K ⊆ V₀)
    (hE0 : IsExactFamily₂ (locallyZeroCochains Λ (Set.univ : Set D))) (hB : ∀ V, IsBox e V → ∀ q, HasFGExactCompactCohomologyImage Λ q V V)
    {p : BoxCorners m × BoxCorners m} (hp : Good p) (hpK : oBox e p.2 ⊆ K) (q : ℕ) :
    HasFGCompactCohomologyImage Λ Γ q (sat Γ (slice₄ σ (oBox e p.1))) (sat Γ (slice₄ σ (oBox e p.2))) := by
  by_cases hne : ∀ i, p.1.1 i < p.1.2 i
  · exact transfer hn hS hK hKV hE0 (isOpen_openBox e _) (isOpen_openBox e _) (good_sub hp) hpK
      (hasFGExactCompactCohomologyImage_mono_right (hB _ (Or.inr ⟨p.1.1, p.1.2, hne, rfl⟩) q) (good_sub hp))
  · refine fg_nil (fun r hr => ?_) _
    obtain ⟨τ, y⟩ := r
    obtain ⟨γ, _, h2⟩ := mem_saturation_slab_iff.1 hr
    exact notMem_openBox_of_not_lt e hne _ h2

theorem chart_boxes [IsNoetherianRing Λ] {n : ℕ} (hn : Nice S D Γ n) {s : S × D → Γ} (hs : IsSec Γ s)
    (hS : Small Γ σ V₀) (hK : IsCompact K) (hKV : K ⊆ V₀)
    (hE0 : IsExactFamily₂ (locallyZeroCochains Λ (Set.univ : Set D))) (hB : ∀ V, IsBox e V → ∀ q, HasFGExactCompactCohomologyImage Λ q V V) :
    ∀ (k : ℕ) (L : List (BoxCorners m × BoxCorners m)), L.length ≤ k → (∀ p ∈ L, Good p ∧ oBox e p.2 ⊆ K) →
      ∀ q, HasFGCompactCohomologyImage Λ Γ q (sat Γ (slice₄ σ (innerBoxUnion e L))) (sat Γ (slice₄ σ (outerBoxUnion e L)))
  | _, [], _, _, q => fg_nil (fun r hr => by
      obtain ⟨τ, y⟩ := r
      obtain ⟨γ, _, ⟨p, hp, _⟩⟩ := mem_saturation_slab_iff.1 hr
      exact (List.not_mem_nil hp).elim) _
  | 0, _ :: _, hL, _, _ => absurd hL (by simp)
  | k + 1, p :: L, hL, hg, q => by
    have := hn.cts
    have hL' : L.length ≤ k := by simpa using hL
    have hp := hg p (List.mem_cons_self ..)
    have hgL : ∀ r ∈ L, Good r ∧ oBox e r.2 ⊆ K := fun r hr => hg r (List.mem_cons_of_mem _ hr)
    let L₁ : List (BoxCorners m × BoxCorners m) := L.map fun r => (midpointBox r.1 r.2, r.2)
    let L₂ : List (BoxCorners m × BoxCorners m) := L.map fun r => (meet r.1 p.1, meet (midpointBox r.1 r.2) (midpointBox p.1 p.2))
    have hmid : ∀ r : BoxCorners m × BoxCorners m, Good r → oBox e r.1 ⊆ oBox e (midpointBox r.1 r.2) ∧ oBox e (midpointBox r.1 r.2) ⊆ oBox e r.2 :=
      fun r hr => ⟨good_sub (good_mid hr).2, good_sub (good_mid hr).1⟩
    have hg₁ : ∀ r ∈ L₁, Good r ∧ oBox e r.2 ⊆ K := by
      intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact ⟨(good_mid (hgL r hr).1).1, (hgL r hr).2⟩
    have hg₂ : ∀ r ∈ L₂, Good r ∧ oBox e r.2 ⊆ K := by
      intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      refine ⟨good_meet hp.1 (hgL r hr).1, fun x hx => ?_⟩
      exact (hgL r hr).2 ((hmid r (hgL r hr).1).2 ((mem_openBox_meet e).1 hx).1)
    have eI : innerBoxUnion e L ∩ oBox e p.1 = innerBoxUnion e L₂ := by
      ext x; simp only [innerBoxUnion, L₂, List.mem_map, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨r, hr, hx⟩, hx'⟩; exact ⟨_, ⟨r, hr, rfl⟩, (mem_openBox_meet e).2 ⟨hx, hx'⟩⟩
      · rintro ⟨_, ⟨r, hr, rfl⟩, hx⟩; exact ⟨⟨r, hr, ((mem_openBox_meet e).1 hx).1⟩, ((mem_openBox_meet e).1 hx).2⟩
    have eO : innerBoxUnion e L₁ ∩ oBox e (midpointBox p.1 p.2) = outerBoxUnion e L₂ := by
      ext x; simp only [innerBoxUnion, outerBoxUnion, L₁, L₂, List.mem_map, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨_, ⟨r, hr, rfl⟩, hx⟩, hx'⟩; exact ⟨_, ⟨r, hr, rfl⟩, (mem_openBox_meet e).2 ⟨hx, hx'⟩⟩
      · rintro ⟨_, ⟨r, hr, rfl⟩, hx⟩
        exact ⟨⟨_, ⟨r, hr, rfl⟩, ((mem_openBox_meet e).1 hx).1⟩, ((mem_openBox_meet e).1 hx).2⟩
    have eO₁ : outerBoxUnion e L₁ = outerBoxUnion e L := by
      ext x; simp only [outerBoxUnion, L₁, List.mem_map, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨r, hr, rfl⟩, hx⟩; exact ⟨r, hr, hx⟩
      · rintro ⟨r, hr, hx⟩; exact ⟨_, ⟨r, hr, rfl⟩, hx⟩
    have sI : innerBoxUnion e L ⊆ innerBoxUnion e L₁ := by
      rintro x ⟨r, hr, hx⟩; exact ⟨_, List.mem_map.2 ⟨r, hr, rfl⟩, (hmid r (hgL r hr).1).1 hx⟩
    have kI : innerBoxUnion e L₁ ⊆ K := by
      rintro x ⟨r, hr, hx⟩; exact (hg₁ r hr).2 (good_sub (hg₁ r hr).1 hx)
    have kL : innerBoxUnion e L ⊆ K := sI.trans kI
    have kP : oBox e p.1 ⊆ K := (good_sub hp.1).trans hp.2
    have kM : oBox e (midpointBox p.1 p.2) ⊆ K := ((hmid p hp.1).2).trans hp.2
    have oI : IsOpen (innerBoxUnion e L) := by
      have : innerBoxUnion e L = ⋃ r ∈ L, oBox e r.1 := by ext x; simp [innerBoxUnion]
      rw [this]; exact isOpen_biUnion fun r _ => isOpen_openBox e _
    have key := mv_step (q := q) (U₁ := sat Γ (slice₄ σ (innerBoxUnion e L))) (U₂ := sat Γ (slice₄ σ (oBox e p.1)))
      (U₁' := sat Γ (slice₄ σ (innerBoxUnion e L₁))) (U₂' := sat Γ (slice₄ σ (oBox e (midpointBox p.1 p.2))))
      (V₁ := sat Γ (slice₄ σ (outerBoxUnion e L))) (V₂ := sat Γ (slice₄ σ (oBox e p.2)))
      (V := sat Γ (slice₄ σ (outerBoxUnion e (p :: L))))
      (DiagonalVanishingSplitting.cpt_sup hn hs (isInvariantOpen_saturation_slab oI) (isInvariantOpen_saturation_slab (isOpen_openBox e _)) q)
      (DiagonalVanishingSplitting.cpt_inf hn (isInvariantOpen_saturation_slab oI) (isInvariantOpen_saturation_slab (isOpen_openBox e _)) (q + 1))
      (saturation_slab_mono sI) (saturation_slab_mono (hmid p hp.1).1)
      (saturation_slab_mono (by rw [out_cons]; exact Set.subset_union_left))
      (saturation_slab_mono (by rw [out_cons]; exact Set.subset_union_right))
      (by rw [← saturation_slab_inter hS (kL.trans hKV) (kP.trans hKV), ← saturation_slab_inter hS (kI.trans hKV)
            (kM.trans hKV), eI, eO]
          exact chart_boxes hn hs hS hK hKV hE0 hB k L₂ (by simpa [L₂] using hL') hg₂ (q + 1))
      (by rw [← eO₁]; exact chart_boxes hn hs hS hK hKV hE0 hB k L₁ (by simpa [L₁] using hL') hg₁ q)
      (fg_box e hn hS hK hKV hE0 hB (good_mid hp.1).1 hp.2 q)
    rwa [← saturation_slab_union, ← innerBoxUnion_cons] at key

end ArithmeticGroupCohomology.WilderProperty
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.WilderProperty
open ArithmeticGroupCohomology.Top
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
variable {σ : S} {V₀ K : Set D} {m : ℕ} (e : D ≃ₜ (Fin m → ℝ))

def ball (y : D) (ρ : ℝ) : BoxCorners m := (fun i => e y i - ρ, fun i => e y i + ρ)

theorem mem_ball_self (y : D) {ρ : ℝ} (hρ : 0 < ρ) : y ∈ oBox e (ball e y ρ) := fun i => by
  simp only [ball, Set.mem_Ioo]; constructor <;> linarith

theorem good_ball (y : D) {ρ ρ' : ℝ} (h : ρ < ρ') : Good (ball e y ρ, ball e y ρ') := fun i => by
  simp only [ball]; constructor <;> linarith

theorem exists_ball {A' : Set D} (hA' : IsOpen A') {y : D} (hy : y ∈ A') :
    ∃ ε > 0, ∀ x, (∀ i, e x i ∈ Set.Icc (e y i - ε) (e y i + ε)) → x ∈ A' := by
  have ho : IsOpen (e.symm ⁻¹' A') := hA'.preimage e.symm.continuous
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho (e y) (by simpa using hy)
  refine ⟨ε / 2, by positivity, fun x hx => ?_⟩
  have : e x ∈ Metric.ball (e y) ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i; rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(hx i).1, (hx i).2]
  simpa using hb this

theorem chart_open [IsNoetherianRing Λ] {n : ℕ} (hn : Nice S D Γ n) {s : S × D → Γ} (hs : IsSec Γ s)
    (hS : Small Γ σ V₀) (hK : IsCompact K) (hKV : K ⊆ V₀)
    (hE0 : IsExactFamily₂ (locallyZeroCochains Λ (Set.univ : Set D))) (hB : ∀ V, IsBox e V → ∀ q, HasFGExactCompactCohomologyImage Λ q V V)
    {A A' Kc : Set D} (hA' : IsOpen A') (hKc : IsCompact Kc) (hAK : A ⊆ Kc) (hKA : Kc ⊆ A') (hA'K : A' ⊆ K)
    (q : ℕ) : HasFGCompactCohomologyImage Λ Γ q (sat Γ (slice₄ σ A)) (sat Γ (slice₄ σ A')) := by
  have hr : ∀ y ∈ Kc, ∃ ε > 0, ∀ x, (∀ i, e x i ∈ Set.Icc (e y i - ε) (e y i + ε)) → x ∈ A' :=
    fun y hy => exists_ball e hA' (hKA hy)
  choose! ε hε hεA using hr
  let P : D → BoxCorners m × BoxCorners m := fun y => (ball e y (ε y / 2), ball e y (ε y))
  have hPg : ∀ y ∈ Kc, Good (P y) := fun y hy => good_ball e y (by linarith [hε y hy])
  have hPK : ∀ y ∈ Kc, oBox e (P y).2 ⊆ A' := fun y hy x hx =>
    hεA y hy x fun i => Set.Ioo_subset_Icc_self (hx i)
  obtain ⟨b, hbK, hbf, hcov⟩ := hKc.elim_finite_subcover_image (b := Kc) (c := fun y => oBox e (P y).1)
    (fun y _ => isOpen_openBox e _) (fun y hy => Set.mem_biUnion hy (mem_ball_self e y (by linarith [hε y hy])))
  let L : List (BoxCorners m × BoxCorners m) := hbf.toFinset.toList.map P
  have hL : ∀ p ∈ L, Good p ∧ oBox e p.2 ⊆ K := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
    have hy' : y ∈ Kc := hbK ((Set.Finite.mem_toFinset hbf).1 (Finset.mem_toList.1 hy))
    exact ⟨hPg y hy', (hPK y hy').trans hA'K⟩
  have h1 : A ⊆ innerBoxUnion e L := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov (hAK hx))
    exact ⟨P y, List.mem_map.2 ⟨y, Finset.mem_toList.2 ((Set.Finite.mem_toFinset hbf).2 hy), rfl⟩, hxy⟩
  have h2 : outerBoxUnion e L ⊆ A' := by
    rintro x ⟨p, hp, hx⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
    exact hPK y (hbK ((Set.Finite.mem_toFinset hbf).1 (Finset.mem_toList.1 hy))) hx
  exact fg_mono (saturation_slab_mono h1) (saturation_slab_mono h2)
    (chart_boxes e hn hs hS hK hKV hE0 hB L.length L le_rfl hL q)

theorem small_exists {n : ℕ} (hn : Nice S D Γ n) (τ : S) (y : D) : ∃ V₀, y ∈ V₀ ∧ Small Γ τ V₀ := by
  classical
  have := hn.cts
  have := DiagonalVanishingSplitting.nice_t2 hn
  have := DiagonalVanishingSplitting.nice_lc hn
  obtain ⟨N, hN, hyN⟩ := exists_compact_mem_nhds y
  have hF := hn.prop N hN τ τ
  have hsep : ∀ γ : Γ, γ • τ = τ → γ ≠ 1 → ∃ u v : Set D, IsOpen u ∧ IsOpen v ∧ y ∈ u ∧ γ • y ∈ v ∧ Disjoint u v :=
    fun γ h1 h2 => t2_separation fun h => h2 (hn.free γ τ y h1 h.symm)
  choose! u v hu hv hyu hyv hdis using hsep
  let F := {γ : Γ | (∃ x ∈ N, γ • x ∈ N) ∧ γ • τ = τ}
  let O : Γ → Set D := fun γ => if γ • τ = τ ∧ γ ≠ 1 then u γ ∩ (fun x => γ • x) ⁻¹' v γ else Set.univ
  refine ⟨interior N ∩ ⋂ γ ∈ F, O γ, ⟨mem_interior_iff_mem_nhds.2 hyN, Set.mem_iInter₂.2 fun γ _ => ?_⟩,
    (isOpen_interior).inter (hF.isOpen_biInter fun γ _ => ?_), fun γ hγ ⟨x, hx, hγx⟩ => ?_⟩
  · simp only [O]; split_ifs with h
    · exact ⟨hyu γ h.1 h.2, hyv γ h.1 h.2⟩
    · trivial
  · simp only [O]; split_ifs with h
    · exact (hu γ h.1 h.2).inter ((hv γ h.1 h.2).preimage (continuous_const_smul γ))
    · exact isOpen_univ
  · by_contra h1
    have hmem : γ ∈ F := ⟨⟨x, interior_subset hx.1, interior_subset hγx.1⟩, hγ⟩
    have k1 := Set.mem_iInter₂.1 hx.2 γ hmem
    have k2 := Set.mem_iInter₂.1 hγx.2 γ hmem
    simp only [O, if_pos (And.intro hγ h1)] at k1 k2
    exact Set.disjoint_left.1 (hdis γ hγ h1) k2.1 k1.2

end ArithmeticGroupCohomology.WilderProperty
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.WilderProperty
open ArithmeticGroupCohomology.Top
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
variable {m : ℕ} (e : D ≃ₜ (Fin m → ℝ))

def cBox (B : BoxCorners m) : Set D := {x | ∀ i, e x i ∈ Set.Icc (B.1 i) (B.2 i)}

theorem isCompact_closedBox (B : BoxCorners m) : IsCompact (cBox e B) := by
  have : cBox e B = e ⁻¹' (Set.pi Set.univ fun i => Set.Icc (B.1 i) (B.2 i)) := by
    ext x; exact ⟨fun h i _ => h i, fun h i => h i (Set.mem_univ i)⟩
  rw [this, e.isCompact_preimage]; exact isCompact_univ_pi fun i => isCompact_Icc

theorem cBox_subset_oBox_of_good {p : BoxCorners m × BoxCorners m} (hp : Good p) : cBox e p.1 ⊆ oBox e p.2 := fun _ hx i =>
  ⟨(hp i).1.trans_le (hx i).1, (hx i).2.trans_lt (hp i).2⟩

theorem oBox_subset_cBox (B : BoxCorners m) : oBox e B ⊆ cBox e B := fun _ hx i => Set.Ioo_subset_Icc_self (hx i)

abbrev Piece (S D : Type) (m : ℕ) : Type := S × Set D × (BoxCorners m × BoxCorners m)

variable (Γ) in
def Valid (j : Piece S D m) : Prop := Small Γ j.1 j.2.1 ∧ Good j.2.2 ∧ cBox e j.2.2.2 ⊆ j.2.1

variable (Γ) in
def saturatedInnerUnion (M : List (Piece S D m)) : Set (S × D) := {p | ∃ j ∈ M, p ∈ sat Γ (slice₄ j.1 (oBox e j.2.2.1))}
variable (Γ) in
def saturatedOuterUnion (M : List (Piece S D m)) : Set (S × D) := {p | ∃ j ∈ M, p ∈ sat Γ (slice₄ j.1 (oBox e j.2.2.2))}
def closedInnerUnion (M : List (Piece S D m)) : Set (S × D) := {p | ∃ j ∈ M, p ∈ slice₄ j.1 (cBox e j.2.2.1)}

theorem cpc_closedInnerUnion (M : List (Piece S D m)) : Cpc (closedInnerUnion e M) := by
  induction M with
  | nil => convert DiagonalVanishingSplitting.compactSupportSet_empty₂ (S := S) (D := D); ext p; simp [closedInnerUnion]
  | cons j M ih =>
    have : closedInnerUnion e (j :: M) = slice₄ j.1 (cBox e j.2.2.1) ∪ closedInnerUnion e M := by
      ext p; simp [closedInnerUnion]
    rw [this]; exact DiagonalVanishingSplitting.compactSupportSet_union₂ (cpc_slab_of_isCompact _ (isCompact_closedBox e _)) ih

theorem saturatedInnerUnion_subset_sat_closedInnerUnion (M : List (Piece S D m)) : saturatedInnerUnion Γ e M ⊆ sat Γ (closedInnerUnion e M) := by
  rintro p ⟨j, hj, hp⟩
  have h : slice₄ j.1 (oBox e j.2.2.1) ⊆ closedInnerUnion e M := fun r hr => ⟨j, hj, hr.1, oBox_subset_cBox e _ hr.2⟩
  exact DiagonalVanishingSplitting.sat_mono h hp

theorem invariantOpen_saturatedInnerUnion [ContinuousConstSMul Γ D] (M : List (Piece S D m)) : IsInvariantOpen Γ (saturatedInnerUnion Γ e M) := by
  refine ⟨fun τ => ?_, fun γ p hp => ?_⟩
  swap
  · obtain ⟨j, hj, hp⟩ := hp; exact ⟨j, hj, DiagonalVanishingSplitting.sat_smul γ hp⟩
  have : {y | (τ, y) ∈ saturatedInnerUnion Γ e M} = ⋃ j ∈ {j | j ∈ M}, {y | (τ, y) ∈ sat Γ (slice₄ j.1 (oBox e j.2.2.1))} := by
    ext y; simp [saturatedInnerUnion]
  rw [this]
  exact isOpen_biUnion fun j _ => (isInvariantOpen_saturation_slab (isOpen_openBox e _)).1 τ

theorem invariant_inter_saturation_slab {U : Set (S × D)} (hU : ∀ (γ : Γ) p, p ∈ U → γ • p ∈ U) (τ : S) (B : Set D) :
    U ∩ sat Γ (slice₄ τ B) = sat Γ (slice₄ τ {y | y ∈ B ∧ (τ, y) ∈ U}) := by
  ext ⟨τ', y'⟩
  simp only [Set.mem_inter_iff, mem_saturation_slab_iff]
  constructor
  · rintro ⟨hu, γ, h1, h2⟩
    refine ⟨γ, h1, h2, ?_⟩
    have := hU γ⁻¹ _ hu
    rwa [Prod.smul_mk, ← h1, inv_smul_smul] at this
  · rintro ⟨γ, h1, h2, h3⟩
    refine ⟨?_, γ, h1, h2⟩
    have := hU γ _ h3
    rwa [Prod.smul_mk, h1, smul_inv_smul] at this

theorem global_pieces [IsNoetherianRing Λ] {n : ℕ} (hn : Nice S D Γ n) {s : S × D → Γ} (hs : IsSec Γ s)
    (hE0 : IsExactFamily₂ (locallyZeroCochains Λ (Set.univ : Set D))) (hB : ∀ V, IsBox e V → ∀ q, HasFGExactCompactCohomologyImage Λ q V V) :
    ∀ (k : ℕ) (M : List (Piece S D m)), M.length ≤ k → (∀ j ∈ M, Valid Γ e j) →
      ∀ q, HasFGCompactCohomologyImage Λ Γ q (saturatedInnerUnion Γ e M) (saturatedOuterUnion Γ e M)
  | _, [], _, _, q => fg_nil (by rintro p ⟨j, hj, _⟩; cases hj) _
  | 0, _ :: _, hL, _, _ => absurd hL (by simp)
  | k + 1, j :: M, hL, hg, q => by
    have := hn.cts
    have hL' : M.length ≤ k := by simpa using hL
    obtain ⟨hS, hG, hc⟩ := hg j (List.mem_cons_self ..)
    have hgM : ∀ i ∈ M, Valid Γ e i := fun i hi => hg i (List.mem_cons_of_mem _ hi)
    let M₁ : List (Piece S D m) := M.map fun i => (i.1, i.2.1, (midpointBox i.2.2.1 i.2.2.2, i.2.2.2))
    have hg₁ : ∀ i ∈ M₁, Valid Γ e i := by
      intro i' hi'
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hi'
      exact ⟨(hgM i hi).1, (good_mid (hgM i hi).2.1).1, (hgM i hi).2.2⟩
    have eO : saturatedOuterUnion Γ e M₁ = saturatedOuterUnion Γ e M := by
      ext r; simp only [saturatedOuterUnion, M₁, List.mem_map, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, hr⟩; exact ⟨i, hi, hr⟩
      · rintro ⟨i, hi, hr⟩; exact ⟨_, ⟨i, hi, rfl⟩, hr⟩
    have sG : sat Γ (closedInnerUnion e M) ⊆ saturatedInnerUnion Γ e M₁ := by
      rintro r ⟨γ, i, hi, h1, h2⟩
      exact ⟨_, List.mem_map.2 ⟨i, hi, rfl⟩, γ, h1, cBox_subset_oBox_of_good e (good_mid (hgM i hi).2.1).2 h2⟩
    have s₁ : saturatedInnerUnion Γ e M ⊆ saturatedInnerUnion Γ e M₁ := (saturatedInnerUnion_subset_sat_closedInnerUnion e M).trans sG
    have hmid₁ : oBox e j.2.2.1 ⊆ oBox e (midpointBox j.2.2.1 j.2.2.2) := good_sub (good_mid hG).2
    have hmid₂ : oBox e (midpointBox j.2.2.1 j.2.2.2) ⊆ oBox e j.2.2.2 := good_sub (good_mid hG).1
    have hI : HasFGCompactCohomologyImage Λ Γ (q + 1) (saturatedInnerUnion Γ e M ∩ sat Γ (slice₄ j.1 (oBox e j.2.2.1)))
        (saturatedInnerUnion Γ e M₁ ∩ sat Γ (slice₄ j.1 (oBox e (midpointBox j.2.2.1 j.2.2.2)))) := by
      rw [invariant_inter_saturation_slab (invariantOpen_saturatedInnerUnion e M).2, invariant_inter_saturation_slab (invariantOpen_saturatedInnerUnion e M₁).2]
      refine chart_open e hn hs hS (isCompact_closedBox e j.2.2.2) hc hE0 hB
        (Kc := cBox e j.2.2.1 ∩ {y | (j.1, y) ∈ sat Γ (closedInnerUnion e M)})
        ((isOpen_openBox e _).inter ((invariantOpen_saturatedInnerUnion e M₁).1 j.1))
        ((isCompact_closedBox e _).inter_right (DiagonalVanishingSplitting.sat_closed hn (cpc_closedInnerUnion e M) j.1)) ?_ ?_ ?_ (q + 1)
      · exact fun y hy => ⟨oBox_subset_cBox e _ hy.1, saturatedInnerUnion_subset_sat_closedInnerUnion e M hy.2⟩
      · exact fun y hy => ⟨cBox_subset_oBox_of_good e (good_mid hG).2 hy.1, sG hy.2⟩
      · exact fun y hy => oBox_subset_cBox e _ (hmid₂ hy.1)
    have key := mv_step (q := q) (U₁ := saturatedInnerUnion Γ e M) (U₂ := sat Γ (slice₄ j.1 (oBox e j.2.2.1)))
      (U₁' := saturatedInnerUnion Γ e M₁) (U₂' := sat Γ (slice₄ j.1 (oBox e (midpointBox j.2.2.1 j.2.2.2))))
      (V₁ := saturatedOuterUnion Γ e M) (V₂ := sat Γ (slice₄ j.1 (oBox e j.2.2.2))) (V := saturatedOuterUnion Γ e (j :: M))
      (DiagonalVanishingSplitting.cpt_sup hn hs (invariantOpen_saturatedInnerUnion e M) (isInvariantOpen_saturation_slab (isOpen_openBox e _)) q)
      (DiagonalVanishingSplitting.cpt_inf hn (invariantOpen_saturatedInnerUnion e M) (isInvariantOpen_saturation_slab (isOpen_openBox e _)) (q + 1))
      s₁ (saturation_slab_mono hmid₁)
      (by rintro r ⟨i, hi, hr⟩; exact ⟨i, List.mem_cons_of_mem _ hi, hr⟩)
      (fun r hr => ⟨j, List.mem_cons_self .., hr⟩)
      hI
      (by rw [← eO]; exact global_pieces hn hs hE0 hB k M₁ (by simpa [M₁] using hL') hg₁ q)
      (fg_box e hn hS (isCompact_closedBox e j.2.2.2) hc hE0 hB (good_mid hG).1 (oBox_subset_cBox e _) q)
    refine fg_mono ?_ subset_rfl key
    rintro r ⟨i, hi, hr⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact Or.inr hr
    · exact Or.inl ⟨i, hi, hr⟩

end ArithmeticGroupCohomology.WilderProperty
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.WilderProperty
open ArithmeticGroupCohomology.Top
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
variable {m : ℕ} (e : D ≃ₜ (Fin m → ℝ))

theorem exists_cover {n : ℕ} (hn : Nice S D Γ n) {C W : Set (S × D)} (hC : Cpc C) (hW : IsFibrewiseOpen W) (hCW : C ⊆ W) :
    ∃ M : List (Piece S D m), (∀ j ∈ M, Valid Γ e j) ∧ C ⊆ saturatedInnerUnion Γ e M ∧
      ∀ j ∈ M, oBox e j.2.2.2 ⊆ {y | (j.1, y) ∈ W} := by
  by_cases hne : C.Nonempty
  swap
  · exact ⟨[], by simp, fun p hp => (hne ⟨p, hp⟩).elim, by simp⟩
  haveI : Nonempty (Piece S D m) := ⟨(hne.some.1, ∅, ((0, 0), (0, 0)))⟩
  have hp : ∀ τ y, (τ, y) ∈ C → ∃ j : Piece S D m, j.1 = τ ∧ Valid Γ e j ∧
      oBox e j.2.2.2 ⊆ {y | (j.1, y) ∈ W} ∧ y ∈ oBox e j.2.2.1 := by
    intro τ y h
    obtain ⟨V₀, hy, hS⟩ := small_exists hn τ y
    obtain ⟨ε, hε, hb⟩ := exists_ball e (hS.1.inter (hW τ)) ⟨hy, hCW h⟩
    exact ⟨(τ, V₀, (ball e y (ε / 2), ball e y ε)), rfl,
      ⟨hS, good_ball e y (by linarith), fun x hx => (hb x hx).1⟩,
      fun x hx => (hb x fun i => Set.Ioo_subset_Icc_self (hx i)).2, mem_ball_self e y (by linarith)⟩
  choose! P hP1 hP2 hP3 hP4 using hp
  have hcov : ∀ τ, ∃ b : Set D, b.Finite ∧ b ⊆ {y | (τ, y) ∈ C} ∧
      {y | (τ, y) ∈ C} ⊆ ⋃ y ∈ b, oBox e (P τ y).2.2.1 := fun τ => by
    obtain ⟨b, hb, hf, hc⟩ := (hC.2 τ).elim_finite_subcover_image (b := {y | (τ, y) ∈ C})
      (c := fun y => oBox e (P τ y).2.2.1) (fun y _ => isOpen_openBox e _)
      (fun y hy => Set.mem_biUnion hy (hP4 τ y hy))
    exact ⟨b, hf, hb, hc⟩
  choose b hbf hbC hbc using hcov
  let M : List (Piece S D m) := hC.1.toFinset.toList.flatMap fun τ => (hbf τ).toFinset.toList.map (P τ)
  have hM : ∀ j ∈ M, ∃ τ y, (τ, y) ∈ C ∧ j = P τ y := by
    intro j hj
    obtain ⟨τ, _, hj⟩ := List.mem_flatMap.1 hj
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hj
    exact ⟨τ, y, hbC τ ((Set.Finite.mem_toFinset _).1 (Finset.mem_toList.1 hy)), rfl⟩
  refine ⟨M, ?_, ?_, ?_⟩
  · intro j hj; obtain ⟨τ, y, h, rfl⟩ := hM j hj; exact hP2 τ y h
  · rintro ⟨τ, y⟩ h
    obtain ⟨y', hy', hx⟩ := Set.mem_iUnion₂.1 (hbc τ h)
    refine ⟨P τ y', List.mem_flatMap.2 ⟨τ, Finset.mem_toList.2 ((Set.Finite.mem_toFinset _).2 ⟨(τ, y), h, rfl⟩),
      List.mem_map.2 ⟨y', Finset.mem_toList.2 ((Set.Finite.mem_toFinset _).2 hy'), rfl⟩⟩, ?_⟩
    have h1 := hP1 τ y' (hbC τ hy')
    exact ⟨1, by simpa using h1.symm, by simpa using hx⟩
  · intro j hj; obtain ⟨τ, y, h, rfl⟩ := hM j hj; exact hP3 τ y h

theorem dif_eq_zero_of_mem_boundaries {P : Fam S D Λ} : ∀ q, ∀ d ∈ coboundaryFamily₂ P q, dif q d = 0
  | 0, d, hd => by rw [(Submodule.mem_bot Λ).1 hd, map_zero]
  | k + 1, d, hd => by
    obtain ⟨b, _, rfl⟩ := Submodule.mem_map.1 hd
    exact CoboundaryZigzag.dif_dif _ _

theorem exact_of_fg [IsNoetherianRing Λ] {q : ℕ} (hN : IsExactFamily₂ (neg Λ Γ (Set.univ : Set (S × D))))
    {B : Fam S D Λ} (hNB : ∀ k, neg Λ Γ Set.univ k ≤ B k) {P : Fam S D Λ} (hPB : ∀ k, P k ≤ B k)
    {F : Finset (AlexanderSpanierCochain₂ S D Λ q)} {Z : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q)} (hZ : Z ≤ LinearMap.ker (dif q))
    (hF : Z ≤ Submodule.span Λ (F : Set (AlexanderSpanierCochain₂ S D Λ q)) ⊔ coboundaryFamily₂ P q ⊔ neg Λ Γ Set.univ q) :
    ∃ F' : Finset (AlexanderSpanierCochain₂ S D Λ q), Z ≤ Submodule.span Λ (F' : Set (AlexanderSpanierCochain₂ S D Λ q)) ⊔ coboundaryFamily₂ B q := by
  classical
  let N := neg Λ Γ (Set.univ : Set (S × D)) q
  let T : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q) :=
    { carrier := {f | ∃ z ∈ N, dif q (f + z) = 0}
      add_mem' := by
        rintro f f' ⟨z, hz, h⟩ ⟨z', hz', h'⟩
        refine ⟨z + z', add_mem hz hz', ?_⟩
        rw [show f + f' + (z + z') = (f + z) + (f' + z') by abel, map_add, h, h', add_zero]
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      smul_mem' := by
        rintro t f ⟨z, hz, h⟩
        exact ⟨t • z, Submodule.smul_mem _ t hz, by rw [← smul_add, map_smul, h, smul_zero]⟩ }
  obtain ⟨H, hH⟩ : (T ⊓ Submodule.span Λ (F : Set (AlexanderSpanierCochain₂ S D Λ q))).FG :=
    (isNoetherian_submodule.1 (isNoetherian_of_fg_of_noetherian _ ⟨F, rfl⟩)) _ inf_le_right
  have hHT : ∀ h ∈ H, ∃ z ∈ N, dif q (h + z) = 0 := fun h hh =>
    (show h ∈ T ⊓ _ from hH ▸ Submodule.subset_span hh).1
  choose! z hz hd using hHT
  let E : Finset (AlexanderSpanierCochain₂ S D Λ q) := H.image fun h => h + z h
  let Q : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q) :=
    { carrier := {f | ∃ z ∈ N, dif q (f + z) = 0 ∧ f + z ∈ Submodule.span Λ (E : Set (AlexanderSpanierCochain₂ S D Λ q))}
      add_mem' := by
        rintro f f' ⟨w, hw, h, k⟩ ⟨w', hw', h', k'⟩
        have e : f + f' + (w + w') = (f + w) + (f' + w') := by abel
        exact ⟨w + w', add_mem hw hw', by rw [e, map_add, h, h', add_zero], by rw [e]; exact add_mem k k'⟩
      zero_mem' := ⟨0, zero_mem _, by simp, by simp⟩
      smul_mem' := by
        rintro t f ⟨w, hw, h, k⟩
        exact ⟨t • w, Submodule.smul_mem _ t hw, by rw [← smul_add, map_smul, h, smul_zero],
          by rw [← smul_add]; exact Submodule.smul_mem _ t k⟩ }
  have hHQ : Submodule.span Λ (H : Set (AlexanderSpanierCochain₂ S D Λ q)) ≤ Q := Submodule.span_le.2 fun h hh =>
    ⟨z h, hz h hh, hd h hh, Submodule.subset_span (by
      simp only [E, Finset.coe_image]; exact ⟨h, hh, rfl⟩)⟩
  refine ⟨E, fun c hc => ?_⟩
  obtain ⟨fd, hfd, w, hw, rfl⟩ := Submodule.mem_sup.1 (hF hc)
  obtain ⟨f, hf, d, hd', rfl⟩ := Submodule.mem_sup.1 hfd
  have hc0 : dif q (f + d + w) = 0 := hZ hc
  have hd0 := dif_eq_zero_of_mem_boundaries q d hd'
  have hfw : dif q (f + w) = 0 := by
    rw [show f + w = f + d + w - d by abel, map_sub, hc0, hd0, sub_zero]
  have hfT : f ∈ T := ⟨w, hw, hfw⟩
  have hfH : f ∈ Submodule.span Λ (H : Set (AlexanderSpanierCochain₂ S D Λ q)) := by rw [hH]; exact ⟨hfT, hf⟩
  obtain ⟨z', hz', k1, k2⟩ := hHQ hfH
  have hcyc : w - z' ∈ cyc (neg Λ Γ (Set.univ : Set (S × D))) q := by
    refine ⟨sub_mem hw hz', LinearMap.mem_ker.2 ?_⟩
    rw [show w - z' = (f + w) - (f + z') by abel, map_sub, hfw, k1, sub_zero]
  have e : f + d + w = (f + z') + (d + (w - z')) := by abel
  rw [e]
  exact add_mem (Submodule.mem_sup_left k2) (Submodule.mem_sup_right (add_mem (boundaries_mono₂ hPB q hd')
    (boundaries_mono₂ hNB q (hN q hcyc))))

theorem wild_core [IsNoetherianRing Λ] {n : ℕ} (hn : Nice S D Γ n) {s : S × D → Γ} (hs : IsSec Γ s)
    (hE0 : IsExactFamily₂ (locallyZeroCochains Λ (Set.univ : Set D))) (hB : ∀ V, IsBox e V → ∀ q, HasFGExactCompactCohomologyImage Λ q V V)
    (hN : IsExactFamily₂ (neg Λ Γ (Set.univ : Set (S × D)))) {C C' W : Set (S × D)} (hC : Cpc C) (hW : IsFibrewiseOpen W)
    (h1 : sat Γ C ⊆ W) (h2 : W ⊆ sat Γ C') (q : ℕ) :
    ∃ F : Finset (AlexanderSpanierCochain₂ S D Λ q), ∀ c ∈ cyc (neg Λ Γ (sat Γ C)ᶜ) q,
      c ∈ Submodule.span Λ (F : Set (AlexanderSpanierCochain₂ S D Λ q)) ⊔ coboundaryFamily₂ (neg Λ Γ (sat Γ C')ᶜ) q := by
  obtain ⟨M, hV, hCM, hMW⟩ := exists_cover e hn hC hW (fun p hp => h1 ⟨1, by simpa using hp⟩)
  obtain ⟨F, hF⟩ := global_pieces e hn hs hE0 hB M.length M le_rfl hV q
  have hout : saturatedOuterUnion Γ e M ⊆ sat Γ C' := by
    rintro r ⟨j, hj, hr⟩
    refine sat_sat hr fun p hp => h2 ?_
    have := hMW j hj hp.2
    rwa [show p = (j.1, p.2) from Prod.ext hp.1 rfl]
  have hPB : ∀ k, cpt Λ Γ (saturatedOuterUnion Γ e M) k ≤ neg Λ Γ (sat Γ C')ᶜ k := fun k f hf => by
    obtain ⟨C'', _, hC'', hfC⟩ := DiagonalVanishingSplitting.mem_cpt.1 hf
    exact DiagonalVanishingSplitting.neg_anti (Set.compl_subset_compl.2 fun p hp => sat_sat hp (hC''.trans hout)) k hfC
  obtain ⟨F', hF'⟩ := exact_of_fg (q := q) (F := F) (Z := cyc (neg Λ Γ (sat Γ C)ᶜ) q) hN
    (fun k => DiagonalVanishingSplitting.neg_anti (Set.subset_univ _) k) hPB inf_le_right (fun c hc => by
      refine hF c (DiagonalVanishingSplitting.mem_cpt.2 ⟨C, hC, hCM, hc.1⟩) ?_
      rw [LinearMap.mem_ker.1 hc.2]; exact zero_mem _)
  exact ⟨F', fun c hc => hF' hc⟩

end ArithmeticGroupCohomology.WilderProperty
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.WilderProperty
open ArithmeticGroupCohomology.Top
variable {D Λ : Type} [CommRing Λ] [TopologicalSpace D]
variable {m : ℕ} {e : D ≃ₜ (Fin m → ℝ)}

theorem hasFGExactCompactCohomologyImage_of_isBox {I₀ : cyc (compactSupportCochains Λ (Set.univ : Set D)) m →ₗ[Λ] Λ} (h : IsOrientation e I₀) (V : Set D)
    (hV : IsBox e V) (q : ℕ) : HasFGExactCompactCohomologyImage Λ q V V := by
  by_cases hq : q = m
  · subst hq
    obtain ⟨c₁, hc₁, hc₁V, hI⟩ := h.sur V hV
    refine ⟨{c₁}, fun g hg => ?_⟩
    have hg' : g ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) q := ⟨cpt0_mono (Set.subset_univ _) q hg.1, hg.2⟩
    let t := I₀ ⟨g, hg'⟩
    have hm : g - t • c₁ ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) q := sub_mem hg' (Submodule.smul_mem _ t hc₁)
    have hz : I₀ ⟨g - t • c₁, hm⟩ = 0 := by
      have : (⟨g - t • c₁, hm⟩ : cyc (compactSupportCochains Λ (Set.univ : Set D)) q) = ⟨g, hg'⟩ - t • ⟨c₁, hc₁⟩ := rfl
      rw [this, map_sub, map_smul, hI, smul_eq_mul, mul_one, sub_self]
    have hb := h.inj V hV _ hm (sub_mem hg.1 (Submodule.smul_mem _ t hc₁V)) hz
    have e1 : g = t • c₁ + (g - t • c₁) := by abel
    rw [e1]
    exact add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ t (Submodule.subset_span (by simp))))
      (Submodule.mem_sup_right hb)
  · exact ⟨∅, fun g hg => Submodule.mem_sup_right (h.other V hV q hq hg)⟩

theorem exact_van_univ_of_homeomorph (hA : Acyc) (S' : Type) [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D]
    (e : D ≃ₜ (Fin m → ℝ)) : IsExactFamily₂ (van Λ (Set.univ : Set (S' × D))) := by
  refine hA S' D Λ Set.univ (fun _ => by simp) (fun _ => ⟨e.symm 0, trivial⟩) fun σ C hC _ => ?_
  obtain ⟨R₀, hR₀⟩ := (hC.image e.continuous).isBounded.subset_closedBall (0 : Fin m → ℝ)
  let R := max R₀ 0
  have hR : e '' C ⊆ Metric.closedBall 0 R := hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have h0 : (0 : Fin m → ℝ) ∈ Metric.closedBall (0 : Fin m → ℝ) R := by simp [R]
  have himg : e '' (e ⁻¹' Metric.closedBall 0 R) = Metric.closedBall 0 R :=
    Set.image_preimage_eq _ e.surjective
  refine ⟨e ⁻¹' Metric.closedBall 0 R, e.isCompact_preimage.2 (isCompact_closedBall _ _),
    fun x hx => hR ⟨x, hx, rfl⟩, fun _ _ => trivial, m, e, e.isEmbedding, e.symm 0, by simpa using h0, ?_⟩
  intro y hy
  rw [himg]
  exact (convex_closedBall _ _).segment_subset (by simpa using h0) hy

theorem exact_van0_univ_of_homeomorph (hA : Acyc) [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D]
    (e : D ≃ₜ (Fin m → ℝ)) : IsExactFamily₂ (locallyZeroCochains Λ (Set.univ : Set D)) := by
  have : {p : Unit × D | p.2 ∈ (Set.univ : Set D)} = Set.univ := by ext; simp
  show IsExactFamily₂ (van Λ {p : Unit × D | p.2 ∈ (Set.univ : Set D)})
  rw [this]; exact exact_van_univ_of_homeomorph hA Unit e

end ArithmeticGroupCohomology.WilderProperty

namespace ArithmeticGroupCohomology.Top
theorem wild_of (hA : Acyc) (hX : Box) : Wild := by
  intro S D Λ Γ _ _ _ _ _ _ n hn C C' W hC _ hW h1 h2 q
  obtain ⟨e⟩ := hn.cell
  obtain ⟨s, hs⟩ := secEx S D Γ n hn
  have := hn.cts
  have := DiagonalVanishingSplitting.nice_t2 hn
  have := DiagonalVanishingSplitting.nice_lc hn
  have := DiagonalVanishingSplitting.nice_sc hn
  have hN : IsExactFamily₂ (neg Λ Γ (Set.univ : Set (S × D))) :=
    eqv S D Λ Γ s Set.univ hs ⟨fun _ => by simp, fun _ _ _ => trivial⟩ (WilderProperty.exact_van_univ_of_homeomorph hA S e)
  obtain ⟨I₀, hI, _⟩ := hX D Λ n e
  exact WilderProperty.wild_core e hn hs (WilderProperty.exact_van0_univ_of_homeomorph hA e) (WilderProperty.hasFGExactCompactCohomologyImage_of_isBox hI) hN hC hW h1 h2 q

theorem wild_of_box (hX : Box) : Wild := wild_of acyc hX
end ArithmeticGroupCohomology.Top
end
end
section
namespace ArithmeticGroupCohomology.Top
theorem wild : Wild := wild_of_box box
end ArithmeticGroupCohomology.Top
end
