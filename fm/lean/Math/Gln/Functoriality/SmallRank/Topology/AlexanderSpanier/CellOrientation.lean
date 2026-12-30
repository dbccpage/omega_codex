import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.CompactlySupportedCochains
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Defs
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.EquivariantSection
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.CochainClassMaps
open ArithmeticGroupCohomology.Top
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D]

theorem exa_van_univ_of_homeomorph (hA : Acyc) [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] {n : ℕ}
    (e : D ≃ₜ (Fin n → ℝ)) : IsExactFamily₂ (van Λ (Set.univ : Set (S × D))) := by
  refine hA S D Λ Set.univ (fun σ => by simp) (fun σ => ⟨e.symm 0, trivial⟩) ?_
  intro σ C hC _
  obtain ⟨R, hR0, hR⟩ := (hC.image e.continuous).isBounded.subset_closedBall_lt 0 (0 : Fin n → ℝ)
  refine ⟨e.symm '' Metric.closedBall 0 R, (isCompact_closedBall 0 R).image e.symm.continuous, ?_,
    fun _ _ => trivial, n, e, e.isEmbedding, e.symm 0, ⟨0, by simp [hR0.le], rfl⟩, ?_⟩
  · intro x hx
    exact ⟨e x, hR ⟨x, hx, rfl⟩, by simp⟩
  · rintro y ⟨b, hb, rfl⟩ v hv
    have h0 : e (e.symm 0) ∈ Metric.closedBall (0 : Fin n → ℝ) R := by simp [hR0.le]
    have hb' : e (e.symm b) ∈ Metric.closedBall (0 : Fin n → ℝ) R := by simpa using hb
    have hv' : v ∈ Metric.closedBall (0 : Fin n → ℝ) R :=
      (convex_closedBall 0 R).segment_subset h0 hb' hv
    exact ⟨e.symm v, ⟨v, hv', rfl⟩, by simp⟩

theorem exa_neg_univ_of_nice (hA : Acyc) [Group Γ] [MulAction Γ S] [MulAction Γ D] {n : ℕ} (hn : Nice S D Γ n) :
    IsExactFamily₂ (neg Λ Γ (Set.univ : Set (S × D))) := by
  obtain ⟨s, hs⟩ := secEx S D Γ n hn
  haveI := hn.cts
  haveI := ArithmeticGroupCohomology.DiagonalVanishingSplitting.nice_t2 hn
  haveI := ArithmeticGroupCohomology.DiagonalVanishingSplitting.nice_lc hn
  haveI := ArithmeticGroupCohomology.DiagonalVanishingSplitting.nice_sc hn
  obtain ⟨e⟩ := hn.cell
  exact eqv S D Λ Γ s Set.univ hs ⟨fun σ => by simp, fun _ _ _ => trivial⟩ (exa_van_univ_of_homeomorph hA e)

def cellCompactSupportSubmodule (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ Unit D Λ q) where
  carrier := {f | ∃ C : Set D, IsCompact C ∧ f ∈ locallyZeroCochains Λ Cᶜ q}
  add_mem' := by
    rintro f g ⟨C, hC, hf⟩ ⟨C', hC', hg⟩
    refine ⟨C ∪ C', hC.union hC', Submodule.add_mem _ ?_ ?_⟩
    · exact van_anti (U := {p | p.2 ∈ (C ∪ C')ᶜ}) (V := {p | p.2 ∈ Cᶜ}) (fun p hp h => hp (Or.inl h)) q hf
    · exact van_anti (U := {p | p.2 ∈ (C ∪ C')ᶜ}) (V := {p | p.2 ∈ C'ᶜ}) (fun p hp h => hp (Or.inr h)) q hg
  zero_mem' := ⟨∅, isCompact_empty, Submodule.zero_mem _⟩
  smul_mem' := by
    rintro c f ⟨C, hC, hf⟩
    exact ⟨C, hC, Submodule.smul_mem _ c hf⟩

theorem mem_compactSupportCochains_univ {q : ℕ} {f : AlexanderSpanierCochain₂ Unit D Λ q} :
    f ∈ compactSupportCochains Λ (Set.univ : Set D) q ↔ ∃ C : Set D, IsCompact C ∧ f ∈ locallyZeroCochains Λ Cᶜ q := by
  constructor
  · intro hf
    have hle : compactSupportCochains Λ (Set.univ : Set D) q ≤ cellCompactSupportSubmodule (D := D) (Λ := Λ) q := iSup₂_le fun C hC g hg => ⟨C, hC.1, hg⟩
    exact hle hf
  · rintro ⟨C, hC, hf⟩
    exact (le_iSup₂_of_le (f := fun C (_ : C ∈ {C : Set D | IsCompact C ∧ C ⊆ Set.univ}) => locallyZeroCochains Λ Cᶜ q) C
      ⟨hC, Set.subset_univ _⟩ le_rfl) hf

abbrev cochainFibre₂ {q : ℕ} (c : AlexanderSpanierCochain₂ S D Λ q) (σ : S) : AlexanderSpanierCochain₂ Unit D Λ q := fun _ => c σ

theorem fibre_mem_compactSupport₂ {q : ℕ} {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ compactCochains S D Λ q) (σ : S) :
    cochainFibre₂ c σ ∈ compactSupportCochains Λ (Set.univ : Set D) q := by
  obtain ⟨K, hK, h⟩ := mem_compactCochains₂.1 hc
  exact mem_compactSupportCochains_univ.2 ⟨{x | (σ, x) ∈ K}, hK.2 σ, fun p hp => h (σ, p.2) hp⟩

theorem dif_fbr {q : ℕ} (c : AlexanderSpanierCochain₂ S D Λ q) (σ : S) : dif q (cochainFibre₂ c σ) = cochainFibre₂ (dif q c) σ := rfl

theorem fbr_mem_cyc {q : ℕ} {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ cyc (compactCochains S D Λ) q) (σ : S) :
    cochainFibre₂ c σ ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) q := by
  refine ⟨fibre_mem_compactSupport₂ hc.1 σ, ?_⟩
  have h : dif q c = 0 := hc.2
  change dif q (cochainFibre₂ c σ) = 0
  rw [dif_fbr, h]; rfl

theorem fbr_mem_locallyZeroCochains {q : ℕ} {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ van Λ (Set.univ : Set (S × D)) q) (σ : S) :
    cochainFibre₂ c σ ∈ locallyZeroCochains Λ (Set.univ : Set D) q := fun p _ => hc (σ, p.2) trivial

abbrev pm {q : ℕ} (h : D → D) (c : AlexanderSpanierCochain₂ Unit D Λ q) : AlexanderSpanierCochain₂ Unit D Λ q := pmap (fun _ x => h x) q c

theorem pm_mem_cyc {q : ℕ} (h : D ≃ₜ D) {c : AlexanderSpanierCochain₂ Unit D Λ q} (hc : c ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) q) :
    pm h c ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) q := by
  obtain ⟨⟨K, hK, hv⟩, hd⟩ := And.imp_left mem_compactSupportCochains_univ.1 hc
  refine ⟨mem_compactSupportCochains_univ.2 ⟨h.symm '' K, hK.image h.symm.continuous, fun p hp => ?_⟩, ?_⟩
  · have hp' : h p.2 ∈ Kᶜ := fun hk => hp ⟨h p.2, hk, by simp⟩
    have := hv (p.1, h p.2) hp'
    have hc' : Continuous fun x : Fin (q + 1) → D => fun i => h (x i) :=
      continuous_pi fun i => h.continuous.comp (continuous_apply i)
    exact (hc'.tendsto (fun _ => p.2)).eventually this
  · have h0 : dif q c = 0 := hd
    change dif q (pm h c) = 0
    rw [(alg Unit Unit D D Λ).2.2.2.1, h0]; rfl

section ori
variable {n : ℕ} {e : D ≃ₜ (Fin n → ℝ)} {I₀ : cyc (compactSupportCochains Λ (Set.univ : Set D)) n →ₗ[Λ] Λ}

def Sca (I₀ : cyc (compactSupportCochains Λ (Set.univ : Set D)) n →ₗ[Λ] Λ) : Prop :=
  ∀ h : D ≃ₜ D, ∃ u : Λ, ∀ c c' (hc : c ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) n)
    (hc' : c' ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) n), c' = pmap (fun _ x => h x) n c → I₀ ⟨c', hc'⟩ = u * I₀ ⟨c, hc⟩

def HomeomorphismScalar (hu : Sca I₀) (h : D ≃ₜ D) : Λ := (hu h).choose

theorem apply_pm_eq_Uh_mul (hu : Sca I₀) (h : D ≃ₜ D) {c : AlexanderSpanierCochain₂ Unit D Λ n} (hc : c ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) n) :
    I₀ ⟨pm h c, pm_mem_cyc h hc⟩ = HomeomorphismScalar hu h * I₀ ⟨c, hc⟩ :=
  (hu h).choose_spec c _ hc _ rfl

theorem homeomorphismScalar_eq (hI : IsOrientation e I₀) (hu : Sca I₀) {h : D ≃ₜ D} {u : Λ}
    (H : ∀ c (hc : c ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) n), I₀ ⟨pm h c, pm_mem_cyc h hc⟩ = u * I₀ ⟨c, hc⟩) :
    HomeomorphismScalar hu h = u := by
  obtain ⟨c, hc, -, h1⟩ := hI.sur Set.univ (Or.inl rfl)
  have a := apply_pm_eq_Uh_mul hu h hc
  have b := H c hc
  rw [h1, mul_one] at a b
  rw [← a, b]

def HomeomorphismScalarHom (hI : IsOrientation e I₀) (hu : Sca I₀) : (D ≃ₜ D) →* Λ where
  toFun := HomeomorphismScalar hu
  map_one' := homeomorphismScalar_eq hI hu fun c hc => by
    have : (⟨pm (1 : D ≃ₜ D) c, pm_mem_cyc 1 hc⟩ : cyc (compactSupportCochains Λ (Set.univ : Set D)) n) = ⟨c, hc⟩ := Subtype.ext rfl
    rw [this, one_mul]
  map_mul' h k := homeomorphismScalar_eq hI hu fun c hc => by
    have : (⟨pm (h * k : D ≃ₜ D) c, pm_mem_cyc (h * k) hc⟩ : cyc (compactSupportCochains Λ (Set.univ : Set D)) n) =
      ⟨pm k (pm h c), pm_mem_cyc k (pm_mem_cyc h hc)⟩ := Subtype.ext rfl
    rw [this, apply_pm_eq_Uh_mul hu k (pm_mem_cyc h hc), apply_pm_eq_Uh_mul hu h hc, ← mul_assoc, mul_comm (HomeomorphismScalar hu k)]

theorem I0_smul [Group Γ] [MulAction Γ S] [MulAction Γ D] (hn : Nice S D Γ n) (hND : NoDiv Λ) (hI : IsOrientation e I₀)
    (hu : Sca I₀) (γ : Γ) {c : AlexanderSpanierCochain₂ Unit D Λ n} (hc : c ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) n)
    (hc' : pm (fun x => γ • x) c ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) n) :
    I₀ ⟨pm (fun x => γ • x) c, hc'⟩ = I₀ ⟨c, hc⟩ := by
  haveI := hn.cts
  let hγ : D ≃ₜ D := Homeomorph.smul γ
  let U := (HomeomorphismScalarHom hI hu).toHomUnits
  have key : U hγ = 1 := by
    refine hND _ fun m hm => ?_
    obtain ⟨h, hh, hx⟩ := hn.ori m hm γ
    have e1 : h = hγ := Homeomorph.ext hx
    have le : Subgroup.closure (Set.range fun h : D ≃ₜ D => h ^ m) ≤ (powMonoidHom m : Λˣ →* Λˣ).range.comap U := by
      rw [Subgroup.closure_le]
      rintro _ ⟨g, rfl⟩
      exact ⟨U g, by simp⟩
    obtain ⟨v, hv⟩ := le hh
    exact ⟨v, by rw [← e1, ← hv]; simp⟩
  have h1 : HomeomorphismScalar hu hγ = 1 := by
    have := congrArg Units.val key
    simpa [U, HomeomorphismScalarHom] using this
  have := apply_pm_eq_Uh_mul hu hγ hc
  rw [h1, one_mul] at this
  exact this

theorem fibreIntegral_trans [Group Γ] [MulAction Γ S] [MulAction Γ D] (hn : Nice S D Γ n) (hND : NoDiv Λ) (hI : IsOrientation e I₀)
    (hu : Sca I₀) (γ : Γ) (c : AlexanderSpanierCochain₂ S D Λ n) (σ : S) :
    fibreIntegral₂ I₀ (trans Λ Γ n γ c) σ = fibreIntegral₂ I₀ c (γ⁻¹ • σ) := by
  haveI := hn.cts
  have hb : cochainFibre₂ (trans Λ Γ n γ c) σ = pm (fun x => γ⁻¹ • x) (cochainFibre₂ c (γ⁻¹ • σ)) := rfl
  have ha : cochainFibre₂ c (γ⁻¹ • σ) = pm (fun x => γ • x) (cochainFibre₂ (trans Λ Γ n γ c) σ) := by
    funext u x
    show c (γ⁻¹ • σ) x = c (γ⁻¹ • σ) (fun i => γ⁻¹ • γ • x i)
    simp
  by_cases h : cochainFibre₂ c (γ⁻¹ • σ) ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) n
  · have h' : cochainFibre₂ (trans Λ Γ n γ c) σ ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) n := by
      rw [hb]; exact pm_mem_cyc (Homeomorph.smul γ⁻¹) h
    unfold fibreIntegral₂
    rw [dif_pos h, dif_pos h']
    exact I0_smul hn hND hI hu γ⁻¹ h h'
  · have h' : cochainFibre₂ (trans Λ Γ n γ c) σ ∉ cyc (compactSupportCochains Λ (Set.univ : Set D)) n := fun h' => h (by
      rw [ha]; exact pm_mem_cyc (Homeomorph.smul γ) h')
    unfold fibreIntegral₂
    rw [dif_neg h, dif_neg h']

end ori
end ArithmeticGroupCohomology.CochainClassMaps
end
end
section
open Topology Filter CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.CochainClassMaps
open ArithmeticGroupCohomology.Top
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D]

variable (S D Λ) in
abbrev vu (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q) := van Λ (Set.univ : Set (S × D)) q

variable (S D Λ) in
def coboundariesModGerms₂ : (q : ℕ) → Submodule Λ (AlexanderSpanierCochain₂ S D Λ q)
  | 0 => vu S D Λ 0
  | q + 1 => (compactCochains S D Λ q).map (dif q) ⊔ vu S D Λ (q + 1)

theorem mem_coboundariesModGerms₂ {q : ℕ} {c : AlexanderSpanierCochain₂ S D Λ (q + 1)} :
    c ∈ coboundariesModGerms₂ S D Λ (q + 1) ↔ ∃ x ∈ compactCochains S D Λ q, ∃ g ∈ vu S D Λ (q + 1), dif q x + g = c := by
  simp only [coboundariesModGerms₂, Submodule.mem_sup, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, g, hg, rfl⟩
    exact ⟨x, hx, g, hg, rfl⟩
  · rintro ⟨x, hx, g, hg, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, g, hg, rfl⟩

theorem dif_mem_coboundariesModGerms {q : ℕ} {x : AlexanderSpanierCochain₂ S D Λ q} (hx : x ∈ compactCochains S D Λ q) : dif q x ∈ coboundariesModGerms₂ S D Λ (q + 1) :=
  mem_coboundariesModGerms₂.2 ⟨x, hx, 0, Submodule.zero_mem _, add_zero _⟩

theorem vu_le_coboundariesModGerms (q : ℕ) : vu S D Λ q ≤ coboundariesModGerms₂ S D Λ q := by
  cases q with
  | zero => exact le_rfl
  | succ q => exact le_sup_right

theorem mem_compactCocycles {q : ℕ} {c : AlexanderSpanierCochain₂ S D Λ q} :
    c ∈ compactCocycles S D Λ q ↔ c ∈ compactCochains S D Λ q ∧ dif q c ∈ vu S D Λ (q + 1) := Iff.rfl

theorem vanishing_le_compactCocycles (q : ℕ) : vu S D Λ q ≤ compactCocycles S D Λ q := fun _ hg =>
  mem_compactCocycles.2 ⟨vanishing_le_compactCochains₂ q hg, ArithmeticGroupCohomology.CoboundaryZigzag.dif_van hg⟩

theorem coboundariesModGerms_le_zcs (q : ℕ) : coboundariesModGerms₂ S D Λ q ≤ compactCocycles S D Λ q := by
  cases q with
  | zero => exact vanishing_le_compactCocycles 0
  | succ q =>
    intro c hc
    obtain ⟨x, hx, g, hg, rfl⟩ := mem_coboundariesModGerms₂.1 hc
    refine mem_compactCocycles.2 ⟨Submodule.add_mem _ (dif_mem_ccs hx) (vanishing_le_compactCochains₂ _ hg), ?_⟩
    rw [map_add, dif_dif', zero_add]
    exact ArithmeticGroupCohomology.CoboundaryZigzag.dif_van hg

theorem compactCocycles_le_compactCochains (q : ℕ) : compactCocycles S D Λ q ≤ compactCochains S D Λ q := inf_le_left

theorem coboundariesModGerms_le_ccs (q : ℕ) : coboundariesModGerms₂ S D Λ q ≤ compactCochains S D Λ q := (coboundariesModGerms_le_zcs q).trans (compactCocycles_le_compactCochains q)

theorem corr (hV : IsExactFamily₂ (van Λ (Set.univ : Set (S × D)))) {q : ℕ} {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ compactCocycles S D Λ q) :
    ∃ g ∈ vu S D Λ q, dif q g = dif q c ∧ c - g ∈ cyc (compactCochains S D Λ) q := by
  have h : dif q c ∈ cyc (van Λ (Set.univ : Set (S × D))) (q + 1) := ⟨(mem_compactCocycles.1 hc).2, dif_dif' q c⟩
  obtain ⟨g, hg, e⟩ := Submodule.mem_map.1 (hV (q + 1) h)
  refine ⟨g, hg, e, Submodule.sub_mem _ (mem_compactCocycles.1 hc).1 (vanishing_le_compactCochains₂ q hg), ?_⟩
  change dif q (c - g) = 0
  rw [map_sub, e, sub_self]

theorem zcs_le_coboundariesModGerms (hV : IsExactFamily₂ (van Λ (Set.univ : Set (S × D)))) {q : ℕ}
    (hE : cyc (compactCochains S D Λ) q ≤ coboundaryFamily₂ (compactCochains S D Λ) q) : compactCocycles S D Λ q ≤ coboundariesModGerms₂ S D Λ q := by
  intro c hc
  obtain ⟨g, hg, -, hcg⟩ := corr hV hc
  have hb := hE hcg
  cases q with
  | zero =>
    have h0 : c - g = 0 := hb
    rw [sub_eq_zero.1 h0]; exact hg
  | succ q =>
    obtain ⟨x, hx, ex⟩ := Submodule.mem_map.1 hb
    exact mem_coboundariesModGerms₂.2 ⟨x, hx, g, hg, by rw [ex]; abel⟩

section data
variable [Group Γ] [MulAction Γ S] [MulAction Γ D]

variable (S D Λ Γ) in
structure Dat (n : ℕ) where
  I₀ : cyc (compactSupportCochains Λ (Set.univ : Set D)) n →ₗ[Λ] Λ
  e : D ≃ₜ (Fin n → ℝ)
  nice : Nice S D Γ n
  nd : NoDiv Λ
  ori : IsOrientation e I₀
  sca : Sca I₀
  exV : IsExactFamily₂ (van Λ (Set.univ : Set (S × D)))
  exN : IsExactFamily₂ (neg Λ Γ (Set.univ : Set (S × D)))
  fib1 : ∀ q, q ≠ n → cyc (compactCochains S D Λ) q ≤ coboundaryFamily₂ (compactCochains S D Λ) q
  fib2 : ∀ c ∈ cyc (compactCochains S D Λ) n, (∀ σ, fibreIntegral₂ I₀ c σ = 0) → c ∈ coboundaryFamily₂ (compactCochains S D Λ) n
  fib3 : ∀ σ, ∃ c ∈ cyc (compactCochains S D Λ) n, fibreIntegral₂ I₀ c σ = 1 ∧ ∀ σ', σ' ≠ σ → c σ' = 0
  fib4 : ∀ c ∈ cyc (compactCochains S D Λ) n, {σ | fibreIntegral₂ I₀ c σ ≠ 0}.Finite
  av : ∀ q, AlexanderSpanierCochain₂ S D Λ q → AlexanderSpanierCochain₂ S D Λ q
  stC : ∀ q, Stab (Γ := Γ) (compactCochains S D Λ q)
  stQ : ∀ q, Stab (Γ := Γ) (vu S D Λ q)
  stZ : ∀ q, Stab (Γ := Γ) (compactCocycles S D Λ q)
  acC : ∀ q i, 0 < i → Subsingleton (groupHomology (qRep Γ _ _ (stC q) (stQ q)) i)
  acZ : ∀ q, n ≤ q → ∀ i, 0 < i → Subsingleton (groupHomology (qRep Γ _ _ (stZ q) (stQ q)) i)
  avAdd : ∀ q, ∀ c ∈ compactCochains S D Λ q, ∀ c' ∈ compactCochains S D Λ q, av q (c + c') - av q c - av q c' ∈ neg Λ Γ Set.univ q
  avSmul : ∀ q, ∀ (x : Λ), ∀ c ∈ compactCochains S D Λ q, av q (x • c) - x • av q c ∈ neg Λ Γ Set.univ q
  avCpt : ∀ q, ∀ c ∈ compactCochains S D Λ q, av q c ∈ cpt Λ Γ Set.univ q
  average_translate_sub_mem : ∀ q, ∀ c ∈ compactCochains S D Λ q, ∀ γ, av q (trans Λ Γ q γ c) - av q c ∈ neg Λ Γ Set.univ q
  avKer : ∀ q, ∀ c ∈ compactCochains S D Λ q, av q c ∈ neg Λ Γ Set.univ q ↔ c ∈ rel (Γ := Γ) (compactCochains S D Λ q) ⊔ vu S D Λ q
  avSur : ∀ q, ∀ f ∈ cpt Λ Γ Set.univ q, ∃ c ∈ compactCochains S D Λ q, av q c - f ∈ neg Λ Γ Set.univ q
  avDif : ∀ q, ∀ c ∈ compactCochains S D Λ q, av (q + 1) (dif q c) - dif q (av q c) ∈ neg Λ Γ Set.univ (q + 1)
  avNat : ∀ q, ∀ φ : S → S → Λ, IsKer Γ φ → ∀ c ∈ compactCochains S D Λ q, av q (kernelOperator₂ φ c) - kernelOperator₂ φ (av q c) ∈ neg Λ Γ Set.univ q

variable {n : ℕ} (d : Dat S D Λ Γ n)

include d in
theorem stB (q : ℕ) : Stab (Γ := Γ) (coboundariesModGerms₂ S D Λ q) := by
  cases q with
  | zero => exact d.stQ 0
  | succ q =>
    intro γ c hc
    obtain ⟨x, hx, g, hg, rfl⟩ := mem_coboundariesModGerms₂.1 hc
    refine mem_coboundariesModGerms₂.2 ⟨trans Λ Γ q γ x, d.stC q γ x hx, trans Λ Γ (q + 1) γ g, d.stQ _ γ g hg, ?_⟩
    rw [map_add, trans_dif]

abbrev CochainRep₂ (q : ℕ) : Rep Λ Γ := qRep Γ _ _ (d.stC q) (d.stQ q)
abbrev CocycleRep₂ (q : ℕ) : Rep Λ Γ := qRep Γ _ _ (d.stZ q) (d.stQ q)
abbrev CoboundaryRep (q : ℕ) : Rep Λ Γ := qRep Γ _ _ (stB d q) (d.stQ q)

include d in
theorem zcs_eq_coboundariesModGerms {q : ℕ} (hq : q ≠ n) : compactCocycles S D Λ q = coboundariesModGerms₂ S D Λ q :=
  le_antisymm (zcs_le_coboundariesModGerms d.exV (d.fib1 q hq)) (coboundariesModGerms_le_zcs q)

theorem acB (q : ℕ) (hq : n < q) (i : ℕ) (hi : 0 < i) : Subsingleton (groupHomology (CoboundaryRep d q) i) := by
  have h := d.acZ q hq.le i hi
  have e := zcs_eq_coboundariesModGerms d hq.ne'
  have key : ∀ (P : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q)) (hP : Stab (Γ := Γ) P), compactCocycles S D Λ q = P →
      Subsingleton (groupHomology (qRep Γ P _ hP (d.stQ q)) i) := by
    intro P hP hE; subst hE; exact h
  exact key _ _ e

end data
end ArithmeticGroupCohomology.CochainClassMaps
end
end
section
open Topology Filter CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.CochainClassMaps
open ArithmeticGroupCohomology.Top
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]

theorem q_ext {q : ℕ} {P Q : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q)} {hP : Stab (Γ := Γ) P} {hQ : Stab (Γ := Γ) Q}
    {A : Rep Λ Γ} {f g : qRep Γ P Q hP hQ ⟶ A}
    (h : ∀ c hc, f.hom (qq hP hQ c hc) = g.hom (qq hP hQ c hc)) : f = g := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  ext x
  obtain ⟨c, hc, rfl⟩ := qq_surjective₃ x
  exact h c hc

def sc {A B C : Rep Λ Γ} (f : A ⟶ B) (g : B ⟶ C) (h : ∀ x, g.hom (f.hom x) = 0) : ShortComplex (Rep Λ Γ) :=
  ShortComplex.mk f g (by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.toLinearMap_injective
    ext x; exact h x)

theorem sc_exact {A B C : Rep Λ Γ} {f : A ⟶ B} {g : B ⟶ C} {h : ∀ x, g.hom (f.hom x) = 0}
    (hi : Function.Injective f.hom) (hs : Function.Surjective g.hom) (he : ∀ y, g.hom y = 0 → ∃ x, f.hom x = y) :
    (sc f g h).ShortExact where
  exact := (forget₂ (Rep Λ Γ) (ModuleCat Λ)).reflects_exact_of_faithful _ <|
    (ShortComplex.moduleCat_exact_iff _).2 he
  mono_f := (Rep.mono_iff_injective _).2 hi
  epi_g := (Rep.epi_iff_surjective _).2 hs

variable {n : ℕ} (d : Dat S D Λ Γ n)

def iBC (q : ℕ) : CoboundaryRep d q ⟶ CochainRep₂ d q :=
  qHom _ _ _ _ LinearMap.id (fun _ h => coboundariesModGerms_le_ccs q h) (fun _ _ h => h) (fun _ _ => rfl)
def iZC (q : ℕ) : CocycleRep₂ d q ⟶ CochainRep₂ d q :=
  qHom _ _ _ _ LinearMap.id (fun _ h => compactCocycles_le_compactCochains q h) (fun _ _ h => h) (fun _ _ => rfl)
def iBZ (q : ℕ) : CoboundaryRep d q ⟶ CocycleRep₂ d q :=
  qHom _ _ _ _ LinearMap.id (fun _ h => coboundariesModGerms_le_zcs q h) (fun _ _ h => h) (fun _ _ => rfl)
def dCB (q : ℕ) : CochainRep₂ d q ⟶ CoboundaryRep d (q + 1) :=
  qHom _ _ _ _ (dif q) (fun _ h => dif_mem_coboundariesModGerms h) (fun _ _ h => ArithmeticGroupCohomology.CoboundaryZigzag.dif_van h) (fun _ _ => rfl)

theorem dCB_iBC_eq_zero (q : ℕ) (x : (CoboundaryRep d q).V) : (dCB d q).hom ((iBC d q).hom x) = 0 := by
  obtain ⟨c, hc, rfl⟩ := qq_surjective₃ x
  exact (qq_eq_zero_iff _).2 (mem_compactCocycles.1 (coboundariesModGerms_le_zcs q hc)).2

theorem dCB_iZC_eq_zero (q : ℕ) (x : (CocycleRep₂ d q).V) : (dCB d q).hom ((iZC d q).hom x) = 0 := by
  obtain ⟨c, hc, rfl⟩ := qq_surjective₃ x
  exact (qq_eq_zero_iff _).2 (mem_compactCocycles.1 hc).2

theorem dCB_surjective (q : ℕ) : Function.Surjective (dCB d q).hom := by
  intro y
  obtain ⟨b, hb, rfl⟩ := qq_surjective₃ y
  obtain ⟨x, hx, g, hg, rfl⟩ := mem_coboundariesModGerms₂.1 hb
  refine ⟨qq _ _ x hx, (subquotientMk_eq_iff _ _).2 ?_⟩
  simpa using Submodule.neg_mem _ hg

abbrev seB (q : ℕ) : ShortComplex (Rep Λ Γ) := sc (iBC d q) (dCB d q) (dCB_iBC_eq_zero d q)
abbrev seZ (q : ℕ) : ShortComplex (Rep Λ Γ) := sc (iZC d q) (dCB d q) (dCB_iZC_eq_zero d q)

theorem seB_shortExact {q : ℕ} (hq : q ≠ n) : (seB d q).ShortExact := by
  refine sc_exact ?_ (dCB_surjective d q) ?_
  · intro x y h
    obtain ⟨c, hc, rfl⟩ := qq_surjective₃ x
    obtain ⟨c', hc', rfl⟩ := qq_surjective₃ y
    exact (subquotientMk_eq_iff _ _).2 ((subquotientMk_eq_iff (coboundariesModGerms_le_ccs q hc) (coboundariesModGerms_le_ccs q hc')).1 h)
  · intro y hy
    obtain ⟨c, hc, rfl⟩ := qq_surjective₃ y
    have hz : c ∈ compactCocycles S D Λ q := mem_compactCocycles.2 ⟨hc, (qq_eq_zero_iff _).1 hy⟩
    exact ⟨qq _ _ c ((zcs_eq_coboundariesModGerms d hq).le hz), rfl⟩

theorem seZ_shortExact (q : ℕ) : (seZ d q).ShortExact := by
  refine sc_exact ?_ (dCB_surjective d q) ?_
  · intro x y h
    obtain ⟨c, hc, rfl⟩ := qq_surjective₃ x
    obtain ⟨c', hc', rfl⟩ := qq_surjective₃ y
    exact (subquotientMk_eq_iff _ _).2 ((subquotientMk_eq_iff (compactCocycles_le_compactCochains q hc) (compactCocycles_le_compactCochains q hc')).1 h)
  · intro y hy
    obtain ⟨c, hc, rfl⟩ := qq_surjective₃ y
    exact ⟨qq _ _ c (mem_compactCocycles.2 ⟨hc, (qq_eq_zero_iff _).1 hy⟩), rfl⟩

section ker
variable {φ : S → S → Λ} (hφ : IsKer Γ φ)
include hφ

theorem kernelOperator_mem_compactCocycles {q : ℕ} {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ compactCocycles S D Λ q) : kernelOperator₂ φ c ∈ compactCocycles S D Λ q := by
  refine mem_compactCocycles.2 ⟨kernelOperator_mem_compactSupport φ hφ.row hφ.col (mem_compactCocycles.1 hc).1, ?_⟩
  rw [← kernelOperator_differential φ hφ.row]
  exact kop_mem_van φ hφ.row (mem_compactCocycles.1 hc).2

theorem kop_mem_coboundariesModGerms {q : ℕ} {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ coboundariesModGerms₂ S D Λ q) : kernelOperator₂ φ c ∈ coboundariesModGerms₂ S D Λ q := by
  cases q with
  | zero => exact kop_mem_van φ hφ.row hc
  | succ q =>
    obtain ⟨x, hx, g, hg, rfl⟩ := mem_coboundariesModGerms₂.1 hc
    refine mem_coboundariesModGerms₂.2 ⟨kernelOperator₂ φ x, kernelOperator_mem_compactSupport φ hφ.row hφ.col hx, kernelOperator₂ φ g, kop_mem_van φ hφ.row hg, ?_⟩
    rw [← kernelOperator_differential φ hφ.row, ← kernelOperatorLinear_apply φ hφ.row, ← kernelOperatorLinear_apply φ hφ.row, ← kernelOperatorLinear_apply φ hφ.row, map_add]

omit hφ in
theorem subquotientMk_congr {q : ℕ} {P Q : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q)} {hP : Stab (Γ := Γ) P} {hQ : Stab (Γ := Γ) Q}
    {c c' : AlexanderSpanierCochain₂ S D Λ q} (h : c = c') (hc : c ∈ P) (hc' : c' ∈ P) : qq hP hQ c hc = qq hP hQ c' hc' := by
  subst h; rfl

def kC (q : ℕ) : CochainRep₂ d q ⟶ CochainRep₂ d q :=
  qHom _ _ _ _ (kernelOperatorLinear φ hφ.row q) (fun _ h => kernelOperator_mem_compactSupport φ hφ.row hφ.col h) (fun _ _ h => kop_mem_van φ hφ.row h)
    (fun γ c => kernelOperator_translate hφ γ c)
def cocycleKernelHom₂ (q : ℕ) : CocycleRep₂ d q ⟶ CocycleRep₂ d q :=
  qHom _ _ _ _ (kernelOperatorLinear φ hφ.row q) (fun _ h => kernelOperator_mem_compactCocycles hφ h) (fun _ _ h => kop_mem_van φ hφ.row h)
    (fun γ c => kernelOperator_translate hφ γ c)
def kB (q : ℕ) : CoboundaryRep d q ⟶ CoboundaryRep d q :=
  qHom _ _ _ _ (kernelOperatorLinear φ hφ.row q) (fun _ h => kop_mem_coboundariesModGerms hφ h) (fun _ _ h => kop_mem_van φ hφ.row h)
    (fun γ c => kernelOperator_translate hφ γ c)

def kernelOnCoboundarySeq (q : ℕ) : seB d q ⟶ seB d q where
  τ₁ := kB d hφ q
  τ₂ := kC d hφ q
  τ₃ := kB d hφ (q + 1)
  comm₁₂ := q_ext (hQ := d.stQ q) fun _ _ => rfl
  comm₂₃ := q_ext (hQ := d.stQ q) fun c hc => (subquotientMk_congr (hQ := d.stQ (q + 1)) (kernelOperator_differential φ hφ.row c) _ _).symm

def kernelOnCocycleSeq (q : ℕ) : seZ d q ⟶ seZ d q where
  τ₁ := cocycleKernelHom₂ d hφ q
  τ₂ := kC d hφ q
  τ₃ := kB d hφ (q + 1)
  comm₁₂ := q_ext (hQ := d.stQ q) fun _ _ => rfl
  comm₂₃ := q_ext (hQ := d.stQ q) fun c hc => (subquotientMk_congr (hQ := d.stQ (q + 1)) (kernelOperator_differential φ hφ.row c) _ _).symm

end ker
end ArithmeticGroupCohomology.CochainClassMaps
end
end
section
open Topology Filter CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.CochainClassMaps
open ArithmeticGroupCohomology.Top
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
variable {n : ℕ} (d : Dat S D Λ Γ n)

theorem fibreIntegral_eq_of_mem_cyc {c : AlexanderSpanierCochain₂ S D Λ n} (hc : c ∈ cyc (compactCochains S D Λ) n) (σ : S) :
    fibreIntegral₂ d.I₀ c σ = d.I₀ ⟨cochainFibre₂ c σ, fbr_mem_cyc hc σ⟩ := dif_pos (fbr_mem_cyc hc σ)

def e0 (c : AlexanderSpanierCochain₂ S D Λ n) (hc : c ∈ cyc (compactCochains S D Λ) n) : S →₀ Λ :=
  Finsupp.ofSupportFinite (fibreIntegral₂ d.I₀ c) (d.fib4 c hc)

theorem e0_apply {c : AlexanderSpanierCochain₂ S D Λ n} (hc : c ∈ cyc (compactCochains S D Λ) n) (σ : S) : e0 d c hc σ = fibreIntegral₂ d.I₀ c σ := rfl

theorem e0_add {c c' : AlexanderSpanierCochain₂ S D Λ n} (hc : c ∈ cyc (compactCochains S D Λ) n) (hc' : c' ∈ cyc (compactCochains S D Λ) n) :
    e0 d (c + c') (Submodule.add_mem _ hc hc') = e0 d c hc + e0 d c' hc' := by
  ext σ
  rw [Finsupp.add_apply, e0_apply, e0_apply, e0_apply, fibreIntegral_eq_of_mem_cyc d (Submodule.add_mem _ hc hc'), fibreIntegral_eq_of_mem_cyc d hc, fibreIntegral_eq_of_mem_cyc d hc', ← map_add]
  rfl

theorem e0_smul (a : Λ) {c : AlexanderSpanierCochain₂ S D Λ n} (hc : c ∈ cyc (compactCochains S D Λ) n) :
    e0 d (a • c) (Submodule.smul_mem _ a hc) = a • e0 d c hc := by
  ext σ
  rw [Finsupp.smul_apply, e0_apply, e0_apply, fibreIntegral_eq_of_mem_cyc d (Submodule.smul_mem _ a hc), fibreIntegral_eq_of_mem_cyc d hc, ← map_smul]
  rfl

theorem e0_van {c : AlexanderSpanierCochain₂ S D Λ n} (hc : c ∈ cyc (compactCochains S D Λ) n) (hv : c ∈ vu S D Λ n) : e0 d c hc = 0 := by
  ext σ
  rw [e0_apply, fibreIntegral_eq_of_mem_cyc d hc]
  exact d.ori.vanish _ _ (fbr_mem_locallyZeroCochains hv σ)

theorem e0_congr {c c' : AlexanderSpanierCochain₂ S D Λ n} (h : c = c') (hc : c ∈ cyc (compactCochains S D Λ) n) (hc' : c' ∈ cyc (compactCochains S D Λ) n) :
    e0 d c hc = e0 d c' hc' := by subst h; rfl

theorem e0_sub {c c' : AlexanderSpanierCochain₂ S D Λ n} (hc : c ∈ cyc (compactCochains S D Λ) n) (hc' : c' ∈ cyc (compactCochains S D Λ) n)
    (h : c - c' ∈ vu S D Λ n) : e0 d c hc = e0 d c' hc' := by
  have h1 := e0_add d (Submodule.sub_mem _ hc hc') hc'
  rw [e0_congr d (sub_add_cancel c c') _ hc, e0_van d _ h, zero_add] at h1
  exact h1

theorem e0_eq_zero_of_mem_bnd {c : AlexanderSpanierCochain₂ S D Λ n} (hc : c ∈ cyc (compactCochains S D Λ) n) (hb : c ∈ coboundaryFamily₂ (compactCochains S D Λ) n) : e0 d c hc = 0 := by
  ext σ
  rw [e0_apply, fibreIntegral_eq_of_mem_cyc d hc]
  refine d.ori.coboundaryEqZero₂ _ _ ?_
  cases n with
  | zero =>
    have h0 : c = 0 := hb
    subst h0; exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hb
    exact Submodule.mem_map.2 ⟨cochainFibre₂ x σ, fibre_mem_compactSupport₂ hx σ, rfl⟩

def eps (c : AlexanderSpanierCochain₂ S D Λ n) (hc : c ∈ compactCocycles S D Λ n) : S →₀ Λ :=
  e0 d _ (corr d.exV hc).choose_spec.2.2

theorem eps_eq {c a : AlexanderSpanierCochain₂ S D Λ n} (hc : c ∈ compactCocycles S D Λ n) (ha : a ∈ cyc (compactCochains S D Λ) n) (h : a - c ∈ vu S D Λ n) :
    eps d c hc = e0 d a ha := by
  obtain ⟨hg, -, hcg⟩ := (corr d.exV hc).choose_spec
  refine e0_sub d hcg ha ?_
  have : c - (corr d.exV hc).choose - a = -((a - c) + (corr d.exV hc).choose) := by abel
  rw [this]
  exact Submodule.neg_mem _ (Submodule.add_mem _ h hg)

theorem mem_zcs_of_mem_cyc {a : AlexanderSpanierCochain₂ S D Λ n} (ha : a ∈ cyc (compactCochains S D Λ) n) : a ∈ compactCocycles S D Λ n := by
  refine mem_compactCocycles.2 ⟨ha.1, ?_⟩
  have h : dif n a = 0 := ha.2
  rw [h]; exact Submodule.zero_mem _

def epsL : compactCocycles S D Λ n →ₗ[Λ] (S →₀ Λ) where
  toFun c := eps d c.1 c.2
  map_add' c c' := by
    obtain ⟨g, hg, -, h⟩ := corr d.exV c.2
    obtain ⟨g', hg', -, h'⟩ := corr d.exV c'.2
    rw [eps_eq d c.2 h (by simpa using Submodule.neg_mem _ hg), eps_eq d c'.2 h' (by simpa using Submodule.neg_mem _ hg'),
      ← e0_add d h h']
    refine eps_eq d _ _ ?_
    have : c.1 - g + (c'.1 - g') - (c + c').1 = -(g + g') := by
      simp only [Submodule.coe_add]; abel
    rw [this]
    exact Submodule.neg_mem _ (Submodule.add_mem _ hg hg')
  map_smul' a c := by
    obtain ⟨g, hg, -, h⟩ := corr d.exV c.2
    rw [RingHom.id_apply, eps_eq d c.2 h (by simpa using Submodule.neg_mem _ hg), ← e0_smul d a h]
    refine eps_eq d _ _ ?_
    have : a • (c.1 - g) - (a • c).1 = -(a • g) := by
      simp only [Submodule.coe_smul, smul_sub]; abel
    rw [this]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ a hg)

def cocycleRepIntegral : (CocycleRep₂ d n).V →ₗ[Λ] (S →₀ Λ) :=
  Submodule.liftQ _ (epsL d) fun c hc => by
    have h0 : (0 : AlexanderSpanierCochain₂ S D Λ n) ∈ cyc (compactCochains S D Λ) n := Submodule.zero_mem _
    have := eps_eq d c.2 h0 (by simpa using Submodule.neg_mem _ hc)
    rw [LinearMap.mem_ker]
    change eps d c.1 c.2 = 0
    rw [this, e0_van d h0 (Submodule.zero_mem _)]

theorem cocycleRepIntegral_qq {c : AlexanderSpanierCochain₂ S D Λ n} (hc : c ∈ compactCocycles S D Λ n) : cocycleRepIntegral d (qq _ _ c hc) = eps d c hc := rfl

theorem e0_trans {a : AlexanderSpanierCochain₂ S D Λ n} (ha : a ∈ cyc (compactCochains S D Λ) n) (γ : Γ) (ha' : trans Λ Γ n γ a ∈ cyc (compactCochains S D Λ) n) :
    e0 d _ ha' = Finsupp.mapDomain (γ • ·) (e0 d a ha) := by
  ext σ
  have h1 : Finsupp.mapDomain (γ • ·) (e0 d a ha) (γ • γ⁻¹ • σ) = e0 d a ha (γ⁻¹ • σ) :=
    Finsupp.mapDomain_apply_of_injective (MulAction.injective γ) _ _
  rw [smul_inv_smul] at h1
  rw [h1, e0_apply, e0_apply]
  exact fibreIntegral_trans d.nice d.nd d.ori d.sca γ a σ

include d in
theorem stCyc {a : AlexanderSpanierCochain₂ S D Λ n} (ha : a ∈ cyc (compactCochains S D Λ) n) (γ : Γ) : trans Λ Γ n γ a ∈ cyc (compactCochains S D Λ) n := by
  refine ⟨d.stC n γ a ha.1, ?_⟩
  have h : dif n a = 0 := ha.2
  change dif n (trans Λ Γ n γ a) = 0
  rw [← trans_dif, h, map_zero]

theorem cocycleRepIntegral_rho (γ : Γ) (x : (CocycleRep₂ d n).V) :
    cocycleRepIntegral d ((CocycleRep₂ d n).ρ γ x) = Finsupp.mapDomain (γ • ·) (cocycleRepIntegral d x) := by
  obtain ⟨c, hc, rfl⟩ := qq_surjective₃ x
  obtain ⟨g, hg, -, h⟩ := corr d.exV hc
  have h1 : trans Λ Γ n γ (c - g) - trans Λ Γ n γ c ∈ vu S D Λ n := by
    rw [← map_sub]
    have : c - g - c = -g := by abel
    rw [this]
    exact d.stQ n γ _ (Submodule.neg_mem _ hg)
  rw [qRep_rho_qq, cocycleRepIntegral_qq, cocycleRepIntegral_qq, eps_eq d _ (stCyc d h γ) h1, eps_eq d hc h (by simpa using Submodule.neg_mem _ hg)]
  exact e0_trans d h γ _

theorem cocycleRepIntegral_intertwining (γ : Γ) (x : (CocycleRep₂ d n).V) :
    (MonoidAlgebra.coeffLinearEquiv Λ).symm (cocycleRepIntegral d ((CocycleRep₂ d n).ρ γ x)) =
      Representation.ofMulAction Λ Γ S γ ((MonoidAlgebra.coeffLinearEquiv Λ).symm (cocycleRepIntegral d x)) := by
  rw [cocycleRepIntegral_rho, Representation.ofMulAction_def]
  simp

def cocycleRepIntegralHom : CocycleRep₂ d n ⟶ Rep.ofMulAction Λ Γ S :=
  Rep.ofHom
    { toLinearMap := (MonoidAlgebra.coeffLinearEquiv Λ).symm.toLinearMap ∘ₗ cocycleRepIntegral d
      isIntertwining' := fun γ => LinearMap.ext fun x => cocycleRepIntegral_intertwining d γ x }

theorem cocycleRepIntegralHom_coeff (x : (CocycleRep₂ d n).V) : ((cocycleRepIntegralHom d).hom x).coeff = cocycleRepIntegral d x := rfl

end ArithmeticGroupCohomology.CochainClassMaps
end
end
section
open Topology Filter CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.CochainClassMaps
open ArithmeticGroupCohomology.Top
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
variable {n : ℕ} (d : Dat S D Λ Γ n)

omit [Group Γ] [MulAction Γ S] [MulAction Γ D] in
theorem exists_bnd_sub_mem_vu_of_mem_coboundariesModGerms {q : ℕ} {b : AlexanderSpanierCochain₂ S D Λ q} (hb : b ∈ coboundariesModGerms₂ S D Λ q) :
    ∃ a ∈ cyc (compactCochains S D Λ) q, a ∈ coboundaryFamily₂ (compactCochains S D Λ) q ∧ a - b ∈ vu S D Λ q := by
  cases q with
  | zero =>
    have hb' : b ∈ vu S D Λ 0 := hb
    exact ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, by simpa using Submodule.neg_mem _ hb'⟩
  | succ m =>
    obtain ⟨x, hx, g, hg, rfl⟩ := mem_coboundariesModGerms₂.1 hb
    refine ⟨dif m x, ⟨dif_mem_ccs hx, dif_dif' m x⟩, Submodule.mem_map.2 ⟨x, hx, rfl⟩, ?_⟩
    have : dif m x - (dif m x + g) = -g := by abel
    rw [this]
    exact Submodule.neg_mem _ hg

omit [Group Γ] [MulAction Γ S] [MulAction Γ D] in
theorem add_mem_coboundariesModGerms {q : ℕ} {a g : AlexanderSpanierCochain₂ S D Λ q} (ha : a ∈ coboundaryFamily₂ (compactCochains S D Λ) q) (hg : g ∈ vu S D Λ q) :
    a + g ∈ coboundariesModGerms₂ S D Λ q := by
  cases q with
  | zero =>
    have h0 : a = 0 := ha
    subst h0
    have hg' : g ∈ coboundariesModGerms₂ S D Λ 0 := hg
    simpa using hg'
  | succ m =>
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 ha
    exact mem_coboundariesModGerms₂.2 ⟨x, hx, g, hg, rfl⟩

theorem eps_eq_zero_of_mem_coboundariesModGerms {b : AlexanderSpanierCochain₂ S D Λ n} (hb : b ∈ coboundariesModGerms₂ S D Λ n) (hb' : b ∈ compactCocycles S D Λ n) : eps d b hb' = 0 := by
  obtain ⟨a, hc, hbd, h⟩ := exists_bnd_sub_mem_vu_of_mem_coboundariesModGerms hb
  rw [eps_eq d hb' hc h, e0_eq_zero_of_mem_bnd d hc hbd]

theorem cocycleRepIntegralHom_iBZ_eq_zero (x : (CoboundaryRep d n).V) : (cocycleRepIntegralHom d).hom ((iBZ d n).hom x) = 0 := by
  obtain ⟨c, hc, rfl⟩ := qq_surjective₃ x
  apply MonoidAlgebra.coeff_injective
  rw [cocycleRepIntegralHom_coeff]
  exact eps_eq_zero_of_mem_coboundariesModGerms d hc (coboundariesModGerms_le_zcs n hc)

abbrev seA : ShortComplex (Rep Λ Γ) := sc (iBZ d n) (cocycleRepIntegralHom d) (cocycleRepIntegralHom_iBZ_eq_zero d)

theorem cocycleRepIntegral_surjective (f : S →₀ Λ) : ∃ x, cocycleRepIntegral d x = f := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add f g hf hg =>
    obtain ⟨x, rfl⟩ := hf
    obtain ⟨y, rfl⟩ := hg
    exact ⟨x + y, map_add _ _ _⟩
  | single σ a =>
    obtain ⟨c, hc, h1, h0⟩ := d.fib3 σ
    have hz := mem_zcs_of_mem_cyc hc
    have e : eps d c hz = Finsupp.single σ 1 := by
      rw [eps_eq d hz hc (by simp)]
      ext τ
      rw [e0_apply]
      by_cases h : τ = σ
      · subst h; simp [h1]
      · have hf : (⟨cochainFibre₂ c τ, fbr_mem_cyc hc τ⟩ : cyc (compactSupportCochains Λ (Set.univ : Set D)) n) = 0 :=
          Subtype.ext (by funext u; exact h0 τ h)
        rw [fibreIntegral_eq_of_mem_cyc d hc, hf, map_zero, Finsupp.single_apply, if_neg (Ne.symm h)]
    refine ⟨a • qq _ _ c hz, ?_⟩
    rw [map_smul, cocycleRepIntegral_qq, e]
    simp

theorem seA_shortExact₂ : (seA d).ShortExact := by
  refine sc_exact ?_ ?_ ?_
  · intro x y h
    obtain ⟨c, hc, rfl⟩ := qq_surjective₃ x
    obtain ⟨c', hc', rfl⟩ := qq_surjective₃ y
    exact (subquotientMk_eq_iff _ _).2 ((subquotientMk_eq_iff (coboundariesModGerms_le_zcs n hc) (coboundariesModGerms_le_zcs n hc')).1 h)
  · intro y
    obtain ⟨x, hx⟩ := cocycleRepIntegral_surjective d y.coeff
    exact ⟨x, MonoidAlgebra.coeff_injective hx⟩
  · intro y hy
    obtain ⟨c, hc, rfl⟩ := qq_surjective₃ y
    obtain ⟨g, hg, -, h⟩ := corr d.exV hc
    have h0 : e0 d _ h = 0 := by
      rw [← eps_eq d hc h (by simpa using Submodule.neg_mem _ hg), ← cocycleRepIntegral_qq, ← cocycleRepIntegralHom_coeff, hy]
      rfl
    have hb : c - g ∈ coboundaryFamily₂ (compactCochains S D Λ) n := d.fib2 _ h fun σ => by
      rw [← e0_apply d h, h0]; rfl
    have hc' : c ∈ coboundariesModGerms₂ S D Λ n := by simpa using add_mem_coboundariesModGerms hb hg
    exact ⟨qq _ _ c hc', rfl⟩

section ker
variable {φ : S → S → Λ} (hφ : IsKer Γ φ)
include hφ

theorem kop_mem_cyc {a : AlexanderSpanierCochain₂ S D Λ n} (ha : a ∈ cyc (compactCochains S D Λ) n) : kernelOperator₂ φ a ∈ cyc (compactCochains S D Λ) n := by
  refine ⟨kernelOperator_mem_compactSupport φ hφ.row hφ.col ha.1, ?_⟩
  have h : dif n a = 0 := ha.2
  change dif n (kernelOperator₂ φ a) = 0
  rw [← kernelOperator_differential φ hφ.row, h, ← kernelOperatorLinear_apply φ hφ.row, map_zero]

theorem fibreIntegral_kop {a : AlexanderSpanierCochain₂ S D Λ n} (ha : a ∈ cyc (compactCochains S D Λ) n) (σ : S) :
    fibreIntegral₂ d.I₀ (kernelOperator₂ φ a) σ = (e0 d a ha).sum fun τ b => b * φ σ τ := by
  classical
  set R := (hφ.row σ).toFinset
  have hsup : ∀ (f : S → Λ), (Function.support fun τ => φ σ τ * f τ) ⊆ (R : Set S) := by
    intro f τ h
    simp only [R, Set.Finite.coe_toFinset, Set.mem_setOf_eq]
    intro h0; exact h (by simp [h0])
  have e1 : (⟨cochainFibre₂ (kernelOperator₂ φ a) σ, fbr_mem_cyc (kop_mem_cyc hφ ha) σ⟩ : cyc (compactSupportCochains Λ (Set.univ : Set D)) n) =
      ∑ τ ∈ R, φ σ τ • (⟨cochainFibre₂ a τ, fbr_mem_cyc ha τ⟩ : cyc (compactSupportCochains Λ (Set.univ : Set D)) n) := by
    apply Subtype.ext
    funext u x
    rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, Finset.sum_apply]
    exact finsum_eq_sum_of_support_subset _ (hsup fun τ => a τ x)
  rw [fibreIntegral_eq_of_mem_cyc d (kop_mem_cyc hφ ha), e1, map_sum]
  simp only [map_smul, smul_eq_mul]
  have e2 : ∀ τ, d.I₀ ⟨cochainFibre₂ a τ, fbr_mem_cyc ha τ⟩ = e0 d a ha τ := fun τ => (fibreIntegral_eq_of_mem_cyc d ha τ).symm
  simp only [e2]
  rw [← finsum_eq_sum_of_support_subset _ (hsup (e0 d a ha)), Finsupp.sum,
    finsum_eq_sum_of_support_subset (s := (e0 d a ha).support) _ (fun τ h => ?_)]
  · exact Finset.sum_congr rfl fun τ _ => mul_comm _ _
  · simp only [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h0; exact h (by simp [h0])

theorem F_coeff {F : Rep.ofMulAction Λ Γ S ⟶ Rep.ofMulAction Λ Γ S}
    (hF : ∀ τ σ, (F.hom (MonoidAlgebra.single τ (1 : Λ))).coeff σ = φ σ τ) (f : S →₀ Λ) (σ : S) :
    (F.hom ((MonoidAlgebra.coeffLinearEquiv Λ).symm f)).coeff σ = f.sum fun τ b => b * φ σ τ := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg,
      Finsupp.sum_add_index' (by simp) (by intros; ring)]
  | single τ a =>
    have : (MonoidAlgebra.coeffLinearEquiv Λ).symm (Finsupp.single τ a) = a • MonoidAlgebra.single τ (1 : Λ) := by
      apply MonoidAlgebra.coeff_injective
      simp
    rw [this, map_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, hF, Finsupp.sum_single_index (by simp)]
    rfl

theorem eps_nat {F : Rep.ofMulAction Λ Γ S ⟶ Rep.ofMulAction Λ Γ S}
    (hF : ∀ τ σ, (F.hom (MonoidAlgebra.single τ (1 : Λ))).coeff σ = φ σ τ) (x : (CocycleRep₂ d n).V) :
    (cocycleRepIntegralHom d).hom ((cocycleKernelHom₂ d hφ n).hom x) = F.hom ((cocycleRepIntegralHom d).hom x) := by
  obtain ⟨c, hc, rfl⟩ := qq_surjective₃ x
  obtain ⟨g, hg, -, h⟩ := corr d.exV hc
  apply MonoidAlgebra.coeff_injective
  ext σ
  have e1 : (cocycleRepIntegralHom d).hom (qq _ _ c hc) = (MonoidAlgebra.coeffLinearEquiv Λ).symm (e0 d _ h) := by
    apply MonoidAlgebra.coeff_injective
    rw [cocycleRepIntegralHom_coeff, cocycleRepIntegral_qq, eps_eq d hc h (by simpa using Submodule.neg_mem _ hg)]
    rfl
  rw [e1, F_coeff hφ hF, ← fibreIntegral_kop d hφ h, cocycleRepIntegralHom_coeff]
  have e2 : (cocycleKernelHom₂ d hφ n).hom (qq _ _ c hc) = qq _ _ (kernelOperator₂ φ c) (kernelOperator_mem_compactCocycles hφ hc) := rfl
  rw [e2, cocycleRepIntegral_qq, eps_eq d _ (kop_mem_cyc hφ h), e0_apply]
  rw [← kernelOperatorLinear_apply φ hφ.row, ← kernelOperatorLinear_apply φ hφ.row, ← map_sub]
  refine kop_mem_van φ hφ.row ?_
  simpa using Submodule.neg_mem _ hg

def kernelOnAugmentationSeq {F : Rep.ofMulAction Λ Γ S ⟶ Rep.ofMulAction Λ Γ S}
    (hF : ∀ τ σ, (F.hom (MonoidAlgebra.single τ (1 : Λ))).coeff σ = φ σ τ) : seA d ⟶ seA d where
  τ₁ := kB d hφ n
  τ₂ := cocycleKernelHom₂ d hφ n
  τ₃ := F
  comm₁₂ := q_ext (hQ := d.stQ n) fun _ _ => rfl
  comm₂₃ := q_ext (hQ := d.stQ n) fun c hc => eps_nat d hφ hF (qq _ _ c hc)

end ker
end ArithmeticGroupCohomology.CochainClassMaps
end
end
section
open Topology Filter CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.CochainClassMaps
open ArithmeticGroupCohomology.Top

theorem exists_linearEquiv_of_bijective_correspondence₂ {Λ M N : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N]
    (R : Submodule Λ (M × N)) (h1 : ∀ m, ∃ x, (m, x) ∈ R) (h2 : ∀ x, ∃ m, (m, x) ∈ R)
    (h3 : ∀ x, ((0 : M), x) ∈ R → x = 0) (h4 : ∀ m, (m, (0 : N)) ∈ R → m = 0) :
    ∃ e : M ≃ₗ[Λ] N, ∀ m x, (m, x) ∈ R → e m = x := by
  choose f hf using h1
  have uniq : ∀ m x x', (m, x) ∈ R → (m, x') ∈ R → x = x' := fun m x x' h h' => by
    have := h3 (x - x') (by simpa using R.sub_mem h h')
    exact sub_eq_zero.1 this
  let L : M →ₗ[Λ] N :=
    { toFun := f
      map_add' := fun a b => uniq (a + b) _ _ (hf _) (by simpa using R.add_mem (hf a) (hf b))
      map_smul' := fun t a => uniq (t • a) _ _ (hf _) (by simpa using R.smul_mem t (hf a)) }
  have hb : Function.Bijective L := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a ha
      refine h4 a ?_
      have := hf a
      rwa [show f a = 0 from ha] at this
    · intro x
      obtain ⟨m, hm⟩ := h2 x
      exact ⟨m, uniq m _ _ (hf m) hm⟩
  exact ⟨LinearEquiv.ofBijective L hb, fun m x h => uniq m _ _ (hf m) h⟩

variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]

theorem invt_dif {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ invt Λ Γ q) : dif q f ∈ invt Λ Γ (q + 1) := by
  intro γ σ x
  change ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) * f (γ • σ) (fun j => γ • x (i.succAbove j)) =
    ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) * f σ (fun j => x (i.succAbove j))
  exact Finset.sum_congr rfl fun i _ => by rw [hf γ σ]

theorem neg_dif {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ neg Λ Γ (Set.univ : Set (S × D)) q) :
    dif q f ∈ neg Λ Γ (Set.univ : Set (S × D)) (q + 1) :=
  ⟨invt_dif hf.1, ArithmeticGroupCohomology.CoboundaryZigzag.dif_van hf.2⟩

theorem neg_le_cpt (q : ℕ) : neg Λ Γ (Set.univ : Set (S × D)) q ≤ cpt Λ Γ (Set.univ : Set (S × D)) q := fun f hf =>
  ArithmeticGroupCohomology.DiagonalVanishingSplitting.mem_cpt.2 ⟨∅, ArithmeticGroupCohomology.DiagonalVanishingSplitting.compactSupportSet_empty₂, Set.empty_subset _, ArithmeticGroupCohomology.DiagonalVanishingSplitting.neg_anti (Set.subset_univ _) q hf⟩

theorem cpt_dif {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ cpt Λ Γ (Set.univ : Set (S × D)) q) :
    dif q f ∈ cpt Λ Γ (Set.univ : Set (S × D)) (q + 1) := by
  obtain ⟨C, hC, hO, hf⟩ := ArithmeticGroupCohomology.DiagonalVanishingSplitting.mem_cpt.1 hf
  exact ArithmeticGroupCohomology.DiagonalVanishingSplitting.mem_cpt.2 ⟨C, hC, hO, invt_dif hf.1, ArithmeticGroupCohomology.CoboundaryZigzag.dif_van hf.2⟩

variable {n : ℕ} (d : Dat S D Λ Γ n)

abbrev ng (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q) := neg Λ Γ (Set.univ : Set (S × D)) q

theorem av_sub_sub_mem_ng {q : ℕ} {c c' : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ compactCochains S D Λ q) (hc' : c' ∈ compactCochains S D Λ q) :
    d.av q (c - c') - (d.av q c - d.av q c') ∈ ng (Λ := Λ) (Γ := Γ) (S := S) (D := D) q := by
  have hm : (-1 : Λ) • c' ∈ compactCochains S D Λ q := Submodule.smul_mem _ _ hc'
  have h1 := d.avAdd q c hc _ hm
  have h2 := d.avSmul q (-1) c' hc'
  have e : c - c' = c + (-1 : Λ) • c' := by simp [sub_eq_add_neg]
  rw [e]
  have := Submodule.add_mem _ h1 h2
  convert this using 1
  simp only [neg_smul, one_smul]; abel

theorem av_zero_mem_ng (q : ℕ) : d.av q 0 ∈ ng (Λ := Λ) (Γ := Γ) (S := S) (D := D) q :=
  (d.avKer q 0 (Submodule.zero_mem _)).2 (Submodule.zero_mem _)

theorem av_mem_of_mem_rel {q : ℕ} {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ compactCochains S D Λ q) (h : c ∈ rel (Γ := Γ) (compactCochains S D Λ q) ⊔ vu S D Λ q) :
    d.av q c ∈ ng (Λ := Λ) (Γ := Γ) (S := S) (D := D) q :=
  (d.avKer q c hc).2 h

theorem sub_mem_rel_of_av_sub_mem_ng {q : ℕ} {c c' : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ compactCochains S D Λ q) (hc' : c' ∈ compactCochains S D Λ q)
    (h : d.av q c - d.av q c' ∈ ng (Λ := Λ) (Γ := Γ) (S := S) (D := D) q) :
    c - c' ∈ rel (Γ := Γ) (compactCochains S D Λ q) ⊔ vu S D Λ q := by
  refine (d.avKer q _ (Submodule.sub_mem _ hc hc')).1 ?_
  simpa using Submodule.add_mem _ (av_sub_sub_mem_ng d hc hc') h

def cB {q : ℕ} (c : AlexanderSpanierCochain₂ S D Λ q) (hc : c ∈ compactCochains S D Λ q) : (CoboundaryRep d (q + 1)).ρ.Coinvariants :=
  Representation.Coinvariants.mk _ (qq _ _ (dif q c) (dif_mem_coboundariesModGerms hc))

theorem dif_rel {q : ℕ} {y : AlexanderSpanierCochain₂ S D Λ q} (hy : y ∈ rel (Γ := Γ) (compactCochains S D Λ q)) :
    dif q y ∈ rel (Γ := Γ) (coboundariesModGerms₂ S D Λ (q + 1)) := by
  have hle : rel (Γ := Γ) (compactCochains S D Λ q) ≤ (rel (Γ := Γ) (coboundariesModGerms₂ S D Λ (q + 1))).comap (dif q) := by
    rw [rel, Submodule.span_le]
    rintro f ⟨γ, c', hc', rfl⟩
    exact Submodule.subset_span ⟨γ, dif q c', dif_mem_coboundariesModGerms hc', by rw [map_sub, trans_dif]⟩
  exact hle hy

theorem cB_eq_zero_of_mem_rel {q : ℕ} {x : AlexanderSpanierCochain₂ S D Λ q} (hx : x ∈ compactCochains S D Λ q)
    (h : x ∈ rel (Γ := Γ) (compactCochains S D Λ q) ⊔ vu S D Λ q) : cB d x hx = 0 := by
  refine coinvariants_mk_qq_eq_zero_of_mem_rel _ ?_
  obtain ⟨y, hy, g, hg, rfl⟩ := Submodule.mem_sup.1 h
  rw [map_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (dif_rel hy)) (Submodule.mem_sup_right (ArithmeticGroupCohomology.CoboundaryZigzag.dif_van hg))

theorem cB_eq_of_sub_mem_rel {q : ℕ} {c c' : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ compactCochains S D Λ q) (hc' : c' ∈ compactCochains S D Λ q)
    (h : c - c' ∈ rel (Γ := Γ) (compactCochains S D Λ q) ⊔ vu S D Λ q) : cB d c hc = cB d c' hc' := by
  have h0 := cB_eq_zero_of_mem_rel d (Submodule.sub_mem _ hc hc') h
  refine sub_eq_zero.1 ?_
  rw [← h0, cB, cB, cB, ← map_sub]
  exact congrArg _ (subquotientMk_congr (map_sub _ _ _).symm _ _)

include d in
theorem rel_coboundariesModGerms_lift {q : ℕ} {y : AlexanderSpanierCochain₂ S D Λ (q + 1)} (hy : y ∈ rel (Γ := Γ) (coboundariesModGerms₂ S D Λ (q + 1))) :
    ∃ w ∈ rel (Γ := Γ) (compactCochains S D Λ q), y - dif q w ∈ vu S D Λ (q + 1) := by
  induction hy using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨γ, b, hb, rfl⟩ := hf
    obtain ⟨x, hx, g, hg, rfl⟩ := mem_coboundariesModGerms₂.1 hb
    refine ⟨trans Λ Γ q γ x - x, Submodule.subset_span ⟨γ, x, hx, rfl⟩, ?_⟩
    have : trans Λ Γ (q + 1) γ (dif q x + g) - (dif q x + g) - dif q (trans Λ Γ q γ x - x) =
        trans Λ Γ (q + 1) γ g - g := by
      rw [map_add, map_sub, trans_dif]; abel
    rw [this]
    exact Submodule.sub_mem _ (d.stQ _ γ g hg) hg
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ iha ihb =>
    obtain ⟨w, hw, h⟩ := iha
    obtain ⟨w', hw', h'⟩ := ihb
    refine ⟨w + w', Submodule.add_mem _ hw hw', ?_⟩
    have : a + b - dif q (w + w') = (a - dif q w) + (b - dif q w') := by rw [map_add]; abel
    rw [this]
    exact Submodule.add_mem _ h h'
  | smul t a _ iha =>
    obtain ⟨w, hw, h⟩ := iha
    refine ⟨t • w, Submodule.smul_mem _ t hw, ?_⟩
    have : t • a - dif q (t • w) = t • (a - dif q w) := by rw [map_smul, smul_sub]
    rw [this]
    exact Submodule.smul_mem _ t h

theorem mem_bnd_of_mem_coboundariesModGerms {q : ℕ} {b z : AlexanderSpanierCochain₂ S D Λ q} (hb : b ∈ coboundariesModGerms₂ S D Λ q)
    (hz : z ∈ cyc (cpt Λ Γ (Set.univ : Set (S × D))) q)
    (h : d.av q b - z ∈ ng (Λ := Λ) (Γ := Γ) (S := S) (D := D) q) :
    z ∈ coboundaryFamily₂ (cpt Λ Γ (Set.univ : Set (S × D))) q := by
  cases q with
  | zero =>
    have hb' : b ∈ vu S D Λ 0 := hb
    have h1 := av_mem_of_mem_rel d (vanishing_le_compactCochains₂ 0 hb') (Submodule.mem_sup_right hb')
    have h2 : z ∈ ng (Λ := Λ) (Γ := Γ) (S := S) (D := D) 0 := by
      simpa using Submodule.sub_mem _ h1 h
    have h3 : z ∈ cyc (neg Λ Γ (Set.univ : Set (S × D))) 0 := ⟨h2, hz.2⟩
    exact d.exN 0 h3
  | succ m =>
    obtain ⟨x, hx, g, hg, rfl⟩ := mem_coboundariesModGerms₂.1 hb
    have hdx := dif_mem_ccs hx
    have hg' := vanishing_le_compactCochains₂ _ hg
    have h1 := d.avAdd _ _ hdx _ hg'
    have h2 := av_mem_of_mem_rel d hg' (Submodule.mem_sup_right hg)
    have h3 := d.avDif m x hx
    have h4 : dif m (d.av m x) - z ∈ ng (Λ := Λ) (Γ := Γ) (S := S) (D := D) (m + 1) := by
      have := Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ h h1) h2) h3
      convert this using 1
      abel
    have h5 : dif m (d.av m x) - z ∈ cyc (neg Λ Γ (Set.univ : Set (S × D))) (m + 1) := by
      refine ⟨h4, ?_⟩
      have hz0 : dif (m + 1) z = 0 := hz.2
      change dif (m + 1) (dif m (d.av m x) - z) = 0
      rw [map_sub, dif_dif', hz0, sub_zero]
    obtain ⟨g', hg'', e⟩ := Submodule.mem_map.1 (d.exN _ h5)
    refine Submodule.mem_map.2 ⟨d.av m x - g', Submodule.sub_mem _ (d.avCpt m x hx) (neg_le_cpt m hg''), ?_⟩
    rw [map_sub, e]; abel

end ArithmeticGroupCohomology.CochainClassMaps
end
end
section
open Topology Filter CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.CochainClassMaps
open ArithmeticGroupCohomology.Top
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
variable {n : ℕ} (d : Dat S D Λ Γ n)

abbrev hmk {q : ℕ} (z : AlexanderSpanierCochain₂ S D Λ q) (hz : z ∈ cyc (cpt Λ Γ (Set.univ : Set (S × D))) q) :
    CompactSupportCohomology₂ Λ Γ (Set.univ : Set (S × D)) q :=
  CompactSupportCohomology₂.mk (Λ := Λ) (Γ := Γ) Set.univ q ⟨z, hz⟩

theorem hmk_surjective {q : ℕ} (m : CompactSupportCohomology₂ Λ Γ (Set.univ : Set (S × D)) q) : ∃ z hz, hmk z hz = m := by
  induction m using Submodule.Quotient.induction_on with
  | _ c => exact ⟨c.1, c.2, rfl⟩

theorem hmk_eq_zero_iff {q : ℕ} {z : AlexanderSpanierCochain₂ S D Λ q} (hz : z ∈ cyc (cpt Λ Γ (Set.univ : Set (S × D))) q) :
    hmk z hz = 0 ↔ z ∈ coboundaryFamily₂ (cpt Λ Γ (Set.univ : Set (S × D))) q :=
  Submodule.Quotient.mk_eq_zero _

def CoboundaryCoinvariantsKernel₂ (q : ℕ) : Submodule Λ (CoboundaryRep d q).ρ.Coinvariants :=
  LinearMap.ker (Representation.Coinvariants.map (CoboundaryRep d q).ρ (CochainRep₂ d q).ρ (iBC d q).hom)

theorem compactCochainClass_add {q : ℕ} {c c' : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ compactCochains S D Λ q) (hc' : c' ∈ compactCochains S D Λ q) :
    cB d (c + c') (Submodule.add_mem _ hc hc') = cB d c hc + cB d c' hc' := by
  rw [cB, cB, cB, ← map_add]
  exact congrArg _ (subquotientMk_congr (map_add _ _ _) _ _)

theorem cochainClass_smul (t : Λ) {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ compactCochains S D Λ q) :
    cB d (t • c) (Submodule.smul_mem _ t hc) = t • cB d c hc := by
  rw [cB, cB, ← map_smul]
  exact congrArg _ (subquotientMk_congr (map_smul _ _ _) _ _)

theorem cB_mem_coboundaryCoinvariantsKernel_iff₂ {q : ℕ} {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ compactCochains S D Λ q) :
    cB d c hc ∈ CoboundaryCoinvariantsKernel₂ d (q + 1) ↔ dif q (d.av q c) ∈ ng (Λ := Λ) (Γ := Γ) (S := S) (D := D) (q + 1) := by
  have h0 : cB d c hc ∈ CoboundaryCoinvariantsKernel₂ d (q + 1) ↔ dif q c ∈ rel (Γ := Γ) (compactCochains S D Λ (q + 1)) ⊔ vu S D Λ (q + 1) :=
    coinvariants_mk_qq_eq_zero_iff (dif_mem_ccs hc)
  rw [h0, ← d.avKer _ _ (dif_mem_ccs hc)]
  have h1 := d.avDif q c hc
  constructor
  · intro h
    simpa using Submodule.sub_mem _ h h1
  · intro h
    simpa using Submodule.add_mem _ h1 h

include d in
theorem correct {q : ℕ} {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ compactCochains S D Λ q)
    (h : dif q (d.av q c) ∈ ng (Λ := Λ) (Γ := Γ) (S := S) (D := D) (q + 1)) :
    ∃ z, ∃ _ : z ∈ cyc (cpt Λ Γ (Set.univ : Set (S × D))) q,
      d.av q c - z ∈ ng (Λ := Λ) (Γ := Γ) (S := S) (D := D) q := by
  have h5 : dif q (d.av q c) ∈ cyc (neg Λ Γ (Set.univ : Set (S × D))) (q + 1) := ⟨h, dif_dif' q _⟩
  obtain ⟨g, hg, e⟩ := Submodule.mem_map.1 (d.exN _ h5)
  refine ⟨d.av q c - g, ⟨Submodule.sub_mem _ (d.avCpt q c hc) (neg_le_cpt q hg), ?_⟩, by simpa using hg⟩
  change dif q (d.av q c - g) = 0
  rw [map_sub, e, sub_self]

theorem coboundariesModGerms_of_bnd {q : ℕ} {c z : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ compactCochains S D Λ q)
    (h : d.av q c - z ∈ ng (Λ := Λ) (Γ := Γ) (S := S) (D := D) q)
    (hb : z ∈ coboundaryFamily₂ (cpt Λ Γ (Set.univ : Set (S × D))) q) :
    ∃ x ∈ coboundariesModGerms₂ S D Λ q, c - x ∈ rel (Γ := Γ) (compactCochains S D Λ q) ⊔ vu S D Λ q := by
  cases q with
  | zero =>
    have h0 : z = 0 := hb
    subst h0
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [sub_zero]
    exact (d.avKer 0 c hc).1 (by simpa using h)
  | succ m =>
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hb
    obtain ⟨x, hx, hxw⟩ := d.avSur m w hw
    refine ⟨dif m x, dif_mem_coboundariesModGerms hx, sub_mem_rel_of_av_sub_mem_ng d hc (dif_mem_ccs hx) ?_⟩
    have h1 := d.avDif m x hx
    have h2 := neg_dif hxw
    rw [map_sub] at h2
    convert Submodule.sub_mem _ (Submodule.sub_mem _ h h2) h1 using 1
    abel

def RR (p : ℕ) : Submodule Λ (CompactSupportCohomology₂ Λ Γ (Set.univ : Set (S × D)) p × CoboundaryCoinvariantsKernel₂ d (p + 1)) where
  carrier := {y | ∃ c, ∃ hc : c ∈ compactCochains S D Λ p, ∃ z, ∃ hz : z ∈ cyc (cpt Λ Γ (Set.univ : Set (S × D))) p,
    d.av p c - z ∈ ng (Λ := Λ) (Γ := Γ) (S := S) (D := D) p ∧ y.1 = hmk z hz ∧ y.2.1 = cB d c hc}
  add_mem' := by
    rintro a b ⟨c, hc, z, hz, h, h1, h2⟩ ⟨c', hc', z', hz', h', h1', h2'⟩
    refine ⟨c + c', Submodule.add_mem _ hc hc', z + z', Submodule.add_mem _ hz hz', ?_, ?_, ?_⟩
    · convert Submodule.add_mem _ (Submodule.add_mem _ (d.avAdd p c hc c' hc') h) h' using 1
      abel
    · rw [Prod.fst_add, h1, h1']; exact (map_add _ _ _).symm
    · rw [Prod.snd_add, Submodule.coe_add, h2, h2', compactCochainClass_add]
  zero_mem' := ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by simpa using av_zero_mem_ng d p, rfl, by
    refine (?_ : (0 : (CoboundaryRep d (p + 1)).ρ.Coinvariants) = _)
    rw [cB]
    have : qq (stB d (p + 1)) (d.stQ (p + 1)) (dif p 0) (dif_mem_coboundariesModGerms (Submodule.zero_mem _)) = 0 :=
      (qq_eq_zero_iff _).2 (by rw [map_zero]; exact Submodule.zero_mem _)
    rw [this, map_zero]⟩
  smul_mem' := by
    rintro t a ⟨c, hc, z, hz, h, h1, h2⟩
    refine ⟨t • c, Submodule.smul_mem _ t hc, t • z, Submodule.smul_mem _ t hz, ?_, ?_, ?_⟩
    · convert Submodule.add_mem _ (d.avSmul p t c hc) (Submodule.smul_mem _ t h) using 1
      rw [smul_sub]; abel
    · rw [Prod.smul_fst, h1]; exact (map_smul _ _ _).symm
    · rw [Prod.smul_snd, Submodule.coe_smul, h2, cochainClass_smul]

theorem T1 {p : ℕ} (hp : p ≠ n) : ∃ e : CompactSupportCohomology₂ Λ Γ (Set.univ : Set (S × D)) p ≃ₗ[Λ] CoboundaryCoinvariantsKernel₂ d (p + 1),
    ∀ c (hc : c ∈ compactCochains S D Λ p) z (hz : z ∈ cyc (cpt Λ Γ (Set.univ : Set (S × D))) p),
      d.av p c - z ∈ ng (Λ := Λ) (Γ := Γ) (S := S) (D := D) p → (e (hmk z hz)).1 = cB d c hc := by
  have mem : ∀ c (hc : c ∈ compactCochains S D Λ p) z (hz : z ∈ cyc (cpt Λ Γ (Set.univ : Set (S × D))) p),
      d.av p c - z ∈ ng (Λ := Λ) (Γ := Γ) (S := S) (D := D) p → cB d c hc ∈ CoboundaryCoinvariantsKernel₂ d (p + 1) := by
    intro c hc z hz h
    refine (cB_mem_coboundaryCoinvariantsKernel_iff₂ d hc).2 ?_
    have h0 : dif p z = 0 := hz.2
    simpa [h0] using neg_dif h
  have h1 : ∀ m, ∃ x, (m, x) ∈ RR d p := by
    intro m
    obtain ⟨z, hz, rfl⟩ := hmk_surjective m
    obtain ⟨c, hc, h⟩ := d.avSur p z hz.1
    exact ⟨⟨cB d c hc, mem c hc z hz h⟩, c, hc, z, hz, h, rfl, rfl⟩
  have h2 : ∀ x, ∃ m, (m, x) ∈ RR d p := by
    rintro ⟨k, hk⟩
    obtain ⟨x, rfl⟩ := Representation.Coinvariants.mk_surjective _ k
    obtain ⟨b, hb, rfl⟩ := qq_surjective₃ x
    obtain ⟨c, hc, g, hg, rfl⟩ := mem_coboundariesModGerms₂.1 hb
    have e1 : Representation.Coinvariants.mk (CoboundaryRep d (p + 1)).ρ (qq _ _ _ hb) = cB d c hc :=
      congrArg _ ((subquotientMk_eq_iff _ _).2 (by simpa using hg))
    have hk' : cB d c hc ∈ CoboundaryCoinvariantsKernel₂ d (p + 1) := e1 ▸ hk
    obtain ⟨z, hz, h⟩ := correct d hc ((cB_mem_coboundaryCoinvariantsKernel_iff₂ d hc).1 hk')
    exact ⟨hmk z hz, c, hc, z, hz, h, rfl, e1⟩
  have h3 : ∀ x, ((0 : CompactSupportCohomology₂ Λ Γ (Set.univ : Set (S × D)) p), x) ∈ RR d p → x = 0 := by
    rintro ⟨k, hk⟩ ⟨c, hc, z, hz, h, h1, h2⟩
    apply Subtype.ext
    obtain ⟨x, hx, hcx⟩ := coboundariesModGerms_of_bnd d hc h ((hmk_eq_zero_iff hz).1 h1.symm)
    change k = 0
    rw [show k = cB d c hc from h2, cB_eq_of_sub_mem_rel d hc (coboundariesModGerms_le_ccs p hx) hcx, cB]
    have : qq (stB d (p + 1)) (d.stQ (p + 1)) (dif p x) (dif_mem_coboundariesModGerms (coboundariesModGerms_le_ccs p hx)) = 0 :=
      (qq_eq_zero_iff _).2 (mem_compactCocycles.1 (coboundariesModGerms_le_zcs p hx)).2
    rw [this, map_zero]
  have h4 : ∀ m, (m, (0 : CoboundaryCoinvariantsKernel₂ d (p + 1))) ∈ RR d p → m = 0 := by
    rintro m ⟨c, hc, z, hz, h, h1, h2⟩
    have h0 : cB d c hc = 0 := h2.symm
    obtain ⟨y, hy, g, hg, e⟩ := Submodule.mem_sup.1 ((coinvariants_mk_qq_eq_zero_iff (dif_mem_coboundariesModGerms hc)).1 h0)
    obtain ⟨w, hw, hyw⟩ := rel_coboundariesModGerms_lift d hy
    have hwc : w ∈ compactCochains S D Λ p := rel_le (d.stC p) hw
    have hz' : c - w ∈ compactCocycles S D Λ p := by
      refine mem_compactCocycles.2 ⟨Submodule.sub_mem _ hc hwc, ?_⟩
      rw [map_sub, ← e]
      have : y + g - dif p w = (y - dif p w) + g := by abel
      rw [this]
      exact Submodule.add_mem _ hyw hg
    have hb := (zcs_eq_coboundariesModGerms d hp).le hz'
    have h3 := av_sub_sub_mem_ng d hc hwc
    have h4 := av_mem_of_mem_rel d hwc (Submodule.mem_sup_left hw)
    have h5 : d.av p (c - w) - z ∈ ng (Λ := Λ) (Γ := Γ) (S := S) (D := D) p := by
      convert Submodule.sub_mem _ (Submodule.add_mem _ h3 h) h4 using 1
      abel
    have h1' : m = hmk z hz := h1
    rw [h1']
    exact (hmk_eq_zero_iff hz).2 (mem_bnd_of_mem_coboundariesModGerms d hb hz h5)
  obtain ⟨e, he⟩ := exists_linearEquiv_of_bijective_correspondence₂ (RR d p) h1 h2 h3 h4
  exact ⟨e, fun c hc z hz h => congrArg Subtype.val
    (he _ ⟨cB d c hc, mem c hc z hz h⟩ ⟨c, hc, z, hz, h, rfl, rfl⟩)⟩

end ArithmeticGroupCohomology.CochainClassMaps
end
end
section
open Topology Filter CategoryTheory groupHomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.CochainClassMaps
open ArithmeticGroupCohomology.Top

section abs
variable {Λ Γ : Type} [CommRing Λ] [Group Γ] {X : ShortComplex (Rep.{0} Λ Γ)} (hX : X.ShortExact)
include hX

theorem coinvariants_map_injective₂ (h : Subsingleton (groupHomology X.X₃ 1)) :
    Function.Injective (Representation.Coinvariants.map X.X₁.ρ X.X₂.ρ X.f.hom) := by
  intro a b hab
  apply (h0e X.X₁).symm.injective
  apply h0_inj hX h
  rw [h0e_symm_naturality, h0e_symm_naturality, hab]

theorem coinvariants_exact (y : X.X₂.ρ.Coinvariants) (hy : Representation.Coinvariants.map X.X₂.ρ X.X₃.ρ X.g.hom y = 0) :
    ∃ x, Representation.Coinvariants.map X.X₁.ρ X.X₂.ρ X.f.hom x = y := by
  have hy' : (map (MonoidHom.id Γ) X.g 0).hom ((h0e X.X₂).symm y) = 0 := by
    rw [h0e_symm_naturality, hy, map_zero]
  obtain ⟨x, hx⟩ := h0_exact hX _ hy'
  refine ⟨h0e X.X₁ x, ?_⟩
  rw [← h0e_naturality, hx, LinearEquiv.apply_symm_apply]

end abs

variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
variable {n : ℕ} (d : Dat S D Λ Γ n)

theorem rel_mono {q : ℕ} {P P' : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q)} (h : P ≤ P') :
    rel (Γ := Γ) P ≤ rel (Γ := Γ) P' :=
  Submodule.span_mono fun _ ⟨γ, c, hc, e⟩ => ⟨γ, c, h hc, e⟩

def cA (c : AlexanderSpanierCochain₂ S D Λ n) (hc : c ∈ compactCocycles S D Λ n) : (Rep.ofMulAction Λ Γ S).ρ.Coinvariants :=
  Representation.Coinvariants.mk _ ((cocycleRepIntegralHom d).hom (qq _ _ c hc))

theorem auxiliaryMap_add {c c' : AlexanderSpanierCochain₂ S D Λ n} (hc : c ∈ compactCocycles S D Λ n) (hc' : c' ∈ compactCocycles S D Λ n) :
    cA d (c + c') (Submodule.add_mem _ hc hc') = cA d c hc + cA d c' hc' := by
  rw [cA, cA, cA, ← map_add, ← map_add]; rfl

theorem compactCocycleClass_smul (t : Λ) {c : AlexanderSpanierCochain₂ S D Λ n} (hc : c ∈ compactCocycles S D Λ n) :
    cA d (t • c) (Submodule.smul_mem _ t hc) = t • cA d c hc := by
  rw [cA, cA, ← map_smul, ← map_smul]; rfl

theorem cA_eq_coinvariants_map (c : AlexanderSpanierCochain₂ S D Λ n) (hc : c ∈ compactCocycles S D Λ n) :
    cA d c hc = Representation.Coinvariants.map (CocycleRep₂ d n).ρ (Rep.ofMulAction Λ Γ S).ρ (cocycleRepIntegralHom d).hom
      (Representation.Coinvariants.mk _ (qq _ _ c hc)) := rfl

def TopDegreeCoinvariantsRelation : Submodule Λ (CompactSupportCohomology₂ Λ Γ (Set.univ : Set (S × D)) n × (Rep.ofMulAction Λ Γ S).ρ.Coinvariants) where
  carrier := {y | ∃ c, ∃ hc : c ∈ compactCocycles S D Λ n, ∃ z, ∃ hz : z ∈ cyc (cpt Λ Γ (Set.univ : Set (S × D))) n,
    d.av n c - z ∈ ng (Λ := Λ) (Γ := Γ) (S := S) (D := D) n ∧ y.1 = hmk z hz ∧ y.2 = cA d c hc}
  add_mem' := by
    rintro a b ⟨c, hc, z, hz, h, h1, h2⟩ ⟨c', hc', z', hz', h', h1', h2'⟩
    refine ⟨c + c', Submodule.add_mem _ hc hc', z + z', Submodule.add_mem _ hz hz', ?_, ?_, ?_⟩
    · convert Submodule.add_mem _ (Submodule.add_mem _ (d.avAdd n c hc.1 c' hc'.1) h) h' using 1
      abel
    · rw [Prod.fst_add, h1, h1']; exact (map_add _ _ _).symm
    · rw [Prod.snd_add, h2, h2', auxiliaryMap_add]
  zero_mem' := ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by simpa using av_zero_mem_ng d n, rfl, by
    refine (?_ : (0 : (Rep.ofMulAction Λ Γ S).ρ.Coinvariants) = _)
    rw [cA]
    have : qq (d.stZ n) (d.stQ n) 0 (Submodule.zero_mem _) = 0 := rfl
    rw [this, map_zero, map_zero]⟩
  smul_mem' := by
    rintro t a ⟨c, hc, z, hz, h, h1, h2⟩
    refine ⟨t • c, Submodule.smul_mem _ t hc, t • z, Submodule.smul_mem _ t hz, ?_, ?_, ?_⟩
    · convert Submodule.add_mem _ (d.avSmul n t c hc.1) (Submodule.smul_mem _ t h) using 1
      rw [smul_sub]; abel
    · rw [Prod.smul_fst, h1]; exact (map_smul _ _ _).symm
    · rw [Prod.smul_snd, h2, compactCocycleClass_smul]

theorem zlift (z : AlexanderSpanierCochain₂ S D Λ n) (hz : z ∈ cyc (cpt Λ Γ (Set.univ : Set (S × D))) n) :
    ∃ c, ∃ _ : c ∈ compactCocycles S D Λ n, d.av n c - z ∈ ng (Λ := Λ) (Γ := Γ) (S := S) (D := D) n := by
  obtain ⟨x, hx, h⟩ := d.avSur n z hz.1
  have hG : cB d x hx ∈ CoboundaryCoinvariantsKernel₂ d (n + 1) := by
    refine (cB_mem_coboundaryCoinvariantsKernel_iff₂ d hx).2 ?_
    have h0 : dif n z = 0 := hz.2
    simpa [h0] using neg_dif h
  have hB0 : cB d x hx = 0 :=
    coinvariants_map_injective₂ (seB_shortExact d (Nat.succ_ne_self n)) (acB d (n + 2) (by omega) 1 one_pos)
      ((LinearMap.mem_ker.1 hG).trans (map_zero _).symm)
  obtain ⟨y, hy, g, hg, e⟩ := Submodule.mem_sup.1 ((coinvariants_mk_qq_eq_zero_iff (dif_mem_coboundariesModGerms hx)).1 hB0)
  obtain ⟨w, hw, hyw⟩ := rel_coboundariesModGerms_lift d hy
  have hwc : w ∈ compactCochains S D Λ n := rel_le (d.stC n) hw
  have hz' : x - w ∈ compactCocycles S D Λ n := by
    refine mem_compactCocycles.2 ⟨Submodule.sub_mem _ hx hwc, ?_⟩
    rw [map_sub, ← e]
    have : y + g - dif n w = (y - dif n w) + g := by abel
    rw [this]
    exact Submodule.add_mem _ hyw hg
  have h3 := av_sub_sub_mem_ng d hx hwc
  have h4 := av_mem_of_mem_rel d hwc (Submodule.mem_sup_left hw)
  have h5 : d.av n (x - w) - z ∈ ng (Λ := Λ) (Γ := Γ) (S := S) (D := D) n := by
    convert Submodule.sub_mem _ (Submodule.add_mem _ h3 h) h4 using 1
    abel
  exact ⟨_, hz', h5⟩

theorem T2 : ∃ e : CompactSupportCohomology₂ Λ Γ (Set.univ : Set (S × D)) n ≃ₗ[Λ] (Rep.ofMulAction Λ Γ S).ρ.Coinvariants,
    ∀ c (hc : c ∈ compactCocycles S D Λ n) z (hz : z ∈ cyc (cpt Λ Γ (Set.univ : Set (S × D))) n),
      d.av n c - z ∈ ng (Λ := Λ) (Γ := Γ) (S := S) (D := D) n → e (hmk z hz) = cA d c hc := by
  have h1 : ∀ m, ∃ x, (m, x) ∈ TopDegreeCoinvariantsRelation d := by
    intro m
    obtain ⟨z, hz, rfl⟩ := hmk_surjective m
    obtain ⟨c, hc, h⟩ := zlift d z hz
    exact ⟨cA d c hc, c, hc, z, hz, h, rfl, rfl⟩
  have h2 : ∀ x, ∃ m, (m, x) ∈ TopDegreeCoinvariantsRelation d := by
    intro k
    obtain ⟨y, rfl⟩ := Representation.Coinvariants.mk_surjective _ k
    obtain ⟨x, hx⟩ := cocycleRepIntegral_surjective d y.coeff
    obtain ⟨c, hc, rfl⟩ := qq_surjective₃ x
    have hy : (cocycleRepIntegralHom d).hom (qq _ _ c hc) = y := MonoidAlgebra.coeff_injective hx
    have hB0 : cB d c (mem_compactCocycles.1 hc).1 ∈ CoboundaryCoinvariantsKernel₂ d (n + 1) := by
      have : cB d c (mem_compactCocycles.1 hc).1 = 0 := by
        rw [cB, (qq_eq_zero_iff _).2 (mem_compactCocycles.1 hc).2, map_zero]
      rw [this]; exact Submodule.zero_mem _
    obtain ⟨z, hz, h⟩ := correct d (mem_compactCocycles.1 hc).1 ((cB_mem_coboundaryCoinvariantsKernel_iff₂ d _).1 hB0)
    exact ⟨hmk z hz, c, hc, z, hz, h, rfl, by rw [cA, hy]⟩
  have h3 : ∀ x, ((0 : CompactSupportCohomology₂ Λ Γ (Set.univ : Set (S × D)) n), x) ∈ TopDegreeCoinvariantsRelation d → x = 0 := by
    rintro k ⟨c, hc, z, hz, h, h1, h2⟩
    obtain ⟨x, hx, hcx⟩ := coboundariesModGerms_of_bnd d hc.1 h ((hmk_eq_zero_iff hz).1 h1.symm)
    have hxz := coboundariesModGerms_le_zcs n hx
    have hw : c - x ∈ compactCocycles S D Λ n := Submodule.sub_mem _ hc hxz
    have hW : Representation.Coinvariants.mk (CocycleRep₂ d n).ρ (qq _ _ _ hw) = 0 :=
      coinvariants_map_injective₂ (seZ_shortExact d n) (acB d (n + 1) (by omega) 1 one_pos)
        ((coinvariants_mk_qq_eq_zero_of_mem_rel (hP := d.stC n) (hQ := d.stQ n) (compactCocycles_le_compactCochains n hw) hcx).trans (map_zero _).symm)
    have e1 : cA d (c - x) hw = 0 := by rw [cA_eq_coinvariants_map, hW, map_zero]
    have e2 : cA d x hxz = 0 := by
      rw [cA]
      have : (cocycleRepIntegralHom d).hom (qq _ _ x hxz) = 0 := cocycleRepIntegralHom_iBZ_eq_zero d (qq _ _ x hx)
      rw [this, map_zero]
    have e3 := auxiliaryMap_add d hw hxz
    rw [e1, e2, add_zero] at e3
    have e4 : cA d (c - x + x) (Submodule.add_mem _ hw hxz) = cA d c hc := by
      congr 1; exact sub_add_cancel c x
    rw [show k = cA d c hc from h2, ← e4, e3]
  have h4 : ∀ m, (m, (0 : (Rep.ofMulAction Λ Γ S).ρ.Coinvariants)) ∈ TopDegreeCoinvariantsRelation d → m = 0 := by
    rintro m ⟨c, hc, z, hz, h, h1, h2⟩
    have h0 : Representation.Coinvariants.map (CocycleRep₂ d n).ρ (Rep.ofMulAction Λ Γ S).ρ (cocycleRepIntegralHom d).hom
        (Representation.Coinvariants.mk _ (qq _ _ c hc)) = 0 := h2.symm
    obtain ⟨t, ht⟩ := coinvariants_exact (seA_shortExact₂ d) _ h0
    obtain ⟨u, rfl⟩ := Representation.Coinvariants.mk_surjective _ t
    obtain ⟨b, hb, rfl⟩ := qq_surjective₃ (hP := stB d n) (hQ := d.stQ n) u
    have hbz := coboundariesModGerms_le_zcs n hb
    have e1 : Representation.Coinvariants.mk (CocycleRep₂ d n).ρ (qq _ _ b hbz) =
      Representation.Coinvariants.mk _ (qq _ _ c hc) := ht
    have e2 : Representation.Coinvariants.mk (CocycleRep₂ d n).ρ (qq _ _ (c - b) (Submodule.sub_mem _ hc hbz)) = 0 := by
      rw [show qq (d.stZ n) (d.stQ n) (c - b) (Submodule.sub_mem _ hc hbz) =
        qq _ _ c hc - qq _ _ b hbz from rfl, map_sub, e1, sub_self]
    have e3 := (coinvariants_mk_qq_eq_zero_iff _).1 e2
    have le := sup_le_sup_right (rel_mono (Γ := Γ) (compactCocycles_le_compactCochains (S := S) (D := D) (Λ := Λ) n)) (vu S D Λ n)
    have e4 : c - b ∈ rel (Γ := Γ) (compactCochains S D Λ n) ⊔ vu S D Λ n := le e3
    have hbc := compactCocycles_le_compactCochains n hbz
    have e5 := av_mem_of_mem_rel d (Submodule.sub_mem _ hc.1 hbc) e4
    have e6 := av_sub_sub_mem_ng d hc.1 hbc
    have h5 : d.av n b - z ∈ ng (Λ := Λ) (Γ := Γ) (S := S) (D := D) n := by
      convert Submodule.add_mem _ (Submodule.sub_mem _ e6 e5) h using 1
      abel
    have h1' : m = hmk z hz := h1
    rw [h1']
    exact (hmk_eq_zero_iff hz).2 (mem_bnd_of_mem_coboundariesModGerms d hb hz h5)
  obtain ⟨e, he⟩ := exists_linearEquiv_of_bijective_correspondence₂ (TopDegreeCoinvariantsRelation d) h1 h2 h3 h4
  exact ⟨e, fun c hc z hz h => he _ _ ⟨c, hc, z, hz, h, rfl, rfl⟩⟩

end ArithmeticGroupCohomology.CochainClassMaps
end
end
