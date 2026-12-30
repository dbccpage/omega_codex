import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.SectionSpace

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries Filter Topology

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}

theorem mem_idempotentBundleSections_of_summand {n : ℕ} {e E : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')} {r : ℝ}
    (h : e * E = E) {w : Fin n → MvPowerSeries (Fin g) C'} (hw : w ∈ idempotentBundleSections E r) :
    w ∈ idempotentBundleSections e r := by
  refine ⟨hw.1, ?_⟩
  have h2 : E.mulVec w = w := hw.2
  calc e.mulVec w = e.mulVec (E.mulVec w) := by rw [h2]
    _ = (e * E).mulVec w := Matrix.mulVec_mulVec _ _ _
    _ = w := by rw [h, h2]

def summandBundle (B : polydiscConnectionBundle p C' g act d)
    (E : ℝ → Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) C')) (m' : ℕ) (H : Subgroup G)
    (hE : ∀ r ∈ admissibleNormRadii C' p, (∀ a b, E r a b ∈ tateAlgebraEqualRadius C' g r) ∧ E r * E r = E r ∧
      B.e r * E r = E r ∧ E r * B.e r = E r ∧ (E r).trace = (m' : MvPowerSeries (Fin g) C'))
    (hc : ∀ r ∈ admissibleNormRadii C' p, ∀ r' ∈ admissibleNormRadii C' p, r' ≤ r →
      E r * E r' = E r' ∧ E r' * E r = E r)
    (hna : ∀ r ∈ admissibleNormRadii C' p, ∀ w ∈ idempotentBundleSections (E r) r, B.na w ∈ idempotentBundleSections (E r) r)
    (hρ : ∀ σ ∈ H, ∀ r ∈ admissibleNormRadii C' p, ∀ w ∈ idempotentBundleSections (E r) r, B.ρ σ w ∈ idempotentBundleSections (E r) r) :
    polydiscConnectionBundle p C' g (fun (σ : H) f => act σ f) d where
  n := B.n
  m := m'
  e := E
  e_mem r hr := (hE r hr).1
  e_idem r hr := (hE r hr).2.1
  e_rank r hr := (hE r hr).2.2.2.2
  idempotent_compat := hc
  na := B.na
  connectionMem := hna
  nabla_leibniz r hr f hf w hw := B.nabla_leibniz r hr f hf w (mem_idempotentBundleSections_of_summand (hE r hr).2.2.1 hw)
  ρ σ := B.ρ σ
  ρ_mem r hr σ w hw := hρ σ σ.2 r hr w hw
  ρ_one r hr w hw := B.ρ_one r hr w (mem_idempotentBundleSections_of_summand (hE r hr).2.2.1 hw)
  ρ_mul r hr σ τ w hw := B.ρ_mul r hr σ τ w (mem_idempotentBundleSections_of_summand (hE r hr).2.2.1 hw)
  ρ_semi r hr σ f hf w hw := B.ρ_semi r hr σ f hf w (mem_idempotentBundleSections_of_summand (hE r hr).2.2.1 hw)
  ρ_bdd r hr σ := by
    obtain ⟨K, hK⟩ := B.ρ_bdd r hr σ
    exact ⟨K, fun w hw => hK w (mem_idempotentBundleSections_of_summand (hE r hr).2.2.1 hw)⟩
  ρ_cont r hr w hw ε hε :=
    (continuous_subtype_val.tendsto (1 : H)).eventually
      (B.ρ_cont r hr w (mem_idempotentBundleSections_of_summand (hE r hr).2.2.1 hw) ε hε)
  v σ := B.v σ
  rho_nabla r hr σ w hw := B.rho_nabla r hr σ w (mem_idempotentBundleSections_of_summand (hE r hr).2.2.1 hw)

section

variable (B : polydiscConnectionBundle p C' g act d)
    (E : ℝ → Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) C')) (m' : ℕ) (H : Subgroup G)
    (hE : ∀ r ∈ admissibleNormRadii C' p, (∀ a b, E r a b ∈ tateAlgebraEqualRadius C' g r) ∧ E r * E r = E r ∧
      B.e r * E r = E r ∧ E r * B.e r = E r ∧ (E r).trace = (m' : MvPowerSeries (Fin g) C'))
    (hc : ∀ r ∈ admissibleNormRadii C' p, ∀ r' ∈ admissibleNormRadii C' p, r' ≤ r →
      E r * E r' = E r' ∧ E r' * E r = E r)
    (hna : ∀ r ∈ admissibleNormRadii C' p, ∀ w ∈ idempotentBundleSections (E r) r, B.na w ∈ idempotentBundleSections (E r) r)
    (hρ : ∀ σ ∈ H, ∀ r ∈ admissibleNormRadii C' p, ∀ w ∈ idempotentBundleSections (E r) r, B.ρ σ w ∈ idempotentBundleSections (E r) r)

theorem summandBundle_star (hB : isAdmissibleBundleFactor B) :
    isAdmissibleBundleFactor (summandBundle B E m' H hE hc hna hρ) :=
  ⟨hB.1.comp continuous_subtype_val, hB.2.1, fun σ => hB.2.2 σ⟩

theorem summandBundle_e : (summandBundle B E m' H hE hc hna hρ).e = E := rfl
theorem summandBundle_n : (summandBundle B E m' H hE hc hna hρ).n = B.n := rfl
theorem summandBundle_m : (summandBundle B E m' H hE hc hna hρ).m = m' := rfl
theorem summandBundle_connection : (summandBundle B E m' H hE hc hna hρ).na = B.na := rfl
theorem summandBundle_ρ (σ : H) : (summandBundle B E m' H hE hc hna hρ).ρ σ = B.ρ σ := rfl
theorem summandBundle_v (σ : H) : (summandBundle B E m' H hE hc hna hρ).v σ = B.v σ := rfl

theorem connectionIterate_summandBundle (k : ℕ) :
    connectionIterate (summandBundle B E m' H hE hc hna hρ) k = connectionIterate B k := rfl

theorem summandBundle_bound {la0 : ℝ} (hB : connectionSplittingBound B la0) :
    connectionSplittingBound (summandBundle B E m' H hE hc hna hρ) la0 := by
  intro la hla r hr w hw
  obtain ⟨K, hK⟩ := hB la hla r hr w (mem_idempotentBundleSections_of_summand (hE r hr).2.2.1 hw)
  exact ⟨K, fun k => by rw [connectionIterate_summandBundle]; exact hK k⟩

end

theorem isPolydiscActionSetting_sub {actC : G →* RingAut C'} {act' : G →* RingAut (MvPowerSeries (Fin g) C')}
    (H : Subgroup G) (h : isPolydiscActionSetting p actC act' d) :
    isPolydiscActionSetting p (actC.comp H.subtype) (act'.comp H.subtype) d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨fun σ a => h1 σ a, fun a => (h2 a).comp continuous_subtype_val, fun σ a f => h3 σ a f,
    fun σ f => h4 σ f, fun σ f c hc => h5 σ f c hc, fun r hr σ f hf => h6 r hr σ f hf, h7⟩

theorem baseFieldGroupSetting_sub {C'' : Type*} [NontriviallyNormedField C''] (H : Subgroup G)
    (h : baseFieldGroupSetting p C'' G) : baseFieldGroupSetting p C'' H := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, inferInstance⟩

theorem invariantsBoundAllOpenSubgroups_sub {act' : G →* RingAut (MvPowerSeries (Fin g) C')} (H : Subgroup G)
    (hH : IsOpen (H : Set G)) (h : invariantsBoundAllOpenSubgroups act') : invariantsBoundAllOpenSubgroups (act'.comp H.subtype) := by
  intro H' hH' ε hε
  have hopen : IsOpen ((H'.map H.subtype : Subgroup G) : Set G) := by
    rw [Subgroup.coe_map]
    exact hH.isOpenMap_subtype_val _ hH'
  obtain ⟨ε', hε', hmain⟩ := h (H'.map H.subtype) hopen ε hε
  refine ⟨ε', hε', fun κ hκ f hf hσ I hI => hmain κ hκ f hf ?_ I hI⟩
  rintro τ ⟨σ, hσH', rfl⟩
  exact hσ σ hσH'

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
