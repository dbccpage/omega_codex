import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ParameterSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinSeriesInduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.GodementJacquet (shiftedSatakeUnion lsm MembersHaveParameters)

variable {k : Type} [Field k] [NumberField k]

theorem multisetEvaluation_add (m₁ m₂ : Multiset (ℝ × Form k × Sys k)) : shiftedSatakeUnion (m₁ + m₂) = shiftedSatakeUnion m₁ + shiftedSatakeUnion m₂ := by
  funext v; simp [shiftedSatakeUnion, Multiset.add_bind]
theorem multisetParameterSum_add (m₁ m₂ : Multiset (ℝ × Form k × Sys k)) (P : Form k → (k →+* ℂ) → Multiset (ℤ × ℂ)) (τ : k →+* ℂ) : lsm (m₁ + m₂) P τ = lsm m₁ P τ + lsm m₂ P τ := by
  simp [lsm, Multiset.add_bind]
theorem dbl_add (κ : Pl k → ℂ) (a b : Sys k) : dbl κ (a + b) = dbl κ a + dbl κ b := by
  funext v; simp only [ArchimedeanConverse.dbl, Pi.add_apply, Multiset.map_add]; abel

theorem bth_append_add {β₁ β₂ : List CharacterEntry} {p₁ p₂ : Multiset ℂ} (h₁ : Bth β₁ p₁) (h₂ : Bth β₂ p₂) : Bth (β₁ ++ β₂) (p₁ + p₂) := by
  unfold Bth at *
  rw [← Multiset.coe_add, Multiset.map_add, h₁, h₂, Multiset.add_bind]

theorem map_add_map {α β : Type} (s : Multiset α) (g h : α → β) : s.map g + s.map h = s.bind fun x => {g x, h x} := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.cons_bind, ← ih, Multiset.insert_eq_cons]
    rw [← Multiset.singleton_add, ← Multiset.singleton_add (h a), ← Multiset.singleton_add (g a) {h a}]
    abel

theorem bothParities_append_shift (l : List CharacterEntry) : Bth (l ++ l.map (· + (1, 0))) ((l : Multiset CharacterEntry).map Prod.snd) := by
  unfold Bth
  rw [← Multiset.coe_add, Multiset.map_add, ← Multiset.map_coe, Multiset.map_map, map_add_map, Multiset.bind_map]
  refine Multiset.bind_congr fun x _ => ?_
  simp only [Function.comp, Prod.fst_add, Prod.snd_add, add_zero]
  rcases Int.emod_two_eq_zero_or_one x.1 with h | h
  · have : (x.1 + 1) % 2 = 1 := by omega
    rw [h, this]
  · have : (x.1 + 1) % 2 = 0 := by omega
    rw [h, this, Multiset.pair_comm]

variable [IsTotallyReal k] [AdeleTopologyProperties k]

def D (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (P : Form k → (k →+* ℂ) → Multiset (ℤ × ℂ)) (κ : Pl k → ℂ) (S : Finset (Pl k)) (mm : Multiset (ℝ × Form k × Sys k)) (n : ℕ) (β : (k →+* ℂ) → List CharacterEntry) (S₁ : Finset (Pl k)) : Prop :=
  0 < n ∧ (∀ v ∉ S, (dbl κ (shiftedSatakeUnion mm) v).card = n) ∧ (∀ τ, (β τ).length = n ∧ Bth (β τ) (pR (lsm mm P τ))) ∧ S₁.Nonempty ∧
  ∀ S' ⊇ S₁, IsUnramifiedCharacterOff (1 : k) (S' : Set (Pl k)) → ∃ Φ : G k n → ℂ, HasLocalGodementJacquetData A S' (dbl κ (shiftedSatakeUnion mm)) β Φ

theorem d_add (hes : AutomorphicForSumOfParameters) {A : UniformInfinitePlaces k ℝ (k →+* ℂ)} (hAr : ∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) {P κ S m₁ m₂ n₁ n₂ β₁ β₂ S₁ S₂}
    (h₁ : D A P κ S m₁ n₁ β₁ S₁) (h₂ : D A P κ S m₂ n₂ β₂ S₂) : D A P κ S (m₁ + m₂) (n₁ + n₂) (fun τ => β₁ τ ++ β₂ τ) (S₁ ∪ S₂) := by
  refine ⟨by have := h₁.1; omega, fun v hv => ?_, fun τ => ⟨?_, ?_⟩, h₁.2.2.2.1.mono Finset.subset_union_left, fun S' hS' hU => ?_⟩
  · rw [multisetEvaluation_add, dbl_add, Pi.add_apply, Multiset.card_add, h₁.2.1 v hv, h₂.2.1 v hv]
  · rw [List.length_append, (h₁.2.2.1 τ).1, (h₂.2.2.1 τ).1]
  · rw [multisetParameterSum_add]
    have : pR (lsm m₁ P τ + lsm m₂ P τ) = pR (lsm m₁ P τ) + pR (lsm m₂ P τ) := by simp [pR]
    rw [this]
    exact bth_append_add (h₁.2.2.1 τ).2 (h₂.2.2.1 τ).2
  · obtain ⟨Φ₁, hΦ₁⟩ := h₁.2.2.2.2 S' (Finset.subset_union_left.trans hS') hU
    obtain ⟨Φ₂, hΦ₂⟩ := h₂.2.2.2.2 S' (Finset.subset_union_right.trans hS') hU
    have hne : S'.Nonempty := (h₁.2.2.2.1.mono Finset.subset_union_left).mono hS'
    obtain ⟨Θ, hΘ⟩ := hes k A n₁ n₂ S' _ _ β₁ β₂ Φ₁ Φ₂ (by have := h₁.1; omega) hAr hne hU hΦ₁ hΦ₂
    rw [multisetEvaluation_add, dbl_add]
    exact ⟨Θ, hΘ⟩

theorem eig {f : Form k} {S : Finset (Pl k)} {a : Sys k} (h : Par f S a) : Eigen f := by
  have : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
  exact this.mono fun v hv => ⟨a v, h v hv⟩

theorem d_one (hq : NumberFieldPlaces.St_q1) (hagB : CuspFormArchimedeanListsExist) (hagT : OddCharacterTwistStability) (hes : AutomorphicForSumOfParameters) {A : UniformInfinitePlaces k ℝ (k →+* ℂ)} (hAr : ∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ)
    {P : Form k → (k →+* ℂ) → Multiset (ℤ × ℂ)} (isl : ∀ f L τ, Eigen f → IsArchimedeanParameterList volume A f L → pR (P f τ) = (L τ : Multiset CharacterEntry).map Prod.snd) {T η κ} (hO : IsOddCharacterWithParameters T η κ)
    {S : Finset (Pl k)} (x : ℝ × Form k × Sys k) (hx : Par x.2.1 S x.2.2) : ∃ β S₁, D A P κ S {x} (x.2.1.n + x.2.1.n) β S₁ := by
  obtain ⟨y, e, b⟩ := x
  simp only at hx ⊢
  obtain ⟨L, hL, hΦ⟩ := hagB k A e S b y hAr hx
  have : Infinite (Pl k) := (hq k).2.1
  obtain ⟨v₀⟩ : Nonempty (Pl k) := inferInstance
  have hev : shiftedSatakeUnion ({(y, e, b)} : Multiset (ℝ × Form k × Sys k)) = fun u => (b u).map (· * ((q u ^ y : ℝ) : ℂ)) := by
    funext u; simp [shiftedSatakeUnion]
  refine ⟨fun τ => shiftExponents (L τ) (-y) ++ (shiftExponents (L τ) (-y)).map (· + (1, 0)), insert v₀ (S ∪ T), by have := e.pos; omega, fun v hv => ?_, fun τ => ⟨?_, ?_⟩,
    Finset.insert_nonempty _ _, fun S' hS' hU => ?_⟩
  · rw [hev]; simp [ArchimedeanConverse.dbl, (hx v hv).1]
  · simp [shiftExponents, hL.1 τ]
  · have h1 := bothParities_append_shift (shiftExponents (L τ) (-y))
    have h2 : ((shiftExponents (L τ) (-y) : List CharacterEntry) : Multiset CharacterEntry).map Prod.snd = pR (lsm {(y, e, b)} P τ) := by
      have h3 : lsm ({(y, e, b)} : Multiset (ℝ × Form k × Sys k)) P τ = shR (P e τ) y := by simp [lsm]
      have h4 : pR (shR (P e τ) y) = (pR (P e τ)).map (· + -(y : ℂ)) := by
        simp only [pR, shR, Multiset.map_map]
        refine Multiset.map_congr rfl fun z _ => ?_
        simp only [Function.comp]; ring
      rw [h3, h4, isl e L τ (eig hx) hL, Multiset.map_map]
      simp only [shiftExponents, ← Multiset.map_coe, Multiset.map_map]
      rfl
    rwa [h2] at h1
  · have hS : S ⊆ S' := (Finset.subset_union_left.trans (Finset.subset_insert _ _)).trans hS'
    have hT : T ⊆ S' := (Finset.subset_union_right.trans (Finset.subset_insert _ _)).trans hS'
    have hne : S'.Nonempty := ⟨v₀, hS' (Finset.mem_insert_self _ _)⟩
    obtain ⟨Φ₁, h₁⟩ := hΦ S' hS hne hU
    obtain ⟨Φ₂, h₂⟩ := hagT k A e.n T S' η κ _ _ Φ₁ hAr hO hT h₁
    obtain ⟨Θ, hΘ⟩ := hes k A e.n e.n S' _ _ _ _ Φ₁ Φ₂ (by have := e.pos; omega) hAr hne hU h₁ h₂
    rw [hev]
    exact ⟨Θ, hΘ⟩

theorem d_all (hq : NumberFieldPlaces.St_q1) (hagB : CuspFormArchimedeanListsExist) (hagT : OddCharacterTwistStability) (hes : AutomorphicForSumOfParameters) {A : UniformInfinitePlaces k ℝ (k →+* ℂ)} (hAr : ∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ)
    {P : Form k → (k →+* ℂ) → Multiset (ℤ × ℂ)} (isl : ∀ f L τ, Eigen f → IsArchimedeanParameterList volume A f L → pR (P f τ) = (L τ : Multiset CharacterEntry).map Prod.snd) {T η κ} (hO : IsOddCharacterWithParameters T η κ)
    {S : Finset (Pl k)} (mm : Multiset (ℝ × Form k × Sys k)) : MembersHaveParameters mm S → mm ≠ 0 → ∃ n β S₁, D A P κ S mm n β S₁ := by
  induction mm using Multiset.induction_on with
  | empty => intro _ h; exact absurd rfl h
  | cons x m ih =>
    intro hP _
    obtain ⟨β, S₁, h₁⟩ := d_one hq hagB hagT hes hAr isl hO x (hP x (Multiset.mem_cons_self _ _))
    by_cases hm : m = 0
    · subst hm; exact ⟨_, β, S₁, h₁⟩
    · obtain ⟨n, β', S₂, h₂⟩ := ih (fun z hz => hP z (Multiset.mem_cons_of_mem hz)) hm
      rw [← Multiset.singleton_add]
      exact ⟨_, _, _, d_add hes hAr h₁ h₂⟩

theorem main : NumberFieldPlaces.St_q1 → ConverseTheoremPreliminaries.ParameterListTensorRules → CuspFormArchimedeanListsExist → OddCharacterTwistStability → AutomorphicForSumOfParameters → AuxiliaryAutomorphicStatement := by
  intro hq _ hagB hagT hes k _ _ _ _ A P T η κ S mm N hAr isl hO hP hne hN
  obtain ⟨n, β, S₁, hD⟩ := d_all hq hagB hagT hes hAr isl hO mm hP hne
  have : Infinite (Pl k) := (hq k).2.1
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset S
  obtain rfl : n = N := by rw [← hD.2.1 v hv, hN v hv]
  exact ⟨β, S₁, hD.2.2.1, hD.2.2.2.2⟩

end GeneralLinearForms.Proofs₂.EisensteinSeriesInduction
