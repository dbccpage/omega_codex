import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Uniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

namespace GeneralLinearForms.Proofs₂.SortedParameterHeights
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem eig_par {k : Type} [Field k] [NumberField k] {f : Form k} (h : Eigen f) : ∃ (S : Finset (Pl k)) (a : Sys k), Par f S a := by
  have hfin : {v : Pl k | ¬ ∃ a, Sat v f.φ a}.Finite := h
  refine ⟨hfin.toFinset, fun v => if e : ∃ a, Sat v f.φ a then e.choose else 0, fun v hv => ?_⟩
  have e : ∃ a, Sat v f.φ a := by
    by_contra hn; exact hv (hfin.mem_toFinset.2 hn)
  simp only [dif_pos e]; exact e.choose_spec

theorem sorted_of_map_rA_rB_eq {L L' : List CharacterEntry} {Φ : Multiset CharacterEntry} (h : IsUnlinkedRearrangement L Φ) (e : (L : Multiset CharacterEntry).map (rA ℂ) = (L' : Multiset CharacterEntry).map (rA ℂ) ∧ (L : Multiset CharacterEntry).map (rB ℂ) = (L' : Multiset CharacterEntry).map (rB ℂ)) : IsUnlinkedRearrangement L' Φ :=
  ⟨h.1.trans e.1, h.2.1.trans e.2, h.2.2⟩

theorem main : ArchimedeanModels.PrincipalSeriesModelExists → St_cs → ArchimedeanWhittaker.St_sort → ArchimedeanWhittaker.UnlinkedRearrangementUnique → ArchimedeanExponentsDependOnClass → St_cls → BasicComplexParametersExist := by
  intro hmod hcs hsort hunl hisU hcls k _ _ _ _ ι _ A μ hμ
  have exS : ∀ f : Form k, Eigen f → ∃ (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)), IsClosedInvariantFormSpace f M 𝒰 ∧ 𝒰 ≠ ⊥ := by
    intro f hf
    obtain ⟨S, a, hp⟩ := eig_par hf
    obtain ⟨M, 𝒰, _, h1, h2, _⟩ := hcs k f S a hp
    exact ⟨M, 𝒰, h1, h2⟩
  have ex0 : ∀ f : Form k, Eigen f → ∃ L, IsArchimedeanParameterList μ A f L := by
    intro f hf
    obtain ⟨M, 𝒰, h1, h2⟩ := exS f hf
    obtain ⟨L, hL, _⟩ := hmod k ℂ μ ι A 1 f M 𝒰 hμ (Or.inl rfl) h1 h2
    exact ⟨L, hL⟩
  let Φ : Form k → ι → Multiset CharacterEntry := fun f w => if h : Eigen f then (hsort μ 1 hμ one_ne_zero ((ex0 f h).choose w)).choose else 0
  have hΦ : ∀ f (h : Eigen f) w, IsUnlinkedRearrangement ((ex0 f h).choose w) (Φ f w) := by
    intro f h w
    simp only [Φ, dif_pos h]
    exact (hsort μ 1 hμ one_ne_zero ((ex0 f h).choose w)).choose_spec.1
  have sameR : ∀ f : Form k, Eigen f → Same f f := fun f hf => Filter.Eventually.mono hf fun v h => ⟨h.choose, h.choose_spec, h.choose_spec⟩
  have chr : ∀ f L, Eigen f → IsArchimedeanParameterList μ A f L → ∀ w, IsUnlinkedRearrangement (L w) (Φ f w) := by
    intro f L hf hL w
    exact sorted_of_map_rA_rB_eq (hΦ f hf w) (hisU k ℂ μ ι A f f _ L hμ hf (sameR f hf) (ex0 f hf).choose_spec hL w)
  have mdl : ∀ (f : Form k) (L : ι → List CharacterEntry), Eigen f → (∀ w, (L w : Multiset CharacterEntry) = Φ f w) → ∀ (c : ℤ) M (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)), c = 1 ∨ c = -1 → IsClosedInvariantFormSpace f M 𝒰 → 𝒰 ≠ ⊥ → HasPrincipalSeriesWhittakerModel μ A c L 𝒰 := by
    intro f L hf hL c M 𝒰 hc hCS hne
    have hc0 : (c : ℂ) ≠ 0 := by rcases hc with rfl | rfl <;> simp
    obtain ⟨LU, hIs, κ, hκ, hm⟩ := hmod k ℂ μ ι A c f M 𝒰 hμ hc hCS hne
    have hsub : ∀ w, Sub μ f.n (c : ℂ) (L w) (LU w) := by
      intro w
      obtain ⟨Φ', h1, h2⟩ := hsort μ (c : ℂ) hμ hc0 (LU w)
      have e : Φ' = Φ f w := hunl _ _ _ h1 (chr f LU hf hIs w)
      have := h2 (L w) (by rw [hL w, e])
      rwa [hIs.1 w] at this
    refine ⟨κ, hκ, fun F hF => ?_⟩
    choose F' hF' hW using fun w => hsub w (F w) (hF w)
    obtain ⟨v, h1, h2, h3, h4⟩ := hm F' hF'
    refine ⟨v, h1, h2, h3, fun y x hy => ?_⟩
    rw [h4 y x hy]; congr 1
    exact Finset.prod_congr rfl fun w _ => by rw [hW w]
  refine ⟨Φ, ?_, ?_, chr, fun f L hf hL => ⟨?_, mdl f L hf hL⟩⟩
  · intro f g h
    have hf : Eigen f := h.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩
    have hg : Eigen g := h.mono fun v ⟨a, _, ha⟩ => ⟨a, ha⟩
    funext w
    exact hunl _ _ _ (sorted_of_map_rA_rB_eq (hΦ f hf w) (hisU k ℂ μ ι A f g _ _ hμ hf h (ex0 f hf).choose_spec (ex0 g hg).choose_spec w)) (hΦ g hg w)
  · intro f hf
    funext w; simp only [Φ, dif_neg hf]; rfl
  · have h0 := (ex0 f hf).choose_spec
    have hs := hΦ f hf
    have len : ∀ i, (L i).length = f.n := by
      intro i
      have := congrArg Multiset.card (hs i).1
      rw [Multiset.card_map, Multiset.card_map, ← hL i] at this
      rw [← h0.1 i]; exact this
    obtain ⟨M, 𝒰, h1, h2⟩ := exS f hf
    refine ⟨len, fun v hv i => ⟨hcls k ℂ μ ι A 1 f M 𝒰 L hμ (Or.inl rfl) h1 (mdl f L hf hL 1 M 𝒰 (Or.inl rfl) h1 h2) len v hv i, fun hsm => ?_⟩⟩
    have := (h0.2 v hv i).2 hsm
    rw [hL i, (hs i).1, (hs i).2.1]; exact this

end GeneralLinearForms.Proofs₂.SortedParameterHeights
