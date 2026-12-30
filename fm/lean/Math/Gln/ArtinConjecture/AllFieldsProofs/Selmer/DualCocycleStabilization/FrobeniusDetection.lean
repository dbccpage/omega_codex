import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualCocycleStabilization.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

variable {p : ℕ} [Fact p.Prime] {D : Setting p}

theorem frob_spec (v : D.K.Prime) : Place.IsFrob (D.K.G : Subgroup (𝔾 p)) v.place ↑(frob v) := by
  obtain ⟨φ, hφ⟩ := Place.exists_isFrob D.K.K v.place
  exact Classical.epsilon_spec (p := fun g : D.K.G => Place.IsFrob (D.K.G : Subgroup (𝔾 p)) v.place ↑g)
    ⟨⟨φ, hφ.mem⟩, hφ⟩

theorem lev_le_set {A : D.Cls} {S T : A.Level} (h : S ≤ T) {w : Place p} (hw : w ∈ S.1.set) : w ∈ T.1.set := by
  have h' : S.1 ≤ T.1 := h
  rw [Fld.Lev.mem_set] at hw ⊢
  exact h' hw

theorem detect {A : D.Cls} (S₀ T : A.Level) (hT : S₀ ≤ T) {α : Type} (c : D.K.G → α)
    (hconj : ∀ h g : D.K.G, c (h * g * h⁻¹) = c g)
    (hin : ∀ (a i : D.K.G) (w : Place p), w ∉ S₀.1.set → (i : 𝔾 p) ∈ w.I → c (a * i) = c a)
    {g : 𝔾 p} (hg : g ∈ D.Γ) (M : LimitField p) :
    ∃ (v : TamePrime D.K) (S : A.Level), T ≤ S ∧ v.1 ∈ S.1.primes ∧ v.1 ∉ S₀.1.primes ∧
      ∃ φ : D.K.G, g⁻¹ * (φ : 𝔾 p) ∈ M ∧ c φ = c (frob v.1) := by
  classical
  obtain ⟨w, hwA, hwX, -, φ, hφ, hgφ⟩ := A.dense g hg M (Place.char '' T.1.set) T.1.isLevel.finite
  have hwT : w ∉ T.1.set := fun h => hwX ⟨w, h, rfl⟩
  have hw0 : w ∉ S₀.1.set := fun h => hwT (lev_le_set hT h)
  let v₀ : D.K.Prime := Quotient.mk _ w
  obtain ⟨⟨h, hhK⟩, hh⟩ : ∃ h : D.K.G, h • w = v₀.place := by
    have := Quotient.mk_out (s := MulAction.orbitRel D.K.G (Place p)) w
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at this
    exact this
  have hh' : h • w = v₀.place := hh
  have hchar : v₀.place.char = w.char := by rw [← hh', Place.char_smul]
  have hnotT : v₀.place ∉ T.1.set := fun hv => hwX ⟨v₀.place, hv, hchar⟩
  have hwild : ¬ Wild v₀ := fun hv => hnotT (T.1.isLevel.pPlaces_subset hv)
  let S := T.add hwA
  refine ⟨⟨v₀, hwild⟩, S, T.le_add hwA, ?_, ?_, ?_⟩
  · rw [Fld.Lev.mem_primes, ← Fld.Lev.mem_set]
    show v₀.place ∈ T.1.set ∪ Place.prime (D.F : Subgroup (𝔾 p)) w
    exact Or.inr ⟨h, D.K_le_F hhK, hh'⟩
  · rw [Fld.Lev.mem_primes, ← Fld.Lev.mem_set]
    exact fun hv => hnotT (lev_le_set hT hv)
  have hψ := frob_spec (D := D) v₀
  set ψ : D.K.G := frob v₀
  have hψw : Place.IsFrob (D.K.G : Subgroup (𝔾 p)) w (h⁻¹ * ↑ψ * h⁻¹⁻¹) := by
    have := hψ.smul (g := h⁻¹) (inv_mem hhK)
    rwa [← hh', inv_smul_smul] at this
  have hsplit : Place.Split (⊤ : Subgroup (𝔾 p)) (D.K.G : Subgroup (𝔾 p)) w := by
    intro x hx
    exact Γ_le_K (A.split w hwA hx.1)
  have hφw : Place.IsFrob (D.K.G : Subgroup (𝔾 p)) w φ :=
    (hsplit.isFrob_iff le_top).2 (Place.isFrob_top.2 hφ)
  have hi := (hψw.isFrob_iff).1 hφw
  obtain ⟨hiI, hiK⟩ := hi
  let hK : D.K.G := ⟨h, hhK⟩
  let i : D.K.G := ⟨_, hiK⟩
  have hφK : φ = ↑(hK⁻¹ * ψ * hK⁻¹⁻¹ * i) := by
    simp only [hK, i, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  refine ⟨hK⁻¹ * ψ * hK⁻¹⁻¹ * i, ?_, ?_⟩
  · rw [← hφK]; exact hgφ
  · rw [hin _ i w hw0 hiI, hconj]

end ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain
