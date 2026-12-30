import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TowerExistence.Smoothness

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TowerMarkedPrimes
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.Fld ArtinAllFields.Fld.Lev ArtinAllFields.BaseChange₃

variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T U : F.Lev}

theorem lines_up {ψ φ₀ : F.G → ℤ_[p]} (le : T ≤ U) (hl : Lines T ψ φ₀) (h : ∀ w ∈ U, w ∉ T → ¬ Van (bar ψ) w) : Lines U ψ φ₀ :=
  hl.mono le fun w hw hn v => absurd v (h w hw hn)

theorem main_towers (hS : S.Full) {ψ₀ : F.G → ZMod p} (h : F.IsStep F' ψ₀) (hψ : ψ₀ ∈ S.homs (ZMod p))
    (hsh : ∀ w ∈ S, Van ψ₀ w ∨ w ∈ pPlaces p ∨ w.IsDeep F.G) {𝓛 𝓝 : Set (Ideal S.Λ)} (hf : 𝓝.Finite) (h𝓝 : ∀ 𝔭 ∈ 𝓝, IsPlain S 𝔭)
    (sub : 𝓛 ⊆ 𝓝) (h𝓛 : ∀ 𝔭 ∈ 𝓛, S.IsLink 𝔭 ∧ S.zetaDifferential ψ₀ ∉ 𝔭) :
    ∃ (T : F.Lev) (le : S.DeepLE T) (ψ ξ : _), (∀ 𝔭 ∈ 𝓝, Spares S T 𝔭) ∧ bar ψ = ψ₀ ∧ IsTowers T ψ ξ ∧
      ∀ 𝔭 ∈ 𝓛, IsTowerLink T ψ ξ (𝔭.comap (down le.le)) := by
  have hA := allowed_mem hf h𝓝
  obtain ⟨T₁, d₁, n₁, ψ, φ₀, rfl, l₁, g, w₀, hw₀, hgD, hgψ, hgφ, hgε, hgN⟩ := phase1 hS h hψ hf h𝓝
  have sh₁ : ∀ w ∈ T₁, Van ψ w ∨ w ∈ pPlaces p ∨ w.IsDeep F.G := fun w hw => by
    by_cases hn : w ∈ S
    · exact (hsh w hn).imp_left fun v => (l₁.split w hw v).1
    · exact .inr (.inr (d₁.deep w hw hn))
  obtain ⟨T₂, d₂, n₂, ξ₂, tw₂⟩ := phase2 T₁ l₁ sh₁ h.witness hA
  have l₂ := lines_up d₂.le l₁ fun w hw hn => (n₂ w hw hn).2
  have le₂ : S ≤ T₂ := d₁.le.trans d₂.le
  have ok₂ : ∀ w ∈ T₂, w ∉ S → w ∈ Allowed S 𝓝 := fun w hw hn => by
    by_cases h' : w ∈ T₁
    exacts [n₁ w h' hn, (n₂ w hw h').1]
  have trans : ∀ (T : F.Lev) (le : S ≤ T), ψ ∈ T.homs ℤ_[p] → ∀ 𝔭 ∈ 𝓛, Spares S T 𝔭 →
      T.IsLink (𝔭.comap (down le)) ∧ T.zetaMul ψ ∉ 𝔭.comap (down le) := fun T le hψT 𝔭 h𝔭 hs => by
    have L := isLink_up (h𝓛 𝔭 h𝔭).1 le hs
    refine ⟨L, fun m => (h𝓛 𝔭 h𝔭).2 ?_⟩
    exact (dzeta_mem_down (h𝓛 𝔭 h𝔭).1.toIsZero le hs hψ).1 ((dzeta_bar_mem L.p_mem hψT).2 m)
  have sp₂ : ∀ 𝔭 ∈ 𝓝, Spares S T₂ 𝔭 := fun 𝔭 h𝔭 w hw hn => (ok₂ w hw hn).2 𝔭 h𝔭
  obtain ⟨T₃, d₃, n₃, ξ, tw₃, det₃⟩ := phase3 (full_mono (full_mono hS d₁) d₂) l₂ tw₂
    (𝔏 := (fun 𝔭 => Ideal.comap (down le₂) 𝔭) '' 𝓛) ((hf.subset sub).image _)
    (by rintro _ ⟨𝔭, h𝔭, rfl⟩; exact trans T₂ le₂ tw₂.hom 𝔭 h𝔭 (sp₂ 𝔭 (sub h𝔭))) hA (fun w hw => hw.1.1)
  have l₃ := lines_up d₃.le l₂ fun w hw hn => (n₃ w hw hn).2
  have le₃ : S ≤ T₃ := le₂.trans d₃.le
  have ok₃ : ∀ w ∈ T₃, w ∉ S → w ∈ Allowed S 𝓝 := fun w hw hn => by
    by_cases h' : w ∈ T₂
    exacts [ok₂ w h' hn, (n₃ w hw h').1]
  have hgood : F.ε g = 1 ∧ ψ g = 0 ∧ ξ g = 0 ∧ bar φ₀ g ≠ 0 ∧ ∀ 𝔭 ∈ 𝓝, of ℤ_[p] (S.toCl g) - 1 ∉ 𝔭 :=
    ⟨hgε, hgψ g hgD, tw₃.split w₀ (d₃.le (d₂.le hw₀)) hgψ g hgD, hgφ, hgN⟩
  obtain ⟨T₄, le₄, n₄, tw₄, l₄⟩ := phase4 le₃ tw₃ l₃ hf h𝓝 hgood
  have ok₄ : ∀ w ∈ T₄, w ∉ S → w.IsDeep F.G ∧ ∀ 𝔭 ∈ 𝓝, ¬ S.Collides 𝔭 w := fun w hw hn => by
    by_cases h' : w ∈ T₃
    exacts [⟨(ok₃ w h' hn).1.1, (ok₃ w h' hn).2⟩, ⟨(n₄ w hw h').deep, (n₄ w hw h').free⟩]
  have le₄' : S ≤ T₄ := le₃.trans le₄
  obtain ⟨T, le₅, n₅, tw₅, smooth⟩ := phase5 le₄' (full_mono hS ⟨le₄', fun w hw hn => (ok₄ w hw hn).1⟩) tw₄ l₄ hgood (hf.subset sub) sub
    fun 𝔭 h𝔭 => (trans T₄ le₄' tw₄.hom 𝔭 h𝔭 fun w hw hn => (ok₄ w hw hn).2 𝔭 (sub h𝔭)).1
  have ok₅ : ∀ w ∈ T, w ∉ S → w.IsDeep F.G ∧ ∀ 𝔭 ∈ 𝓝, ¬ S.Collides 𝔭 w := fun w hw hn => by
    by_cases h' : w ∈ T₄
    exacts [ok₄ w h' hn, ⟨(n₅ w hw h').deep, (n₅ w hw h').free⟩]
  have d : S.DeepLE T := ⟨le₄'.trans le₅, fun w hw hn => (ok₅ w hw hn).1⟩
  refine ⟨T, d, ψ, ξ, fun 𝔭 h𝔭 w hw hn => (ok₅ w hw hn).2 𝔭 h𝔭, rfl, tw₅, fun 𝔭 h𝔭 => ?_⟩
  have hs : Spares S T 𝔭 := fun w hw hn => (ok₅ w hw hn).2 𝔭 (sub h𝔭)
  obtain ⟨L, tv⟩ := trans T d.le tw₅.hom 𝔭 h𝔭 hs
  have le₂₅ : T₂ ≤ T := d₃.le.trans (le₄.trans le₅)
  have dt := det₃ _ ⟨𝔭, h𝔭, rfl⟩ T le₂₅ (le₄.trans le₅) fun w hw hn c => hs w hw (fun m => hn (le₂ m)) ((collides_down le₂).1 c)
  rw [Ideal.comap_comap, down_down] at dt
  exact ⟨L, tv, dt, smooth 𝔭 h𝔭⟩

end ArtinAllFieldsProofs.TowerMarkedPrimes
