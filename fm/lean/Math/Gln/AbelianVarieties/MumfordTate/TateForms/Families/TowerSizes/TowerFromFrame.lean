import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerSizes.SizeBound

noncomputable section
namespace MumfordTateTateForms.LG
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

def Tow.Frame.mono {𝔉 : Families} {N t s t' s' : ℕ} {X : Tow Φ K N} (b : X.Frame t s) (h : Std Φ K l) (ht : t ≤ t') (hs : s ≤ s') : X.Frame t' s' :=
  ⟨b.b, b.h, b.co, ⟨fun a => (b.nice.1 a).mono h ht hs, b.nice.2.mono h ht hs⟩, b.mem, b.sum,
    fun s₀ f a e => (X.isSz h).mono (b.sz s₀ f a e) (by omega)⟩
theorem Tow.Frame.Tame.mono {𝔉 : Families} {N t s t' s' : ℕ} {X : Tow Φ K N} {b : X.Frame t s} {F : Type} [NormedField F] {φ : X.S →+* F}
    (e : b.Tame X φ) (h : Std Φ K l) (ht : t ≤ t') (hs : s ≤ s') : (b.mono h ht hs).Tame X φ :=
  have k : (2 : ℝ) ^ s ≤ 2 ^ s' := pow_le_pow_right₀ one_le_two hs
  ⟨fun σ => ⟨(e.1 σ).1.trans k, (e.1 σ).2⟩, e.2.imp fun _ x => ⟨x.1, fun a σ => (x.2 a σ).trans k⟩⟩

theorem torsionTower_of_generic_of_frame (hG : GenericTorsionTowerProperty) (hF : TorsionTowerFrameStatement) : TowerBasePointsProperty := by
  intro K₀ n g l _ Φ K hf le fin z p p' _ _ A B B' hB hB'
  have h : Std Φ K l := ⟨hf, le, fin⟩
  obtain ⟨C, hC⟩ := torsionTowerSize_holds K₀ n g l Φ K hf le fin z
  obtain ⟨C', hC'⟩ := hF K₀ n g l Φ K hf le fin z p p' A B B' hB hB'
  refine ⟨C + C', fun ν hν => ?_⟩
  obtain ⟨X, hX⟩ := hG K₀ n g l Φ K hf le fin z ν
  obtain ⟨b, c, t₁, t₂, t₃⟩ := hC' ν hν X hX
  have e₁ : C' * ν ≤ (C + C') * ν := by gcongr; omega
  have e₂ : C' * ν ^ 2 ≤ (C + C') * ν ^ 2 := by gcongr; omega
  exact ⟨X, b.mono h e₁ e₂, c.trans (Nat.pow_le_pow_right hf.b_dvd.1.pos e₁),
    fun m i α => (hC ν hν X m i α).mono h (by gcongr; omega) (by gcongr; omega),
    fun φ e => (t₁ φ e).mono h _ _, fun φ e => (t₂ φ e).mono h _ _, fun φ e => (t₃ φ e).mono h _ _⟩

end MumfordTateTateForms.LG
