import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.YRes1
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {F' : Fld E}

theorem resDeg_step {b : Frame F} (h : F.IsStep F' b.ψ) (w : Place p) (hw : w.IsDeep F.G) :
    w.resDeg F'.G = b.deg (F.prime w) * w.resDeg F.G := by
  classical
  have hle : F'.G ≤ F.G := h.le
  have ψ1 : b.ψ 1 = 0 := by simpa using h.map_mul 1 1
  have ψinv : ∀ g : F.G, b.ψ g⁻¹ = -b.ψ g := fun g => by
    have := h.map_mul g g⁻¹
    rw [mul_inv_cancel, ψ1] at this
    linear_combination -this
  have ψpow : ∀ (g : F.G) (n : ℕ), b.ψ (g ^ n) = n * b.ψ g := fun g n => by
    induction n with
    | zero => simp [ψ1]
    | succ n ih => rw [pow_succ, h.map_mul, ih]; push_cast; ring
  have hconj : ∀ g ∈ F.G, ∀ x : 𝔾 p, g * x * g⁻¹ ∈ F'.G ↔ x ∈ F'.G := fun g hg x => by
    have e : ∀ y : F.G, b.ψ (⟨g, hg⟩ * y * ⟨g, hg⟩⁻¹) = b.ψ y := fun y => by
      rw [h.map_mul, h.map_mul, ψinv]; ring
    constructor
    · intro hx
      have hxF : x ∈ F.G := (Place.Aux.conj_iff hg x).1 (hle hx)
      exact (h.ker ⟨x, hxF⟩).2 ((e ⟨x, hxF⟩).symm.trans ((h.ker (⟨g, hg⟩ * ⟨x, hxF⟩ * ⟨g, hg⟩⁻¹)).1 hx))
    · intro hx
      exact (h.ker (⟨g, hg⟩ * ⟨x, hle hx⟩ * ⟨g, hg⟩⁻¹)).2 ((e _).trans ((h.ker ⟨x, hle hx⟩).1 hx))
  obtain ⟨v, hv⟩ : ∃ v, v = F.prime w := ⟨_, rfl⟩
  rw [← hv]
  have hg := F.mover_mem w
  have e := F.mover_smul w
  rw [← hv] at e
  have hd : Deep v := by
    show v.place.IsDeep F.G
    rw [← e]; exact hw.smul hg
  rw [← Place.Aux.resDeg_conj (hconj _ hg), ← Place.Aux.resDeg_conj (Place.Aux.conj_iff hg), e]
  have hτ := (isTau_tau hd.not_wild).1
  have hφ := isFrob_frob v
  by_cases hψ : b.ψ (tau v) = 0
  · have hu : v.place.Unram F.G F'.G := by
      refine hτ.I_le hd.1 ?_ ((h.ker _).2 hψ)
      exact F'.K.isClosed
    have hf : ∀ n : ℕ, (frob v : 𝔾 p) ^ n ∈ F'.G ↔ b.deg v ∣ n := fun n => by
      rw [← SubmonoidClass.coe_pow, h.ker, ψpow, mul_eq_zero, ZMod.natCast_eq_zero_iff]
      by_cases hf0 : b.ψ (frob v) = 0
      · simp [Frame.deg, hf0]
      · simp [Frame.deg, hψ, hf0]
    rw [mul_comm]
    exact Place.Aux.resDeg_eq hφ hle hu hf
  · have hdeg : b.deg v = 1 := by simp [Frame.deg, hψ]
    have hsup : v.place.D ⊓ F'.G ⊔ v.place.I = v.place.D ⊓ F.G ⊔ v.place.I := by
      refine le_antisymm (sup_le_sup_right (inf_le_inf_left _ hle) _) (sup_le (fun x hx => ?_) le_sup_right)
      obtain ⟨n, hn⟩ : ∃ n : ℕ, b.ψ ⟨x, hx.2⟩ + n * b.ψ (tau v) = 0 :=
        ⟨(-(b.ψ ⟨x, hx.2⟩) / b.ψ (tau v)).val, by rw [ZMod.natCast_val, ZMod.cast_id, div_mul_cancel₀ _ hψ]; ring⟩
      have hI : (tau v : 𝔾 p) ^ n ∈ v.place.I := pow_mem hτ.1.1 n
      have hy : x * (tau v : 𝔾 p) ^ n ∈ F'.G := (h.ker (⟨x, hx.2⟩ * tau v ^ n)).2 (by rw [h.map_mul, ψpow]; exact hn)
      have : x * (tau v : 𝔾 p) ^ n ∈ v.place.D ⊓ F'.G := ⟨mul_mem hx.1 (Place.I_le_D _ hI), hy⟩
      simpa using mul_mem (Subgroup.mem_sup_left (T := v.place.I) this)
        (Subgroup.mem_sup_right (S := v.place.D ⊓ F'.G) (inv_mem hI))
    rw [hdeg, one_mul, Place.resDeg, Place.resDeg, hsup]

end ArtinAllFieldsProofs.YRes1
