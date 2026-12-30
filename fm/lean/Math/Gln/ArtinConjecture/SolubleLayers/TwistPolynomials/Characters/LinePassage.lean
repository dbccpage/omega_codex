import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Characters.Basic
noncomputable section
namespace ArtinSoluble.G
open R Char
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' : LimitField p} {ι σ : Type} {χ χ' η : C.UnitValuedFunctions}
  {w : ι → Place p} {c : ι → ι} {v : Place p} {F : Set (Place p)}

theorem Ctx.mark_isDeep (hL : L ≤ D.K) (h : Line D v) (u : v.I ≤ L) : (C.mark L v).IsDeep L :=
  have d := C.isDeep h
  { moving := d.moving, deep := d.deep.mono hL, isFrob := d.isFrob.pow hL fun _ e => u e.1
    isTau := ⟨⟨d.isTau.1.1, u d.isTau.1.1⟩, fun s e => d.isTau.2 s ⟨e.1, hL e.2⟩⟩ }

namespace Char
variable {g : 𝔾 p}

theorem deg_dvd (hL : L ≤ D.K) (h : Line D v) (u : v.I ≤ L) (n : ℕ) : deg D.K L v ∣ n ↔ C.φ v ^ n ∈ L :=
  ((C.isDeep h).isFrob.pow_mem_iff hL (fun _ e => u e.1) n).symm

omit hp in
theorem conj_iff (hg : g ∈ L) (x : 𝔾 p) : g * x * g⁻¹ ∈ L ↔ x ∈ L := by
  rw [mul_mem_cancel_right (inv_mem hg), mul_mem_cancel_left hg]

omit hp in
theorem I_smul_le (n : ∀ x, g * x * g⁻¹ ∈ L ↔ x ∈ L) (u : v.I ≤ L) : (g • v).I ≤ L := fun x hx => by
  simpa [mul_assoc] using (n _).2 (u (Place.mem_I_smul.1 hx))

theorem mark_φ_smul (hL : L ≤ D.K) (h : Line D v) (h' : Line D (g • v)) (u : v.I ≤ L) (hg : g ∈ D.Kc)
    (n : ∀ x, g * x * g⁻¹ ∈ L ↔ x ∈ L) : deg D.K L (g • v) = deg D.K L v ∧ (C.mark L (g • v)).φ = g * (C.mark L v).φ * g⁻¹ := by
  have : deg D.K L (g • v) = deg D.K L v := Nat.dvd_right_iff_eq.1 fun k => by
    rw [deg_dvd (C := C) hL h u, deg_dvd (C := C) hL h' (I_smul_le n u), C.φ_smul h g hg, conj_pow, n]
  simp [Ctx.mark, this, C.φ_smul h g hg]

end Char

namespace Ctx

theorem Through.mono (h : C.Through L χ v) (hL : L ≤ D.K) (hχ : C.IsChar' L χ) (le : L' ≤ L) (u : v.I ≤ L') : C.Through L' χ v := by
  obtain ⟨k, e⟩ : deg D.K L v ∣ deg D.K L' v := Subgroup.relIndex_dvd_of_le_left _ le
  refine ⟨h.line, u, fun g a b => h.unr g a (le b), ?_⟩
  have := congrArg (· ^ k) h.eq
  simp only [mul_pow, one_pow, ← pow' hχ (mark_isDeep (C := C) hL h.line h.unram).isFrob.1] at this
  simpa only [mark, e, pow_mul] using this

theorem Through.mul_iff (h : C.Through L χ v) (hL : L ≤ D.K) (hη : C.IsChar' L η) : C.Through L (χ * η) v ↔ ∀ g ∈ v.D, g ∈ L → η g = 1 := by
  have f := (mark_isDeep (C := C) hL h.line h.unram).isFrob
  refine ⟨fun t g a b => ?_, fun e => ⟨h.line, h.unram, fun g a b => by simp [h.unr g a b, e g (v.I_le_D a) b],
    by rw [Pi.mul_apply, e _ f.mem_D f.1, mul_one, h.eq]⟩⟩
  obtain ⟨x, hx, rfl⟩ := f.D_le (H := (hom (mul' hη)).ker.map (Subgroup.subtype _)) (L.isClosed.isClosedMap_subtype_val _ (isClosed' hη))
    (fun x hx => ⟨⟨x, hx.2⟩, (by simpa [h.unr x hx.1 hx.2] using t.unr x hx.1 hx.2 : η x = 1), rfl⟩)
    ⟨⟨_, f.1⟩, (by simpa [← mul_assoc, h.eq] using t.eq : η (C.mark L v).φ = 1), rfl⟩ ⟨a, b⟩
  exact hx

end Ctx
end ArtinSoluble.G
