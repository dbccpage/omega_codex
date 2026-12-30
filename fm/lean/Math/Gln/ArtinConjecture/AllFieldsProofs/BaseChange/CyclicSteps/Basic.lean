import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.TowerDefs
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclicStepsUnramified
open ArtinSoluble ArtinAllFields ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E}

theorem conj_fix {ψ : F.G → ZMod p} (hψ : ∀ g h, ψ (g * h) = ψ g + ψ h) (m g : F.G) :
    ψ (m * g * m⁻¹) = ψ g := by
  have h1 : ψ 1 = 0 := by simpa using hψ 1 1
  have h2 : ψ m + ψ m⁻¹ = 0 := by rw [← hψ, mul_inv_cancel, h1]
  rw [hψ, hψ]; linear_combination h2

theorem σ_conj (m g : F.G) : F.σ (m * g * m⁻¹) = F.σ g := by
  have : F.ε (m * g * m⁻¹) = F.ε g := by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  simp only [Fld.σ, Fld.dε, this]

theorem exists_step_of {T : F.Lev} {ψ : F.G → ZMod p} (hψ : ψ ∈ T.homs (ZMod p)) (h0 : ψ ≠ 0)
    (ram : ∀ w ∈ T, w ∈ pPlaces p ∨ w.IsDeep F.G ∨ ∀ g : F.G, ↑g ∈ w.I → ψ g = 0)
    (h : ∀ v : F.Prime, Wild v → ∃ η : 𝔾 p → ZMod p,
      (∀ g ∈ v.place.D ⊓ F.G, IsOfFinOrder (cl (v.place.D ⊓ F.G) Set.univ g) → η g = 0) ∧
      (∃ g : F.G, ↑g ∈ v.place.D ∧ F.σ g ≠ 0 ∧ η g = 0) ∧ ∀ g ∈ Dec v, ψ g = η g) :
    ∃ F', F.IsStep F' ψ := by
  obtain ⟨mul, cont, un⟩ := T.mem_homs_zmod.1 hψ
  have one : ψ 1 = 0 := by simpa using mul 1 1
  let Z : Subgroup F.G :=
    { carrier := {g | ψ g = 0}
      one_mem' := one
      mul_mem' := fun {a b} (ha : ψ a = 0) (hb : ψ b = 0) => show ψ (a * b) = 0 by rw [mul, ha, hb, add_zero]
      inv_mem' := fun {a} (ha : ψ a = 0) => show ψ a⁻¹ = 0 by simpa [ha, one] using (mul a a⁻¹).symm }
  have hZ : IsOpen (Z : Set F.G) := (isOpen_discrete {(0 : ZMod p)}).preimage cont
  let L : LimitField p := ⟨Z.map F.G.subtype, by
    have := F.K.isOpen.isOpenMap_subtype_val _ hZ
    exact this⟩
  have hL : L ≤ F.K := fun x hx => by
    obtain ⟨y, -, rfl⟩ := hx; exact y.2
  have ker : ∀ g : F.G, (g : 𝔾 p) ∈ (F.extend L hL).G ↔ ψ g = 0 := fun g =>
    ⟨fun ⟨y, hy, e⟩ => (Subtype.ext e : y = g) ▸ hy, fun hg => ⟨g, hg, rfl⟩⟩
  refine ⟨F.extend L hL, ⟨hL, mul, h0, ker, fun w => ?_, fun w hw g hg ht => ?_, fun w hw => ?_⟩⟩
  · have key : (∀ g : F.G, ↑g ∈ w.I → ψ g = 0) → w.Unram F.G (F.extend L hL).G :=
      fun k x hx => (ker ⟨x, hx.2⟩).2 (k ⟨x, hx.2⟩ hx.1)
    by_cases hw : w ∈ T
    · exact (ram w hw).imp_right (Or.imp_right key)
    · exact .inr (.inr (key (un w hw)))
  · obtain ⟨η, tor, -, e⟩ := h (F.prime w) (by show (F.prime w).place ∈ pPlaces p; rw [← F.mover_smul]; simpa using hw)
    let m : F.G := ⟨F.mover w, F.mover_mem w⟩
    have hD : F.mover w * g * (F.mover w)⁻¹ ∈ (F.prime w).place.D := by
      rw [← F.mover_smul, Place.conj_mem_D_smul]; exact hg
    rw [← conj_fix mul m g]
    refine (e (m * g * m⁻¹) hD).trans (tor _ ⟨hD, (m * g * m⁻¹).2⟩ ?_)
    have cj : ∀ x ∈ w.D ⊓ F.G, F.mover w * x * (F.mover w)⁻¹ ∈ (F.prime w).place.D ⊓ F.G := fun x hx =>
      Subgroup.mem_inf.2 ⟨by rw [← F.mover_smul, Place.conj_mem_D_smul]; exact hx.1, F.G.mul_mem (F.G.mul_mem (F.mover_mem w) hx.2) (F.G.inv_mem (F.mover_mem w))⟩
    have ec : cl ((F.prime w).place.D ⊓ F.G) Set.univ ((m * g * m⁻¹ : F.G) : 𝔾 p) =
        Cl.conj (S := Set.univ) (T := Set.univ) (F.mover w) cj (fun _ _ => trivial) (cl (w.D ⊓ F.G) Set.univ (g : 𝔾 p)) :=
      (Cl.conj_cl (S := Set.univ) (T := Set.univ) cj (fun _ _ => trivial) (⟨hg, g.2⟩ : (g : 𝔾 p) ∈ w.D ⊓ F.G)).symm
    rw [ec]
    exact MonoidHom.isOfFinOrder _ ht
  · obtain ⟨η, -, ⟨x, hx, hσ, he⟩, e⟩ := h (F.prime w) (by show (F.prime w).place ∈ pPlaces p; rw [← F.mover_smul]; simpa using hw)
    let m : F.G := ⟨F.mover w, F.mover_mem w⟩
    refine ⟨m⁻¹ * x * m, ?_, ?_, ?_⟩
    · rw [← Place.conj_mem_D_smul (g := F.mover w), F.mover_smul]
      simpa [m, mul_assoc] using hx
    · rwa [← σ_conj m, show m * (m⁻¹ * x * m) * m⁻¹ = x by group]
    · rw [← conj_fix mul m, show m * (m⁻¹ * x * m) * m⁻¹ = x by group, e x hx, he]

theorem lift_of_ram {S : F.Lev} {ψ : F.G → ZMod p} (h : F.IsStep F' ψ) {w : Place p} (hw : w ∉ S)
    (hr : ¬ w.Unram F.G F'.G) {g : 𝔾 p} (hg : g ∈ F.G) : ∃ g' ∈ F'.G, g⁻¹ * g' ∈ ArtinAllFields.EisensteinLadder.pKer S := by
  obtain ⟨x, hx, hx'⟩ := SetLike.not_le_iff_exists.1 hr
  have hp : x ∈ ArtinAllFields.EisensteinLadder.pKer S := by
    rw [ArtinAllFields.EisensteinLadder.pKer, Subgroup.mem_sInf]
    exact fun U hU => hU.2 w hw hx
  let y : F.G := ⟨x, hx.2⟩
  have hy : ψ y ≠ 0 := fun e => hx' ((h.ker y).2 e)
  have pw : ∀ k : ℕ, ψ (y ^ k) = k * ψ y := fun k => by
    induction k with
    | zero => simpa using h.map_mul 1 1
    | succ k ih => rw [pow_succ, h.map_mul, ih]; push_cast; ring
  let k : ℕ := (-(ψ ⟨g, hg⟩) * (ψ y)⁻¹).val
  refine ⟨g * x ^ k, (h.ker (⟨g, hg⟩ * y ^ k)).2 ?_, by rw [inv_mul_cancel_left]; exact pow_mem hp k⟩
  rw [h.map_mul, pw, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hy, mul_one, add_neg_cancel]

end ArtinAllFieldsProofs.CyclicStepsUnramified
