import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Spanning
import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Derivation
import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Generic
import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Subring

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Image

open First

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

local notation "Λ" => Iwasawa p (Layer (Extension.kernel Φ))
local notation "𝔞" => Iwasawa.augmentationIdeal p (Layer (Extension.kernel Φ))

variable (M : Model Φ)

def adjointCharacter (c : torelli Φ) : Λ := M.complex.trace (M.magnus c) * M.complex.trace (M.magnus c⁻¹) - 1

variable (h : Setting ρ Φ) (L : Type) [Field L] [Algebra (Reduced p (Layer Φ.kernel)) L]
  [IsFractionRing (Reduced p (Layer Φ.kernel)) L]
include h

theorem natCast_ne_zero_of_le_rank {n : ℕ} (h₀ : 0 < n) (hn : n ≤ M.complex.rank) : (n : L) ≠ 0 := by
  have : CharP L p := IsFractionRing.charP_of_isFractionRing (Reduced p (Layer Φ.kernel)) p
  have := M.rank_eq
  have := h.prime
  rw [Ne, CharP.cast_eq_zero_iff L p]
  exact Nat.not_dvd_of_pos_of_lt h₀ (by omega)

theorem card_fibre_ne_zero : (Fintype.card (Fin (M.complex.rank - 2)) : L) ≠ 0 := by
  have := M.complex.four_le
  rw [Fintype.card_fin]
  exact natCast_ne_zero_of_le_rank M h L (by omega) (by omega)

variable {M L} (B : M.Pairing ρ) {C : Subgroup Φ.group} [C.Normal] (hC : (C : Set Φ.group) ∈ large p Φ.group)
  (hle : C ≤ derived (torelli Φ) 1)
include B hC hle

theorem derivation_eq_zero_of_adjointCharacter {D : L →+ L} (hD : ∀ a b, D (a * b) = a * D b + b * D a)
    (h0 : ∀ c : torelli Φ, c.1 ∈ C → D (genericPoint p _ L (adjointCharacter M c)) = 0) : D = 0 := by
  have : CharP L p := IsFractionRing.charP_of_isFractionRing (Reduced p (Layer Φ.kernel)) p
  obtain ⟨F⟩ := M.nonempty_genericFibre L
  have hT := hle.trans (derived_le (isClosed_torelli Φ) 1)
  let D' : Derivation ℤ L L := .mk' D.toIntLinearMap hD
  have h1 : D 1 = 0 := D'.map_one_eq_zero
  have hpow (a : L) : D (a ^ p) = 0 := (D'.leibniz_pow a p).trans (by simp)
  have htr (c : C) : D (F.matrix (M.magnus (Subgroup.inclusion hT c))).trace = 0 :=
    derivation_trace_eq_zero (card_fibre_ne_zero M h L)
      (span_adjoint_generic h B hC hT (fun _ => genericPoint_eq_zero.1) F) hD
      (fun c => by simpa [adjointCharacter, F.trace_matrix, h1] using h0 (Subgroup.inclusion hT c) c.2) (e := c)
      ((F.det_matrix _).trans (by rw [MonoidHom.comp_apply, det_magnus (hle c.2), map_one]))
  have hall : ⊤ ≤ (D.comp (Matrix.traceAddMonoidHom (Fin (M.complex.rank - 2)) L)).ker := by
    rw [← M.closure_pow_smul_matrix_eq_top h hC F 1, AddSubgroup.closure_le]
    rintro _ ⟨a, _, ⟨f, ⟨c, hc, hf⟩, rfl⟩, rfl⟩
    obtain rfl : f = M.magnus (Subgroup.inclusion hT ⟨c, hc⟩) := LinearMap.ext hf
    simp [hD, hpow, htr]
  have i : Fin (M.complex.rank - 2) := ⟨0, by have := M.complex.four_le; omega⟩
  ext a
  simpa using hall (AddSubgroup.mem_top (Matrix.single i i a))

theorem exists_mem_traceRing : ∃ s : Λ, ¬(p : Λ) ∣ s ∧ ∀ (a : Λ) (n : ℕ),
    ∃ c ∈ Subring.closure (adjointCharacter M '' {c | c.1 ∈ C}),
      s * a + Iwasawa.map p (ContinuousMonoidHom.inv _) (s * a) - c ∈ Ideal.span {(p : Λ)} ⊔ 𝔞 ^ n := by
  refine exists_add_inv_mem_closure (layerEquiv h.liesOver) (FractionRing (Reduced p (Layer Φ.kernel)))
    ?_ (fun m hm => ?_) fun D hD h0 =>
      derivation_eq_zero_of_adjointCharacter h B hC hle hD fun c hc => h0 _ ⟨c, hc, rfl⟩
  · rintro A hA _ ⟨c, hc, rfl⟩
    obtain ⟨e, rfl⟩ := Φ.proj_surjective.exists.1 (ρ.full A hA)
    refine ⟨MulAut.conjNormal e c, ‹C.Normal›.conj_mem _ hc e, ?_⟩
    simp only [adjointCharacter, ← layerAction_eq_matrixHom, map_sub, map_mul, map_one, ← trace_conj_eq,
      M.conj_magnus, map_inv]
  · exact eq_one_or_eq_neg_one h B hC fun c hc => by simpa [adjointCharacter] using hm _ ⟨c, hc, rfl⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Image
