import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WittRigidity.FormalGroupCharacters
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WeilPairing.DivisibleDifferential
noncomputable section
open Matrix NumberField Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Katz
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n] [DecidableEq n]

theorem exists_char_witt (hX : X.mixed = ∅) (r : ℕ) (A : Finset k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : Chart X.ι (stdLat X.Φ Unit)) (G : _), c.IsFn G ∧ (∀ y ∈ A, WeilPairingLegendre.pt X y ∈ c.tube) ∧
      (∀ y ∈ WeilPairingLegendre.tor X r, G (WeilPairingLegendre.pt X y) = WeilPairingLegendre.etr y) ∧
      ∀ y, WeilPairingLegendre.pt X y ∈ c.tube → (∀ σ ∈ X.Φ, ‖X.ι (σ y)‖ ≤ 1) → ∃ w ∈ Witt p, ‖X.ι (G (WeilPairingLegendre.pt X y)) - w‖ ≤ ε := by
  let E : Submodule (𝓞 k) (Unit → k) := (WittRigidity.Off Unit X.conn).comap WittRigidity.cl
  let i : WeilPairingLegendre.tor X r →+ k := (WeilPairingLegendre.tor X r).subtype.toAddMonoidHom
  obtain ⟨χ, h⟩ := WittRigidity.extend_char (((WeilPairingLegendre.pt X).comp i).coprod ((emb X.Φ).comp E.subtype.toAddMonoidHom))
    (WeilPairingLegendre.etr.compAddMonoidHom (i.comp (.fst _ _))) (by
      rintro ⟨y, e⟩ z
      have z : emb X.Φ (fun _ => y.1) + emb X.Φ e.1 = 0 := z
      rw [← map_add, map_eq_zero_iff _ X.emb_injective, add_eq_zero_iff_eq_neg] at z
      exact WeilPairingLegendre.etr_eq_one_of_isIntegral (y := y.1) ((WeilPairingLegendre.mem_std X).1 (WittRigidity.emb_mem.2 (WittRigidity.off_eq_zero (S := X.conn)
        (show (fun _ => y.1) ∈ E from z ▸ neg_mem e.2) (WittRigidity.isConn_iff.1 y.2.1))) ()))
  obtain ⟨c, G, fn, mem, val, w⟩ := WittRigidity.char_witt hX (χ := χ) (by rintro _ _ ⟨y, rfl, rfl⟩ (e : y ∈ E); simpa using h (0, ⟨y, e⟩))
    (NeZero.ne (p ^ r)) (A.image (WeilPairingLegendre.pt X)) (Finset.forall_mem_image.2 fun y _ => X.isLevel_std.tors.ge ⟨_, rfl⟩) hε
  refine ⟨c, G, fn, Finset.forall_mem_image.1 mem, fun y hy => (val _ ?_).trans (by simpa [i] using h (⟨y, hy⟩, 0)),
    fun y t l => w _ t _ (WittRigidity.etale_of_le l) ⟨_, rfl, rfl⟩⟩
  rw [← map_nsmul, WeilPairingLegendre.pt_mem, nsmul_eq_mul, Nat.cast_pow]; exact hy.2

end ArtinSoluble.Z.K.Katz
