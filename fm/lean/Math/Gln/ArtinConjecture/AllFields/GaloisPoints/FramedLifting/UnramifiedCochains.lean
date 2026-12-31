import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.LocallyConstantCochains
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.WilesFormula
noncomputable section
namespace ArtinAllFields.Gal.Framed
open ArtinSoluble DiscreteCohomology Dual R.ModelComparison₂
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {w : F.Prime} {R M : Type} [Ring R]
  [AddCommGroup M] [Module R M] {ρ : Representation R F.G M}

theorem tau_mem_I (h : Deep w) : (tau w : 𝔾 p) ∈ w.place.I := h.marked.isTau.1.1

theorem tau_comm (h : Deep w) : tau w * frob w = frob w * tau w :=
  Subtype.ext (Place.IsDeep.commute h ⟨tau_mem h.not_wild, (tau w).2⟩ ⟨frob_mem w, (frob w).2⟩)

theorem tame_tau (h : Fresh w S) : w.place.tame (tau w) = 1 := (isTau_tau h.deep.not_wild).2 (w.place.I_le_D.trans h.split)

theorem mem_cocycles_of_tau_eq_zero (hu : ∀ w ∉ S.set, TrivialOn ρ w.I) {y} (hy : y ∈ Z1S ρ T.set)
    (h : ∀ w ∈ T.primes \ S.primes, Deep w ∧ y (tau w) = 0) : y ∈ Z1S ρ S.set := by
  refine ⟨hy.1, fun w hS g hg => ?_⟩
  by_cases hT : w ∈ T.set
  swap; · exact hy.2 w hT g hg
  obtain ⟨d, z⟩ := h (F.prime w) (by simpa using ⟨hT, hS⟩)
  have mul := fun a b => hy.1.2 a b trivial trivial
  let H : Subgroup F.G :=
    { carrier := {g | y g = 0}
      one_mem' := Z1.map_one hy.1
      mul_mem' := fun {a b} (ha : y a = 0) (hb : y b = 0) => by simp [mul, ha, hb]
      inv_mem' := fun {a} (ha : y a = 0) => by simpa [ha, Z1.map_one hy.1] using (mul a⁻¹ a).symm }
  let m : F.G := ⟨_, F.mover_mem w⟩
  have hI : ((m * g * m⁻¹ : F.G) : 𝔾 p) ∈ (F.prime w).place.I := F.mover_smul w ▸ Place.conj_mem_I_smul.2 hg
  obtain ⟨k, hk, e⟩ := d.marked.isTau.I_le d.1 (isClosed_map_subtype (H := H) ((sm_of_mem_Z1S hy).isLocallyConstant.isClosed_fiber 0))
    ⟨_, z, rfl⟩ ⟨hI, Subtype.property _⟩
  obtain rfl : k = m * g * m⁻¹ := Subtype.ext e
  have := mul (m * g * m⁻¹) m
  rw [inv_mul_cancel_right, show y (m * g * m⁻¹) = 0 from hk, hu _ (fun h => hS (by simpa using S.mem_primes.2 h)) _ hI, mul,
    zero_add, add_eq_left] at this
  simpa using congrArg (ρ m⁻¹) this

variable (hρ : IsFin p ρ) (hw : Fresh w S) (hu : TrivialOn ρ w.place.I)
include hρ hw hu

theorem exists_cocycle {e : M} (he : ρ (frob w) e = e) : ∃ h ∈ Z1 ρ w.place.D, h (tau w) = e := by
  have hq := hw.deep.marked
  obtain ⟨n, hn⟩ := hρ.torsion
  obtain ⟨ρ', hB⟩ := exists_dual hρ hn
  have := hρ.finite
  have := hB.right.finite
  have hw := hq.moving.not_mem_pPlaces
  obtain ⟨f, hf, e⟩ := exists_injective_singularFinite hq rfl hu
  obtain ⟨f', hf', -⟩ := exists_injective_singularFinite hq rfl (dual_unram hB hw hu)
  have a := Nat.card_le_card_of_injective f' hf'
  rw [card_loc_top hB.flip, pDeg, if_neg hw, Nat.card_prod, add_zero, pow_one, mul_comm] at a
  have b := hf.bijective_of_nat_card_le (by
    rw [card_loc_top hB, pDeg, if_neg hw, Nat.card_prod, add_zero, pow_one, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right a Nat.card_pos))
  obtain ⟨c, hc⟩ := b.2 (⟨_, mem_Z0_deep hq.1 rfl hρ.smooth hu he⟩, 0)
  exact ⟨c.1, c.2.1.1, by rw [← e, hc]⟩

theorem exists_triv {c} (hc : c ∈ Z2 ρ w.place.D) {e : M} (he : c (tau w) (frob w) - c (frob w) (tau w) = e - ρ (frob w) e) :
    ∃ u : F.G → M, SmoothOn w.place.D u ∧ u (tau w) = e ∧
      ∀ a b : F.G, ↑a ∈ w.place.D → ↑b ∈ w.place.D → c a b = ρ a (u b) - u (a * b) + u a := by
  have t : IsTorsionKilledByPow p M := hρ.torsion
  have hτ : ↑(tau w) ∈ w.place.D := tau_mem hw.deep.not_wild
  have hφ : ↑(frob w) ∈ w.place.D := frob_mem w
  obtain ⟨u, su, h⟩ := (trace_eq_zero_iff hρ.smooth t hc).1 <| by
    have := inv_deep (isTwist_twist _ _) hw.deep.marked (w.place.I_le_D.trans hw.split) (PoitouTate₃.z2_mkQ t hc) rfl rfl
    dsimp only at this
    rw [tame_tau hw, pmul_one (t.quot _), ← map_sub, he] at this
    refine this.trans ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨frob w, -e, hφ, ?_⟩))
    rw [mem_epsKer.1 (hw.deep.2 ⟨hφ, (frob w).2⟩), Units.val_one, pmul_one t, map_neg]; abel
  rw [h _ _ hτ hφ, h _ _ hφ hτ, tau_comm hw.deep, hu _ (tau_mem_I hw.deep)] at he
  obtain ⟨k, hk, e⟩ := exists_cocycle hρ hw hu (e := e - u (tau w)) (by rw [map_sub]; linear_combination (norm := abel) he)
  refine ⟨u + k, su.comp₂ hk.1 (· + ·), by simp [e], fun a b ha hb => ?_⟩
  simp only [h a b ha hb, Pi.add_apply, hk.2 a b ha hb, map_add]; abel

theorem of_orth {a : ℕ} {ρ' : Representation ℤ F.G (M →+ ZMod (p ^ a))} (hB : IsDual ρ ρ' AddMonoidHom.eval) {y}
    (hy : y ∈ Z1 ρ' w.place.D) (N : Submodule R M)
    (o : ∀ h ∈ Z1 ρ w.place.D, h (tau w) ∈ N → Dual.pair w.place AddMonoidHom.eval h y = 0) :
    y (tau w) = 0 ∧ ∀ e ∈ N, ρ (frob w) e = e → y (frob w) e = 0 := by
  have hI := tau_mem_I hw.deep
  have key : ∀ h ∈ Z1 ρ w.place.D, h (tau w) ∈ N → y (frob w) (h (tau w)) = ρ' (frob w) (y (tau w)) (h (frob w)) := by
    intro h hh hN
    have := pair_deep hB.1 hw.deep.marked (w.place.I_le_D.trans hw.split) hh hy rfl rfl
    dsimp only at this
    rw [o h hh hN, map_zero, dual_unram hB hw.deep.not_wild hu _ hI] at this
    exact sub_eq_zero.1 this.symm
  have z : ρ' (frob w) (y (tau w)) = 0 := AddMonoidHom.ext fun m => by
    obtain ⟨n, hn⟩ := hρ.torsion
    obtain ⟨h, hh, h0, rfl⟩ := exists_unramified_cocycle_frobenius_eq (L := F.K) (H := w.place.D) (inf_comm _ _) (isFrob_frob w)
      ⟨hρ.smooth, hn, fun g hg => hu g hg.2⟩ m
    have e := h0 (tau w) ⟨w.place.I_le_D hI, hI⟩
    rw [← key h hh (e ▸ zero_mem _), e, map_zero]; rfl
  refine ⟨by simpa using congrArg (ρ' (frob w)⁻¹) z, fun e hN he => ?_⟩
  obtain ⟨h, hh, rfl⟩ := exists_cocycle hρ hw hu he
  rw [key h hh hN, z]; rfl

end ArtinAllFields.Gal.Framed
