import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.ConjugatorsNearOne

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem padic_pow_of_finite_quotients {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (hP : ProP p F) {w y : F} (b : ℤ_[p])
    (h : ∀ (N : Subgroup F) [N.Normal], IsOpen (N : Set F) → ∀ e : ℕ, N.index = p ^ e →
      (QuotientGroup.mk y : F ⧸ N) = (QuotientGroup.mk w : F ⧸ N) ^ (PadicInt.toZModPow e b).val) :
    IsPadicPower₄ p w b y := by
  obtain ⟨z, hz⟩ := exists_padicPower hP w b
  suffices hyz : y = z by rw [hyz]; exact hz
  by_contra hne
  have hne' : (1 : F) ≠ y⁻¹ * z := fun h0 => hne (by rw [← mul_one y, h0]; group)
  obtain ⟨C, hC, h1C, hCO⟩ := compact_exists_isClopen_in_isOpen (isOpen_ne (x := y⁻¹ * z)) hne'
  obtain ⟨W, hW⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hC h1C
  have hNo := AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction.isOpen_normalCore_of_isOpen₄ (W : Subgroup F) W.isOpen
  have hNn := Subgroup.normalCore_normal (W : Subgroup F)
  obtain ⟨e, he⟩ := hP _ hNo hNn
  have hq := h _ hNo e he
  obtain ⟨ew, -, hew1, hewb⟩ := hz
  set m := (PadicInt.toZModPow e b).val with hm
  have hbm : b - (m : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow (p := p) e) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, hm, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow] at hbm
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hbm
  have hb : b = (m : ℤ_[p]) + ((p ^ e : ℕ) : ℤ_[p]) * d := by
    rw [Nat.cast_pow, mul_comm, hd]
    ring
  have hz' : z = ew (Multiplicative.ofAdd (m : ℤ_[p])) * ew (Multiplicative.ofAdd d) ^ (p ^ e) := by
    rw [← hewb, hb, ← nsmul_eq_mul, ofAdd_add, ofAdd_nsmul, map_mul, map_pow]
  have hmw : ew (Multiplicative.ofAdd (m : ℤ_[p])) = w ^ m := by
    rw [← hew1, ← map_pow, ← ofAdd_nsmul, nsmul_one]
  have : Finite (F ⧸ (W : Subgroup F).normalCore) := Subgroup.quotient_finite_of_isOpen _ hNo
  have hpow : (QuotientGroup.mk (ew (Multiplicative.ofAdd d)) : F ⧸ (W : Subgroup F).normalCore) ^ (p ^ e) = 1 := by
    rw [← he]
    exact pow_card_eq_one'
  have hmz : (QuotientGroup.mk z : F ⧸ (W : Subgroup F).normalCore) = (QuotientGroup.mk w) ^ m := by
    rw [hz', QuotientGroup.mk_mul, QuotientGroup.mk_pow, hpow, mul_one, hmw, QuotientGroup.mk_pow]
  have h2 : (QuotientGroup.mk y : F ⧸ (W : Subgroup F).normalCore) = QuotientGroup.mk z := hq.trans hmz.symm
  rw [QuotientGroup.eq] at h2
  exact hCO (hW (Subgroup.normalCore_le _ h2)) rfl

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
