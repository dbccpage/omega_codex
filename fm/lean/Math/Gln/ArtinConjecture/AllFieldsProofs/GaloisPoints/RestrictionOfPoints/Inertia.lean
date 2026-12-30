import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.YRes2
open ArtinSoluble ArtinSoluble.CA

variable {p : ℕ} [Fact p.Prime] {w : Place p} {K L : LimitField p} {x τ : 𝔾 p}

theorem eps_I (hw : w.IsMoving) (hx : x ∈ w.I) : eps p x = 1 := Place.eps_eq_one_of_mem_I hw.not_mem_pPlaces hx

theorem tame_add (hw : w.IsMoving) (hx : x ∈ w.I) (y : 𝔾 p) : w.tame (x * y) = w.tame x + w.tame y := by
  rw [w.tame_mul, eps_I hw hx]; simp

theorem tame_pow (hw : w.IsMoving) (hx : x ∈ w.I) (k : ℕ) : w.tame (x ^ k) = k * w.tame x := by
  induction k with
  | zero =>
    have := w.tame_mul 1 1
    simp at this
    simp [this]
  | succ k ih => rw [pow_succ', tame_add hw hx, ih]; push_cast; ring

theorem exists_tame (hw : w.IsMoving) (hx : x ∈ w.I ⊓ K.toSubgroup) (r : ℤ_[p]) :
    ∃ y ∈ w.I ⊓ K.toSubgroup, w.tame y = r * w.tame x := by
  have cl : IsClosed (w.tame '' ((w.I ⊓ K.toSubgroup : Subgroup (𝔾 p)) : Set (𝔾 p))) := by
    refine IsCompact.isClosed (IsCompact.image ?_ w.continuous_tame)
    have hK : IsCompact (K.toSubgroup : Set (𝔾 p)) := isCompact_iff_compactSpace.2 (LimitField.compactSpace K)
    rw [Subgroup.coe_inf]
    exact hK.inter_left w.isClosed_I
  have : r ∈ {r : ℤ_[p] | r * w.tame x ∈ w.tame '' ((w.I ⊓ K.toSubgroup : Subgroup (𝔾 p)) : Set (𝔾 p))} := by
    refine PadicInt.denseRange_natCast.induction_on r (cl.preimage (continuous_id.mul continuous_const)) fun k => ?_
    exact ⟨x ^ k, pow_mem hx k, tame_pow hw (Subgroup.mem_inf.1 hx).1 k⟩
  exact this

theorem unram_or_pow (hw : w.IsMoving) (hL : L ≤ K) (hτ : w.IsTau L τ) :
    w.Unram K L ∨ ∃ y ∈ w.I ⊓ K.toSubgroup, τ = y ^ p := by
  obtain ⟨σ, hσ⟩ := Place.exists_isTau K (w := w) hw.not_mem_pPlaces
  have t1 : τ ∈ w.I ⊓ K.toSubgroup := ⟨(Subgroup.mem_inf.1 hτ.1).1, hL (Subgroup.mem_inf.1 hτ.1).2⟩
  obtain ⟨e, he⟩ := hσ.2 τ t1
  by_cases u : IsUnit e
  · refine .inl fun y hy => ?_
    obtain ⟨m, hm⟩ := hσ.2 y hy
    obtain ⟨r, hr⟩ := u.exists_left_inv
    obtain ⟨z, hz, hz'⟩ := exists_tame hw hτ.1 (m * r)
    have : z = y := hw.tame_injOn (Subgroup.mem_inf.1 hz).1 (Subgroup.mem_inf.1 hy).1 (by
      rw [hz', hm, he]; linear_combination (m * w.tame σ) * hr)
    exact this ▸ (Subgroup.mem_inf.1 hz).2
  · right
    have : e ∈ IsLocalRing.maximalIdeal ℤ_[p] := u
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
    obtain ⟨e', rfl⟩ := this
    obtain ⟨y, hy, hy'⟩ := exists_tame hw hσ.1 e'
    refine ⟨y, hy, (hw.tame_injOn (pow_mem (Subgroup.mem_inf.1 hy).1 p) (Subgroup.mem_inf.1 t1).1 ?_).symm⟩
    rw [tame_pow hw (Subgroup.mem_inf.1 hy).1, hy', he]; ring

end ArtinAllFieldsProofs.YRes2
end
