import Gln.AnabelianGeometry.ReciprocityLaw.Prym.RigidComparison
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.RigidEigenspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part01

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
open Filter Topology IntermediateField Module

namespace Rigid
variable {K : Type} [Field K] {X : Extension K} {p : ℕ} [Fact p.Prime]

structure IsRadical (Y : LocalCurve X p) (O : Subgroup X.E) (θ : X.E → ℂ_[p]) (N : ℕ)
    (L : Subfield Y.Ω) (y : Y.Ω) (ζ : L) (d : ProPGrothendieck.Ge Y.M) : Prop where
  isCover : X.IsCover O
  isCharacter : IsCharacter O θ
  mem_iff : ∀ u, (Y.h u : X.E) ∈ O ↔ ∀ z ∈ L, u.1 z = z
  ne_zero : y ≠ 0
  pow_mem : y ^ N ∈ L
  primitive : IsPrimitiveRoot ζ N
  deck_mem : (Y.h d : X.E) ∈ O
  deck_apply : d.1 y = ζ * y
  primitive_value : IsPrimitiveRoot (θ (Y.h d)) N
  eq_one_iff : ∀ u, (Y.h u : X.E) ∈ O → (θ (Y.h u) = 1 ↔ u.1 y = y)

namespace IsRadical
variable {Y : LocalCurve X p} {O : Subgroup X.E} {θ : X.E → ℂ_[p]} {N : ℕ} {L : Subfield Y.Ω}
  {y : Y.Ω} {ζ : L} {d : ProPGrothendieck.Ge Y.M} (h : IsRadical Y O θ N L y ζ d)
include h

theorem eq_one_iff_fixes (u : ProPGrothendieck.Ge Y.M) :
    θ (Y.h u) = 1 ↔ ∀ z ∈ adjoin (PadicAlgCl p) (insert y (L : Set Y.Ω)), u.1 z = z := by
  refine ⟨fun hu => ?_, fun hu => ?_⟩
  · have hmem := h.isCharacter.mem_of_eq_one hu
    let F := (u.1.toRingEquiv.toRingHom.eqLocusField (.id _)).toIntermediateField (apply_const Y u)
    exact (adjoin_le_iff (T := F)).2
      (Set.insert_subset ((h.eq_one_iff u hmem).1 hu) ((h.mem_iff u).1 hmem))
  · exact (h.eq_one_iff u ((h.mem_iff u).2 fun z hz => hu z (subset_adjoin _ _ (.inr hz)))).2
      (hu y (subset_adjoin _ _ (.inl rfl)))

theorem deck_pow_apply (n : ℕ) : (d ^ n).1 y = ζ ^ n * y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Subgroup.coe_mul, AlgEquiv.mul_apply, ih, map_mul, h.deck_apply, map_pow,
      (h.mem_iff d).1 h.deck_mem _ ζ.2, pow_succ, mul_assoc]

theorem eq_pow {u : ProPGrothendieck.Ge Y.M} (hu : (Y.h u : X.E) ∈ O) {n : ℕ} (hn : u.1 y = ζ ^ n * y) :
    θ (Y.h u) = θ (Y.h d) ^ n := by
  have hpow := O.pow_mem h.deck_mem n
  have := (h.eq_one_iff ((d ^ n)⁻¹ * u) (by simpa using O.mul_mem (O.inv_mem hpow) hu)).2
    ((d ^ n).1.symm_apply_eq.2 (hn.trans (h.deck_pow_apply n).symm))
  rw [map_mul, map_inv, map_pow, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow,
    h.isCharacter.map_mul_right _ hu, h.isCharacter.map_inv] at this
  rw [← h.isCharacter.map_pow h.deck_mem, (inv_mul_eq_one₀ (h.isCharacter.ne_zero hpow)).1 this]

variable [NeZero N]

theorem exists_apply_eq (γ : RingAut Y.Ω) (hγ : ∀ z ∈ L, γ z = z) : ∃ n : ℕ, γ y = ζ ^ n * y :=
  ProPGrothendieck.MotivicMarkedExtensions.T1.E.ci_rad h.ne_zero h.pow_mem h.primitive γ hγ

theorem exists_eq_inv_pow (x : X.E) (hx : x ∈ O) : ∃ n : ℕ, θ x = (θ (Y.h d))⁻¹ ^ n := by
  obtain ⟨u, hu⟩ := Y.group.2.2.1 ⟨x, h.isCover.le_Δ hx⟩
  obtain rfl : (Y.h u : X.E) = x := congrArg Subtype.val hu
  obtain ⟨m, hm⟩ := h.exists_apply_eq u.1.toRingEquiv ((h.mem_iff u).1 hx)
  obtain ⟨n, -, hn⟩ := h.primitive_value.inv.eq_pow_of_pow_eq_one (ξ := θ (Y.h u))
    (by rw [h.eq_pow hx hm, pow_right_comm, h.primitive_value.pow_eq_one, one_pow])
  exact ⟨n, hn.symm⟩

theorem closure_range : Subfield.closure (Set.range θ) = Subfield.closure {(θ (Y.h d))⁻¹} := by
  refine le_antisymm (Subfield.closure_le.2 (Set.range_subset_iff.2 fun x => ?_))
    (Subfield.closure_mono (Set.singleton_subset_iff.2 ⟨_, h.isCharacter.map_inv _⟩))
  by_cases hx : x ∈ O
  · obtain ⟨n, hn⟩ := h.exists_eq_inv_pow x hx
    exact hn ▸ Subfield.pow_mem _ (Subfield.subset_closure (Set.mem_singleton _)) n
  · exact h.isCharacter.eq_zero hx ▸ Subfield.zero_mem _

theorem apply_of_induces {γ : RingAut Y.Ω} (hγ : ∀ z ∈ L, γ z = z) {α : MulAut X.Δ}
    (hα : Induces Y γ α) (x : X.Δ) (hx : x.1 ∈ O) : θ (α x) = θ x := by
  obtain ⟨u, rfl⟩ := Y.group.2.2.1 x
  obtain ⟨v, hv, hαv⟩ := hα u
  have huL := (h.mem_iff u).1 hx
  have hvL (z) (hz : z ∈ L) : v.1 z = z := by simpa only [huL z hz, hγ z hz] using hv z
  obtain ⟨n, hn : u.1 y = _⟩ := h.exists_apply_eq u.1.toRingEquiv huL
  obtain ⟨m, hm⟩ := h.exists_apply_eq γ hγ
  have hy := hv y
  rw [hn, map_mul, hm, map_mul, hvL _ (L.pow_mem ζ.2 _), hγ _ (L.pow_mem ζ.2 _), mul_left_comm] at hy
  have hζ : (ζ : Y.Ω) ≠ 0 := by simpa using h.primitive.ne_zero (NeZero.ne N)
  rw [← hαv, h.eq_pow hx hn, h.eq_pow ((h.mem_iff v).2 hvL) (mul_left_cancel₀ (pow_ne_zero m hζ) hy)]

theorem actionsAgree (rigidity : CyclicRigidity) {T B : Finset Y.Ω} (hT : IsForm Y T)
    (hTL : padicSubfield p T ≤ L) (hL : L = padicSubfield p B)
    (hN : Irreducible (Polynomial.cyclotomic N ℚ_[p])) {C : IntermediateField (PadicAlgCl p) Y.Ω}
    (hC : C = adjoin _ (insert y L)) (hle : Y.M ≤ C) {n : ℕ} (hn : n ≠ 0)
    (hrank : ∀ i : ℕ, θ (Y.h d) ^ i ≠ 1 → finrank ℂ_[p] (part (θ ^ i)) = n)
    (htails : Tails (inertialOver p L) C d.1.toRingEquiv N n) (hmotivic : IsMotivic X θ)
    (R : Comparison Y θ C (Y.h d)) : R.ActionsAgree := by
  have hne (i : ℕ) (hi : ¬ p ∣ i) : θ (Y.h d) ^ i ≠ 1 := fun hone =>
    hi (htails.1.trans (h.primitive_value.dvd_of_pow_eq_one i hone))
  have := hT.isAlgebraic hTL
  have hfix (γ : Y.Ω ≃ₐ[L] Y.Ω) (z) (hz : z ∈ L) : γ z = z := γ.commutes ⟨z, hz⟩
  obtain ⟨f, hcont, hpair, hf, hgeometric⟩ := hT.exists_hom hTL
  have hinv (γ : Y.Ω ≃ₐ[L] Y.Ω) : Induces Y γ⁻¹.toRingEquiv (MulAut.conjNormal (f γ))⁻¹ := by
    simpa only [map_inv] using hf γ⁻¹
  have hmem (γ) : f γ ∈ stabiliser θ := mem_symmetries h.isCharacter (continuous_conjNormal _)
    (h.apply_of_induces (hfix γ) (hf γ)) (h.apply_of_induces (hfix γ⁻¹) (hinv γ))
  obtain ⟨π, -, hπ, hopen, hι, -⟩ := hT.exists_action (ProPGrothendieck.CurveTowers.M.ciF L Y.Ω) f
    (fun γ z hz => hfix γ z (hTL (Subfield.subset_closure (.inl hz)))) hpair ProPGrothendieck.CurveTowers.e1_gal
  let δ : Y.Ω ≃ₐ[L] Y.Ω :=
    .ofRingEquiv (f := d.1.toRingEquiv) fun z => (h.mem_iff d).1 h.deck_mem z z.2
  have hδ : ⇑(π δ) = id :=
    funext fun c => (algebraMap _ Y.Ω).injective ((hπ δ c).symm.trans (apply_const Y d c))
  have hrange := R.range_eq ⟨_, hmem δ⟩ fun x =>
    Subtype.ext (congrArg (fun e : X.E => e * x * e⁻¹) (hgeometric δ d rfl))
  have hcut := hmotivic (stabiliser θ) R.rep (mem_stabiliser h.isCover h.isCharacter)
    (R.rep_apply h.isCover h.isCharacter) fun hbot => hn <| by
      rw [← hrank 1 (hne 1 (Nat.Prime.not_dvd_one Fact.out)), pow_one, hbot, finrank_bot]
  rw [h.closure_range] at hcut
  have hinduced (γ) := R.induced ⟨_, hmem γ⟩ _ _ (hπ γ) (hf γ) (hinv γ)
  intro A _ _ _
  refine ProPGrothendieck.CurveTowers.M.ci_core Y.ne_two _ R.rep Y.ι hcut (f.codRestrict _ hmem) π
    (fun γ => R.onCurve ⟨_, hmem γ⟩) R.map (hcont.subtype_mk _) hopen hι R.injective hrange
    (fun γ => R.map_onPart _) fun η hη => ?_
  refine rigidity p Y.Ω L B (fun _ => C) y ζ δ N _ _ (fun γ => π γ) (fun γ => R.onCurve ⟨_, hmem γ⟩) η
    Y.ne_two hN hL hC R.isCurve h.ne_zero h.pow_mem h.primitive h.primitive_value.inv hδ h.deck_apply
    (fun γ => ⟨hinduced γ, hη γ⟩) hn (fun i hi => ?_) htails
  obtain rfl := hrank i (hne i hi)
  have := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hn)
  exact finrank_eigenspace_le h.isCover h.isCharacter hle (hC ▸ h.eq_one_iff_fixes) h.deck_mem
    h.exists_eq_inv_pow (hinduced δ) (hne i hi)

end IsRadical
end Rigid

open Rigid in
theorem rigidOfTails (rigidity : CyclicRigidity) (chevalleyWeil : ChevalleyWeil) : RigidOfTails := by
  intro K _ _ X p _ Y
  obtain ⟨T, hT⟩ := exists_isForm Y
  refine ⟨T, hT.adjoin_eq, ?_⟩
  rintro O θ N hO hθ hN ⟨L, B, y, ζ, d, hTB, hL, hmem, hy, hyN, hζ, hd, hdy, hθd, hker, htails⟩ hmotivic
  have h : IsRadical Y O θ N L y ζ d := ⟨hO, hθ, hmem, hy, hyN, hζ, hd, hdy, hθd, hker⟩
  have : NeZero N := ⟨by rintro rfl; simp at hN⟩
  have hrank (i : ℕ) (hi : θ (Y.h d) ^ i ≠ 1) := chevalleyWeil K X Y.g p O (θ ^ i) Y.two_le Y.type hO
    (hθ.pow (by rintro rfl; simp at hi)) ⟨_, hd, hi⟩
  have hTL : padicSubfield p T ≤ L :=
    (Subfield.closure_mono (Set.union_subset_union_left _ (Finset.coe_subset.2 hTB))).trans hL.ge
  have hle : Y.M ≤ adjoin _ (insert y L) := hT.adjoin_eq.ge.trans
    (adjoin.mono _ _ _ fun z hz => .inr (hTL (Subfield.subset_closure (.inl hz))))
  obtain ⟨R⟩ := nonempty_comparison hO hθ hle h.eq_one_iff_fixes hd h.exists_eq_inv_pow
  refine R.isRigid hO hθ (h.actionsAgree rigidity hT hTL hL hN rfl hle ?_ hrank htails hmotivic R)
  have := Y.two_le
  exact mul_ne_zero hO.relIndex_ne_zero (by omega)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
