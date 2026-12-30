import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.BoundedHolomorphicRing
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.SpreadingIdentities
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.Frames
namespace ArtinSoluble.C.Mix.HolomorphicIdentity
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K : LimitField p} {T : Set (Place p)} {F : Z.Flip B} {τ : GQ}

open Zeta.Flip in
theorem bk_of_dominant (ind : F.Induces τ) (ht : t = .flip F τ) (good : t.Good) (le : t.Over K) (fixed : IsFixedField K.toSubgroup) (fr : Frame t K)
    (a : GQ → ℤ) : ∀ᶠ n in atTop, ∀ (χ : Z.Twist K) (k : GQ → ℤ), (∀ g, B.wt χ g = k g) → Set.EqOn k a (both F τ) → Dominant F τ n k → t.Crit k →
      fr.BK .univ χ 0 := by
  have l (i) := (Loc.lists fr i good le).2
  suffices ∀ i, ∀ᶠ n in atTop, ∀ (χ : Z.Twist K) (k : GQ → ℤ), (∀ g, B.wt χ g = k g) → Set.EqOn k a (both F τ) → Dominant F τ n k →
      ¬ P.HasBePeriod (fr.H i) (P.ofChar (epsL / fr.loc χ i)) by
    filter_upwards [eventually_all.2 this] with n H χ k w e d cr
    have off (i s) (h : s ∉ fr.typ i) : ∃ j : ℕ, P.wt (fr.loc χ i) s = -j :=
      (Int.exists_eq_neg_ofNat (not_lt.1 (mt (cr _).1 h))).imp fun j e => by rw [wt_frame fixed, w, e]; simp
    refine ⟨fun i s => ⟨fun _ => off i s, fun n => (n (base_mem_above.2 trivial)).elim⟩, fun i h => ?_,
      fun i => ⟨fun _ x => H i χ k w e d x.1, fun n => (n (base_mem_above.2 trivial)).elim⟩, by simp, by simp⟩
    obtain ⟨j, e⟩ := off i _ ((l i).off ⟨i, rfl⟩)
    rw [P.wt_congr (l i).isOpen h, P.wt_eps] at e
    exact Nat.cast_add_one_ne_zero (R := Qp p) j (by rw [e]; simp)
  intro i
  have o := (l i).isOpen
  have := (fr.H i).quotient_finite_of_isOpen o
  obtain ⟨g, hg⟩ : ∃ g : Γ p → GQ, ∀ s, toAbsoluteGalois p (B.dec 1 s * fr.base i) = g s := ⟨_, fun _ => rfl⟩
  have side (s) : g s ∈ B.E ↔ (Join.ix fr i).g ∈ B.E := by
    have (x : GQ) : x ∈ B.E ↔ B.inducedPlace x ∈ B.P false := by simp [Join.mem_P]
    rw [this, this, ← hg, Join.toAbsoluteGalois_dec_mul_base, Join.inducedPlace_loc]
  have eq {χ ψ : Z.Twist K} {k m : GQ → ℤ} (w : ∀ g, B.wt χ g = k g) (v : ∀ g, B.wt ψ g = m g) (b : P.HasBePeriod (fr.H i) (P.ofChar (epsL / fr.loc χ i)))
      (c : P.HasBePeriod (fr.H i) (P.ofChar (epsL / fr.loc ψ i))) (s) (h : ∀ s, k (g s) ≤ m (g s)) : k (g s) = m (g s) := by
    have := P.wt_congr (s := s) o <| P.DeRhamPeriods₂.eqOn_of_le o (Loc.isChar_dual (Loc.isChar fr χ i)) (Loc.isChar_dual (Loc.isChar fr ψ i))
      (fun s => (Int.le.dest (h s)).imp fun j e => by simp only [P.DeRhamPeriods₂.wt_epsL_div o (Loc.isChar ..), wt_frame fixed, hg, w, v, ← e]; push_cast; ring) b c
    simpa only [P.DeRhamPeriods₂.wt_epsL_div o (Loc.isChar ..), wt_frame fixed, hg, w, v, sub_right_inj, Int.cast_inj] using this
  by_contra! H
  obtain ⟨-, χ, k, w, e, -, b⟩ := H.exists
  obtain ⟨n, ⟨ψ, m, v, e', d, c⟩, big⟩ := (H.and_eventually (eventually_all.2 fun q : Γ p ⧸ fr.H i => eventually_gt_atTop |k (g q.out)|)).exists
  replace big (s : Γ p) : -n < k (g s) ∧ k (g s) < n := by
    obtain ⟨h, x⟩ := QuotientGroup.mk_out_eq_mul (fr.H i) s
    have : P.wt (fr.loc χ i) (s * h) = P.wt (fr.loc χ i) s := (P.wtHom_conj _).symm.trans (P.wt_congr (μ := fun g => fr.loc χ i (h.1⁻¹ * g * h)) o fun g m => by
      have c := (Loc.isChar fr χ i).1
      dsimp only
      rw [c _ (mul_mem (inv_mem h.2) m) _ h.2, mul_comm, ← c _ h.2 _ (mul_mem (inv_mem h.2) m), mul_inv_cancel_left])
    simp only [wt_frame fixed, hg, w, Int.cast_inj] at this
    rw [← this, ← x]; exact abs_lt.1 (big _)
  subst ht
  by_cases z : (Join.ix fr i).g ∈ B.E <;> simp only [z, iff_true, iff_false] at side
  · have lt (s) (h) := (big s).2.trans_le ((d _ h).1 (side s))
    obtain ⟨s, (h : _ ∈ F.type τ)⟩ := (l i).ne
    have n := fun h => (embeddings_mem_E_and_conj_notMem_E ind).2 h (side s)
    exact (lt s (not_or_intro ((hg s ▸ h).resolve_right n).2 n)).ne (eq w v b c s fun s => (em _).elim (fun h => ((e h).trans (e' h).symm).le) (lt s · |>.le))
  · have lt (s) (h) := ((d _ h).2 (side s)).trans_lt (big s).1
    exact (lt (fr.s i) (not_or_intro (mt (embeddings_mem_E_and_conj_notMem_E ind).1 (side _)) fun h => (l i).off ⟨i, rfl⟩ (.inr (by rwa [← hg] at h)))).ne
      (eq v w c b _ fun s => (em _).elim (fun h => ((e h).trans (e' h).symm).ge) (lt s · |>.le))

end ArtinSoluble.C.Mix.HolomorphicIdentity
