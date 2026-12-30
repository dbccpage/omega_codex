import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Lemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.CompactModuloCentre
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.Functoriality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.DecompositionGroups

open NumberField Filter RamanujanSelberg Matrix
open GaussianFoundations.Motives (Qbar)
open Multiplicative (ofAdd)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.WeilForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted

namespace Unb
variable {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] {F : Pre} {M : Model} {θ : M.Z →ₜ* F.W}

theorem append (Y Y' : RealIsobaricSum K) (u : Y.Unitary) (x : ℝ) : ∃ Z : RealIsobaricSum K, Z.rank = Y.rank + Y'.rank ∧
    ∀ v b, Z.HasIsobaricSatakeParameters v b ↔ ∃ a a', Y.HasIsobaricSatakeParameters v a ∧ Y'.HasIsobaricSatakeParameters v a' ∧ b = a.map (· * ((q v ^ (-x) : ℝ) : ℂ)) + a' := by
  have ms (f : ℂ → ℂ) (β : Fin Y.r → Multiset ℂ) : (∑ k, β k).map f = ∑ k, (β k).map f := map_sum (Multiset.mapAddMonoidHom f) ..
  refine ⟨⟨_, Fin.append Y.f Y'.f, Fin.append (fun _ => x) Y'.x⟩, by simp [RealIsobaricSum.rank, Fin.sum_univ_add], fun v b => ⟨?_, ?_⟩⟩
  · rintro ⟨β, h, rfl⟩
    refine ⟨_, _, ⟨fun k => β (k.castAdd _), fun k => ?_, rfl⟩, ⟨fun k => β (k.natAdd _), fun k => ?_, rfl⟩, ?_⟩
    · exact Fin.append_left Y.f Y'.f k ▸ h _
    · exact Fin.append_right Y.f Y'.f k ▸ h _
    · simp [Fin.sum_univ_add, u _, ms]
  · rintro ⟨_, _, ⟨β, h, rfl⟩, ⟨β', h', rfl⟩, rfl⟩
    refine ⟨Fin.append β β', Fin.addCases (fun k => ?_) fun k => ?_, by simp [Fin.sum_univ_add, u _, ms]⟩
    · dsimp only; rw [Fin.append_left, Fin.append_left]; exact h k
    · dsimp only; rw [Fin.append_right, Fin.append_right]; exact h' k

theorem pos_eq (M : Model) {p : Nat.Primes} {e : Qbar →+* PadicAlgCl p} {d : ℕ} {w : F.W} (h : F.IsLocal e d w) : F.pos w = Real.log (((p : ℕ) : ℝ) ^ d) := by
  obtain ⟨v, hv⟩ := (((liftingCondition M).named ℚ).2 p (e.comp (algebraMap ℚ Qbar))).1
  obtain ⟨x, a, b⟩ := h ℚ _ v (Pre.mem_H_rat _ _) hv
  rw [Pre.pos, a, SteinbergRankThree.Line.Frozen.pos_atFin, b, Real.log_inv, neg_neg]

theorem line [IsGalois K N] (T : Tied M F θ) (B : F.Basic) (D : Datum K N) (i : N →+* Qbar) : ∃ L : Line (F.WeilFormLGroup D i), ∀ G, (L.π G).toAdd = F.pos G.1.2 := by
  have A := B.2 ℚ (algebraMap ℚ Qbar)
  have c := (Pre.continuous_weilFormLGroup_iff (F := F) (D := D) (i := i)).1 continuous_id
  have cr : Continuous M.Z.real := (Isometry.of_dist_eq M.Z.dist_real).continuous
  refine ⟨⟨⟨.mk' (fun G => ofAdd (F.pos G.1.2)) fun G G' => (congrArg GaussianFoundations.Ideles.pos (A.mul _ (Pre.mem_H_rat _ _) _ (Pre.mem_H_rat _ _))).trans (GaussianFoundations.Ideles.pos_mul ..),
      GaussianFoundations.Ideles.continuous_pos.comp (A.proper.continuous.comp (c.2.subtype_mk fun _ => Pre.mem_H_rat _ _))⟩,
    ⟨.mk' (fun t => ⟨(1, θ (M.Z.real t.toAdd)), Pre.over_one.2 (Automorphic.Curve.real_mem (H := (F.H i).comap θ.toMonoidHom) (Pre.isOpen_H.preimage θ.continuous) _)⟩)
      fun s t => Subtype.ext (by simp [M.Z.real_add]), Pre.continuous_weilFormLGroup_iff.2 ⟨continuous_const, θ.continuous.comp cr⟩⟩,
    fun t => (T.pos _).trans (M.Z.pos_real _), fun t G => Subtype.ext (Prod.ext ((one_mul _).trans (mul_one _).symm) ?_), ?_⟩, fun _ => rfl⟩
  · obtain ⟨z, e⟩ := T.onto G.1.2
    change θ _ * G.1.2 = G.1.2 * θ _
    rw [← e, ← map_mul, ← map_mul, M.Z.real_comm]
  · rw [(Topology.IsInducing.induced _).isCompact_iff]
    convert isCompact_univ.prod ((M.Z.isCompact_ker.image θ.continuous).inter_right (Pre.isClosed_H (i := i.comp (algebraMap K N))))
    · ext ⟨U, w⟩
      refine ⟨?_, fun ⟨_, ⟨z, a, e⟩, h⟩ => ?_⟩
      · rintro ⟨G, h, e⟩
        obtain rfl : G.1.2 = w := congrArg Prod.snd e
        obtain ⟨z, e⟩ := T.onto G.1.2
        exact ⟨trivial, ⟨z, (T.pos z).symm.trans (e ▸ h), e⟩, Pre.Over.mem G.2⟩
      · obtain ⟨σ, o⟩ := Pre.exists_over h
        obtain rfl : θ z = w := e
        exact ⟨⟨(⟨U, σ⟩, θ z), o⟩, (T.pos z).trans a, rfl⟩
    · infer_instance
end Unb
open Unb

theorem s_unbounded : St_unbounded := by
  intro M F θ R A T W K N _ _ _ _ _ _ D i l m r
  obtain ⟨L, hL⟩ := line T W.1.basic D i
  obtain ⟨s, hs⟩ := pieces L r
  simp only [hL] at hs
  obtain ⟨S, -, l⟩ := l.lift
  obtain ⟨Y, rk, ae, h⟩ : ∃ Y : RealIsobaricSum K, Y.rank = (s.map (·.2.1)).sum ∧ (∀ᶠ v in cofinite, ∃ b, Y.HasIsobaricSatakeParameters v b) ∧ ∀ (p : Nat.Primes) (e : Qbar →+* PadicAlgCl p) Q (G : F.WeilFormLGroup D i), Pre.IsSatake e Q G → ∀ b,
      Y.HasIsobaricSatakeParameters (Q.under (𝓞 K)) b ↔ (b = s.bind fun x => (x.2.2 G).val.charpoly.roots.map (· * (Real.exp (-x.1 * F.pos G.1.2) : ℂ))) ∧ ∀ x ∈ s, ∀ I, Pre.IsInertia e I → x.2.2 I = 1 := by
    clear hs
    induction s using Multiset.induction_on with
    | empty => exact ⟨⟨0, Fin.elim0, Fin.elim0⟩, rfl, .of_forall fun v => ⟨_, Fin.elim0, finZeroElim, rfl⟩, fun p e Q G _ b => by simp [RealIsobaricSum.HasIsobaricSatakeParameters]⟩
    | cons x s ih =>
      obtain ⟨Y', rk, ae, h⟩ := ih
      obtain ⟨Y, γ, l, -⟩ := l _ x.2.2
      obtain ⟨Z, rz, hz⟩ := append Y Y' l.has.1.1 x.1
      refine ⟨Z, by simp [rz, rk, l.has.2], (l.has.1.2.and ae).mono fun v ⟨a, b, c⟩ => ⟨_, (hz v _).2 ⟨_, _, a, c, rfl⟩⟩, fun p e Q G hG b => ?_⟩
      have k : q (Q.under (𝓞 K)) ^ (-x.1) = Real.exp (-x.1 * F.pos G.1.2) := by
        rw [pos_eq M hG.2.2, mul_comm, ← Real.rpow_def_of_pos (pow_pos (Nat.cast_pos.2 p.2.pos) _), ← Nat.cast_pow, ← (s_dec K N p _ Q hG.1).2.1, q]
      rw [hz, k, Multiset.cons_bind, Multiset.forall_mem_cons]
      constructor
      · rintro ⟨a, a', c, c', rfl⟩
        rw [l.sat p e Q G hG] at c
        rw [h p e Q G hG] at c'
        exact ⟨by rw [c.1, c'.1], c.2, c'.2⟩
      · exact fun c => ⟨_, _, (l.sat p e Q G hG _).2 ⟨rfl, c.2.1⟩, (h p e Q G hG _).2 ⟨rfl, c.2.2⟩, c.1⟩
  refine ⟨⟨s, hs⟩, Y, ?_, ae, fun p e Q G hG b => ?_⟩
  · have := congrArg Multiset.card (hs 1)
    rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin, Multiset.card_bind] at this
    rw [rk, this]
    exact congrArg _ (Multiset.map_congr rfl fun x _ => by rw [Function.comp_apply, Multiset.card_map, uni_card])
  · have k : ∀ I, Pre.IsInertia e I → (r I = 1 ↔ ∀ x ∈ s, x.2.2 I = 1) := fun I hI => by
      have z : F.pos I.1.2 = 0 := by simpa using pos_eq M hI.2
      rw [one_iff_on r _ L.cpt ((hL I).trans z), hs]
      simp only [z, mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one, Multiset.map_id', Multiset.mem_bind, one_iff]
      exact ⟨fun h x a c b => h c ⟨x, a, b⟩, fun h c b => b.elim fun x a => h x a.1 c a.2⟩
    exact (h p e Q G hG b).trans (and_congr ⟨fun a => a.trans (hs G).symm, fun a => a.trans (hs G)⟩
      ⟨fun h I hI => (k I hI).2 fun x a => h x a I hI, fun h x a I hI => (k I hI).1 (h I hI) x a⟩)

end GeneralLinearForms.WeilForms
