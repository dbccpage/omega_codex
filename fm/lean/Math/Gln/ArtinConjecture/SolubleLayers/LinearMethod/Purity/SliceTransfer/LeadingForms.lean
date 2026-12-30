import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.PurityHypotheses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.KuriharaNumbers
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SliceTransfer.Specialisation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SliceTransfer.LeadingCoefficients
noncomputable section
namespace ArtinSoluble.L.Purity₂.Tr
open Function SliceTheory Filter
open G (rk deg)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O Ω ι κ σ : Type} [CommRing O] [Field Ω]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe}

section
variable {r r' : ℕ} {π : κ → ι} {πω : κ → σ} {a a' : Bool → Finset ι → Ω} {A A' : Bool → Finset κ → Ω}
  (e : ∀ b, ∃ c : Ω, a' b = c • a b) (E : ∀ b, ∃ c : Ω, A' b = c • A b)
include e E

theorem seen_of_smul (h : Seen r π πω a' A') : Seen r π πω a A := by
  choose c e using e; choose d E using E
  have ev : ∀ {ι : Type} [Fintype ι] (c : Ω) (a : Finset ι → Ω) t, G.ev (c • a) t = c * G.ev a t := by
    intros; simp [G.ev, Finset.mul_sum, mul_assoc]
  obtain ⟨nt, n, n', ⟨t, y, P, s₁, s₂, s₃⟩, top, free, cp, rk⟩ := h
  simp only [e, E, ev, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff] at n n' s₁ s₃ top free cp rk
  exact ⟨nt, fun b => (n b).2, fun b => (n' b).2, ⟨t, y, (d true)⁻¹ • P, (mul_eq_zero.1 s₁).resolve_left (n _).1, by simp [s₂, (n' _).1],
    fun u => by simp [← s₃, (n' _).1]⟩, fun w => (top w).2, fun w u => (free w u).imp fun _ => And.right,
    fun i j ne z => cp i j ne (by linear_combination c true ^ 2 * z), fun g z => rk g fun b J => by linear_combination c b * z b J⟩

theorem stable_smul {Δ} (h : StablePair r r' π Δ a A) : StablePair r r' π Δ a' A' := by
  choose c e using e; choose d E using E
  obtain ⟨g, G, x, y, h⟩ := h
  refine ⟨g, G, x, y, fun b => ⟨(h b).1, (h b).2.1, ?_⟩⟩
  simp only [e, E, Pi.smul_apply, smul_eq_mul]
  exact ⟨fun J => by linear_combination c b * (h b).2.2.1 J, fun J => by linear_combination d b * (h b).2.2.2 J⟩
end

variable (M) in
def ld (L : Fld D) (x : Pt X O) (W : ι → PlaceAboveAuxiliaryPrime D) (t : Bool) (J : Finset ι) : O :=
  (∏ i ∈ Jᶜ, (deg D.K L.U (W i).w : O)) * (M.sys t false L).lead (x.tw.res L.le_K) (fun i => (W i).mark L.U) J

theorem near_of_full {x : Pt X O} (f : x.IsFull Q) (j : O →+* Ω) (inj : Injective j) : Injective (x.map j).tw.coef := by
  refine inj.comp (f := x.tw.coef) ((injective_iff_map_eq_zero _).2 fun a e => ?_)
  have := f.covers (S := ⊥) x.T.lv.level.pPlaces_subset _ e
  erw [Edge.map_algebraMap, map_eq_zero_iff _ (Edge.algebraMap_injective _)] at this
  simpa using congrArg (Iwasawa.aug _ _) this

variable (hM : M.Laws) {L : Fld D} {x : Pt X O} {W : ι → PlaceAboveAuxiliaryPrime D} (h : At false L x 1 W) (j : O →+* Ω) (inj : Injective j) (n : (x.map j).Near)
include h

theorem at_map : At false L (x.map j) 1 W := (show j ∘ (1 : 𝔾 p → O) = 1 from funext fun _ => map_one j) ▸ h.map j

include hM n

theorem through (t) : (M.sys t false L).Through ((x.tw.res L.le_K).map j) fun i => (W i).mark L.U := by
  have := hM.through n (at_map h j) t fun _ => rfl
  rwa [Pt.to, KuriharaNumbers.BoundaryTwist.mul_one] at this

include inj

theorem thru (t) : (M.sys t false L).Thru (x.tw.res L.le_K) fun i => (W i).mark L.U := by
  have k := through hM h j n t
  refine ⟨k.base.odd, k.base.complex, k.norm, fun w n => ?_, ⟨k.base.deep, k.base.notMem, k.base.inj⟩, fun i => ?_, fun i => ?_⟩
  · have hw : w ∉ D.pR := fun m => n (m.elim (x.T.lv.level.pPlaces_subset ·) (x.T.R_subset ·))
    obtain ⟨F, _, _, i, inj⟩ := SliceEulerFactors.exists_closure X
    obtain ⟨α, e⟩ := SliceEulerFactors.exists_roots hM i hw
    have := congrArg (Polynomial.eval 0) (SliceEulerFactors.roots hM L hw e)
    exact inj (by simpa [Polynomial.coeff_zero_eq_eval_zero, Meas.sys, R.Setting.eulerPoly, Polynomial.eval_prod] using this)
  · obtain ⟨G, e, -⟩ := hM.eulerPolynomial_eq_one_sub_X_mul_unit n (at_map h j) t i
    exact (congrArg (Polynomial.eval 1) e).trans (by simp)
  · have := h.ch_to_mark_eq i
    rwa [Pt.to, KuriharaNumbers.BoundaryTwist.mul_one] at this

theorem A_eq [CharZero Ω] (t) : ∃ c : Ω, (fun J => M.A t false L (x.map j) 1 W J / ∏ i ∈ J, (deg D.K L.U (W i).w : Ω)) = c • fun J => j (ld M L x W t J) := by
  have k := through hM h j n t; have th := thru hM h j inj n t
  obtain ⟨u, nu, e⟩ : ∃ u : Ω, u ≠ 0 ∧ ∀ J, j ((M.sys t false L).lead (x.tw.res L.le_K) (fun i => (W i).mark L.U) J) =
      u * (M.sys t false L).kurihara₂ ((x.map j).tw.res L.le_K) (fun i => (W i).mark L.U) J :=
    ⟨_, (KuriharaNumbers.BoundaryExpansions.cof_unit k .univ).ne_zero, fun J => (th.lead_map j J).symm.trans ((th.map j).lead_eq_prod_mul_kuriharaNumber k J)⟩
  have d (J) : ∏ i ∈ J, (deg D.K L.U (W i).w : Ω) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
    Nat.cast_ne_zero.2 (Subgroup.FiniteIndex.index_ne_zero (H := L.U.toSubgroup.subgroupOf _))
  refine ⟨Ring.inverse ((M.sys t false L).val ((x.map j).tw.res L.le_K)) / u / ∏ i, (deg D.K L.U (W i).w : Ω), funext fun J => ?_⟩
  rw [hM.A_eq n (at_map h j) t fun _ => rfl, Pt.to, KuriharaNumbers.BoundaryTwist.mul_one, ← Finset.prod_mul_prod_compl J]
  simp only [ld, KuriharaNumbers.Sys.poly, Pi.smul_apply, smul_eq_mul, map_mul, map_prod, map_natCast, e]
  field_simp [d J, d Jᶜ]

end ArtinSoluble.L.Purity₂.Tr
