import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Statement
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData

noncomputable section

namespace ArtinSoluble.Z

open Polynomial Ultra

variable {p : ℕ} [Fact p.Prime] {B : Base p} {D : R.Setting p} {L : LimitField p}

theorem Reached.le (h : Reached D L) : L ≤ D.K := by
  obtain ⟨h, -⟩ := h
  induction h with
  | refl => exact le_rfl
  | tail _ s ih => exact le_trans s.1.le ih

variable (D) in
def eta (b : Bool) (h : L ≤ D.K) : L.toSubgroup →ₜ* ℤ_[p]ˣ where
  toMonoidHom := (D.sqrtEps * D.branch ℤ_[p] b).comp (Subgroup.inclusion h)
  continuous_toFun := by
    refine Continuous.comp (g := D.sqrtEps * D.branch ℤ_[p] b)
      ((Continuous.of_coeHom_comp (f := D.sqrtEps) D.sqrtEps_spec.2.2).mul ?_) (continuous_inclusion h)
    refine continuous_of_continuousAt_one (D.branch ℤ_[p] b) (Filter.EventuallyEq.continuousAt (y := 1) ?_)
    filter_upwards [(D.Kω.isOpen.preimage continuous_subtype_val).mem_nhds (x := (1 : D.GK)) (one_mem D.Kω)] with g hg
    ext; cases b <;> simp [(D.mem_Kω.1 hg).2]

def Family.EulerDvd {A : Type} [CommRing A] (X : Family B L A) (w : Place p) (τ φ : L.toSubgroup) (δ : A) (P : A[X]) :
    Prop :=
  ∀ x ∈ X.pts, ∀ (S : Set (Place p)) (η : L.toSubgroup →* Ultra ℂ_[p]), IsLevel L S → IsLocallyConstant η → UnrOut S η →
    x δ * η τ = 1 → ∃ (S' : _) (η' : _) (π' : ℕ → Form) (v : _) (Q : (Ultra ℂ_[p])[X]), IsSetSeq S S' ∧ IsFnSeq η η' ∧
      (∀ᶠ m in NatHyperfilter, IsChar (X.π x m).G (S' m) (η' m) ∧ (X.π x m).IsTwist B.ι (η' m) (π' m) ∧ (π' m).N = X.N) ∧
      Place.ofSeq p v ∈ w.prime L ∧ (∀ i, ‖Q.coeff i‖ ≤ 1) ∧
      ∀ i, HasLim (fun m => ((π' m).H B.ι (v m)).coeff i) (((P.map x).comp (C (η φ) * .X) * Q).coeff i)

variable (B) in
structure Imports (X : R.Slice D) extends Tower B D X.Λ where
  H_eq : X.H = (fam _ (reached_K D)).H
  LayerObject_eq_family : ∀ (L : D.Layer) (h : Reached D L.U), X.HL L = (fam _ h).H
  Θ_eq : ∀ t b S, X.Θ t b S = (fam _ (reached_K D)).meas t S (eta D b le_rfl) (toCl _ S)
  ΘL_eq : ∀ t (L : D.Layer) (h : Reached D L.U) S, X.ΘL t L S = (fam _ h).meas t S (eta D false h.le) (toCl _ S)
  eight_dvd : 8 ∣ D.K.toSubgroup.index
  plus : ∀ (q : Marked p) (hq : q.IsOver D.K), q.w ∈ D.R →
    (fam _ (reached_K D)).EulerDvd q.w ⟨q.τ, hq.isTau.1.2⟩ ⟨q.φ, hq.isFrob.1⟩ 1 (X.Hplus q)
  minus : ∀ (q : Marked p) (hq : q.IsOver D.K), q.w ∈ D.R →
    (fam _ (reached_K D)).EulerDvd q.w ⟨q.τ, hq.isTau.1.2⟩ ⟨q.φ, hq.isFrob.1⟩ (X.δ q) (X.Hminus q)
  clean : ∀ (L : D.Layer) (h : Reached D L.U), L.Clean X.n → (fam _ h).EulerAt D.R ∧
    ∀ q : Marked p, q.IsOver D.K → q.w ∈ D.R → ∃ k : ℕ, ∃ P Q,
      RootsPow (q.w.resDeg L.U / q.w.resDeg D.K) (X.Hplus q) P ∧ RootsPow (q.w.resDeg L.U / q.w.resDeg D.K) (X.Hminus q) Q ∧
      (fam _ h).H q.w = P * Q.comp (C (X.δ q ^ k) * .X)
  axis : ∀ (q : Marked p) (hq : q.IsOver D.K), q.w ∈ D.R →
    (X.Hplus q * X.Hminus q).map (Ideal.Quotient.mk X.𝔓) = (X.V ⟨q.φ, hq.isFrob.1⟩).charpolyRev

end ArtinSoluble.Z
