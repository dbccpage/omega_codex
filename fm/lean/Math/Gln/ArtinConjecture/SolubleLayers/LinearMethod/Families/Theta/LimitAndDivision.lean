import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.GlobalTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.Approximation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.Limits
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.FamilyDivisibility
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.Values
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
noncomputable section
namespace ArtinSoluble.L.Fam
open IsLocalRing Filter Ultra Topology
open Z (Form IsFieldSeq IsSetSeq)
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {V : Values B W} {L L₁ : LimitField p}
  [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {S T : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] {A A₁ : Type}
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [PComplete p A₁] [IsAdicComplete (maximalIdeal A₁) A₁] {ν : Ch L}

theorem Approx.one {st : ℕ → Stage B ν S} {π S₀ C bnd s} (ap : Approx W st S₀) (big : ∀ᶠ m in NatHyperfilter, (st m).Big bnd) (one : V.One bnd s ν S)
    (hπ : IsLim B W L π S₀ C) (hC : ∀ g, (ν g : ℂ_[p]) ∈ C.Br) :
    ∃ (Θs : ℕ → (edge B L S).𝔸 C.Br) (Θ P : _), IsLimit _ Θs Θ ∧ (edge B L S).Far P ∧
      ∀ᶠ m in NatHyperfilter, (Θs m).IsOver ∧ ∀ n δ, P n δ → (st m).Takes V s (π m) (Θs m) n δ := by
  obtain ⟨e, tor⟩ := hπ.toral
  obtain ⟨c, d, P, far, h⟩ := one _ e C hπ.isFix_cen hC
  obtain ⟨S', hS⟩ := hπ.field.exists_setSeq hπ.level.1
  have unr : ∀ᶠ m in NatHyperfilter, ∀ v ∉ S' m, (π m).Unr v ∧ ∀ i, ((π m).H B.ι v).coeff i ∈ C.IntegersInComplexPadic :=
    Z.los_eventually_forall fun v h => (hπ.unr v ((hS.not_mem v).2 h)).and (hπ.rat v ((hS.not_mem v).2 h))
  have : ∀ᶠ m in NatHyperfilter, ∃ Θ : (edge B L S).𝔸 C.Br, Θ.Over c d ∧ ∀ n δ, P n δ → (st m).Takes V s (π m) Θ n δ := by
    filter_upwards [big, ap.field.unique hπ.field, hπ.basic, ap.cen _ _ _ hπ, tor, isLev_seq hπ.level ap.field hS,
      eventually_all.2 fun t => (hS.not_mem _).1 (ap.q_out t), unr] with m using h (st m) (π m) (S' m)
  obtain ⟨Θs, k⟩ := this.choice
  obtain ⟨Θ, l⟩ := exists_isLimit (k.mono fun _ h => h.1)
  exact ⟨Θs, Θ, P, l, far, k.mono fun _ h => ⟨h.1.isOver, h.2⟩⟩

theorem Approx.isTheta {st : ℕ → Stage B ν S} {π S₀ s} (ap : Approx W st S₀) (hV : V.IsNormalisedByLocalModel) (hν : IsFix ν) (y : Pt p A)
    (hπ : IsLim B W L π S₀ y.C) {Q : Polynomial A} (h0 : Q.coeff 0 = 1)
    (aux : ∀ χ, HasLim (fun m => (st m).aux (π m) χ) (Q.eval₂ y.x (algebraMap ℂ_[p] _ (χ (edge B L S).γ))))
    {Θs Θ P} (l : IsLimit (edge B L S) Θs (Edge.spec _ y.f (eul _ Q (edge B L S).γ * Θ))) (far : (edge B L S).Far P)
    (tk : ∀ᶠ m in NatHyperfilter, ∀ n δ, P n δ → (st m).Takes V s (π m) (Θs m) n δ) : V.IsTheta y.x π ν S s Θ := by
  have o₁ : OverAt _ y.x (eul (edge B L S) Q (edge B L S).γ) := y.overAt_of_isOver (Bdry.isOver_algebraMap _)
  have o := o₁.of_unit_mul (isUnit_eul h0) (y.overAt_iff.2 l.isOver)
  have near : ∀ᶠ χ in (edge B L S).near ℂ_[p], ∀ a : ℕ → ℂ_[p],
      (∀ᶠ m in NatHyperfilter, (edge B L S).val y.C.Br.subtype (Θs m) χ = (st m).aux (π m) χ * a m) → HasLim a (valAt _ y.x Θ χ) := by
    filter_upwards [l.hasLim, y.valAt_eq (o₁.mul o), o₁.valAt_mul o, o₁.valAt_ne_zero (isUnit_eul h0), y.valAt_eul Q (edge B L S).γ]
      with χ l e₁ e₂ ne e₃ a h
    have aux := aux χ
    rw [← e₁, e₂] at l
    rw [← e₃] at aux
    have := (aux.inv ne).mul (l.congr h)
    rw [inv_mul_cancel_left₀ ne] at this
    exact this.congr ((aux.tendsto_norm.eventually_ne (norm_ne_zero_iff.2 ne)).mono fun m h => inv_mul_cancel_left₀ (norm_ne_zero_iff.1 h) _)
  refine ⟨o, (far.and ((far_of_near near).and (hV.scal_ne_zero s hπ.isFix_cen hν))).mono fun n δ _ ⟨hP, near, ne⟩ z cr => ?_⟩
  have ne := ne z cr
  obtain ⟨χ', k, lift, cr⟩ := cr
  rw [hπ.hasL_iff_hasLim lift ap.level, Algebra.smul_def]
  refine ((HasLim.const _).mul (near z (fun m => NormalizedLValue B (V.per s) (twist B (π m) (χ' m)) (st m).T /
    V.scal s (Fam.cen B L π) n (tw ν ((edge B L S).θ z n * δ))) ?_)).congr (.of_forall fun m => mul_div_cancel₀ _ ne)
  filter_upwards [tk, ap.lift _ _ _ lift, lift.alg _ ap.field, ap.field.unique hπ.field, ap.cen _ _ _ hπ] with m tk e w g c
  rw [tk n δ hP z ⟨e.1, k, w.congr e.2, cr⟩, Stage.target, mul_div_assoc, twist_congr (e.2.mono g.le)]
  simp only [c, Values.scal]

end ArtinSoluble.L.Fam
