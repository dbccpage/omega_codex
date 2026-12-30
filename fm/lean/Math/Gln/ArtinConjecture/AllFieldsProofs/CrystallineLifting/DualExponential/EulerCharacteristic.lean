import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.LocalInvariant
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.TatePairingLocalDuality

open Filter Topology

noncomputable section
namespace ArtinAllFieldsProofs.CharacterEulerCharacteristic

open ArtinSoluble ArtinSoluble.P ArtinSoluble.P.DeRhamPeriods₂ ArtinSoluble.P.PadicPeriodWeights
open PadicHodge (Γ Qp epsL)
open ArtinSoluble.Tate (Loc IsTate)

variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {χ : Γ p → (Qp p)ˣ}

theorem euler_dep (ho : IsOpen (H : Set (Γ p))) (hχ : ArtinSoluble.P.IsChar H χ) (ne : ∃ g ∈ H, χ g ≠ epsL g)
    {ι : Type} [Fintype ι] (c : ι → Γ p → Qp p) (hc : ∀ i, c i ∈ ArtinSoluble.P.Z1 H (ArtinSoluble.P.ofChar χ))
    (card : 1 + H.index < Fintype.card ι) :
    ∃ a : ι → Qp p, a ≠ 0 ∧ ∀ g ∈ H, ∑ i, a i * c i g = 0 := by
  obtain ⟨D⟩ := nonempty_dec (p := p)
  obtain ⟨L, h⟩ := D.exists_field ho
  obtain ⟨e, he⟩ := D.exists_equiv ho h
  let E : Chart H := ⟨ho, _, _, e, fun g => by rw [D.eps, he]⟩
  have t : IsTate ℤ_[p] (E.rep hχ) _ := ⟨PadicInt.p_nonunit, fun _ _ =>
    (((continuousOnInFiniteExtension_char E.isOpen hχ).isCont E.isOpen).comp (map_continuous E.e)).congr fun g => (E.rep_apply hχ g).symm, rfl⟩
  have T : ∀ g, (E.rep hχ).tate ℤ_[p] g () () = (epsL / χ : Γ p → (Qp p)ˣ) (E.e g) := fun g => by
    rw [t.apply, Matrix.smul_apply, Matrix.transpose_apply, Chart.rep_apply, map_inv,
      show χ (E.e g)⁻¹.1 = (χ (E.e g))⁻¹ from map_inv (hom hχ) _, ep_padicInt_eq_eps, Algebra.smul_def, ← E.eps, Pi.div_apply,
      div_eq_mul_inv, Units.val_mul]
  obtain ⟨fd, fr⟩ := t.finrank_contCocycles
  have inv : ((E.rep hχ).tate ℤ_[p]).lin.invariants = ⊥ := by
    refine eq_bot_iff.2 fun x hx => ?_
    obtain ⟨g, hg, n⟩ := ne
    have k := congrFun (hx (E.e.symm ⟨g, hg⟩)) ()
    generalize (E.rep hχ).tate ℤ_[p] = r at T k
    simp [Matrix.mulVec, dotProduct, T] at k
    refine funext fun _ => by_contra fun x0 => n (Units.ext ?_)
    have q := mul_right_cancel₀ x0 (k.trans (one_mul _).symm)
    exact ((div_eq_one_iff_eq (χ g).ne_zero).1 q).symm
  have pd : Dual.pDeg E.K.toSubgroup E.w = H.index := by
    have mem : Place.ofQ p D.v ∈ pPlaces p := (Place.char_ofSeq _).trans (by rw [D.char]; rfl)
    have cm : L.toSubgroup.comap D.d.toMonoidHom = H := SetLike.ext h
    refine (if_pos mem).trans ((congrArg L.toSubgroup.relIndex D.range.symm).trans ?_)
    rw [← Subgroup.index_comap, cm]
  let v : ι → contCocycles ℤ_[p] (E.rep hχ).lin ∅ := fun i => ⟨fun g _ => c i (E.e g),
    (cocycle_unit _ _).2 ⟨fun a b => by
      rw [Chart.rep_apply, map_mul]; exact (mem_cocycles_ofChar_iff.1 (hc i)).1 _ (E.e a).2 _ (E.e b).2,
      ((continuousOnInFiniteExtension_cocycle E.isOpen hχ (hc i)).isCont E.isOpen).comp (map_continuous E.e)⟩⟩
  have dep : ¬ LinearIndependent (Qp p) v := fun li => by
    have k := li.fintype_card_le_finrank
    rw [fr, inv, finrank_bot, pd, Fintype.card_unit] at k
    omega
  obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.1 dep
  refine ⟨a, fun q => hi (congrFun q i), fun g hg => ?_⟩
  have k := congrFun (congrFun (congrArg Subtype.val ha) (E.e.symm ⟨g, hg⟩)) ()
  simpa [v, Finset.sum_apply] using k

end ArtinAllFieldsProofs.CharacterEulerCharacteristic
