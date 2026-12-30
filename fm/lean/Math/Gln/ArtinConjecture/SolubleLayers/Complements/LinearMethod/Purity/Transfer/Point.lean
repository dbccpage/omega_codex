import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SliceTransfer.ClassicalPoint
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Model.Main
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Transfer.Defs
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Transfer.Neighbourhood
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Purity₂.Tr
open SliceTheory Filter Function
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] {D : Setting p}
  {X : R.Slice D.toR} {σ κ G : Type} [Fintype κ] [DecidableEq κ] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}

attribute [local instance 100000] Ring.toIntAlgebra

variable [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p} {y : Fam.Pt p X.Λ} {ι : y.C.WW →+* C}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fam.IsIso D.B] {P : Mod.Point V 𝔏 ι} {Q : Finset D.Probe} {T : SliceModulus D}
  (s : (ArtinSoluble.G.Can.BundledLayer.K D.toR).Splits Q) {𝒯 : Fam.Tower D X.Λ} {χ₁ : Chars (Cl D.K.toSubgroup T.S) C} (half : IsHalf χ₁)

include half

theorem site_thru (hM : (Meas.of 𝒯 V).Laws) (at_ : P.IsAt 𝒯 (Z.reached_K _)) (w : P.Wide D.K.toSubgroup T.S) :
    (site P T s).Thru (χ₁ ∘ cl D.K.toSubgroup T.S) where
  twist := by
    change P.Twist P.K T.S _
    rw [P.K_eq]
    refine ⟨P.admissible_K, T.lv.level, P.S₀_eq ▸ ramifiedPlaces_subset_modulus T, w, fun a x b z => ?_, continuousOn_iff_continuous_restrict.2 ?_, fun g _ _ => Chars.norm_sub_one_lt χ₁ _, fun w n g m k => ?_⟩
    · simp only [comp_apply, cl_of_mem x, cl_of_mem z, cl_of_mem (mul_mem x z), ← map_mul]; rfl
    · exact (χ₁.comp (toCl _ _)).continuous.congr fun g => congrArg χ₁ (cl_of_mem g.2).symm
    · rw [comp_apply, cl_of_mem k, toCl_inertia n m, map_one]
  root := by
    rintro _ ⟨q, g, m, rfl⟩
    replace m : g ∈ D.K := P.K_eq ▸ m
    have n : PlaceAboveAuxiliaryPrime.w (q.1, ⟨g, m⟩) ∉ D.pR := fun h => PlaceAboveAuxiliaryPrime.notMem _ T (ramifiedPlaces_subset_modulus T h)
    obtain ⟨G, e, -⟩ := SliceEulerFactors.probe hM .K (q.1, ⟨g, m⟩)
    replace e : (𝒯.fam _ (Z.reached_K _)).H (PlaceAboveAuxiliaryPrime.w (q.1, ⟨g, m⟩)) = (1 - .X) * G := by first | exact e | simpa [Meas.of, n] using e
    change ((P.H P.K (PlaceAboveAuxiliaryPrime.w (q.1, ⟨g, m⟩))).map ι).eval (χ₁ (cl _ _ (g * q.1.φ * g⁻¹)) : C) = 0
    rw [P.K_eq, at_.euler _ n, System.cl_conj m, cl_of_mem q.1.isDeep.isFrob.1, half, D.sqrtEps_eq_one (by have := q.1.isDeep; change eps p q.1.φ = 1; exact this.deep.2 ⟨this.isFrob.mem_D, this.isFrob.1⟩)]
    erw [e]; simp

theorem shows_leadingForm {N} (gv : Gives T Q N) {γ} (hγ : (Fam.edge D.B D.K T.S).IsHom E γ) (one : ∀ q ∈ Q, γ (cl D.K T.S q.φ) = 1) {L : Fld D} (l : N ≤ L.U)
    (at_ : P.IsAt 𝒯 L.z) (w : P.Wide L.U.toSubgroup T.S) {W : κ → PlaceAboveAuxiliaryPrime D} {π} (o : Above D.K L.U (lnK Q) W π)
    (th : ∀ t, ((Meas.of 𝒯 V).sys t false L).Thru ((Pt.tw (X := X) ⟨T, Edge.map hγ (.id X.Λ)⟩).res L.le_K) fun i => (W i).mark L.U) :
    ShowsNear P s L.U N γ χ₁ W fun t J => E.spec y.f (ld (Meas.of 𝒯 V) L ⟨T, Edge.map hγ (.id X.Λ)⟩ W t J) := by
  refine showsNear P s hγ one χ₁ gv l at_.ok w o fun t U sub hU => ?_
  have hι := (P.mv at_.ok false).point
  obtain ⟨c, e, hc⟩ := (th t).expands (T := U) sub fun i => hU.ge (.inr (Set.mem_iUnion.2 ⟨i, Place.mem_prime_self _ _⟩))
  obtain ⟨k, tw⟩ := Fam.AtAux.spec_twist (E := Fam.edge D.B L.U U.S) y.f _ (Fam.CentralTwist.half_mem D X.Λ L.le_K U.S) (𝒯.Θ L.z V false U.S t)
  have pR := (ramifiedPlaces_subset_modulus T).trans sub
  rw [at_.theta _ _ pR] at tw
  have ov := ((P.mv at_.ok false).hasΘ U.S (P.wide at_.ok U.level pR (P.wide_mono w at_.ok at_.ok le_rfl sub))).2 t
  refine ⟨_, fun J => Edge.spec _ y.f (c J), Edge.isOver_twist _ _ k ov, Edge.val_twist _ hι _ k _ ((toCl_surjective _ _).forall.2 fun g => ?_) ov,
    tw.symm.trans ((congrArg _ e).trans ?_), fun J => ?_⟩
  · obtain ⟨M, b⟩ := hι.bdd
    refine (padic_eq ((ι.comp y.f).comp (algebraMap _ _)) (fun _ => b _) _).trans ((half ⟨g, L.le_K g.2⟩).symm.trans ?_)
    simp [← cl_coe, Cl.map_cl _ _ g.2]
  · simp [Expansion.form, Expansion.mono]
  · rw [← Edge.spec_map, ← Edge.spec_map]
    replace hc := (congrArg (Edge.map hγ (.id X.Λ)) (SliceEulerFactors.down_down (B := D.B) (T := T.lv) (T' := T.lv.res L.le_K) (T'' := U) L.le_K le_rfl subset_rfl sub (c J))).symm.trans (hc J)
    erw [hc, show U.S \ _ = ∅ from Set.diff_eq_empty.2 hU.le]
    simp [ld, KuriharaNumbers.Sys.eul, System.eul]

end ArtinSoluble.L.Purity₂.Tr
