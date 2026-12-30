import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.FrobeniusLift
import Gln.AnabelianGeometry.Foundations.Valuations.Conjugacy.Transitivity

noncomputable section

namespace PadicSections
namespace G

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap Polynomial

namespace ConverseTheoremConjugation

open CapConvA CapConvB CapConvC CapConvD

theorem tr_conj {H : Type} [Group H] {n : ℕ} (r : H →* GL (Fin n) ℂ) (a b : H) :
    tr r (a * b * a⁻¹) = tr r b := by
  unfold tr
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm,
    ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

variable {K : Type} [Field K] {p : ℕ} {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L]
  [Algebra L A] {L0 : Type} [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A]
  {T : IntermediateField L A}

theorem conj_R [Fact p.Prime] [CharP (HE.Cl K) p] [IsGalois L T] (pi : L →+* HE.Cl K)
    (x : ValuationSubring (HE.Cl K) → HPlace (kF (K := K) p) L) (u : ValuationSubring (HE.Cl K))
    (hbu : ∀ y : L, y ∈ (x u).1 ↔ pi y ∈ u)
    (hcu : ∀ f ∈ ConstantFixingSubgroup₂ (K := K) (p := p) L0 T, ∀ V : ValuationSubring T, V ≠ ⊤ →
      (∀ y : L, algebraMap L T y ∈ V ↔ y ∈ (x u).1) → (∀ t, f t ∈ V ↔ t ∈ V) → f = 1)
    (om : TowerAutomorphismGroup L0 T) (g : HE.GK K) (hom : ∀ t, pe pi (om t) = g (pe pi t)) (homL : LiftsOnConstants (K := K) (p := p) om g)
    (n : ℕ) (e : TowerAutomorphismGroup L0 T) (hq : (g, e) ∈ FrobeniusLiftPairs (K := K) (p := p) L0 T x u n) :
    IsConjBySubgroup (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) om e := by
  obtain ⟨hFr, hLe, V, hVne, hVx, hVe⟩ := hq
  let V' : ValuationSubring T := u.comap (pe pi)
  have hV'x : ∀ y : L, algebraMap L T y ∈ V' ↔ y ∈ (x u).1 := fun y => by
    show pe pi (algebraMap L T y) ∈ u ↔ _
    rw [pe_algebraMap, hbu]
  have hV'om : ∀ t, om t ∈ V' ↔ t ∈ V' := fun t => by
    show pe pi (om t) ∈ u ↔ pe pi t ∈ u
    rw [hom]; exact hFr.2.1 _
  have hcomap : V'.comap (algebraMap L T) = V.comap (algebraMap L T) := by
    ext y
    show algebraMap L T y ∈ V' ↔ algebraMap L T y ∈ V
    exact (hV'x y).trans (hVx y).symm
  obtain ⟨ρ, hρ⟩ := ValConjTrans.trans V' V hcomap
  let ρ0 : TowerAutomorphismGroup L0 T := ρ.restrictScalars L0
  have hρ0 : ρ0 ∈ ConstantFixingSubgroup₂ (K := K) (p := p) L0 T := fun c => ρ.commutes (algebraMap (kF (K := K) p) L c)
  have hV'ne : V' ≠ ⊤ := by
    intro h
    apply hVne
    ext b
    rw [← hρ b, h]
    simp
  let e' : TowerAutomorphismGroup L0 T := ρ0 * e * ρ0⁻¹
  have he'L : LiftsOnConstants (K := K) (p := p) e' g :=
    lf_mul_right (lf_mul_left hLe hρ0) (inv_mem hρ0)
  have he'V : ∀ t, e' t ∈ V' ↔ t ∈ V' := fun t => by
    show ρ (e (ρ.symm t)) ∈ V' ↔ t ∈ V'
    rw [hρ, hVe, ← hρ, ρ.apply_symm_apply]
  have hd := hcu (e'⁻¹ * om) (liftsOnConstants_inv_mul he'L homL) V' hV'ne hV'x (fun t => by
    show e'.symm (om t) ∈ V' ↔ t ∈ V'
    constructor
    · intro h
      have := (he'V (e'.symm (om t))).2 h
      rw [e'.apply_symm_apply, hV'om] at this
      exact this
    · intro h
      apply (he'V _).1
      rw [e'.apply_symm_apply, hV'om]
      exact h)
  have hom' : om = e' := by
    have := congrArg (e' * ·) hd
    simpa using this
  refine ⟨ρ0⁻¹, inv_mem hρ0, ?_⟩
  rw [hom']
  show ρ0⁻¹ * (ρ0 * e * ρ0⁻¹) * ρ0⁻¹⁻¹ = e
  group

theorem artin_of_continuous_lift [Fact p.Prime] [CharP (HE.Cl K) p] (om : HE.GK K →* TowerAutomorphismGroup L0 T) (hcont : Continuous om)
    (hLf : ∀ g, LiftsOnConstants (K := K) (p := p) (om g) g) (F0 : Subgroup (TowerAutomorphismGroup L0 T))
    (h1 : F0 ≤ ConstantFixingSubgroup₂ (K := K) (p := p) L0 T)
    (h2 : IsOpen ((F0.subgroupOf (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) : Subgroup (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T)) :
        Set (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T)))
    (h3 : F0.Normal)
    (h4 : ∀ U : Subgroup (TowerAutomorphismGroup L0 T), IsOpen (U : Set (TowerAutomorphismGroup L0 T)) → (GeometricGaloisSubgroup₅ K p).map om ≤ U → F0 ≤ U)
    (R : Set (HE.GK K × TowerAutomorphismGroup L0 T)) (hR : ∀ q ∈ R, IsConjBySubgroup (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) (om q.1) q.2) :
    ArtinConditionConstantRelation (K := K) (p := p) L0 T R F0 := by
  refine ⟨h1, h2, h3, ?_⟩
  intro E' hE' hFE' G' hG' V
  have hmem : ∀ g ∈ G', om g ∈ E' := by
    intro g hg
    have hg' : g ∈ (G' : Set (HE.GK K)) := hg
    rw [hG'] at hg'
    obtain ⟨e, he, hLe⟩ := hg'
    have hd := liftsOnConstants_inv_mul hLe (hLf g)
    have := E'.mul_mem he (hFE' hd)
    rwa [mul_inv_cancel_left] at this
  let φ : G' →* E' := (om.comp G'.subtype).codRestrict E' (fun g => hmem g g.2)
  have hφc : Continuous φ := (hcont.comp continuous_subtype_val).subtype_mk _
  let rh : OpenKernelComplexRep G' := ⟨V.n, V.r.comp φ, by
    rw [← MonoidHom.comap_ker]
    exact V.isOpen_ker.preimage hφc⟩
  refine ⟨rh, ?_, ?_⟩
  · intro q hq hg
    obtain ⟨f, hf, hfe⟩ := hR q hq
    have hfE : f ∈ E' := hFE' hf
    have heE : q.2 ∈ E' := by
      rw [← hfe]
      exact E'.mul_mem (E'.mul_mem hfE (hmem _ hg)) (E'.inv_mem hfE)
    unfold trOn
    rw [dif_pos heE]
    have : (⟨q.2, heE⟩ : E') = ⟨f, hfE⟩ * φ ⟨q.1, hg⟩ * ⟨f, hfE⟩⁻¹ := Subtype.ext hfe.symm
    rw [this, tr_conj]
    rfl
  · intro hNo v hv
    apply hNo v
    let U : Subgroup (TowerAutomorphismGroup L0 T) :=
      { carrier := {z | ∃ hz : z ∈ E', ((V.r ⟨z, hz⟩ : GL (Fin V.n) ℂ) : Matrix (Fin V.n) (Fin V.n) ℂ).mulVec v = v}
        mul_mem' := by
          rintro a b ⟨ha, hva⟩ ⟨hb, hvb⟩
          refine ⟨E'.mul_mem ha hb, ?_⟩
          rw [show (⟨a * b, E'.mul_mem ha hb⟩ : E') = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, map_mul, Units.val_mul,
            ← Matrix.mulVec_mulVec, hvb, hva]
        one_mem' := ⟨E'.one_mem, by
          rw [show (⟨1, E'.one_mem⟩ : E') = 1 from rfl, map_one, Units.val_one, Matrix.one_mulVec]⟩
        inv_mem' := by
          rintro a ⟨ha, hva⟩
          refine ⟨E'.inv_mem ha, ?_⟩
          conv_lhs => rw [← hva]
          rw [show (⟨a⁻¹, E'.inv_mem ha⟩ : E') = (⟨a, ha⟩ : E')⁻¹ from rfl, map_inv, Matrix.mulVec_mulVec,
            ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec] }
    have hUo : IsOpen (U : Set (TowerAutomorphismGroup L0 T)) := by
      apply Subgroup.isOpen_of_mem_nhds
      have hS : IsOpen (Subtype.val '' (V.r.ker : Set E')) := hE'.isOpenMap_subtype_val _ V.isOpen_ker
      refine Filter.mem_of_superset (hS.mem_nhds ⟨1, V.r.ker.one_mem, rfl⟩) ?_
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨w.2, ?_⟩
      have hw1 : V.r w = 1 := hw
      rw [show (⟨(w : TowerAutomorphismGroup L0 T), w.2⟩ : E') = w from rfl, hw1, Units.val_one, Matrix.one_mulVec]
    have hHU : (GeometricGaloisSubgroup₅ K p).map om ≤ U := by
      rintro _ ⟨g, hg, rfl⟩
      have hF : om g ∈ ConstantFixingSubgroup₂ (K := K) (p := p) L0 T := by
        intro c
        refine hLf g c c ?_
        have hle : kF (K := K) p ≤ RingHom.eqLocusField (g : HE.Cl K →+* HE.Cl K) (RingHom.id _) :=
          Subfield.closure_le.2 (fun x hx => hg x hx)
        exact (hle c.2).symm
      have hgG : g ∈ G' := by
        have : g ∈ (G' : Set (HE.GK K)) := by rw [hG']; exact ⟨om g, hFE' hF, hLf g⟩
        exact this
      exact ⟨hmem g hgG, hv ⟨g, hgG⟩ hg⟩
    intro s hs
    obtain ⟨hz, hvz⟩ := h4 U hUo hHU hs
    exact hvz

end ConverseTheoremConjugation

theorem capConv_holds : ConverseTheoremForPoints := by
  intro p l g ka K _ _ _ _ _ L A _ _ _ _ L0 _ _ _ _ n S T hS PL x hD pi ha hb hc
  haveI : Fact p.Prime := ⟨hS.pPrime⟩
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  haveI : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  letI : Fintype ka := Fintype.ofFinite ka
  haveI := hS.gal
  haveI := hS.gal0
  refine ⟨CapConvA.eqv_of hD pi ha hb, ?_⟩
  have hfix : ∀ g' ∈ GeometricGaloisSubgroup₅ K p, ∀ y, g' (pi y) = pi y := fun g' hg' y =>
    CapConvC.geometricGaloisSubgroup_fixes_embedding pi hS.gen ha hS.lift hg' y
  obtain ⟨xL, hxL, -⟩ := hS.curve.1.2.1
  haveI := CapConvC.phi_fin (T := T) ka hS.funF pi ⟨xL, hxL⟩ hfix
  obtain ⟨F0, h1, h2, h3, h4⟩ := CapConvD.exists_F0 hS.gen
    ((GeometricGaloisSubgroup₅ K p).map (CapConvB.om pi hS.gen ha hS.lift)) (CapConvC.Phi pi hfix) (fun t ht =>
      (CapConvC.mem_phi pi hfix).2 fun g' hg' => by
        rw [← CapConvB.galoisToTowerHom_spec pi hS.gen ha hS.lift g' t, ht _ ⟨g', hg', rfl⟩])
  refine ⟨F0, ConverseTheoremConjugation.artin_of_continuous_lift (CapConvB.om pi hS.gen ha hS.lift) (CapConvB.continuous_om₄ pi hS.gen ha hS.lift)
    (CapConvB.lf_om pi hS.gen ha hS.lift) F0 h1 h2 h3 h4 _ ?_⟩
  rintro ⟨g0, e0⟩ ⟨u, hu, m, hq⟩
  exact ConverseTheoremConjugation.conj_R pi x u (hb u hu) (hc u hu) _ g0 (CapConvB.galoisToTowerHom_spec pi hS.gen ha hS.lift g0)
    (CapConvB.lf_om pi hS.gen ha hS.lift g0) m e0 hq

end G
end PadicSections
