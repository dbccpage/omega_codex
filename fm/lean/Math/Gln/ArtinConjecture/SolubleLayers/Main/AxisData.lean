import Gln.ArtinConjecture.SolubleLayers.Main.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.GroundFields.ConstructionFromData
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
namespace ArtinSoluble.Main
open R.Construct Filter Pointwise
open DworkFamily.St (Gal)
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B}

variable (Δ) in
structure PartB2 : Prop where
  c1 : Δ.d1.Claims
  c2 : Δ.d2.Claims
  c6 : Δ.d6.Claims
  c7 : Δ.d7.Claims
  c8 : Δ.d8.Claims
  c9 : Δ.d9.Claims
  c11 : ArtinGalois.AutomorphyLiftingGlobalData.Claims11 Δ.d11
  b2_3 : ArtinGalois.Data.LemmaB2_3 Δ.d10
  b2_4 : ArtinGalois.Data.PropB2_4 Δ.d9 Δ.d10

theorem PartB2.inOmega (h : PartB2 Δ) (G : Ground Δ c) : InOmega Δ.d10 G.D.F := by
  obtain ⟨m, t, t0, tm, ht⟩ := G.datumOf.1
  have k : ∀ i ≤ m, Δ.d9.F ≤ t i ∧ t i ≤ Δ.d10.Ω := by
    intro i
    induction i with
    | zero => rw [t0]; exact fun _ => ⟨le_rfl, Δ.d10.hΩ.1⟩
    | succ i ih => exact fun hi => have ⟨a, _, b⟩ := ht i hi; ⟨(ih (by omega)).1.trans b.1, a⟩
  exact ⟨h.c1, h.c9, NumberField.to_finiteDimensional, tm ▸ (k m le_rfl).1, tm ▸ (k m le_rfl).2⟩

theorem PartB2.mem_patchPlaces (h : PartB2 Δ) (G : Ground Δ c) (v : ℕ → QPlace) :
    Place.ofSeq B.p v ∈ patchPlaces Δ.d11 ↔ ∃ i, ∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.Lies (v n).ideal (G.D.q i n) := by
  have H := (h.inOmega G).base
  have := H.fd
  have fs : Z.IsFieldSeq (H.ground.up _ H.ground.K1_le_F).toSubgroup fun _ => Gal Δ.d9.F :=
    Z.toGQ_ofSeq_mem_iff_eventually ⟨Gal Δ.d9.F, FrobeniusInertiaGalois₂.isOpen_Gal _⟩
  obtain ⟨-, -, -, -, -, -, -, -, g, hg, e⟩ := G.datumOf
  have pr := fun g : Δ.d11.gs => fs.prime (fun n => ⟨Δ.d11.q g n, (Δ.d11.frob g g.2 n).1⟩) v
  constructor
  · rintro ⟨γ, s, hs, k⟩
    refine Ultrafilter.eventually_exists_iff.1 ?_
    filter_upwards [(pr γ).1 ⟨s, hs, k⟩, e] with n ⟨σ, h2, hσ⟩ e
    obtain ⟨i, -, hi⟩ := e.2 γ γ.2 σ h2
    exact ⟨i, hσ ▸ hi⟩
  · rintro ⟨i, hi⟩
    obtain ⟨s, k⟩ := (pr ⟨g i, hg i⟩).2 <| by
      filter_upwards [hi, e] with n hi e
      obtain ⟨σ, hσ, k⟩ := e.1 i _ hi
      exact ⟨σ, hσ, QPlace.ext k.symm⟩
    exact ⟨⟨g i, hg i⟩, s, k⟩

theorem Joint.B_R (h : PartB2 Δ) (G : Ground Δ c) : ∃ S, G.Fits S := by
  have H := h.inOmega G
  obtain ⟨-, eω, ec, eM, -, eG, -⟩ := G.initialFamilyOf
  have eE := Δ.base.2.2.2.2
  have eK := G.datumOf.2.1
  have cx := H.cx (s := G.A.c0) G.A.hc0
  have hc : G.A.c0 ∈ H.ground.TotallyRealCompositum :=
    ⟨cx.1, show Δ.d6.c _ = 0 from ec ▸ ((G.A.hMt _).1 (FrobeniusInertiaGalois₂.mem_Gal.2 (G.A.real _ G.A.hc0))).2.1⟩
  let v : QPlace := ⟨G.A.Pv, G.A.hPv.1⟩
  have hv : v.char = B.p := QPlace.char_eq_of_mem Fact.out <| by
    have := G.D.hvv
    rwa [← G.A.hPv.2, Ideal.mem_comap, map_natCast] at this
  have hW : ArtinGalois.Data.IsAbelianProPQuotient₂ (Δ.d2.k ⊔ G.D.F ⊔ Δ.d6.M) Δ.d7.frakKCompositumM G.A.c0 v.ideal G.A.dW G.A.a := by
    have e : G.D.kF ⊔ G.A.M = Δ.d2.k ⊔ G.D.F ⊔ Δ.d6.M := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (_ ⊔ G.A.M), ← InfiniteGalois.fixedField_fixingSubgroup (_ ⊔ Δ.d6.M)]
      congr 1
      ext g
      have : g ∈ FrobeniusInertiaGalois₂.Gal G.D.F → (g ∈ FrobeniusInertiaGalois₂.Gal Δ.d2.k ↔ g ∈ FrobeniusInertiaGalois₂.Gal Δ.d2.E) := fun k =>
        (mem_k (H.gal_le_gal_subfield k)).trans quadChar_eq_one
      change g ∈ FrobeniusInertiaGalois₂.Gal (B.E ⊔ G.D.F ⊔ _) ↔ g ∈ FrobeniusInertiaGalois₂.Gal _
      rw [eM, eE]
      simp only [R.Construct.mem_sup]; tauto
    exact e ▸ eG ▸ G.A.isW
  let S := H.setting h.c6 hc cx.2.2.1 hv hW h.c11
  let u : QPlace := ⟨Δ.d3.P, PadicHodge.Ind.max Δ.d3.hP⟩
  have hu : u.char = B.p := QPlace.char_eq_of_mem Fact.out <| by
    have := Ideal.ext_iff.1 Δ.d3.e0 B.p
    simp only [Ideal.mem_comap, map_natCast] at this
    exact this.1 Δ.d3.o0.2
  have up : Place.ofQ B.p u ∈ pPlaces B.p := (Place.char_ofSeq _).trans (by rw [hu]; rfl)
  let E : ImagQuad B.p := { S.E with
    v := .ofQ B.p u
    v_mem := up
    split := fun x hx => let ⟨v, hv, e⟩ := R.Construct.Ground.exists_v up; H.ground.η_split v hv (e.le ⟨x, hx, rfl⟩) }
  refine ⟨{ S with E := E }, fun g => eE ▸ quadChar_eq_one, ⟨u, rfl, rfl⟩, fun _ => .rfl, fun _ => eK ▸ .rfl,
    fun g => eω ▸ (ω_eq _).symm, fun _ _ => ec ▸ rfl, ?_, h.mem_patchPlaces G, rfl,
    fun g hg h0 i => congrFun (H.setting_ξ h.c6 hc cx.2.2.1 hv hW h.c11 hg h0) i⟩
  exact (H.ground.c_facts (R.Construct.Ground.Lifts.c_eq _)).2.1

theorem PartB2.two_split (h : PartB2 Δ) {Bz : Z.Base B.p} (hB : Bz.Fits) (v : QPlace) (hv : v.char = 2) :
    v.D ≤ Bz.E.toSubgroup := fun g hg => by
  rw [hB.E, Δ.base.2.2.2.2]
  have le : Δ.d2.E ≤ Δ.d2.k' := le_sup_left.trans (le_sup_left.trans le_sup_left)
  exact FrobeniusInertiaGalois₂.mem_Gal.2 fun x hx => h.c2.1 2 (by simp) _ v.isMaximal (hv ▸ v.char_mem) g (v.D_eq.le hg) 1 x (le hx)

end ArtinSoluble.Main
