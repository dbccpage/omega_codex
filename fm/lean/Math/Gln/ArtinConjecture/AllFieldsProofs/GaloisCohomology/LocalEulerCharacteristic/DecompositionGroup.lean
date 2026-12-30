import Gln.ArtinConjecture.AllFieldsProofs.Statements.LocalEulerCharacteristic.FiniteAndLimit
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.PoitouTate
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.TateEulerCharacteristic
namespace ArtinGaloisProofs.FiniteEulerCharacteristic
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem oneCoboundary_sub_equivalence {G N : Type} [Group G] [AddCommGroup N] (σ : G → N →+ N) (H : Subgroup G) (C : Set (G → N)) :
    Equivalence fun x y : C => ArtinSoluble.PoitouTate₃.OneCoboundary σ H (x.1 - y.1) where
  refl x := ⟨0, fun a _ => by simp⟩
  symm := fun ⟨m, hm⟩ => ⟨-m, fun a ha => by
    have := hm a ha
    simp only [Pi.sub_apply] at this ⊢
    rw [map_neg, ← neg_sub, this]; abel⟩
  trans := fun ⟨m, hm⟩ ⟨m', hm'⟩ => ⟨m + m', fun a ha => by
    have h1 := hm a ha
    have h2 := hm' a ha
    simp only [Pi.sub_apply] at h1 h2 ⊢
    rw [map_add, show _ = _ from (sub_add_sub_cancel _ _ _).symm, h1, h2]; abel⟩

theorem exists_emb : Nonempty (ArtinSoluble.Qb →+* Qp p) :=
  ⟨(IsAlgClosed.lift (M := Qp p) (R := ℚ) (S := ArtinSoluble.Qb)).toRingHom⟩

structure Emb (r : Γ p →* ArtinSoluble.GQ) (v : ArtinSoluble.QPlace) : Prop where
  inj : Function.Injective r
  cont : Continuous r
  range : ∀ g, g ∈ v.D ↔ ∃ s, r s = g
  char : v.char = p
  eps : ∀ s, ArtinSoluble.PoitouTate₃.ratCyclotomicCharacter p (r s) = cyclotomicCharPadicInt₄ p s

theorem eps_res (j : ArtinSoluble.Qb →+* Qp p) (g : Γ p) : ArtinSoluble.PoitouTate₃.ratCyclotomicCharacter p (res j g) = cyclotomicCharPadicInt₄ p g := by
  have h := (PadicHodge.trans p).eps j g
  apply Units.ext
  apply Subtype.ext
  apply (algebraMap ℚ_[p] (Qp p)).injective
  refine h.trans ?_
  show algebraMap ℤ_[p] (Qp p) (cyclotomicCharacter (Qp p) p g.toRingEquiv : ℤ_[p]) = _
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
  rfl

theorem exists_emb' : ∃ (r : Γ p →* ArtinSoluble.GQ) (v : ArtinSoluble.QPlace), Emb r v := by
  obtain ⟨j⟩ := exists_emb (p := p)
  obtain ⟨P, hP, hp, hj⟩ := (PadicHodge.trans p).ind j
  refine ⟨res j, ⟨P, hP⟩, ((PadicHodge.trans p).inj j).1, ((PadicHodge.trans p).inj j).2.1, fun g => ?_,
    ArtinSoluble.QPlace.char_eq_of_mem (Fact.out) hp, eps_res j⟩
  rw [ArtinSoluble.QPlace.D_eq]
  change g ∈ CharactersWithLocalConditions.Dec P ↔ _
  rw [← (PadicHodge.trans p).range P j hj]
  rfl

variable {r : Γ p →* ArtinSoluble.GQ} {v : ArtinSoluble.QPlace}

theorem Emb.ind (e : Emb r v) : IsInducing r := (e.cont.isClosedEmbedding e.inj).isInducing

theorem exists_U (e : Emb r v) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) :
    ∃ U : Subgroup ArtinSoluble.GQ, IsOpen (U : Set ArtinSoluble.GQ) ∧ ∀ s, r s ∈ U ↔ s ∈ H := by
  obtain ⟨V, hV, hVH⟩ := e.ind.isOpen_iff.1 hH
  have h1 : (1 : ArtinSoluble.GQ) ∈ V := by
    have : (1 : Γ p) ∈ (H : Set (Γ p)) := H.one_mem
    rw [← hVH] at this
    simpa using this
  obtain ⟨N, hN⟩ := ArtinSoluble.LocEuler.exists_normal (G := ArtinSoluble.GQ) (P := (· ∈ V)) (hV.mem_nhds h1)
  let π := QuotientGroup.mk' (N : Subgroup ArtinSoluble.GQ)
  refine ⟨(H.map (π.comp r)).comap π, ?_, fun s => ⟨fun hs => ?_, fun hs => ⟨s, hs, rfl⟩⟩⟩
  · refine Subgroup.isOpen_mono (H₁ := (N : Subgroup ArtinSoluble.GQ)) (fun x hx => ⟨1, H.one_mem, ?_⟩) N.isOpen'
    simp only [map_one]
    exact ((QuotientGroup.eq_one_iff x).2 hx).symm
  · obtain ⟨t, ht, he⟩ := hs
    have h2 : r (t⁻¹ * s) ∈ (N : Subgroup ArtinSoluble.GQ) := by
      rw [map_mul, map_inv]
      exact QuotientGroup.eq.1 he
    have h3 : t⁻¹ * s ∈ (H : Set (Γ p)) := by
      rw [← hVH]
      exact hN _ h2
    simpa using H.mul_mem ht h3

theorem relIndex_eq (e : Emb r v) {H : Subgroup (Γ p)} {U : Subgroup ArtinSoluble.GQ} (hU : ∀ s, r s ∈ U ↔ s ∈ H) :
    U.relIndex v.D = H.index := by
  let f : Γ p →* v.D := r.codRestrict v.D fun s => (e.range _).2 ⟨s, rfl⟩
  have hf : Function.Surjective f := fun ⟨g, hg⟩ =>
    let ⟨s, hs⟩ := (e.range g).1 hg
    ⟨s, Subtype.ext hs⟩
  have hc : (U.subgroupOf v.D).comap f = H := by
    ext s
    simp only [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
    exact hU s
  calc U.relIndex v.D = ((U.subgroupOf v.D).comap f).index := (Subgroup.index_comap_of_surjective _ hf).symm
    _ = H.index := by rw [hc]

theorem onto (e : Emb r v) {H : Subgroup (Γ p)} {U : Subgroup ArtinSoluble.GQ} (hU : ∀ s, r s ∈ U ↔ s ∈ H) :
    ArtinSoluble.LocEuler.Onto (r.comp H.subtype) (v.D ⊓ U) := by
  refine ⟨e.ind.comp IsInducing.subtypeVal, fun {P} => ⟨fun h k => h _ ⟨(e.range _).2 ⟨k, rfl⟩, (hU k).2 k.2⟩,
    fun h g hg => ?_⟩⟩
  obtain ⟨s, rfl⟩ := (e.range g).1 hg.1
  exact h ⟨s, (hU s).1 hg.2⟩

end
end ArtinGaloisProofs.FiniteEulerCharacteristic
