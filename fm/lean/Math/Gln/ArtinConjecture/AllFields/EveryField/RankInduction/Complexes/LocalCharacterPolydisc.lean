import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.Coordinates
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.TopologicalGenerators
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Fr
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem exists_char {B : Type} [CommRing B] [IsCNL B] (hp : (p : B) ∈ maximalIdeal B) {m : ℕ} (x : Fin m → B) (h : ∀ i, x i ∈ maximalIdeal B) :
    ∃ χ : Multiplicative (Fin m → ℤ_[p]) →* Bˣ, (∀ a, (χ a).1 - 1 ∈ maximalIdeal B) ∧ ∀ i, χ (.ofAdd (Pi.single i 1)) = 1 + x i := by
  have : PComplete p B := .of_mem _ hp
  have : IsLocalHom (algebraMap B B) := ⟨fun _ => id⟩
  obtain ⟨c, hc⟩ := Iwasawa.exists_coords (A := B) (.refl (Multiplicative (Fin m → ℤ_[p])))
  obtain ⟨e, he⟩ := Ser.exists_equiv (O := B) (σ := Fin m)
  obtain ⟨f, hf⟩ := AnalyticLocalRing.ex (O := B) x h
  have := (Ser.isLocalHom_iff f).2 fun i => hf i ▸ h i
  refine ⟨MonoidHom.toHomUnits ⟨⟨fun a => f (e.symm (c (Iwasawa.of B a))), by simp⟩, by simp⟩, fun a u => ?_, fun i => ?_⟩
  · have u : IsUnit (f (e.symm (c (Iwasawa.of B a - 1)))) := by simpa only [map_sub, map_one] using! u
    simpa using (((u.of_map f _).map e).map c.symm).map (Iwasawa.aug B _)
  · exact (congrArg (fun z => f (e.symm z)) (hc i)).trans (by simp [← he, hf, add_comm])

structure IsBasis {v : F.Prime} {m : ℕ} (g : Fin m → Dec v) : Prop where
  ex : ∀ {B : Type} [CommRing B] [IsCNL B], (p : B) ∈ maximalIdeal B → ∀ x : Fin m → B, (∀ i, x i ∈ maximalIdeal B) → ∃ χ : v.H →* Bˣ,
    (∀ a, (χ a).1 - 1 ∈ maximalIdeal B) ∧ (IsChar fun a : Dec v => (χ (cl _ _ a.1.1)).1) ∧ ∀ i, χ (cl _ _ (g i).1.1) = 1 + x i
  ext : ∀ {B : Type} [CommRing B] [IsNoetherianRing B] {δ δ' : Dec v → B}, IsChar δ → IsChar δ' → (∀ i, δ (g i) = δ' (g i)) → ∀ a, δ a = δ' a

theorem exists_basis (v : F.Prime) : ∃ (m : ℕ) (g : Fin m → Dec v), IsBasis g := by
  obtain ⟨m, e, he⟩ := IsFiniteZpModule.exists_equiv v.H
  let π := (ContinuousMonoidHom.snd _ _).comp (.toContinuousMonoidHom e)
  let q : Dec v →ₜ* v.H := (toCl v.D .univ).comp ⟨.mk' (fun g => ⟨g.1.1, g.2, g.1.2⟩) fun _ _ => rfl, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hq (a : Dec v) : cl v.D .univ a.1.1 = q a := cl_of_mem _
  have su : Surjective q := (toCl_surjective _ _).forall.2 fun g => ⟨⟨⟨g, g.2.2⟩, g.2.1⟩, rfl⟩
  have (i : Fin m) : ∃ g, π (q g) = .ofAdd (Pi.single i 1) := (Prod.snd_surjective.comp e.surjective).comp su _
  choose g hg using this
  refine ⟨m, g, fun hp x h => ?_, fun {B} _ _ δ δ' h h' k => ?_⟩
  · obtain ⟨χ, sm, val⟩ := exists_char hp x h
    simp only [hq]
    refine ⟨χ.comp π.toMonoidHom, fun _ => sm _, ⟨by simp, ?_, fun a t => ?_⟩, fun i => by rw [← val, ← hg]; rfl⟩
    · refine ((isCont_char_iff (χ := χ.comp π.toMonoidHom)).2 fun r => ?_).comp (map_continuous q)
      obtain ⟨U, hU⟩ := Iwasawa.AdicCont.of_sub_one_mem (χ := χ.comp π.toMonoidHom) hp (fun _ => sm _) r
      exact Filter.mem_of_superset U.mem_nhds_one hU
    · rw [← hq, MonoidHom.comp_apply, (π.toMonoidHom.isOfFinOrder t.2).eq_one', map_one]; rfl
  have tors a (o : (e (q a)).2 = 1) : ↑a ∈ Tors v := by
    have := he (e (q a)).1
    rw [← o, e.symm_apply_apply] at this
    exact ⟨a.2, by rw [hq, this]; exact (e (q a)).1.2⟩
  have : CompactSpace (Dec v) := isCompact_iff_compactSpace.1
    (show IsClosed (Dec v : Set F.G) from v.place.isClosed_D.preimage continuous_subtype_val).isCompact
  let hom {δ : Dec v → B} (h : IsChar δ) : Dec v →* B := ⟨⟨δ, h.tors 1 (tors 1 (by simp))⟩, h.mul⟩
  refine Det.mem_of_dual (p := p) (fun i => ⟨.mk' (fun a => .ofAdd ((π (q a)).toAdd i)) (by simp), (continuous_apply i).comp (map_continuous (π.comp q))⟩) g
    (fun i j => congrArg Multiplicative.ofAdd ((congrFun (hg j) i).trans (Pi.single_apply j 1 i)))
    (H := (hom h).eqLocus (hom h')) (h.cont.isClosed_eq h'.cont) k fun a o => ?_
  exact (h.tors a (tors a (funext o))).trans (h'.tors a (tors a (funext o))).symm

end ArtinAllFields.EF.RankInduction₂.Fr
