import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.VertexModels.Defs
import Gln.ForMathlib.Circuit.Defs

open Finset Circuit Classical
open Fintype (card)

namespace PlaneNet

variable {Λ A D L X : Type} [Nonempty L]

noncomputable abbrev label (w : A → L) (d : Dart (Λ ⊕ A)) : Dart (Λ ⊕ A) × L :=
  (d, d.1.elim (fun _ => Classical.arbitrary L) w)

noncomputable abbrev labelledLegs [Fintype Λ] (x : Λ → D) : Multiset (Dart (Λ ⊕ A) × D × L) :=
  legLetters (x ·, Classical.arbitrary L)

def IsLabelling {V : Type} (Valid : X × ShortList (Dart (Λ ⊕ A) × L) → Prop)
    (M : V → List (Dart (Λ ⊕ A))) (m : V → X × ShortList (Dart (Λ ⊕ A) × L)) : Prop :=
  (∃ w, ∀ v, (m v).2.val = (M v).map (label w)) ∧ ∀ v, Valid (m v)

namespace VertexModel

variable [Fintype Λ] [Fintype A] [Fintype D] [Fintype L] [Fintype X] (𝒮 : VertexModel (Λ ⊕ A) D)
  (Valid : X × ShortList (Dart (Λ ⊕ A) × L) → Prop)

@[ext] structure LabelledSite where
  site : 𝒮.Site
  siteLabel : X
  letters : ShortList (Dart (Λ ⊕ A) × D × L)
  lettersAt_eq : 𝒮.lettersAt site = letters.1.map (.map id Prod.fst)
  valid : Valid (siteLabel, letters.map (.map id Prod.snd))

noncomputable instance : Fintype (𝒮.LabelledSite Valid) :=
  .ofInjective (fun u => (u.site, u.siteLabel, u.letters)) fun _ => by grind [LabelledSite.ext]

noncomputable abbrev labelled : VertexModel (Λ ⊕ A) (D × L) where
  Site := 𝒮.LabelledSite Valid
  lettersAt u := u.letters
  lettersAt_ne_nil u := u.letters.2.1

variable {𝒮 Valid} {x : Λ → D}

namespace LabelledSite
omit [Fintype Λ] [Fintype A] [Fintype D] [Fintype L] [Fintype X]

def vertex (u : 𝒮.LabelledSite Valid) : X × ShortList (Dart (Λ ⊕ A) × L) :=
  (u.siteLabel, u.letters.map (.map id Prod.snd))

theorem exists_vertex_eq {s w v} (valid : Valid v) (named : v.2.val = (𝒮.darts s).map (label w)) :
    ∃ u : 𝒮.LabelledSite Valid, u.site = s ∧ u.vertex = v ∧
      u.letters.1 = (𝒮.lettersAt s).map fun (d, a) => (d, a, (label w d).2) := by
  let l : ShortList _ :=
    ⟨(𝒮.lettersAt s).map fun (d, a) => (d, a, (label w d).2), by simpa [named, darts] using v.2.2⟩
  have eq : (v.1, l.map (.map id Prod.snd)) = v := by
    simp [l, Prod.ext_iff, Subtype.ext_iff, ShortList.map, named, darts]
  exact ⟨⟨s, _, l, by simp [l, Function.comp_def], eq ▸ valid⟩, rfl, eq, rfl⟩

omit [Nonempty L]

theorem darts_site (u : 𝒮.LabelledSite Valid) : 𝒮.darts u.site = u.vertex.2.val.map Prod.fst := by
  simp [darts, vertex, ShortList.map, u.lettersAt_eq]

theorem eq_of_vertex_eq {u u' : 𝒮.LabelledSite Valid} (site : u.site = u'.site)
    (eq : u.vertex = u'.vertex) : u = u' := by
  refine LabelledSite.ext site congr($eq.1) (Subtype.ext ?_)
  have both := congrArg₂ List.zip
      (u.lettersAt_eq.symm.trans (site ▸ u'.lettersAt_eq)) congr($eq.2.1)
  simp only [vertex, ShortList.map, List.zip_map'] at both
  exact List.map_injective_iff.2 (fun _ => by simp +contextual [Prod.ext_iff]) both

end LabelledSite

open LabelledSite

theorem PairsUp.map_site {m} (h : (𝒮.labelled Valid).PairsUp (labelledLegs x) m) :
    𝒮.PairsUp (legLetters x) (m.map site) := by
  simpa [PairsUp, dartLabelMultiset, lettersAt_eq, Multiset.map_bind, Multiset.bind_map] using
    excess_map_eq (f := .map id Prod.fst) (τ := flipLetter) (fun _ => rfl) h

variable {γ : ℕ} (maps : FormsMaps 𝒮.darts γ) {K : Finset 𝒮.Site}
include maps

omit [Nonempty L] in
theorem _root_.PlaneNet.FormsMaps.labelled : FormsMaps (𝒮.labelled Valid).darts γ :=
  maps.comp site fun u => by simp [darts, u.lettersAt_eq]

variable [Nonempty D]

theorem exists_label_of_map_site_eq {J}
    (hJ : J ∈ (𝒮.labelled Valid).configurations (labelledLegs x))
    (sites : J.1.map site = K.1) : ∃ g : K → _, univ.1.map g = J.1 ∧
    (∀ v, (g v).site = v) ∧ ∃ w, ∀ v : K, (g v).vertex.2.val = (𝒮.darts v).map (label w) := by
  obtain ⟨g, range, hg⟩ := exists_map_univ_eq (sites.trans (map_val_univ K).symm)
  obtain ⟨η, inside, outside⟩ := maps.labelled.exists_edge_data hJ
  let w (a) := (η (.inr a)).2
  have labels : ∀ d, label w d = (d, (η d.1).2) := by simp [w, outside]
  have data (v) : ∀ c ∈ (g v).letters.1, c.2 = η c.1.1 :=
    inside (g v) (mem_def.2 (range ▸ Multiset.mem_map_of_mem g (mem_univ v)))
  refine ⟨g, range, hg, w, fun v => ?_⟩
  calc _ = (g v).letters.1.map fun c => label w c.1 :=
        List.map_congr_left fun c hc => by rw [labels, ← data v c hc]; rfl
    _ = _ := by simp [← hg, darts_site, vertex, ShortList.map]

theorem _root_.PlaneNet.FormsMaps.exists_bijOn_labelled (x : Λ → D) {Θ Θ' : _ → Prop} (le : Θ' ≤ Θ)
    (labels : ∀ K ∈ 𝒮.configurations (legLetters x), ∃ m : K → _,
      (IsLabelling Valid (𝒮.darts ·.1) m ∧ Θ' (univ.1.map m)) ∧
        ∀ m', IsLabelling Valid (𝒮.darts ·.1) m' ∧ Θ (univ.1.map m') → m' = m) :
    ∃ lift, Set.BijOn lift (𝒮.configurations (legLetters x))
      {J ∈ (𝒮.labelled Valid).configurations (labelledLegs x) | Θ (J.1.map vertex)} ∧
        ∀ K ∈ 𝒮.configurations (legLetters x), (lift K).1.map site = K.1 ∧
          Θ' ((lift K).1.map vertex) := by
  let 𝒯 := 𝒮.labelled Valid
  suffices ∀ K ∈ 𝒮.configurations (legLetters x), ∃ J ∈ 𝒯.configurations (labelledLegs x),
      (J.1.map site = K.1 ∧ Θ' (J.1.map vertex)) ∧
        ∀ J' ∈ 𝒯.configurations (labelledLegs x), J'.1.map site = K.1 →
          Θ (J'.1.map vertex) → J = J' by
    choose! lift mem lifts only using this
    refine ⟨lift, ⟨fun K hK => ⟨mem K hK, le _ (lifts K hK).2⟩, fun K hK K' hK' same => ?_,
      fun J hJ => ?_⟩, lifts⟩
    · rw [← val_inj, ← (lifts K hK).1, same, (lifts K' hK').1]
    ·
      have paired := (mem_configurations.1 hJ.1).map_site
      have hK := (mem_configurations (K := ⟨_, maps.nodup paired⟩)).2 paired
      exact ⟨_, hK, only _ hK J hJ.1 rfl hJ.2⟩
  intro K hK
  obtain ⟨m, ⟨⟨⟨w, hw⟩, valid⟩, holds⟩, unique⟩ := labels K hK
  choose g hg eq hl using fun v => exists_vertex_eq (valid v) (hw v)
  have paired : 𝒯.PairsUp (labelledLegs x) (univ.1.map g) := by
    have added := excess_map_eq (f := fun (d, a) => (d, a, (label w d).2)) (τ := flipLetter)
      (fun _ => rfl) (mem_configurations.1 hK)
    simpa [𝒯, PairsUp, dartLabelMultiset, hl, ← map_val_univ K, Multiset.map_bind,
      Multiset.bind_map] using! added
  refine ⟨⟨_, maps.labelled.nodup paired⟩, mem_configurations.2 paired,
    ⟨by simpa [hg] using map_val_univ K, by simpa [eq] using holds⟩, fun J' hJ' sites holds' => ?_⟩
  obtain ⟨g', range, hg', named⟩ := exists_label_of_map_site_eq maps hJ' sites
  have same : vertex ∘ g' = m :=
    unique _ ⟨⟨named, fun v => (g' v).valid⟩, by rwa [← Multiset.map_map, range]⟩
  obtain rfl : g' = g :=
    funext fun v => eq_of_vertex_eq (by rw [hg, hg']) ((congrFun same v).trans (eq v).symm)
  exact val_injective range

end VertexModel

end PlaneNet
