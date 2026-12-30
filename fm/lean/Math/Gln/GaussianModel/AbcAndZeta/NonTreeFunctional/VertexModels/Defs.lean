import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.PlaneGraphs.Discs

open Finset
open Fintype (card)

namespace PlaneNet

section Paired
variable {E D : Type}

abbrev flipLetter : Dart E × D → Dart E × D := Prod.map Dart.flip id

theorem flipLetter_flipLetter :
    (flipLetter : Dart E × D → _).Involutive := fun l => Prod.ext l.1.flip_flip rfl

end Paired

theorem map_val_univ {α : Type} (K : Finset α) : univ.1.map ((↑) : K → α) = K.1 :=
  K.1.attach_map_val

theorem exists_map_univ_eq {V S T : Type} [Fintype V] {π : S → T} {g : V → T} {m : Multiset S}
    (eq : m.map π = univ.1.map g) : ∃ σ : V → S, univ.1.map σ = m ∧ ∀ v, π (σ v) = g v := by
  classical
  let ε : V ≃ m := .ofFiberEquiv (f := g) (g := (π ·)) fun t => Fintype.equivOfCardEq <| by
    have count := congrArg (Multiset.count t) ((m.map_univ π).trans eq)
    simpa only [Fintype.card_subtype, Multiset.count_map, eq_comm] using! count
  refine ⟨(·.1) ∘ ε, ?_, Equiv.ofFiberEquiv_map (g := fun a : m => π a) _⟩
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv, Multiset.map_univ_coe]

structure VertexModel (E D : Type) where
  Site : Type
  [fintypeSite : Fintype Site]
  lettersAt : Site → List (Dart E × D)
  lettersAt_ne_nil (s) : lettersAt s ≠ []

attribute [instance] VertexModel.fintypeSite

section
variable {E D Λ A : Type} [Fintype Λ]

def dartLabelMultiset (port : Λ → Dart E) (δ : Λ → D) : Multiset (Dart E × D) :=
  univ.1.map fun i => (port i, δ i)

abbrev legLetters (x : Λ → D) : Multiset (Dart (Λ ⊕ A) × D) := dartLabelMultiset (.inl ·, false) x

end

namespace VertexModel

variable {E D R : Type} [CommRing R] (𝒮 : VertexModel E D)

def darts (s : 𝒮.Site) : List (Dart E) := (𝒮.lettersAt s).map Prod.fst

abbrev PairsUp (o : Multiset (Dart E × D)) (m : Multiset 𝒮.Site) : Prop :=
  excess flipLetter (m.bind (𝒮.lettersAt ·)) = excess flipLetter o

def HasEdgeData {Λ : Type} (port : Λ → Dart E) (δ : Λ → D) (m : Multiset 𝒮.Site) : Prop :=
  ∃ η : E → D, (∀ s ∈ m, ∀ c ∈ 𝒮.lettersAt s, c.2 = η c.1.1) ∧ ∀ i, η (port i).1 = δ i

open Classical in
noncomputable def configurations (o : Multiset (Dart E × D)) : Finset (Finset 𝒮.Site) :=
  {K | 𝒮.PairsUp o K.1}

noncomputable def partitionFunction (t : 𝒮.Site → R) (o : Multiset (Dart E × D)) : R :=
  ∑ K ∈ 𝒮.configurations o, ∏ s ∈ K, t s

variable {𝒮} {o : Multiset (Dart E × D)} {m : Multiset 𝒮.Site} {K : Finset 𝒮.Site}

theorem mem_configurations : K ∈ 𝒮.configurations o ↔ 𝒮.PairsUp o K.1 := by
  simp [configurations]

section
variable {V : Type} [Fintype V] (site : V → 𝒮.Site) (eq : univ.1.map site = m)
include eq

theorem map_fst_bind :
    (m.bind (Multiset.ofList <| 𝒮.lettersAt ·)).map Prod.fst = dartsOf (𝒮.darts <| site ·) := by
  simp [← eq, darts, Multiset.map_bind, Multiset.bind_map]
  rfl

theorem closes {Λ : Type} [Fintype Λ] {port : Λ → Dart E} {δ}
    (h : 𝒮.PairsUp (dartLabelMultiset port δ) m) : Closes (𝒮.darts <| site ·) (univ.1.map port) := by
  simpa only [map_fst_bind site eq, dartLabelMultiset, Multiset.map_map] using!
    excess_map_eq (f := Prod.fst) (τ := Dart.flip) (fun _ => rfl) h

theorem HasEdgeData.dartLabelMultiset_eq [DecidableEq (Dart E × D)] {q} {port : Fin q → Dart E} {δ}
    (data : 𝒮.HasEdgeData port δ m) (map : IsCombinatorialMap (𝒮.darts <| site ·) (.ofFn port)) :
    let letters := m.bind (.ofList <| 𝒮.lettersAt ·)
    letters.Nodup ∧ dartLabelMultiset port δ = letters.filter (flipLetter · ∉ letters) := by
  obtain ⟨η, inside, outside⟩ := data
  let f (d : Dart E) := (d, η d.1)
  have injective : f.Injective := fun _ _ => congrArg Prod.fst
  have at_site (v) : (𝒮.darts (site v)).map f = 𝒮.lettersAt (site v) := by
    simp +contextual [darts, f, List.map_congr_left (g := id), ← inside (site v) (by simp [← eq])]
  have letters : m.bind (.ofList <| 𝒮.lettersAt ·) = (dartsOf (𝒮.darts <| site ·)).map f := by
    simp only [map_sum_coe, at_site, ← eq, Multiset.bind_map]
    rfl
  have ports : dartLabelMultiset port δ = .map f (List.ofFn port) := by
    simp [dartLabelMultiset, f, Function.comp_def, outside]
  rw [letters, ports, map.coe_eq]
  refine ⟨map.nodup_darts.map injective, ?_⟩
  rw [Multiset.filter_map]
  congr 2 with d
  exact (Multiset.mem_map_of_injective injective).not.symm

end

theorem mem_configurations_of_eq_filter [DecidableEq (Dart E × D)]
    (h : let letters := K.1.bind (.ofList <| 𝒮.lettersAt ·)
      letters.Nodup ∧ o = letters.filter (flipLetter · ∉ letters)) : K ∈ 𝒮.configurations o := by
  rw [mem_configurations, PairsUp, h.2, excess_filter flipLetter_flipLetter h.1]

theorem closes_of_mem_configurations {Λ : Type} [Fintype Λ] {port : Λ → Dart E} {δ}
    (hK : K ∈ 𝒮.configurations (dartLabelMultiset port δ)) :
    Closes (fun s : K => 𝒮.darts s) (univ.1.map port) :=
  closes _ (map_val_univ K) (mem_configurations.1 hK)

theorem exists_mem_lettersAt_leg {Λ A : Type} [Fintype Λ] {𝒮 : VertexModel (Λ ⊕ A) D} {x K}
    (hK : K ∈ 𝒮.configurations (legLetters x)) (i) :
    ∃ s ∈ K, ((.inl i, false), x i) ∈ 𝒮.lettersAt s := by
  simpa [dartLabelMultiset, Dart.flip] using mem_or_mem_of_excess_eq flipLetter_flipLetter
    (mem_configurations.1 hK).symm (a := ((.inl i, false), x i))

end VertexModel

namespace FormsMaps
open VertexModel
variable {Λ A D : Type} [Fintype Λ] {𝒮 : VertexModel (Λ ⊕ A) D} {γ : ℕ} {x : Λ → D}
  {m : Multiset 𝒮.Site} (maps : FormsMaps 𝒮.darts γ)
include maps

theorem nodup_map_fst (h : 𝒮.PairsUp (legLetters x) m) :
    ((m.bind (Multiset.ofList <| 𝒮.lettersAt ·)).map Prod.fst).Nodup := by
  classical
  rw [map_fst_bind _ m.map_univ_coe]
  exact (maps m (↑) (closes _ m.map_univ_coe h)).1

theorem nodup (h : 𝒮.PairsUp (legLetters x) m) : m.Nodup := by
  refine Multiset.nodup_iff_ne_cons_cons.2 fun s rest twice => ?_
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (𝒮.lettersAt_ne_nil s)
  have letters := (maps.nodup_map_fst h).of_map
  rw [twice, Multiset.cons_bind, Multiset.nodup_add] at letters
  exact Multiset.disjoint_left.1 letters.2.2 hc (by simp [hc])

theorem disjoint (h : 𝒮.PairsUp (legLetters x) m) {m'} (closed : 𝒮.PairsUp 0 m') :
    Disjoint m' m := by
  have double : 𝒮.PairsUp (legLetters x) (m' + m) := by
    rw [PairsUp, Multiset.add_bind, map_add, closed, h, map_zero, zero_add]
  exact (Multiset.nodup_add.1 (maps.nodup double)).2.2

theorem exists_edge_data [Nonempty D] {K} (hK : K ∈ 𝒮.configurations (legLetters x)) :
    𝒮.HasEdgeData (.inl ·, false) x K.1 := by
  have paired := mem_configurations.1 hK
  let all := K.1.bind (Multiset.ofList <| 𝒮.lettersAt ·)
  choose! η hη using fun e (h : ∃ a, ((e, false), a) ∈ all) => h
  have first (e a) (mem : ((e, false), a) ∈ all) : a = η e := by
    simpa using Multiset.inj_on_of_nodup_map (maps.nodup_map_fst paired) _ mem _ (hη e ⟨a, mem⟩)
  refine ⟨η, ?_, fun i => (first _ _ (Multiset.mem_bind.2 (exists_mem_lettersAt_leg hK i))).symm⟩
  rintro s hs ⟨⟨e, _ | _⟩, a⟩ mem
  · exact first e a (Multiset.mem_bind.2 ⟨s, hs, mem⟩)
  ·
    have partner := mem_or_mem_of_excess_eq flipLetter_flipLetter paired
      (Multiset.mem_bind.2 ⟨s, hs, mem⟩)
    exact first e a (partner.resolve_right (by simp [dartLabelMultiset]))

end FormsMaps

end PlaneNet
