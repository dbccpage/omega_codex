import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.PlaneGraphs.Substitution

open Finset Classical

namespace PlaneNet

variable {R D : Type} [CommRing R] [Fintype D] {𝓥 : Set R} {n q i j j' k : ℕ} {F G : List D → R}

noncomputable def PlaneGraph.value (Γ : PlaneGraph n q) (T : Γ.Vertex → List D → R)
    (x : Fin q → D) : R :=
  ∑ η : Γ.Edge → D, ∏ v, T v ((Γ.darts v).map (·.1.elim x η))

variable (𝓥 n q F) in
def IsPlanarContraction : Prop :=
  ∃ (Γ : PlaneGraph n q) (T : Γ.Vertex → List D → R),
    (∀ v l, T v l ∈ 𝓥) ∧ ∀ x, F (.ofFn x) = Γ.value T x

theorem exists_eq_append {α : Type} {s : List α} (h : s.length = i + j + k) :
    ∃ x m z, s = x ++ m ++ z ∧ x.length = i ∧ m.length = j ∧ z.length = k :=
  ⟨s.take i, (s.drop i).take j, (s.drop i).drop j, by simp [-List.drop_drop], by simp; omega⟩

theorem exists_ofFn_eq {α : Type} {s : List α} (h : s.length = n) : ∃ x : Fin n → α, .ofFn x = s :=
  h ▸ ⟨s.get, s.ofFn_get⟩

namespace IsPlanarContraction

theorem mono (h : IsPlanarContraction 𝓥 n q F) (le : n ≤ k) : IsPlanarContraction 𝓥 k q F :=
  h.elim fun Γ h => ⟨{ Γ with card_le := Γ.card_le.trans le }, h⟩

theorem congr (h : IsPlanarContraction 𝓥 n q F) (eq : ∀ s, s.length = q → G s = F s) :
    IsPlanarContraction 𝓥 n q G := by
  simpa +contextual only [IsPlanarContraction, eq _ List.length_ofFn] using h

theorem single (short : q ≤ 4) (mem : ∀ l, F l ∈ 𝓥) : IsPlanarContraction 𝓥 (n + 1) q F := by
  let Γ : PlaneGraph (n + 1) q :=
    { Edge := Empty, Vertex := Unit, darts _ := legDarts _ q
      dartsOf_eq := by simp
      connected _ _ _ _ := id
      planar := by simp [IsPlanar]
      card_le := by simp
      length_le := by simpa [legDarts] }
  exact ⟨Γ, fun _ => F, fun _ => mem, by simp [Γ, PlaneGraph.value, legDarts, Function.comp_def]⟩

theorem step {T : List D → List D → R} (h : IsPlanarContraction 𝓥 n (i + j + k) F)
    (hj : j ≠ 0 ∧ j + j' ≤ 4) (hT : ∀ m l, T m l ∈ 𝓥)
    (eq : ∀ x m z, x.length = i → m.length = j' → z.length = k →
      G (x ++ m ++ z) = ∑ l : Fin j → D, T m (.ofFn l) * F (x ++ .ofFn l ++ z)) :
    IsPlanarContraction 𝓥 (n + 1) (i + j' + k) G := by
  obtain ⟨Γ, T₀, mem, value⟩ := h
  obtain ⟨x, m, z, split, hx, hm, hz⟩ := exists_eq_append (List.length_finRange (n := i + j' + k))
  let leg (a) : Dart (Fin (i + j' + k) ⊕ Fin j ⊕ Γ.Edge) := (.inl a, false)
  have legs : legDarts _ _ = x.map leg ++ m.map leg ++ z.map leg := by
    simp only [legDarts, List.ofFn_eq_map, split, List.map_append, leg]
  obtain ⟨port, rim⟩ : ∃ port : Fin (i + j + k) → _,
      .ofFn port = x.map leg ++ Γ.newDarts j _ ++ z.map leg := exists_ofFn_eq (by simp; omega)
  let Γ' := Γ.addVertex legs rim hj.1 (by simp; omega)
  let T' : Γ'.Vertex → List D → R := Option.elim' (fun s => T (s.drop j) (s.take j).reverse) T₀
  refine ⟨Γ', T', Option.rec (fun _ => hT _ _) mem, fun y => ?_⟩
  let letters (l : Fin j → D) (η : Γ.Edge → D) (v) := (Γ'.darts v).map (·.1.elim y (Sum.elim l η))
  choose ξ hξ using fun l : Fin j → D =>
    exists_ofFn_eq (s := x.map y ++ .ofFn l ++ z.map y) (n := i + j + k) (by simp; omega)
  have seen (l η) : (fun a => (port a).1.elim y (Sum.elim l η)) = ξ l := List.ofFn_injective <| by
    simpa [hξ, leg, Function.comp_def] using congr(($rim).map (·.1.elim y (Sum.elim l η)))
  have at_old (l η v) : letters l η (some v) = (Γ.darts v).map (·.1.elim (ξ l) η) := by
    simp [letters, Γ', ← seen l η]
  have at_new (l η) : letters l η none = (List.ofFn l).reverse ++ m.map y := by
    simp [letters, Γ', leg, Function.comp_def, Dart.flip]
  calc G (.ofFn y) = ∑ l, T (m.map y) (.ofFn l) * F (.ofFn (ξ l)) := by
        simp [List.ofFn_eq_map (f := y), split, eq, hξ, hx, hm, hz, -List.append_assoc]
    _ = ∑ l, ∑ η, T (m.map y) (.ofFn l) * ∏ v, T₀ v ((Γ.darts v).map (·.1.elim (ξ l) η)) := by
        simp only [value, PlaneGraph.value, mul_sum]
    _ = ∑ l, ∑ η, ∏ v : Option Γ.Vertex, T' v (letters l η v) := by
        simp [T', at_old, at_new]
    _ = Γ'.value T' y := by
        rw [← Fintype.sum_prod_type']
        exact sum_bijective _ (Equiv.sumArrowEquivProdArrow ..).symm.bijective (by simp)
          fun _ _ => rfl

end IsPlanarContraction

end PlaneNet
