import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.Uncrossing.PlanarTensorNetwork
later_mathlib

open Finset

namespace PlaneNet

variable {R D S : Type} [CommRing R] {P q i : ℕ}

def IsNonCrossing (G : Set (Sym2 (Fin P))) : Prop :=
  ∀ u v u' v', u < v → v < u' → u' < v' → s(u, u') ∈ G → s(v, v') ∉ G

variable (R D S) in
def pairProducts (G : Set (Sym2 (Fin P))) : Submonoid (List D → (Fin P → S) → R) :=
  .closure {f | ∃ (u v : Fin P) (g : Option D → S → S → R),
    (v.1 ∈ Set.Icc u.1 (u + 1) ∨ s(u, v) ∈ G ∧ ∀ y, g y = g none) ∧
      f = fun x s => g x[u.1]? (s u) (s v)}

theorem mem_pairProducts {G : Set (Sym2 (Fin P))} {u v : Fin P} (g : Option D → S → S → R)
    (near : v.1 ∈ Set.Icc u.1 (u + 1) ∨ s(u, v) ∈ G ∧ ∀ y, g y = g none) :
    (fun x s => g x[u.1]? (s u) (s v)) ∈ pairProducts R D S G :=
  Submonoid.subset_closure ⟨u, v, g, near, rfl⟩

section Ear
variable {G : Set (Sym2 (Fin (P + 1)))}

theorem IsNonCrossing.exists_ear (planar : IsNonCrossing G) (hP : 2 ≤ P) :
    ∃ i, i + 2 ≤ P ∧ ∀ u v : Fin (P + 1), u = i + 1 → s(u, v) ∈ G → i ≤ v ∧ v ≤ i + 2 := by
  let Long (u v : Fin (P + 1)) := u.1 + 2 ≤ v ∧ (s(u, v) ∈ G ∨ u.1 = 0 ∧ v = P)
  obtain ⟨⟨i, j⟩, long : Long i j, least⟩ := Set.exists_min_image {p : _ × _ | Long p.1 p.2}
    (fun p => p.2.1 - p.1.1) (Set.toFinite _) ⟨(0, .last P), by simpa [Long]⟩
  refine ⟨i, by grind, fun u v hu mem => ?_⟩
  have before : v < i → s(i, j) ∉ G := (planar v i u j · (by grind) (by grind) (Sym2.eq_swap ▸ mem))
  have beyond : j < v → s(i, j) ∉ G := (planar i u j v (by grind) (by grind) · · mem)
  have shorter (far : u.1 + 2 ≤ v) : j.1 - i ≤ v - u := least (u, v) ⟨far, .inl mem⟩
  grind

theorem exists_eq_mul_of_ear {Φ} (h : Φ ∈ pairProducts R D S G) {left k right : Fin (P + 1)}
    (places : left = i ∧ k = i + 1 ∧ right = i + 2) (ear : ∀ v, s(k, v) ∈ G → i ≤ v ∧ v ≤ i + 2) :
    ∃ Ψ ∈ pairProducts R D S (Sym2.map k.succAbove ⁻¹' G), ∃ C : _ → R,
      ∀ x y, (∀ j ≠ i, y[j]? = (x.eraseIdx (i + 1))[j]?) → ∀ s,
        Φ x s = C (x[i]?, x[i + 1]?, s left, s k, s right) * Ψ y (s ∘ k.succAbove) := by
  induction h using Submonoid.closure_induction with
  | one => exact ⟨1, one_mem _, 1, by simp⟩
  | mul _ _ _ _ ih ih' =>
    obtain ⟨⟨Ψ, mem, C, eq⟩, Ψ', mem', C', eq'⟩ := And.intro ih ih'
    refine ⟨Ψ * Ψ', mul_mem mem mem', C * C', fun x y same s => ?_⟩
    simp [eq x y same, eq' x y same, mul_mul_mul_comm]
  | mem _ factor =>
  obtain ⟨u, v, g, near, rfl⟩ := factor
  by_cases outside : u ≠ k ∧ v ≠ k ∧ (u ≠ left ∨ ∀ y, g y = g none)
  ·
    obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq outside.1
    obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq outside.2.1
    have old (u) : k.succAbove u = if u.1 ≤ i then u.1 else u + 1 := by grind [Fin.succAbove]
    have near' : v.1 ∈ Set.Icc u.1 (u + 1) ∨ _ := near.imp_left (by grind)
    refine ⟨_, mem_pairProducts g near', 1, fun x y same s => ?_⟩
    have letter : g x[(k.succAbove u).1]? = g y[u.1]? := by grind
    simp [letter]
  ·
    have ends : (u = left ∨ u = k ∨ u = right ∧ ∀ y, g y = g none) ∧
        (v = left ∨ v = k ∨ v = right) := by grind [Sym2.eq_swap]
    let window (p : List D × (_ → S)) := (p.1[i]?, p.1[i + 1]?, p.2 left, p.2 k, p.2 right)
    have factors : (fun p => g p.1[u.1]? (p.2 u) (p.2 v)).FactorsThrough window := by
      grind [Function.FactorsThrough]
    obtain ⟨C, eq⟩ := (Function.factorsThrough_iff _).1 factors
    exact ⟨1, one_mem _, C, fun x y _ s => (congrFun eq (x, s)).trans (mul_one _).symm⟩

end Ear

theorem IsNonCrossing.isPlanarContraction_sum [Fintype D] [Fintype S] (code : S × S ↪ D)
    {G : Set (Sym2 (Fin P))}
    (planar : IsNonCrossing G) {Φ} (h : Φ ∈ pairProducts R D S G) (hq : q ∈ Set.Ioc 0 P) :
    IsPlanarContraction .univ q q (∑ s, Φ · s) := by
  classical
  induction P generalizing q with | zero => simp at hq | succ P ih =>
  obtain ⟨q_pos, q_le⟩ := hq
  obtain hP | hP := lt_or_ge P 2
  · exact (IsPlanarContraction.single (n := 0) (by omega) fun _ => Set.mem_univ _).mono q_pos
  obtain ⟨i, hi, ear⟩ := planar.exists_ear hP
  let k : Fin (P + 1) := ⟨i + 1, by omega⟩
  let left : Fin P := ⟨i, by omega⟩
  let right : Fin P := ⟨i + 1, by omega⟩
  have places : k.succAbove left = i ∧ k = i + 1 ∧ k.succAbove right = i + 2 := by
    grind [Fin.succAbove]
  obtain ⟨Ψ, mem, C, eq⟩ := exists_eq_mul_of_ear h places (ear k · rfl)
  have planar' : IsNonCrossing (Sym2.map k.succAbove ⁻¹' G) := fun u v u' v' => by
    simpa using planar (k.succAbove u) (k.succAbove v) (k.succAbove u') (k.succAbove v')
  have tree (M : Option D → S × S → R) {q} (hq : q ∈ Set.Ioc 0 P) :
      IsPlanarContraction .univ q q fun y => ∑ s : _ → S, M y[i]? (s left, s right) * Ψ y s :=
    have neighbours : right.1 ∈ Set.Icc left.1 (left + 1) := ⟨le_self_add, le_rfl⟩
    ih planar' (mul_mem (mem_pairProducts (M · ⟨·, ·⟩) (.inl neighbours)) mem) hq
  let tip (a a') (p : S × S) := ∑ b, C (a, a', p.1, b, p.2)
  have value (x) (y : _ → List D) (same : ∀ s, ∀ j ≠ i, (y s)[j]? = (x.eraseIdx (i + 1))[j]?) :
      ∑ s, Φ x s = ∑ s : _ → S, tip x[i]? x[i + 1]? (s left, s right) * Ψ (y s) s := by
    rw [← (k.insertNthEquiv fun _ => S).sum_comp, Fintype.sum_prod_type_right]
    exact sum_congr rfl fun s _ => by simp [eq x _ (same s), tip, sum_mul, Fin.insertNthEquiv]
  obtain short | long := le_or_gt q (i + 1)
  ·
    refine (tree (tip · none) ⟨q_pos, by omega⟩).congr fun x hx => ?_
    rw [value x (fun _ => x) (by grind), show x[i + 1]? = none by grind]
  ·
    obtain ⟨l, rfl⟩ : ∃ l, q = i + 2 + l := ⟨q - (i + 2), by omega⟩
    let M (a : Option D) (p) : R := if a = code p then 1 else 0
    let T (m : List D) := Function.extend ([code ·]) (tip m[0]? m[1]?) 0
    have table (m p) : T m [code p] = tip m[0]? m[1]? p :=
      (List.singleton_injective.comp code.injective).extend_apply ..
    let F (y : List D) := ∑ s : _ → S, M y[i]? (s left, s right) * Ψ y s
    have rest : IsPlanarContraction .univ (i + 1 + l) (i + 1 + l) F := tree M ⟨by omega, by omega⟩
    suffices joined : ∀ x m z, x.length = i → m.length = 2 → z.length = l →
        ∑ s, Φ (x ++ m ++ z) s = ∑ d : Fin 1 → D, T m (.ofFn d) * F (x ++ .ofFn d ++ z) from
      (rest.step (by omega) (by simp) joined).mono (by omega)
    rintro x m z rfl hm -
    obtain ⟨a, a', rfl⟩ := List.length_eq_two.1 hm
    let y (d : D) := x ++ d :: z
    calc _ = ∑ s : _ → S, tip a a' (s left, s right) * Ψ (y (code (s left, s right))) s := by
          simpa using value (x ++ [a, a'] ++ z) (fun s => y (code (s left, s right))) (by grind)
      _ = ∑ d, T [a, a'] [d] * ∑ s : _ → S, M d (s left, s right) * Ψ (y d) s := by
          simp [table, M, mul_sum, sum_comm (γ := D)]
      _ = _ := by simp [F, y, ← (Equiv.funUnique (Fin 1) D).symm.sum_comp]

end PlaneNet
