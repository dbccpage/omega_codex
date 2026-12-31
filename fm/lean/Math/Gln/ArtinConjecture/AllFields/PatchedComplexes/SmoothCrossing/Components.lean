import Gln.ArtinConjecture.AllFields.CharacterSpaces.InductionStep
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.IdealDefs
namespace ArtinAllFields.CyclicPatchedModules.SmoothCrossing
open IsLocalRing Common
open Ideal (span mem_sup_left mem_sup_right)
variable {R : Type} [CommRing R] [IsLocalRing R] {W J K : Ideal R} {t Y g γ p : R}

omit [IsLocalRing R] in
theorem self_mem : t ∈ J ⊔ span {t} := mem_sup_right (Ideal.mem_span_singleton_self t)

omit [IsLocalRing R] in
theorem sup_le' (h : J ≤ W) (k : t ∈ W) : J ⊔ span {t} ≤ W := sup_le h ((Ideal.span_singleton_le_iff_mem _).2 k)

omit [IsLocalRing R] in
theorem comb {x y z : R} (h : x ∈ W) (k : y ∈ W) (a b : R) (e : z = a * x + b * y := by ring) : z ∈ W :=
  e ▸ add_mem (W.mul_mem_left a h) (W.mul_mem_left b k)

theorem mul_sq {x y : R} (h : x ∈ maximalIdeal R) (k : y ∈ maximalIdeal R) : x * y ∈ W ⊔ maximalIdeal R ^ 2 :=
  mem_sup_right (sq (maximalIdeal R) ▸ Ideal.mul_mem_mul h k)

theorem pair_symm (h : IsPair W Y g) : IsPair W g Y := ⟨h.2, h.1, fun a b k => (h.3 b a (by rwa [add_comm])).symm⟩

theorem pair_not (h : IsPair W Y g) : Y ∉ W ⊔ maximalIdeal R ^ 2 := fun k => (h.3 1 0 (by simpa)).1 isUnit_one

theorem pair_left (h : IsPair W Y g) (m : t ∈ maximalIdeal R) (k : Y ∈ W ⊔ span {t}) : IsPair W t g ∧ t ∈ W ⊔ span {Y} := by
  obtain ⟨x, hx⟩ := mem_sup_span.1 k
  have u : IsUnit x := not_not.1 fun n => pair_not h (comb (mem_sup_left hx) (mul_sq m n) 1 1)
  exact ⟨⟨m, h.2, fun a b e => (h.3 a (x * b) (comb e (mem_sup_left hx) x a)).imp_right (Ideal.unit_mul_mem_iff_mem _ u).1⟩,
    (Ideal.unit_mul_mem_iff_mem _ u).1 (comb self_mem (mem_sup_left hx) 1 (-1))⟩

theorem cross [IsNoetherianRing R] {r : R →+* R} (inv : ∀ x, r (r x) = x) (fix : ∀ x ∈ J, r x ∈ J) (reg : IsRegularLocalRing (R ⧸ J ⊔ span {t}))
    (ann : Ann J t γ) (pr : W.IsPrime) (le : J ⊔ span {t} ≤ W) (pair : IsPair W Y g) (hY : Y ∈ W ⊔ span {r t}) (hγ : W ⊔ span {γ} = W ⊔ span {Y * g})
    (hp : p ∈ W) (np : p ∉ J ⊔ span {t} ⊔ maximalIdeal R ^ 2) (fixK : ∀ x ∈ K, r x ∈ K) (nK : ¬ K ≤ J ⊔ span {t}) :
    ∃ X, J ≤ X ∧ IsRegularLocalRing (R ⧸ X) ∧ Apart J K X ∧ (∀ x ∈ X, r x ∈ X) ∧ X ⊔ W = W ⊔ span {g} ∧ r t ∈ W ⊔ span {Y} ∧ p ∉ X ∧ t ∉ X ∧
      ∀ a b c, a * p + b * t + c * r t ∈ X ⊔ maximalIdeal R ^ 2 → a ∈ maximalIdeal R ∧ b ∈ maximalIdeal R ∧ c ∈ maximalIdeal R := by
  have loc {x} (h : x ∈ maximalIdeal R) : r x ∈ maximalIdeal R := fun u => h (inv x ▸ u.map r)
  have Wm := le_maximalIdeal pr.1
  have JW := le_sup_left.trans le
  have Q := isPrime_of_regular reg
  obtain ⟨p1, tY⟩ := pair_left pair (loc (Wm (le self_mem))) hY
  have nt : r t ∉ W := mt mem_sup_left (pair_not p1)
  have dv {x} (h : r x ∈ J ⊔ span {t}) : ∃ y, x - r t * y ∈ J := (mem_sup_span.1 h).elim fun y h => ⟨r y, by simpa [inv] using fix _ h⟩
  have tγ := (ann γ).2 self_mem
  obtain ⟨G, hG⟩ := dv ((Q.2 (map_mul r t γ ▸ mem_sup_left (fix _ tγ))).resolve_left (nt <| le ·))
  have z : t * (r t * G) ∈ J := comb tγ hG 1 (-t)
  have G1 : G ∈ W ⊔ span {g} := by
    obtain ⟨x, hx⟩ := mem_sup_span.1 hY
    obtain ⟨y, hy⟩ := mem_sup_span.1 (hγ.le self_mem)
    exact mem_sup_span.2 ⟨x * y, (pr.2 (show r t * (G - g * (x * y)) ∈ W from comb (sub_mem hy (JW hG)) hx 1 (g * y))).resolve_left nt⟩
  have G2 : g ∈ W ⊔ span {G} := by
    obtain ⟨x, hx⟩ := mem_sup_span.1 tY
    obtain ⟨y, hy⟩ := mem_sup_span.1 (hγ.ge self_mem)
    exact mem_sup_span.2 ⟨x * y, (pr.2 (show Y * (g - G * (x * y)) ∈ W from comb (comb hy (JW hG) 1 y rfl) hx 1 (G * y))).resolve_left
      (mt mem_sup_left (pair_not pair))⟩
  have p2 := (pair_left (pair_symm p1) (sup_le' Wm pair.2 G1) G2).1
  have nG : G ∉ J ⊔ span {t} := fun h => pair_not p2 (mem_sup_left (le h))
  have ind (a b c) (h : a * p + b * t + c * r t ∈ J ⊔ span {G} ⊔ maximalIdeal R ^ 2) : a ∈ maximalIdeal R ∧ b ∈ maximalIdeal R ∧ c ∈ maximalIdeal R := by
    rw [sup_right_comm, mem_sup_span] at h
    obtain ⟨x, h⟩ := h
    obtain ⟨hx, hc⟩ := p2.3 (-x) c (comb (sup_le_sup_right JW _ h) (mem_sup_left (comb hp (le self_mem) a b rfl)) 1 (-1))
    have k : a * p + b * t ∈ J ⊔ maximalIdeal R ^ 2 := comb h (add_mem (mul_sq hx p2.1) (mul_sq hc p2.2)) 1 (-1)
    have ha : a ∈ maximalIdeal R := fun u => np ((Ideal.unit_mul_mem_iff_mem _ u).1 (by rw [sup_right_comm]; exact comb (mem_sup_left k) self_mem 1 (-b)))
    refine ⟨ha, fun u => pair_not p1 ?_, hc⟩
    exact sup_le (c := Ideal.comap r (W ⊔ maximalIdeal R ^ 2)) (fun x h => mem_sup_left (JW (fix x h)))
      ((sq (maximalIdeal R)).trans_le (Ideal.mul_le.2 fun x h y k => by rw [Ideal.mem_comap, map_mul]; exact mul_sq (loc h) (loc k)))
      ((Ideal.unit_mul_mem_iff_mem _ u).1 (comb k (mul_sq ha (Wm hp)) 1 (-1)))
  have tX : t ∉ J ⊔ span {G} := fun h => (ind 0 1 0 (mem_sup_left (by simpa))).2.1 isUnit_one
  have sX : r t ∉ J ⊔ span {G} := fun h => (ind 0 0 1 (mem_sup_left (by simpa))).2.2 isUnit_one
  have rX : IsRegularLocalRing (R ⧸ J ⊔ span {G}) := by
    refine regular_of_cut (a := t) ?_ fun x h => ?_
    · rw [sup_right_comm]; exact regular_cut reg p2.1 fun h => pair_not p2 (sup_le_sup_right le _ h)
    obtain ⟨w, h⟩ := mem_sup_span.1 h
    obtain ⟨y, k⟩ := mem_sup_span.1 ((Q.2 (show G * w ∈ _ from comb (mem_sup_left h) self_mem (-1) x)).resolve_left nG)
    exact comb (sup_le' le_sup_left (comb (mem_sup_left hG) self_mem 1 (r t)) ((ann (x - G * y)).1 (comb h k 1 G))) self_mem 1 y
  have X := isPrime_of_regular rX
  refine ⟨_, le_sup_left, rX, fun x hx h => ?_, fun x h => sup_le' (W := Ideal.comap r (J ⊔ span {G})) (fun x h => mem_sup_left (fix x h)) ?_ h,
    le_antisymm (sup_le (sup_le' (le_sup_of_le_left JW) G1) le_sup_left) (sup_le' le_sup_right (sup_le' le_sup_right (mem_sup_left self_mem) G2)), tY,
    fun h => (ind 1 0 0 (mem_sup_left (by simpa))).1 isUnit_one, tX, ind⟩
  · obtain ⟨k, k1, k2⟩ := SetLike.not_le_iff_exists.1 nK
    obtain ⟨y, hy⟩ := dv (x := x) ((Q.2 (mem_sup_left (show k * r x ∈ J by simpa [inv] using fix _ (h _ (fixK k k1))))).resolve_left k2)
    obtain ⟨w, hw⟩ := mem_sup_span.1 ((Q.2 (show r t * y ∈ _ from comb ((Q.2 (mem_sup_left (h k k1))).resolve_left k2) (mem_sup_left hy) 1 (-1))).resolve_left
      (nt <| le ·))
    have e : x - t * (r t * w) ∈ J := comb hy hw 1 (r t)
    obtain ⟨u, hu⟩ := mem_sup_span.1 ((X.2 ((X.2 (show t * (r t * w) ∈ _ from comb hx (mem_sup_left e) 1 (-1))).resolve_left tX)).resolve_left sX)
    exact comb (comb e hu 1 (t * r t) rfl) z 1 u
  · exact (X.2 ((X.2 (mem_sup_left (show r t * (t * r G) ∈ J by simpa [inv] using fix _ z))).resolve_left sX)).resolve_left tX

end ArtinAllFields.CyclicPatchedModules.SmoothCrossing
