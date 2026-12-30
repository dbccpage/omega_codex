import Gln.GaussianModel.Cohomology.Family.Smooth.Free

noncomputable section
namespace GaussianCohomology.Family.Smooth
open Finset Function CategoryTheory RamanujanBound RamanujanBound.Variety RamanujanBound.Variety.Rep
open GaussianFoundations.Laurent (OpField)
variable {k R J : Type} [Field k] [Fintype J] [DecidableEq J] [OpField R] [Algebra k R]

structure Presented (K : (space k J).Rep R) (o : ℤ) (e : R) (ξ : J → R) (g : K) : Prop where
  tame : Tame K
  mem : g ∈ K.deg o
  fix : e • g = g
  comm (i l : J) : xm k (.single i 1) • ξ l • g = xm k (.single l 1) • ξ i • g
  gen (a : ℤ) : ∀ x ∈ K.deg a, ∃ w : Mono J (a - o) → R, ∑ m, xm k m.1 • w m • g = x
  rel (a : ℤ) (T : Submodule R (Mono J (a - o) → R)) :
    (∀ (m n : Mono J (a - o)) i l, m.1 + .single i 1 = n.1 + .single l 1 → Pi.single m (ξ i) - Pi.single n (ξ l) ∈ T) →
    ∀ w : Mono J (a - o) → R, ∑ m, xm k m.1 • w m • g = 0 → (w · * e) ∈ T

variable (k) in
theorem exists_presented [Nonempty J] (o : ℤ) {e : R} {ξ : J → R} (idem : e * e = e) (fix : ∀ i, ξ i * e = ξ i) :
    ∃ (K : (space k J).Rep R) (g : K), Presented K o e ξ g := by
  obtain ⟨L, g, f⟩ := exists_free k R J o (R ∙ e)
  obtain ⟨M, g', f'⟩ := exists_free k R J (o + 1) (J × J → R)
  let v : R ∙ e := ⟨e, Submodule.mem_span_singleton_self e⟩
  have mem (i : J) w : xm k (.single i 1) • g w ∈ L.deg (o + 1 : ℤ) := monomial_smul_mem_deg (f.mem w) (by simp [wt_eq, add_comm])
  obtain ⟨u, h⟩ := f'.desc (E := L) (Fintype.linearCombination R fun p => ⟨_, sub_mem (mem p.1 (ξ p.2 • v)) (mem p.2 (ξ p.1 • v))⟩)
  replace h z : u (g' z) = ∑ p : J × J, (xm k (.single p.1 1) • g (z p • ξ p.2 • v) - xm k (.single p.2 1) • g (z p • ξ p.1 • v)) := by
    simp [h, Fintype.linearCombination_apply, smul_comm (xm k _) (_ : R)]; rfl
  obtain ⟨K, q, ex, s⟩ : ∃ (K : (space k J).Rep R) (q : L ⟶ K), Exact u.hom q.hom ∧ Surjective q.hom :=
    ⟨_, toCoker u, Mod.exact_toQuot u.mod, Submodule.mkQ_surjective _⟩
  have := f.tame; have := f'.tame
  have lin (c : R) : c • q (g v) = q (g (c • v)) := ((q.lin ∘ₗ g).map_smul ..).symm
  refine ⟨K, q (g v), .right ex s, q.mod.map_mem (f.mem v), (lin e).trans congr(q (g $(Subtype.ext idem))), fun i l => ?_, fun a x d => ?_, fun a T m w z => ?_⟩
  · have : q (u (g' (Pi.single (i, l) 1))) = 0 := ex.apply_apply_eq_zero _
    rw [h, sum_eq_single (i, l) (by simp +contextual) (by simp), map_sub, sub_eq_zero] at this
    simpa only [lin, Pi.single_eq_same, one_smul, q.mod.hom.map_smul] using this
  · obtain ⟨y, m, rfl⟩ := Mod.exists_preimage q.mod d (s x)
    obtain ⟨w, rfl⟩ := f.gen a y m
    choose c h using fun m => Submodule.mem_span_singleton.1 (w m).2
    exact ⟨c, by simp only [lin, map_sum, q.mod.hom.map_smul, fun m => (Subtype.ext (h m) : c m • v = w m)]⟩
  obtain ⟨C, hC⟩ : ∃ C : L →+ Mono J (a - o) → R, ∀ (m : Mono J (a - o)) w, C (xm k m.1 • g w) = Pi.single m w.1 := by
    choose c a b using f.coef
    refine ⟨.mk' (fun x m => c m.1 x) (by simp [funext_iff]), fun m w => funext fun n => ?_⟩
    obtain rfl | h := eq_or_ne m n
    exacts [by simp [a], by simp [b _ _ _ (Subtype.val_injective.ne h), h]]
  obtain ⟨y, d, eq⟩ := Mod.exists_preimage u.mod (g := a) (n := ∑ m, xm k m.1 • g (w m • v)) (sum_mem fun m _ => monomial_smul_mem_deg (f.mem _) (by omega))
    ((ex _).1 (by simpa only [lin, map_sum, q.hom.map_smul] using z))
  obtain ⟨z, rfl⟩ := f'.gen a y d
  replace eq := congr(C $eq)
  simp only [map_sum, hC, univ_sum_single, u.mod.hom.map_smul, h, smul_sum, smul_sub, map_sub, smul_smul (xm k _), ← monomialForm_add] at eq
  refine Set.mem_of_eq_of_mem eq.symm (T.sum_mem fun n _ => T.sum_mem fun p _ => ?_)
  have deg (i : J) : wt (n.1 + .single i 1) = a - o := by rw [map_add, n.2]; simp [wt_eq]; ring
  rw [hC ⟨_, deg _⟩, hC ⟨_, deg _⟩]
  simpa [v, fix, smul_sub, ← Pi.single_smul] using T.smul_mem (z n p) (m ⟨_, deg p.1⟩ ⟨_, deg p.2⟩ p.2 p.1 (add_right_comm ..))

omit [DecidableEq J] in
theorem exists_common {m n : J →₀ ℕ} {i l : J} (h : m + .single i 1 = n + .single l 1) (ne : i ≠ l) : ∃ c : J →₀ ℕ, m = c + .single l 1 ∧ n = c + .single i 1 := by
  obtain ⟨c, rfl⟩ := le_iff_exists_add'.1 (Finsupp.single_le_iff.2 (show 1 ≤ m l by have := congr($h l); simp [ne] at this; omega))
  exact ⟨c, rfl, add_right_cancel (h.symm.trans (add_right_comm ..))⟩

theorem Presented.exists_monomials {K : (space k J).Rep R} {o e ξ g} (h : Presented K o e ξ g) :
    ∃ v : (J →₀ ℕ) → K, ∀ m i, v (m + .single i 1) = xm k m • ξ i • g := by
  have : FactorsThrough (fun p : (J →₀ ℕ) × J => xm k p.1 • ξ p.2 • g) fun p => p.1 + .single p.2 1 := by
    rintro ⟨m, i⟩ ⟨n, l⟩ e
    obtain rfl | ne := eq_or_ne i l
    · rw [show m = n from add_right_cancel e]
    obtain ⟨c, rfl, rfl⟩ := exists_common (m := m) (n := n) (i := i) (l := l) e ne
    simp only [monomialForm_add, mul_smul, h.comm l]
  exact ⟨_, fun m i => this.extend_apply 0 (m, i)⟩

end GaussianCohomology.Family.Smooth
