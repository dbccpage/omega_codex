import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Rigidity.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.CoefficientLists
namespace ArtinSoluble.L.GaugeRigidity
open Matrix Charts G G.Can Finset
open TwistRankBound (Sp)

set_option linter.unusedSectionVars false
variable {K K' Q H : Type} [Field K] [Field K'] [Fintype Q] [DecidableEq Q] [Fintype H] [DecidableEq H] [Group H]
  {g : Matrix Q Q K} {G : Matrix (Q × H) (Q × H) K}

variable (g G) in
structure Stable : Prop where
  inv : ∀ k q q' x y, G (q, k * x) (q', k * y) = G (q, x) (q', y)
  row : ∀ z q, ∑ y, G z (q, y) = g z.1 q

theorem pushes_fst : Pushes Prod.fst G g ↔ ∀ z q, ∑ y, G z (q, y) = g z.1 q := by
  simp [Pushes, sum_filter, Fintype.sum_prod_type_right]

theorem Stable.sums (h : Stable g G) : Sums g G := ⟨h.row, fun z q =>
  (Fintype.sum_equiv ((Equiv.inv H).trans (.mulRight z.2)) _ _ fun y => by simpa using (h.inv y⁻¹ q z.1 y z.2).symm).trans (h.row (q, 1) z.1)⟩

theorem Stable.act (h : Stable g G) (b) (d : Q → K) : Stable (act b d g) (act b (d ∘ Prod.fst) G) := by
  cases b
  exacts [⟨by simp [Can.act, ArtinSoluble.G.gauge, h.inv], (h.sums.gauge d).row⟩, ⟨by simp [Can.act, ArtinSoluble.G.gauge, h.inv], (h.sums.transpose.gauge d).row⟩]

theorem exists_stable [IsAlgClosed K] [Uncountable K] [IsAlgClosed K'] {r r'} {a : Bool → Finset Q → K} {A : Bool → Finset (Q × H) → K}
    (h : Purity₂.StablePair r r' Prod.fst (Set.range fun k : H => (Equiv.refl Q).prodCongr (.mulLeft k)) a A)
    {g : Pair Q K'} (hg : General r g) {S : Sp K K'} {A' : Bool → Finset (Q × H) → K'} (one : ∀ t, A' t ∅ = 1)
    (ha : ∀ t J, S.R (a t J) (pminor (g t) J)) (hA : ∀ t J, S.R (A t J) (A' t J)) :
    ∃ G : Pair (Q × H) K', (diff G).rank ≤ r' ∧ ∀ t, Stable (g t) (G t) ∧ pminor (G t) = A' t := by
  obtain ⟨g₀, P₀, r1, r2, h⟩ := h
  choose push inv e1 e2 using h
  have div {x y z : K} {x'} (h : S.R x x') (k : S.R y 1) (e : x = y * z) : S.R z x' := by
    simpa [e, k.ne_zero one_ne_zero] using h.div k one_ne_zero
  replace ha (x : Bool × Finset Q) : S.R (polys g₀ x) (polys g x) := div (ha _ _) (by simpa [pminor] using ha x.1 ∅) (e1 _ _)
  replace hA (x : Bool × Finset (Q × H)) : S.R (polys P₀ x) (A'.uncurry x) := div (hA _ _) (one x.1 ▸ hA x.1 ∅) (e2 _ _)
  obtain ⟨g₁, h1, h2, h3⟩ := hg.exists_pair (a := polys g₀) (y := polys P₀) (y' := A'.uncurry) (fun f hf => hf K g₀ r1) (S.spec (Sum.rec ha hA))
  obtain ⟨P, rk, st, e⟩ : ∃ P : Pair (Q × H) K, (diff P).rank ≤ r' ∧ (∀ t, Stable (g₁ t) (P t)) ∧ polys P = polys P₀ := by
    obtain ⟨b, d, hd, rfl⟩ := exists_act (hg.unique (S.spec ha) r1 h2 h1)
    exact ⟨_, (rank_act b (d ∘ Prod.fst) P₀).trans r2, fun t => .act ⟨fun k q q' x y => congrFun₂ (inv t _ ⟨k, rfl⟩) (q, x) (q', y),
      pushes_fst.1 (push t)⟩ b d, funext fun x => congrFun (pminor_act (d := d ∘ Prod.fst) (fun _ => hd _) b _) _⟩
  obtain ⟨U, hU⟩ := Sp.of_spec (e ▸ h3)
  have hS (t : Bool) : U.M (g₁ t) (g t) := fun i j => hU (.inl (t, i, j))
  obtain ⟨T, y, le, hT⟩ := exists_specialisation_extension U (ents P) fun V hV ⟨t, i, j⟩ => by
    suffices P t i j ∈ (algebraMap V K).range by obtain ⟨z, hz⟩ := this; exact (hz ▸ z.2 : P t i j ∈ V)
    refine integral_of_pushes (R := V) (g := of fun a b => ⟨_, hV (hS t a b)⟩)
      Prod.fst_surjective (fun J => ⟨⟨_, hV (hU (.inr (t, J)))⟩, rfl⟩) ?_ (pushes_fst.2 (st t).row) (fun X h1 h2 => ?_) i j
    · rintro ⟨q, x⟩ ⟨q', y⟩ (rfl : q = q')
      exact ⟨(Equiv.refl _).prodCongr (.mulLeft (y * x⁻¹)), by simp, rfl, Matrix.ext fun _ _ => (st t).inv ..⟩
    · obtain ⟨a, ha, b, hb, n⟩ := (hg.rigid t).irred X h1 h2
      exact ⟨a, ha, b, hb, (IsLocalRing.residue_ne_zero_iff_isUnit _).2 (isUnit_iff_exists_inv.2
        ⟨⟨_, hV ((hS t a b).inv n)⟩, Subtype.ext (mul_inv_cancel₀ ((hS t a b).ne_zero n))⟩)⟩
  have m (t : Bool) : T.M (P t) (Gauge.pairOfEntries y t) := fun i j => hT (t, i, j)
  exact ⟨Gauge.pairOfEntries y, ((m false).sub (m true)).rank_le.trans rk, fun t => ⟨⟨fun k q q' x y => (m t _ _).unique (m t _ _) ((st t).inv ..),
    fun z q => (minorSpecialisation_sum fun _ => m t _ _).unique (le (hS t _ _)) ((st t).row ..)⟩,
    funext fun J => ((m t).pminor J).unique (le (hU (.inr (t, J)))) rfl⟩⟩

theorem ev_cancel [Infinite K] {a b b' : Finset Q → K} (h0 : a ≠ 0) (h : ∀ t, ev a t * ev b t = ev a t * ev b' t) : b = b' := by
  let P (a : Finset Q → K) : MvPolynomial Q K := ev (.C ∘ a) .X
  have e (a : Finset Q → K) (t) : (P a).eval t = ev a t := by simp [P, ev]
  have : P b = P b' := mul_left_cancel₀ (a := P a) (fun k => h0 (ev_injective fun t => by rw [← e, k]; simp [ev]))
    (MvPolynomial.funext fun t => by simp only [_root_.map_mul, e, h])
  exact ev_injective fun t => by rw [← e, this, e]

theorem Stable.pminor_branch [Infinite K] (h : Stable g G) {ω : H →* ℤˣ} (bij : Function.Bijective ω) {b : Finset Q → K}
    (artin : ∀ t, ev (pminor G) (t ∘ Prod.fst) = ev (pminor g) t * ev b t) : pminor (branch G ω) = b := by
  refine ev_cancel (a := pminor g) (fun k => by simpa [pminor] using congrFun k ∅) fun t => ?_
  obtain ⟨s, hs⟩ := bij.2 (-1)
  have n : 1 ≠ s := by rintro rfl; simp at hs
  have all (x : H) : x = 1 ∨ x = s := (Int.units_eq_one_or (ω x)).imp (fun k => bij.1 (by simpa)) fun k => bij.1 (k.trans hs.symm)
  have sum (f : H → K) : ∑ x, f x = f 1 + f s := Fintype.sum_eq_add 1 s n fun x k => ((all x).elim k.1 k.2).elim
  have sq : s * s = 1 := bij.1 (by simp)
  have i (q q' : Q) (y) : G (q, s) (q', y) = G (q, 1) (q', s * y) := by rw [← h.inv s, sq]
  have j (q q' : Q) : g q q' = G (q, 1) (q', 1) + G (q, 1) (q', s) := (h.row (q, 1) q').symm.trans (sum _)
  let e : Q ⊕ Q ≃ Q × H := .ofBijective (Sum.elim (·, 1) (·, s)) ⟨by rintro (a | a) (b | b) <;> simp [n, n.symm],
    fun ⟨q, x⟩ => by obtain rfl | rfl := all x <;> simp⟩
  have key (A B : Matrix Q Q K) : (fromBlocks A B B A).det = (A + B).det * (A - B).det := by
    have : fromBlocks A B B A * fromBlocks 1 0 1 1 = fromBlocks 1 0 1 1 * fromBlocks (A + B) B 0 (A - B) := by simp [fromBlocks_multiply, add_comm]
    simpa using congrArg det this
  rw [← artin, ev_pminor, ev_pminor, ev_pminor, ← det_submatrix_equiv_self e]
  convert (key (1 + diagonal t * G.submatrix (·, 1) (·, 1)) (diagonal t * G.submatrix (·, 1) (·, s))).symm using 2
  · congr 1; ext a b; simp [j]; ring
  · congr 1; ext a b; simp [branch, sum, hs]; ring
  · ext (a | a) (b | b) <;> simp [show ⇑e = Sum.elim (·, 1) (·, s) from rfl, one_apply, n, n.symm, i, sq]

end ArtinSoluble.L.GaugeRigidity
