import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Rigidity.Defs
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Lifting
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Rigidity.RelativeGaugeLemmas

namespace ArtinSoluble.L.GaugeRigidity
open Matrix Charts G G.Can

variable {K k Q H : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field k] [IsAlgClosed k] [Uncountable k] [Fintype Q] [DecidableEq Q]
  [Fintype H] [DecidableEq H] [Group H] {p r : ℕ} [Fact p.Prime] [CharP k p]

variable (p r) in
structure Residual (S : TwistRankBound.Sp K k) (ω : H →* ℤˣ) (g : Pair Q K) (G : Pair (Q × H) K) : Prop where
  odd : p ≠ 2
  even : Even r
  surj : Function.Surjective ω
  pGroup : IsPGroup p ω.ker
  good : ∀ e, Good (g e) (G e)
  inv : ∀ e h q q' x y, G e (q, h * x) (q', h * y) = G e (q, x) (q', y)
  rank : (diff g).rank ≤ r
  integral : ∀ x, ∃ y, S.R (polys G x) y
  base : ∃ g' U : Pair Q k, (∀ e, S.M (g e) (g' e)) ∧ IsUniv id r U ∧ Spec (ents g') (ents U)
  full : ∃ a, Full id r a ∧ ∀ x, S.R (polys (fun e => branch (G e) ω) x) (a x)

variable {S : TwistRankBound.Sp K k} {ω : H →* ℤˣ} {g : Pair Q K} {G : Pair (Q × H) K}

theorem Residual.le_rank (h : Residual p r S ω g G) {ι : Type} [Fintype ι] (e : ι ↪ Q) (en : enough r ≤ Fintype.card ι) :
    r * Fintype.card H ≤ ((diff G).submatrix (Prod.map e id) (Prod.map e id)).rank := by
  obtain ⟨g', U, hg, hU, sp⟩ := h.base
  have := Classical.decEq ι
  obtain ⟨a, full, ha⟩ := h.full
  have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq k p]; exact h.odd)
  obtain ⟨S', hS'⟩ := TwistRankBound.Sp.of_spec sp
  obtain ⟨T, G', ST, hG⟩ := Rel.exists_reduction (fun t => (h.good t).toSums) h.inv h.integral hg
    fun t a b n => (hS' (t, a, b)).ne_zero (hU.ne_zero (fun _ => rfl) t n.symm)
  have gen := (hU.submatrix (fun _ => rfl) e.injective (c' := id) fun _ => rfl).general h2 (fun _ => rfl) h.even (by simpa using en)
  have key (χ : H →* ℤˣ) (a : _ → k) (s : Spec a (polys U)) (ha : ∀ x, S.R (polys (fun t => branch (G t) χ) x) (a x)) :
      r ≤ (branch ((diff G').submatrix (Prod.map e id) (Prod.map e id)) χ).rank := by
    obtain rfl : a = polys fun t => branch (G' t) χ := funext fun x => (ST (ha x)).unique
      (TwistRankBound.Sp.M.pminor (G := branch (G x.1) χ) (G' := branch (G' x.1) χ) (fun _ _ => minorSpecialisation_sum fun _ => (hG _ _ _).mul (.int _)) x.2) rfl
    convert gen.le_rank (G := fun t => (branch (G' t) χ).submatrix e e) ((s.comp fun x : Bool × Finset ι => (x.1, x.2.image e)).congr
      (fun x => congrFun (part_pminor_eq_pminor_submatrix e.injective _) x.2) fun x => congrFun (part_pminor_eq_pminor_submatrix e.injective _) x.2) using 2
    ext; simp [branch, diff, sub_mul]
  refine (Rel.le_rank h2 h.surj h.pGroup (fun n q q' x y => ?_) (key 1 _ sp.polys fun x => ?_) (key ω a (full U hU.toSkewPair) ha)).trans
    (((hG false).sub (hG true)).submatrix _ _).rank_le
  · have := fun t => (hG t _ _).unique (hG t _ _) (h.inv t n (e q) (e q') x y)
    simp [diff, this]
  · exact TwistRankBound.Sp.M.pminor (fun a b => by simpa [branch, (h.good x.1).row] using hg x.1 a b) x.2

theorem Residual.equivalent (h : Residual p r S ω g G) (big : lineCountBound r (Fintype.card H) ≤ Fintype.card Q) {P : Pair (Q × H) K}
    (e : polys P = polys G) (hP : (diff P).rank ≤ r * Fintype.card H) : Equivalent P G := by
  obtain ⟨g', U, hg, hU, sp⟩ := h.base
  replace sp : Spec (ents g) (ents U) := (S.spec (x := ents g) (x' := ents g') fun x => hg x.1 _ _).trans sp
  have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq k p]; exact h.odd)
  have pm {P : Pair (Q × H) K} (e : polys P = polys G) (t) : pminor (P t) = pminor (G t) := funext fun J => congrFun e (t, J)
  obtain ⟨P', eq, e0⟩ : ∃ P', Equivalent P P' ∧ G false = P' false := by
    obtain ⟨d, hd, k | k⟩ := hartfiel_loewy (H := P false) ((h.good false).rigid.of_spec (pm e false ▸ .refl _)) (pm e false).symm
    exacts [⟨_, ⟨d, hd, .inl fun _ => rfl⟩, k⟩, ⟨_, ⟨d, hd, .inr fun _ => rfl⟩, k⟩]
  obtain ⟨δ, hδ, b, e1⟩ : ∃ δ : Q × H → K, (∀ z, δ z ≠ 0) ∧ ∃ b, P' true = act b δ (G true) := by
    obtain ⟨d, hd, k | k⟩ := hartfiel_loewy (h.good true).rigid (pm ((Gauge.equiv_polys eq).trans e) true)
    exacts [⟨d, hd, false, k⟩, ⟨d, hd, true, k⟩]
  have hr := Gauge.equiv_rank eq hP
  rw [diff, ← e0, e1] at hr
  obtain ⟨rfl, X, c, hX, hc⟩ := Rel.exists_const h2 hU sp h.good h.rank big hδ hr
  have all w : δ w = c := by
    obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin (enough r)) (s := X.erase w.1)
      (by have := X.pred_card_le_card_erase (a := w.1); simp; omega)
    replace hf i := Finset.mem_erase.1 (hf ⟨i, rfl⟩)
    exact Rel.eq_const hU sp h.even (fun t => (h.good t).toSums) h.rank hδ hr f (by rw [Fintype.card_fin, enough]; omega) (fun i => hc _ (hf i).2)
      (h.le_rank f (by simp)) w fun i => (hf i).1
  convert eq
  ext (_ | _) a b
  · rw [e0]
  · simp [e1, act, ArtinSoluble.G.gauge, all, all a ▸ hδ a]

end ArtinSoluble.L.GaugeRigidity
