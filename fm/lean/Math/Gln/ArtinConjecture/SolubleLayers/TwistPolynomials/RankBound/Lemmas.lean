import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound.LinearAlgebra
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Gauge
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Gauge.Valuations
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Gauge.RelativeGauge
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Minors
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.SkewPairs

namespace ArtinSoluble.G.TwistRankBound
open Matrix Charts

variable {K K' I J R R' : Type} [Field K] [Field K'] [CommRing R] [CommRing R'] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] {r : ℕ}

theorem inC_polys_of_rank_le {G : Pair I K} (h : (diff G).rank ≤ r) : InC r (polys G) := fun _ hf => hf K G h

theorem inC_of_spec {a : Bool × Finset I → R} {b : Bool × Finset I → R'} (h : InC r a) (s : Spec a b) : InC r b :=
  fun f hf => s f (h f hf)

theorem inC_part {a : Bool → Finset I → R} (h : InC r a.uncurry) {k : J → I} (hk : Function.Injective k) :
    InC r (fun e => part k (a e)).uncurry := fun f hf => by
  have := h (f.rename fun x => (x.1, x.2.image k)) fun F _ G hG => by
    rw [MvPolynomial.aeval_rename, ← hf F (fun e => (G e).submatrix k k) ((rank_submatrix_le (diff G) k k).trans hG)]
    congr 2; exact funext fun x => congrFun (part_pminor_eq_pminor_submatrix hk _) x.2
  rwa [MvPolynomial.aeval_rename] at this

theorem rank_matrixResolventSlope {G : Pair I K} {t : I → K} (ht : ∀ e, ev (pminor (G e)) t ≠ 0) :
    (diff fun e => matrixResolventSlope (G e) t).rank ≤ (diff G).rank := by
  simp only [ev_pminor] at ht
  have k : ∀ e, matrixResolventSlope (G e) t * (1 + diagonal t * G e) = G e := fun e => nonsing_inv_mul_cancel_right _ _ (ht e).isUnit
  rw [← rank_mul_eq_left_of_isUnit_det _ _ (ht true).isUnit]
  refine (congrArg Matrix.rank ?_).trans_le (rank_mul_le_right (1 - matrixResolventSlope (G false) t * diagonal t) (diff G))
  simp only [diff]
  linear_combination (norm := noncomm_ring) k false - k true

theorem inC_slope {a : Bool → Finset I → K} (h : InC r a.uncurry) {t : I → K} (ht : ∀ e, ev (a e) t ≠ 0) :
    InC r (fun e => slope (a e) t).uncurry := by
  obtain ⟨k, _, _, G, hG, s⟩ := Gauge.exists_pair_spec_polys_of_inC h
  obtain ⟨L, _, _, _, ⟨j⟩⟩ := Gauge.exists_big k
  have s1 : Spec (ents (Gauge.pmap j G)) (ents G) := Gauge.spec_inj j.injective (ents G)
  have s2 : Spec (ents G) (ents (Gauge.pmap j G)) := Gauge.spec_map j (ents G)
  generalize Gauge.pmap j G = H at s1 s2
  obtain ⟨x, gen⟩ := exists_generic (σ' := I) (polys H)
  obtain ⟨S, hS⟩ := Sp.of_spec (gen K _ t (s1.polys.trans s))
  have h1 : ∀ e J, S.R (pminor (H e) J) (a e J) := fun e J => hS (.inl (e, J))
  have h2 : ∀ i, S.R (x i) (t i) := fun i => hS (.inr i)
  have n := fun e => (Sp.ev (h1 e) h2).ne_zero (ht e)
  refine inC_of_spec (inC_polys_of_rank_le ((rank_matrixResolventSlope n).trans (s2.rank_le.trans hG))) (S.spec fun y => ?_)
  have := Sp.slope (h1 y.1) h2 (ht _) y.2
  rwa [slope_pminor (n _).isUnit] at this

variable [IsAlgClosed K] [Uncountable K] [IsAlgClosed K'] [Uncountable K'] {U : Pair I K'}

theorem exists_lift {G : Pair I K} (hU : ∀ e, Rigid (U e)) {o : I} (ho : ∀ e a, a ≠ o → U e o a ≠ 0)
    (s : Spec (polys G) (polys U)) :
    ∃ G' : Pair I K, polys G' = polys G ∧ Spec (ents G') (ents U) := by
  obtain ⟨x, gen⟩ := exists_generic (σ' := Bool × I × I) (polys G)
  obtain ⟨V, Ω, _, j, f, y, _, y1, y2⟩ := Gauge.exists_place (gen K' _ (ents U) s)
  have : Infinite (IsLocalRing.ResidueField V) := Gauge.infinite_residue (R := V) (K := K)
  let S : Sp K Ω := ⟨V, algebraMap V K, f, Subtype.val_injective, fun a h => h.isUnit.of_map f a⟩
  have sj : Spec (ents (Gauge.pmap j U)) (ents U) := Gauge.spec_inj j.injective (ents U)
  suffices ∀ e, ∃ G', pminor G' = pminor (G e) ∧ S.M G' ((U e).map j) by
    choose G' a b using this
    exact ⟨G', funext fun x => congrFun (a x.1) x.2, Spec.trans (S.spec fun x => b x.1 x.2.1 x.2.2) sj⟩
  intro e
  obtain ⟨H, d, d0, h1, h2⟩ : ∃ H d, (∀ i, d i ≠ 0) ∧ pminor H = pminor (G e) ∧ S.M H (gauge d ((U e).map j)) := by
    obtain ⟨c, Y, c0, hY⟩ := exists_integral_gauge (R := V) (G := G e) fun J => ⟨_, y1 (.inl (e, J))⟩
    have m : S.M (gauge c (G e)) (Y.map f) := hY ▸ fun a b => ⟨Y a b, rfl, rfl⟩
    obtain ⟨d, d0, q | q⟩ := hartfiel_loewy (G := Y.map f) ((hU e).of_spec (G := (U e).map j) (sj.polys.comp fun J => (e, J)))
      (funext fun J => ((m.pminor J).unique ⟨_, y1 (.inl (e, J)), y2 _⟩ (congrFun (pminor_gauge c0 _) J)).trans
        (congrFun (Gauge.polys_pmap j U) (e, J)).symm)
    · exact ⟨_, d, d0, pminor_gauge c0 _, q ▸ m⟩
    · refine ⟨_, d⁻¹, fun i => inv_ne_zero (d0 i), (pminor_transpose _).trans (pminor_gauge c0 _), fun a b => ?_⟩
      refine (congrArg (S.R _) ?_).mp (m b a)
      rw [q]; simp [gauge]; ring
  have : ∀ a, ∃ c, S.R c (d o / d a) := fun a => by
    by_cases n : a = o
    · exact ⟨1, by simpa [n, d0] using Sp.R.one⟩
    have u : j (U e o a) ≠ 0 := (map_ne_zero j).2 (ho e a n)
    refine ⟨_, (congrArg (S.R _) ?_).mp ((h2 o a).div ⟨_, y1 (.inr (e, o, a)), y2 _⟩ u)⟩
    simp [gauge, ents]; field_simp
  choose c hc using this
  have n := fun a => div_ne_zero (d0 o) (d0 a)
  refine ⟨gauge c H, (pminor_gauge (fun a => (hc a).ne_zero (n a)) _).trans h1, fun a b =>
    (congrArg (S.R _) ?_).mp (((hc a).mul (h2 a b)).div (hc b) (n b))⟩
  simp only [gauge, of_apply]; field_simp [d0 o, d0 a, d0 b]

theorem exists_const (hU : IsUniv id r U) {S : Sp K K'} {G : Matrix I I K} (s : S.M G (U true)) {d : I → K}
    (hd : ∀ i, d i ≠ 0) {b : ℕ} (h : (G - gauge d G).rank ≤ b) (big : Fintype.card J + 100 * (b + 1) ≤ Fintype.card I) :
    ∃ k : J ↪ I, ∀ a b, d (k a) = d (k b) := by
  obtain ⟨Y, h1, h2⟩ := Gauge.const_of_rank (F := (⊥ : Subring K)) (H := G) (H' := G) (fun k a b n =>
    Gauge.indep_of_forall_spec (Ω := K') fun x => by
      let X := Function.extend (Prod.map a b) x 0
      have := (hU.spec (fun _ => of fun i j => X (i, j) - X (j, i)) ⟨fun _ _ _ => by simp, by simp [diff]⟩).comp
        fun t : Fin k × Fin k => (true, a t.1, b t.2)
      refine (S.spec fun t : Fin k × Fin k => s (a t.1) (b t.2)).trans ((congrArg (Spec _) (funext fun t => ?_)).mp this)
      change Function.extend (Prod.map a b) x 0 (Prod.map a b t) - Function.extend (Prod.map a b) x 0 (b t.2, a t.1) = _
      rw [(a.injective.prodMap b.injective).extend_apply,
        Function.extend_apply' _ _ _ fun ⟨u, e⟩ => n u.1 t.2 (congrArg Prod.fst e)]
      simp) hd h (by simp)
  obtain ⟨k⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := {i // i ∉ Y}) (by simp; omega)
  exact ⟨k.trans (.subtype _), fun a b => h2 _ (k a).2 _ (k b).2⟩

end ArtinSoluble.G.TwistRankBound
