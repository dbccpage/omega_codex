import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VerticalVectors.Twist
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.VerticalErrorTwist
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing

section alg
variable {O R U : Type} [CommRing O] [CommRing R] [CommRing U] [Algebra O R] [Algebra O U]

theorem pow_mul_mem {W : U} {G : ℕ → Ideal U} {Y : Ideal U} (hG : IsRibbon W G Y) (m : ℕ) (r : U) :
    W ^ m * r ∈ G (m + 1) ↔ r ∈ Y := by
  induction m with
  | zero => simp [hG.one]
  | succ m ih => rw [pow_succ', mul_assoc, hG.mul, ih]

theorem err_deriv {f : R →ₐ[O] U} {w r : R} {I : ℕ → Ideal R} {J : Ideal R} {G : ℕ → Ideal U} {Y : Ideal U} {m : ℕ}
    (hI : IsRibbon w I J) (hG : IsRibbon (f w) G Y) (eJ : Y.comap f = J) (hr : r ∈ J)
    {d : R →ₗ[O] R} (hd : d ∈ Tan (AlgHom.id O R) ∅) {Dd : U →ₗ[O] U} (hD : Dd ∈ Tan (AlgHom.id O U) ∅)
    (dI : ∀ x ∈ I (m + 1), d x ∈ I (m + 1)) (DG : ∀ x ∈ G (m + 1), Dd x ∈ G (m + 1)) (com : ∀ x, Dd (f x) = f (d x))
    (dw : d w = 0) (dr : d r = 0) {a b : U} (E : Err w I f G m r a b) : b * Dd a - a * Dd b ∈ Y := by
  obtain ⟨u, hu, s, hs⟩ := hI.flat (m + 1) r (by rw [hI.one]; exact hr)
  have eqd : d (u * r - w * s) = d u * r - w * d s := by
    simp [hd.1, dw, dr, mul_comm r]
  have hs' : d u * r - w * d s ∈ I (m + 1) := eqd ▸ dI _ hs
  have H1 : b * f (u * r - w * s) - a * f u * f w ^ m ∈ G (m + 1) := E u s hs
  have H2 : b * f (d u * r - w * d s) - a * f (d u) * f w ^ m ∈ G (m + 1) := E _ _ hs'
  have H3 := DG _ H1
  have DW : Dd (f w ^ m) = 0 := tan_pow hD (by rw [com, dw, map_zero]) m
  rw [map_sub, hD.1, hD.1 (a * f u), hD.1 a, com (u * r - w * s), com u, eqd, DW] at H3
  simp only [AlgHom.id_apply] at H3
  have key : f w ^ m * ((a * Dd b - b * Dd a) * f u) ∈ G (m + 1) := by
    have := sub_mem (Ideal.mul_mem_left _ b (sub_mem H3 H2)) (Ideal.mul_mem_left _ (Dd b) H1)
    convert this using 1
    ring
  refine (hG.prime.mem_or_mem ((pow_mul_mem hG m _).1 key)).elim (fun h => ?_) fun h => absurd (eJ ▸ Ideal.mem_comap.2 h) hu
  simpa using neg_mem h

theorem deriv_cross {R : Type} [CommRing R] [IsDomain R] {A B A' B' dA dB dA' dB' : R} (h : A * B' = A' * B) (hB' : B' ≠ 0)
    (h' : dA * B' + A * dB' = dA' * B + A' * dB) (e : B' * dA' = A' * dB') : B * dA = A * dB := by
  have : B' * B' * (B * dA - A * dB) = 0 := by
    linear_combination (B * B') * h' + (B * B) * e - (B' * dB + B * dB') * h
  simpa [hB', sub_eq_zero] using this

end alg

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n b m : ℕ} {S : D.K.Lev}
  {I : ℕ → Ideal (𝕋 O D.K n)} {V : ℕ → Ideal (𝔹 O D)} {𝔩 : Ideal (𝔹 O D)} {𝔶 : Ideal (𝒰 O D.K n)}

theorem data_w : data O D.K n (uT O D.K n).w = (uS O D.K n).w :=
  congrArg (fun P => P.w) (map_data (O := O) (F := D.K) (n := n))

theorem err_one (F : IsFamily I 𝔶 b S) (hV : IsLocal V 𝔩) (U : IsUnobstructed₃ 𝔶 S) (hb : b + 2 * D.b ≤ n) {v : DistinguishedWildPrimes D} {g : Dec v.1.1}
    (hr : (uT O D.K n).f S v g ∉ hecke ((blk D b).locus 𝔶 S)) : ErrorRationalFunction I V 𝔶 b S m v g 1 0 := by
  intro u s h
  have hG := hV.ribbon U hb
  have hu : u ∈ hecke ((blk D b).locus 𝔶 S) := by
    have h₁ := F.anti (Nat.le_add_left 1 m) h
    rw [F.one] at h₁
    have hw : (uT O D.K n).w ∈ hecke ((blk D b).locus 𝔶 S) := by
      have := (F.mul 0 1).2 (by rw [F.zero]; trivial)
      rwa [mul_one, F.one] at this
    have := add_mem h₁ (Ideal.mul_mem_right s _ hw)
    rw [sub_add_cancel] at this
    exact (F.prime.mem_or_mem this).resolve_right hr
  unfold Jet
  rw [zero_mul, zero_sub, neg_mem_iff, one_mul, mul_comm, data_w]
  exact (pow_mul_mem hG m _).2 hu

theorem exists_err_twist (F : IsFamily I 𝔶 b S) (hV : IsLocal V 𝔩) (U : IsUnobstructed₃ 𝔶 S) (hb : b + 2 * D.b ≤ n)
    (hm : Into I V 𝔶 b S m) (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (hr : (uT O D.K n).f S v g ∈ hecke ((blk D b).locus 𝔶 S)) :
    ∃ α, ∃ β ∉ (blk D b).locus 𝔶 S, ErrorRationalFunction I V 𝔶 b S m v g α β ∧ ∀ ξ ∈ S.homs O, (∀ w : D.K.Prime, Wild w → ∀ g ∈ Dec w, ξ g = 0) →
      ∀ Dd ∈ Tan (AlgHom.id O (𝒰 O D.K n)) ∅, (uS O D.K n).map Dd = (uS O D.K n).tw (algebraMap O _ ∘ ξ) →
        (∀ r ∈ blockTriangularIdeal O D n b S, Dd r ∈ blockTriangularIdeal O D n b S) → β * Dd α - α * Dd β ∈ (blk D b).locus 𝔶 S := by
  have hG : IsRibbon (data O D.K n (uT O D.K n).w) (galois V 𝔶 b S) ((blk D b).locus 𝔶 S) := by
    rw [data_w]; exact hV.ribbon U hb
  obtain ⟨α, β, hβ, hi⟩ := F.toIsRibbon.isRat_err (f := (data O D.K n).toRingHom) (m := m) hG rfl hm hr
  refine ⟨α, β, hβ, (hi α β).2 (by simp), fun ξ hξ hw Dd hD eD ht => ?_⟩
  have hv : ∀ w ∈ DistinguishedWildPrimes D, ∀ g ∈ Dec w.1, ξ g = 0 := fun w _ => hw w.1 w.2
  obtain ⟨d, hd, ed⟩ := exists_twistT (O := O) (D := D) (n := n) (algebraMap O _ ∘ ξ)
  refine err_deriv F.toIsRibbon hG rfl hr hd hD (fun x hx => F.twist ξ hξ hv d hd ed _ x hx)
    (twist_galois hD eD hv hb hG.prime ht _) (twist_data hD eD hd ed) (congrArg (fun P => P.w) ed) ?_ ((hi α β).2 (by simp))
  rw [Dat.f, map_sub, twist_T hξ hd ed (hv v v.2 g g.2), map_sum, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ => (congrArg (fun P => P.δ v g i) ed).trans ?_
  simp [Dat.tw, Par.tw, hv v v.2 g g.2]

end ArtinAllFieldsProofs.VerticalErrorTwist
