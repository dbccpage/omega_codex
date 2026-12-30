import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine.PeriodRing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine.MonoidRing.TiltAlgebraicallyClosed
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Far
open C.Rec (Unif)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [IsUltrametricDist K] {U : Unif p K} {T : Type} [NormedField T] [IsUltrametricDist T] {r : C.Rec.LF.O K →+* T}

open IsLocalRing C.Rec.LF in
theorem exists_teich (U : Unif p K) : ∃ t : ResidueField (O K) →*₀ K, (∀ a, ‖t (residue _ a) - a‖ < 1) ∧ P.Bdry.Tilting.AddMod p t := by
  have : ∀ x, ∃! t : O K, t ^ p ^ U.f = t ∧ residue _ t = x := residue_surjective.forall.2 fun a => by
    obtain ⟨t, h, u⟩ := U.existsUnique_digit a.2
    exact ⟨⟨t, norm_digit U h.1⟩, ⟨Subtype.ext h.1, ((residue_eq _ _).2 h.2).symm⟩, fun y k => Subtype.ext (u y ⟨congrArg Subtype.val k.1, (residue_eq _ _).1 k.2.symm⟩)⟩
  choose t h u using this
  beta_reduce at h u
  obtain ⟨m, hm⟩ : ∃ m : ResidueField (O K) →*₀ K, ∀ x, m x = t x := ⟨⟨⟨fun x => t x, by simp [← u 0 0 (by simp [NeZero.ne])]⟩, by simp [← u 1 1 (by simp)],
    fun x y => by simp [← u (x * y) (t x * t y) (by simp [mul_pow, h])]⟩, fun _ => rfl⟩
  refine ⟨m, fun a => by rw [hm, ← residue_eq, (h _).2], fun x y => ?_⟩
  obtain rfl | x0 := eq_or_ne x 0
  · simp; positivity
  have := GaussMonoidRing.finite_res U
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (le_max_of_le_left (m.toMonoidHom.isOfFinOrder x0.isUnit.isOfFinOrder).norm_eq_one.ge))
  obtain ⟨z, e⟩ : ∃ z, t x + t y + z = t (x + y) := add_left_surjective _ _
  obtain ⟨a, ha⟩ := exists_add_pow_prime_pow_eq hp.out (t x) (t y) U.f
  obtain ⟨b, hb⟩ := exists_add_pow_prime_pow_eq hp.out (t x + t y) z U.f
  obtain ⟨q, hq⟩ := exists_add_of_le (GaussMonoidRing.two_le U)
  rw [e, ha, (h _).1, (h _).1, (h _).1, hq] at hb
  have z0 : residue _ z = 0 := by simpa only [map_add, h, add_eq_left] using congrArg (residue _) e
  obtain ⟨c, rfl⟩ : (p : O K) ∣ z := ((residue_ne_zero_iff_isUnit (1 - z ^ (q + 1))).1 (by simp [z0])).dvd_mul_right.1
    ⟨t x * t y * a + (t x + t y) * z * b, by linear_combination hb + e⟩
  simpa [hm, ← e, sub_sub] using norm_mul_le_of_le (C.Rec.LF.norm_p p K).le (mem_O.1 c.2)

variable (U) in
theorem nonempty_untilt (Ω : Geo p) : Nonempty (Untilt U Ω) := by
  have np : ‖(p : Ω)‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℂ_[p] Ω), norm_algebraMap', C.Rec.LF.norm_p]
  obtain ⟨T, _, _, _, s, ns, add, surj⟩ := P.Bdry.Tilting.exists_tilt np
  have := Tilt.ultra ns add
  have := Tilt.complete ns add np surj
  have := Tilt.closed ns add np surj
  have := GaussMonoidRing.finite_res U
  have : CharP (IsLocalRing.ResidueField (C.Rec.LF.O K)) p := (CharP.charP_iff_prime_eq_zero hp.out).2 ((C.Rec.LF.residue_eq_zero (p : C.Rec.LF.O K)).2 (C.Rec.LF.norm_p_lt p K))
  obtain ⟨t, t1, t2⟩ := exists_teich U
  obtain ⟨τ⟩ := C.Rec.LF.nonempty_emb p K
  obtain ⟨g, hg : ∀ x, s (g x) = algebraMap ℂ_[p] Ω (τ (t x))⟩ := add.lift surj (m := ((algebraMap ℂ_[p] Ω).comp τ.toRingHom).toMonoidWithZeroHom.comp t) fun x y => by
    simpa [← map_sub, C.Rec.norm_emb] using t2 x y
  obtain ⟨r, hr⟩ : ∃ r : C.Rec.LF.O K →+* T, ∀ a, ∃ b, b ^ p ^ U.d τ = IsLocalRing.residue _ a ∧ r a = g b :=
    ⟨g.comp ((P.Bdry.Tilting.rt p (U.d τ)).toRingHom.comp (IsLocalRing.residue _)), fun a => ⟨_, P.Bdry.Tilting.root_pow_prime_pow _ _, rfl⟩⟩
  obtain ⟨P, h⟩ := GaussMonoidRing.exists_per U r
  choose l l1 l2 l3 using fun σ : C.Rec.Emb p K => h Ω ((algebraMap ℂ_[p] Ω).comp σ.toRingHom) (s.toMonoidHom ^ p ^ U.d σ) (Real.log (p ^ U.d σ))
    (by simp [C.Rec.norm_emb]) (fun x => by rw [Real.exp_log (by have := hp.out.pos; positivity), ← Nat.cast_pow, Real.rpow_natCast]; simp [ns])
    (fun x y a b => by
      change ‖s (x + y) ^ p ^ U.d σ - s x ^ p ^ U.d σ - s y ^ p ^ U.d σ‖ ≤ _
      simp only [← map_pow, add_pow_char_pow]
      exact ((add _ _).trans (mul_le_of_le_one_right (by positivity) (by simp [ns, pow_le_one₀, a, b]))).trans
        ((C.Rec.LF.norm_p p K).ge.trans (U.max _ (C.Rec.LF.norm_p_lt p K))))
    (fun a => by
      obtain ⟨b, b1, b2⟩ := hr a
      have d : ∀ x, t x ^ p ^ U.f = t x := fun x => by rw [← map_pow, GaussMonoidRing.pow_res]
      have e : τ (t b) ^ p ^ U.d σ = σ (t b) ^ p ^ U.d τ := C.Rec.LF.digit_unique (n := p ^ U.f) (a := σ (t b) ^ p ^ U.d τ)
        (by rw [Nat.cast_pow, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (C.Rec.LF.norm_p_lt p _) U.f_pos.ne')
        (by rw [norm_pow, C.Rec.norm_emb]; exact pow_le_one₀ (norm_nonneg _) (C.Rec.LF.norm_digit U (d b)))
        ⟨by rw [pow_right_comm, ← map_pow, d], U.residue σ τ _ (C.Rec.LF.norm_digit U (d b))⟩ ⟨by rw [pow_right_comm, ← map_pow, d], by simp⟩
      change ‖s (r a) ^ p ^ U.d σ - algebraMap ℂ_[p] Ω (σ a)‖ ≤ _
      rw [b2, hg, ← map_pow, e, ← map_pow, ← map_pow, b1, ← map_sub, ← map_sub, norm_algebraMap', C.Rec.norm_emb]
      exact U.max _ (t1 a))
  exact ⟨⟨T, s, ns, fun x y => by simpa only [ns, np] using add x y,
    fun u h => (surj u h).imp fun x h n y e => by rw [← h, ArtinSoluble.P.Bdry.Tilting.root_eq_iff_eq_pow.2 e.symm], r, P, l, l1, l2, l3⟩⟩

end ArtinSoluble.L.BerkovichSpaces.Far
