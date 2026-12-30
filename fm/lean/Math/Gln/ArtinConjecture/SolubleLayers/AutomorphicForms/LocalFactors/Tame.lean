import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.SumOfCharacters
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.TameGauss
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.MeasurePushforward
noncomputable section
namespace ArtinSoluble.X.D10
namespace Tm
open C.Zeta.TateFactors C.Zeta.FunctionalEquation₂ LocalCorrespondence.LF Z Filter
open LocalCorrespondence (lf)
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

theorem near_one {z : ℂ_[p]} {n : ℕ} (h : z ^ p ^ n = 1) : ‖z - 1‖ < 1 := by
  have z1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) (NeZero.ne (p ^ n))).1 (by rw [← norm_pow, h, norm_one])
  obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) (⟨z, z1.le⟩ - 1 : (NormedField.valuation (K := ℂ_[p])).integer) 1 n
  rw [sub_add_cancel, one_pow, mul_one, mul_assoc] at e
  generalize _ * r = s at e
  have e : z ^ p ^ n = (z - 1) ^ p ^ n + 1 + p * s.1 := congrArg Subtype.val e
  rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (p ^ n)), ← norm_pow, show (z - 1) ^ p ^ n = -(p * s.1) by linear_combination h - e, norm_neg, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (Weil.norm_nat.2 dvd_rfl) s.2

set_option maxHeartbeats 600000 in
theorem tame_pt {a} (A : LocalCorrespondence.IsArt a) (x : WeilDeligneTheory.Pt) (ι : ℂ →+* ℂ_[p]) (odd : p ≠ 2) (nd : ¬ p ∣ x.v.asIdeal.absNorm) {G : Subgroup GQ} {v : QPlace} {τ φ : GQ}
    (θ : (lf x.v).W →* GQ) (mem : ∀ u, θ u ∈ v.D ⊓ G) (inertia : ∀ s ∈ v.I ⊓ G, ∃ u, deg u = 0 ∧ θ u = s) (frob : ∀ u, deg u = -1 → Z.IsFrob G v (θ u))
    (t : τ ∈ v.I ⊓ G) (f : Z.IsFrob G v φ)
    (gen : ∀ (χ : GQ → ℂ_[p]) (n : ℕ), Z.IsChar (v.D ⊓ G) .univ χ → (∀ g ∈ v.I ⊓ G, χ g ^ p ^ n = 1) → χ τ = 1 → ∀ g ∈ v.I ⊓ G, χ g = 1) :
    ∃ (g : Polynomial ℂ_[p]) (d c : _), (∀ i, g.coeff i ∈ WittSubring p) ∧ g.eval 1 = -1 ∧ d ∈ v.D ⊓ G ∧ c ∈ UnramifiedUnits p ∧
      ∀ {μ : x.Kˣ →* ℂˣ} {γ : GQ → ℂ_[p]} {n : ℕ}, Continuous μ → Z.IsChar (v.D ⊓ G) .univ γ → (∀ g ∈ v.I ⊓ G, γ g ^ p ^ n = 1) →
        (∀ u, ι (μ (a (lf x.v) u)) = γ (θ u)) → WeilDeligneTheory.cond x μ ≤ 1 ∧ (WeilDeligneTheory.cond x μ = 0 ↔ γ τ = 1) ∧ ι (sat x μ) = (if γ τ = 1 then γ φ else 0) ∧
          ι (eZero x μ) = γ d * c * g.eval (γ τ) := by
  obtain ⟨Φ, hΦ, rfl⟩ : ∃ Φ, deg Φ = -1 ∧ θ Φ = φ := by
    obtain ⟨Φ, h⟩ := Form.FC.exists_frob (lf x.v)
    obtain ⟨u, d, e⟩ := inertia _ (frob_div (frob Φ h) f)
    exact ⟨Φ * u, by rw [Weil.deg_mul, h, d, add_zero], by rw [θ.map_mul, e, mul_inv_cancel_left]⟩
  have I (u) (d : deg u = 0) : θ u ∈ v.I ⊓ G := by
    have := frob_div f (frob (Φ * u) (by rw [Weil.deg_mul, hΦ, d, add_zero]))
    rwa [θ.map_mul, inv_mul_cancel_left] at this
  obtain ⟨τ, τ0, rfl⟩ := inertia τ t
  obtain ⟨M, M0, hM⟩ := exists_order x (u := a (lf x.v) τ) (by rw [WeilDeligneTheory.F.mem_completionUnits_iff_ord, ord_artin_eq_neg_deg A, τ0, neg_zero])
  obtain ⟨Q, _, d, u, ζ, o, r, s, H⟩ := exists_eZero x
  obtain ⟨d, rfl⟩ := (A (lf x.v)).1 d
  choose w w0 hw using fun i => L.Fam.FamilyFunctionalEquation.exists_deg A (o i)
  choose k hk using fun i => exists_log t (I _ (w0 i)) M0 gen
  refine ⟨∑ i, .monomial (k i) (ι (ζ i)), _, _, fun j => ?_, by simpa [Polynomial.eval_finset_sum] using congrArg ι s, mem d, UnramifiedUnits.inv (UnramifiedUnits.vol ι nd odd), fun {μ γ n} c ch pw e => ?_⟩
  · simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
    exact sum_mem fun i _ => ite_mem.2 ⟨fun _ => (UnramifiedUnits.root nd (by rw [← map_pow, r, map_one])).1, fun _ => zero_mem _⟩
  have tr := C.Zeta.FunctionalEquation₂.tame ι nd c fun b h => by
    obtain ⟨u, d, rfl⟩ := L.Fam.FamilyFunctionalEquation.exists_deg A (WeilDeligneTheory.F.mem_completionUnits_iff_valued.2 h)
    rw [e]; exact near_one (pw _ (I u d))
  have iff : WeilDeligneTheory.cond x μ = 0 ↔ γ (θ τ) = 1 := (cond_iff A c).trans
    ⟨fun h => by rw [← e, h τ τ0, ι.map_one], fun h u d => ι.injective (by rw [e, gen γ n ch pw h _ (I u d), ι.map_one])⟩
  refine ⟨ClassFieldsTheory.H.cond_le (m := 1) tr, iff, by rw [sat_eq A c hΦ, apply_ite ι, e, ι.map_zero]; exact if_congr iff rfl rfl, ?_⟩
  rw [H μ c tr, ι.map_mul, ι.map_mul, e, map_inv₀, map_sum, Polynomial.eval_finset_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by
    rw [ι.map_mul, ← hw, e, Polynomial.eval_monomial, hk i γ n ch pw (by rw [← e, ← ι.map_pow, hM μ tr, ι.map_one])])

open Polynomial in
theorem tame_prod {x : WeilDeligneTheory.Pt} {ι : ℂ →+* ℂ_[p]} {n} {μ : Fin n → x.Kˣ →* ℂˣ} {t f g : Fin n → ℂ_[p]} {E : ℂ[X]} {γ : ℂ → ℂ}
    (hE : E = ∏ i, (1 - .C (sat x (μ i)) * .X)) (hγ : ∀ s, γ s = ∏ i, gam x (μ i) s)
    (H : ∀ i, WeilDeligneTheory.cond x (μ i) ≤ 1 ∧ (WeilDeligneTheory.cond x (μ i) = 0 ↔ t i = 1) ∧ ι (sat x (μ i)) = (if t i = 1 then f i else 0) ∧ ι (eZero x (μ i)) = g i) :
    E.map ι = ∏ i with t i = 1, (1 - .C (f i) * .X) ∧ ∃ (e : ℂ) (Hd : ℂ[X]) (m : ℤ), ι e = ∏ i, g i ∧
      Hd.map ι = ∏ i with t i = 1, (.C ((lf x.v).q : ℂ_[p])⁻¹ - .C (f i) * .X) ∧ ∃ r : ℝ, ∀ s : ℂ, r < s.re →
        letI y := ((lf x.v).q : ℂ) ^ (-s); γ s * Hd.eval y = e * y ^ m * E.eval y := by
  choose le iff hs he using H
  refine ⟨?_, ∏ i, eZero x (μ i), ∏ i with t i = 1, (.C (x.q : ℂ)⁻¹ - .C (sat x (μ i)) * .X), (1 + dif x) * n, by simp only [_root_.map_prod, he], ?_, ?_⟩
  · rw [hE, Polynomial.map_prod, Finset.prod_filter]
    exact Finset.prod_congr rfl fun i _ => by split_ifs with h <;> simp [hs, h]
  · rw [Polynomial.map_prod, localField_q_eq]
    exact Finset.prod_congr rfl fun i h => by simp [hs, (Finset.mem_filter.1 h).2]
  obtain ⟨r, -, hr⟩ := (atTop_basis_Ioi.comap _).eventually_iff.1 (eventually_all.2 fun i => gam_poly x (μ i))
  refine ⟨r, fun s l => ?_⟩
  rw [hγ, hE, eval_prod, eval_prod, Finset.prod_filter, zpow_mul, zpow_natCast, ← Fin.prod_const, localField_q_eq]
  simp only [← Finset.prod_mul_distrib, eval_sub, eval_C, eval_mul, eval_X, eval_one, ← iff, hr l, max_eq_left (le _), Nat.cast_one]

open Polynomial in
theorem tame (B : Base p) (K : IntermediateField ℚ Qb) [NumberField K] (v : QPlace) (τ φ : GQ) (_ : K.fixingSubgroup ≤ B.E) (ne : v.char ≠ p)
    (t : τ ∈ v.I ⊓ K.fixingSubgroup) (f : Z.IsFrob K.fixingSubgroup v φ)
    (gen : ∀ (χ : GQ → ℂ_[p]) (n : ℕ), Z.IsChar (v.D ⊓ K.fixingSubgroup) .univ χ → (∀ g ∈ v.I ⊓ K.fixingSubgroup, χ g ^ p ^ n = 1) →
      χ τ = 1 → ∀ g ∈ v.I ⊓ K.fixingSubgroup, χ g = 1) :
    ∃ (g : ℂ_[p][X]) (d : GQ) (c : ℂ_[p]), (∀ i, g.coeff i ∈ WittSubring p) ∧ g.eval 1 = -1 ∧ d ∈ v.D ⊓ K.fixingSubgroup ∧ c ∈ WittSubring p ∧
    ‖c‖ = 1 ∧ ∀ (π : Form) (γ : Fin π.N → GQ → ℂ_[p]) (n : ℕ), π.G = K.fixingSubgroup → π.IsSumAt B.ι v γ → (∀ i, ∀ x ∈ v.I ⊓ π.G, γ i x ^ p ^ n = 1) →
      π.H B.ι v = ∏ i with γ i τ = 1, (1 - .C (γ i φ) * .X) ∧ ∃ (e : ℂ) (Hd : ℂ[X]) (m : ℤ), B.ι e = ∏ i, γ i d * c * g.eval (γ i τ) ∧
        Hd.map B.ι = ∏ i with γ i τ = 1, (.C ((Ideal.absNorm (π.pl v).asIdeal : ℂ_[p])⁻¹) - .C (γ i φ) * .X) ∧
        ∃ r : ℝ, ∀ s : ℂ, r < s.re → letI y := ((lf (π.pl v)).q : ℂ) ^ (-s); π.gamma (π.pl v) s * Hd.eval y = e * y ^ m * (π.euler (π.pl v)).eval y := by
  obtain ⟨a, ε, r, L⟩ := Form.FC.llc.2.2.1
  obtain ⟨w, hw, ⟨W⟩⟩ : ∃ w, C.Zeta.pl K v = w ∧ Nonempty (Weil K v w) := ⟨_, rfl, Weil.nonempty K v⟩
  have nd : ¬ p ∣ w.asIdeal.absNorm := hw ▸ not_dvd K ne
  obtain ⟨g, d, c, g1, g2, hd, hc, H⟩ := tame_pt L.1 (WeilDeligneTheory.ptV K w) B.ι B.odd nd W.θ W.mem W.inertia W.frob t f gen
  refine ⟨g, d, c, g1, g2, hd, hc.1, hc.2.2, fun π γ n e s pw => ?_⟩
  obtain rfl := field_eq e
  obtain rfl : π.pl v = w := hw
  obtain ⟨μ, cont, hμ, hE, hγ⟩ := exists_chars L W s
  exact (tame_prod hE hγ fun i => H (cont i) (s.1 i) (pw i) (hμ i) :)
end Tm

theorem Tame_holds : ArtinGalois.ZZ.Tame := fun _ _ _ _ _ B _ => Tm.tame B

end ArtinSoluble.X.D10
