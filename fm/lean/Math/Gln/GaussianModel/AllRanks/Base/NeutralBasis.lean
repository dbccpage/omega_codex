import Gln.GaussianModel.AllRanks.Base.EfficientLayer
import Gln.GaussianModel.MaassForms.RichFields.Hall

namespace Grand.Base
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass.Descent.Counting Filter Topology
open Maass hiding Sys
open Maass.Descent (hull degree)
open GaussianFoundations.Integers (constants)

structure Cell {Ω : Lin} [Tensor Ω] (k const field : SubField Ω) (ν m ε : ℝ) (Z a C E G P : Ω.Sub Unit) : Prop where
  source : const Z
  kernel : field a
  factor : field E
  neutral : k C ∧ k G ∧ k P
  lt : a < Z
  compl : IsCompl Z C
  one_le : 1 ≤ ν
  le_hull : ν * exc Z a ≤ rawHull const ν Z a
  sites : ∃ S, On S Z ∧ On S a ∧ On S C ∧ On Sᶜ E ∧ On Sᶜ G
  le : P ≤ G
  mult : 1 ≤ m
  pos : 0 < rk P
  rank : |m * (1 - rk (a ⊔ C ⊔ E)) - rk P| ≤ ε * rk P
  relations : ∃ J, const J ∧ 1 - rk (P ⊔ J) ≤ ε * rk P ∧ m * exc J (a ⊔ C ⊔ E) ≤ ε * rk P

variable {Ω : Lin} [World Ω] {k : SubField Ω} {J : Type*} {φ : Frob Ω} {g : J → Ω.Sub Unit → ℝ} {N : Sys Ω} {ε : ℝ}

theorem exists_spanning (r : k.Rich) (o : constants Ω ≤ old k) {S T : Set Site} (cS : S.Countable) (cT : T.Countable) (d : Disjoint S T) {Z R : Ω.Sub Unit}
    (z : Neutral Z) (n : Neutral R) (oZ : On S Z) {c x : ℝ} (c0 : 0 < c) (x0 : 0 ≤ x) (p : 0 < ε)
    (h : ∀ X ≤ Z, Neutral X → On Tᶜ X → rk Z - rk X ≤ c → x ≤ exc X R) : ∃ G, k G ∧ On Sᶜ G ∧ rk G * c ≤ x ∧ x - 2 * ε ≤ exc G R := by
  obtain l | l := le_total c x
  · exact ⟨⊤, Class.top _, Class.top _, by simpa, by linarith [h Z le_rfl z (On.compl oZ d.symm) (by linarith), excess_mono₃ (le_top (a := Z)) (le_refl R)]⟩
  have le : x / c ≤ rk (⊤ : Ω.Sub Unit) := by simpa using div_le_one_of_le₀ l c0.le
  obtain ⟨Q, G, P, m, e, dQ, H, near⟩ := exists_isHall (J := fun _ : Unit => R) r cT cS (Class.top _) (Class.top _) (by positivity) le p fun _ => o n
  obtain ⟨-, R', m', near⟩ := near ()
  have dis : Disjoint S (T ∪ Q) := Set.disjoint_union_right.2 ⟨d, dQ⟩
  have e : rk G * c = x := by rw [e]; field_simp
  have hall := H.near (On.compl oZ dis.symm) m' R
  simp only [hallRank, show ∀ X : Ω.Sub Unit, X.pow Unit = X by simp, inf_top_eq] at hall
  have key := h (hallSub T ⊤ (rk G) Z R) hallSub_le (hallSub_mem (F := constants Ω) (Class.top _) z n) (hallSub_off (On.compl oZ d.symm))
  have sub := sub_nonneg.2 (rk_mono (hallSub_le : hallSub T ⊤ (rk G) Z R ≤ Z))
  have g0 := rk_nonneg G
  have a := excess_mono₃ (inf_le_right : Z ⊓ G ≤ G) (le_refl R)
  refine ⟨G, m, On.compl H.on_sites dis, e.le, ?_⟩
  obtain l | l := le_total (rk Z - rk (hallSub T ⊤ (rk G) Z R)) c
  · linear_combination hall + near + a + ε * rk_le_one Z + key l + rk G * sub
  · linear_combination hall + near + a + ε * rk_le_one Z + rk G * l - e + exc_nonneg (hallSub T ⊤ (rk G) Z R) R

theorem slopes_block {A E : Ω.Sub Unit} {t δ : ℝ} (a : Bdl A) (e : Bdl E) (i : Indep A E) (b : IsBlock t (1 - δ) E) (p : 0 < t) (z : 0 ≤ δ) (d : ht E = 1 - rk E) :
    h0 (A ⊔ E) ⊤ (-1) ≤ (ht A + (t + δ) * (1 - rk A)) * (1 - rk E) := by
  obtain ⟨I, q, -, -, l⟩ := isEven_of_isBlock b p le_rfl
  have h₁ := (adds_quot_quot a e).h0_le_add 0 (-1)
  have h₂ := h0_sub_h1 E ⊤ (-(1 - δ))
  have r := sub_nonneg.2 (rk_le_one A)
  simp only [neg_zero, h0_top a le_rfl, ht_top, rk_top, Nat.card_unique, Nat.cast_one] at h₁ h₂
  linear_combination h₁ + (1 - rk A) * (h0_mono (quotient e) (show 0 + -1 ≤ -(1 - δ) by linarith) + h₂ + h1_quot_le q (quotient e) (-(1 - δ)) + l + d)

theorem Setting.exists_cell (h : Setting φ k g) (tame : Tame φ g N) (d0 : 0 < sdeg N) (p : 0 < ε) (p1 : ε ≤ 1) (𝒱 : Finset (Sys Ω)) : ∃ n > 0, ∃ δ ≤ ε, ∃ ν₀, ∀ j,
    ∃ ν ≤ ν₀, ∃ m Z a C E G P, Cell k (constants Ω) ⊤ ν m ε Z a C E G P ∧ (φ.block N 1 n).Is E ∧ burden (g j) ν Z a ≤ rk Z - rk a ∧
      rk G * ν * burden (g j) ν Z a ≤ ε * rk P ∧ Full 1 m δ (a ⊔ C ⊔ E) ∧ (1 - ε) * m * (1 - rk (a ⊔ C ⊔ E)) ≤ hull (a ⊔ C ⊔ E) m ∧
        ∀ V ∈ 𝒱, ∀ B, V.Is B → Indep (a ⊔ C ⊔ E) B → Efficient 1 m δ (a ⊔ C ⊔ E ⊔ B) := by
  classical
  obtain ⟨e, e0, rfl⟩ : ∃ e > 0, 32 * e = ε := ⟨ε / 32, by positivity, by ring⟩
  obtain ⟨δ, z, eδ⟩ : ∃ δ > 0, 9 * δ = e ^ 4 := ⟨e ^ 4 / 9, by positivity, by ring⟩
  have δe : 9 * δ ≤ e := eδ.trans_le (pow_le_of_le_one e0.le (by linarith) four_ne_zero)
  obtain ⟨n, n0, t, t0, ν₀, tδ, finE, degE, blockE, H⟩ := h.exists_efficient tame d0 z (by linarith) (mul_pos z e0) (insert 1 𝒱)
  refine ⟨n, n0, δ, by linarith, ν₀, fun j => ?_⟩
  obtain ⟨ν, le, Z, a, C, Y, m, m1, L, isY, light, small, deg, eff⟩ := H j
  obtain ⟨S, cS, oZ, oa, oC⟩ := Site.exists_large ((eventually_on Z).and ((eventually_on a).and (eventually_on C)))
  obtain ⟨E, isE, oE⟩ : ∃ E, (φ.block N 1 n).Is E ∧ On Sᶜ E := let ⟨g, o⟩ := exists_on_compl cS (φ.block N 1 n).kernel; ⟨_, (Sys.is_kernel _).perm g, o⟩
  have i : Indep (a ⊔ C) E := On.indep_compl ((On S).sup oa oC) oE
  have bA := Bdl.sup L.bdl L.neutral.1
  have bE := (bounded_kernel_iff isE).1 finE
  have m0 := one_pos.trans_le m1
  have ν0 := one_pos.trans_le L.one_le
  have σ0 := L.pos
  have rA := target_pos.2 L.ne_top
  have rE := target_pos.2 isE.ne_top
  have nt := sup_ne_top i L.ne_top isE.ne_top
  have dY : ht (a ⊔ C) = sdeg Y * (1 - rk (a ⊔ C)) := by rw [systemDeg_eq isY bA, degree]; field_simp
  replace blockE := of_is (Sys.is_kernel _) isE IsBlock.perm blockE
  rw [systemDeg_eq isE bE, degree, div_eq_one_iff_eq rE.ne'] at degE
  have full : Full 1 m δ (a ⊔ C ⊔ E) := ⟨one_pos, m1, z, by linarith, Bdl.sup bA bE,
    by rw [target_sup i]; linear_combination slopes_block bA bE i blockE t0 (half_pos z).le degE + (1 - rk E) * (dY + (1 - rk (a ⊔ C)) * small),
    of_is (Sys.is_kernel _) (isY.mul isE i) Efficient.perm (by simpa using eff 1 (by simp))⟩
  have lower {X} := full.le_rawHull (N := X) bA L.above (isEven_of_isBlock blockE t0 (by linarith [(div_le_iff₀ z).2 (show t ≤ δ / 2 * δ by linarith)]))
    i nt t0 ν0 (by linear_combination m * dY + (1 - rk (a ⊔ C)) * deg) e0 (by linarith) eδ.le
  have low := lower (Class.top _) (by simp) (le_trans (by simp) (by positivity : 0 ≤ δ * ν * (1 - rk (a ⊔ C))))
  rw [← hull_eq] at low
  obtain ⟨R, nR, cR, sR⟩ := full.exists_relations (Class.bot _) (by simp) (by simpa using full.efficient)
  simp only [sup_bot_eq, rk_bot, ht_bot] at cR sR
  obtain ⟨M, M0, eM⟩ : ∃ M > 0, m * (1 - rk (a ⊔ C ⊔ E)) = M := ⟨_, mul_pos m0 (target_pos.2 nt), rfl⟩
  replace sR : m * exc (R ⊔ C) (a ⊔ C ⊔ E) ≤ 2 * δ * M := by
    linear_combination m * (excess_sup_le₂ R C (a ⊔ C ⊔ E) + sR + excess_eq_zero₂.2 (show C ≤ a ⊔ C ⊔ E by order)) + 2 * δ * eM
  simp only [mul_assoc _ m, eM] at lower low cR
  have f₁ := mul_le_mul_of_nonneg_right δe M0.le
  have f₂ := mul_le_mul_of_nonneg_right p1 M0.le
  have f₃ := mul_pos e0 M0
  obtain ⟨T, dT, cT, oT⟩ := On.exists_countable oE
  have dis : Disjoint S T := Set.subset_compl_iff_disjoint_left.1 dT
  obtain ⟨G, kG, oG, rG, span⟩ := exists_spanning (x := (1 - 6 * e) * M) (c := δ * ν * (rk Z - rk a)) h.rich h.constantsLe cS cT dis L.source
    (Neutral.sup nR L.neutral) oZ (by positivity) (by linarith) (half_pos f₃) fun X l x o big => by
      have := (lower (Neutral.sup x L.neutral) (On.indep_compl oT ((On Tᶜ).sup o (On.compl oC dis.symm))).symm
        (by rw [rk_sup_compl L.compl l, L.target]; linarith)).trans (rawHull_le m0.le (Neutral.sup nR L.neutral))
      linarith [excess_sup_le₂ X C (R ⊔ C), excess_eq_zero₂.2 (le_sup_right : C ≤ R ⊔ C)]
  obtain ⟨P, kP, lP, bot, -, rP⟩ := h.rich.exists_compl_in (h.constantsLe (Neutral.sup nR L.neutral)) kG
  have sum := rk_sup_add_inf P (R ⊔ C)
  rw [inf_comm, bot, rk_bot] at sum
  have mono := rk_mono (le_sup_left : R ≤ R ⊔ C)
  have half : M ≤ 2 * rk P := by linarith
  have f₄ := mul_le_mul_of_nonneg_left half e0.le
  have g0 := rk_nonneg G
  refine ⟨ν, le, m, Z, a, C, E, G, P, ⟨L.source, trivial, trivial, ⟨L.mem, kG, kP⟩, L.lt, L.compl, L.one_le, L.le_hull, ⟨S, oZ, oa, oC, oE, oG⟩, lP, m1,
    by linarith, abs_le.2 ⟨by linarith [rk_le_one (P ⊔ (R ⊔ C))], by linarith⟩, _, Neutral.sup nR L.neutral, by linarith, by linarith⟩, isE,
    light.trans (mul_le_of_le_one_left σ0.le ((mul_le_of_le_one_left e0.le (by linarith)).trans (by linarith))), ?_, full, by rw [mul_assoc, eM]; linarith,
    fun V v B is j => of_is (Sys.is_kernel _) (mul_assoc Y _ V ▸ (isY.mul isE i).mul is j) Efficient.perm (eff V (by simp [v]))⟩
  linear_combination rk G * ν * light + e * (rG + 6 * f₃.le + 30 * rk_nonneg P) + f₄

end Grand.Base
