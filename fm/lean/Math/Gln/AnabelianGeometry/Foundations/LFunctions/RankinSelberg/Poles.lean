import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.LFunctions.TwistAverages.Part01
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.InfinitelyManyPlaces
noncomputable section
open Classical ComplexOrder ComplexConjugate
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass (ps)

private theorem multisetPowerSum_add₂ (A B : Multiset ℂ) (n : ℕ) : ps (A + B) n = ps A n + ps B n := by
  simp [ps]

private theorem multisetPowerSum_map_mul₂ (A : Multiset ℂ) (c : ℂ) (n : ℕ) : ps (A.map (c * ·)) n = c ^ n * ps A n := by
  simp [ps, mul_pow, Multiset.sum_map_mul_left]

private theorem multisetPowerSum_map_conj (A : Multiset ℂ) (n : ℕ) : ps (A.map conj) n = conj (ps A n) := by
  simp [ps, map_multiset_sum]

private theorem norm_le_of_powerSum_sub_nonneg (hT : DoubleCosetMass.RootBoundOfPowerSumBound₂) (hP : DoubleCosetMass.PoleOrdersPositiveDefinite) (hL : LocalSystemEquidistribution.Lan) (D D' : Multiset ℂ) (q : ℝ) (hq : 0 < q)
    (h' : ∀ b ∈ D', ‖b‖ = q) (hp : ∀ n, 1 ≤ n → 0 ≤ ps D' n - ps D n) :
    (∀ b ∈ D, ‖b‖ ≤ q) ∧ (D'.count (q : ℂ) ≤ D.count (q : ℂ) → ∀ n, 1 ≤ n → ps D' n - ps D n = 0) := by
  have h1 : ∀ b ∈ D, ‖b‖ ≤ q := by
    refine hT D D'.card q hq.le fun n hn => ?_
    have a := (Complex.nonneg_iff.1 (hp n hn)).1
    have b := (Complex.re_le_norm _).trans (norm_powerSum_le_card_mul_pow D' q (fun b hb => (h' b hb).le) n)
    rw [Complex.sub_re] at a
    unfold ps at *
    linarith
  refine ⟨h1, fun hc => ?_⟩
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hle : D' ≤ D := by
    refine Multiset.le_iff_count.2 fun z => ?_
    by_cases hz : z ∈ D'
    swap
    · simp [Multiset.count_eq_zero_of_notMem hz]
    let u : Circle := ⟨z / q, by
      simp [Submonoid.unitSphere, h' z hz, abs_of_pos hq, hq.ne']⟩
    have hu : (q : ℂ) * (u : ℂ) = z := mul_div_cancel₀ _ hq'
    have M := hP 2 (fun _ _ => D) (fun _ _ => D') q hq
      (fun _ _ b hb => (Multiset.mem_add.1 hb).elim (h1 b) fun h => (h' b h).le)
      (fun m hm => by
        convert (Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin 2 => (1 : ℂ))).smul (hp m hm) using 1
        ext i j; simp [Matrix.vecMulVec_apply]) ![u, 1]
    have e1 := congrArg Complex.re (M.isHermitian.apply 0 1)
    have e2 := (Complex.nonneg_iff.1 (M.dotProduct_mulVec_nonneg ![1, -1])).1
    simp [hu, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e1 e2
    have hc' : (D'.count (q : ℂ) : ℝ) ≤ D.count (q : ℂ) := by exact_mod_cast hc
    have : (D'.count z : ℝ) ≤ D.count z := by linarith
    exact_mod_cast this
  obtain ⟨E, rfl⟩ := Multiset.le_iff_exists_add.1 hle
  have hE := hL E fun n hn => by
    have a := (Complex.nonneg_iff.1 (hp n hn)).1
    rw [multisetPowerSum_add₂] at a
    simpa [ps] using a
  intro n hn
  have : ps E n = 0 := Multiset.sum_eq_zero fun x hx => by
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
    rw [hE b hb, zero_pow (by omega)]
  rw [multisetPowerSum_add₂, this]; ring

private theorem norm_lt_of_not_mem_poles (hT : DoubleCosetMass.RootBoundOfPowerSumBound₂) (hP : DoubleCosetMass.PoleOrdersPositiveDefinite) (hL : LocalSystemEquidistribution.Lan) {X : Type} (dg : X → ℕ) (T : ℕ → Finset X)
    (a a' : X → Multiset ℂ) (V : X) (hV : 1 ≤ dg V)
    (hm : ∀ m, 1 ≤ m → V ∈ T (dg V * m)) (x : ℂ) (hx : x ∈ a V) (hx0 : x ≠ 0)
    (q : ℝ) (hq : 0 < q) (B1 B1' B2 B2' B B' : Multiset ℂ)
    (s1 : ∀ n, 1 ≤ n → ps B1' n - ps B1 n = ∑ W ∈ T n, dg W * (ps (a W) (n / dg W) * conj (ps (a W) (n / dg W))))
    (s2 : ∀ n, 1 ≤ n → ps B2' n - ps B2 n = ∑ W ∈ T n, dg W * (ps (a' W) (n / dg W) * conj (ps (a' W) (n / dg W))))
    (s : ∀ n, 1 ≤ n → ps B' n - ps B n = ∑ W ∈ T n, dg W * (ps (a W) (n / dg W) * conj (ps (a' W) (n / dg W))))
    (n1 : ∀ b ∈ B1', ‖b‖ = q) (n2 : ∀ b ∈ B2', ‖b‖ = q) (n3 : ∀ b ∈ B', ‖b‖ = q)
    (d1 : B1'.Nodup) (d2 : B2'.Nodup) (b : ℂ) (hb : b ∈ B) (hb' : b ∉ B') : ‖b‖ < q := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  let r : ℂ → Multiset ℂ → Multiset ℂ := fun c C => C.map (conj c * ·) + (C.map (conj c * ·)).map conj
  have key : ∀ c : ℂ, ‖c‖ = 1 → ∀ n, 1 ≤ n → ps (B1' + B2' + r c B') n - ps (B1 + B2 + r c B) n =
      ∑ W ∈ T n, ((dg W * Complex.normSq (ps (a W) (n / dg W) + c ^ n * ps (a' W) (n / dg W)) : ℝ) : ℂ) := by
    intro c hc n hn
    have hc' : c ^ n * conj c ^ n = 1 := by
      rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
    have e : ps (B1' + B2' + r c B') n - ps (B1 + B2 + r c B) n = (ps B1' n - ps B1 n) + (ps B2' n - ps B2 n) +
        conj c ^ n * (ps B' n - ps B n) + c ^ n * conj (ps B' n - ps B n) := by
      simp only [r, multisetPowerSum_add₂, multisetPowerSum_map_conj, multisetPowerSum_map_mul₂, map_mul, map_pow, Complex.conj_conj, map_sub]; ring
    rw [e, s1 n hn, s2 n hn, s n hn, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [Complex.ofReal_mul, ← Complex.mul_conj]
    simp only [map_mul, map_pow, map_add, Complex.conj_conj, map_natCast, Complex.ofReal_natCast]
    linear_combination (-(dg W : ℂ) * ps (a' W) (n / dg W) * conj (ps (a' W) (n / dg W))) * hc'
  have nn : ∀ (W : X) (z : ℂ), (0 : ℝ) ≤ dg W * Complex.normSq z := fun W z =>
    mul_nonneg (by positivity) (Complex.normSq_nonneg _)
  have top := fun (c : ℂ) (hc : ‖c‖ = 1) => norm_le_of_powerSum_sub_nonneg hT hP hL (B1 + B2 + r c B) (B1' + B2' + r c B') q hq
    (fun z hz => by
      simp only [r, Multiset.mem_add, Multiset.mem_map] at hz
      rcases hz with (hz | hz) | ⟨y, hy, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exacts [n1 z hz, n2 z hz, by simp [hc, n3 y hy], by simp [hc, n3 y hy]])
    (fun n hn => by
      rw [key c hc n hn]
      exact Finset.sum_nonneg fun W _ => Complex.zero_le_real.2 (nn _ _))
  refine lt_of_le_of_ne ((top 1 norm_one).1 b (by simp [r, hb])) fun hbq => ?_
  obtain ⟨c, rfl⟩ : ∃ c : ℂ, b = q * c := ⟨b / q, (mul_div_cancel₀ _ hq').symm⟩
  have hc : ‖c‖ = 1 := by simpa [abs_of_pos hq, hq.ne'] using hbq
  have hc' : c * conj c = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
  have m1 : ∀ C : Multiset ℂ, (q : ℂ) ∈ C.map (conj c * ·) ↔ q * c ∈ C := fun C => by
    rw [Multiset.mem_map]
    refine ⟨fun ⟨y, hy, h⟩ => ?_, fun h => ⟨_, h, by linear_combination (q : ℂ) * hc'⟩⟩
    rwa [show q * c = y by linear_combination y * hc' - c * h]
  have m2 : ∀ C : Multiset ℂ, (q : ℂ) ∈ C.map conj ↔ (q : ℂ) ∈ C := fun C => by
    rw [← Multiset.mem_map_of_injective (starRingEnd ℂ).injective (a := (q : ℂ)) (s := C), Complex.conj_ofReal]
  have z := (top c hc).2 (by
    have := Multiset.nodup_iff_count_le_one.1 d1 q
    have := Multiset.nodup_iff_count_le_one.1 d2 q
    have := Multiset.count_eq_zero_of_notMem fun h => hb' ((m1 B').1 h)
    have := Multiset.count_eq_zero_of_notMem fun h => hb' ((m1 B').1 ((m2 _).1 h))
    have := Multiset.count_pos.2 ((m1 B).2 hb)
    have := Multiset.count_pos.2 ((m2 _).2 ((m1 B).2 hb))
    simp only [r, Multiset.count_add]
    omega)
  refine hx0 (hL (a V + (a' V).map (c ^ dg V * ·)) (fun m h1 => le_of_eq ?_) x (by simp [hx]))
  have h2 : 1 ≤ dg V * m := Nat.mul_pos hV h1
  have z1 := z _ h2
  rw [key c hc _ h2, ← Complex.ofReal_sum, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun W _ => nn _ _] at z1
  have z2 := (mul_eq_zero.1 (z1 V (hm m h1))).resolve_left (by positivity)
  rw [Complex.normSq_eq_zero, Nat.mul_div_cancel_left _ hV, pow_mul, ← multisetPowerSum_map_mul₂, ← multisetPowerSum_add₂] at z2
  exact congrArg Complex.re z2

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om]

private theorem place_mem_valuationSubring_set_iff_mem (S : Finset (P ka K)) (V : P ka K) : V.1 ∈ sS S ↔ V ∈ S :=
  ⟨fun ⟨_, hz, h⟩ => (Subtype.ext h : _ = V) ▸ hz, fun h => ⟨V, h, rfl⟩⟩

private theorem ringHom_psm_eq_ps_map (io : Om →+* ℂ) (B : Multiset Om) (m : ℕ) : io (psm B m) = ps (B.map io) m := by
  simp [psm, ps, map_multiset_sum]

private theorem ps_sub_ps_eq_sum_deg_mul_ps_mul_conj (io : Om →+* ℂ) (S T : Finset (P ka K)) (n : ℕ) (hn : 1 ≤ n) (A A' : Sat ka K Om)
    (hT : ∀ V, V ∈ T ↔ V ∉ S ∧ V.deg ∣ n) (B B' : Multiset Om) (h : (A.mul A'.inv).IsPartialLFunction₄ (sS S) B B')
    (hA : ∀ V, V ∉ S → (A' V).map (fun a => conj (io a)) = (A' V).map fun a => io a⁻¹) :
    ps (B'.map io) n - ps (B.map io) n =
      ∑ V ∈ T, (V.deg : ℂ) * (ps ((A V).map io) (n / V.deg) * conj (ps ((A' V).map io) (n / V.deg))) := by
  rw [← ringHom_psm_eq_ps_map, ← ringHom_psm_eq_ps_map, ← map_sub, ← h.2 n hn, Sat.sn]
  simp only [place_mem_valuationSubring_set_iff_mem, ← hT]
  rw [finsum_mem_finset_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun V hV => ?_
  have h1 : ∀ m, psm ((A.mul A'.inv) V) m = psm (A V) m * psm ((A' V).map (·⁻¹)) m := by
    intro m
    simp only [Sat.mul, Sat.inv, psm, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def,
      mul_pow, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]
  rw [map_mul, h1, map_mul, ringHom_psm_eq_ps_map, ringHom_psm_eq_ps_map, Multiset.map_map io, Function.comp_def,
    ← hA V ((hT V).1 hV).1, ← multisetPowerSum_map_conj, Multiset.map_map, map_natCast]
  rfl

private theorem norm_map_eq_one_of_isOfFinOrder (io : Om →+* ℂ) (x : Om) (h : IsOfFinOrder x) : ‖io x‖ = 1 := by
  obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 ?_
  rw [← norm_pow, ← map_pow, e]; simp

private theorem norm_rankinSelberg_pole_eq (io : Om →+* ℂ) (sq : Om) (q : ℕ) (hq : (q : Om) ≠ 0) (hsq : sq ^ 2 = q)
    (S : Finset (P ka K)) (A A' : Sat ka K Om) (B B' : Multiset Om) (h : IsRankinSelbergRootsPoles sq (sS S) A A' B B')
    (V : P ka K) (hV : V ∉ S) (hd : 1 ≤ V.deg) (hc : 1 ≤ (A' V).card)
    (o : IsOfFinOrder (A V).prod) (o' : IsOfFinOrder (A' V).prod) : ∀ b ∈ B'.map io, ‖b‖ = q := by
  intro b hb0
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hb0
  obtain ⟨c, rfl⟩ : ∃ c, b = sq ^ 2 * c := ⟨b / q, by rw [hsq, mul_div_cancel₀ _ hq]⟩
  have e := norm_map_eq_one_of_isOfFinOrder io _ o
  rw [(h.2.2.2 c).1 hb V (by rwa [place_mem_valuationSubring_set_iff_mem]), Sat.tw, Multiset.prod_map_mul, Multiset.map_const',
    Multiset.prod_replicate, Multiset.map_id', map_mul, norm_mul, norm_map_eq_one_of_isOfFinOrder io _ o', mul_one, ← pow_mul,
    map_pow, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.mul_pos hd hc).ne'] at e
  rw [hsq, map_mul, norm_mul, e]; simp

theorem rankinSelbergZerosPolesLocation_of_parts : R0 → R3 → DoubleCosetMass.RootBoundOfPowerSumBound₂ → DoubleCosetMass.PoleOrdersPositiveDefinite → LocalSystemEquidistribution.Lan → RankinSelbergZerosPolesLocation := by
  intro h0 h3 hTU hPD hL ka K Om _ _ _ _ gen K0 om ψ k fr sq S A hsq hS hA k' A' B B' io hA' hB
  obtain ⟨hfin, hF, hch, hal, hW, -⟩ := id fr
  obtain ⟨_, hpl⟩ := (FunctionFieldLFunctionRoots.functionFieldDivisorFiniteness_holds ka K hF).2.2
  have hinf : Infinite (P ka K) := FunctionFieldLFunctionRoots.infPl_holds ka K hF
  have hq : 0 < Nat.card ka := Nat.card_pos
  have hq' : (Nat.card ka : Om) ≠ 0 := by exact_mod_cast hq.ne'
  have hTex : ∀ n : ℕ, ∃ T : Finset (P ka K), 1 ≤ n → ∀ V, (V ∈ T ↔ V ∉ S ∧ V.deg ∣ n) := by
    intro n
    refine ⟨(n.divisors.biUnion fun d => (hpl d).1.toFinset) \ S, fun h1 V => ?_⟩
    have : n ≠ 0 := by omega
    simp [this, and_comm]
  choose T hT using hTex
  obtain ⟨V, hV⟩ := Infinite.exists_notMem_finset (S ∪ (hpl 0).1.toFinset)
  simp only [Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hV
  have hd : 1 ≤ V.deg := Nat.pos_of_ne_zero hV.2
  have cd : ∀ k (A : Sat ka K Om), Cusp k sq (sS S) A → 1 ≤ (A V).card := by
    rintro k A ⟨h1, φ, N, -, -, h⟩
    rw [(h V (by rw [place_mem_valuationSubring_set_iff_mem]; exact hV.1)).2.1]; exact h1
  obtain ⟨E, -, hE⟩ := (h0 ka K Om gen K0 om ψ k fr sq S A hsq hS hA).2
  obtain ⟨E', -, hE'⟩ := (h0 ka K Om gen K0 om ψ k' fr sq S A' hsq hS hA').2
  obtain ⟨B1, B1', hB1⟩ := h3 ka K Om gen K0 om ψ k fr sq S A hsq hS hA k A hA
  obtain ⟨B2, B2', hB2⟩ := h3 ka K Om gen K0 om ψ k' fr sq S A' hsq hS hA' k' A' hA'
  have o := (hE V hV.1).1
  have o' := (hE' V hV.1).1
  have n3 := norm_rankinSelberg_pole_eq io sq _ hq' hsq S A A' B B' hB V hV.1 hd (cd _ _ hA') o o'
  refine ⟨fun b hb => ?_, fun b hb => n3 _ (Multiset.mem_map_of_mem _ hb)⟩
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (cd _ _ hA)
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := norm_map_eq_one_of_isOfFinOrder io _ o
    rw [Multiset.prod_eq_zero hx] at this; simp at this
  exact norm_lt_of_not_mem_poles hTU hPD hL (fun W : P ka K => W.deg) T
    (fun W => (A W).map io) (fun W => (A' W).map io) V hd
    (fun m hm => (hT _ (Nat.mul_pos hd hm) V).2 ⟨hV.1, Dvd.intro _ rfl⟩) (io x)
    (Multiset.mem_map_of_mem _ hx) (by simpa using hx0) _ (by exact_mod_cast hq) _ _ _ _ _ _
    (fun n hn => ps_sub_ps_eq_sum_deg_mul_ps_mul_conj io S _ n hn A A (hT n hn) _ _ hB1.1 fun W h => (hE W h).2.2.2 io)
    (fun n hn => ps_sub_ps_eq_sum_deg_mul_ps_mul_conj io S _ n hn A' A' (hT n hn) _ _ hB2.1 fun W h => (hE' W h).2.2.2 io)
    (fun n hn => ps_sub_ps_eq_sum_deg_mul_ps_mul_conj io S _ n hn A A' (hT n hn) _ _ hB.1 fun W h => (hE' W h).2.2.2 io)
    (norm_rankinSelberg_pole_eq io sq _ hq' hsq S A A _ _ hB1 V hV.1 hd (cd _ _ hA) o o)
    (norm_rankinSelberg_pole_eq io sq _ hq' hsq S A' A' _ _ hB2 V hV.1 hd (cd _ _ hA') o' o') n3
    (hB1.2.1.map io.injective) (hB2.2.1.map io.injective) _ (Multiset.mem_map_of_mem _ hb)
    fun h => hB.2.2.1 b ((Multiset.mem_map_of_injective io.injective).1 h) hb
end PadicSections.G.FunctionFieldLanglands.B2
