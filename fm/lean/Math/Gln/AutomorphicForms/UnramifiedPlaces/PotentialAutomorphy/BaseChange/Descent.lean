import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BaseChange.LocalInequalities
import Gln.AutomorphicForms.UnramifiedPlaces.LowRank.RankAtMostTwo

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Descent
open GeneralLinearForms.ProductsFromTransfers (HasResidueDegreeOne)

namespace CuspidalSystemBaseChange
variable {K : Type} [Field K] [NumberField K]

theorem tr_ae {α β : Sys K} (h : α =ᶠ[cofinite] β) : tr α =ᶠ[cofinite] tr β := h.mono fun _ hv => congrArg Multiset.sum hv

theorem tr_sum {r : ℕ} {α : Sys K} {ρ : Fin r → Sys K} (h : α =ᶠ[cofinite] ∑ t, ρ t) : tr α =ᶠ[cofinite] ∑ t, tr (ρ t) := by
  rw [← match_tr_sum]
  exact tr_ae h

theorem tr_le {α : Sys K} {n : ℕ} (t : Tm α) (r : HasRank₃ n α) : ∀ᶠ v in cofinite, ‖tr α v‖ ≤ n := by
  obtain ⟨m, hm⟩ := t
  have r' : ∀ᶠ v in cofinite, (α v).card = n := r
  filter_upwards [hm, r'] with v h1 h2
  have l := UnramifiedPlaces.Rank.norm_sum_le_card h1.2
  rw [h2] at l
  exact l

theorem rk_res {γ : Sys ℚ} {n : ℕ} (r : HasRank₃ n γ) : HasRank₃ n (res K γ) :=
  ((degs K).up _ r).mono fun _ hv => (Multiset.card_map _ _).trans hv

theorem tempered_res₂ {γ : Sys ℚ} (t : Tm γ) : Tm (res K γ) := by
  obtain ⟨n, hn⟩ := t
  refine ⟨n, ((degs K).up _ hn).mono fun v hv => ⟨(Multiset.card_map _ _).trans hv.1, fun z hz => ?_⟩⟩
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  rw [norm_pow, hv.2 y hy, one_pow]

theorem rk_unique {α : Sys K} {m n : ℕ} (a : HasRank₃ m α) (b : HasRank₃ n α) : m = n := by
  obtain ⟨v, -, h1, h2⟩ := ((degs K).inf.and_eventually (Filter.Eventually.and a b)).exists
  exact h1.symm.trans h2

theorem exists_hasRank_of_tempered {α : Sys K} (t : Tm α) : ∃ n, HasRank₃ n α := t.imp fun _ h => h.mono fun _ hv => hv.1

theorem res_sum {r : ℕ} {γ : Sys ℚ} {θ : Fin r → Sys ℚ} (h : γ =ᶠ[cofinite] ∑ t, θ t) : res K γ =ᶠ[cofinite] ∑ t, res K (θ t) :=
  ((degs K).up _ h).mono fun v hv => by
    have e : γ (v.under (𝓞 ℚ)) = ∑ t, θ t (v.under (𝓞 ℚ)) := hv.trans (Finset.sum_apply _ _ _)
    simp only [Finset.sum_apply, res, e]
    exact map_sum (Multiset.mapAddMonoidHom _) _ _

section
variable {R : Sys K → Prop} (A : ParameterCharacterTheory₂ R)
include A

theorem bd {α : Sys K} (h : R α) : Bd (tr α) := (auxiliary_assembly_step_holds K).tm α (A.tm α h)

theorem Ip_summand_le_Ip_sum {τ α : Sys K} {r : ℕ} {ρ : Fin r → Sys K} (rτ : R τ) (rα : R α) (hρ : ∀ t, R (ρ t)) (e : α =ᶠ[cofinite] ∑ t, ρ t) {a b : ℕ}
    (ha : HasMeanInnerProduct (tr τ) (tr α) a) (t₀ : Fin r) (hb : HasMeanInnerProduct (tr τ) (tr (ρ t₀)) b) : b ≤ a := by
  choose k hk using fun t => A.ip τ (ρ t) rτ (hρ t)
  have s := Pair.sum_r (auxiliary_assembly_step_holds K) Finset.univ (fun t => tr (ρ t)) (fun t => (k t : ℂ)) (bd A rτ) fun t _ => ⟨bd A (hρ t), hk t⟩
  have u := Pair.unique (Pair.congr (auxiliary_assembly_step_holds K) (bd A rτ) (bd A rα) .rfl (tr_sum e) ha) s
  have u' : a = ∑ t, k t := by exact_mod_cast u
  have v := Pair.unique hb (hk t₀)
  have v' : b = k t₀ := by exact_mod_cast v
  rw [u', v']
  exact Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t₀)

theorem one_le {α : Sys K} {r : ℕ} {ρ : Fin r → Sys K} (rα : R α) (hρ : ∀ t, R (ρ t) ∧ Irr (ρ t)) (e : α =ᶠ[cofinite] ∑ t, ρ t) {a : ℕ} (t : Fin r)
    (ha : HasMeanInnerProduct (tr (ρ t)) (tr α) a) : 1 ≤ a :=
  Ip_summand_le_Ip_sum A (hρ t).1 rα (fun s => (hρ s).1) e ha t (b := 1) (by rw [Nat.cast_one]; exact (hρ t).2)

theorem count {α : Sys K} {r : ℕ} {ρ : Fin r → Sys K} (rα : R α) (hρ : ∀ t, R (ρ t) ∧ Irr (ρ t)) (e : α =ᶠ[cofinite] ∑ t, ρ t) {a : ℕ}
    (ha : HasMeanInnerProduct (tr α) (tr α) a) : r ≤ a := by
  choose k hk using fun t => A.ip (ρ t) α (hρ t).1 rα
  have s := Pair.sum_l (auxiliary_assembly_step_holds K) Finset.univ (fun t => tr (ρ t)) (fun t => (k t : ℂ)) (bd A rα) fun t _ => ⟨bd A (hρ t).1, hk t⟩
  have u := Pair.unique (Pair.congr (auxiliary_assembly_step_holds K) (bd A rα) (bd A rα) (tr_sum e) .rfl ha) s
  have u' : a = ∑ t, k t := by exact_mod_cast u
  have l := Finset.card_nsmul_le_sum Finset.univ k 1 fun t _ => one_le A rα hρ e t (hk t)
  rw [u']
  simpa using l

theorem eventuallyEq_of_irreducible_of_not_orthogonal {τ ρ : Sys K} (rτ : R τ) (rρ : R ρ) (iτ : Irr τ) (iρ : Irr ρ) {k : ℕ} (h : HasMeanInnerProduct (tr τ) (tr ρ) k) (k0 : 1 ≤ k) : τ =ᶠ[cofinite] ρ := by
  have M := auxiliary_assembly_step_holds K
  have bτ := bd A rτ
  have bρ := bd A rρ
  have bw := Pair.bd_sub bτ bρ
  have hw := Pair.sub_l M bτ bρ bw (Pair.sub_r M bτ bτ bρ iτ h) (Pair.sub_r M bρ bτ bρ (Pair.symm M h) iρ)
  have z : HasDirichletMean₂ (fun _ : Pl K => (0 : ℂ)) 0 := hasDirichletMean_zero_of_eventually_zero (.of_forall fun _ => rfl)
  have l := M.le _ _ _ _ (Pair.bd_const 0) (Pair.bounded_mul_conj bw bw) (.of_forall fun v => by rw [re_sq]; exact sq_nonneg _) z hw
  have l' : (k : ℝ) ≤ 1 := by
    simp only [map_natCast, sub_re, one_re, natCast_re, zero_re] at l
    linarith
  have l'' : k ≤ 1 := by exact_mod_cast l'
  obtain rfl : k = 1 := le_antisymm l'' k0
  refine A.eq τ ρ rτ rρ ?_
  have e : (1 : ℂ) - ((1 : ℕ) : ℂ) - (conj ((1 : ℕ) : ℂ) - 1) = 0 := by simp
  rw [e] at hw
  exact hw
end

def Agree (ρ b : Sys K) (w : Pl ℚ) : Prop := ∀ v : Pl K, v.under (𝓞 ℚ) = w → HasResidueDegreeOne ℚ v → ρ v = b v

variable {T : Pl ℚ → Finset (Pl K)} {N : ℕ} {M : (Pl ℚ → ℂ) → ℂ}

theorem bounded_degreeOnePlaceSum (hN : ∀ w, (T w).card ≤ N) {φ : Pl K → ℂ} (h : Bd φ) : Bd (degreeOnePlaceSum T φ) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨N * |C|, fun w => fibre_norm (T w) (HasResidueDegreeOne ℚ) (hN w) (abs_nonneg C) fun v _ => (hC v).trans (le_abs_self C)⟩

section
variable (hT : ∀ w v, v ∈ T w ↔ v.under (𝓞 ℚ) = w) (hN : ∀ w, (T w).card ≤ N) (L : MeanOverPlacesRules M)
include hT hN L

theorem val {F : Pl K → ℂ} {k : ℂ} (b : Bd F) (h : HasDirichletMean₂ F k) : M (degreeOnePlaceSum T F) = k :=
  L.mn _ _ (bounded_degreeOnePlaceSum hN b) ((hasDirichletMean_degreeOnePlaceSum_iff hT (degs K) b k).2 h)

theorem bound {ε : ℝ} {ρ b : Sys K} (h : Nearly ε ρ b) {F G : Pl K → ℂ} (bF : Bd F) (bG : Bd G) {C : ℝ} (C0 : 0 ≤ C)
    (e : ∀ᶠ v in cofinite, HasResidueDegreeOne ℚ v → (F v).re ≤ (G v).re + C ∧ (Agree ρ b (v.under (𝓞 ℚ)) → (F v).re ≤ (G v).re)) :
    (M (degreeOnePlaceSum T F)).re ≤ (M (degreeOnePlaceSum T G)).re + N * C * ε := by
  obtain ⟨ψ, m, bψ, p0, hm, le, ne⟩ := h
  have mΨ := (auxiliary_assembly_step_holds ℚ).mul _ _ ((N * C : ℝ) : ℂ) ((hasDirichletMean_degreeOnePlaceSum_iff hT (degs K) bψ m).2 hm)
  have b2 : Bd fun w => ((N * C : ℝ) : ℂ) * degreeOnePlaceSum T (fun v => (ψ v : ℂ)) w := Pair.bd_smul _ (bounded_degreeOnePlaceSum hN bψ)
  have pt : ∀ᶠ w in cofinite, (degreeOnePlaceSum T F w).re ≤ ((degreeOnePlaceSum T G + fun w => ((N * C : ℝ) : ℂ) * degreeOnePlaceSum T (fun v => (ψ v : ℂ)) w) w).re := by
    filter_upwards [(degs K).down _ e, (degs K).down _ ne] with w h1 h2
    refine fibre_le (T w) (HasResidueDegreeOne ℚ) (hN w) C0 (Agree ρ b w) p0 (fun v hv p => ?_) fun g => ?_
    · have u := (hT w v).1 hv
      have x := h1 v u p
      rwa [u] at x
    · by_contra c
      refine g fun v u p => ?_
      by_contra d
      exact c ⟨v, (hT w v).2 u, p, h2 v u d⟩
  have l := L.le _ _ (bounded_degreeOnePlaceSum hN bF) (Pair.bd_add (bounded_degreeOnePlaceSum hN bG) b2) pt
  rw [L.add _ _ (bounded_degreeOnePlaceSum hN bG) b2, L.mn _ _ b2 mΨ, add_re, re_ofReal_mul] at l
  have NC : (0 : ℝ) ≤ N * C := by positivity
  have := mul_le_mul_of_nonneg_left le NC
  linarith

variable {ε : ℝ} {n : ℕ} {ρ : Sys K} {c : Sys ℚ} (h : Nearly ε ρ (res K c)) (tρ : Tm ρ) (kρ : HasRank₃ n ρ) (tc : Tm c) (kc : HasRank₃ n c) (ic : Irr (res K c))
include h tρ kρ

section
include tc kc ic

theorem irr_near (e1 : (N : ℝ) * n ^ 2 * ε ≤ 1 / 8) {m : ℕ} (hm : HasMeanInnerProduct (tr ρ) (tr ρ) m) : Irr ρ := by
  have bx := (auxiliary_assembly_step_holds K).tm _ tρ
  have bY := (auxiliary_assembly_step_holds K).tm _ (tempered_res₂ (K := K) tc)
  have hx := tr_le tρ kρ
  have hy := tr_le (tempered_res₂ (K := K) tc) (rk_res kc)
  have ag : ∀ v, HasResidueDegreeOne ℚ v → Agree ρ (res K c) (v.under (𝓞 ℚ)) → tr ρ v = tr (res K c) v := fun v p g => congrArg Multiset.sum (g v rfl p)
  have l1 := bound hT hN L h (Pair.bounded_mul_conj bx bx) (Pair.bounded_mul_conj bY bY) (sq_nonneg (n : ℝ))
    (hx.mono fun v hv p => ⟨sq_le_add _ hv, fun g => by rw [ag v p g]⟩)
  have l2 := bound hT hN L h (Pair.bounded_mul_conj bY bY) (Pair.bounded_mul_conj bx bx) (sq_nonneg (n : ℝ))
    (hy.mono fun v hv p => ⟨sq_le_add _ hv, fun g => by rw [ag v p g]⟩)
  rw [val hT hN L (Pair.bounded_mul_conj bx bx) hm, val hT hN L (Pair.bounded_mul_conj bY bY) ic, natCast_re, one_re] at l1 l2
  have a1 : (m : ℝ) < 2 := by linarith
  have a2 : (0 : ℝ) < m := by linarith
  have a1' : m < 2 := by exact_mod_cast a1
  have a2' : 0 < m := by exact_mod_cast a2
  obtain rfl : m = 1 := by omega
  rw [Nat.cast_one] at hm
  exact hm

theorem three_quarters_le_re_mean_tr_induced (e1 : (N : ℝ) * n ^ 2 * ε ≤ 1 / 8) : 3 / 4 ≤ (M fun w => tr (inductionToRat ρ) w * conj (tr c w)).re := by
  have bx := (auxiliary_assembly_step_holds K).tm _ tρ
  have bY := (auxiliary_assembly_step_holds K).tm _ (tempered_res₂ (K := K) tc)
  have hx := tr_le tρ kρ
  have hy := tr_le (tempered_res₂ (K := K) tc) (rk_res kc)
  have ag : ∀ v, HasResidueDegreeOne ℚ v → Agree ρ (res K c) (v.under (𝓞 ℚ)) → tr ρ v = tr (res K c) v := fun v p g => congrArg Multiset.sum (g v rfl p)
  have l := bound hT hN L h (Pair.bounded_mul_conj bY bY) (Pair.bounded_mul_conj bx bY) (C := 2 * (n : ℝ) ^ 2) (by positivity)
    ((hx.and hy).mono fun v hv p => ⟨sq_le_mix hv.1 hv.2, fun g => by rw [ag v p g]⟩)
  rw [val hT hN L (Pair.bounded_mul_conj bY bY) ic, one_re, degreeOnePlaceSum_projection_formula hT, ← trace_inductionToRat hT] at l
  linarith
end

theorem mackey [IsGalois ℚ K] (le : Module.finrank ℚ K ≤ N) (e3 : (N : ℝ) ^ 3 * n ^ 2 * ε ≤ 1 / 8) {τ : Pl K → ℂ} (bτ : Bd τ) (iτ : HasMeanInnerProduct τ τ 1)
    (bA : Bd (tr (res K (inductionToRat ρ)))) {a k : ℕ} (ha : HasMeanInnerProduct τ (tr (res K (inductionToRat ρ))) a) (a1 : 1 ≤ a) (hk : HasMeanInnerProduct τ (tr ρ) k) : 1 ≤ k := by
  have Gl := Main.Top.separating_hecke_characters_galois_statement ℚ K
  have bx := (auxiliary_assembly_step_holds K).tm _ tρ
  have hx := (degs K).up _ ((degs K).down _ (tr_le tρ kρ))
  have cd : Fintype.card Gal(K/ℚ) ≤ N := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    exact le
  have b1 : Bd fun v => ((Fintype.card Gal(K/ℚ) : ℕ) : ℂ) * (τ v * conj (tr ρ v)) := Pair.bd_smul _ (Pair.bounded_mul_conj bτ bx)
  have b2 : Bd fun v => (1 / 2 : ℂ) * (τ v * conj (τ v)) := Pair.bd_smul _ (Pair.bounded_mul_conj bτ bτ)
  have mG := (auxiliary_assembly_step_holds K).add _ _ _ _ b1 b2 ((auxiliary_assembly_step_holds K).mul _ _ _ hk) ((auxiliary_assembly_step_holds K).mul _ _ _ iτ)
  have et : ∀ᶠ v in cofinite, tr (res K (inductionToRat ρ)) v = ∑ σ : Gal(K/ℚ), tr ρ (Hk.gal σ v) := (Descent.chi K).2.1.mono fun v hv => by
    unfold tr
    rw [hv, Multiset.sum_sum]
  have ag : ∀ v, HasResidueDegreeOne ℚ v → Agree ρ (res K c) (v.under (𝓞 ℚ)) → ∀ σ : Gal(K/ℚ), tr ρ (Hk.gal σ v) = tr ρ v := fun v p g σ => by
    obtain ⟨u1, u2, -⟩ := Gl.under σ v
    have u3 : (Hk.gal σ v).asIdeal.inertiaDeg (𝓞 ℚ) = v.asIdeal.inertiaDeg (𝓞 ℚ) := u2
    have p1 : v.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := p
    have p2 : HasResidueDegreeOne ℚ (Hk.gal σ v) := u3.trans p1
    unfold tr
    rw [g _ u1 p2, g v rfl p, res, res, u1, u3]
  have l := bound hT hN L h (Pair.bounded_mul_conj bτ bA) (Pair.bd_add b1 b2) (C := (2 * N * n : ℝ) ^ 2 / 2) (by positivity)
    ((hx.and et).mono fun v hv p => ⟨mix_le (τ v) (by rw [hv.2]; exact sum_sub_le cd (fun σ => hv.1 _ (Gl.under σ v).1) (hv.1 v rfl)),
      fun g => (mix_le (τ v) (D := 0) (by rw [hv.2]; exact sum_sub_zero (ag v p g))).trans_eq (by simp)⟩)
  rw [val hT hN L (Pair.bounded_mul_conj bτ bA) ha, val hT hN L (Pair.bd_add b1 b2) mG] at l
  by_contra k0
  obtain rfl : k = 0 := by omega
  have e : (((Fintype.card Gal(K/ℚ) : ℕ) : ℂ) * ((0 : ℕ) : ℂ) + (1 / 2 : ℂ) * 1).re = 1 / 2 := by norm_num
  rw [e, natCast_re] at l
  have a' : (1 : ℝ) ≤ a := by exact_mod_cast a1
  have r : (N : ℝ) * ((2 * N * n : ℝ) ^ 2 / 2) * ε = 2 * ((N : ℝ) ^ 3 * n ^ 2 * ε) := by ring
  linarith
end

theorem lim_sum {M : (Pl K → ℂ) → ℂ} (L : MeanOverPlacesRules M) {r : ℕ} {φ ψ : Pl K → ℂ} {f : Fin r → Pl K → ℂ} (bφ : Bd φ) (bψ : Bd ψ) (bf : ∀ t, Bd (f t))
    (e : φ =ᶠ[cofinite] ∑ t, f t) : (M fun v => φ v * conj (ψ v)) = ∑ t, M fun v => f t v * conj (ψ v) := by
  have s := L.sum _ Finset.univ (fun _ => 1) (fun t v => f t v * conj (ψ v)) fun t _ => Pair.bounded_mul_conj (bf t) bψ
  simp only [one_smul, one_mul] at s
  rw [← s]
  refine L.ae _ _ (Pair.bounded_mul_conj bφ bψ) (e.mono fun v hv => ?_)
  simp only [hv, Finset.sum_apply, Finset.sum_mul]

theorem multiple {α ρ : Sys K} {m n : ℕ} (e : α =ᶠ[cofinite] ∑ _t : Fin m, ρ) (b : Bd (tr ρ)) (i : Irr ρ) (k : HasRank₃ n ρ) :
    HasRank₃ (m * n) α ∧ HasMeanInnerProduct (tr α) (tr α) (m ^ 2 : ℕ) := by
  refine ⟨(Filter.Eventually.and e k).mono fun v hv => ?_, ?_⟩
  · have h1 : α v = ∑ _t : Fin m, ρ v := hv.1.trans (Finset.sum_apply _ _ _)
    have h2 : (ρ v).card = n := hv.2
    rw [h1, Multiset.card_sum]
    simp [h2]
  · have s : (m : ℂ) • tr ρ =ᶠ[cofinite] tr α := (tr_sum e).mono fun v hv => by
      rw [hv]
      simp
    have b' := Pair.bd_smul (m : ℂ) b
    have p := Pair.congr (auxiliary_assembly_step_holds K) b' b' s s (Pair.smul_l (auxiliary_assembly_step_holds K) (m : ℂ) (Pair.smul_r (auxiliary_assembly_step_holds K) (m : ℂ) i))
    have q : (m : ℂ) * (conj (m : ℂ) * 1) = ((m ^ 2 : ℕ) : ℂ) := by
      rw [map_natCast, mul_one, Nat.cast_pow, sq]
    rwa [q] at p

end CuspidalSystemBaseChange
open CuspidalSystemBaseChange

theorem s_down : St_down := by
  intro R P A n N
  obtain ⟨ε, e0, e1, e2, e3⟩ := exists_eps (a := (N : ℝ) * n ^ 2) (b := ((N : ℝ) * n) ^ 2) (c := (N : ℝ) ^ 3 * n ^ 2) (by positivity) (by positivity) (by positivity)
  refine ⟨ε, e0, fun E _ _ _ c ρ M le tc kc ic rρ kρ h L => ?_⟩
  choose T hN' hT using (degs E).fib
  have hN : ∀ w, (T w).card ≤ N := fun w => (hN' w).trans le
  have tρ := (A E).tm ρ rρ
  obtain ⟨m₀, h₀⟩ := (A E).ip ρ ρ rρ rρ
  have iρ := irr_near hT hN L h tρ kρ tc kc ic e1 h₀
  have rI := P.induce E ρ rρ
  have rA := P.restrict E _ rI
  obtain ⟨r, θ, hθ, eθ⟩ := (A ℚ).split _ rI
  have co := three_quarters_le_re_mean_tr_induced hT hN L h tρ kρ tc kc ic e1
  rw [lim_sum L (bd (A ℚ) rI) ((auxiliary_assembly_step_holds ℚ).tm c tc) (fun t => bd (A ℚ) (hθ t).1) (tr_sum eθ)] at co
  obtain ⟨a, ha⟩ := (A ℚ).ip _ _ rI rI
  have bI : ∀ᶠ w in cofinite, ‖tr (inductionToRat ρ) w‖ ≤ (N : ℝ) * n := ((degs E).down _ (tr_le tρ kρ)).mono fun w hw => by
    rw [trace_inductionToRat hT]
    exact fibre_norm (T w) (HasResidueDegreeOne ℚ) (hN w) (Nat.cast_nonneg n) fun v hv => hw v ((hT w v).1 hv)
  have a1 := Pair.sq_le (auxiliary_assembly_step_holds ℚ) bI ha
  rw [natCast_re] at a1
  have a2 : (r : ℝ) ≤ a := by exact_mod_cast count (A ℚ) rI hθ eθ ha
  obtain ⟨t, ht⟩ := exists_large e0 (a2.trans a1) e2 co
  have rB := fun s => P.restrict E _ (hθ s).1
  obtain ⟨m, τ, hτ, eτ⟩ := (A E).split _ (rB t)
  have eq : ∀ s, τ s =ᶠ[cofinite] ρ := fun s => by
    obtain ⟨k₁, h1⟩ := (A E).ip _ _ (hτ s).1 (rB t)
    obtain ⟨k₂, h2⟩ := (A E).ip _ _ (hτ s).1 rA
    obtain ⟨k₃, h3⟩ := (A E).ip _ _ (hτ s).1 rρ
    have l1 := one_le (A E) (rB t) hτ eτ s h1
    have l2 := Ip_summand_le_Ip_sum (A E) (hτ s).1 rA rB (res_sum eθ) h2 t h1
    have l3 := mackey hT hN L h tρ kρ le e3 (bd (A E) (hτ s).1) (hτ s).2 (bd (A E) rA) h2 (l1.trans l2) h3
    exact eventuallyEq_of_irreducible_of_not_orthogonal (A E) (hτ s).1 rρ (hτ s).2 iρ h3 l3
  have em : res E (θ t) =ᶠ[cofinite] ∑ _s : Fin m, ρ := by
    filter_upwards [eτ, eventually_all.2 eq] with v h1 h2
    rw [h1, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun s _ => h2 s
  obtain ⟨k1, k2⟩ := multiple em (bd (A E) rρ) iρ kρ
  obtain ⟨d, hd⟩ := exists_hasRank_of_tempered ((A ℚ).tm _ (hθ t).1)
  obtain rfl : d = m * n := rk_unique (rk_res hd) k1
  exact ⟨θ t, m, (hθ t).1, (hθ t).2, hd, k2, ht⟩

end UnramifiedPlaces.PotentialAutomorphy
