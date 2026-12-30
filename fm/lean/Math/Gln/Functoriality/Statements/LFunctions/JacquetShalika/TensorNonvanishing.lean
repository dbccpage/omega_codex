import Gln.Functoriality.Statements.Statements.Cuspidality.MultisetFamilies
import Gln.Functoriality.Statements.Statements.Cuspidality.FamilyStatements
import Gln.Functoriality.Statements.LFunctions.JacquetShalika.Criterion
import Gln.Functoriality.Statements.LFunctions.JacquetShalika.RankinSelbergPole
import Gln.Functoriality.Statements.LFunctions.JacquetShalika.EulerProductPoleOrder
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Complex
open scoped Classical
noncomputable section
namespace TransferCuspidality.JacquetShalikaNonvanishing
open JacquetShalikaCriterion
variable {F : Type} [Field F] [NumberField F]

theorem den_ne (s : ℂ) (t : ℝ) (h : 1 < s.re) : s - 1 - t * I ≠ 0 := by
  intro h0
  have := congrArg Complex.re h0
  simp at this
  linarith

theorem loc (a b : Multiset ℂ) (X : ℂ) :
    (a.bind fun α => b.map fun β => (1 - α * β⁻¹ * X)⁻¹).prod = (inverseEulerFactor (pairs (· / ·) a b) X)⁻¹ := by
  unfold inverseEulerFactor pairs
  rw [← Multiset.prod_map_inv]
  congr 1
  rw [Multiset.map_bind]
  congr 1
  funext z
  rw [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro y _
  simp [div_eq_mul_inv]

theorem lFun_of_meromorphic_of_euler_of_ne_zero {σ : ℝ} {S : Finset (Pl F)} {a b : Fam F} {M : ℂ → ℂ} (hM : Meromorphic M)
    (hE : Euler (fun v => inverseEulerFactor (hom a b v)) S σ M) (hn : ∀ s : ℂ, σ < s.re → M s ≠ 0) :
    SatakeCuspidality.IsRankinSelbergLFunction σ S a b M := by
  refine ⟨fun z _ => hM z, fun s hs => ⟨hn s hs, ?_⟩⟩
  have := hE s hs
  convert this using 2 with v
  exact loc _ _ _

theorem map_star_bind_mul_eq_map_inv (a b : Multiset ℂ) (ha : a.map star = a.map (·⁻¹)) (hb : b.map star = b.map (·⁻¹)) :
    (a.bind fun z => b.map (z * ·)).map star = (a.bind fun z => b.map (z * ·)).map (·⁻¹) := by
  have e1 : (a.bind fun z => b.map (z * ·)).map star = (a.map star).bind fun w => (b.map star).map (w * ·) := by
    rw [Multiset.map_bind, Multiset.bind_map]
    congr 1
    funext z
    rw [Multiset.map_map, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro y _
    simp
  have e2 : (a.bind fun z => b.map (z * ·)).map (·⁻¹) =
      (a.map (·⁻¹)).bind fun w => (b.map (·⁻¹)).map (w * ·) := by
    rw [Multiset.map_bind, Multiset.bind_map]
    congr 1
    funext z
    rw [Multiset.map_map, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro y _
    simp [mul_comm]
  rw [e1, e2, ha, hb]

theorem nzL (hR : RankinSelbergFacts) (P Q : RealIsobaricSum F) (S : Finset (Pl F)) (a b : Fam F) (hP : P.Unitary) (hQ : Q.Unitary)
    (hab : ∀ v ∉ S, P.HasIsobaricSatakeParameters v (a v) ∧ Q.HasIsobaricSatakeParameters v (b v)) :
    ∃ L, Meromorphic L ∧ Euler (fun v => inverseEulerFactor (hom a b v)) S 1 L ∧ ∀ s : ℂ, 1 < s.re → L s ≠ 0 := by
  obtain ⟨p, hp⟩ := RankinSelbergPole.choosePar P hP S a fun v hv => (hab v hv).1
  obtain ⟨r, hr⟩ := RankinSelbergPole.choosePar Q hQ S b fun v hv => (hab v hv).2
  have hpr : ∀ (x : Fin P.r × Fin Q.r), ∀ v ∉ S, Sat v (P.f x.1).φ (p x.1 v) ∧ Sat v (Q.f x.2).φ (r x.2 v) :=
    fun x v hv => ⟨(hp v hv).1 x.1, (hr v hv).1 x.2⟩
  have R := fun x : Fin P.r × Fin Q.r => hR F (P.f x.1) (Q.f x.2) S (p x.1) (r x.2) (hpr x)
  choose φ e t h1 h2 h3 h4 h5 using R
  have hM : ∀ x, Meromorphic fun s : ℂ => φ x s / (s - 1 - t x * I) ^ e x := fun x => RankinSelbergPole.meromorphic_div_pow_sub (h1 x) _ _
  refine ⟨fun s => ∏ x, φ x s / (s - 1 - t x * I) ^ e x, ?_, ?_, ?_⟩
  · intro z
    exact MeromorphicAt.fun_prod fun x _ => hM x z
  · intro s hs
    have := hasProd_prod (s := Finset.univ) (fun x (_ : x ∈ Finset.univ) => h4 x s hs)
    convert this using 2 with v
    have hv := v.2
    have e1 : hom a b v.1 = pairs (· / ·) (∑ i, p i v.1) (∑ j, r j v.1) := by
      simp only [hom]; rw [(hp v.1 hv).2, (hr v.1 hv).2]
    beta_reduce
    rw [e1, RankinSelbergPole.eulerPolynomial_pairs_sum, Finset.prod_inv_distrib]
    rfl
  · intro s hs
    exact Finset.prod_ne_zero_iff.2 fun x _ => div_ne_zero (h2 x s hs.le) (pow_ne_zero _ (den_ne s _ hs))

theorem cont (hO : FamilyOperations) (hL : SatakeFamilyIdentities₂ F) (hR : RankinSelbergFacts) (P : RealIsobaricSum F) (a : Fam F)
    (hs : ∀ᶠ v in cofinite, P.HasIsobaricSatakeParameters v (a v))
    (hc : ∀ᶠ v in cofinite, (a v).map star = (a v).map (·⁻¹)) :
    ∃ B : Finset (Pl F), ∀ S : Finset (Pl F), B ⊆ S → ∃ (σ : ℝ) (M : ℂ → ℂ), Meromorphic M ∧
      Euler (fun v => inverseEulerFactor (hom a a v)) S σ M ∧ (∀ s : ℂ, σ < s.re → M s ≠ 0) ∧
      ((∃ k, P.x k < 0) → ∃ s0 : ℝ, 1 < s0 ∧ ¬ 0 ≤ meromorphicOrderAt M (s0 : ℂ)) := by
  have hdc : ∀ j, ∀ᶠ v in cofinite, (mem P j v).map star = (mem P j v).map (·⁻¹) := fun j =>
    ((hO F).2.2 _ (mem_cusp P a hs j)).2.2.2.mono fun v h => h.2
  have hG : ∀ᶠ v in cofinite, P.HasIsobaricSatakeParameters v (a v) ∧ (a v).map star = (a v).map (·⁻¹) ∧
      ∀ j, (mem P j v).map star = (mem P j v).map (·⁻¹) :=
    hs.and (hc.and (Filter.eventually_all.2 hdc))
  refine ⟨(Filter.eventually_cofinite.1 hG).toFinset, fun S hBS => ?_⟩
  have hgood : ∀ v, v ∉ S → P.HasIsobaricSatakeParameters v (a v) ∧ (a v).map star = (a v).map (·⁻¹) ∧
      ∀ j, (mem P j v).map star = (mem P j v).map (·⁻¹) := fun v hv => by
    by_contra h
    exact hv (hBS (by simpa using h))
  have hrs : ∀ p : Fin P.r × Fin P.r, ∃ (φ : ℂ → ℂ) (e : ℕ) (t : ℝ), Differentiable ℂ φ ∧
      (∀ s : ℂ, 1 ≤ s.re → φ s ≠ 0) ∧ e ≤ 1 ∧
      Euler (fun v => inverseEulerFactor (hom (mem P p.1) (mem P p.2) v)) S 1 (fun s => φ s / (s - 1 - t * I) ^ e) ∧
      (e = 1 ∧ t = 0 ↔ Iso (mem P p.1) (mem P p.2)) := fun p =>
    hR F (P.f p.1) (P.f p.2) S _ _ fun v hv =>
      ⟨mem_sat P a v (hgood v hv).1 _, mem_sat P a v (hgood v hv).1 _⟩
  choose φ e t hφ hnz he hE hI using hrs
  set c : Fin P.r × Fin P.r → ℝ := fun p => P.x p.1 + P.x p.2 with hcdef
  set M : ℂ → ℂ := fun s => ∏ p, φ p (s + (c p : ℂ)) / (s + (c p : ℂ) - 1 - t p * I) ^ e p with hMdef
  have hMm : Meromorphic M := fun x =>
    MeromorphicAt.fun_prod fun p _ => factor_mero (φ p) (hφ p) (e p) (t p) (c p) x
  have hb : ∀ s : ℂ, 1 + ∑ p, |c p| < s.re → ∀ p, 1 < (s + (c p : ℂ)).re := fun s h2 p => by
    have : |c p| ≤ ∑ p, |c p| := Finset.single_le_sum (f := fun p => |c p|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ p)
    have := neg_abs_le (c p)
    simp only [Complex.add_re, Complex.ofReal_re]; linarith
  refine ⟨1 + ∑ p, |c p|, M, hMm, ?_, ?_, ?_⟩
  · intro s hsC
    have := hasProd_prod (s := Finset.univ) (fun p _ => hE p (s + (c p : ℂ)) (hb s hsC p))
    convert this using 1
    funext v
    have hv := hgood v.1 v.2
    rw [euler_eq hO P a v.1 hv.1 hv.2.1 hv.2.2 s]
  · intro s hsC
    exact Finset.prod_ne_zero_iff.2 fun p _ => div_ne_zero (hnz p _ (hb s hsC p).le)
      (pow_ne_zero _ (den_ne _ _ (hb s hsC p)))
  · rintro ⟨k, hk⟩
    obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ P.x ⟨k, Finset.mem_univ k⟩
    have hx0 : P.x i0 < 0 := lt_of_le_of_lt (hi0 k (Finset.mem_univ k)) hk
    set s0 : ℝ := 1 - 2 * P.x i0 with hs0
    have overlap_one_tmul_smul : 1 < s0 := by linarith
    refine ⟨s0, overlap_one_tmul_smul, fun hL0 => ?_⟩
    rw [hMdef, meromorphicOrderAt_fun_prod (f := fun p s => φ p (s + (c p : ℂ)) / (s + (c p : ℂ) - 1 - t p * I) ^ e p)
      (fun p _ => factor_mero (φ p) (hφ p) (e p) (t p) (c p) _)] at hL0
    have hle : ∀ p, meromorphicOrderAt (fun s : ℂ => φ p (s + (c p : ℂ)) / (s + (c p : ℂ) - 1 - t p * I) ^ e p)
        (s0 : ℂ) ≤ 0 := fun p =>
      factor_le (φ p) (hφ p) (hnz p) (e p) (he p) (t p) (c p) s0 (by
        have h1 := hi0 p.1 (Finset.mem_univ _)
        have h2 := hi0 p.2 (Finset.mem_univ _)
        simp only [hcdef, hs0]; linarith)
    obtain ⟨he1, ht0⟩ := (hI (i0, i0)).2 (hL.refl _)
    have hpole : meromorphicOrderAt (fun s : ℂ => φ (i0, i0) (s + (c (i0, i0) : ℂ)) /
        (s + (c (i0, i0) : ℂ) - 1 - t (i0, i0) * I) ^ e (i0, i0)) (s0 : ℂ) = ((-1 : ℤ) : WithTop ℤ) := by
      rw [he1, ht0]
      exact factor_pole _ (hφ _) (hnz _) _ _ (by simp only [hcdef, hs0]; ring)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i0, i0))] at hL0
    rw [hpole] at hL0
    have hrest := Finset.sum_nonpos (s := Finset.univ.erase (i0, i0)) fun p _ => hle p
    have hfin : (0 : WithTop ℤ) ≤ ((-1 : ℤ) : WithTop ℤ) := le_trans hL0 (add_le_of_nonpos_right hrest)
    exact absurd hfin (by decide)

end TransferCuspidality.JacquetShalikaNonvanishing
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Complex
open scoped Classical
noncomputable section
namespace TransferCuspidality.TensorProductLFunction
open JacquetShalikaCriterion JacquetShalikaNonvanishing
variable {F : Type} [Field F] [NumberField F]

theorem cnt (P Q : RealIsobaricSum F) :
    {p : Fin P.r × Fin Q.r | ∃ c, Par (P.f p.1) c ∧ Par (Q.f p.2) c}.ncard =
      (Finset.univ.filter fun p : Fin P.r × Fin Q.r => SatakeCuspidality.Iso (P.f p.1) (Q.f p.2)).card := by
  have hset : {p : Fin P.r × Fin Q.r | ∃ c, Par (P.f p.1) c ∧ Par (Q.f p.2) c} =
      ↑(Finset.univ.filter fun p : Fin P.r × Fin Q.r => SatakeCuspidality.Iso (P.f p.1) (Q.f p.2)) := by
    ext x
    simp [SatakeCuspidality.Iso, SatakeCuspidality.Has, Par]
  rw [hset, Set.ncard_coe_finset]

theorem t1a (hK : CuspidalityInputs) (hR : RankinSelbergFacts) (P Q : RealIsobaricSum F) (S : Finset (Pl F)) (A B : Fam F) (hP : P.Unitary) (hQ : Q.Unitary)
    (h1 : ∀ v ∉ S, P.HasIsobaricSatakeParameters v (A v)) (h2 : ∀ v ∉ S, Q.HasIsobaricSatakeParameters v (B v)) :
    ∃ L, SatakeCuspidality.IsRankinSelbergLFunction 1 S A B L ∧
      SatakeCuspidality.Pole L (Finset.univ.filter fun p : Fin P.r × Fin Q.r => SatakeCuspidality.Iso (P.f p.1) (Q.f p.2)).card := by
  have hab : ∀ v ∉ S, P.HasIsobaricSatakeParameters v (A v) ∧ Q.HasIsobaricSatakeParameters v (B v) := fun v hv => ⟨h1 v hv, h2 v hv⟩
  obtain ⟨L, hLm, hLE, hLn⟩ := nzL hR P Q S A B hP hQ hab
  obtain ⟨L', hm', hE', ho⟩ := js hK.l0 hR hK.ops F P Q S A B hP hQ hab
  refine ⟨L, lFun_of_meromorphic_of_euler_of_ne_zero hLm hLE hLn, ?_⟩
  unfold SatakeCuspidality.Pole
  rw [EulerProductOrderOfPole.order_unique (x := hom A B) ⟨hLm, 1, hLE⟩ ⟨hm', 1, hE'⟩, ho, cnt]

theorem eqv {S : Finset (Pl F)} {A : Fam F} (P : RealIsobaricSum F) (h1 : ∀ v ∉ S, P.HasIsobaricSatakeParameters v (A v)) :
    (Finset.univ.filter fun p : Fin P.r × Fin P.r => SatakeCuspidality.Iso (P.f p.1) (P.f p.2)).card = 1 ↔ P.r = 1 := by
  have hs : ∀ᶠ v in cofinite, P.HasIsobaricSatakeParameters v (A v) := by
    have : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
    exact this.mono h1
  rw [← count_one P.r (fun i j => SatakeCuspidality.Iso (P.f i) (P.f j)) fun i => ⟨mem P i, mem_par P A hs i, mem_par P A hs i⟩,
    Finset.card_filter, Fintype.sum_prod_type]

theorem t1 (hK : CuspidalityInputs) (hR : RankinSelbergFacts) : SatakeCuspidality.T1 F := by
  refine ⟨fun P Q S A B hP hQ h1 h2 => t1a hK hR P Q S A B hP hQ h1 h2, fun P S A hP h1 => ?_⟩
  have hs : ∀ᶠ v in cofinite, P.HasIsobaricSatakeParameters v (A v) := by
    have : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
    exact this.mono h1
  refine ⟨(hK.jacquetShalikaCriterion₂ F P A hs (Or.inl hP)).1, fun L hL => ?_⟩
  obtain ⟨L', hL', hp⟩ := t1a hK hR P P S A A hP hP h1 h1
  have ho : meromorphicOrderAt L 1 = meromorphicOrderAt L' 1 :=
    order_unique (fun z => hL.1 z (Set.mem_univ z)) (fun z => hL'.1 z (Set.mem_univ z)) 1
      (fun s hs' => ((hL.2 s hs').2).unique ((hL'.2 s hs').2)) 1
  unfold SatakeCuspidality.Pole at hp ⊢
  rw [ho, hp, ← eqv P h1]
  constructor
  · intro h; rw [h]
  · intro h
    have h' : (-((Finset.univ.filter fun p : Fin P.r × Fin P.r => SatakeCuspidality.Iso (P.f p.1) (P.f p.2)).card : ℤ) : ℤ) = -((1 : ℕ) : ℤ) :=
      WithTop.coe_injective h
    omega

theorem t3 (hK : CuspidalityInputs) (hR : RankinSelbergFacts) (hT : C2 F) (A A' C : Fam F) (hA : SatakeCuspidality.Cusp A) (hA' : SatakeCuspidality.Cusp A') (hC : SatakeCuspidality.Tens A A' C) :
    ∀ᶠ S : Finset (Pl F) in atTop, ∃ σ L, SatakeCuspidality.IsRankinSelbergLFunction σ S C C L ∧
      (SatakeCuspidality.Cusp C ↔ SatakeCuspidality.Pole L 1 ∧ ∀ x : ℝ, 1 < x → 0 ≤ meromorphicOrderAt L x) := by
  obtain ⟨f, hf⟩ := id hA
  obtain ⟨f', hf'⟩ := id hA'
  obtain ⟨P, -, hPs, -⟩ := hT f f'
  have hs : ∀ᶠ v in cofinite, P.HasIsobaricSatakeParameters v (C v) := by
    filter_upwards [hf, hf', hC] with v h1 h2 h3
    rw [h3]; exact hPs v _ _ h1 h2
  have hc : ∀ᶠ v in cofinite, (C v).map star = (C v).map (·⁻¹) := by
    filter_upwards [((hK.ops F).2.2 A hA).2.2.2, ((hK.ops F).2.2 A' hA').2.2.2, hC] with v h1 h2 h3
    rw [h3]; exact map_star_bind_mul_eq_map_inv _ _ h1.2 h2.2
  have jc := hK.jacquetShalikaCriterion₂ F P C hs (Or.inr hc)
  obtain ⟨B, hB⟩ := cont hK.ops (hK.l0 F) hR P C hs hc
  by_cases hU : P.Unitary
  · have hAut : Aut C := ⟨P, hU, hs⟩
    filter_upwards [eventually_ge_atTop B, (hK.pr F).pole C C hAut hAut] with S hS hp
    obtain ⟨L', hL', h1, h2⟩ := hp
    obtain ⟨σ, M, hMm, hE, hnz, -⟩ := hB S hS
    have hord := EulerProductOrderOfPole.order_unique (x := hom C C) ⟨hMm, σ, hE⟩ hL'
    refine ⟨σ, M, lFun_of_meromorphic_of_euler_of_ne_zero hMm hE hnz, ?_⟩
    have hcr : SatakeCuspidality.Cusp C ↔ homPoleOrder C C = 1 := (hK.pr F).crit C hAut
    rw [hcr]
    unfold SatakeCuspidality.Pole
    rw [hord 1, h1]
    constructor
    · intro h
      rw [h]
      exact ⟨rfl, fun x hx => by rw [hord x]; exact h2 x hx⟩
    · rintro ⟨h, -⟩
      have h' : (-((homPoleOrder C C : ℕ) : ℤ) : ℤ) = -((1 : ℕ) : ℤ) := WithTop.coe_injective h
      omega
  · filter_upwards [eventually_ge_atTop B] with S hS
    obtain ⟨σ, M, hMm, hE, hnz, hneg⟩ := hB S hS
    refine ⟨σ, M, lFun_of_meromorphic_of_euler_of_ne_zero hMm hE hnz, ?_⟩
    have hB0 := sum_rank_mul_exponent_eq_zero hK.ops (hK.l0 F) (hK.dec F) P C hs hc
    have hk : ∃ k, P.x k < 0 := by
      by_contra hno
      push Not at hno
      apply hU
      intro i
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_nonneg (Nat.cast_nonneg _) (hno j))).1 hB0 i (Finset.mem_univ i)
      have hn : (0 : ℝ) < (P.f i).n := by exact_mod_cast (P.f i).pos
      rcases mul_eq_zero.1 hz with h | h
      · exact absurd h hn.ne'
      · exact h
    obtain ⟨s0, h1, h2⟩ := hneg hk
    constructor
    · intro h
      exact absurd (jc.2.2 (jc.1.1 h)) hU
    · rintro ⟨-, h⟩
      exact absurd (h s0 h1) h2

end TransferCuspidality.TensorProductLFunction

namespace TransferCuspidality
theorem cusp_iff_pole_eventually : TransferCuspidality.CuspidalityInputs → TransferCuspidality.RankinSelbergFacts → TransferCuspidality.AdmissibleSecondCondition → (∀ (F : Type) [Field F] [NumberField F], SatakeCuspidality.T1 F) ∧
    ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.Admissible F → ∀ A A' C : RamanujanSelberg.Pl F → Multiset ℂ,
      SatakeCuspidality.Cusp A → SatakeCuspidality.Cusp A' → SatakeCuspidality.Tens A A' C → ∀ᶠ S : Finset (RamanujanSelberg.Pl F) in Filter.atTop, ∃ σ L,
        SatakeCuspidality.IsRankinSelbergLFunction σ S C C L ∧ (SatakeCuspidality.Cusp C ↔ SatakeCuspidality.Pole L 1 ∧ ∀ x : ℝ, 1 < x → 0 ≤ meromorphicOrderAt L x) :=
  fun hK hR hT => ⟨fun _ _ _ => TensorProductLFunction.t1 hK hR, fun F _ _ hF A A' C hA hA' hC => TensorProductLFunction.t3 hK hR (hT F hF) A A' C hA hA' hC⟩
end TransferCuspidality

end
end
