import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.UnitaryIsobaricSums
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.ArchimedeanSeparation
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.IsobaricTensorProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.EulerProduct
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.ExponentSumReal
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
theorem ex_n (R : ℕ) : ∃ n, R ≤ n ∧ 1 ≤ n ∧ Even n ∧ (2 * n + 1).Prime := by
  obtain ⟨p, pp, lt, e⟩ := Nat.exists_prime_gt_modEq_one (k := 4) (2 * R + 2) (by norm_num)
  have h : p % 4 = 1 := e
  refine ⟨2 * (p / 4), by omega, by omega, ⟨p / 4, by ring⟩, ?_⟩
  rwa [show 2 * (2 * (p / 4)) + 1 = p by omega]
theorem bound {α : Type} (B : Multiset α) (Q : α → ℕ → Prop) (mono : ∀ a K K', K ≤ K' → Q a K → Q a K')
    (ex : ∀ a ∈ B, ∃ K, Q a K) : ∃ K, ∀ a ∈ B, Q a K := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a B ih =>
    obtain ⟨K, hK⟩ := ih fun b m => ex b (by simp [m])
    obtain ⟨K', hK'⟩ := ex a (by simp)
    refine ⟨max K K', fun b m => ?_⟩
    rcases Multiset.mem_cons.1 m with rfl | m
    · exact mono _ _ _ (le_max_right _ _) hK'
    · exact mono _ _ _ (le_max_left _ _) (hK b m)
variable {k : Fld} [NumberField k] [IsCMField k]
theorem ex_T (C : Core) (Bk : Base k) (V : Finset (AutomorphicTensorProduct.Pl k)) (hs : ∀ v ∈ V, Split v) (hc : CSt V) (N : ℕ) (p : N.Prime) :
    ∃ T : Types k N, V ⊆ T.S := by
  have O := own C
  obtain ⟨u, su⟩ : ∃ u : AutomorphicTensorProduct.Pl k, Split u := (O.fl.split k k k le_rfl le_rfl).2.2.2.2.2.1.nonempty
  have mem : ∀ v, v ∈ insert u V ↔ v = u ∨ v ∈ V := fun v => by simp
  obtain ⟨U1, s1, u1, c1, c2⟩ := half (hull (insert u V)) u (split_hull fun v m => by
      rcases (mem v).1 m with rfl | m
      · exact su
      · exact hs v m) (cst_hull _) (mem_hull.2 (.inl ((mem u).2 (.inl rfl))))
  have ty : ∀ w : AutomorphicTensorProduct.Pl k, ∃ a : Cl (ptV k w), w ∈ U1 → Cu a ∧ dm a = N := fun w => by
    by_cases m : w ∈ U1
    · obtain ⟨a, h, -⟩ := O.te k Bk.1 w N p (split_hull (fun v m => by
        rcases (mem v).1 m with rfl | m
        · exact su
        · exact hs v m) w (s1 m))
      exact ⟨a, fun _ => ⟨h.1, h.2.1⟩⟩
    · exact ⟨ch 1, fun h => (m h).elim⟩
  choose a ha using ty
  refine ⟨⟨U1, ⟨u, u1⟩, c1, a, ha⟩, fun v m => ?_⟩
  exact Types.mem_S.2 (c2 v (mem_hull.2 (.inl ((mem v).2 (.inr m)))))
theorem sph_pair {π ρ : CF k} {v : AutomorphicTensorProduct.Pl k} : SphI {π, ρ} v ↔ SphI {π} v ∧ SphI {ρ} v := by
  simp only [SphI, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, forall_eq_or_imp, forall_eq]
theorem sph_add {π ρ : CF k} {v : AutomorphicTensorProduct.Pl k} : SphI ({π} + {ρ}) v ↔ SphI {π} v ∧ SphI {ρ} v := by
  simp only [SphI, Multiset.mem_add, Multiset.mem_singleton, or_imp, forall_and, forall_eq]
theorem eventually_cofinite_comp_conj_place {P : AutomorphicTensorProduct.Pl k → Prop} (h : ∀ᶠ u in cofinite, P u) : ∀ᶠ u in cofinite, P (cv u) :=
  (Function.Involutive.injective conjPlace_conjPlace₂).tendsto_cofinite.eventually h
theorem pair_B (C : Core) (Bk : Base k) {π ρ : CF k} {B : Isob k} (uπ : π.f.Unitary) (uρ : ρ.f.Unitary) (W : IsWeakTensorProduct₂ {π} {ρ} B) :
    rank B = π.rk * ρ.rk ∧ ∀ v, SphI {π, ρ} v → SphI {π, ρ} (cv v) → SphI B v := by
  have I := C.gl
  obtain ⟨B', rB, sB, -⟩ := finalT1 C k {π} {ρ} Bk (unit_one.2 uπ) (unit_one.2 uρ)
  have key : ∀ v, SphI {π, ρ} v → SphI {π, ρ} (cv v) → SphI B' v ∧ satI B' v = tens (satI {π} v) (satI {ρ} v) := fun v a c =>
    sB v (sph_add.2 (sph_pair.1 c)) (sph_pair.1 a).1 (sph_pair.1 a).2
  have e : B = B' := strongMultiplicityOneNonunitary_holds I k _ _ (by
    filter_upwards [W, sph_ev I {π, ρ}, eventually_cofinite_comp_conj_place (sph_ev I {π, ρ})] with v w a c
    rw [w, (key v a c).2])
  subst e
  refine ⟨by rw [rB, rank_one, rank_one], fun v a c => (key v a c).1⟩
theorem abs_shift_lt_half_of_wTen (C : Core) (Bk : Base k) (h : Sh) (d : ExponentBelowHalfExists) {π ρ : CF k} {B : Isob k} (uπ : π.f.Unitary) (uρ : ρ.f.Unitary)
    (W : IsWeakTensorProduct₂ {π} {ρ} B) : ∀ σ ∈ B, |yy σ| < 1 / 2 := by
  have I := C.gl
  have tg : HasTensorProductsForInvolution (cv : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k) := ⟨conjPlace_conjPlace₂, fun X Z uX uZ => finalT1 C k X Z Bk uX uZ⟩
  obtain ⟨δ, δ0, δ1, hδ⟩ := d k cv tg {π} (unit_one.2 uπ) (Multiset.singleton_ne_zero _)
  have bd : ExponentBoundAE {π} δ := by
    filter_upwards [sph_ev I {π}, eventually_cofinite_comp_conj_place (sph_ev I {π})] with u a c
    exact (hδ u ⟨a, c⟩).1
  exact fun σ m => (h k {π} {ρ} B δ (unit_one.2 uπ) (unit_one.2 uρ) W δ0 bd σ m).trans_lt δ1
theorem shift_mem_complexParameter_of_mem_unitary (σ : CF k) (w : CP k) {a : ℤ × ℂ} (m : a ∈ (U σ).f.parC w) : (a.1, a.2 + (yy σ : ℂ)) ∈ σ.f.parC w := by
  rw [f_eq σ, CMBaseChange.ArchimedeanSeparation.complexParameter_twAbs₂ LocalHarmonicAnalysis.locAll.2.1]
  exact Multiset.mem_map_of_mem (fun x : ℤ × ℂ => (x.1, x.2 + (yy σ : ℂ))) m
theorem rk_filter (B : Isob k) (p : CF k → Prop) [DecidablePred p] : ((B.filter p).map CF.rk).sum ≤ rank B := by
  obtain ⟨r, e⟩ := Multiset.le_iff_exists_add.1 (Multiset.map_le_map (f := CF.rk) (Multiset.filter_le p B))
  rw [rank, e, Multiset.sum_add]
  omega
end CyclicBaseChange.ExponentSumReal
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.ExponentSumReal
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
variable {k : Fld} [NumberField k] [IsCMField k]
theorem finitePartLFunction_ne_zero (I : In) {N : ℕ} {τ : Cusp k (Fin (2 * N + 1))} (u : τ.Unitary) {χ : Hecke k} (hχ : Fin0 χ) {σ : CF k} (r : σ.rk ≤ N)
    {f} (F : IsFinitePartLFunction τ ((uu σ).tw χ) f) {s : ℂ} (hs : 1 ≤ s.re) : f s ≠ 0 := fun z => by
  obtain ⟨P, Pd, ε, J, d, l⟩ := F
  exact not_van I (a := cf τ (Nat.succ_pos _)) (b := cf ((uu σ).tw χ) σ.2) u
    (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ (Ar.unitary_hecke_of_finite_order hχ) (unitaryNormalisation_unitary σ)) (by show 2 * N + 1 ≠ σ.rk; omega) hs ⟨P, Pd, ε, f, J, d, l, z⟩
end CyclicBaseChange.ExponentSumReal
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl ExponentSumReal
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
theorem ExponentSumReal.sumI0_of_zero_mirror_nonvanishing (C : AutomorphicTensorProduct.Core) (hs : Sym) (h : Sh) (d : ExponentBelowHalfExists) (z : ZeroForcedByFormalParameter) (m : ZeroMirrorImage) (nv : NonvanishingEvenCM) : ComplexExponentsAddSplit := by
  intro k _ _ Bk π ρ B w ν t uπ uρ W sp hν ht mπ mρ
  by_contra! neg
  have I := C.gl
  obtain ⟨rB, sB⟩ := pair_B C Bk uπ uρ W
  have yl := abs_shift_lt_half_of_wTen C Bk h d uπ uρ W
  obtain ⟨n, n1, n2, n3, n4⟩ := ex_n (2 * (π.rk * ρ.rk))
  have fin : {v | ¬ SphI {π, ρ} v}.Finite := sph_ev I {π, ρ}
  obtain ⟨T, hT⟩ := ex_T C Bk (hull fin.toFinset) (split_hull fun v m => (sp v).resolve_right (by simpa using m)) (cst_hull _)
    (2 * n + 1) n4
  have out : ∀ v ∉ T.S, SphI {π, ρ} v := fun v o => by
    by_contra c
    exact o (hT (mem_hull.2 (.inl (by simpa using c))))
  have out' : ∀ v ∉ T.S, SphI {π, ρ} (cv v) := fun v o => by
    by_contra c
    exact o (hT (mem_hull.2 (.inr (by simpa using c))))
  have oB : ∀ v ∉ T.S, SphI B v := fun v o => sB v (out v o) (out' v o)
  have rk : ∀ σ ∈ B, σ.rk ≤ π.rk * ρ.rk := fun σ mσ => by
    rw [← rB]; exact Multiset.single_le_sum (by simp) _ (Multiset.mem_map_of_mem _ mσ)
  let x : CF k → ℝ := fun σ => ν + t + yy σ
  have xl : ∀ σ ∈ B, -1 < x σ := fun σ mσ => by
    have := (abs_lt.1 (yl σ mσ)).1
    show -1 < ν + t + yy σ
    linarith
  let Y : Multiset (CF k × ℝ) := (B.filter fun σ => 0 < x σ ∧ x σ < 1).map fun σ => (U σ, |x σ - 1 / 2|)
  have mY : ∀ σ ∈ B, 0 < x σ → x σ < 1 → (U σ, |x σ - 1 / 2|) ∈ Y := fun σ mσ a b =>
    Multiset.mem_map_of_mem (fun σ => (U σ, |x σ - 1 / 2|)) (Multiset.mem_filter.2 ⟨mσ, a, b⟩)
  have cY : ∀ p ∈ Y, p.1.f.Unitary ∧ 0 ≤ p.2 ∧ p.2 < 1 / 2 ∧ ∀ v ∉ T.S, (p.1.f.loc v).Sph := fun p mp => by
    obtain ⟨σ, mσ, rfl⟩ := Multiset.mem_map.1 mp
    obtain ⟨mσ, a, b⟩ := Multiset.mem_filter.1 mσ
    exact ⟨unitaryNormalisation_unitary σ, abs_nonneg _, abs_lt.2 ⟨by linarith, by linarith⟩, fun v o => CMBaseChange.sph_U (oB v o σ mσ)⟩
  have rY : 2 * (Y.map fun p => p.1.rk).sum ≤ n := by
    have e : (Y.map fun p => p.1.rk) = (B.filter fun σ => 0 < x σ ∧ x σ < 1).map CF.rk := by
      simp only [Y, Multiset.map_map]; rfl
    have := rk_filter B fun σ => 0 < x σ ∧ x σ < 1
    rw [e]; omega
  obtain ⟨κ0, nv⟩ := nv k Bk.1 n T Y n2 n3 n4 cY rY
  obtain ⟨K, hK⟩ := bound B (fun σ K => x σ < 1 / 2 → ∀ (l : ArithProgressionWeights k) χ τ f, (∀ φ, l.c φ = 0 ∧ K ≤ l.st φ) → Fin0 χ → Tw T l τ →
      IsFinitePartLFunction τ ((U σ).f.tw χ) f → f (x σ) = 0 → f (1 - x σ) = 0)
    (fun σ K K' le H a l χ τ f hl => H a l χ τ f fun φ => ⟨(hl φ).1, le.trans (hl φ).2⟩)
    fun σ mσ => by
      by_cases a : x σ < 1 / 2
      · obtain ⟨K, hK⟩ := m k Bk n T (U σ) (x σ) n4 (unitaryNormalisation_unitary σ) (by have := rk σ mσ; show σ.rk ≤ n; omega)
          (fun v o => CMBaseChange.sph_U (oB v o σ mσ)) a (xl σ mσ) fun w' c mc => by
            by_cases ci : c.2.im = 0
            · right
              have := neg σ mσ w' _ (shift_mem_complexParameter_of_mem_unitary σ w' mc) (by simpa using ci)
              simp only [Complex.add_re, Complex.ofReal_re] at this
              show 0 < ν + t + yy σ + c.2.re
              linarith
            · exact .inl ci
        exact ⟨K, fun _ => hK⟩
      · exact ⟨0, fun b => (a b).elim⟩
  let l : ArithProgressionWeights k := ⟨fun _ => 0, fun _ => max (max κ0 K) 1, fun _ => by simp, fun _ => rfl⟩
  obtain ⟨χ, τ, hχ, tτ, nv⟩ := nv l fun φ => (le_max_left _ _).trans (le_max_left _ _)
  have hl : ∀ φ, l.c φ = 0 ∧ 1 ≤ l.st φ := fun φ => ⟨rfl, le_max_right _ _⟩
  have hl' : ∀ φ, l.c φ = 0 ∧ K ≤ l.st φ := fun φ => ⟨rfl, (le_max_right _ _).trans (le_max_left _ _)⟩
  obtain ⟨σ, mσ, f, F, e⟩ := z k Bk n T π ρ B w ν t n4 uπ uρ W (by omega) (fun v o => ⟨out v o, oB v o⟩) hν ht mπ mρ l χ τ hl hχ tτ
  have e' : f (x σ) = 0 := by
    rw [← e]; congr 1; simp only [x]; push_cast; ring
  obtain ⟨z0, tz⟩ := id tτ
  have rσ : σ.rk ≤ n := by have := rk σ mσ; omega
  have nz := fun {s : ℂ} (hs : 1 ≤ s.re) => finitePartLFunction_ne_zero I tz.1 hχ rσ F hs
  obtain ⟨P, Pd, ε, J, dd, lf⟩ := id F
  have nY := fun a b => nv _ (mY σ mσ a b) P Pd ε f J dd lf
  by_cases c1 : 1 ≤ x σ
  · exact nz (by simpa using c1) e'
  by_cases c2 : 1 / 2 ≤ x σ
  · refine nY (by linarith) (by linarith) ?_
    rw [abs_of_nonneg (by linarith)]
    convert e' using 2
    push_cast; ring
  have mir := hK σ mσ (by linarith) l χ τ f hl' hχ tτ F e'
  by_cases c3 : 0 < x σ
  · refine nY c3 (by linarith) ?_
    rw [abs_of_nonpos (by linarith)]
    convert mir using 2
    push_cast; ring
  · exact nz (s := 1 - (x σ : ℂ)) (by simp; linarith) (by simpa using mir)
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.ParameterPairCount
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl ExponentSumReal
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
variable {k : Fld} [NumberField k]
theorem exists_finitePartLFunction_of_rank_ne (I : In) {N m : ℕ} {τ : Cusp k (Fin N)} {σ : Cusp k (Fin m)} (hn : 0 < N) (hm : 0 < m) (u : τ.Unitary)
    (v : σ.Unitary) (ne : N ≠ m) : ∃ f, IsFinitePartLFunction τ σ f := by
  obtain ⟨P, Pd, ε, J⟩ := Ar.exists_jpss_factors I τ σ hn hm
  obtain ⟨f, d, -, l, -⟩ := TensorLocalData.pair_euler_product_hasProd I hn hm u v (fun t ⟨h, _⟩ => ne h) J
  exact ⟨f, P, Pd, ε, J, d, l⟩
theorem cnt (σ : CF k) (w : CP k) : ((U σ).f.parC w).count (0, (-(1 / 2 + yy σ : ℝ) : ℂ)) = (σ.f.parC w).count (0, -1 / 2) := by
  have h : σ.f.parC w = ((uu σ).parC w).map fun x : ℤ × ℂ => (x.1, x.2 + (yy σ : ℂ)) := by
    rw [f_eq σ]
    exact CMBaseChange.ArchimedeanSeparation.complexParameter_twAbs₂ LocalHarmonicAnalysis.locAll.2.1 _ _ _
  have e : ((0 : ℤ), (-1 / 2 : ℂ)) = (fun x : ℤ × ℂ => (x.1, x.2 + (yy σ : ℂ))) (0, (-(1 / 2 + yy σ : ℝ) : ℂ)) := by
    simp only [Prod.mk.injEq, true_and]
    push_cast; ring
  rw [h, e]
  refine (Multiset.count_map_eq_count' _ _ (fun a b h => ?_) _).symm
  simp only [Prod.mk.injEq, add_left_inj] at h
  exact Prod.ext h.1 h.2
theorem sum_count_complexParameter_isobaric (B : Isob k) (c : ℤ × ℂ) : ∑ w, (TotallyRealFunctoriality.coI B w).count c = (B.map fun σ => ∑ w, (σ.f.parC w).count c).sum := by
  induction B using Multiset.induction_on with
  | empty => simp [TotallyRealFunctoriality.coI]
  | cons a B ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ← ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [TotallyRealFunctoriality.coI]
theorem cast_sum {α : Type} (B : Multiset α) (g : α → ℕ) : (B.map fun a => (g a : ℕ∞)).sum = ((B.map g).sum : ℕ) := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons a B ih => rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih, Nat.cast_add]
end CyclicBaseChange.ParameterPairCount
end
end
