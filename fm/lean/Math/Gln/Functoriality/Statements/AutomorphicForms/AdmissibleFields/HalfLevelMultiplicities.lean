import Gln.Functoriality.Statements.Statements.AdmissibleFields.TemperedInfinitePlace
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.PrescribedComplexComponent
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.FinitePlaceExponent
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
section
open NumberField IsDedekindDomain Filter Topology Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleField.HalfLevelMultiplicities
open CyclicBaseChange CyclicBaseChange.ParameterPairCount
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl CyclicBaseChange.ExponentSumReal ArchimedeanWhittakerTheory.TemperednessPoleOrders
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
open BaseChangeAndInduction.Ar (wOf negateWeights₃)
def HalfLevelMultiplicityWithoutBound : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (π ρ : CF k) (B : Isob k), π.f.Unitary → ρ.f.Unitary → IsWeakTensorProduct₂ {π} {ρ} B →
  (∀ v, Split v ∨ SphI {π, ρ} v) → (∀ w, (∀ x ∈ π.f.parC w, |x.2.re| ≤ 1 / 4) ∧ ∀ y ∈ ρ.f.parC w, |y.2.re| ≤ 1 / 4) →
  (∀ σ ∈ B, |yy σ| ≤ 1 / 4) →
  ∑ w, projectionDatum (π.f.parC w) (ρ.f.parC w) (0, -1 / 2) ≤ ∑ w, (TotallyRealFunctoriality.coI B w).count (0, -1 / 2)
theorem infiniteMultiplicityUnbounded_of_nonvanishingEvenCM (C : AutomorphicTensorProduct.Core) (z : CyclicBaseChange.ZeroOrderAtHalf) (m : CyclicBaseChange.ZeroMirrorImageOrder) (nv : CyclicBaseChange.NonvanishingEvenCM) : HalfLevelMultiplicityWithoutBound := by
  intro k _ _ Bk π ρ B uπ uρ W sp bd bB
  have I := C.gl
  obtain ⟨rB, sB⟩ := pair_B C Bk uπ uρ W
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
  let Y : Multiset (CF k × ℝ) := B.map fun σ => (U σ, |yy σ|)
  have mY : ∀ σ ∈ B, (U σ, |yy σ|) ∈ Y := fun σ mσ => Multiset.mem_map_of_mem (fun σ => (U σ, |yy σ|)) mσ
  have cY : ∀ p ∈ Y, p.1.f.Unitary ∧ 0 ≤ p.2 ∧ p.2 < 1 / 2 ∧ ∀ v ∉ T.S, (p.1.f.loc v).Sph := fun p mp => by
    obtain ⟨σ, mσ, rfl⟩ := Multiset.mem_map.1 mp
    exact ⟨unitaryNormalisation_unitary σ, abs_nonneg _, by have := bB σ mσ; show |yy σ| < 1 / 2; linarith, fun v o => CMBaseChange.sph_U (oB v o σ mσ)⟩
  have rY : 2 * (Y.map fun p => p.1.rk).sum ≤ n := by
    have e : (Y.map fun p => p.1.rk) = B.map CF.rk := by
      simp only [Y, Multiset.map_map]; rfl
    rw [e]
    show 2 * rank B ≤ n
    omega
  obtain ⟨κ0, nv⟩ := nv k Bk.1 n T Y n2 n3 n4 cY rY
  obtain ⟨K, hK⟩ := bound B (fun σ K => yy σ < 0 → ∀ (l : ArithProgressionWeights k) χ τ f, (∀ φ, l.c φ = 0 ∧ K ≤ l.st φ) → Fin0 χ → Tw T l τ →
      IsFinitePartLFunction τ ((U σ).f.tw χ) f → f (1 - ((1 / 2 + yy σ : ℝ) : ℂ)) ≠ 0 →
      analyticOrderAt f ((1 / 2 + yy σ : ℝ) : ℂ) = (∑ w, ((U σ).f.parC w).count (0, (-(1 / 2 + yy σ : ℝ) : ℂ)) : ℕ))
    (fun σ K K' le H a l χ τ f hl => H a l χ τ f fun φ => ⟨(hl φ).1, le.trans (hl φ).2⟩)
    fun σ mσ => by
      by_cases a : yy σ < 0
      · have b := (abs_le.1 (bB σ mσ)).1
        obtain ⟨K, hK⟩ := m k Bk n T (U σ) (1 / 2 + yy σ) n4 (unitaryNormalisation_unitary σ) (by have := rk σ mσ; show σ.rk ≤ n; omega)
          (fun v o => CMBaseChange.sph_U (oB v o σ mσ)) (by linarith) (by linarith)
        exact ⟨K, fun _ => hK⟩
      · exact ⟨0, fun b => (a b).elim⟩
  let l : ArithProgressionWeights k := ⟨fun _ => 0, fun _ => max (max κ0 K) 1, fun _ => by simp, fun _ => rfl⟩
  obtain ⟨χ, τ, hχ, tτ, nv⟩ := nv l fun φ => (le_max_left _ _).trans (le_max_left _ _)
  have hl : ∀ φ, l.c φ = 0 ∧ 1 ≤ l.st φ := fun φ => ⟨rfl, le_max_right _ _⟩
  have hl' : ∀ φ, l.c φ = 0 ∧ K ≤ l.st φ := fun φ => ⟨rfl, (le_max_right _ _).trans (le_max_left _ _)⟩
  obtain ⟨z0, tz⟩ := id tτ
  have ex : ∀ σ : CF k, ∃ f, σ ∈ B → IsFinitePartLFunction τ ((uu σ).tw χ) f := fun σ => by
    by_cases mσ : σ ∈ B
    · obtain ⟨f, hf⟩ := exists_finitePartLFunction_of_rank_ne I (τ := τ) (σ := (uu σ).tw χ) (Nat.succ_pos _) σ.2 tz.1
        (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ (Ar.unitary_hecke_of_finite_order hχ) (unitaryNormalisation_unitary σ)) (by have := rk σ mσ; show 2 * n + 1 ≠ σ.rk; omega)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => (mσ h).elim⟩
  choose f hf using ex
  have Z := z k Bk n T π ρ B n4 uπ uρ W (by omega) (fun v o => ⟨out v o, oB v o⟩) bd l χ τ f hl hχ tτ hf
  have key : ∀ σ ∈ B, analyticOrderAt (f σ) (1 / 2 + yy σ) ≤ ((∑ w, (σ.f.parC w).count (0, -1 / 2) : ℕ) : ℕ∞) := fun σ mσ => by
    obtain ⟨P, Pd, ε, J, dd, lf⟩ := id (hf σ mσ)
    have n0 : f σ (1 / 2 + ((|yy σ| : ℝ) : ℂ)) ≠ 0 := nv _ (mY σ mσ) P Pd ε (f σ) J dd lf
    by_cases a : yy σ < 0
    · rw [abs_of_neg a] at n0
      have e : (1 / 2 + (yy σ : ℂ)) = ((1 / 2 + yy σ : ℝ) : ℂ) := by push_cast; ring
      rw [e, hK σ mσ a l χ τ (f σ) hl' hχ tτ (hf σ mσ) ?_]
      · simp only [cnt]; exact le_rfl
      · convert n0 using 2
        push_cast; ring
    · rw [abs_of_nonneg (not_lt.1 a)] at n0
      rw [((dd.analyticAt _).analyticOrderAt_eq_zero).2 n0]
      exact zero_le
  have := Z.trans ((Multiset.sum_map_le_sum_map _ _ key).trans_eq (cast_sum B _))
  rw [sum_count_complexParameter_isobaric]
  exact_mod_cast this
theorem liftSumW {k k₁ : Fld} [NumberField k] [IsCMField k] [NumberField k₁] [IsCMField k₁] (C : AutomorphicTensorProduct.Core) (d : HalfLevelMultiplicityWithoutBound) (Bk₁ : Base k₁) (h : k ≤ k₁)
    (ar : ∀ (A : Isob k) (A' : Isob k₁), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → ∀ φ : k₁ →+* ℂ, pE A' φ = pE A (φ.comp (incl h)))
    (hb : ∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∃ A' : Isob k₁, AutomorphicTensorProduct.Unit A' ∧ WBC h A A')
    (ls : ∀ (A : Isob k) (A' : Isob k₁), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → ∀ w, SphI A (und h w) → SphI A' w)
    {π ρ : CF k} {B : Isob k} (uπ : π.f.Unitary) (uρ : ρ.f.Unitary) (W : IsWeakTensorProduct₂ {π} {ρ} B)
    (sp : ∀ w : AutomorphicTensorProduct.Pl k₁, Split w ∨ SphI {π, ρ} (und h w))
    (bd : ∀ w, (∀ x ∈ π.f.parC w, |x.2.re| ≤ 1 / 4) ∧ ∀ y ∈ ρ.f.parC w, |y.2.re| ≤ 1 / 4)
    (bB : ∀ σ ∈ B, |yy σ| ≤ 1 / 4) :
    ∑ w : CP k₁, projectionDatum (π.f.parameterAtEmbedding (w.1.embedding.comp (incl h))) (ρ.f.parameterAtEmbedding (w.1.embedding.comp (incl h))) (0, -1 / 2) ≤
      ∑ w : CP k₁, (pE B (w.1.embedding.comp (incl h))).count (0, -1 / 2) := by
  have I := C.gl
  have tg : HasTensorProductsForInvolution (cv : AutomorphicTensorProduct.Pl k₁ → AutomorphicTensorProduct.Pl k₁) := ⟨conjPlace_conjPlace₂, fun X Z uX uZ => finalT1 C k₁ X Z Bk₁ uX uZ⟩
  have uπ1 := unit_one.2 uπ
  have uρ1 := unit_one.2 uρ
  obtain ⟨A₁, u₁, w₁⟩ := hb {π} uπ1
  obtain ⟨A₂, u₂, w₂⟩ := hb {ρ} uρ1
  have uU : ∀ τ : CF k, AutomorphicTensorProduct.Unit ({U τ} : Isob k) := fun τ => unit_one.2 (unitaryNormalisation_unitary τ)
  choose L uL wL using fun τ : CF k => hb {U τ} (uU τ)
  let B₁ : Isob k₁ := B.bind fun τ => twA (yy τ) (L τ)
  have wB : WBC h B B₁ := by
    have H : ∀ τ ∈ B.toFinset, ∀ᶠ v in cofinite, satI (twA (yy τ) (L τ)) v = (satI {τ} (und h v)).map (· ^ fd h v) := fun τ _ => by
      have := isobaricSatake_absTwist_of_isWeakBaseChange I h (U τ) (yy τ) (wL τ)
      rwa [absTwist_unitaryPart] at this
    filter_upwards [(Filter.eventually_all_finset _).2 H] with v hv
    rw [isobaricSatake_bind, satI, Multiset.map_bind]
    refine Multiset.bind_congr fun τ m => ?_
    have := hv τ (Multiset.mem_toFinset.2 m)
    simpa [satI] using this
  have ex : ∀ a b : CF k₁, ∃ Q : Isob k₁, a.f.Unitary → b.f.Unitary → IsWeakTensorProduct₂ {a} {b} Q := fun a b => by
    by_cases ua : a.f.Unitary
    · by_cases ub : b.f.Unitary
      · obtain ⟨Q, hQ⟩ := tg.2 {a} {b} (unit_one.2 ua) (unit_one.2 ub)
        exact ⟨Q, fun _ _ => TwistShiftChains.weakTensor_of_isSatakeTensor I tg hQ⟩
      · exact ⟨0, fun _ x => (ub x).elim⟩
    · exact ⟨0, fun x => (ua x).elim⟩
  choose Q hQ using ex
  have eq : (A₁.bind fun a => A₂.bind (Q a)) = B₁ :=
    lift_sat I h Q W w₁ w₂ wB fun a ma b mb => hQ a b (u₁ a ma) (u₂ b mb)
  have cA : ∀ (A : Isob k) (A' : Isob k₁), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → ∀ w : CP k₁,
      TotallyRealFunctoriality.coI A' w = pE A (w.1.embedding.comp (incl h)) := fun A A' a b c w => by
    rw [← ar A A' a b c]
    exact (ArchimedeanWhittakerTheory.TemperednessPoleOrders.embeddingParameter_eq_bind_complexParameter A' w).symm
  have one : ∀ (x : CF k) (φ : k →+* ℂ), pE {x} φ = x.f.parameterAtEmbedding φ := fun x φ => by simp [pE]
  have e1 : ∀ w, TotallyRealFunctoriality.coI A₁ w = π.f.parameterAtEmbedding (w.1.embedding.comp (incl h)) := fun w => by
    rw [cA _ _ uπ1 u₁ w₁, one]
  have e2 : ∀ w, TotallyRealFunctoriality.coI A₂ w = ρ.f.parameterAtEmbedding (w.1.embedding.comp (incl h)) := fun w => by
    rw [cA _ _ uρ1 u₂ w₂, one]
  have eL : ∀ τ w, TotallyRealFunctoriality.coI (L τ) w = (uu τ).parameterAtEmbedding (w.1.embedding.comp (incl h)) := fun τ w => by
    rw [cA _ _ (uU τ) (uL τ) (wL τ), one]; rfl
  have eB : ∀ w, TotallyRealFunctoriality.coI B₁ w = pE B (w.1.embedding.comp (incl h)) := fun w => by
    simp only [B₁, complexParam_bind, complexParam_normTwist, pE]
    refine Multiset.bind_congr fun τ _ => ?_
    rw [eL, ← embeddingParam_twist_abs]
    congr 2
    exact (f_eq τ).symm
  have mem : ∀ {A : Isob k₁} {a : CF k₁} {w : CP k₁} {x : ℤ × ℂ}, a ∈ A → x ∈ a.f.parC w → x ∈ TotallyRealFunctoriality.coI A w := fun ma mx =>
    Multiset.mem_bind.2 ⟨_, ma, mx⟩
  have S := pairs A₁ A₂ Q (0, -1 / 2) fun a ma b mb => by
    refine d k₁ Bk₁ a b (Q a b) (u₁ a ma) (u₂ b mb) (hQ a b (u₁ a ma) (u₂ b mb)) (fun v => ?_) (fun w => ⟨fun x mx => ?_, fun x mx => ?_⟩) ?_
    · rcases sp v with s | s
      · exact .inl s
      · exact .inr (sph_pair.2 ⟨isobaric_spherical_singleton_iff.2 (ls _ _ uπ1 u₁ w₁ v (sph_pair.1 s).1 a ma), isobaric_spherical_singleton_iff.2 (ls _ _ uρ1 u₂ w₂ v (sph_pair.1 s).2 b mb)⟩)
    · have m := mem ma mx
      rw [e1] at m
      obtain ⟨y, my, e⟩ := exists_complexParam_of_mem_embeddingParam m
      rw [← e]; exact (bd _).1 y my
    · have m := mem mb mx
      rw [e2] at m
      obtain ⟨y, my, e⟩ := exists_complexParam_of_mem_embeddingParam m
      rw [← e]; exact (bd _).2 y my
    · intro σ mσ
      have m0 : σ ∈ B₁ := eq ▸ Multiset.mem_bind.2 ⟨a, ma, Multiset.mem_bind.2 ⟨b, mb, mσ⟩⟩
      obtain ⟨τ, mτ, m1⟩ := Multiset.mem_bind.1 m0
      obtain ⟨ξ, mξ, rfl⟩ := Multiset.mem_map.1 m1
      have ey : yy (twF (yy τ) ξ) = yy τ := Pn.exponent_twist_of_unitary _ _ (uL τ ξ mξ)
      rw [ey]; exact bB τ mτ
  rw [eq] at S
  simp only [e1, e2, eB] at S
  exact S
end AdmissibleField.HalfLevelMultiplicities
end
end
section
open NumberField IsDedekindDomain Filter Topology Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleField.HalfLevelMultiplicities
open CyclicBaseChange CyclicBaseChange.ParameterPairCount
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl CyclicBaseChange.ExponentSumReal ArchimedeanWhittakerTheory.TemperednessPoleOrders
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
open BaseChangeAndInduction.Ar (wOf negateWeights₃)
theorem abs_exponent_twist_le_quarter {k : Fld} [NumberField k] [IsCMField k] {χ : Hecke k} (u : UH χ) (σ τ : CF k) (e : τ = cf (σ.f.tw χ) σ.2)
    (b : |yy σ| ≤ 1 / 4) : |yy τ| ≤ 1 / 4 := by
  obtain ⟨ξ, eξ⟩ : ∃ ξ : CF k, ξ = cf ((uu σ).tw χ) σ.2 := ⟨_, rfl⟩
  have uξ : ξ.f.Unitary := by
    rw [eξ]; exact BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ u (unitaryNormalisation_unitary σ)
  have e' : τ = twF (yy σ) ξ := by rw [e, eξ]; exact heckeTwist_eq_normTwist_unitaryPart σ χ
  subst e'
  rw [Pn.exponent_twist_of_unitary (yy σ) ξ uξ]; exact b
theorem archimedean_dominance_of_multiplicity (C : AutomorphicTensorProduct.Core) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (d : HalfLevelMultiplicityWithoutBound) : AdmissibleField.In.ArchimedeanDominanceWithoutBound := by
  intro k _ _ Bk π ρ B w c uπ uρ W bd bB hc
  have I := C.gl
  let F : Finset ℝ := Finset.univ.biUnion fun w' => ((TotallyRealFunctoriality.coI B w').map fun a => -a.2.im).toFinset
  obtain ⟨χ, u, hw, hF⟩ := exists_hecke_prescribed_complex_component hd w (-c.1) (-c.2.im) F
  have co : ∀ w', ∃ (l : ℤ) (t : ℝ), ∀ y : ℂˣ, (χ.co w' y : ℂ) = chC l (t * Complex.I) y := fun w' => by
    by_cases e : w' = w
    · subst e; exact ⟨_, _, hw⟩
    · obtain ⟨t, -, h⟩ := hF w' e; exact ⟨0, t, h⟩
  have re : ∀ {n : ℕ} (f : Cusp k (Fin n)) (w' : CP k) {x : ℤ × ℂ}, x ∈ (f.tw χ).parC w' → ∃ y ∈ f.parC w', y.2.re = x.2.re := fun f w' x m => by
    obtain ⟨l, t, h⟩ := co w'
    rw [complexParameter_twist f χ w' _ _ h] at m
    obtain ⟨a, ma, rfl⟩ := Multiset.mem_map.1 m
    exact ⟨a, ma, by simp⟩
  let π' : CF k := cf (π.f.tw χ) π.2
  have uπ' : π'.f.Unitary := BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ u uπ
  have W' : IsWeakTensorProduct₂ {π'} {ρ} (twI χ B) := weakTensor_heckeTwist I χ W
  have bd' : ∀ w', (∀ x ∈ π'.f.parC w', |x.2.re| ≤ 1 / 4) ∧ ∀ y ∈ ρ.f.parC w', |y.2.re| ≤ 1 / 4 := fun w' => ⟨fun x m => by
    obtain ⟨y, my, e⟩ := re _ w' m
    rw [← e]; exact (bd w').1 y my, (bd w').2⟩
  have bB' : ∀ τ ∈ twI χ B, |yy τ| ≤ 1 / 4 := fun τ mτ => by
    obtain ⟨σ, mσ, e⟩ := Multiset.mem_map.1 mτ
    exact abs_exponent_twist_le_quarter u σ τ e.symm (bB σ mσ)
  have fn : {v | ¬ SphI {π', ρ} v}.Finite := sph_ev I {π', ρ}
  have gk : GalOver k k := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  obtain ⟨k₁, _, _, s, σ, ξ, D, ok, -, hB, -⟩ := fl.quad k k fn.toFinset ∅ Bk.1 inferInstance gk
  have T0 : Tower ∅ k k₁ := Tower.step k k k₁ 2 s σ ξ D (Tower.refl k) Nat.prime_two ok.1 fun v =>
    (ok.2 v).elim Or.inl fun u => Or.inr (Or.inr ⟨u, Set.disjoint_empty _⟩)
  have B₁ : Base k₁ := (fl.tower _ k k₁ T0).2.2.2.2 Bk
  have L := liftSumW C d B₁ D.le (fun A A' uA uA' wA φ => I.arch.2 k k₁ 2 s σ ξ D Nat.prime_two ‹_› A A' uA uA' wA φ)
    (fun A uA => by
      obtain ⟨A', u', w', -⟩ := I.bc k k₁ 2 s σ ξ D Nat.prime_two Bk.1 ok.1 A uA
      exact ⟨A', u', w'⟩)
    (fun A A' uA uA' wA v a => ((((I.locS k k₁ 2 s σ ξ D Nat.prime_two Bk.1 ok.1 A A' uA uA').2 wA).2 v).1 a).1)
    uπ' uρ W' (fun v => by
      by_cases m : SphI {π', ρ} (und D.le v)
      · exact .inr m
      · exact .inl ((hB _ (fn.mem_toFinset.2 m)).2 v rfl)) bd' bB'
  simp only [prs_parE_eq_prs_parC, count_embeddingParam_eq_count_complexParam] at L
  have h0 : ∀ b, b ≠ w → (TotallyRealFunctoriality.coI (twI χ B) b).count (0, -1 / 2) = 0 := fun b nb => by
    obtain ⟨t, tF, ht⟩ := hF b nb
    rw [complexParam_heckeTwist χ B b _ _ ht, Multiset.count_eq_zero]
    intro m
    obtain ⟨a, ma, e⟩ := Multiset.mem_map.1 m
    have e2 := congrArg (fun x : ℤ × ℂ => x.2.im) e
    simp at e2
    refine tF (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, Multiset.mem_toFinset.2 (Multiset.mem_map.2 ⟨a, ma, ?_⟩)⟩)
    linarith
  have e0 := fiber (fun a : CP k₁ => wOf (a.1.embedding.comp (incl D.le))) (fun w' => projectionDatum (π'.f.parC w') (ρ.f.parC w') (0, -1 / 2))
    (fun w' => (TotallyRealFunctoriality.coI (twI χ B) w').count (0, -1 / 2)) w (ex_over D.le w) h0 L
  let g : ℤ × ℂ → ℤ × ℂ := fun a => (a.1 + -c.1, a.2 + ((-c.2.im : ℝ) : ℂ) * Complex.I)
  have gi : Function.Injective g := fun a b e => by
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    exact Prod.ext (by simpa [g] using e1) (by simpa [g] using e2)
  have gc : g c = (0, -1 / 2) := by
    refine Prod.ext (by simp [g]) (Complex.ext ?_ ?_)
    · simp [g, hc]
    · simp [g]
  have e1 : projectionDatum (π'.f.parC w) (ρ.f.parC w) (0, -1 / 2) = projectionDatum (π.f.parC w) (ρ.f.parC w) c := by
    show projectionDatum ((π.f.tw χ).parC w) _ _ = _
    rw [complexParameter_twist π.f χ w _ _ hw, ← gc]
    have := prs_map_of_injective (X := π.f.parC w) (Y := ρ.f.parC w) g id g (fun x y => Prod.ext (by simp [g]; ring) (by simp [g]; ring)) gi c
    rwa [Multiset.map_id] at this
  have e2 : (TotallyRealFunctoriality.coI (twI χ B) w).count (0, -1 / 2) = (TotallyRealFunctoriality.coI B w).count c := by
    rw [complexParam_heckeTwist χ B w _ _ hw, ← gc]
    exact Multiset.count_map_eq_count' _ _ gi _
  rw [← e1, ← e2]
  exact e0
end AdmissibleField.HalfLevelMultiplicities
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleField.HalfLevelMultiplicities
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CyclicBaseChange
open AdmissibleField.In (atEm)
theorem eulEval (s : Multiset ℂ) (x : ℂ) : (eulerPolynomial₂ s).eval x = (s.map fun a => 1 - a * x).prod := by
  simp [eulerPolynomial₂, Polynomial.eval_multiset_prod, Multiset.map_map]
theorem bdDown {k L : Fld} [NumberField k] [NumberField L] (h : k ≤ L) {σ : CF L} {A : Isob k} {δ : ℝ}
    (W : IsWeakAutomorphicInduction h {σ} A) (b : ExponentBoundAE {σ} δ) {τ : CF k} (m : τ ∈ A) : ExponentBoundAE {τ} δ := by
  have fin : {w | ¬ Bd {σ} w δ}.Finite := b
  have o : ∀ᶠ v in cofinite, v ∉ und h '' {w | ¬ Bd {σ} w δ} := (fin.image _).eventually_cofinite_notMem
  filter_upwards [W, o] with v e o α mα
  have q1 := BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ v
  have q0 : 0 < SymplecticTransfer.qv v := by linarith
  by_cases α0 : α = 0
  · rw [α0, norm_zero]; exact (Real.rpow_pos_of_pos q0 _).le
  have mA : α ∈ satI A v := Multiset.mem_bind.2 ⟨τ, m, by simpa [satI] using mα⟩
  have z : (eulerPolynomial₂ (satI A v)).eval α⁻¹ = 0 := by
    rw [eulEval]
    refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨α, mA, ?_⟩)
    rw [mul_inv_cancel₀ α0, sub_self]
  rw [e] at z
  obtain ⟨w, ew, zw⟩ : ∃ w, und h w = v ∧ (Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (satI {σ} w))).eval α⁻¹ = 0 := by
    by_contra c
    push Not at c
    exact finprod_mem_induction (fun P : Polynomial ℂ => P.eval α⁻¹ ≠ 0) (by simp)
      (fun x y a b => by simpa using ⟨a, b⟩) (fun w hw => c w hw) z
  rw [Polynomial.expand_eval, eulEval] at zw
  obtain ⟨y, my, ey⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 zw)
  have bw : Bd {σ} w δ := by
    by_contra c
    exact o ⟨w, c, ew⟩
  have le := bw y my
  subst ew
  have f0 : fd h w ≠ 0 := fun f => by
    have := BaseChangeAndInduction.qv_eq_qv_placeUnder_pow_residueDegree h w
    rw [f, pow_zero] at this
    have g := BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ w
    linarith
  have ya : y = α ^ fd h w := by
    have e1 : y * (α⁻¹) ^ fd h w = 1 := by linear_combination -ey
    calc y = y * ((α⁻¹) ^ fd h w * α ^ fd h w) := by rw [← mul_pow, inv_mul_cancel₀ α0, one_pow, mul_one]
      _ = α ^ fd h w := by rw [← mul_assoc, e1, one_mul]
  rw [ya, norm_pow, BaseChangeAndInduction.qv_eq_qv_placeUnder_pow_residueDegree h w, ← Real.rpow_natCast (SymplecticTransfer.qv (und h w : AutomorphicTensorProduct.Pl k)), ← Real.rpow_mul q0.le, mul_comm,
    Real.rpow_mul q0.le, Real.rpow_natCast] at le
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.rpow_pos_of_pos q0 _).le f0).1 le
theorem atEmMem {k : Fld} [NumberField k] (φ : TotallyRealAndCMFunctoriality.Fam k) (v : CP k) (τ : k →+* ℂ) (e : InfinitePlace.mk τ = v.1) {a : ℤ × ℂ}
    (m : a ∈ φ.co v) : ∃ b ∈ atEm φ τ, b.2 = a.2 := by
  obtain ⟨p, hp⟩ := v
  simp only at e
  subst e
  have hr : ¬ (InfinitePlace.mk τ).IsReal := InfinitePlace.not_isReal_iff_isComplex.2 hp
  unfold atEm
  rw [dif_neg hr]
  split_ifs
  · exact ⟨a, m, rfl⟩
  · exact ⟨(-a.1, a.2), Multiset.mem_map_of_mem _ m, rfl⟩
end AdmissibleField.HalfLevelMultiplicities
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleField.HalfLevelMultiplicities
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CyclicBaseChange
open AdmissibleField.In (atEm isobaricFamily IndInf ResInf)
theorem exEmb {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') (φ : k →+* ℂ) : ∃ φ' : k' →+* ℂ, φ'.comp (incl h) = φ := by
  letI := (incl h).toAlgebra
  haveI : IsScalarTower ℚ k k' := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  haveI : Algebra.IsAlgebraic k k' := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  exact ⟨ComplexEmbedding.lift k' φ, ComplexEmbedding.lift_comp_algebraMap k' φ⟩
theorem exAbove {K L : Fld} [NumberField K] [NumberField L] (h : K ≤ L) (w : CP K) :
    ∃ u : CP L, InfinitePlace.mk (u.1.embedding.comp (incl h)) = w.1 := by
  obtain ⟨φ, hφ⟩ := exEmb h w.1.embedding
  have pl : InfinitePlace.mk (φ.comp (incl h)) = w.1 := by rw [hφ, InfinitePlace.mk_embedding]
  have cx : (InfinitePlace.mk φ).IsComplex := by
    rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
    intro c
    have := w.2
    rw [← pl, ← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff] at this
    exact this (by rw [← BaseChangeAndInduction.Ar.conj_comp, c])
  refine ⟨⟨_, cx⟩, ?_⟩
  show InfinitePlace.mk ((InfinitePlace.mk φ).embedding.comp (incl h)) = w.1
  rcases InfinitePlace.embedding_mk_eq φ with e | e
  · rw [e, pl]
  · rw [e, BaseChangeAndInduction.Ar.conj_comp, InfinitePlace.mk_conjugate_eq, pl]
theorem exBelow {k L : Fld} [NumberField k] [IsCMField k] [NumberField L] (h : k ≤ L) (u : CP L) :
    ∃ (v : CP k) (τ : L →+* ℂ), τ.comp (incl h) = v.1.embedding ∧ InfinitePlace.mk τ = u.1 := by
  refine ⟨BaseChangeAndInduction.Ar.wOf (u.1.embedding.comp (incl h)), ?_⟩
  rcases InfinitePlace.embedding_mk_eq (u.1.embedding.comp (incl h)) with e | e
  · exact ⟨u.1.embedding, e.symm, InfinitePlace.mk_embedding _⟩
  · refine ⟨ComplexEmbedding.conjugate u.1.embedding, ?_, by rw [InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]⟩
    rw [BaseChangeAndInduction.Ar.conj_comp]; exact e.symm
theorem mem1 {k : Fld} [NumberField k] (σ : CF k) (w : CP k) : TotallyRealFunctoriality.coI {σ} w = σ.f.parC w := by simp [TotallyRealFunctoriality.coI]
end AdmissibleField.HalfLevelMultiplicities
namespace AdmissibleField
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CyclicBaseChange AdmissibleField.HalfLevelMultiplicities
open AdmissibleField.In (atEm isobaricFamily)
theorem infiniteDominanceUnbounded_of_archimedeanResults (H : Prerequisites₂) (O : AdmissibleField.In.BaseFieldArchimedeanResults) : AdmissibleField.In.ArchimedeanDominanceWithoutBound :=
  AdmissibleField.HalfLevelMultiplicities.archimedean_dominance_of_multiplicity H.O.core ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds (AdmissibleField.HalfLevelMultiplicities.infiniteMultiplicityUnbounded_of_nonvanishingEvenCM H.O.core O.zero O.mir O.nonvanishingEvenCM₂)
theorem top_statement_of_exact_lifts (H : Prerequisites₂) (O : AdmissibleField.In.BaseFieldArchimedeanResults) (Lf : AdmissibleField.In.Lifts) (Ex : AdmissibleField.In.Exact) : AdmissibleField.In.ComplexExponentBound := by
  intro K _ aK π δ uπ b w a ma
  have aK₀ := aK
  obtain ⟨F, L₀, nF, tF, hFK, hKL, s⟩ := aK₀
  obtain ⟨Q, -⟩ := TotallyRealFunctoriality.v4 F ∅ (.inl tF)
  have T := H.twF
  have tw : SolubleTowers.PrimeCyclicTowerLe (0 + 1 + 1) F Q.k :=
    SolubleTowers.PrimeCyclicTowerLe.step _ F Q.E Q.k 2 _ _ _ Q.C₂ (SolubleTowers.PrimeCyclicTowerLe.step _ F F Q.E 2 _ _ _ Q.C₁ (SolubleTowers.PrimeCyclicTowerLe.refl _ F) Nat.prime_two) Nat.prime_two
  have fK : FiniteDimensional ℚ K := inferInstance
  have fF : FiniteDimensional ℚ F := inferInstance
  have tw2 := (T.1 _ F Q.k tw).2.2.2.2.1 K fK fF
  rw [sup_eq_right.2 hFK] at tw2
  obtain ⟨nL, -⟩ := T.2.2.2.2.2.2 Q.k K
  have ak : SolubleTowers.Adm Q.k := (T.2.2.2.2.2.1 Q.k).1 (.inr inferInstance)
  have aL : SolubleTowers.Adm (Q.k ⊔ K : Fld) := (T.1 _ K _ tw2).2.2.2.2.2 fK aK
  have h₁ : K ≤ (Q.k ⊔ K : Fld) := le_sup_right
  have h₂ : Q.k ≤ (Q.k ⊔ K : Fld) := le_sup_left
  have uπ1 : AutomorphicTensorProduct.Unit ({π} : Isob K) := fun x m => by rw [Multiset.mem_singleton.1 m]; exact uπ
  obtain ⟨A', W, -, uA', -⟩ := (Lf K _ h₁ aK aL).1 {π}
  have uA := uA' uπ1
  obtain ⟨u, hu⟩ := exAbove h₁ w
  have rs := (((Ex.1 K _ h₁ aK aL {π} A' uπ1 uA).2 W).2).2 u
  obtain ⟨c, mc, ec⟩ := atEmMem (isobaricFamily ({π} : Isob K)) w _ hu (a := a) (by show a ∈ TotallyRealFunctoriality.coI {π} w; rwa [mem1])
  rw [← rs] at mc
  obtain ⟨σ, mσ, mc⟩ := Multiset.mem_bind.1 mc
  have bσ := CyclicBaseChange.FiniteExponentBound.bd_up h₁ W b mσ
  have uσ : AutomorphicTensorProduct.Unit ({σ} : Isob _) := fun x m => by rw [Multiset.mem_singleton.1 m]; exact uA σ mσ
  obtain ⟨B, WB, uB⟩ := (Lf Q.k _ h₂ ak aL).2 {σ}
  have uB' := uB uσ
  obtain ⟨v, τ, e1, e2⟩ := exBelow h₂ u
  have ind := (((Ex.1 Q.k _ h₂ ak aL B {σ} uB' uσ).1 WB).2).2 v
  obtain ⟨d, md, ed⟩ := atEmMem (isobaricFamily ({σ} : Isob _)) u τ e2 (a := c) (by show c ∈ TotallyRealFunctoriality.coI {σ} u; rwa [mem1])
  have mB : d ∈ TotallyRealFunctoriality.coI B v := by
    show d ∈ (isobaricFamily B).co v
    rw [ind]
    exact Multiset.mem_sum.2 ⟨τ, by simpa using e1, md⟩
  obtain ⟨ξ, mξ, md⟩ := Multiset.mem_bind.1 mB
  have := O.topI Q.k Q.base ξ δ (uB' ξ mξ) (bdDown h₂ WB bσ mξ) v d md
  rwa [ed, ec] at this
end AdmissibleField
end
end
