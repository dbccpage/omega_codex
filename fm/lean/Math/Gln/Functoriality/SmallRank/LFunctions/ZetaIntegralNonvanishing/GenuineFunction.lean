import Gln.Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.FinitenessAndLevel
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.FinitenessAndBounds
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics AdelicThetaCover E4
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
theorem Θ_cont (x : AdelicMetaplecticGroup C M) : Continuous fun y => Θ (x * realCoverEmbedding C M y) := by
  have : (fun y => Θ (x * realCoverEmbedding C M y)) = fun y => (∏ w, θr (C.re w) (x.1.1 w * y w)) *
      (∏ v, θf (C.fin v) (x.1.2 v)) * ΘF x.2 := by
    funext y; simp [Θ, ΘR, realCoverEmbedding_eq]
  rw [this]
  exact ((continuous_finsetProd _ fun w _ => (θr_cont _).comp (continuous_const.mul (continuous_apply w))).mul
    continuous_const).mul continuous_const
theorem θf_open {v : Pl F} {χ : AddChar (Fv F v) Circle} (N : Mp n v χ) : IsOpen (N.compactStabilizer (θf N) : Set N.K') := by
  rw [N.coe_compactStabilizer]
  refine LA.open_of_nhds N _ ?_
  filter_upwards [LA.ev_ω N (LA.oS n v)] with k hk x
  rw [θf, θf, LA.ω_mul, hk]
theorem Θ_lev : Lev C M Θ := by
  refine ⟨fun v => (C.fin v).compactStabilizer (θf _), fun v => (M v).compactStabilizer (θf _), fun v => θf_open _, fun v => θf_open _,
    ?_, fun k k1 k2 k3 => funext fun x => ?_⟩
  · filter_upwards [good_ae (ψ := ψ)] with v g
    refine eq_top_iff.2 fun k _ => funext fun x => ?_
    simp only [rightTranslate_apply₂, θf, LA.ω_mul]
    rw [((M v).good g).2.2.2 k _ LA.oS_val_eq_oneO]
  · have a : ∀ v, θf (C.fin v) (x.1.2 v * k.1.2 v) = θf (C.fin v) (x.1.2 v) := fun v => by
      obtain ⟨j, hj, e⟩ := k2 v
      rw [e]; exact congrFun hj _
    have b : ∀ v, θf (M v) (x.2.1.2 v * k.2.1.2 v) = θf (M v) (x.2.1.2 v) := fun v => by
      obtain ⟨j, hj, e⟩ := k3 v
      rw [e]; exact congrFun hj _
    simp [Θ, ΘR, ΘF, k1, a, b]
theorem conj_sq {e : ℂ} (h : e * e = 1) : starRingEnd ℂ e = e := by
  rcases mul_self_eq_one_iff.1 h with rfl | rfl <;> simp
theorem exists_chi (hP : PeterWeylDensity) : ∃ χ : AdelicMetaplecticGroup C M → ℂ, Gen χ ∧ (∀ x, Continuous fun y => χ (x * realCoverEmbedding C M y)) ∧
    Lev C M χ ∧ FinOn (Set.range fun k : RealCoverCompact C => realCoverEmbedding C M k.1) χ ∧ IsSiegelUnipotentInvariant χ ∧
    (∀ a x, χ (mH C M a * x) = γH C M a * ad (1 / 2) a * χ x) ∧ χ 1 ≠ 0 := by
  let _ : MeasurableSpace (RealCoverCompact C) := borel _
  have : BorelSpace (RealCoverCompact C) := ⟨rfl⟩
  let j : RealCoverCompact C →* AdelicMetaplecticGroup C M := (realCoverEmbedding C M).comp (RealCoverCompact C).subtype
  let T : AdelicMetaplecticGroup C M → ℂ := fun x => starRingEnd ℂ (Θ x)
  have Tc : ∀ x, Continuous fun k => T (x * j k) := fun x =>
    Complex.continuous_conj.comp ((Θ_cont x).comp continuous_subtype_val)
  obtain ⟨α, ac, af, -, a0⟩ := exists_leftFinite_peterWeyl_integral_ne_zero hP (Tc 1) (fun h => by simpa [T] using congrFun h 1)
  refine ⟨fun x => ∫ k, α k * T (x * j k) ∂normalizedHaar _ Set.univ, fun z x hz => ?_, fun x => ?_, ?_,
    finOn_range.2 (avg_fin j Tc ac af), fun u hu x => ?_, fun a x => ?_, a0⟩
  · have e : starRingEnd ℂ (eR z.1 * eF z.2) = eR z.1 * eF z.2 :=
      conj_sq (by rw [mul_mul_mul_comm, eR_mul_self_eq_one, eF_mul_self_eq_one, one_mul])
    simp only [T, mul_assoc z, Θ_gen z _ hz, smul_eq_mul, map_mul _ (eR z.1 * eF z.2), e, mul_left_comm (α _)]
    exact integral_const_mul _ _
  · refine cont_int (f := fun p => α p.2 * T (x * realCoverEmbedding C M p.1 * j p.2)) ((ac.comp continuous_snd).mul ?_)
    refine (Complex.continuous_conj.comp ((Θ_cont x).comp (continuous_fst.mul
      (continuous_subtype_val.comp continuous_snd)))).congr fun p => ?_
    simp [T, j, mul_assoc]
  · obtain ⟨a, b, h1, h2, h3, h4⟩ := Θ_lev (C := C) (M := M)
    refine ⟨a, b, h1, h2, h3, fun k k1 k2 k3 => funext fun x => ?_⟩
    have : ∀ y : RealCoverCompact C, x * k * j y = x * j y * k := fun y => by
      rw [mul_assoc, mul_assoc]; congr 1
      exact Prod.ext (Prod.ext (by simp [j, realCoverEmbedding_eq, k1]) (by simp [j, realCoverEmbedding_eq])) (by simp [j, realCoverEmbedding_eq])
    have e : ∀ y, Θ (y * k) = Θ y := congrFun (h4 k k1 k2 k3)
    simp only [rightTranslate_apply₂, this, T, e]
  · simp only [T, mul_assoc (nH C M u), Θ_n hu]
  · have e : starRingEnd ℂ ((γH C M a)⁻¹ * ad (1 / 2) a) = γH C M a * ad (1 / 2) a := by
      rw [map_mul, ad, Complex.conj_ofReal, Complex.inv_eq_conj (E4.γH_norm a), Complex.conj_conj]
    simp only [T, mul_assoc (mH C M a), Θ_m, map_mul _ (_ * ad _ a), e, mul_left_comm (α _)]
    exact integral_const_mul _ _
theorem jacquetFixedVectors_of_compact_support {H X : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {j : X → H} {α : X → ℂ}
    {φ : H → ℂ} (hφ : Continuous φ) {T : Set H} (hT : IsCompact T) (h : ∀ x, α x ≠ 0 → j x ∈ T) :
    WhittakerL2Bounds.LocallyBoundedOnSupport j α φ := fun K hK => by
  obtain ⟨B, hB⟩ := (hK.mul hT).exists_bound_of_continuousOn hφ.continuousOn
  exact ⟨B, fun g hg x hx => hB _ ⟨g, hg, _, h x hx, rfl⟩⟩
variable {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)}
theorem conv_ρ (hS : InSpecL l) (hρ : l.Cusp ρ) {X : Type} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {j : X → NormOneAdelicGL F S0 n} {α : X → ℂ} {φ} (hj : Measurable j) (hα : Integrable α ν) (hφ : φ ∈ ρ)
    {T} (hT : IsCompact T) (h : ∀ x, α x ≠ 0 → j x ∈ T) : WhittakerL2Bounds.conv ν j α φ ∈ ρ := by
  have := l.m.haar
  have := hS.1
  exact WhittakerL2Bounds.conv_mem l.m.fd hj hα (jacquetFixedVectors_of_compact_support (hρ.1.1 hφ).1 hT h) hρ.1 hφ
theorem exists_xi [NeZero n] (hS : InSpecL l) (hρ : l.Cusp ρ) : ∃ ξ ∈ ρ, ξ 1 ≠ 0 ∧ ∃ m : Pf F S0 → ℕ,
    (∀ᶠ v in cofinite, m v = 0) ∧ ∀ k ∈ KfL S0 (Fin n) m, ∀ a, ex ξ (a * (1, k)) = ex ξ a := by
  obtain ⟨φ0, h0, hne⟩ := (Submodule.ne_bot_iff _).1 hρ.2.1
  obtain ⟨g0, hg⟩ := Function.ne_iff.1 hne
  have hφ := hρ.1.2.1 g0 φ0 h0
  set φ := rt g0 φ0
  have φ1 : φ 1 ≠ 0 := by simpa [φ] using hg
  have φc : Continuous φ := (hρ.1.1 hφ).1
  clear_value φ
  have jc : Continuous fun k : FiniteAdelicGL₅ F S0 n => pj ((1, k) : AdelicGL F S0 (Fin n)) :=
    E2.continuous_normOneProjection₂.comp (Continuous.prodMk_right _)
  obtain ⟨m, hm, hU⟩ := exists_adelicCongruenceGL_subset_of_nhds_one (U := {k | ‖φ (pj (1, k)) - φ 1‖ < ‖φ 1‖ / 2})
    ((isOpen_lt ((φc.comp jc).sub continuous_const).norm continuous_const).mem_nhds (by
      have : pj ((1, 1) : AdelicGL F S0 (Fin n)) = 1 := E2.normOneProjection_one
      simpa [this] using φ1))
  let j : KfL S0 (Fin n) m →* NormOneAdelicGL F S0 n := (E2.pjH.comp (MonoidHom.inr _ _)).comp (Subgroup.subtype _)
  have jc' : Continuous j := jc.comp continuous_subtype_val
  have : WeaklyLocallyCompactSpace (KfL S0 (Fin n) m) := instWeaklyLocallyCompactSpaceOfCompactSpace
  have : LocallyCompactSpace (KfL S0 (Fin n) m) := WeaklyLocallyCompactSpace.locallyCompactSpace
  have : SigmaFinite (normalizedHaar (KfL S0 (Fin n) m) Set.univ) := IsFiniteMeasure.toSigmaFinite _
  have : SFinite (normalizedHaar (KfL S0 (Fin n) m) Set.univ) := instSFiniteOfSigmaFinite
  refine ⟨WhittakerL2Bounds.conv (normalizedHaar _ Set.univ) j (fun _ => 1) φ, conv_ρ hS hρ jc'.measurable (integrable_const _) hφ
    (isCompact_range jc') fun x _ => ⟨x, rfl⟩, fun h => ?_, m, hm, fun k hk a => ?_⟩
  · have := norm_integral_le_of_norm_le_const (μ := normalizedHaar (KfL S0 (Fin n) m) Set.univ)
      (f := fun k => φ (j k) - φ 1) (C := ‖φ 1‖ / 2) (ae_of_all _ fun k => (hU _ k.2).le)
    simp only [WhittakerL2Bounds.conv, one_mul] at h
    rw [integral_sub (int_cont (f := fun k => φ (j k)) (φc.comp jc')) (integrable_const _), h] at this
    have p := norm_pos_iff.2 φ1
    simp at this; linarith
  · rw [ex, E2.normOneProjection_mul]
    exact congrFun (avg_lev j (f := φ) (α := fun _ => 1) (k0 := ⟨k, hk⟩) fun _ => rfl) (pj a)
end SymplecticTransfer.E5
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics AdelicThetaCover E4
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
theorem cong_P {v : Pl F} {m : ℕ} {a : GL (Fin n) (Fv F v)} {b} (h : mS a * nS b ∈ Kvc n v m) :
    a ∈ PrincipalCongruenceSubgroupGL v (Fin n) m := by
  rw [mem_Kvc, siegelLevi_mul_siegelUnipotent_val] at h
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · simpa [Matrix.one_apply] using h (.inl i) (.inl j)
  · simpa [Matrix.one_apply, eq_comm] using h (.inr j) (.inr i)
def Dec (m : Pf F S0 → ℕ) (h : FiniteAdelicSymplecticGroup F S0 n) (a : FiniteAdelicGL₅ F S0 n) : Prop := ∃ b, ∃ j ∈ KfG S0 n m, h = mS a * nS b * j
theorem Dec.uniq {m} {h : FiniteAdelicSymplecticGroup F S0 n} {a a'} (x : Dec m h a) (y : Dec m h a') : a⁻¹ * a' ∈ KfL S0 (Fin n) m := by
  obtain ⟨b, j, hj, e⟩ := x
  obtain ⟨b', j', hj', e'⟩ := y
  have : j * j'⁻¹ = mS (a⁻¹ * a') * nS (symCongruence ((a⁻¹ * a')⁻¹).val (-b) + b') := by
    rw [siegelUnipotent_add₂, ← mul_assoc, ← siegelUnipotent_mul_siegelLevi, siegelUnipotent_neg₂, siegelLevi_mul, siegelLevi_inv]
    have : j = (nS b)⁻¹ * (mS a)⁻¹ * h := by rw [e]; group
    rw [this, e']; group
  intro v
  have := (mul_mem hj (inv_mem hj') : j * j'⁻¹ ∈ KfG S0 n m) v
  rw [‹j * j'⁻¹ = _›, spMap_mul, spMap_siegelLevi, spMap_siegelUnipotent] at this
  exact cong_P this
theorem Dec.P {m} {h : FiniteAdelicSymplecticGroup F S0 n} {a} (x : Dec m h a) (a' b') : Dec m (mS a' * nS b' * h) (a' * a) := by
  obtain ⟨b, j, hj, rfl⟩ := x
  exact ⟨symCongruence (a⁻¹).val b' + b, j, hj, by
    rw [siegelUnipotent_add₂, siegelLevi_mul, mul_assoc (mS a') (mS a), ← mul_assoc (mS a), ← siegelUnipotent_mul_siegelLevi]; simp only [mul_assoc]⟩
theorem Dec.K {m} {h : FiniteAdelicSymplecticGroup F S0 n} {a} (x : Dec m h a) {k} (hk : k ∈ KfG S0 n m) : Dec m (h * k) a := by
  obtain ⟨b, j, hj, rfl⟩ := x
  exact ⟨b, j * k, mul_mem hj hk, mul_assoc _ _ _⟩
theorem dec_P {m} {h : FiniteAdelicSymplecticGroup F S0 n} (a' b') : (∃ a, Dec m (mS a' * nS b' * h) a) ↔ ∃ a, Dec m h a := by
  refine ⟨fun ⟨a, x⟩ => ⟨1 * (a'⁻¹ * a), ?_⟩, fun ⟨a, x⟩ => ⟨_, x.P a' b'⟩⟩
  · have := (x.P a'⁻¹ 0).P 1 (-b')
    rw [siegelUnipotent_neg₂, siegelLevi_inv] at this
    simpa [mul_assoc] using this
theorem abDet_K {m} {k : FiniteAdelicGL₅ F S0 n} (hk : k ∈ KfL S0 (Fin n) m) : abDet ((1, k) : AdelicGL F S0 (Fin n)) = 1 := by
  rw [abDet_eq, finprod_eq_one_of_forall_eq_one fun v => (mem_integralGL_iff_norm_det.1 (principalCongruenceSubgroupGL_le₄ _ (hk v))).2]
  simp
theorem measurable_openCellLeviPart : Measurable (openCellLeviPart : Sp n (RR F S0) → _) := by
  classical
  have := continuousOn_openCellLeviPart.measurable_piecewise (g := openCellLeviPart) (continuousOn_const.congr fun g hg => by
    rw [openCellLeviPart, toGL_not fun h => hg (by simpa [Cell] using h.neg)]) (Cell_open (n := n) (R := RR F S0)).measurableSet
  rwa [Set.piecewise_same] at this
section
variable (m : Pf F S0 → ℕ) (κ : Matrix (Fin n) (Fin n) (RR F S0) → ℂ)
def AdelicLeviPart₂ (x : GA F S0 n) : AdelicGL F S0 (Fin n) := (openCellLeviPart (toR.symm x.1), Classical.epsilon (Dec m x.2))
open Classical in
def F0 (V : AdelicGL F S0 (Fin n) → ℂ) (x : GA F S0 n) : ℂ := if ∃ a, Dec m x.2 a then
  (Cell n (RR F S0)).indicator (fun g => κ (piC g) * V (openCellLeviPart g, Classical.epsilon (Dec m x.2))) (toR.symm x.1) else 0
variable {m κ} {V : AdelicGL F S0 (Fin n) → ℂ}
theorem F0_cont (hκ : Continuous κ) (hs : HasCompactSupport κ) (hV : Continuous V) (h : FiniteAdelicSymplecticGroup F S0 n) :
    Continuous fun g => F0 m κ V (g, h) := by
  unfold F0
  dsimp only
  split_ifs
  · exact (cut_cont hκ hs (hV.comp_continuousOn (continuousOn_openCellLeviPart.prodMk continuousOn_const))).comp toR.symm.continuous
  · exact continuous_const
theorem F0_mul (W : AdelicGL F S0 (Fin n) → ℂ) (x) : F0 m κ (V * W) x = F0 m κ V x * W (AdelicLeviPart₂ m x) := by
  by_cases d : ∃ a, Dec m x.2 a
  · by_cases c : toR.symm x.1 ∈ Cell n (RR F S0)
    · rw [F0, F0, if_pos d, if_pos d, Set.indicator_of_mem c, Set.indicator_of_mem c, Pi.mul_apply, mul_assoc, AdelicLeviPart₂]
    · rw [F0, F0, if_pos d, if_pos d, Set.indicator_of_notMem c, Set.indicator_of_notMem c, zero_mul]
  · rw [F0, F0, if_neg d, if_neg d, zero_mul]
theorem F0_ne {x} (h : F0 m κ V x ≠ 0) : toR.symm x.1 ∈ Cell n (RR F S0) ∧ κ (piC (toR.symm x.1)) ≠ 0 := by
  by_cases d : ∃ a, Dec m x.2 a
  · by_cases c : toR.symm x.1 ∈ Cell n (RR F S0)
    · rw [F0, if_pos d, Set.indicator_of_mem c] at h
      exact ⟨c, left_ne_zero_of_mul h⟩
    · rw [F0, if_pos d, Set.indicator_of_notMem c] at h
      exact absurd rfl h
  · rw [F0, if_neg d] at h
    exact absurd rfl h
theorem cut_cpt {R X : Type} [NormedCommRing R] [CompleteSpace R] [TopologicalSpace X] [CompactSpace X]
    {κ : Matrix (Fin n) (Fin n) R → ℂ} (hs : HasCompactSupport κ) {c : X → Sp n R} (hc : Continuous c) :
    ∃ T, IsCompact T ∧ (∀ k ∈ T, c k ∈ Cell n R) ∧ ∀ k, c k ∈ Cell n R ∧ κ (piC (c k)) ≠ 0 → k ∈ T :=
  ⟨_, ((cut_closed hs).preimage hc).isCompact, fun _ h => h.1, fun _ h => ⟨h.1, subset_tsupport κ h.2⟩⟩
variable (hV : ∀ k ∈ KfL S0 (Fin n) m, ∀ a, V (a * (1, k)) = V a)
include hV
theorem V_dec {h : FiniteAdelicSymplecticGroup F S0 n} {a} (x : Dec m h a) (g) : V (g, Classical.epsilon (Dec m h)) = V (g, a) := by
  simpa using hV _ (x.uniq (Classical.epsilon_spec ⟨a, x⟩)) (g, a)
theorem F0_K (x : GA F S0 n) {k} (hk : k ∈ KfG S0 n m) : F0 m κ V (x * (1, k)) = F0 m κ V x := by
  unfold F0
  by_cases h : ∃ a, Dec m x.2 a
  · obtain ⟨a, ha⟩ := h
    rw [if_pos ⟨a, ha.K hk⟩, if_pos ⟨a, ha⟩]
    simp only [Prod.snd_mul, V_dec hV (ha.K hk), V_dec hV ha, Prod.fst_mul, mul_one]
  · rw [if_neg h, if_neg fun ⟨a, ha⟩ => h ⟨a, by simpa using ha.K (inv_mem hk)⟩]
theorem F0_P (a) {u} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) (x : GA F S0 n) :
    F0 m κ V (mA a * u * x) = F0 m κ (fun y => V (a * y)) x := by
  obtain ⟨b, b', rfl⟩ := exists_adelicSiegelUnipotent_eq hu
  have e1 : toR.symm (mA a * nA b b' * x).1 = mS a.1 * nS b * toR.symm x.1 := by
    rw [Prod.fst_mul, Prod.fst_mul, ← symplecticSemilocalEquiv_siegelLevi a.1 a.2, ← symplecticSemilocalEquiv_siegelUnipotent]; simp
  have e2 : (mA a * nA b b' * x).2 = mS a.2 * nS b' * x.2 := rfl
  unfold F0
  rw [e1, e2]
  by_cases h : ∃ a, Dec m x.2 a
  · rw [if_pos h, if_pos ((dec_P _ _).2 h)]
    by_cases c : toR.symm x.1 ∈ Cell n (RR F S0)
    · rw [Set.indicator_of_mem c, Set.indicator_of_mem ((Cell_P _ _ _).2 c), openCellCoordinate_parabolic_mul, openCellLeviPart_parabolic_mul _ _ c,
        V_dec hV ((Classical.epsilon_spec h).P _ _)]; rfl
    · rw [Set.indicator_of_notMem c, Set.indicator_of_notMem (mt (Cell_P _ _ _).1 c)]
  · rw [if_neg h, if_neg (mt (dec_P _ _).1 h)]
theorem F0_w : F0 m κ V (toR (wSp n _), 1) = κ 0 * V 1 := by
  have d : Dec m (1 : FiniteAdelicSymplecticGroup F S0 n) 1 := ⟨0, 1, one_mem _, by simp⟩
  unfold F0
  rw [if_pos ⟨1, d⟩]
  simp only [ContinuousMulEquiv.symm_apply_apply, Set.indicator_of_mem w_mem, openCellCoordinate_weyl, openCellLeviPart_weyl, V_dec hV d]; rfl
end
theorem weyl_mem_semilocalMaximalCompact : toR (wSp n (RR F S0)) ∈ SemilocalMaximalCompact₂ S0 n := mem_semilocalMaximalCompact_iff.2 ⟨fun w => by
  rw [symplecticSemilocalEquiv_fst, spMap_wSp, mem_Kre, wSp_val]; simp [fromBlocks_transpose, fromBlocks_multiply],
  fun v => by rw [symplecticSemilocalEquiv_snd, spMap_wSp]; exact weylElement_mem_integralSp⟩
end SymplecticTransfer.E5
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics AdelicThetaCover E4
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
theorem cut_cpt' {X : Type} [TopologicalSpace X] [CompactSpace X]
    {κ : Matrix (Fin n) (Fin n) (RR F S0) → ℂ} (hs : HasCompactSupport κ) {c : X → Sp n (RR F S0)} (hc : Continuous c) :
    ∃ T, IsCompact T ∧ (∀ k ∈ T, c k ∈ Cell n _) ∧ ∀ k, c k ∈ Cell n _ ∧ κ (piC (c k)) ≠ 0 → k ∈ T :=
  cut_cpt (R := RR F S0) (κ := κ) (c := c) hs hc
variable {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)}
theorem ad_cont (r : ℝ) : Continuous (ad r : AdelicGL F S0 (Fin n) → ℂ) :=
  Complex.continuous_ofReal.comp (abDet_cont.rpow_const fun a => Or.inl (abDet_pos a).ne')
theorem exists_F [NeZero n] (hP : PeterWeylDensity) (hS : InSpecL l) (hρ : l.Cusp ρ) : ∃ G : GA F S0 n → ℂ,
    (∀ h, Continuous fun g => G (g, h)) ∧ FinOn (Set.range fun k : SemilocalMaximalCompact₂ S0 n => ((k.1, 1) : GA F S0 n)) G ∧
    (∃ (m0 : ℕ) (m : Pf F S0 → ℕ), (∀ᶠ v in cofinite, m v = 0) ∧ ∀ (j : GS F S0 n) j',
      (∀ v, j v ∈ Kvc n v.1 m0) → j' ∈ KfG S0 n m → rt ((1, j), j') G = G) ∧
    (∀ x, ∃ φ ∈ ρ, ∀ a, ∀ u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), G (mA a * u * x) = ad (n / 2) a * ex φ a) ∧ G 1 ≠ 0 := by
  obtain ⟨ξ, hξ, ξ1, m, hm, hK⟩ := exists_xi hS hρ
  obtain ⟨κ0, k1, -, ks, -⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (0 : Matrix (Fin n) (Fin n) (RR F S0)))) isClosed_empty (by simp)
  let κ : Matrix (Fin n) (Fin n) (RR F S0) → ℂ := fun b => κ0 b
  have κc : Continuous κ := Complex.continuous_ofReal.comp κ0.continuous
  have κs : HasCompactSupport κ := ks.comp_left (g := Complex.ofReal) rfl
  have κ1 : κ 0 = 1 := by simp [κ, k1 (Set.mem_singleton _)]
  have ξc : Continuous ξ := (hρ.1.1 hξ).1
  let V : AdelicGL F S0 (Fin n) → ℂ := ad (n / 2) * ex ξ
  have Vc : Continuous V := (ad_cont _).mul (E2.ex_cont ξc)
  have hV : ∀ k ∈ KfL S0 (Fin n) m, ∀ a, V (a * (1, k)) = V a := fun k hk a => by
    simp only [V, Pi.mul_apply, hK k hk, ad, abDet_mul, abDet_K hk, mul_one]
  let j : SemilocalMaximalCompact₂ S0 n →* GA F S0 n := (MonoidHom.inl _ _).comp (SemilocalMaximalCompact₂ S0 n).subtype
  have Tc : ∀ {V}, Continuous V → ∀ x : GA F S0 n, Continuous fun k => F0 m κ V (x * j k) := fun hV x => by
    simpa [j, Function.comp_def, Prod.mul_def] using (F0_cont (m := m) κc κs hV x.2).comp
      ((continuous_const (y := x.1)).mul (continuous_subtype_val (p := (· ∈ SemilocalMaximalCompact₂ S0 n))))
  obtain ⟨α, ac, af, ⟨U, hU, hα⟩, a0⟩ := exists_leftFinite_peterWeyl_integral_ne_zero hP (Tc Vc 1) (fun h => by
    have := congrFun h ⟨_, weyl_mem_semilocalMaximalCompact⟩
    simp only [one_mul, Pi.zero_apply] at this
    have e := F0_w (κ := κ) hV
    rw [show F0 m κ V (toR (wSp n _), 1) = 0 from this, κ1] at e
    simp [V, ex, E2.normOneProjection_one] at e
    exact ξ1 e.symm)
  refine ⟨fun x => ∫ k, α k * F0 m κ V (x * j k) ∂normalizedHaar _ Set.univ, fun h => ?_,
    finOn_range.2 (avg_fin j (Tc Vc) ac af), ?_, fun x => ?_, a0⟩
  · refine cont_int (f := fun p : SAdicSymplecticGroup F S0 n × SemilocalMaximalCompact₂ S0 n => α p.2 * F0 m κ V ((p.1, h) * j p.2))
      ((ac.comp continuous_snd).mul ?_)
    simpa [j, Function.comp_def, Prod.mul_def] using (F0_cont (m := m) κc κs Vc h).comp
      (continuous_fst.mul ((continuous_subtype_val (p := (· ∈ SemilocalMaximalCompact₂ S0 n))).comp continuous_snd))
  · obtain ⟨m0, h0⟩ := exists_level_of_mem_nhds_KR U hU
    refine ⟨m0, m, hm, fun i i' hi hi' => ?_⟩
    let k0 : SemilocalMaximalCompact₂ S0 n := ⟨(1, i), mem_semilocalMaximalCompact_iff.2 ⟨fun _ => one_mem _, fun v => Kvc_le _ (hi v)⟩⟩
    have e := avg_lev j (f := F0 m κ V) (k0 := k0) (hα _ fun r => h0 _ (by simp [k0]) fun v => by
      simpa [k0] using pow_mem (hi v) r)
    have : (((1, i), i') : GA F S0 n) = j k0 * (1, i') := by simp [j, k0]
    rw [this, rightTranslate_mul₂]
    conv_rhs => rw [← e]
    congr 1
    funext x
    have : ∀ k, x * (1, i') * j k = x * j k * (1, i') := fun k => by simp [j, Prod.mul_def]
    simp only [rightTranslate_apply₂, this, F0_K hV _ hi']
  · have c1 : Continuous fun k : SemilocalMaximalCompact₂ S0 n => toR.symm (x * j k).1 :=
      (toR.symm.continuous.comp ((continuous_const (y := x.1)).mul
        (continuous_subtype_val (p := (· ∈ SemilocalMaximalCompact₂ S0 n))))).congr fun k => rfl
    have e2 : ∀ k : SemilocalMaximalCompact₂ S0 n, AdelicLeviPart₂ m (x * j k) = (openCellLeviPart (R := RR F S0) (toR.symm (x * j k : GA F S0 n).1), Classical.epsilon (Dec m x.2)) := fun k => by
      simp [AdelicLeviPart₂, j]
    obtain ⟨T, hT, T1, T2⟩ := cut_cpt' (κ := κ) (c := fun k : SemilocalMaximalCompact₂ S0 n => toR.symm (x * j k).1) κs c1
    refine ⟨WhittakerL2Bounds.conv (normalizedHaar _ Set.univ) (fun k => pj (AdelicLeviPart₂ m (x * j k)))
      (fun k => α k * F0 m κ (ad (n / 2)) (x * j k)) ξ, conv_ρ hS hρ ?_ (int_cont (ac.mul (Tc (ad_cont _) x))) hξ
      (hT.image_of_continuousOn (f := fun k => pj (AdelicLeviPart₂ m (x * j k))) ?_)
      (fun k hk => ⟨k, T2 k (F0_ne (right_ne_zero_of_mul hk)), rfl⟩), fun a u hu => ?_⟩
    · simp only [e2]
      exact E2.continuous_normOneProjection₂.measurable.comp ((measurable_openCellLeviPart.comp c1.measurable).prodMk measurable_const)
    · simp only [e2]
      exact E2.continuous_normOneProjection₂.comp_continuousOn ((continuousOn_openCellLeviPart.comp c1.continuousOn T1).prodMk
        continuousOn_const)
    · simp only [ex, WhittakerL2Bounds.conv]
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      have : (fun y => V (a * y)) = ad (n / 2) * fun y => ad (n / 2) a * ξ (pj a * pj y) := by
        funext y; simp only [V, Pi.mul_apply, ad_mul, ex, E2.normOneProjection_mul]; ring
      simp only [mul_assoc _ x, F0_P hV a hu, this, F0_mul]; ring
theorem exists_occF_ne_zero_of_peterWeyl (hn : 1 ≤ n) (hP : PeterWeylDensity) (hS : InSpecL l) (hF : InFourier ψ l) (hρ : l.Cusp ρ) :
    ∃ FR, SectionOccursIn ψ M C l ρ false FR ∧ FR ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨χ, c1, c2, c3, c4, c5, c6, c7⟩ := exists_chi (C := C) (M := M) hP
  obtain ⟨G, g1, g2, ⟨m0, m, hm, g3⟩, g4, g5⟩ := exists_F hP hS hρ
  have hg : Gen (χ * G ∘ prH C M) := fun z x hz => by
    simp only [Pi.mul_apply, Function.comp, metaplecticProjection_mul, hz, one_mul, c1 z x hz, smul_eq_mul, mul_assoc]
  have hl := c3.mul (Lev.level_comp_metaplecticProjection hm g3)
  have hN : IsSiegelUnipotentInvariant (χ * G ∘ prH C M) := fun u hu x => by
    obtain ⟨φ, -, e⟩ := g4 (prH C M x)
    have a := e 1 u hu
    have b := e 1 1 (one_mem _)
    rw [adelicSiegelLevi_one, one_mul] at a
    rw [adelicSiegelLevi_one, one_mul, one_mul] at b
    simp only [Pi.mul_apply, Function.comp, metaplecticProjection_mul, metaplecticProjection_unipotentLift hu, c5 u hu x, a, b]
  have hs : Sec C M ρ false (χ * G ∘ prH C M) := sec_mk hg (fun x => (c2 x).mul (by
      refine ((g1 (prH C M x).2).comp (continuous_proj_mul_realCoverEmbedding x)).congr fun y => congrArg G (Prod.ext rfl ?_)
      show _ = (prH C M (x * realCoverEmbedding C M y)).2
      rw [metaplecticProjection_mul, metaplecticProjection_realCoverEmbedding]; exact (mul_one _).symm)) hl
    (kFinite_of_level_of_realFinite hg hl (c4.mul (FinOn.comp (adelicCoverProjectionHom C M) (by
      rintro _ ⟨k, rfl⟩
      exact ⟨⟨(fun w => (C.re w).pr (k.1 w), 1), mem_semilocalMaximalCompact_iff.2 ⟨k.2, fun _ => one_mem _⟩⟩, (metaplecticProjection_realCoverEmbedding _).symm⟩) g2))) hN
    fun x => by
      obtain ⟨φ, hφ, e⟩ := g4 (prH C M x)
      refine ⟨_, ρ.smul_mem (χ x) hφ, funext fun a => ?_⟩
      have b := e a 1 (one_mem _)
      rw [mul_one] at b
      have t : ad (rh n) a = ad (1 / 2) a * ad (n / 2) a := by
        simp only [ad]; rw [← Complex.ofReal_mul, ← Real.rpow_add (abDet_pos a)]; congr 2; ring
      have := E4.γH_ne (C := C) (M := M) a
      have := ad_ne (1 / 2) a
      have := ad_ne (n / 2) a
      simp only [E4.Psi, Pi.mul_apply, Function.comp, metaplecticProjection_mul, metaplecticProjection_leviLift, c6, b, t, ex, Pi.smul_apply, smul_eq_mul]
      field_simp
  obtain ⟨φ, hφ, e⟩ := sec_psi hs 1
  have : WL ψ l (ex φ) ≠ 0 := fun h => by
    have := Psi_one hg 1
    rw [e, (hF ρ hρ φ hφ).1 h] at this
    simp [ex, metaplecticProjection_one, c7, g5] at this
  obtain ⟨a, ha⟩ := Function.ne_iff.1 this
  refine ⟨_, ⟨_, hs, (mH C M a).2, rfl⟩, Function.ne_iff.2 ⟨(mH C M a).1, ?_⟩⟩
  have := Wh_mH_mul_eq_whittaker_Psi (l := l) hg hN a 1
  rw [mul_one, e] at this
  exact this ▸ mul_ne_zero (mul_ne_zero (E4.γH_ne _) (ad_ne _ _)) ha
theorem exists_occF_ne_zero_of_inputsEis {κ : ℝ} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {ε} (hn : 1 ≤ n)
    (I : InputsEis ψ m σ0 ℒ M C l ε) (hρ : l.Cusp ρ) : ∃ FR, SectionOccursIn ψ M C l ρ false FR ∧ FR ≠ 0 :=
  exists_occF_ne_zero_of_peterWeyl hn I.pw I.spec I.four hρ
end SymplecticTransfer.E5
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics AdelicThetaCover E4
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
variable {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {FR : C.G → ℂ}
theorem continuous_thetaSection_of_sectionOccursIn (hn : 1 ≤ n) (hρ : l.Cusp ρ) (h : SectionOccursIn ψ M C l ρ false FR) (ΦR : C.S) :
    Continuous (uR C ΦR FR) := continuous_weil_mul_of_sectionOccursIn hn hρ h ΦR _
end SymplecticTransfer.E5
end
end
