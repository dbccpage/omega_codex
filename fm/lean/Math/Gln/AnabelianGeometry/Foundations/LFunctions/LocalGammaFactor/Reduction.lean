import Gln.AnabelianGeometry.Foundations.LFunctions.LocalGammaFactor.GaloisSide
import Gln.AnabelianGeometry.Foundations.LFunctions.LocalGammaFactor.SplitFunctionalEquation
import Gln.AnabelianGeometry.Foundations.LFunctions.LocalGammaFactor.InvertedRoots
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterTwists.Main
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.FunctionalEquationPowerSeries
open HE Cv Cv.GodementJacquetCoefficient B2 ConverseTheoremTwists
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime]
theorem gamma_factor_local_comparison (kf : CuspFormHypothesesConjunction) (kl : LocalAlgebraFacts) (kc : CharacterFacts) (hι : Nonempty (PadicAlgCl l ≃+* ℂ)) {C : CoordinateChart K} [Fact C.p.Prime] {y z : P ka K} (j : HR.Qb →+* PadicAlgCl l) {sq : PadicAlgCl l}
    (ok : IsAdmissibleCurveCoordinates C ka {y.1}) (hl : l ≠ C.p) (hs : sq ^ 2 = ((C.p ^ C.f : ℕ) : PadicAlgCl l)) {T : Finset (P ka K)} (zT : z ∉ T) (yT : y ∉ insert z T) {k : ℕ} {φ : Fam ka K (k + 1) → PadicAlgCl l} {A}
    (hφ : Eig sq (pl (insert z T)) φ A) {Y Y' : Sat ka K (PadicAlgCl l)} (Y0 : ∀ x, 0 ∉ Y x ∧ 0 ∉ Y' x)
    (hW : ∀ W : Sys C l {y.1}, W.c = 1 → ∃ m₀, ∀ m, m₀ ≤ m → ∀ ch D, IsArtinSchreierCharacter l ka C {y.1} m ch D → ∃ Bw Bd : Multiset (PadicAlgCl l),
      (A.mul ((ch.sat ka).mul (W.sat ka))).IsPartialLFunction₄ ({V | ∃ x ∈ insert z T, x.1 = V} ∪ {y.1}) Bw 0 ∧ (A.mul ((ch.sat ka).mul (W.sat ka))).inv.IsPartialLFunction₄ ({V | ∃ x ∈ insert z T, x.1 = V} ∪ {y.1}) Bd 0 ∧
      (Bw.map fun b => 1 - Polynomial.C b * Polynomial.X).prod * loc l ka (insert z T) (Y'.mul ((ch.sat ka).mul (W.sat ka))) =
        (Bd.map fun b => 1 - Polynomial.C (sq ^ 2 / b) * Polynomial.X).prod * loc l ka (insert z T) (Y.mul ((ch.sat ka).mul (W.sat ka))))
    {pi : P ka K → Kˣ} (ht : ∀ V, B.IsUnif V (pi V : K)) {χ : AddChar K (PadicAlgCl l)} (f : Lo.Fr z.1 (pi z) χ) {δ : ℤ → PadicAlgCl l} {i₀ : ℤ} (hi : ∀ β, i₀ < β → δ β = 0)
    (hδ : ∀ β n, 1 ≤ n → HasCongruenceLevelAt z n φ → ∀ g, IsAdelicFamily g → NormalisedKernelSum z (pi z) χ n β (fun c => φ (g * Pi.mulSingle z c)) = δ β * φ g) {F : PowerSeries (PadicAlgCl l)}
    (eF : F * PowerEulerPolynomial 1 ((Y z).map (·⁻¹)) = PowerEulerPolynomial 1 ((Y' z).map (·⁻¹)) * PowerSeries.mk fun n => sq ^ ((k + 2 : ℤ) * z.deg * (i₀ - n)) * δ (i₀ - n))
    {i : ℕ} {ζ : PadicAlgCl l} (ζ1 : ζ ^ C.p ^ i = 1) : F ≠ 0 ∧ ∃ κ, ∀ n, PowerSeries.coeff n F ≠ 0 → ζ ^ n = κ := by
  have := ok.2.2.1
  have hy : ∀ x : P ka K, x ∈ ({y} : Finset _) ↔ x.1 ∈ ({y.1} : ValuationSubringSet K) := fun x => Finset.mem_singleton.trans Subtype.ext_iff
  have ny : ∀ x ∈ insert z T, x ∉ ({y} : Finset _) := fun x a b => yT (Finset.mem_singleton.1 b ▸ a)
  have zz := Finset.mem_insert_self z T
  have p0 := pow_ne_zero i ok.1.ne_zero
  have ζ0 : ζ ≠ 0 := fun e => by rw [e, zero_pow p0] at ζ1; exact zero_ne_one ζ1
  obtain ⟨μ₁, a1, b1, d1, e1⟩ := kc.2.2.1 l ka K C _ j sq ok hl hs (insert z T) i 1 fun x a => ⟨(hy x).not.1 (ny x a), by simp⟩
  obtain ⟨μ₂, a2, b2, d2, e2⟩ := kc.2.2.1 l ka K C _ j sq ok hl hs (insert z T) i (fun x => if x = z then ζ else 1) fun x a => ⟨(hy x).not.1 (ny x a), by split_ifs <;> simp [ζ1]⟩
  obtain ⟨m₀, hF⟩ := kc.2.2.2 l ka K C _ j sq ok hl hs {y} pi hy ht
  obtain ⟨m₁, P1⟩ := hW μ₁ a1
  obtain ⟨m₂, P2⟩ := hW μ₂ a2
  obtain ⟨m, hm, ch, D, as, Dz⟩ := kc.2.1 l ka K C _ j sq ok hl hs {z} (m₀ μ₁ + m₀ μ₂ + m₁ + m₂ + 1) (by simpa using (hy z).not.1 (ny z zz))
  replace Dz := Dz z (by simp)
  obtain ⟨B₁, B₁', L1, L1', F1⟩ := P1 m (by omega) ch D as
  obtain ⟨B₂, B₂', L2, L2', F2⟩ := P2 m (by omega) ch D as
  obtain ⟨gen, om, ψ, be, hF⟩ := hF m ch D (by omega) as
  obtain ⟨c₁, u1, v1, w1⟩ := hF μ₁ a1 b1 (fin_range b1 p0 _ d1) (by omega)
  obtain ⟨c₂, u2, v2, w2⟩ := hF μ₂ a2 b2 (fin_range b2 p0 _ d2) (by omega)
  have E := ev_of kf kl be
  obtain ⟨-, -, -, _, _, _, -, -, -, as⟩ := as
  have Dy := ((as y _ (ht y)).1 rfl).1
  have W₁ := divisor_condition_of_character_eq E.hp (Finset.singleton_nonempty y) (by omega) (by simpa using Dy) u1 w1
  have W₂ := divisor_condition_of_character_eq E.hp (Finset.singleton_nonempty y) (by omega) (by simpa using Dy) u2 w2
  have r : ∀ x ∈ insert z T, (c₂ (FunctionFieldLFunctionRoots.piE pi (Finsupp.single x 1)) : PadicAlgCl l) = c₁ (FunctionFieldLFunctionRoots.piE pi (Finsupp.single x 1)) * if x = z then ζ else 1 := fun x a => by
    have a1 := v1 x (ny x a)
    have a2 := v2 x (ny x a)
    rw [mul_of _ (e1 x a)] at a1
    simp only [Pi.one_apply, one_mul, Multiset.map_id'] at a1
    rw [mul_of _ (e2 x a), a1, Multiset.map_singleton, Multiset.singleton_inj] at a2
    rw [← a2, mul_comm]
  have r1 : ∀ x ∈ T, c₂ (FunctionFieldLFunctionRoots.piE pi (Finsupp.single x 1)) = c₁ (FunctionFieldLFunctionRoots.piE pi (Finsupp.single x 1)) := fun x a => Units.ext (by
    rw [r x (Finset.mem_insert_of_mem a), if_neg (ne_of_mem_of_not_mem a zT), mul_one])
  have r2 := r z zz
  rw [if_pos rfl] at r2
  have hs' : sq ^ 2 = Nat.card ka := by rw [hs, ok.2.1]
  obtain ⟨a, Γ, G⟩ := E.functional_equation_split_local_factor hι hs' (Finset.Subset.refl {y}) (T₁ := insert z T) (by simpa using yT) Finset.subset_union_right (by simpa using yT) hφ (D₀ := fun _ _ => Finsupp.single y (-m))
    (U := fun V => if V = y then -1 else 0) (J := fun V => LocalCongruenceSubgroup₂ V _ m) (fun V a _ _ => Finsupp.single_eq_of_ne (by simpa using a)) (fun V a => if_neg (by simpa using a))
    (fun V a => by
      have : V ≠ y := fun e => a (by simp [e])
      simp [pD, fD_apply, this]) (isAdelicFamily_pD (pi := pi) D) (fun V => E.cg_le (by omega)) (fun V c a => (E.mem_cg (by omega)).2 (HeckeRootBoundMain.cong_mono (E.hp V) (by omega) a)) (fun ch W V a => by
      obtain rfl : V = y := by simpa using a
      have e' : (D - (2 * m) • FunctionFieldLFunctionRoots.fD {V}) V - -m = -m := by rw [W.2.2.1 V a]; ring
      have e : pD pi (k + 1) D V = 1 := by rw [pD, Dy]; exact WhittakerUnfolding.uniformizerDiagonal_zero₂
      simp only [Finsupp.sub_apply (D - (2 * m) • FunctionFieldLFunctionRoots.fD {V}), Finsupp.single_eq_same, e', e, if_true]
      exact ⟨E.tl_twist_at_place_of_mem W (.inr hφ) a yT, tr_S _ _⟩) W₁ W₂ zT rfl (by rw [pD, Dz]; exact WhittakerUnfolding.uniformizerDiagonal_zero₂) (by simp [Dz, fD_apply, ny z zz]) r1 f hi hδ
  have hL : ∀ {X X' : Sat ka K (PadicAlgCl l)} {B}, X.IsPartialLFunction₄ ({V | ∃ x ∈ insert z T, x.1 = V} ∪ {y.1}) B 0 → (∀ V ∉ ({y} : Finset _), X V = X' V) →
      PowerSeries.mk (PartialLSeriesCoeff ({y} ∪ insert z T) X') = PowerEulerPolynomial 1 B := fun {X X' B} h e => PowerSeries.ext fun n => by
    rw [← zc_natCast_eq_coeff, ← zc_natCast_eq_coeff, zc_ld_one_eq_lc]
    refine E.zc_LS_eq_Lc_of_isL ⟨h.1, fun n hn => Eq.trans (finsum_congr fun V => finsum_congr_Prop ?_ fun b => by rw [e V fun c => b.1 (.inr ((hy V).1 c))]) (h.2 n hn)⟩ _
    rw [Set.mem_union, ← hy, val_mem_sS_iff_mem, pl, val_mem_sS_iff_mem, Finset.mem_union, or_comm]
  have hA : ∀ (μ : Sys C l {y.1}) (c : FunctionFieldLFunctionRoots.Ide ka K →* (PadicAlgCl l)ˣ), (∀ V ∉ ({y} : Finset _), (ch.sat ka).mul (μ.sat ka) V = chS pi c V) → ∀ V ∉ ({y} : Finset _),
      A.mul ((ch.sat ka).mul (μ.sat ka)) V = A.mul (chS pi c) V := fun μ c h V b => by rw [mul_of _ (h V b), mul_chS_apply_eq_map]
  obtain ⟨w₁, G1⟩ := G _ (.inl rfl)
  obtain ⟨w₂, G2⟩ := G _ (.inr rfl)
  rw [hL L1 (hA _ _ v1), hL (X' := (A.mul (chS pi c₁)).inv) L1' fun V b => congrArg (Multiset.map (·⁻¹)) (hA _ _ v1 V b)] at G1
  rw [hL L2 (hA _ _ v2), hL (X' := (A.mul (chS pi c₂)).inv) L2' fun V b => congrArg (Multiset.map (·⁻¹)) (hA _ _ v2 V b), r2] at G2
  have c0 := (c₁ (FunctionFieldLFunctionRoots.piE pi (Finsupp.single z 1))).ne_zero
  have β : ∀ X : Sat ka K (PadicAlgCl l), ∏ x ∈ T, PowerEulerPolynomial x.deg (X.mul ((ch.sat ka).mul (μ₂.sat ka)) x) = ∏ x ∈ T, PowerEulerPolynomial x.deg (X.mul ((ch.sat ka).mul (μ₁.sat ka)) x) := fun X =>
    Finset.prod_congr rfl fun x a => by rw [mul_of _ (v1 x (ny x (Finset.mem_insert_of_mem a))), mul_of _ (v2 x (ny x (Finset.mem_insert_of_mem a))), r1 x a]
  have n0 : ∀ X : Sat ka K (PadicAlgCl l), (∀ x, 0 ∉ X x) → ∃ q, IsReciprocalRootPolynomial (∏ x ∈ T, PowerEulerPolynomial x.deg (X.mul ((ch.sat ka).mul (μ₁.sat ka)) x)) q := fun X h =>
    exists_isReciprocalRootPolynomial_prod _ fun x a => ⟨_, isReciprocalRootPolynomial_ld_map_inv (E.deg_ne x) (by rw [mul_of _ (v1 x (ny x (Finset.mem_insert_of_mem a)))]; simpa using h x)⟩
  obtain ⟨η, f1⟩ := n0 Y fun x => (Y0 x).1
  obtain ⟨η', f2⟩ := n0 Y' fun x => (Y0 x).2
  have l1 : ∀ B : Multiset (PadicAlgCl l), (B.map fun b => 1 - Polynomial.C (sq ^ 2 / b) * Polynomial.X).prod = PowerEulerPolynomial 1 (B.map (sq ^ 2 / ·)) := fun B => by simp [PowerEulerPolynomial]
  rw [prod_one_sub_eq_powerEulerPolynomial_one, l1, loc_insert zT, loc_insert zT, mul_of _ (v1 z (ny z zz)), mul_of _ (v1 z (ny z zz))] at F1
  rw [prod_one_sub_eq_powerEulerPolynomial_one, l1, loc_insert zT, loc_insert zT, mul_of _ (v2 z (ny z zz)), mul_of _ (v2 z (ny z zz)), β, β, r2] at F2
  exact pow_eq_const_on_coeff_support (E.deg_ne z) c0 ζ0 f1.ne (functional_equation_against_duality _ (E.sq_ne hs') c0 L1.1 L1'.1 (Y0 z).1 (Y0 z).2 f1 f2 F1 G1 eF)
    (functional_equation_against_duality _ (E.sq_ne hs') (mul_ne_zero c0 ζ0) L2.1 L2'.1 (Y0 z).1 (Y0 z).2 f1 f2 F2 G2 eF)
theorem gs_eq_relIndex_mul_normalisedKernelSum {gen K0 om} {ψ : AddChar ka (PadicAlgCl l)} {pi : P ka K → Kˣ} (E : HeckeEigenvalueFrame gen K0 om ψ pi) {r : ℕ} (x : P ka K) (χ : AddChar K (PadicAlgCl l)) (N : ℕ) (β : ℤ)
    (φ : Fam ka K r → PadicAlgCl l) (g) : PurityGeneralLinear.GaussCosetSum x (pi x) χ N β φ g = (LocalCongruenceSubgroup₂ x r N).relIndex (Kx r x) * NormalisedKernelSum x (pi x) χ N β fun c => φ (g * Pi.mulSingle x c) := by
  have e : Subgroup.closure {h | Cong x N h} = LocalCongruenceSubgroup₂ x r N := by
    rw [← (LocalCongruenceSubgroup₂ x r N).closure_eq]; congr 1; ext h; exact (E.mem_cg (by omega)).symm
  rw [NormalisedKernelSum, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (E.relIndex_localCongruenceSubgroup_ne_zero x N)), ← e]
  refine finsum_congr fun c => finsum_eq_if.trans ?_
  simp only [LocalTraceKernel, ite_mul, zero_mul]
  refine if_congr (and_congr_left' (forall₂_congr fun a b => ?_)) rfl rfl
  rw [Lo.IsDivisibleByUniformizerPow, zpow_neg, div_inv_eq_mul, zpow_natCast, mul_comm]
end PadicSections.G.FunctionFieldLanglands.FunctionalEquationPowerSeries
namespace PadicSections.G.PurityGeneralLinear
open HE FunctionFieldLanglands FunctionFieldLanglands.Cv FunctionFieldLanglands.Cv.GodementJacquetCoefficient FunctionFieldLanglands.B2 FunctionFieldLanglands.FunctionalEquationPowerSeries
theorem gamma_factor_of_inputs (oc : OmC) (hc : HCh) (kf : CuspFormHypothesesConjunction) (kl : LocalAlgebraFacts) (kc : CharacterFacts) (tf : ProductFormulaTraceTheory.LFunctionRationality) (du : ProductFormulaTraceTheory.LFunctionDuality) (r1 : ProductFormulaTraceTheory.R1u) (u2 : U2) : GaussSumGammaFactorIdentity := by
  intro ka K _ _ _ _ l _ sq r hF hl hsq σ σ' A x π χ Y Y' o hσ mt un χ1 χ2 iv iv'
  by_cases h : ∃ (S : ValuationSubringSet K) (φ : Fam ka K r → LadicAlgebraicClosure₂ l), S.Finite ∧ Eig sq S φ A
  swap
  · exact ⟨0, fun _ _ => ⟨1, one_ne_zero, fun S φ a b => (h ⟨S, φ, a, b⟩).elim⟩⟩
  obtain ⟨S₁, φ₁, fS, h1⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' o.1
  have := FunctionFieldLFunctionRoots.infPl_holds ka K hF
  have : Algebra.IsAlgebraic ℚ HR.Qb := AlgebraicClosure.isAlgebraic ℚ
  let j := (IsAlgClosed.lift (R := ℚ) (M := LadicAlgebraicClosure₂ l) (S := HR.Qb)).toRingHom
  obtain ⟨ι, -⟩ := oc l j (IsAlgClosed.lift (R := ℚ) (M := ℂ) (S := HR.Qb)).toRingHom
  obtain ⟨Z, hZ⟩ := ((fS.preimage (f := fun V : P ka K => V.1) Subtype.val_injective.injOn).union mt).exists_finset_coe
  replace hZ : ∀ V, V.1 ∈ S₁ ∨ ¬ σ.HasFrobeniusRootsAt V (A V) → V ∈ insert x (Z.erase x) := fun V a => Finset.insert_erase_subset _ _ (Finset.mem_coe.1 (hZ ▸ a))
  have xT := Finset.notMem_erase x Z
  generalize Z.erase x = T at hZ xT
  replace h1 := heckeEigen_mono_places (S' := pl (insert x T)) h1 fun V a => val_mem_sS_iff_mem.2 (hZ V (.inl a))
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (insert x T)
  obtain ⟨C, ok⟩ := hc ka K {y.1} hF (Set.finite_singleton _) ⟨_, rfl, y.2.2⟩
  have := Fact.mk ok.1
  have hp : l ≠ C.p := fun e => by
    have := Fintype.ofFinite ka
    refine pow_ne_zero C.f hl ?_
    rw [e, ← Nat.cast_pow, ← ok.2.1, Nat.card_eq_fintype_card, FiniteField.cast_card_eq_zero]
  have hs : sq ^ 2 = ((C.p ^ C.f : ℕ) : LadicAlgebraicClosure₂ l) := ok.2.1 ▸ hsq
  obtain ⟨pi, ht, rfl⟩ : ∃ pi : P ka K → Kˣ, (∀ V, B.IsUnif V (pi V : K)) ∧ pi x = π := by
    choose t ht using (FunctionFieldLFunctionRoots.base_holds ka K hF).1
    refine ⟨fun V => if V = x then π else Units.mk0 (t V) fun h => B.Voc_unif_ne_zero V (ht V) (by simp [h]), fun V => ?_, if_pos rfl⟩
    dsimp only; split_ifs with e
    exacts [e ▸ un, ht V]
  obtain ⟨_, hE⟩ := kc.2.2.2 l ka K C _ j sq ok hp hs {y} pi (fun x => Finset.mem_singleton.trans Subtype.ext_iff) ht
  obtain ⟨m, hm, ch, D, as, -⟩ := kc.2.1 l ka K C _ j sq ok hp hs ∅ 1 (by simp)
  obtain ⟨gen, om, ψ, be, -⟩ := hE m ch D hm as
  have E := ev_of kf kl be
  obtain ⟨-, _, f, -⟩ := E.loc x
  replace f : Lo.Fr x.1 (pi x) χ := ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1, χ1, χ2⟩
  choose δ hδ using E.normalisedKernelSum_eq_scalar_mul f hsq (Finset.mem_insert_self x T) h1 fun S φ φ' => u2 ka K l sq _ hF hl hsq S φ φ' A
  have hδ1 := fun β n => hδ β _ φ₁ n ((insert x T).finite_toSet.image Subtype.val) h1
  obtain ⟨i, hi⟩ : ∃ i : ℤ, ∀ β, i < β → δ β = 0 := by
    obtain ⟨L, cf, ⟨g, ag, g0⟩, -⟩ := h1
    refine ⟨_, fun β a => (mul_eq_zero_iff_right g0).1 ((hδ1 β ((L x).natAbs + 1) (by omega) (E.hasCongruenceLevelAt_of_isFiniteOrderCuspForm cf (by omega)) g ag).symm.trans
      (div_eq_zero_iff.2 (.inl (finsum_eq_zero_of_forall_eq_zero fun c => mul_eq_zero_of_left (if_neg fun b => a.not_ge (E.le_and_length_of_localKernelSupport b).1) _))))⟩
  obtain ⟨X, X', hX, hW⟩ := ProductFormulaTraceTheory.galois_side_local_factor_eq_prod_mul tf du r1 j ok hp hs σ σ' hσ (T := insert x T) (A := A) (fun V a => by_contra fun b => a (hZ V (.inr b))) (Finset.mem_insert_self x T) (v := y) rfl
    fun V a e => hy (Subtype.ext e ▸ a)
  obtain ⟨x1, x2, x3, x4, x5⟩ := hX x
  rw [x4 Y iv, x5 Y' iv']
  obtain ⟨F, eF⟩ : ∃ F : PowerSeries (LadicAlgebraicClosure₂ l), F * PowerEulerPolynomial 1 ((X x).map (·⁻¹)) = PowerEulerPolynomial 1 ((X' x).map (·⁻¹)) * PowerSeries.mk fun n => sq ^ ((k + 2 : ℤ) * x.deg * (i - n)) * δ (i - n) :=
    ⟨_ * (PowerEulerPolynomial 1 ((X x).map (·⁻¹)) : PowerSeries (LadicAlgebraicClosure₂ l))⁻¹, (mul_assoc _ _ _).trans
      ((congrArg _ (PowerSeries.inv_mul_cancel _ (by simp [Polynomial.coeff_zero_eq_eval_zero, powerEulerPolynomial_eval_zero]))).trans (mul_one _))⟩
  have core := fun i ζ => gamma_factor_local_comparison (i := i) (ζ := ζ) kf kl kc ⟨ι⟩ j ok hp hs xT hy h1 (fun x => ⟨(hX x).1, (hX x).2.1⟩) hW ht f hi hδ1 eF
  have lt : ∀ n t, PowerSeries.coeff n F ≠ 0 → PowerSeries.coeff (n + t + 1) F = 0 := fun n t a => by_contra fun b => by
    obtain ⟨s, ζ, z1, z2⟩ := root_ex ok.1 (insert 0 (Polynomial.nthRootsFinset (t + 1) (1 : LadicAlgebraicClosure₂ l)))
    obtain ⟨-, κ, e⟩ := core s ζ z1
    rw [Finset.mem_insert, not_or, Polynomial.mem_nthRootsFinset t.succ_pos] at z2
    exact z2.2 (mul_left_cancel₀ (pow_ne_zero n z2.1) (by rw [← pow_add, mul_one, e n a]; exact e _ b))
  obtain ⟨n, hn⟩ : ∃ n, PowerSeries.coeff n F ≠ 0 := by_contra fun a => (core 0 1 (one_pow _)).1 (PowerSeries.ext (by simpa using a))
  have eX : PowerSeries.C (PowerSeries.coeff n F) * PowerSeries.X ^ n = F := PowerSeries.ext fun s => by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    rcases lt_trichotomy s n with a | rfl | a
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt a
      rw [if_neg a.ne, mul_zero, of_not_not (_root_.mt (lt s t) hn)]
    · simp
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt a
      rw [if_neg a.ne', mul_zero, lt n t hn]
  obtain ⟨a, c, c0, e⟩ := localFactor_convolution_eq x1 x2 x3 (G := fun β => sq ^ ((k + 2 : ℤ) * x.deg * β) * δ β) (fun β b => by rw [hi β b, mul_zero]) hn (eX.symm ▸ eF)
  refine ⟨a, fun N hN => ⟨_, mul_ne_zero (Nat.cast_ne_zero.2 (E.relIndex_localCongruenceSubgroup_ne_zero (k := k + 1) x N)) c0, fun S φ a b d s g ag => ?_⟩⟩
  rw [mul_assoc _ c, ← e, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [gs_eq_relIndex_mul_normalisedKernelSum E, hδ _ S φ N a b hN d g ag, show ((k + 1 : ℕ) : ℤ) + 1 = k + 2 by push_cast; ring]
  ring
end PadicSections.G.PurityGeneralLinear
