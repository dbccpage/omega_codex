import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.Part01
import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.Part03
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ThetaSeries.DoubleCosetEquivalence
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass (ms IsBiInvariant₂)
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem valuation_matrix_mul_le {V : P ka K} {a b} {M M' : Matrix (Fin k) (Fin k) K} (h : ∀ i j, V.1.valuation (M i j) ≤ a)
    (h' : ∀ i j, V.1.valuation (M' i j) ≤ b) (i j) : V.1.valuation ((M * M') i j) ≤ a * b := by
  rw [Matrix.mul_apply]
  exact Valuation.map_sum_le _ fun l _ => by rw [map_mul]; exact mul_le_mul' (h _ _) (h' _ _)

theorem strictAnti_valuation_zpow_of_isUnif {V : P ka K} {t : K} (ht : B.IsUnif V t) : StrictAnti fun n : ℤ => V.1.valuation t ^ n :=
  zpow_right_strictAnti₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)) ht.1

theorem cong_inv_mul_of_valuation_sub_le {V : P ka K} {n : ℤ} {x y : GL (Fin k) K} (hx : x ∈ Kx k V) (hy : y ∈ Kx k V)
    (h : ∀ t, B.IsUnif V t → ∀ i j, V.1.valuation ((y.val - x.val) i j) ≤ V.1.valuation t ^ n) : Cong V n (x⁻¹ * y) := by
  refine ⟨mul_mem (inv_mem hx) hy, fun t ht i j => ?_⟩
  have : (x⁻¹ * y).val - 1 = (x⁻¹).val * (y.val - x.val) := by
    rw [mul_sub, Units.inv_mul, Units.val_mul]
  rw [this]
  simpa only [one_mul] using valuation_matrix_mul_le (valuation_entry_le_one_of_mem_Kx (inv_mem hx)) (h t ht) i j

theorem cong_inv_mul {V : P ka K} {n : ℤ} {x y : GL (Fin k) K} (hx : Cong V n x) (hy : Cong V n y) : Cong V n (x⁻¹ * y) :=
  cong_inv_mul_of_valuation_sub_le hx.1 hy.1 fun t ht i j => by
    rw [← sub_sub_sub_cancel_right y.val x.val 1, Matrix.sub_apply]
    exact Valuation.map_sub_le _ (hy.2 t ht i j) (hx.2 t ht i j)

theorem cong_inv₂ {V : P ka K} {n : ℤ} {x : GL (Fin k) K} (hx : Cong V n x) : Cong V n x⁻¹ := by
  simpa only [mul_one] using cong_inv_mul hx (cong_one₂ V n)

theorem mem_congruenceSubgroup_iff_level (N : B.HDiv ka K) (h : Fam ka K k) : h ∈ AdelicCongruenceSubgroup k N ↔ IsInPrincipalCongruenceLevel N h := by
  refine ⟨fun H => ?_, fun H => Subgroup.subset_closure H⟩
  induction H using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact fun V => cong_one₂ V _
  | mul x y _ _ a b => exact fun V => by simpa only [inv_inv, Pi.mul_apply] using cong_inv_mul (cong_inv₂ (a V)) (b V)
  | inv x _ a => exact fun V => cong_inv₂ (a V)

theorem mem_constantFamilies_iff (x : Fam ka K k) : x ∈ cG ka ⊤ ↔ ∃ γ, cst γ = x := by
  refine ⟨fun H => ?_, fun ⟨γ, e⟩ => Subgroup.subset_closure ⟨γ, trivial, e⟩⟩
  induction H using Subgroup.closure_induction with
  | mem x hx => exact hx.imp fun _ h => h.2
  | one => exact ⟨1, rfl⟩
  | mul x y _ _ a b => obtain ⟨a, rfl⟩ := a; obtain ⟨b, rfl⟩ := b; exact ⟨a * b, rfl⟩
  | inv x _ a => obtain ⟨a, rfl⟩ := a; exact ⟨a⁻¹, rfl⟩

theorem adelic_inv {g : Fam ka K k} (hg : IsAdelicFamily g) : IsAdelicFamily g⁻¹ := Set.Finite.subset hg fun _ hV H => hV (inv_mem H)

theorem isDeg_inv {g : Fam ka K k} {d} (hg : IsDeg g d) : IsDeg g⁻¹ (-d) := by
  obtain ⟨D, rfl, h⟩ := hg
  refine ⟨-D, (B.degHom ka K).map_neg D, fun V t ht => ?_⟩
  rw [Finsupp.neg_apply, zpow_neg, ← h V t ht]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, ← Matrix.det_mul, Pi.inv_apply, Units.inv_mul, Matrix.det_one, map_one]

theorem exists_finite_residues_mod_pow {V : P ka K} [Finite (FunctionFieldLFunctionRoots.PlaceResidueField ka K V)] {t : K} (ht : B.IsUnif V t) (n : ℕ) :
    ∃ T : Set K, T.Finite ∧ ∀ x, V.1.valuation x ≤ 1 → ∃ r ∈ T, V.1.valuation (x - r) ≤ V.1.valuation t ^ n := by
  have h0 := B.Voc_unif_ne_zero V ht
  have t0 : t ≠ 0 := fun e => h0 (by rw [e, map_zero])
  induction n with
  | zero => exact ⟨{0}, Set.finite_singleton _, fun x hx => ⟨0, rfl, by simpa using hx⟩⟩
  | succ n ih =>
    obtain ⟨T, hT, ih⟩ := ih
    choose s hs using (IsLocalRing.residue_surjective (R := V.1))
    refine ⟨Set.image2 (fun a r => (s a : K) + t * r) Set.univ T, Set.finite_univ.image2 _ hT, fun x hx => ?_⟩
    obtain ⟨x, rfl⟩ : ∃ y : V.1, (y : K) = x := ⟨⟨x, (V.1.valuation_le_one_iff x).1 hx⟩, rfl⟩
    set a := IsLocalRing.residue V.1 x with ha
    have h1 : V.1.valuation ((x : K) - s a) ≤ V.1.valuation t := ht.2 _ (by
      refine (V.1.valuation_lt_one_iff (x - s a)).1 ?_
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hs, sub_self])
    obtain ⟨r, hr, h2⟩ := ih (((x : K) - s a) / t) (by rw [map_div₀]; exact div_le_one_of_le₀ h1 zero_le)
    refine ⟨_, ⟨a, trivial, r, hr, rfl⟩, ?_⟩
    have : (x : K) - (s a + t * r) = (((x : K) - s a) / t - r) * t := by field_simp; ring
    rw [this, map_mul, pow_succ]
    exact mul_le_mul' h2 le_rfl

theorem relIndex_adelicCongruenceSubgroup_ne_zero [Finite ka] (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {N : B.HDiv ka K} (hN : 0 ≤ N) : (AdelicCongruenceSubgroup k N).relIndex (AdelicCongruenceSubgroup k 0) ≠ 0 := by
  choose t ht using hB.1
  have : ∀ V : P ka K, ∃ T : Set K, T.Finite ∧ ∀ x, V.1.valuation x ≤ 1 → ∃ r ∈ T, V.1.valuation (x - r) ≤ V.1.valuation (t V) ^ N V := fun V => by
    have : Finite (FunctionFieldLFunctionRoots.PlaceResidueField ka K V) := Nat.finite_of_card_ne_zero (by
      rw [(hB.2.2.2.2.2.2.1 V).2]; exact pow_ne_zero _ Nat.card_pos.ne')
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hN V)
    rw [hn, zpow_natCast]
    exact exists_finite_residues_mod_pow (ht V) n
  choose T hT r hr hx using this
  have kx : ∀ (x : AdelicCongruenceSubgroup k (0 : B.HDiv ka K)) V, x.1 V ∈ Kx k V := fun x V => ((mem_congruenceSubgroup_iff_level _ _).1 x.2 V).1
  have := fun V => (hT V).to_subtype
  have : Finite (AdelicCongruenceSubgroup k (0 : B.HDiv ka K) ⧸ (AdelicCongruenceSubgroup k N).subgroupOf (AdelicCongruenceSubgroup k 0)) := by
    refine Finite.of_injective (β := ∀ V : N.support, Fin k → Fin k → T V.1)
      (fun c V i j => ⟨r V _ (valuation_entry_le_one_of_mem_Kx (kx c.out V) i j), hr _ _ _⟩) fun c c' e => ?_
    rw [← c.out_eq', ← c'.out_eq']
    refine QuotientGroup.eq.2 ((mem_congruenceSubgroup_iff_level _ _).2 fun V => ?_)
    by_cases hV : V ∈ N.support
    · refine cong_inv_mul_of_valuation_sub_le (kx c.out V) (kx c'.out V) fun t' ht' i j => ?_
      have e1 := congrArg Subtype.val (congrFun (congrFun (congrFun e ⟨V, hV⟩) i) j)
      have a := hx V _ (valuation_entry_le_one_of_mem_Kx (kx c.out V) i j)
      have b := hx V _ (valuation_entry_le_one_of_mem_Kx (kx c'.out V) i j)
      dsimp only at e1
      rw [e1] at a
      have := Valuation.map_sub_le _ b a
      rwa [sub_sub_sub_cancel_right, valuation_eq_of_isUniformizer₃ (ht V) ht'] at this
    · rw [Finsupp.notMem_support_iff.1 hV]
      exact cong_zero_of_mem_Kx (kx (c.out⁻¹ * c'.out) V)
  exact Subgroup.index_ne_zero_of_finite

theorem exists_divisor_bounding_entries (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {g : Fam ka K k} (hg : IsAdelicFamily g) : ∃ E : B.HDiv ka K, 0 ≤ E ∧ (∀ V, g V ∈ Kx k V → E V = 0) ∧
    ∀ V t, B.IsUnif V t → (∀ i j, V.1.valuation ((g V).val i j) ≤ V.1.valuation t ^ (-E V)) ∧
      ∀ i j, V.1.valuation ((g V)⁻¹.val i j) ≤ V.1.valuation t ^ (-E V) := by
  have h1 : ∀ (V : P ka K) (x : K), ∀ᶠ n : ℤ in Filter.atTop, ∀ t, B.IsUnif V t → V.1.valuation x ≤ V.1.valuation t ^ (-n) := fun V x => by
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨D, hD⟩ := hB.2.2.2.2.1 x hx
    filter_upwards [Filter.eventually_ge_atTop (-D V)] with n hn t ht
    rw [hD V t ht]
    exact (strictAnti_valuation_zpow_of_isUnif ht).antitone (by omega)
  have h2 := fun V : P ka K => ((Filter.eventually_ge_atTop (0 : ℤ)).and
    ((Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => h1 V ((g V).val i j)).and
    (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => h1 V ((g V)⁻¹.val i j)))).exists
  choose n h0 ha hb using h2
  refine ⟨Finsupp.onFinset hg.toFinset (fun V => if g V ∈ Kx k V then 0 else n V) fun V hV =>
    hg.mem_toFinset.2 fun H => hV (if_pos H), fun V => ?_, fun V H => if_pos H, fun V t ht => ?_⟩
  · rw [Finsupp.onFinset_apply]
    split_ifs
    exacts [le_rfl, h0 V]
  · rw [Finsupp.onFinset_apply]
    split_ifs with H
    · simpa only [neg_zero, zpow_zero] using And.intro (valuation_entry_le_one_of_mem_Kx H) (valuation_entry_le_one_of_mem_Kx (inv_mem H))
    · exact ⟨fun i j => ha V i j t ht, fun i j => hb V i j t ht⟩

theorem exists_level_conj_mem (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {N : B.HDiv ka K} (hN : 0 ≤ N) {g : Fam ka K k} (hg : IsAdelicFamily g) :
    ∃ N', N ≤ N' ∧ (∀ V, g V ∈ Kx k V → N' V = N V) ∧ ∀ h, IsInPrincipalCongruenceLevel N' h → IsInPrincipalCongruenceLevel N (g⁻¹ * h * g) := by
  obtain ⟨E, h0, h1, h2⟩ := exists_divisor_bounding_entries hB hg
  refine ⟨N + (E + E), le_add_of_nonneg_right (add_nonneg h0 h0), fun V H => by simp [h1 V H], fun h hh V => ?_⟩
  have key : ∀ x, Cong V ((N + (E + E)) V) x → ∀ t, B.IsUnif V t → ∀ i j,
      V.1.valuation ((((g V)⁻¹ * x * g V).val - 1) i j) ≤ V.1.valuation t ^ N V := fun x hx t ht i j => by
    have : ((g V)⁻¹ * x * g V).val - 1 = (g V)⁻¹.val * (x.val - 1) * (g V).val := by
      rw [mul_sub, sub_mul, mul_one, Units.inv_mul, Units.val_mul, Units.val_mul]
    rw [this]
    have t0 := B.Voc_unif_ne_zero V ht
    refine (valuation_matrix_mul_le (valuation_matrix_mul_le (h2 V t ht).2 (hx.2 t ht)) (h2 V t ht).1 i j).trans_eq ?_
    rw [← zpow_add₀ t0, ← zpow_add₀ t0]
    congr 1
    simp only [Finsupp.add_apply]
    ring
  obtain ⟨t, ht⟩ := hB.1 V
  have le : V.1.valuation t ^ N V ≤ 1 := by simpa only [zpow_zero] using (strictAnti_valuation_zpow_of_isUnif ht).antitone (show 0 ≤ N V from hN V)
  refine ⟨mem_Kx_of_sub_one_mem (fun a b => (V.1.valuation_le_one_iff _).1 ((key _ (hh V) t ht a b).trans le)) fun a b => ?_, key _ (hh V)⟩
  have : ((g⁻¹ * h * g) V)⁻¹ = (g V)⁻¹ * (h V)⁻¹ * g V := by
    simp only [Pi.mul_apply, Pi.inv_apply]; group
  rw [this]
  exact (V.1.valuation_le_one_iff _).1 ((key _ (cong_inv₂ (hh V)) t ht a b).trans le)

theorem finite_rational_stabilizer [Finite ka] (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) (N : B.HDiv ka K) {g : Fam ka K k} (hg : IsAdelicFamily g) :
    Finite {γ // IsInPrincipalCongruenceLevel N (g⁻¹ * cst γ * g)} := by
  obtain ⟨E, -, -, h2⟩ := exists_divisor_bounding_entries hB hg
  have := hB.2.1 (E + E)
  have : Finite (B.LSp (E + E)) := Module.finite_of_finite ka
  refine Finite.of_injective (β := Fin k → Fin k → B.LSp (E + E)) (fun γ i j => ⟨γ.1.val i j, Submodule.subset_span fun V t ht => ?_⟩)
    fun a b e => Subtype.ext (Units.ext (Matrix.ext fun i j => congrArg Subtype.val (congrFun (congrFun e i) j)))
  have e : γ.1 = g V * (g⁻¹ * cst γ.1 * g : Fam ka K k) V * (g V)⁻¹ := by
    simp only [Pi.mul_apply, Pi.inv_apply, cst]; group
  have := valuation_matrix_mul_le (valuation_matrix_mul_le (h2 V t ht).1 (valuation_entry_le_one_of_mem_Kx (γ.2 V).1)) (h2 V t ht).2 i j
  rwa [← Units.val_mul, ← Units.val_mul, ← e, mul_one, ← zpow_add₀ (B.Voc_unif_ne_zero V ht), ← neg_add] at this

theorem nonempty_places_of_isFunField (hF : B.IsFunField ka K) (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) : Nonempty (P ka K) := by
  by_contra H
  obtain ⟨x, hx, -⟩ := hF.2.1
  have e : B.LSp (0 : B.HDiv ka K) = ⊤ := eq_top_iff.2 fun y _ => Submodule.subset_span fun V => (H ⟨V⟩).elim
  have h := hB.2.1 0
  rw [e] at h
  have : Module.Finite ka K := Module.Finite.equiv Submodule.topEquiv
  exact hx (IsAlgebraic.of_finite ka x)

theorem nonempty_equiv_rational_stabilizer [Nonempty (P ka K)] (N : B.HDiv ka K) (g : Fam ka K k) :
    Nonempty ({γ // IsInPrincipalCongruenceLevel N (g⁻¹ * cst γ * g)} ≃ DoubleCosetMass.DoubleCosetStabilizer (cG ka ⊤) (AdelicCongruenceSubgroup k N) g) := by
  refine ⟨Equiv.ofBijective (fun γ => ⟨⟨cst γ.1, (mem_constantFamilies_iff _).2 ⟨_, rfl⟩⟩, (mem_congruenceSubgroup_iff_level _ _).2 γ.2⟩) ⟨fun a b e => ?_, ?_⟩⟩
  · exact Subtype.ext (congrFun (congrArg (fun x => x.1.1) e) (Classical.arbitrary _))
  · rintro ⟨⟨x, hx⟩, h⟩
    obtain ⟨γ, rfl⟩ := (mem_constantFamilies_iff _).1 hx
    exact ⟨⟨γ, (mem_congruenceSubgroup_iff_level _ _).1 h⟩, rfl⟩

theorem isAdelicFamily_const_and_isDeg_zero (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) (γ) : IsAdelicFamily (cst γ : Fam ka K k) ∧ IsDeg (cst γ : Fam ka K k) 0 := by
  have h1 : ∀ x : K, {V : P ka K | x ∉ V.1}.Finite := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨D, hD⟩ := hB.2.2.2.2.1 x hx
    refine D.support.finite_toSet.subset fun V hV => by_contra fun H => hV ?_
    obtain ⟨t, ht⟩ := hB.1 V
    rw [← V.1.valuation_le_one_iff, hD V t ht, Finsupp.notMem_support_iff.1 H, zpow_zero]
  constructor
  · refine (Set.finite_iUnion fun p : Fin k × Fin k => (h1 ((γ.val - 1) p.1 p.2)).union (h1 ((γ⁻¹.val - 1) p.1 p.2))).subset
      fun V hV => by_contra fun H => hV (mem_Kx_of_sub_one_mem (fun a b => by_contra fun q => H ?_) fun a b => by_contra fun q => H ?_)
    exacts [Set.mem_iUnion.2 ⟨(a, b), Or.inl q⟩, Set.mem_iUnion.2 ⟨(a, b), Or.inr q⟩]
  · obtain ⟨D, hD⟩ := hB.2.2.2.2.1 _ γ.det_ne_zero
    exact ⟨D, hB.2.2.2.2.2.1 _ D γ.det_ne_zero hD, hD⟩

theorem adelic_group_properties_holds : G0 := by
  intro ka K Om _ _ _ _ gen K0 om ψ k fr
  have := fr.1
  have hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K := FunctionFieldLFunctionRoots.base_holds ka K fr.2.1
  have := nonempty_places_of_isFunField fr.2.1 hB
  refine ⟨fun g h hg hh => ⟨adelic_mul hg (adelic_inv hh), ?_, fun d e a b => ?_⟩, isAdelicFamily_const_and_isDeg_zero hB, fun N hN =>
    ⟨mem_congruenceSubgroup_iff_level N, relIndex_adelicCongruenceSubgroup_ne_zero hB hN, fun g hg => ⟨?_, exists_level_conj_mem hB hN hg⟩, fun d f au => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨D, hD⟩ := hB.2.2.2.2.2.2.2.2 ⟨_, detFamily_mem_ideles hg⟩
    refine ⟨D.deg, ⟨D, rfl, hD⟩, ?_⟩
    rintro _ ⟨D', rfl, hD'⟩
    congr 1
    ext V
    obtain ⟨t, ht⟩ := hB.1 V
    exact (strictAnti_valuation_zpow_of_isUnif ht).injective ((hD' V t ht).symm.trans (hD V t ht))
  · rw [sub_eq_add_neg]; exact isDeg_mul_add₂ a (isDeg_inv b)
  · have := finite_rational_stabilizer hB N hg
    exact Finite.of_equiv _ (nonempty_equiv_rational_stabilizer N g).some
  · have key : ∀ (g : Fam ka K k), ∀ x ∈ cG ka ⊤, ∀ h ∈ AdelicCongruenceSubgroup k N, IsAdelicFamily g ∧ IsDeg g d → IsAdelicFamily (x * g * h) ∧ IsDeg (x * g * h) d := by
      intro g x hx h hh a
      obtain ⟨γ, rfl⟩ := (mem_constantFamilies_iff _).1 hx
      have hh := (mem_congruenceSubgroup_iff_level _ _).1 hh
      exact ⟨adelic_mul (adelic_mul (isAdelicFamily_const_and_isDeg_zero hB γ).1 a.1) (ad_of_forall_mem_Kx fun V => (hh V).1), by
        simpa only [zero_add, add_zero] using isDeg_mul_add₂ (isDeg_mul_add₂ (isAdelicFamily_const_and_isDeg_zero hB γ).2 a.2) (isDeg_zero_of_kn hh)⟩
    intro g x hx h hh
    unfold cut
    by_cases a : IsAdelicFamily g ∧ IsDeg g d
    · rw [if_pos a, if_pos (key g x hx h hh a)]
      obtain ⟨γ, rfl⟩ := (mem_constantFamilies_iff _).1 hx
      exact au.2 g a.1 γ trivial h ((mem_congruenceSubgroup_iff_level _ _).1 hh)
    · rw [if_neg a, if_neg]
      intro b
      have := key _ _ (inv_mem hx) _ (inv_mem hh) b
      rw [show x⁻¹ * (x * g * h) * h⁻¹ = g by group] at this
      exact a this
  · have e : (fun g g' : Fam ka K k => ∃ γ h, IsInPrincipalCongruenceLevel N h ∧ g' = cst γ * g * h) =
        fun g g' => ∃ γ ∈ cG ka ⊤, ∃ h ∈ AdelicCongruenceSubgroup k N, g' = γ * g * h := by
      funext g g'
      refine propext ⟨fun ⟨γ, h, a, b⟩ => ⟨_, (mem_constantFamilies_iff _).2 ⟨γ, rfl⟩, h, (mem_congruenceSubgroup_iff_level _ _).2 a, b⟩, fun ⟨x, hx, h, a, b⟩ => ?_⟩
      obtain ⟨γ, rfl⟩ := (mem_constantFamilies_iff _).1 hx
      exact ⟨γ, h, (mem_congruenceSubgroup_iff_level _ _).1 a, b⟩
    refine Eq.trans ?_ (congrArg (fun r : Fam ka K k → Fam ka K k → Prop => ∑ᶠ c : Quot r,
      cut d f (Quot.out c) / (Nat.card (DoubleCosetMass.DoubleCosetStabilizer (cG ka ⊤) (AdelicCongruenceSubgroup k N) (Quot.out c)) : Om)) e)
    refine finsum_congr fun c => ?_
    rw [finsum_eq_if, Nat.card_congr (nonempty_equiv_rational_stabilizer N _).some]
    unfold cut
    split_ifs
    exacts [rfl, (zero_div _).symm]
end PadicSections.G.FunctionFieldLanglands.B2
