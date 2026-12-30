import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTrace.IntegralMatrixReduction
import Gln.Functoriality.SmallRank.TraceFormula.SlopeMatrices.ParahoricMatrices
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace L2
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]
theorem mv_mul (g h : GLw w N) (v : LocalColumnVectors w N) : mv (g * h) v = mv g (mv h v) := by
  simp [mv_apply, Units.val_mul, Matrix.mulVec_mulVec]
theorem subspace_eq_of_lattice_le_of_rank_eq {S S' : ResidueSubspace w N} (h : TranslatedStandardLattice (gS S) ≤ TranslatedStandardLattice (gS S')) (e : rk S = rk S') : S = S' := by
  refine eq_of_le (fun s hs => ?_) e
  set v : LocalColumnVectors w N := fun j => ((CC.pw w)⁻¹).val * lv s j with hv
  have hsc : ∀ j, sc v j = lv s j := fun j => by
    show (CC.pw w).val * (((CC.pw w)⁻¹).val * lv s j) = _
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have h1 : (fun j => rd (sc v j)) = s := funext fun j => by rw [hsc, rd_lv_apply]
  have h2 : v ∈ TranslatedStandardLattice (gS S) := mem_subspaceLattice_iff.2 ⟨fun j => by rw [hsc]; exact valuation_liftVector_le_one s j, by rw [h1]; exact hs⟩
  have h3 := (mem_subspaceLattice_iff.1 (h h2)).2
  rwa [h1] at h3
theorem uniq {l : Fin N → ℤ} (hl : Antitone l) {i : ℕ} (h1 : 1 ≤ i) (hN : i < N)
    (hj : l ⟨i, hN⟩ < l ⟨i - 1, by omega⟩) {κ κ' : GLw w N} (hκ : κ ∈ KOs w N) (hκ' : κ' ∈ KOs w N)
    {S : ResidueSubspace w N} (hS : rk S = i) {h : GLw w N} (hh : h ∈ CartanDoubleCoset₂ (l - om i))
    (e : κ * UniformizerDiagonal₂ l * κ' = gS S * h) : S = sa κ (StandardFlagSubspace₃ i) := by
  set i0 : Fin N := ⟨i - 1, by omega⟩ with hi0
  set c : ℤ := l i0 - 1 with hc
  have hq := one_lt_residueCard₁₀ w
  have hl' : (l - om i) + om i = l := by simp
  have hg : gS S * h ∈ CartanDoubleCoset₂ l := ⟨κ, hκ, κ', hκ', e.symm⟩
  have hA : ∀ j : Fin N, j.val < i → c ≤ (l - om i : Fin N → ℤ) j := fun j hj' => by
    have : l i0 ≤ l j := hl (show j ≤ i0 from Fin.le_def.2 (by simp [hi0]; omega))
    simp only [Pi.sub_apply, om, hj', if_true]; omega
  have hel : el c l = el c (l - om i) + i := by
    conv_lhs => rw [← hl']
    exact el_add_om_of_forall_le hN.le hA
  have hE : LatticeSumIndex c (gS S * h) = qw w ^ i * LatticeSumIndex c h := by
    rw [Ec_eq_qw_pow_el_of_mem_Ty hg, Ec_eq_qw_pow_el_of_mem_Ty hh, hel, pow_add, mul_comm]
  have hQ := chain1_eq hN.le c S hS h (by rw [Ec_eq_qw_pow_el_of_mem_Ty hg]; exact pow_ne_zero _ (by omega)) hE
  have hL : TranslatedStandardLattice (gS S * h) ⊔ ConstantBox w N c = (Box (l ⊔ fun _ => c)).map (mv κ) := by
    rw [← e, lattice_mul_integral₂ _ hκ', Lt_map, ← Box_sup, AddSubgroup.map_sup, constantBox_map_integral hκ]
  rw [hL] at hQ
  have hle : TranslatedStandardLattice (gS S) ≤ TranslatedStandardLattice (gS (sa κ (StandardFlagSubspace₃ i))) := by
    have e1 : TranslatedStandardLattice (gS (sa κ (StandardFlagSubspace₃ i))) = TranslatedStandardLattice (κ * UniformizerDiagonal₂ (om i)) := by
      have := dS hκ hN.le
      rw [← lattice_mul_integral₂ _ this, mul_inv_cancel_left]
    rw [e1]
    intro v hv
    have m1 : mv (UniformizerPowScalar c) v ∈ TranslatedStandardLattice (gS S * UniformizerPowScalar c) := by
      rw [Lt_comm]; exact AddSubgroup.mem_map_of_mem _ hv
    obtain ⟨u, hu, e2⟩ := hQ m1
    set y := mv κ⁻¹ v with hy
    have e3 : u = mv (UniformizerPowScalar c) y := by
      have := Dl_const_mul_comm c κ⁻¹
      rw [hy, ← mv_mul, this, mv_mul, ← e2, mv_inv]
    have m2 : y ∈ Box ((fun _ => -c) + (l ⊔ fun _ => c)) := by
      have e4 : (UniformizerDiagonal₂ ((fun _ => -c) + (l ⊔ fun _ => c)) : GLw w N) = (UniformizerPowScalar c)⁻¹ * UniformizerDiagonal₂ (l ⊔ fun _ => c) := by
        rw [Dl_add_eq_mul, ← Dl_neg_eq_inv]; rfl
      rw [Box, e4, Lt_map]
      refine ⟨u, hu, ?_⟩
      rw [e3, mv_inv]
    have m3 : y ∈ ConstantBox w N 1 := by
      rw [← constantBox_map_integral (inv_mem hκ)]
      exact AddSubgroup.mem_map_of_mem _ (subspaceLattice_le_constantBox S hv)
    have m4 : y ∈ Box (om i) := mem_box_iff₂.2 fun j => by
      by_cases hj' : j.val < i
      · have := mem_box_iff₂.1 m3 j
        simpa [om, hj'] using this
      · have h2 : l j ≤ l ⟨i, hN⟩ := hl (show (⟨i, hN⟩ : Fin N) ≤ j from Fin.le_def.2 (by simp; omega))
        have h3 := mem_box_iff₂.1 m2 j
        have h4 : (((fun _ => -c) + (l ⊔ fun _ => c) : Fin N → ℤ)) j = 0 := by
          simp only [Pi.add_apply, Pi.sup_apply]
          have : l j ≤ c := by omega
          rw [sup_eq_right.2 this]; ring
        rw [h4] at h3
        simpa [om, hj'] using h3
    rw [Lt_map]
    exact ⟨y, m4, by rw [hy, mv_inv']⟩
  exact subspace_eq_of_lattice_le_of_rank_eq hle (by rw [rk_sa' hκ, rank_standardFlagSubspace hN.le, hS])
theorem ex_S {l : Fin N → ℤ} {i : ℕ} (hN : i ≤ N) {κ κ' : GLw w N} (hκ : κ ∈ KOs w N) (hκ' : κ' ∈ KOs w N) :
    (gS (sa κ (StandardFlagSubspace₃ i)))⁻¹ * (κ * UniformizerDiagonal₂ l * κ') ∈ CartanDoubleCoset₂ (l - om i) := by
  refine ⟨_, dS hκ hN, κ', hκ', ?_⟩
  have : (UniformizerDiagonal₂ l : GLw w N) = UniformizerDiagonal₂ (om i) * UniformizerDiagonal₂ (l - om i) := by rw [← Dl_add_eq_mul]; simp
  rw [this]; group
theorem Pm_mul_val_apply (σ : Equiv.Perm (Fin N)) (M : GLw w N) (i j : Fin N) :
    (PermutationMatrix₂ σ * M : GLw w N).val i j = M.val (σ i) j := by
  rw [Units.val_mul, Matrix.mul_apply]
  simp [permutationMatrix_val]
def ParahoricSwapOrbit (l : Fin N → ℤ) (j : Fin N) : Set (GLw w N) :=
  {g | ∃ p ∈ ParahoricTrace₂.KPw w N, ∃ b ∈ KOs w N, g = p * UniformizerDiagonal₂ (l ∘ Equiv.swap 0 j) * b}
theorem orb {κ : GLw w N} (hκ : κ ∈ KOs w N) {l : Fin N → ℤ} (hl : Antitone l) :
    ∃ j : Fin N, (∀ i : ℕ, va κ⁻¹ e0 ∈ StandardFlagSubspace₃ (w := w) (N := N) i → j.val < i) ∧ κ * UniformizerDiagonal₂ l ∈ ParahoricSwapOrbit (w := w) l j := by
  set u : LocalColumnVectors w N := fun m => (κ⁻¹).val m 0 with hu
  have hui : ∀ m, Valued.v (u m) ≤ 1 := fun m => K_int' hκ m 0
  have hex : ∃ m, Valued.v (u m) = 1 := by
    by_contra hc
    have hc' : ∀ m, Valued.v (u m) < 1 := fun m => lt_of_le_of_ne (hui m) fun e => hc ⟨m, e⟩
    have e : (κ.val * (κ⁻¹).val) 0 0 = 1 := by rw [← Units.val_mul, mul_inv_cancel]; simp
    rw [Matrix.mul_apply] at e
    have : Valued.v (∑ m, κ.val 0 m * (κ⁻¹).val m 0) < 1 := Valuation.map_sum_lt _ one_ne_zero fun m _ => by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (K_int hκ 0 m)) (hc' m)
    rw [e] at this
    simp at this
  have hne : (Finset.univ.filter fun m => Valued.v (u m) = 1).Nonempty := by
    obtain ⟨m, hm⟩ := hex
    exact ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩⟩
  set j := (Finset.univ.filter fun m => Valued.v (u m) = 1).max' hne with hjdef
  have hj : Valued.v (u j) = 1 := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
  have hmax : ∀ m, Valued.v (u m) = 1 → m ≤ j := fun m hm =>
    Finset.le_max' (Finset.univ.filter fun m => Valued.v (u m) = 1) m (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩)
  refine ⟨j, fun i hi => ?_, ?_⟩
  · by_contra hc
    have e1 := hi j (not_lt.1 hc)
    simp only [va, e0, Matrix.mulVec_single_one] at e1
    have := (reduction_eq_zero_iff₂ (hui j)).1 e1
    rw [show Valued.v ((κ⁻¹).val j 0) = Valued.v (u j) from rfl, hj] at this
    exact lt_irrefl _ this
  set σ := Equiv.swap 0 j with hσ
  set l' := l ∘ σ with hl'
  set u' : LocalColumnVectors w N := fun m => u (σ m) with hu'
  have hu0 : Valued.v (u' 0) = 1 := by simp [hu', hσ, hj]
  have hu0' : u' 0 ≠ 0 := fun e => by simp [e] at hu0
  set c : LocalColumnVectors w N := fun m => if m ≠ 0 ∧ Valued.v (u' m) = 1 then u' m / u' 0 else 0 with hc
  have hci : ∀ m, Valued.v (c m) ≤ 1 := fun m => by
    simp only [hc]
    split_ifs with e
    · simp [map_div₀, e.2, hu0]
    · simp
  have hκ1 : κ * (PermutationMatrix₂ σ)⁻¹ ∈ KOs w N := mul_mem hκ (inv_mem (permMatrix_mem_KOs σ))
  have hκ2 : κ * (PermutationMatrix₂ σ)⁻¹ * FirstColumnUnipotent c ∈ KOs w N := mul_mem hκ1 (Ln_mem_KOs_of_valuation_le_one hci)
  have hcol : ∀ m, (((κ * (PermutationMatrix₂ σ)⁻¹ * FirstColumnUnipotent c)⁻¹ : GLw w N)).val m 0 = (FirstColumnUnipotent (-c) * (PermutationMatrix₂ σ * κ⁻¹) : GLw w N).val m 0 := fun m => by
    rw [show ((κ * (PermutationMatrix₂ σ)⁻¹ * FirstColumnUnipotent c)⁻¹ : GLw w N) = FirstColumnUnipotent (-c) * (PermutationMatrix₂ σ * κ⁻¹) by rw [← Ln_inv_eq_Ln_neg]; group]
  have hP : (κ * (PermutationMatrix₂ σ)⁻¹ * FirstColumnUnipotent c)⁻¹ ∈ ParahoricTrace₂.KPw w N := by
    refine mem_parahoric_iff_stabilizes_line.2 ⟨inv_mem hκ2, (stabilizes_line_iff_valuation_lt_one (inv_mem hκ2)).2 fun m hm => ?_⟩
    rw [hcol, Ln_mul_val_apply_of_ne_zero _ _ _ _ hm, Pm_mul_val_apply, Pm_mul_val_apply]
    show Valued.v (u' m + (-c) m * u' 0) < 1
    by_cases e : Valued.v (u' m) = 1
    · have : c m = u' m / u' 0 := if_pos ⟨hm, e⟩
      have z : u' m + -(u' m / u' 0) * u' 0 = 0 := by rw [neg_mul, div_mul_cancel₀ _ hu0']; ring
      rw [Pi.neg_apply, this, z]; simp
    · have : c m = 0 := if_neg fun h => e h.2
      rw [Pi.neg_apply, this]
      simpa using lt_of_le_of_ne (hui _) e
  have hcK : (UniformizerDiagonal₂ l')⁻¹ * FirstColumnUnipotent (-c) * UniformizerDiagonal₂ l' ∈ KOs w N := by
    refine conj_K (Ln_mem_KOs_of_valuation_le_one fun m => by simpa using hci m) fun a b e => ?_
    have hab : a ≠ b := fun h => by subst h; exact lt_irrefl _ e
    rw [Ln_val_apply, if_neg hab, zero_add]
    split_ifs with h
    · obtain ⟨rfl, ha⟩ := h
      have : c a = 0 := by
        refine if_neg fun h => ?_
        have h1 : σ a ≤ j := hmax _ h.2
        have h2 : l j ≤ l (σ a) := hl h1
        have h3 : l' 0 = l j := by simp [hl', hσ]
        have h4 : l' a = l (σ a) := rfl
        omega
      simp [this]
    · simp
  refine ⟨κ * (PermutationMatrix₂ σ)⁻¹ * FirstColumnUnipotent c, ?_, (UniformizerDiagonal₂ l')⁻¹ * FirstColumnUnipotent (-c) * UniformizerDiagonal₂ l' * PermutationMatrix₂ σ, mul_mem hcK (permMatrix_mem_KOs σ), ?_⟩
  · simpa using inv_mem hP
  · have e1 := permutationMatrix_conj_uniformizerDiagonal (w := w) σ l
    rw [← Ln_inv_eq_Ln_neg]
    rw [← e1]
    group
end L2
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace L2
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}
theorem KOs_mul_mem_Ty {l : Fin N → ℤ} {a g : GLw w N} (ha : a ∈ KOs w N) (h : g ∈ CartanDoubleCoset₂ l) : a * g ∈ CartanDoubleCoset₂ l := by
  obtain ⟨κ, hκ, κ', hκ', rfl⟩ := h
  exact ⟨a * κ, mul_mem ha hκ, κ', hκ', by group⟩
theorem mul_KOs_mem_Ty {l : Fin N → ℤ} {a g : GLw w N} (ha : a ∈ KOs w N) (h : g ∈ CartanDoubleCoset₂ l) : g * a ∈ CartanDoubleCoset₂ l := by
  obtain ⟨κ, hκ, κ', hκ', rfl⟩ := h
  exact ⟨κ, hκ, κ' * a, mul_mem hκ' ha, by group⟩
def CartanTypeIndicator (l : Fin N → ℤ) : GLw w N → ℤ := (CartanDoubleCoset₂ l).indicator 1
theorem finite_cosets_mem_Ty (l : Fin N → ℤ) : {δ : GLw w N ⧸ KOs w N | δ.out ∈ CartanDoubleCoset₂ (w := w) l}.Finite := by
  have ho : IsOpen (KOs w N : Set (GLw w N)) := by rw [LocalHeckeLift.kos_eq]; exact SymplecticTransfer.integralGLSubgroup_open
  have hc : IsCompact (KOs w N : Set (GLw w N)) := by rw [LocalHeckeLift.kos_eq]; exact SymplecticTransfer.integralGLSubgroup_compact
  obtain ⟨J, h1, h2⟩ := exists_isReps (KOs w N) ho hc (UniformizerDiagonal₂ l)
  refine (J.finite_toSet.image (fun x : GLw w N => (x : GLw w N ⧸ KOs w N))).subset fun δ hδ => ?_
  obtain ⟨u, hu, v, hv, e⟩ := hδ
  obtain ⟨j', ⟨hj, hm⟩, -⟩ := h2 u hu v hv
  refine ⟨j', Finset.mem_coe.2 hj, ?_⟩
  show (j' : GLw w N ⧸ KOs w N) = δ
  rw [← QuotientGroup.out_eq' δ, QuotientGroup.eq, e]
  exact hm
theorem hFn_KOs_Tf (l : Fin N → ℤ) : HFn (KOs w N) (CartanTypeIndicator (w := w) l) := by
  refine ⟨fun a ha g => ⟨?_, ?_⟩, ?_⟩
  · have : a * g ∈ CartanDoubleCoset₂ l ↔ g ∈ CartanDoubleCoset₂ l := ⟨fun h => by simpa using KOs_mul_mem_Ty (inv_mem ha) h, KOs_mul_mem_Ty ha⟩
    simp only [CartanTypeIndicator, Set.indicator, this, Pi.one_apply]
  · have : g * a ∈ CartanDoubleCoset₂ l ↔ g ∈ CartanDoubleCoset₂ l := ⟨fun h => by simpa using mul_KOs_mem_Ty (inv_mem ha) h, mul_KOs_mem_Ty ha⟩
    simp only [CartanTypeIndicator, Set.indicator, this, Pi.one_apply]
  · refine (finite_cosets_mem_Ty l).subset fun δ h => ?_
    by_contra x
    exact h (show CartanTypeIndicator l δ.out = 0 from Set.indicator_of_notMem (s := CartanDoubleCoset₂ l) x _)
variable {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : GLw w N →* Module.End ℂ V)
theorem hecke_left_translate {Γ : Type} [Group Γ] {K : Subgroup Γ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Γ →* Module.End ℂ V) {T : Γ → ℤ} (hT : HFn K T) {x : V} (hx : x ∈ subgroupFixedVectors K ρ) (γ : Γ) :
    hk K ρ (fun g => T (γ⁻¹ * g)) x = ρ γ (hk K ρ T x) := by
  rw [Hk.hk_apply_eq_sum_of_support_subset _ ((Hk.sup hT).image (γ • ·)) (fun η h => by
    by_contra h'; exact h (Hk.mem_img hT γ η h')), Hk.shift hT hx γ _ subset_rfl, Hk.hk_eq hT,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [LinearMap.smul_apply, map_zsmul, map_mul, Module.End.mul_apply]
theorem hecke_finset_sum {Γ : Type} [Group Γ] {K : Subgroup Γ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Γ →* Module.End ℂ V) {ι : Type} (I : Finset ι) (T : ι → Γ → ℤ)
    (hT : ∀ i ∈ I, {δ : Γ ⧸ K | T i δ.out ≠ 0}.Finite) (x : V) :
    hk K ρ (fun g => ∑ i ∈ I, T i g) x = ∑ i ∈ I, hk K ρ (T i) x := by
  set A : Finset (Γ ⧸ K) := (I.attach.biUnion fun i => (hT i.1 i.2).toFinset) with hA
  have hz : ∀ i ∈ I, ∀ δ ∉ A, T i δ.out = 0 := fun i hi δ h => by
    by_contra h'
    exact h (Finset.mem_biUnion.2 ⟨⟨i, hi⟩, Finset.mem_attach _ _, (Set.Finite.mem_toFinset _).2 h'⟩)
  rw [Hk.hk_apply_eq_sum_of_support_subset _ A fun δ h => Finset.sum_eq_zero fun i hi => hz i hi δ h]
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi => (Hk.hk_apply_eq_sum_of_support_subset _ A (hz i hi) x).symm
variable [NeZero N]
theorem Or_rep {l : Fin N → ℤ} {j : Fin N} {g : GLw w N} (h : g ∈ ParahoricSwapOrbit (w := w) l j) :
    ∃ p ∈ ParahoricTrace₂.KPw w N, ∃ κ' ∈ KOs w N, g = (p * PermutationMatrix₂ (Equiv.swap 0 j)) * UniformizerDiagonal₂ l * κ' := by
  obtain ⟨p, hp, b, hb, rfl⟩ := h
  refine ⟨p, hp, (PermutationMatrix₂ (Equiv.swap 0 j))⁻¹ * b, mul_mem (inv_mem (permMatrix_mem_KOs _)) hb, ?_⟩
  rw [← permutationMatrix_conj_uniformizerDiagonal]; group
theorem type_of_mem_parahoricSwapOrbit {l : Fin N → ℤ} {j : Fin N} {g : GLw w N} (h : g ∈ ParahoricSwapOrbit (w := w) l j) : g ∈ CartanDoubleCoset₂ l := by
  obtain ⟨p, hp, κ', hκ', e⟩ := Or_rep h
  exact ⟨_, mul_mem (parahoric_le_integral₂ hp) (permMatrix_mem_KOs _), κ', hκ', e⟩
theorem exists_mem_Or_of_mem_Ty {l : Fin N → ℤ} (hl : Antitone l) {g : GLw w N} (h : g ∈ CartanDoubleCoset₂ l) : ∃ j, g ∈ ParahoricSwapOrbit (w := w) l j := by
  obtain ⟨κ, hκ, κ', hκ', rfl⟩ := h
  obtain ⟨j, -, p, hp, b, hb, e⟩ := orb hκ hl
  exact ⟨j, p, hp, b * κ', mul_mem hb hκ', by rw [e]; group⟩
theorem E1_le {T : ResidueSubspace w N} : StandardFlagSubspace₃ 1 ≤ T ↔ e0 ∈ T := by
  refine ⟨fun h => h e0_mem, fun h s hs => ?_⟩
  rw [E1_eq hs]; exact T.smul_mem _ h
theorem standardFlag_le_action_iff {p : GLw w N} (hp : p ∈ ParahoricTrace₂.KPw w N) (T : ResidueSubspace w N) : StandardFlagSubspace₃ 1 ≤ sa p T ↔ StandardFlagSubspace₃ 1 ≤ T := by
  constructor
  · intro h
    have := sa_mono (g := p⁻¹) h
    rwa [sa_inv (parahoric_le_integral₂ hp), parahoric_smul_line_eq (inv_mem hp)] at this
  · intro h
    have := sa_mono (g := p) h
    rwa [parahoric_smul_line_eq hp] at this
theorem Ei_one_le_sa_Pm_Ei_iff (σ : Equiv.Perm (Fin N)) (i : ℕ) : StandardFlagSubspace₃ 1 ≤ sa (PermutationMatrix₂ σ : GLw w N) (StandardFlagSubspace₃ i) ↔ (σ 0).val < i := by
  rw [E1_le, mem_sa (permMatrix_mem_KOs σ), mem_standardFlagSubspace]
  have e : ∀ m, va (PermutationMatrix₂ σ : GLw w N)⁻¹ e0 m = if m = σ 0 then 1 else 0 := fun m => by
    simp only [va, e0, Matrix.mulVec_single_one]
    show rd (((PermutationMatrix₂ σ : GLw w N)⁻¹).val m 0) = _
    rw [permMatrix_inv_apply₂]
    split_ifs <;> simp [reduction_one₂, reduction_zero₃]
  simp_rw [e]
  constructor
  · intro h
    by_contra hc
    have := h (σ 0) (not_lt.1 hc)
    simp at this
  · intro h m hm
    rw [if_neg]
    rintro rfl
    omega
theorem crit {l : Fin N → ℤ} (hl : Antitone l) {i : ℕ} (h1 : 1 ≤ i) (hN : i < N)
    (hj : l ⟨i, hN⟩ < l ⟨i - 1, by omega⟩) {κ κ' : GLw w N} (hκ : κ ∈ KOs w N) (hκ' : κ' ∈ KOs w N)
    {j : Fin N} (h : κ * UniformizerDiagonal₂ l * κ' ∈ ParahoricSwapOrbit (w := w) l j) : StandardFlagSubspace₃ 1 ≤ sa κ (StandardFlagSubspace₃ i) ↔ j.val < i := by
  obtain ⟨p, hp, b, hb, e⟩ := Or_rep h
  have hs := ex_S (l := l) hN.le hκ hκ'
  have hr : rk (sa κ (StandardFlagSubspace₃ i)) = i := (rk_sa' hκ _).trans (rank_standardFlagSubspace hN.le)
  have hu := uniq hl h1 hN hj (mul_mem (parahoric_le_integral₂ hp) (permMatrix_mem_KOs _)) hb hr hs (by rw [← e]; group)
  rw [hu, sa_mul (parahoric_le_integral₂ hp) (permMatrix_mem_KOs _), standardFlag_le_action_iff hp, Ei_one_le_sa_Pm_Ei_iff]
  simp
theorem jump_iff {l : Fin N → ℤ} (hl : Antitone l) {i : ℕ} (h1 : 1 ≤ i) (hN : i < N)
    (hj : l ⟨i, hN⟩ < l ⟨i - 1, by omega⟩) (j : Fin N) : j.val < i ↔ l ⟨i - 1, by omega⟩ ≤ l j := by
  constructor
  · intro h
    exact hl (Fin.le_def.2 (by simp; omega))
  · intro h
    by_contra hc
    have : l j ≤ l ⟨i, hN⟩ := hl (Fin.le_def.2 (by simp; omega))
    omega
theorem Or_eq {l : Fin N → ℤ} {j j' : Fin N} (e : l j = l j') {g : GLw w N} (h : g ∈ ParahoricSwapOrbit (w := w) l j) :
    g ∈ ParahoricSwapOrbit (w := w) l j' := by
  by_cases ej : j = j'
  · subst ej; exact h
  have hs : ∀ {a : Fin N}, l 0 = l a → l ∘ Equiv.swap 0 a = l := fun {a} e => by
    funext m
    simp only [Function.comp, Equiv.swap_apply_def]
    split_ifs with c1 c2
    · rw [c1, e]
    · rw [c2, e]
    · rfl
  obtain ⟨p, hp, b, hb, rfl⟩ := h
  by_cases h0 : j = 0
  · subst h0
    have := hs e
    refine ⟨p, hp, b, hb, ?_⟩
    rw [this, Equiv.swap_self]; rfl
  by_cases h0' : j' = 0
  · subst h0'
    have := hs e.symm
    refine ⟨p, hp, b, hb, ?_⟩
    rw [this, Equiv.swap_self]; rfl
  have hπ : (PermutationMatrix₂ (Equiv.swap j j') : GLw w N) ∈ ParahoricTrace₂.KPw w N := by
    refine mem_parahoric_iff_stabilizes_line.2 ⟨permMatrix_mem_KOs _, (stabilizes_line_iff_valuation_lt_one (permMatrix_mem_KOs _)).2 fun i hi => ?_⟩
    rw [permutationMatrix_val, if_neg]
    · simp
    · intro c
      have : i = Equiv.swap j j' 0 := by rw [← c]; simp
      rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm h0) (Ne.symm h0')] at this
      exact hi this
  have hd : (l ∘ Equiv.swap 0 j) ∘ Equiv.swap j j' = l ∘ Equiv.swap 0 j' := by
    funext m
    simp only [Function.comp]
    by_cases m1 : m = j
    · subst m1
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h0' (Ne.symm ej),
        Equiv.swap_apply_of_ne_of_ne h0 ej, e]
    by_cases m2 : m = j'
    · subst m2
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right]
    by_cases m3 : m = 0
    · subst m3
      rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm h0) (Ne.symm h0'), Equiv.swap_apply_left, Equiv.swap_apply_left, e]
    · rw [Equiv.swap_apply_of_ne_of_ne m1 m2, Equiv.swap_apply_of_ne_of_ne m3 m1, Equiv.swap_apply_of_ne_of_ne m3 m2]
  have c1 : (UniformizerDiagonal₂ (l ∘ Equiv.swap 0 j') : GLw w N) =
      PermutationMatrix₂ (Equiv.swap j j') * UniformizerDiagonal₂ (l ∘ Equiv.swap 0 j) * (PermutationMatrix₂ (Equiv.swap j j'))⁻¹ := by rw [permutationMatrix_conj_uniformizerDiagonal, hd]
  refine ⟨p * (PermutationMatrix₂ (Equiv.swap j j'))⁻¹, mul_mem hp (inv_mem hπ), PermutationMatrix₂ (Equiv.swap j j') * b, mul_mem (permMatrix_mem_KOs _) hb, ?_⟩
  rw [c1]; group
end L2
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace L2
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}
theorem el_eq_el_add_one_add_card (c : ℤ) (l : Fin N → ℤ) :
    el c l = el (c + 1) l + (Finset.univ.filter fun j => c < l j).card := by
  rw [Finset.card_filter]
  unfold el
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> omega
theorem down_eq {s s' : Finset (Fin N)} (h : ∀ x ∈ s, ∀ y, y ≤ x → y ∈ s) (h' : ∀ x ∈ s', ∀ y, y ≤ x → y ∈ s')
    (e : s.card = s'.card) : s = s' := by
  by_cases hs : s ⊆ s'
  · exact Finset.eq_of_subset_of_card_le hs e.ge
  · obtain ⟨x, hx, hx'⟩ := Finset.not_subset.1 hs
    refine (Finset.eq_of_subset_of_card_le (fun y hy => ?_) e.le).symm
    by_cases c : x ≤ y
    · exact absurd (h' y hy x c) hx'
    · exact h x hx y (not_le.1 c).le
theorem eq_of_antitone_of_excessSum_eq {l l' : Fin N → ℤ} (hl : Antitone l) (hl' : Antitone l') (h0 : ∀ j, 0 ≤ l j) (h0' : ∀ j, 0 ≤ l' j)
    (he : ∀ c : ℕ, el (c : ℤ) l = el (c : ℤ) l') : l = l' := by
  have hs : ∀ c : ℕ, ∀ j, ((c : ℤ) < l j ↔ (c : ℤ) < l' j) := fun c j => by
    have e1 := el_eq_el_add_one_add_card (c : ℤ) l
    have e2 := el_eq_el_add_one_add_card (c : ℤ) l'
    rw [he c, show ((c : ℤ) + 1) = ((c + 1 : ℕ) : ℤ) by push_cast; rfl, he (c + 1)] at e1
    rw [show ((c : ℤ) + 1) = ((c + 1 : ℕ) : ℤ) by push_cast; rfl] at e2
    have e3 : (Finset.univ.filter fun j => (c : ℤ) < l j).card = (Finset.univ.filter fun j => (c : ℤ) < l' j).card := by omega
    have := down_eq (s := Finset.univ.filter fun j => (c : ℤ) < l j) (s' := Finset.univ.filter fun j => (c : ℤ) < l' j)
      (fun x hx y hy => Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.1 hx).2 (hl hy)⟩)
      (fun x hx y hy => Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.1 hx).2 (hl' hy)⟩) e3
    have m := Finset.ext_iff.1 this j
    simpa using m
  funext j
  by_contra hc
  rcases lt_or_gt_of_ne hc with h | h
  · have := (hs (l j).toNat j).2 (by have := h0 j; omega)
    have := h0 j
    omega
  · have := (hs (l' j).toNat j).1 (by have := h0' j; omega)
    have := h0' j
    omega
def ms (C : ℕ) (l : Fin N → ℤ) : ℕ := ∑ c ∈ Finset.range C, el (c : ℤ) l
theorem excessSum_eq_zero_of_le {C : ℕ} {l : Fin N → ℤ} (h : ∀ j, l j ≤ C) {c : ℕ} (hc : C ≤ c) : el (c : ℤ) l = 0 :=
  Finset.sum_eq_zero fun j _ => by have := h j; omega
theorem ms_lt_ms_of_el_le_of_ne {C : ℕ} {l l' : Fin N → ℤ} (hl : Antitone l) (hl' : Antitone l') (h0 : ∀ j, 0 ≤ l j)
    (h0' : ∀ j, 0 ≤ l' j) (hC : ∀ j, l j ≤ C) (hle : ∀ c : ℤ, el c l' ≤ el c l) (ne : l' ≠ l) :
    ms C l' < ms C l := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, el (c : ℤ) l' ≠ el (c : ℤ) l := by
    by_contra h
    push Not at h
    exact ne (eq_of_antitone_of_excessSum_eq hl' hl h0' h0 h)
  have hcC : c < C := by
    by_contra h
    have e1 := excessSum_eq_zero_of_le hC (not_lt.1 h)
    have e2 := hle c
    omega
  exact Finset.sum_lt_sum (fun c _ => hle _) ⟨c, Finset.mem_range.2 hcC, lt_of_le_of_ne (hle _) hc⟩
theorem le_bound_of_el_le_el {C : ℕ} {l l' : Fin N → ℤ} (hC : ∀ j, l j ≤ C) (hle : ∀ c : ℤ, el c l' ≤ el c l) :
    ∀ j, l' j ≤ C := by
  intro j
  have h1 := hle C
  rw [excessSum_eq_zero_of_le hC le_rfl] at h1
  have := (Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 h1)) j (Finset.mem_univ _)
  omega
theorem intM_Dl_of_nonpos {a : Fin N → ℤ} (h : ∀ j, a j ≤ 0) : IsIntegralLocalMatrix₂ (UniformizerDiagonal₂ a : GLw w N).val := fun i j => by
  rw [uniformizerDiagonal_val, Matrix.diagonal_apply]
  split_ifs with e
  · rw [valuation_uniformizer_zpow_neg, ← WithZero.exp_zero, WithZero.exp_le_exp]
    exact h i
  · simp
theorem nonneg_of_mem_Ty_of_intM_inv {l : Fin N → ℤ} {g : GLw w N} (h : g ∈ CartanDoubleCoset₂ l) (hg : IsIntegralLocalMatrix₂ (g⁻¹).val) (j : Fin N) : 0 ≤ l j := by
  obtain ⟨κ, hκ, κ', hκ', rfl⟩ := h
  have h1 : IsIntegralLocalMatrix₂ ((UniformizerDiagonal₂ (-l) : GLw w N)).val := by
    have e : (UniformizerDiagonal₂ (-l) : GLw w N) = κ' * (κ * UniformizerDiagonal₂ l * κ')⁻¹ * κ := by rw [Dl_neg_eq_inv]; group
    rw [e, Units.val_mul, Units.val_mul]
    exact int_mul (int_mul (K_int hκ') hg) (K_int hκ)
  have h2 := h1 j j
  rw [uniformizerDiagonal_val, Matrix.diagonal_apply_eq, valuation_uniformizer_zpow_neg, ← WithZero.exp_zero, WithZero.exp_le_exp] at h2
  simpa using h2
theorem intM_gS_inv (S : ResidueSubspace w N) : IsIntegralLocalMatrix₂ ((gS S)⁻¹).val := by
  have e : ((gS S)⁻¹ : GLw w N) = UniformizerDiagonal₂ (-om (rk S)) * (kp S)⁻¹ := by rw [gS, Dl_neg_eq_inv]; group
  rw [e, Units.val_mul]
  refine int_mul (intM_Dl_of_nonpos fun j => ?_) (K_int' (kp_mem_KOs S))
  simp only [Pi.neg_apply, om]; split_ifs <;> omega
theorem inv_int_mul {g h : GLw w N} (hg : IsIntegralLocalMatrix₂ (g⁻¹).val) (hh : IsIntegralLocalMatrix₂ (h⁻¹).val) : IsIntegralLocalMatrix₂ ((g * h)⁻¹).val := by
  rw [_root_.mul_inv_rev, Units.val_mul]; exact int_mul hh hg
theorem cartan (g : GLw w N) : ∃ l : Fin N → ℤ, Antitone l ∧ g ∈ CartanDoubleCoset₂ (w := w) l := by
  obtain ⟨k, hk, t, k', hk', e⟩ := LocalHarmonicAnalysis.GelfandKazhdan.cartan_GL (v := w) g
  rw [← LocalHeckeLift.kos_eq] at hk hk'
  have hne : ∀ j, Valued.v (t j).val ≠ 0 := fun j => (Valuation.ne_zero_iff _).2 (t j).ne_zero
  set b : Fin N → ℤ := fun j => WithZero.log (Valued.v (t j).val) with hb
  have hv : ∀ j, Valued.v (t j).val = WithZero.exp (b j) := fun j => (WithZero.exp_log (hne j)).symm
  set u : Fin N → (Ew E w)ˣ := fun j => t j * (CC.pw w) ^ (b j) with hu
  have huv : ∀ j, Valued.v (u j).val = 1 := fun j => by
    have := valuation_uniformizer_zpow_neg (w := w) (-(b j))
    rw [neg_neg] at this
    simp only [hu, Units.val_mul, map_mul, hv, this]
    rw [← WithZero.exp_add]; simp
  have hdgu : (SymplecticTransfer.dg u : GLw w N) ∈ KOs w N := by
    have hval : (SymplecticTransfer.dg u : GLw w N).val = diagonal fun j => (u j).val := rfl
    refine mem_K_of (fun i j => ?_) ?_
    · rw [hval, Matrix.diagonal_apply]
      split_ifs
      · exact (huv i).le
      · simp
    · rw [hval, Matrix.det_diagonal, map_prod]
      exact Finset.prod_eq_one fun j _ => huv j
  have hdg : (SymplecticTransfer.dg t : GLw w N) = UniformizerDiagonal₂ b * SymplecticTransfer.dg u := by
    refine Units.ext ?_
    rw [Units.val_mul, uniformizerDiagonal_val]
    show diagonal _ = _ * diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext j
    rw [← Units.val_mul]
    simp [hu, mul_comm]
  set σ := Tuple.sort (-b) with hσ
  refine ⟨b ∘ σ, fun x y hxy => ?_, ?_⟩
  · have := Tuple.monotone_sort (-b) hxy
    simpa using this
  · refine ⟨k * (PermutationMatrix₂ σ)⁻¹, mul_mem hk (inv_mem (permMatrix_mem_KOs σ)), PermutationMatrix₂ σ * SymplecticTransfer.dg u * k',
      mul_mem (mul_mem (permMatrix_mem_KOs σ) hdgu) hk', ?_⟩
    rw [e, hdg, ← permutationMatrix_conj_uniformizerDiagonal]; group
end L2
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace L2
section gen
variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Γ →* Module.End ℂ V)
def HasFiniteCosetSupport₄ (K : Subgroup Γ) (T : Γ → ℤ) : Prop := {δ : Γ ⧸ K | T δ.out ≠ 0}.Finite
theorem hecke_add_mul {B B' : Γ → ℤ} (h : HasFiniteCosetSupport₄ K B) (h' : HasFiniteCosetSupport₄ K B') (c : ℤ) (x : V) :
    hk K ρ (fun g => B g + c * B' g) x = hk K ρ B x + c • hk K ρ B' x := by
  set A := h.toFinset ∪ h'.toFinset with hA
  have z1 : ∀ δ ∉ A, B δ.out = 0 := fun δ hδ => by
    by_contra e; exact hδ (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 e))
  have z2 : ∀ δ ∉ A, B' δ.out = 0 := fun δ hδ => by
    by_contra e; exact hδ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 e))
  rw [Hk.hk_apply_eq_sum_of_support_subset _ A fun δ hδ => by simp [z1 δ hδ, z2 δ hδ], Hk.hk_apply_eq_sum_of_support_subset B A z1, Hk.hk_apply_eq_sum_of_support_subset B' A z2,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [add_smul, mul_smul]
theorem hecke_eq_zero_of_forall_eq_zero {B : Γ → ℤ} (h : ∀ g, B g = 0) (x : V) : hk K ρ B x = 0 := by
  rw [Hk.hk_apply_eq_sum_of_support_subset B ∅ fun δ _ => h _]; simp
theorem hk_left_translate_of_right_invariant {T : Γ → ℤ} (hr : ∀ a ∈ K, ∀ g, T (g * a) = T g) (hf : HasFiniteCosetSupport₄ K T) {x : V} (hx : x ∈ subgroupFixedVectors K ρ) (γ : Γ) :
    hk K ρ (fun g => T (γ⁻¹ * g)) x = ρ γ (hk K ρ T x) := by
  have hS : ∀ δ ∉ hf.toFinset, T δ.out = 0 := fun δ hδ => by
    by_contra e; exact hδ ((Set.Finite.mem_toFinset _).2 e)
  have ht : ∀ ε : Γ ⧸ K, T (γ⁻¹ * (γ • ε).out) = T ε.out ∧ ρ (γ • ε).out x = ρ γ (ρ ε.out x) := fun ε => by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul K (γ * ε.out)
    have e : (γ • ε).out = γ * ε.out * (a : Γ) := by rw [Hk.smul_out, ha]
    refine ⟨by rw [e, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, hr a a.2], ?_⟩
    rw [e, Hk.fix_mul hx _ a.2, map_mul, Module.End.mul_apply]
  have hS' : ∀ δ ∉ hf.toFinset.image (γ • ·), T (γ⁻¹ * δ.out) = 0 := fun δ hδ => by
    have h1 := ht (γ⁻¹ • δ)
    rw [smul_inv_smul] at h1
    rw [h1.1]
    exact hS _ fun h2 => hδ (Finset.mem_image.2 ⟨_, h2, smul_inv_smul γ δ⟩)
  rw [Hk.hk_apply_eq_sum_of_support_subset _ _ hS', Finset.sum_image fun _ _ _ _ h => smul_left_cancel γ h, Hk.hk_apply_eq_sum_of_support_subset T _ hS, map_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [(ht ε).1, (ht ε).2, map_zsmul]
theorem FS_left {T : Γ → ℤ} (hr : ∀ a ∈ K, ∀ g, T (g * a) = T g) (hf : HasFiniteCosetSupport₄ K T) (γ : Γ) :
    HasFiniteCosetSupport₄ K fun g => T (γ⁻¹ * g) := by
  refine (hf.toFinset.image (γ • ·)).finite_toSet.subset fun δ hδ => ?_
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨γ⁻¹ • δ, (Set.Finite.mem_toFinset _).2 ?_, smul_inv_smul γ δ⟩)
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul K (γ⁻¹ * δ.out)
  show T (γ⁻¹ • δ).out ≠ 0
  rw [Hk.smul_out, ha, hr a a.2]
  exact hδ
end gen
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]
theorem LR_FS {B : GLw w N → ℤ} (h : ParahoricTrace₂.LR w N B) : HasFiniteCosetSupport₄ (KOs w N) B := h.2.2
theorem LR_add {B B' : GLw w N → ℤ} (h : ParahoricTrace₂.LR w N B) (h' : ParahoricTrace₂.LR w N B') (c : ℤ) :
    ParahoricTrace₂.LR w N fun g => B g + c * B' g := by
  refine ⟨fun a ha g => by show B (a * g) + c * B' (a * g) = _; rw [h.1 a ha, h'.1 a ha],
    fun a ha g => by show B (g * a) + c * B' (g * a) = _; rw [h.2.1 a ha, h'.2.1 a ha], ?_⟩
  refine (h.2.2.union h'.2.2).subset fun δ hδ => ?_
  by_contra hc
  have h1 : B δ.out = 0 := by by_contra e; exact hc (Or.inl e)
  have h2 : B' δ.out = 0 := by by_contra e; exact hc (Or.inr e)
  exact hδ (by simp [h1, h2])
theorem ind_LR {A : Set (GLw w N)} {l : Fin N → ℤ} (hA : A ⊆ CartanDoubleCoset₂ l) (h1 : ∀ p ∈ ParahoricTrace₂.KPw w N, ∀ g ∈ A, p * g ∈ A)
    (h2 : ∀ k ∈ KOs w N, ∀ g ∈ A, g * k ∈ A) : ParahoricTrace₂.LR w N (A.indicator 1) := by
  refine ⟨fun a ha g => ?_, fun a ha g => ?_, ?_⟩
  · have : a * g ∈ A ↔ g ∈ A := ⟨fun h => by simpa using h1 _ (inv_mem ha) _ h, h1 a ha g⟩
    simp only [Set.indicator, this, Pi.one_apply]
  · have : g * a ∈ A ↔ g ∈ A := ⟨fun h => by simpa using h2 _ (inv_mem ha) _ h, h2 a ha g⟩
    simp only [Set.indicator, this, Pi.one_apply]
  · refine (finite_cosets_mem_Ty l).subset fun δ h => hA ?_
    by_contra x
    exact h (Set.indicator_of_notMem x _)
theorem Or_l {l : Fin N → ℤ} {j : Fin N} {p g : GLw w N} (hp : p ∈ ParahoricTrace₂.KPw w N) (h : g ∈ ParahoricSwapOrbit (w := w) l j) :
    p * g ∈ ParahoricSwapOrbit (w := w) l j := by
  obtain ⟨x, hx, b, hb, rfl⟩ := h
  exact ⟨p * x, mul_mem hp hx, b, hb, by group⟩
theorem Or_r {l : Fin N → ℤ} {j : Fin N} {k g : GLw w N} (hk : k ∈ KOs w N) (h : g ∈ ParahoricSwapOrbit (w := w) l j) :
    g * k ∈ ParahoricSwapOrbit (w := w) l j := by
  obtain ⟨x, hx, b, hb, rfl⟩ := h
  exact ⟨x, hx, b * k, mul_mem hb hk, by group⟩
theorem Or_LR (l : Fin N → ℤ) (j : Fin N) : ParahoricTrace₂.LR w N ((ParahoricSwapOrbit (w := w) l j).indicator 1) :=
  ind_LR (fun _ h => type_of_mem_parahoricSwapOrbit h) (fun _ hp _ h => Or_l hp h) (fun _ hk _ h => Or_r hk h)
def ParahoricOrbitsAbove (l : Fin N → ℤ) (a : ℤ) : Set (GLw w N) := {g | ∃ j, a ≤ l j ∧ g ∈ ParahoricSwapOrbit (w := w) l j}
theorem LR_Qs (l : Fin N → ℤ) (a : ℤ) : ParahoricTrace₂.LR w N ((ParahoricOrbitsAbove (w := w) l a).indicator 1) :=
  ind_LR (fun _ ⟨_, _, h⟩ => type_of_mem_parahoricSwapOrbit h) (fun _ hp _ ⟨j, e, h⟩ => ⟨j, e, Or_l hp h⟩)
    (fun _ hk _ ⟨j, e, h⟩ => ⟨j, e, Or_r hk h⟩)
def nF (i : ℕ) (T : GLw w N → ℤ) (g : GLw w N) : ℤ := ∑ S ∈ SubspacesContainingLine w N i, T ((gS S)⁻¹ * g)
theorem nF_LR (i : ℕ) {T : GLw w N → ℤ} (hT : HFn (KOs w N) T) : ParahoricTrace₂.LR w N (nF i T) := by
  have hr : ∀ a ∈ KOs w N, ∀ g, T (g * a) = T g := fun a ha g => (hT.1 a ha g).2
  refine ⟨fun p hp g => ?_, fun a ha g => ?_, ?_⟩
  · have hK := parahoric_le_integral₂ hp
    have e := sum_act (inv_mem hK) i fun S => T ((gS S)⁻¹ * g)
    rw [parahoric_smul_line_eq (inv_mem hp)] at e
    show ∑ S ∈ SubspacesContainingLine w N i, T ((gS S)⁻¹ * (p * g)) = ∑ S ∈ SubspacesContainingLine w N i, T ((gS S)⁻¹ * g)
    conv_rhs => rw [show ∑ S ∈ SubspacesContainingLine w N i, T ((gS S)⁻¹ * g) = ∑ S ∈ (SubspacesOfDim w N i).filter (StandardFlagSubspace₃ 1 ≤ ·), T ((gS S)⁻¹ * g) from rfl, ← e]
    refine Finset.sum_congr rfl fun S _ => ?_
    have h1 := gS_coset_equivariant (inv_mem hK) S
    have e2 : (gS S)⁻¹ * (p * g) = (p⁻¹ * gS S)⁻¹ * gS (sa p⁻¹ S) * ((gS (sa p⁻¹ S))⁻¹ * g) := by group
    rw [e2, (hT.1 _ h1 _).1]
  · exact Finset.sum_congr rfl fun S _ => by rw [← mul_assoc, hr a ha]
  · refine (Set.Finite.biUnion (SubspacesContainingLine w N i).finite_toSet fun S _ =>
      FS_left (K := KOs w N) hr hT.2 (gS S)).subset fun δ hδ => ?_
    obtain ⟨S, hS, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero hδ
    exact Set.mem_biUnion hS e
theorem heckeOperator_transform_eq {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : GLw w N →* Module.End ℂ V) (i : ℕ)
    {T : GLw w N → ℤ} (hT : HFn (KOs w N) T) {x : V} (hx : x ∈ subgroupFixedVectors (KOs w N) ρ) :
    hk (KOs w N) ρ (nF i T) x = fF ρ i (hk (KOs w N) ρ T x) := by
  have hr : ∀ a ∈ KOs w N, ∀ g, T (g * a) = T g := fun a ha g => (hT.1 a ha g).2
  have := hecke_finset_sum (K := KOs w N) ρ (SubspacesContainingLine w N i) (fun S g => T ((gS S)⁻¹ * g))
    (fun S _ => FS_left (K := KOs w N) hr hT.2 (gS S)) x
  rw [show nF i T = fun g => ∑ S ∈ SubspacesContainingLine w N i, T ((gS S)⁻¹ * g) from rfl, this, fF_apply_eq_sum_gS]
  exact Finset.sum_congr rfl fun S _ => hecke_left_translate ρ hT hx _
theorem intM_inv_of_mem_Ty_of_nonneg {l : Fin N → ℤ} (h0 : ∀ j, 0 ≤ l j) {g : GLw w N} (h : g ∈ CartanDoubleCoset₂ l) : IsIntegralLocalMatrix₂ (g⁻¹).val := by
  obtain ⟨κ, hκ, κ', hκ', rfl⟩ := h
  have e : (κ * UniformizerDiagonal₂ l * κ')⁻¹ = κ'⁻¹ * UniformizerDiagonal₂ (-l) * κ⁻¹ := by rw [Dl_neg_eq_inv]; group
  rw [e, Units.val_mul, Units.val_mul]
  exact int_mul (int_mul (K_int' hκ') (intM_Dl_of_nonpos fun j => by have := h0 j; simp; omega)) (K_int' hκ)
theorem card_lt {i : ℕ} (hi : i ≤ N) : (Finset.univ.filter fun j : Fin N => j.val < i).card = i := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun j => if j < i then 1 else 0) N, Finset.sum_boole]
  have : (Finset.range N).filter (· < i) = Finset.range i := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this]; simp
theorem anti_seg {l : Fin N → ℤ} (hl : Antitone l) (a : ℤ) (j : Fin N) :
    a ≤ l j ↔ j.val < (Finset.univ.filter fun m => a ≤ l m).card := by
  set i := (Finset.univ.filter fun m => a ≤ l m).card with hi
  have hN : i ≤ N := by simpa using Finset.card_le_univ (Finset.univ.filter fun m => a ≤ l m)
  have := down_eq (s := Finset.univ.filter fun m => a ≤ l m) (s' := Finset.univ.filter fun m : Fin N => m.val < i)
    (fun x hx y hy => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2.trans (hl hy)⟩)
    (fun x hx y hy => Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_lt (Fin.le_def.1 hy) (Finset.mem_filter.1 hx).2⟩)
    (by rw [card_lt hN])
  have m := Finset.ext_iff.1 this j
  simpa using m
end L2
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace L2
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]
variable {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : GLw w N →* Module.End ℂ V)
def SphericalImageSpan : Submodule ℂ V := ⨆ i : Fin N, (subgroupFixedVectors (KOs w N) ρ).map (fF ρ (i.val + 1))
theorem fF_succ_mem_Wf (i : Fin N) {x : V} (hx : x ∈ subgroupFixedVectors (KOs w N) ρ) : fF ρ (i.val + 1) x ∈ SphericalImageSpan ρ :=
  (le_iSup (fun i : Fin N => (subgroupFixedVectors (KOs w N) ρ).map (fF ρ (i.val + 1))) i) (Submodule.mem_map_of_mem hx)
def RR (B : GLw w N → ℤ) : Prop := ∀ x ∈ subgroupFixedVectors (KOs w N) ρ, hk (KOs w N) ρ B x ∈ SphericalImageSpan ρ
theorem mapsIntoSphericalImageSpan_add {B B' : GLw w N → ℤ} (h : ParahoricTrace₂.LR w N B) (h' : ParahoricTrace₂.LR w N B') (r : RR ρ B) (r' : RR ρ B') (c : ℤ) :
    RR ρ fun g => B g + c * B' g := fun x hx => by
  rw [hecke_add_mul ρ h.2.2 h'.2.2]
  exact Submodule.add_mem _ (r x hx) (Submodule.smul_of_tower_mem _ c (r' x hx))
theorem mapsIntoSphericalImageSpan_zero {B : GLw w N → ℤ} (h : ∀ g, B g = 0) : RR ρ B := fun x _ => by
  rw [hecke_eq_zero_of_forall_eq_zero ρ h]; exact Submodule.zero_mem _
variable {ρ}
theorem indicator_of_mem_cartanDoubleCoset {l : Fin N → ℤ} {g : GLw w N} (h : g ∈ CartanDoubleCoset₂ (w := w) l) : CartanTypeIndicator l g = 1 := Set.indicator_of_mem h _
theorem Tf_apply_of_notMem_Ty {l : Fin N → ℤ} {g : GLw w N} (h : g ∉ CartanDoubleCoset₂ (w := w) l) : CartanTypeIndicator l g = 0 := Set.indicator_of_notMem h _
theorem indicator_of_mem_parahoricOrbitsAbove {l : Fin N → ℤ} {a : ℤ} {g : GLw w N} (h : g ∈ ParahoricOrbitsAbove (w := w) l a) :
    (ParahoricOrbitsAbove (w := w) l a).indicator (1 : GLw w N → ℤ) g = 1 := Set.indicator_of_mem h _
theorem indicator_of_not_mem_parahoricOrbitsAbove {l : Fin N → ℤ} {a : ℤ} {g : GLw w N} (h : g ∉ ParahoricOrbitsAbove (w := w) l a) :
    (ParahoricOrbitsAbove (w := w) l a).indicator (1 : GLw w N → ℤ) g = 0 := Set.indicator_of_notMem h _
theorem Q_R (hsc : ∀ T, HFn (KOs w N) T → ∃ s : ℂ, ∀ x ∈ subgroupFixedVectors (KOs w N) ρ, hk (KOs w N) ρ T x = s • x)
    (hX : ∀ x ∈ subgroupFixedVectors (KOs w N) ρ, x ∈ SphericalImageSpan ρ) {C n : ℕ}
    (IH : ∀ B, ParahoricTrace₂.LR w N B → (∀ g, B g ≠ 0 → ∃ l' : Fin N → ℤ, Antitone l' ∧ (∀ j, 0 ≤ l' j) ∧ (∀ j, l' j ≤ C) ∧
      g ∈ CartanDoubleCoset₂ (w := w) l' ∧ ms C l' < n) → RR ρ B)
    {l : Fin N → ℤ} (hl : Antitone l) (h0 : ∀ j, 0 ≤ l j) (hC : ∀ j, l j ≤ C) (hn : ms C l ≤ n) (a : ℤ) :
    RR ρ ((ParahoricOrbitsAbove (w := w) l a).indicator 1) := by
  set i := (Finset.univ.filter fun m => a ≤ l m).card with hi
  have hseg : ∀ j, a ≤ l j ↔ j.val < i := anti_seg hl a
  have hiN : i ≤ N := by simpa using Finset.card_le_univ (Finset.univ.filter fun m => a ≤ l m)
  rcases Nat.eq_zero_or_pos i with i0 | ipos
  · refine mapsIntoSphericalImageSpan_zero ρ fun g => indicator_of_not_mem_parahoricOrbitsAbove ?_
    rintro ⟨j, e, -⟩
    have := (hseg j).1 e
    omega
  by_cases iN : i = N
  · have e : (ParahoricOrbitsAbove (w := w) l a).indicator (1 : GLw w N → ℤ) = CartanTypeIndicator l := by
      have : ParahoricOrbitsAbove (w := w) l a = CartanDoubleCoset₂ l := by
        ext g
        refine ⟨fun ⟨_, _, h⟩ => type_of_mem_parahoricSwapOrbit h, fun h => ?_⟩
        obtain ⟨j, hj⟩ := exists_mem_Or_of_mem_Ty hl h
        exact ⟨j, (hseg j).2 (by have := j.2; omega), hj⟩
      rw [this]; rfl
    rw [e]
    intro x hx
    obtain ⟨s, hs⟩ := hsc _ (hFn_KOs_Tf l)
    rw [hs x hx]
    exact Submodule.smul_mem _ _ (hX x hx)
  have hN : i < N := lt_of_le_of_ne hiN iN
  have h1 : 1 ≤ i := ipos
  set i0 : Fin N := ⟨i - 1, by omega⟩ with hi0
  have hj : l ⟨i, hN⟩ < l i0 := by
    have a1 := (hseg i0).2 (by simp [hi0]; omega)
    have a2 : ¬ a ≤ l ⟨i, hN⟩ := fun h => by have := (hseg _).1 h; simp at this
    omega
  set μ : Fin N → ℤ := l - om i with hμ
  have hle' : μ + om i = l := by simp [hμ]
  have hμ0 : ∀ j, 0 ≤ μ j := fun j => by
    simp only [hμ, Pi.sub_apply, om]
    split_ifs with e
    · have a1 := (hseg j).2 e
      have a2 : ¬ a ≤ l ⟨i, hN⟩ := fun h => by have := (hseg _).1 h; simp at this
      have a3 := h0 ⟨i, hN⟩
      omega
    · have := h0 j; omega
  have hμa : Antitone μ := fun x y hxy => by
    have hlx : l y ≤ l x := hl hxy
    have hv : x.val ≤ y.val := Fin.le_def.1 hxy
    simp only [hμ, Pi.sub_apply, om]
    by_cases ey : y.val < i
    · rw [if_pos ey, if_pos (by omega)]; omega
    · by_cases ex : x.val < i
      · rw [if_neg ey, if_pos ex]
        have a1 := (hseg x).2 ex
        have a2 : ¬ a ≤ l y := fun h => ey ((hseg y).1 h)
        omega
      · rw [if_neg ey, if_neg ex]; omega
  have hT := hFn_KOs_Tf (w := w) μ
  have nLR := nF_LR (w := w) i hT
  have Rn : RR ρ (nF i (CartanTypeIndicator μ)) := fun x hx => by
    rw [heckeOperator_transform_eq ρ i hT hx]
    obtain ⟨s, hs⟩ := hsc _ hT
    rw [hs x hx, map_smul]
    have := fF_succ_mem_Wf ρ i0 hx
    rw [show i0.val + 1 = i by simp [hi0]; omega] at this
    exact Submodule.smul_mem _ _ this
  have qLR := LR_Qs (w := w) l a
  have key : ∀ g ∈ CartanDoubleCoset₂ (w := w) l, nF i (CartanTypeIndicator μ) g = (ParahoricOrbitsAbove (w := w) l a).indicator 1 g := by
    rintro _ ⟨κ, hκ, κ', hκ', rfl⟩
    set g := κ * UniformizerDiagonal₂ l * κ' with hg
    set S₀ : ResidueSubspace w N := sa κ (StandardFlagSubspace₃ i) with hS₀
    have hr : rk S₀ = i := (rk_sa' hκ _).trans (rank_standardFlagSubspace hN.le)
    have hs : (gS S₀)⁻¹ * g ∈ CartanDoubleCoset₂ μ := ex_S hN.le hκ hκ'
    have e1 : ∀ S ∈ SubspacesContainingLine w N i, CartanTypeIndicator μ ((gS S)⁻¹ * g) = if S = S₀ then 1 else 0 := fun S hS => by
      by_cases e : S = S₀
      · subst e
        rw [if_pos rfl]; exact indicator_of_mem_cartanDoubleCoset hs
      · rw [if_neg e]
        exact Tf_apply_of_notMem_Ty fun h => e (uniq hl h1 hN hj hκ hκ' (mem_subspacesContainingLine.1 hS).1 h (by rw [mul_inv_cancel_left]))
    have e2 : nF i (CartanTypeIndicator μ) g = if S₀ ∈ SubspacesContainingLine w N i then 1 else 0 := by
      rw [nF, Finset.sum_congr rfl e1, Finset.sum_ite_eq']
    have hS0 : S₀ ∈ SubspacesContainingLine w N i ↔ StandardFlagSubspace₃ 1 ≤ S₀ := ⟨fun h => (mem_subspacesContainingLine.1 h).2, fun h => mem_subspacesContainingLine.2 ⟨hr, h⟩⟩
    have hcr : ∀ j', g ∈ ParahoricSwapOrbit (w := w) l j' → (StandardFlagSubspace₃ 1 ≤ S₀ ↔ j'.val < i) := fun j' h => crit hl h1 hN hj hκ hκ' h
    obtain ⟨j, hj'⟩ := exists_mem_Or_of_mem_Ty hl (show g ∈ CartanDoubleCoset₂ l from ⟨κ, hκ, κ', hκ', rfl⟩)
    rw [e2]
    by_cases hE : StandardFlagSubspace₃ 1 ≤ S₀
    · rw [if_pos (hS0.2 hE)]
      exact (indicator_of_mem_parahoricOrbitsAbove ⟨j, (hseg j).2 ((hcr j hj').1 hE), hj'⟩).symm
    · rw [if_neg fun h => hE (hS0.1 h)]
      refine (indicator_of_not_mem_parahoricOrbitsAbove ?_).symm
      rintro ⟨j', e, h⟩
      exact hE ((hcr j' h).2 ((hseg j').1 e))
  have RD := IH _ (LR_add nLR qLR (-1)) fun g hg => by
    have hgT : g ∉ CartanDoubleCoset₂ (w := w) l := fun h => hg (by rw [key g h]; ring)
    have hq : (ParahoricOrbitsAbove (w := w) l a).indicator (1 : GLw w N → ℤ) g = 0 :=
      indicator_of_not_mem_parahoricOrbitsAbove fun hh => by obtain ⟨_, _, h⟩ := hh; exact hgT (type_of_mem_parahoricSwapOrbit h)
    have hne : nF i (CartanTypeIndicator μ) g ≠ 0 := fun e => hg (by rw [e, hq]; ring)
    obtain ⟨S, hS, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hh : (gS S)⁻¹ * g ∈ CartanDoubleCoset₂ μ := by
      by_contra hc
      exact e (Tf_apply_of_notMem_Ty hc)
    have hinv : IsIntegralLocalMatrix₂ (g⁻¹).val := by
      have := inv_int_mul (intM_gS_inv S) (intM_inv_of_mem_Ty_of_nonneg hμ0 hh)
      rwa [mul_inv_cancel_left] at this
    obtain ⟨l', hl', hg'⟩ := cartan g
    have h0' := nonneg_of_mem_Ty_of_intM_inv hg' hinv
    have hle : ∀ c, el c l' ≤ el c l := fun c => by
      have := chain_le hμa h1 hN.le (mem_subspacesContainingLine.1 hS).1 hh (by rwa [mul_inv_cancel_left]) c
      rwa [hle'] at this
    have ne : l' ≠ l := fun e => hgT (e ▸ hg')
    exact ⟨l', hl', h0', le_bound_of_el_le_el hC hle, hg', lt_of_lt_of_le (ms_lt_ms_of_el_le_of_ne hl hl' h0 h0' hC hle ne) hn⟩
  have e3 : (ParahoricOrbitsAbove (w := w) l a).indicator (1 : GLw w N → ℤ) =
      fun g => nF i (CartanTypeIndicator μ) g + (-1) * (nF i (CartanTypeIndicator μ) g + (-1) * (ParahoricOrbitsAbove (w := w) l a).indicator 1 g) := by
    funext g; ring
  rw [e3]
  exact mapsIntoSphericalImageSpan_add ρ nLR (LR_add nLR qLR (-1)) Rn RD (-1)
theorem Or_iff {l : Fin N → ℤ} (hl : Antitone l) {j : Fin N} {g : GLw w N} :
    g ∈ ParahoricSwapOrbit (w := w) l j ↔ g ∈ ParahoricOrbitsAbove (w := w) l (l j) ∧ g ∉ ParahoricOrbitsAbove (w := w) l (l j + 1) := by
  constructor
  · intro h
    refine ⟨⟨j, le_rfl, h⟩, ?_⟩
    rintro ⟨j', e, h'⟩
    set i := (Finset.univ.filter fun m => l j + 1 ≤ l m).card with hi
    have hseg : ∀ m, l j + 1 ≤ l m ↔ m.val < i := anti_seg hl _
    have a1 := (hseg j').1 e
    have a2 : ¬ j.val < i := fun c => by have := (hseg j).2 c; omega
    have hN : i < N := by have := j.2; omega
    have h1 : 1 ≤ i := by omega
    have hj : l ⟨i, hN⟩ < l ⟨i - 1, by omega⟩ := by
      have b1 := (hseg ⟨i - 1, by omega⟩).2 (by simp; omega)
      have b2 : ¬ l j + 1 ≤ l ⟨i, hN⟩ := fun c => by have := (hseg _).1 c; simp at this
      omega
    obtain ⟨κ, hκ, κ', hκ', rfl⟩ := type_of_mem_parahoricSwapOrbit h
    exact a2 ((crit hl h1 hN hj hκ hκ' h).1 ((crit hl h1 hN hj hκ hκ' h').2 a1))
  · rintro ⟨⟨j', e, h⟩, h2⟩
    have : ¬ l j + 1 ≤ l j' := fun c => h2 ⟨j', c, h⟩
    exact Or_eq (by omega) h
end L2
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace L2
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : GLw w N →* Module.End ℂ V}
theorem LR_zero_of {B : GLw w N → ℤ} (h : ParahoricTrace₂.LR w N B) (hz : ∀ δ : GLw w N ⧸ KOs w N, B δ.out = 0) (g : GLw w N) : B g = 0 := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (KOs w N) g
  have := hz (g : GLw w N ⧸ KOs w N)
  rwa [ha, h.2.1 a a.2] at this
theorem dec {Sup : GLw w N → Prop} (hob : ∀ g, Sup g → ∃ O : Set (GLw w N), g ∈ O ∧ ParahoricTrace₂.LR w N (O.indicator 1) ∧
      (∀ B, ParahoricTrace₂.LR w N B → ∀ g' ∈ O, B g' = B g) ∧ RR ρ (O.indicator 1)) (m : ℕ) :
    ∀ B (h : ParahoricTrace₂.LR w N B), (Set.Finite.toFinset h.2.2).card ≤ m → (∀ g, B g ≠ 0 → Sup g) → RR ρ B := by
  induction m with
  | zero =>
    intro B h hc _
    refine mapsIntoSphericalImageSpan_zero ρ (LR_zero_of h fun δ => ?_)
    by_contra e
    have : δ ∈ Set.Finite.toFinset h.2.2 := (Set.Finite.mem_toFinset _).2 e
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)] at this
    simp at this
  | succ m ih =>
    intro B h hc hs
    by_cases hz : ∀ g, B g = 0
    · exact mapsIntoSphericalImageSpan_zero ρ hz
    push Not at hz
    obtain ⟨g₀, hb⟩ := hz
    obtain ⟨O, hO, oLR, hcst', hR⟩ := hob g₀ (hs g₀ hb)
    have hcst := hcst' B h
    have bLR := LR_add h oLR (-(B g₀))
    set B' : GLw w N → ℤ := fun g => B g + (-(B g₀)) * O.indicator 1 g with hB'
    have z1 : ∀ g ∈ O, B' g = 0 := fun g hg => by
      simp only [hB', Set.indicator_of_mem hg, hcst g hg, Pi.one_apply]; ring
    have z2 : ∀ g, g ∉ O → B' g = B g := fun g hg => by
      simp only [hB', Set.indicator_of_notMem hg]; ring
    have hout : ∀ g : GLw w N, ((g : GLw w N ⧸ KOs w N)).out ∈ O ↔ g ∈ O := fun g => by
      obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (KOs w N) g
      have := oLR.2.1 a a.2 g
      rw [ha]
      by_cases e : g ∈ O
      · simp only [Set.indicator_of_mem e, Pi.one_apply] at this
        have h1 : g * (a : GLw w N) ∈ O := by
          by_contra c
          rw [Set.indicator_of_notMem c] at this
          exact zero_ne_one this
        exact ⟨fun _ => e, fun _ => h1⟩
      · simp only [Set.indicator_of_notMem e] at this
        have h1 : g * (a : GLw w N) ∉ O := fun c => by
          rw [Set.indicator_of_mem c] at this
          exact one_ne_zero this
        exact ⟨fun c => absurd c h1, fun c => absurd c e⟩
    have hsub : Set.Finite.toFinset bLR.2.2 ⊆ (Set.Finite.toFinset h.2.2).erase (g₀ : GLw w N ⧸ KOs w N) := fun δ hδ => by
      have h1 : B' δ.out ≠ 0 := (Set.Finite.mem_toFinset _).1 hδ
      have h2 : δ.out ∉ O := fun c => h1 (z1 _ c)
      refine Finset.mem_erase.2 ⟨fun e => h2 ?_, (Set.Finite.mem_toFinset _).2 (by show B δ.out ≠ 0; rwa [← z2 _ h2])⟩
      rw [e]; exact (hout g₀).2 hO
    have hmem : (g₀ : GLw w N ⧸ KOs w N) ∈ Set.Finite.toFinset h.2.2 := by
      refine (Set.Finite.mem_toFinset _).2 ?_
      obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (KOs w N) g₀
      show B (g₀ : GLw w N ⧸ KOs w N).out ≠ 0
      rw [ha, h.2.1 a a.2]; exact hb
    have hcard : (Set.Finite.toFinset bLR.2.2).card ≤ m := by
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem] at this
      omega
    have R' := ih B' bLR hcard fun g hg => hs g fun e => hg (by
      by_cases c : g ∈ O
      · exact z1 g c
      · rw [z2 g c]; exact e)
    have e3 : B = fun g => B' g + (B g₀) * O.indicator 1 g := by
      funext g; simp only [hB']; ring
    rw [e3]
    exact mapsIntoSphericalImageSpan_add ρ bLR oLR R' hR _
theorem gen_n (hsc : ∀ T, HFn (KOs w N) T → ∃ s : ℂ, ∀ x ∈ subgroupFixedVectors (KOs w N) ρ, hk (KOs w N) ρ T x = s • x)
    (hX : ∀ x ∈ subgroupFixedVectors (KOs w N) ρ, x ∈ SphericalImageSpan ρ) (C n : ℕ) :
    ∀ B, ParahoricTrace₂.LR w N B → (∀ g, B g ≠ 0 → ∃ l : Fin N → ℤ, Antitone l ∧ (∀ j, 0 ≤ l j) ∧ (∀ j, l j ≤ C) ∧
      g ∈ CartanDoubleCoset₂ (w := w) l ∧ ms C l < n) → RR ρ B := by
  induction n with
  | zero =>
    intro B _ h
    refine mapsIntoSphericalImageSpan_zero ρ fun g => ?_
    by_contra e
    obtain ⟨l, -, -, -, -, h5⟩ := h g e
    omega
  | succ n ih =>
    intro B h hs
    have hob : ∀ (l : Fin N → ℤ) j, Antitone l → (∀ j, 0 ≤ l j) → (∀ j, l j ≤ C) → ms C l ≤ n →
        RR ρ ((ParahoricSwapOrbit (w := w) l j).indicator 1) := fun l j hl h0 hC hn => by
      have q1 := Q_R hsc hX ih hl h0 hC hn (l j)
      have q2 := Q_R hsc hX ih hl h0 hC hn (l j + 1)
      have e : (ParahoricSwapOrbit (w := w) l j).indicator (1 : GLw w N → ℤ) = fun g =>
          (ParahoricOrbitsAbove (w := w) l (l j)).indicator 1 g + (-1) * (ParahoricOrbitsAbove (w := w) l (l j + 1)).indicator 1 g := by
        funext g
        by_cases m1 : g ∈ ParahoricSwapOrbit (w := w) l j
        · obtain ⟨a1, a2⟩ := (Or_iff hl).1 m1
          rw [Set.indicator_of_mem m1, indicator_of_mem_parahoricOrbitsAbove a1, indicator_of_not_mem_parahoricOrbitsAbove a2]; simp
        · rw [Set.indicator_of_notMem m1]
          by_cases a1 : g ∈ ParahoricOrbitsAbove (w := w) l (l j)
          · have a2 : g ∈ ParahoricOrbitsAbove (w := w) l (l j + 1) := by
              by_contra c
              exact m1 ((Or_iff hl).2 ⟨a1, c⟩)
            rw [indicator_of_mem_parahoricOrbitsAbove a1, indicator_of_mem_parahoricOrbitsAbove a2]; ring
          · have a2 : g ∉ ParahoricOrbitsAbove (w := w) l (l j + 1) := by
              rintro ⟨j', e, hj'⟩
              exact a1 ⟨j', by omega, hj'⟩
            rw [indicator_of_not_mem_parahoricOrbitsAbove a1, indicator_of_not_mem_parahoricOrbitsAbove a2]; ring
      rw [e]
      exact mapsIntoSphericalImageSpan_add ρ (LR_Qs l _) (LR_Qs l _) q1 q2 (-1)
    refine dec (Sup := fun g => ∃ l : Fin N → ℤ, Antitone l ∧ (∀ j, 0 ≤ l j) ∧ (∀ j, l j ≤ C) ∧
      g ∈ CartanDoubleCoset₂ (w := w) l ∧ ms C l < n + 1) ?_ _ B h le_rfl hs
    rintro g ⟨l, hl, h0, hC, hg, hn⟩
    obtain ⟨j, hj⟩ := exists_mem_Or_of_mem_Ty hl hg
    refine ⟨_, hj, Or_LR l j, fun B hB g' hg' => ?_, hob l j hl h0 hC (by omega)⟩
    obtain ⟨p, hp, b, hb, rfl⟩ := hj
    obtain ⟨p', hp', b', hb', rfl⟩ := hg'
    have e : p' * UniformizerDiagonal₂ (l ∘ Equiv.swap 0 j) * b' = (p' * p⁻¹) * (p * UniformizerDiagonal₂ (l ∘ Equiv.swap 0 j) * b) * (b⁻¹ * b') := by group
    rw [e, hB.2.1 _ (mul_mem (inv_mem hb) hb'), hB.1 _ (mul_mem hp' (inv_mem hp))]
end L2
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace L2
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : GLw w N →* Module.End ℂ V}
theorem uniformizerPowScalar_action_comm (c : ℤ) (g : GLw w N) (x : V) : ρ (UniformizerPowScalar c) (ρ g x) = ρ g (ρ (UniformizerPowScalar c) x) := by
  rw [← Module.End.mul_apply, ← map_mul, Dl_const_mul_comm, map_mul, Module.End.mul_apply]
theorem uniformizerPowScalar_mem_fixed (c : ℤ) {x : V} (hx : x ∈ subgroupFixedVectors (KOs w N) ρ) : ρ (UniformizerPowScalar c) x ∈ subgroupFixedVectors (KOs w N) ρ :=
  Hk.mem_subgroupFixedVectors₂.2 fun k hk => by rw [← uniformizerPowScalar_action_comm, Hk.mem_subgroupFixedVectors₂.1 hx k hk]
theorem uniformizerPowScalar_mem_sphericalImageSpan (c : ℤ) {z : V} (hz : z ∈ SphericalImageSpan ρ) : ρ (UniformizerPowScalar c) z ∈ SphericalImageSpan ρ := by
  have h : (SphericalImageSpan ρ).map (ρ (UniformizerPowScalar c)) ≤ SphericalImageSpan ρ := by
    rw [SphericalImageSpan, Submodule.map_iSup]
    refine iSup_le fun i => ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have e : ρ (UniformizerPowScalar c) (fF ρ (i.val + 1) y) = fF ρ (i.val + 1) (ρ (UniformizerPowScalar c) y) := by
      rw [fF_apply_eq_sum_gS, fF_apply_eq_sum_gS, map_sum]
      exact Finset.sum_congr rfl fun S _ => uniformizerPowScalar_action_comm c _ y
    show ρ (UniformizerPowScalar c) (fF ρ (i.val + 1) y) ∈ _
    rw [e]
    exact fF_succ_mem_Wf ρ i (uniformizerPowScalar_mem_fixed c hy)
  exact h (Submodule.mem_map_of_mem hz)
theorem int_shift (g : GLw w N) : ∃ m : ℕ, ∀ m' : ℕ, m ≤ m' → IsIntegralLocalMatrix₂ (((UniformizerPowScalar (m' : ℤ) : GLw w N) * g)⁻¹).val := by
  set b : Fin N → Fin N → ℕ := fun i j => (WithZero.log (Valued.v ((g⁻¹).val i j))).toNat with hb
  refine ⟨∑ i, ∑ j, b i j, fun m' hm i j => ?_⟩
  have h1 : b i j ≤ m' := le_trans (le_trans (Finset.single_le_sum (f := fun j => b i j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)) (Finset.single_le_sum (f := fun i => ∑ j, b i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) hm
  have e : ((((UniformizerPowScalar (m' : ℤ) : GLw w N) * g)⁻¹).val i j) = (g⁻¹).val i j * (((CC.pw w) ^ ((m' : ℤ)) : (Ew E w)ˣ) : Ew E w) := by
    rw [_root_.mul_inv_rev, ← Dl_neg_eq_inv, Units.val_mul, uniformizerDiagonal_val, Matrix.mul_diagonal]
    simp
  rw [e, map_mul]
  by_cases hx : (g⁻¹).val i j = 0
  · simp [hx]
  have h2 := valuation_uniformizer_zpow_neg (w := w) (-(m' : ℤ))
  rw [neg_neg] at h2
  rw [h2]
  have h3 : Valued.v ((g⁻¹).val i j) ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have h4 := WithZero.exp_log h3
  rw [← h4, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
  have : WithZero.log (Valued.v ((g⁻¹).val i j)) ≤ b i j := by simp only [hb]; omega
  omega
theorem gen (hsc : ∀ T, HFn (KOs w N) T → ∃ s : ℂ, ∀ x ∈ subgroupFixedVectors (KOs w N) ρ, hk (KOs w N) ρ T x = s • x)
    (hX : ∀ x ∈ subgroupFixedVectors (KOs w N) ρ, x ∈ SphericalImageSpan ρ) {B : GLw w N → ℤ} (hB : ParahoricTrace₂.LR w N B) : RR ρ B := by
  choose mm hmm using fun g : GLw w N => int_shift g
  obtain ⟨M, hM⟩ := (hB.2.2.toFinset.image fun δ => mm δ.out).exists_le
  have hint : ∀ g, B g ≠ 0 → IsIntegralLocalMatrix₂ (((UniformizerPowScalar (M : ℤ) : GLw w N) * g)⁻¹).val := fun g hg => by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (KOs w N) g
    set δ : GLw w N ⧸ KOs w N := (g : GLw w N ⧸ KOs w N) with hδ
    have h1 : δ ∈ hB.2.2.toFinset := (Set.Finite.mem_toFinset _).2 (by
      show B δ.out ≠ 0
      rw [ha, hB.2.1 a a.2]; exact hg)
    have h2 := hmm δ.out M (hM _ (Finset.mem_image_of_mem _ h1))
    have e : ((UniformizerPowScalar (M : ℤ) : GLw w N) * g)⁻¹ = (a : GLw w N) * ((UniformizerPowScalar (M : ℤ) : GLw w N) * δ.out)⁻¹ := by
      rw [ha]; group
    rw [e, Units.val_mul]
    exact int_mul (K_int a.2) h2
  set z : GLw w N := UniformizerPowScalar (M : ℤ) with hz
  set B' : GLw w N → ℤ := fun g => B (z⁻¹ * g) with hB'
  have zc : ∀ g, z⁻¹ * g = g * z⁻¹ := fun g => by
    have : z * g = g * z := Dl_const_mul_comm (M : ℤ) g
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, this, mul_assoc, mul_inv_cancel, mul_one]
  have bLR : ParahoricTrace₂.LR w N B' := by
    refine ⟨fun a ha g => ?_, fun a ha g => ?_, FS_left (K := KOs w N) hB.2.1 hB.2.2 z⟩
    · show B (z⁻¹ * (a * g)) = B (z⁻¹ * g)
      rw [← mul_assoc, zc a, mul_assoc, hB.1 a ha]
    · show B (z⁻¹ * (g * a)) = B (z⁻¹ * g)
      rw [← mul_assoc, hB.2.1 a ha]
  have hint' : ∀ g, B' g ≠ 0 → IsIntegralLocalMatrix₂ (g⁻¹).val := fun g hg => by
    have := hint _ hg
    rwa [mul_inv_cancel_left] at this
  choose ll hla hlT using fun g : GLw w N => cartan g
  have hl0 : ∀ g, B' g ≠ 0 → ∀ j, 0 ≤ ll g j := fun g hg => nonneg_of_mem_Ty_of_intM_inv (hlT g) (hint' g hg)
  obtain ⟨C, hC⟩ := (bLR.2.2.toFinset.image fun δ => ∑ j, (ll δ.out j).toNat).exists_le
  obtain ⟨n, hn⟩ := (bLR.2.2.toFinset.image fun δ => ms C (ll δ.out)).exists_le
  have R' : RR ρ B' := gen_n hsc hX C (n + 1) B' bLR fun g hg => by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (KOs w N) g
    set δ : GLw w N ⧸ KOs w N := (g : GLw w N ⧸ KOs w N) with hδ
    have hgδ : B' δ.out ≠ 0 := by rw [ha, bLR.2.1 a a.2]; exact hg
    have h1 : δ ∈ bLR.2.2.toFinset := (Set.Finite.mem_toFinset _).2 hgδ
    refine ⟨ll δ.out, hla _, hl0 _ hgδ, fun j => ?_, ?_, ?_⟩
    · have h2 := hC _ (Finset.mem_image_of_mem _ h1)
      have h3 : (ll δ.out j).toNat ≤ ∑ j, (ll δ.out j).toNat :=
        Finset.single_le_sum (f := fun j => (ll δ.out j).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have h4 := h3.trans h2
      have h5 : ll δ.out j ≤ (ll δ.out j).toNat := Int.self_le_toNat _
      exact h5.trans (by exact_mod_cast h4)
    · have e : δ.out * (a : GLw w N)⁻¹ = g := by rw [ha, mul_inv_cancel_right]
      have := mul_KOs_mem_Ty (inv_mem a.2) (hlT δ.out)
      rwa [e] at this
    · exact Nat.lt_succ_of_le (hn _ (Finset.mem_image_of_mem _ h1))
  intro x hx
  have e1 := hk_left_translate_of_right_invariant (K := KOs w N) ρ hB.2.1 hB.2.2 hx z
  have h2 := R' x hx
  rw [show hk (KOs w N) ρ B' x = _ from e1] at h2
  have h3 := uniformizerPowScalar_mem_sphericalImageSpan (ρ := ρ) (-(M : ℤ)) h2
  have e2 : ρ (UniformizerPowScalar (-(M : ℤ))) (ρ z (hk (KOs w N) ρ B x)) = hk (KOs w N) ρ B x := by
    rw [← Module.End.mul_apply, ← map_mul, hz]
    have : (UniformizerPowScalar (-(M : ℤ)) * UniformizerPowScalar (M : ℤ) : GLw w N) = 1 := by
      rw [← Dl_add_eq_mul]
      simp [Pi.add_def]
      exact Dl_zero_eq_one
    rw [this]; simp
  rwa [e2] at h3
end L2
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace L2
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : GLw w N →* Module.End ℂ V)
theorem tT0 {x : V} (hx : x ∈ subgroupFixedVectors (KOs w N) ρ) : tT' ρ 0 x = x := by
  have e : SubspacesOfDim w N 0 = {⊥} := by
    ext S
    rw [mem_Sq, Finset.mem_singleton]
    exact Submodule.finrank_eq_zero
  have hk : gS (⊥ : ResidueSubspace w N) ∈ KOs w N := by
    have : rk (⊥ : ResidueSubspace w N) = 0 := finrank_bot _ _
    have h0 : (om 0 : Fin N → ℤ) = 0 := by funext j; simp [om]
    rw [gS, this, h0, Dl_zero_eq_one, mul_one]
    exact kp_mem_KOs _
  rw [tT', e, Finset.sum_singleton]
  exact Hk.mem_subgroupFixedVectors₂.1 hx _ hk
variable [NeZero N]
theorem Sp_one_eq_singleton_Ei : SubspacesContainingLine w N 1 = {StandardFlagSubspace₃ 1} := by
  ext S
  rw [mem_subspacesContainingLine, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    exact (eq_of_le h2 (by rw [show Module.finrank _ _ = 1 from rk_E1]; exact h1.symm)).symm
  · rintro rfl
    exact ⟨rk_E1, le_rfl⟩
theorem f_one {x : V} (hx : x ∈ subgroupFixedVectors (KOs w N) ρ) : fF ρ 1 x = ρ tt x := by
  rw [fF_apply_eq_sum_gS, Sp_one_eq_singleton_Ei, Finset.sum_singleton]
  have := dS (w := w) (N := N) (one_mem _) (Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
  rw [sa_one, one_mul] at this
  exact rho_eq ρ hx this
theorem Sp_self_eq_Sq_self : SubspacesContainingLine w N N = SubspacesOfDim w N N := by
  refine Finset.filter_true_of_mem fun S hS => ?_
  have : S = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [show Module.finrank (kk w) S = N from mem_Sq.1 hS, Module.finrank_fin_fun])
  rw [this]; exact le_top
theorem f_top (x : V) : fF ρ (N + 1) x = 0 := by
  rw [fF_apply_eq_sum_gS, show SubspacesContainingLine w N (N + 1) = ∅ from Finset.filter_eq_empty_iff.2 fun S hS => by
    have := mem_Sq.1 hS
    have := rk_le S
    omega]
  simp
variable {ρ} {t : ℕ → ℂ} {α : Fin N → ℂ} (d : SlopeParameterHypotheses N (qw w) t α)
  (ht : ∀ j ≤ N, ∀ x ∈ subgroupFixedVectors (KOs w N) ρ, hk (KOs w N) ρ (HeckeIndicator₂ w N j) x = t j • x)
include d ht
theorem tau {i : ℕ} (hi : i ≤ N) {x : V} (hx : x ∈ subgroupFixedVectors (KOs w N) ρ) : tT ρ i x = ta N t i • x := by
  have a1 := hk_Tj_eq_Zp_action_tT ρ (Nat.sub_le N i) hx
  rw [ht _ (Nat.sub_le N i) x hx, show N - (N - i) = i by omega] at a1
  have a2 := hk_Tj_eq_Zp_action_tT ρ (le_refl N) hx
  rw [ht N le_rfl x hx, Nat.sub_self, tT0 ρ hx] at a2
  have inj : Function.Injective (ρ UniformizerScalar) := fun u v e => by
    have := congrArg (ρ (UniformizerScalar : GLw w N)⁻¹) e
    simpa [← Module.End.mul_apply, ← map_mul] using this
  refine inj ?_
  have : ρ UniformizerScalar (tT ρ i x) = t (N - i) • x := a1.symm
  rw [this, map_smul, ← a2, smul_smul, ta, div_mul_cancel₀ _ d.tN]
theorem hXf {x : V} (hx : x ∈ subgroupFixedVectors (KOs w N) ρ) : x ∈ SphericalImageSpan ρ := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have h1 := fF_succ_mem_Wf ρ (⟨N - 1, by omega⟩ : Fin N) hx
  rw [show N - 1 + 1 = N by omega] at h1
  have h2 : fF ρ N x = ta N t N • x := by
    rw [fF_apply_eq_sum_gS, Sp_self_eq_Sq_self, ← tT_apply]
    exact tau d ht le_rfl hx
  rw [h2] at h1
  have := Submodule.smul_mem _ (ta N t N)⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ d.taN, one_smul] at this
theorem hU (i : Fin N) {x : V} (hx : x ∈ subgroupFixedVectors (KOs w N) ρ) :
    hk (ParahoricTrace₂.KPw w N) ρ (ParahoricTrace₂.ParahoricDoubleCosetIndicator w N) (fF ρ (i.val + 1) x) =
      ∑ b : Fin N, Mx N (qw w) t b i • fF ρ (b.val + 1) x := by
  have hi := i.2
  set c : ℂ := (qw w : ℂ) ^ i.val with hc
  set τ := ta N t (i.val + 1) with hτ
  rw [U_f ρ hx, Nat.add_sub_cancel, tau d ht (by omega) hx, map_smul, ← f_one ρ hx]
  have e : ∀ b : Fin N, Mx N (qw w) t b i • fF ρ (b.val + 1) x =
      (if b.val = 0 then (c * τ) • fF ρ (b.val + 1) x else 0) -
        if b.val = i.val + 1 then c • fF ρ (b.val + 1) x else 0 := fun b => by
    simp only [Mx]
    rw [sub_smul]
    congr 1 <;> split_ifs <;> simp [hc, hτ]
  simp_rw [e]
  rw [Finset.sum_sub_distrib, Finset.sum_eq_single 0 (fun b _ h => if_neg fun c => h (Fin.val_eq_zero_iff.1 c)) (by simp),
    if_pos (Fin.val_eq_zero_iff.2 rfl), Fin.val_eq_zero_iff.2 rfl, smul_sub, smul_smul]
  congr 1
  by_cases h : i.val + 1 < N
  · rw [Finset.sum_eq_single (⟨i.val + 1, h⟩ : Fin N) (fun b _ e => if_neg fun c => e (Fin.ext c)) (by simp)]
    simp
    rfl
  · have hN : i.val + 1 = N := by omega
    rw [hN, f_top, smul_zero]
    exact (Finset.sum_eq_zero fun b _ => if_neg fun c => by have := b.2; omega).symm
theorem hS (i : Fin N) {x : V} (hx : x ∈ subgroupFixedVectors (KOs w N) ρ) :
    sS ρ (fF ρ (i.val + 1) x) = sg N (qw w) t i • x := by
  have hi := i.2
  rw [s_f ρ hx, tau d ht (by omega) hx, smul_smul, sg]
  push_cast
  rfl
end L2
namespace ParahoricTrace₂
open L2
theorem l2' : L2 := by
  intro E _ _ w N _ V _ _ ρ a y α r hAd hcomm hW hsc hy hE hα
  obtain ⟨hyX, t, ht0, hp⟩ := hE
  have d : SlopeParameterHypotheses N (qw w) t α := ⟨one_lt_residueCard₁₀ w, hp, hα⟩
  have ht : ∀ j ≤ N, ∀ x ∈ subgroupFixedVectors (KOs w N) ρ, hk (KOs w N) ρ (HeckeIndicator₂ w N j) x = t j • x := fun j hj x hx => by
    obtain ⟨s, hs⟩ := hsc _ (LocalHeckeLift.heckeFunction_heckeIndicator j)
    have e := hs y hyX
    rw [ht0 j hj] at e
    have : t j = s := smul_left_injective ℂ hy e
    rw [hs x hx, this]
  have hX : ∀ x ∈ subgroupFixedVectors (KOs w N) ρ, x ∈ SphericalImageSpan ρ := fun x hx => hXf d ht hx
  have hWf : subgroupFixedVectors (KPw w N) ρ = SphericalImageSpan ρ := by
    refine le_antisymm ?_ (iSup_le fun i => ?_)
    · rw [hW]
      refine iSup_le fun B => ?_
      rintro _ ⟨x, hx, rfl⟩
      exact gen hsc hX B.2 x hx
    · rintro _ ⟨x, hx, rfl⟩
      exact fF_mem_fixK_KPw ρ _ hx
  have ho : IsOpen (KOs w N : Set (GLw w N)) := by rw [LocalHeckeLift.kos_eq]; exact SymplecticTransfer.integralGLSubgroup_open
  have hc : IsCompact (KOs w N : Set (GLw w N)) := by rw [LocalHeckeLift.kos_eq]; exact SymplecticTransfer.integralGLSubgroup_compact
  have : FiniteDimensional ℂ (subgroupFixedVectors (KOs w N) ρ) := hAd.2 _ ho hc
  have hcg : ∀ g x, a (ρ g x) = ρ g (a x) := fun g x => by
    have := hcomm g
    rw [← Module.End.mul_apply, this]; rfl
  have main := LA (subgroupFixedVectors (KOs w N) ρ) (subgroupFixedVectors (KPw w N) ρ) (hk (KPw w N) ρ (ParahoricDoubleCosetIndicator w N)) a (sS ρ)
    (fun i => fF ρ (i.val + 1)) (Mx N (qw w) t) (sg N (qw w) t) hWf
    (fun i x hx => hU d ht i hx) (fun i x hx => hS d ht i hx)
    (fun x hx => Hk.mem_subgroupFixedVectors₂.2 fun k hk => by rw [← hcg, Hk.mem_subgroupFixedVectors₂.1 hx k hk])
    (fun i x hx => by
      simp only [fF_apply_eq_sum_gS, map_sum]
      exact Finset.sum_congr rfl fun S _ => hcg _ _)
    d.cyc d.unit r
  rw [tr_pow d] at main
  exact main
theorem l2 : L1 → L2 := fun _ => l2'
end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
