import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HeckeRootBound.LocalWhittakerVanishing
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
open Cv
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
open B2 Filter Topology
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ} {sq : Om}
theorem WhittakerTranslateFrame.wf_zero (E : WhittakerTranslateFrame gen K0 om ψ pi sq) : WhittakerFunctionOfForm om ψ (0 : Fam ka K (k + 1) → Om) = 0 := map_zero (E.WhittakerLinearMap₂ k ∅ 0)
theorem WhittakerTranslateFrame.wf_sum (E : WhittakerTranslateFrame gen K0 om ψ pi sq) {S A} {ι : Type} (s : Finset ι) (c : ι → Om) (φ : ι → Fam ka K (k + 1) → Om) (h : ∀ i, IsCuspidalEigenformOrZero sq S A (φ i)) :
    WhittakerFunctionOfForm om ψ (∑ i ∈ s, c i • φ i) = ∑ i ∈ s, c i • WhittakerFunctionOfForm om ψ (φ i) := by
  have := map_sum (E.WhittakerLinearMap₂ k S A) (fun i => c i • (⟨φ i, h i⟩ : E.CuspidalEigenspace k S A)) s
  simp only [map_smul] at this
  refine Eq.trans ?_ this
  change _ = WhittakerFunctionOfForm om ψ _
  rw [Submodule.coe_sum]; rfl
def Dec (K0 : B.HDiv ka K) (om : (P ka K → K) →ₗ[ka] ka) (ψ : AddChar ka Om) (pi : P ka K → Kˣ) (sq : Om) (k : ℕ) : Prop :=
  ∀ (S : Finset (P ka K)) (A : Sat ka K Om) (x : P ka K) (io : Om →+* ℂ) (φ : Fam ka K (k + 1) → Om) (g : Fam ka K (k + 1)), x ∈ S → IsCuspidalEigenformOrZero sq S A φ →
    (∀ V, g V = if V ∈ S then 1 else tp pi (t0 k K0) V) →
    Tendsto (fun m : ℕ => ‖io (WhittakerFunctionOfForm om ψ φ (g * Pi.mulSingle x (Lo.pw (pi x) (Pi.single 0 (m : ℤ)))))‖ ^ 2 *
      ((Nat.card (Lo.κ x.1) : ℝ) ^ k / Nat.card (Lo.κ x.1)) ^ m) atTop (𝓝 0)
theorem isAdelicFamily_tp (a : Fin k → B.HDiv ka K) : IsAdelicFamily (tp pi a) :=
  ad_off (Finset.univ.biUnion fun i => (a i).support) fun V hV => by
    have : (fun i => a i V) = 0 := by ext i; simp at hV; exact hV i
    rw [tp, this, diagonalPow_zero₂]
theorem last_up {n : GL (Fin (k + 1)) K} (hn : IsMirabolicMatrix n) : vecMul (Pi.single (Fin.last k) 1) n.val = Pi.single (Fin.last k) 1 := by
  ext b; simp [hn b, Pi.single_apply]
theorem red_single (x : P ka K) (l : Fin k) : red x ∘ Pi.single l (1 : K) = Pi.single l 1 := by
  ext i
  by_cases h : i = l
  · subst h; simpa using red_coe (1 : x.1)
  · simpa [h] using red_coe (0 : x.1)
theorem single_mem (x : P ka K) (l : Fin k) {a : K} (ha : a ∈ x.1) (i) : (Pi.single l a : Fin k → K) i ∈ x.1 := by
  rw [Pi.single_apply]; split_ifs
  · exact ha
  · exact zero_mem _

theorem WhittakerTranslateFrame.ker (E : WhittakerTranslateFrame gen K0 om ψ pi sq) (D : Dec K0 om ψ pi sq k) {S A x} (hx : x ∈ S) (h0 : K0 x = 0) {f : ResidueVectorForm Om x k} (hf : f ∈ RowEquivariantSubmodule x (E.CuspidalEigenspace k S A))
    (io : Om →+* ℂ) (b : Om) (hb : (Nat.card (Lo.κ x.1) : ℝ) ^ (k + 1) ≤ ‖io b‖ ^ 2)
    (h : ∑ j ∈ Finset.range (k + 1 + 1), (b⁻¹ ^ j * ((-1) ^ j * (Nat.card (Lo.κ x.1) : Om) ^ j.choose 2)) • HeckeSumOnFamilies x (HasLengthAndIntegralScaledInverse x (pi x) j) f = 0) : f = 0 := by
  obtain ⟨-, ψ', hF, hψ⟩ := E.loc x
  have := hF.1
  have := Fintype.ofFinite (Lo.κ x.1)
  have hT : Tr x (E.CuspidalEigenspace k S A) := fun φ hφ u => E.ec_right_translate hφ (onS_mulSingle_of_mem hx u)
  let f' : ResidueVectorForm Om x k := fun g y => WhittakerFunctionOfForm om ψ (fun g => f g y) g
  have l1 : LYp x f' := by
    refine ⟨fun g => ?_, fun g u y => ?_⟩
    · simp only [f', hf.1.1]; exact congrFun E.wf_zero g
    · have := congrFun (E.wf_tr (hf.2 (vecMul y (rK x u))) (onS_mulSingle_of_mem hx (iK x u))) g
      simp only [hf.1.2] at this
      exact this.symm
  have l2 : ∀ j y g, WhittakerFunctionOfForm om ψ (fun g => HeckeSumOnFamilies x (HasLengthAndIntegralScaledInverse x (pi x) j) f g y) g = HeckeSumOnFamilies x (HasLengthAndIntegralScaledInverse x (pi x) j) f' g y := by
    intro j y g
    have := E.wf_sum (finite_cosets_hasLengthAndIntegralScaledInverse (k := k + 1) E.p.zm hF j).toFinset (fun _ => 1) _ fun c => hT _ (hf.2 (vecMul y ((Quotient.out c).val.map (red x)))) (Quotient.out c)
    simp only [one_smul] at this
    rw [HQ_eq_sum_translates (finite_cosets_hasLengthAndIntegralScaledInverse E.p.zm hF j), HQ_apply_eq_sum_cosets (finite_cosets_hasLengthAndIntegralScaledInverse E.p.zm hF j), this, Finset.sum_apply]
    exact Finset.sum_congr rfl fun c _ => congrFun (E.wf_tr (hf.2 _) (onS_mulSingle_of_mem hx _)) g
  have l3 : ∀ g y, ∑ j ∈ Finset.range (k + 1 + 1), (b⁻¹ ^ j * ((-1) ^ j * (Nat.card (Lo.κ x.1) : Om) ^ j.choose 2)) * HeckeSumOnFamilies x (HasLengthAndIntegralScaledInverse x (pi x) j) f' g y = 0 := by
    intro g y
    have := E.wf_sum (Finset.range (k + 1 + 1)) (fun j => b⁻¹ ^ j * ((-1) ^ j * (Nat.card (Lo.κ x.1) : Om) ^ j.choose 2)) _
      fun j => (HQ_mem_YP (QT_biinvariant (pi x) j) (finite_cosets_hasLengthAndIntegralScaledInverse E.p.zm hF j) hT hf).2 y
    have e : (∑ j ∈ Finset.range (k + 1 + 1), (b⁻¹ ^ j * ((-1) ^ j * (Nat.card (Lo.κ x.1) : Om) ^ j.choose 2)) • fun g => HeckeSumOnFamilies x (HasLengthAndIntegralScaledInverse x (pi x) j) f g y) = 0 := by
      ext g; simpa [Finset.sum_apply] using congrFun (congrFun h g) y
    rw [e, E.wf_zero] at this
    have := congrFun this g
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, l2, Pi.zero_apply] using this.symm
  have v0 : 0 < x.1.valuation (pi x) := by simp [zero_lt_iff]
  have vp : ∀ a : Fin (k + 1) → ℤ, vecMul (Pi.single (Fin.last k) 1) (Lo.pw (pi x) a).val = Pi.single (Fin.last k) ((pi x : K) ^ a (Fin.last k)) := by
    intro a; ext i; simp [Lo.pw, Pi.single_apply, diagonal_apply, eq_comm]
  have l4 : ∀ g : Fam ka K (k + 1), (∀ V, V ∉ S → g V = tp pi (t0 k K0) V) → g x = 1 → ∀ c, GG x f' g (Pi.single (Fin.last k) 1) c = 0 := by
    intro g hg hgx
    let g0 : Fam ka K (k + 1) := fun V => if V ∈ S then 1 else tp pi (t0 k K0) V
    let u : Fam ka K (k + 1) := fun V => if V ∈ S then g V else 1
    have gu : g = g0 * u := by
      ext1 V; by_cases e : V ∈ S <;> simp [g0, u, e, hg]
    have ag : IsAdelicFamily g := ((isAdelicFamily_tp (pi := pi) (t0 k K0)).union S.finite_toSet).subset fun V hV => by
      by_cases e : V ∈ S
      · exact Or.inr e
      · exact Or.inl (by simpa [hg V e] using hV)
    refine loc_zero E.p hF _ ?_ (GG_right_invariant_of_lYp l1 _ _) io b hb ?_ ?_ ?_
    · intro n c hn
      have hm : IsMirabolicMatrix n := fun b => by rw [hn _ _ (Fin.le_last b)]; simp [eq_comm]
      simp only [GG, Units.val_mul, ← vecMul_vecMul, last_up hm]
      split_ifs
      · have hU : Up (Pi.mulSingle x n : Fam ka K (k + 1)) := ⟨ad_single _ _, fun V a b hab => by
          by_cases e : V = x
          · subst e; simpa using hn a b hab
          · simp [e, one_apply]⟩
        rw [Pi.mulSingle_mul, ← mul_assoc, ← single_comm hgx, mul_assoc]
        refine ((E.wf (hf.2 _)).1.1 _ _ hU (ad_mul ag (ad_single _ _))).trans ?_
        congr 1
        rw [hψ, h0, zpow_zero, div_one, psN]
        congr 2
        ext V
        by_cases e : V = x
        · subst e; simp [Lo.sd]
        · simp [e, one_apply, (Fin.castSucc_lt_succ).ne]
      · simp
    · intro a ha
      rw [GG, if_neg]
      intro e
      have := e (Fin.last k)
      rw [vp, Pi.single_eq_same, ← ValuationSubring.valuation_le_one_iff, map_zpow₀, zpow_le_one_iff_right_of_lt_one₀ v0 hF.2.1] at this
      omega
    · intro a ha
      have hi : ∀ i, vecMul (Pi.single (Fin.last k) 1) (Lo.pw (pi x) a).val i ∈ x.1 := by
        rw [vp]
        refine single_mem _ _ ?_
        rwa [← ValuationSubring.valuation_le_one_iff, map_zpow₀, zpow_le_one_iff_right_of_lt_one₀ v0 hF.2.1]
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (l3 (g * Pi.mulSingle x (Lo.pw (pi x) a)) (red x ∘ vecMul (Pi.single (Fin.last k) 1) (Lo.pw (pi x) a).val))
      congr 1
      exact (GG_HQ_eq_ZQ_GG (QT_biinvariant (pi x) j) f' g _ _ hi).symm.trans (if_pos hi)
    · intro c
      have hu : IsSupportedOnPlaces₂ S (u * Pi.mulSingle x c) := fun V hV => by simp [u, hV, onS_mulSingle_of_mem hx c V hV]
      have t := tendsto_finset_sum (Finset.univ : Finset (Fin (k + 1) → Lo.κ x.1)) fun y _ => D S A x io _ g0 hx (E.ec_right_translate (hf.2 y) hu) fun _ => rfl
      rw [Finset.sum_const_zero] at t
      refine squeeze_zero (fun _ => by positivity) (fun m => ?_) t
      rw [GG]
      split_ifs
      · refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ (red x ∘ vecMul (Pi.single (Fin.last k) 1) (Lo.pw (pi x) (Pi.single 0 (m : ℤ)) * c).val)))
        have ux : u x = 1 := by simp [u, hgx]
        rw [E.wf_tr (hf.2 _) hu, gu, Pi.mulSingle_mul]
        simp only [f', mul_assoc]
        rw [← mul_assoc u, ← single_comm ux, mul_assoc]
      · simp only [map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
        positivity
  have l5 : ∀ g, f g (Pi.single (Fin.last k) 1) = 0 := by
    have he := hf.2 (Pi.single (Fin.last k) 1)
    rcases he.2 with e | ⟨hc, N, h1, h2⟩
    · exact congrFun e
    intro g
    by_cases ag : IsAdelicFamily g
    · refine E.p.ln ka K Om gen K0 om ψ k E.fr sq S N _ _ A pi E.sq E.un ⟨au_top_of_isC0_of_adelic_cst E.cst h1, fun V hV => ⟨(h2 V hV).1, (E.cusp_ne hc hV).2, (h2 V hV).2⟩⟩ (E.wf he).1 ?_ g ag
      intro g hg
      have hm : IsMirabolicMatrix (g x) := by simpa [hx] using hg x
      have := l4 (g * Pi.mulSingle x (g x)⁻¹) (fun V hV => by simpa [hV, onS_mulSingle_of_mem hx _ V hV] using hg V) (by simp) (g x)
      rw [GG, last_up hm, if_pos (single_mem _ _ (one_mem _)), red_single, mul_assoc, ← Pi.mulSingle_mul] at this
      simpa using this
    · exact he.1 g ag
  ext g y
  by_cases e : y = 0
  · rw [e, hf.1.1]; rfl
  · obtain ⟨u, rfl⟩ := row_tr y e (Fin.last k)
    rw [vecMul_reduction_eq_translate_of_lYp hf.1, l5]; rfl
end PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
