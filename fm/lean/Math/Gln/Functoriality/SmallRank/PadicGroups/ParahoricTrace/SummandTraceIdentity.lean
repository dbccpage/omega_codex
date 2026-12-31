import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.CentralOperators
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeOperators
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeIsomorphisms
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTrace.IwahoriFactorisation
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace Cg
open ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]

theorem parahoric_open : IsOpen (KPw w N : Set (GLw w N)) := by
  have : (KPw w N : Set (GLw w N)) = (KOs w N : Set (GLw w N)) ∩
      ⋂ i : Fin N, ⋂ _ : i ≠ 0, (fun g : GLw w N => g.val i 0) ⁻¹' {x | Valued.v x < 1} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [mem_localParahoric_iff, LocalHeckeLift.mem_kos]; rfl
  have ho : IsOpen {x : Ew E w | Valued.v x < 1} := by
    have : {x : Ew E w | Valued.v x < 1} = Metric.ball 0 1 := by
      ext x; simp [Valued.toNormedField.norm_lt_one_iff]
    rw [this]; exact Metric.isOpen_ball
  rw [this]
  refine IsOpen.inter ?_ (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
    ho.preimage (SymplecticTransfer.gl_entry_cont i 0))
  rw [LocalHeckeLift.kos_eq]; exact SymplecticTransfer.integralGLSubgroup_open

theorem uFunction_parahoric_biinvariant : ∀ a ∈ KPw w N, ∀ g, ParahoricDoubleCosetIndicator w N (a * g) = ParahoricDoubleCosetIndicator w N g ∧ ParahoricDoubleCosetIndicator w N (g * a) = ParahoricDoubleCosetIndicator w N g := by
  intro a ha g
  have key : ∀ g', (∃ a' ∈ KPw w N, ∃ b ∈ KPw w N, ∃ t, IsDiagFirstEntryValuation w N 1 t ∧ g' = a' * t * b) →
      ∀ c ∈ KPw w N, ∀ d ∈ KPw w N, ∃ a' ∈ KPw w N, ∃ b ∈ KPw w N, ∃ t, IsDiagFirstEntryValuation w N 1 t ∧ c * g' * d = a' * t * b := by
    rintro g' ⟨a', ha', b, hb, t, ht, rfl⟩ c hc d hd
    exact ⟨c * a', mul_mem hc ha', b * d, mul_mem hb hd, t, ht, by group⟩
  have iff : ∀ c ∈ KPw w N, ∀ d ∈ KPw w N, ∀ g', ParahoricDoubleCosetIndicator w N (c * g' * d) = ParahoricDoubleCosetIndicator w N g' := by
    intro c hc d hd g'
    unfold ParahoricDoubleCosetIndicator
    by_cases h : ∃ a' ∈ KPw w N, ∃ b ∈ KPw w N, ∃ t, IsDiagFirstEntryValuation w N 1 t ∧ g' = a' * t * b
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      rw [if_pos h, if_pos (key g' h c hc d hd)]; rfl
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      rw [if_neg h, if_neg]
      intro h'
      apply h
      have := key _ h' c⁻¹ (inv_mem hc) d⁻¹ (inv_mem hd)
      simpa [mul_assoc] using this
  exact ⟨by simpa using iff a ha 1 (one_mem _) g, by simpa using iff 1 (one_mem _) a ha g⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem fix_of_comm {ρ : GLw w N →* Module.End ℂ V} {J : Subgroup (GLw w N)} {b : Module.End ℂ V}
    (hb : ∀ g, b * ρ g = ρ g * b) {x : V} (hx : x ∈ subgroupFixedVectors J ρ) : b x ∈ subgroupFixedVectors J ρ :=
  Hk.mem_subgroupFixedVectors₂.2 fun g hg => by
    rw [← Module.End.mul_apply, ← hb, Module.End.mul_apply, Hk.mem_subgroupFixedVectors₂.1 hx g hg]

theorem tr_one (h1 : L1) {ρ : GLw w N →* Module.End ℂ V} (hA : Adm w N ρ) {T G : GLw w N → ℤ} {r : ℕ}
    {u : GLw w N} (hT : HFn (KOs w N) T) (hr : 0 < r) (hu : IsDiagFirstEntryValuation w N r u)
    (hG : IsParahoricExtensionOfLeviFunction w N (fun m => ctW w N T (m.1 * u⁻¹)) G) {b : Module.End ℂ V} (hb : ∀ g, b * ρ g = ρ g * b)
    (hgen : subgroupFixedVectors (KPw w N) ρ = ⨆ (B : {B // LR w N B}), (subgroupFixedVectors (KOs w N) ρ).map (hk (KOs w N) ρ B.1))
    {t : ℂ} (ht : ∀ x ∈ subgroupFixedVectors (KOs w N) ρ, hk (KOs w N) ρ T x = t • x) :
    trOn (subgroupFixedVectors (KPw w N) ρ) (hk (KPw w N) ρ G * b) = t * trOn (UInvertiblePart w N ρ) (b * hk (KPw w N) ρ (ParahoricDoubleCosetIndicator w N) ^ r) := by
  obtain ⟨l1, l2, l3⟩ := h1 E w N V ρ T G r u hA.1 hT hr hu hG
  have : FiniteDimensional ℂ (subgroupFixedVectors (KPw w N) ρ) := hA.2 _ parahoric_open ParahoricTrace₂.isCompact_localParahoric
  set U := hk (KPw w N) ρ (ParahoricDoubleCosetIndicator w N)
  set f := hk (KPw w N) ρ G
  have cU : b * U = U * b := commute_hk_of_commute_rep ρ _ hb
  have cf : b * f = f * b := commute_hk_of_commute_rep ρ _ hb
  refine trace_eq_fitting_part _ U f b t r (fun x hx => hk_mem_fixK_of_biinvariant uFunction_parahoric_biinvariant hx) (fun x hx => hk_mem_fixK_of_biinvariant hG.hF.1 hx)
    (fun x hx => fix_of_comm hb hx) l1 (fun x _ => by rw [← Module.End.mul_apply, cU]; rfl)
    (fun x _ => by rw [← Module.End.mul_apply, cf]; rfl) l2 (fun z hz => ?_)
  rw [hgen] at hz
  refine Submodule.iSup_induction _ (motive := fun z => ∃ s : ℕ, (U ^ s) (f z - t • (U ^ r) z) = 0) hz
    (fun B z hz => ?_) ⟨0, by simp⟩ (fun z₁ z₂ ⟨s₁, e₁⟩ ⟨s₂, e₂⟩ => ⟨s₁ + s₂, ?_⟩)
  · obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨s, hs⟩ := l3 B.1 B.2 x hx
    refine ⟨s, ?_⟩
    rw [map_sub, hs, ht x hx, map_smul, map_smul, map_smul, ← Module.End.mul_apply (U ^ s), ← pow_add, sub_self]
  · have d : ∀ z₁ z₂ : V, f (z₁ + z₂) - t • (U ^ r) (z₁ + z₂) = (f z₁ - t • (U ^ r) z₁) + (f z₂ - t • (U ^ r) z₂) :=
      fun z₁ z₂ => by rw [map_add, map_add, smul_add]; abel
    have h1 : (U ^ (s₁ + s₂)) (f z₁ - t • (U ^ r) z₁) = 0 := by
      rw [add_comm, pow_add, Module.End.mul_apply, e₁, map_zero]
    have h2 : (U ^ (s₁ + s₂)) (f z₂ - t • (U ^ r) z₂) = 0 := by
      rw [pow_add, Module.End.mul_apply, e₂, map_zero]
    rw [d, map_add, h1, h2, add_zero]
end Cg
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace Cg
open ParahoricTrace₂
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem trOn_add {U : Submodule ℂ V} {f g : Module.End ℂ V} (hf : ∀ x ∈ U, f x ∈ U) (hg : ∀ x ∈ U, g x ∈ U) :
    trOn U (f + g) = trOn U f + trOn U g := by
  have h : ∀ x ∈ U, (f + g) x ∈ U := fun x hx => U.add_mem (hf x hx) (hg x hx)
  rw [D.trOn_eq h, D.trOn_eq hf, D.trOn_eq hg, ← map_add]
  congr 1

theorem trOn_finset_sum {ι : Type} (s : Finset ι) {U : Submodule ℂ V} (f : ι → Module.End ℂ V)
    (h : ∀ i ∈ s, ∀ x ∈ U, f i x ∈ U) : trOn U (∑ i ∈ s, f i) = ∑ i ∈ s, trOn U (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact D.trOn_zero' fun _ _ => rfl
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, trOn_add (h j (Finset.mem_insert_self j s)), ih fun i hi =>
      h i (Finset.mem_insert_of_mem hi)]
    intro x hx
    rw [LinearMap.sum_apply]
    exact U.sum_mem fun i hi => h i (Finset.mem_insert_of_mem hi) x hx

variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]

theorem trace_sum_heckeAction_eq_zero_of_nonspherical (h3 : L3) {ρ : GLw w N →* Module.End ℂ V} (hA : Adm w N ρ) (h0 : subgroupFixedVectors (KOs w N) ρ = ⊥)
    {D : GLw w N → ℤ} (hD : IsResultantHeckeFunction w N D) {r : ℕ} (hr : 0 < r) {u : GLw w N} (hu : IsDiagFirstEntryValuation w N r u) {ι : Type}
    (I : Finset ι) (Ψ G : ι → GLw w N → ℤ) (a : ι → Module.End ℂ V) (hΨ : ∀ i ∈ I, HFn (KOs w N) (Ψ i))
    (hG : ∀ i ∈ I, IsParahoricExtensionOfLeviFunction w N (fun m => ctW w N (conv (KOs w N) (Ψ i) D) (m.1 * u⁻¹)) (G i))
    (ha : ∀ i ∈ I, ∀ g, a i * ρ g = ρ g * a i) :
    trOn (subgroupFixedVectors (KPw w N) ρ) (∑ i ∈ I, hk (KPw w N) ρ (G i) * a i) = 0 := by
  have : FiniteDimensional ℂ (subgroupFixedVectors (KPw w N) ρ) := hA.2 _ parahoric_open ParahoricTrace₂.isCompact_localParahoric
  rw [trOn_finset_sum I _ fun i hi x hx => by rw [Module.End.mul_apply]; exact hk_mem_fixK_of_biinvariant (hG i hi).hF.1 (fix_of_comm (ha i hi) hx)]
  refine Finset.sum_eq_zero fun i hi => ?_
  set F := hk (KPw w N) ρ (G i)
  have sF : ∀ x ∈ subgroupFixedVectors (KPw w N) ρ, F x ∈ subgroupFixedVectors (KPw w N) ρ := fun x hx => hk_mem_fixK_of_biinvariant (hG i hi).hF.1 hx
  have cF : a i * F = F * a i := commute_hk_of_commute_rep ρ _ (ha i hi)
  have hn := h3 E w N V ρ (Ψ i) D (G i) r u hA h0 hD (hΨ i hi) hr hu (hG i hi)
  have := trace_eq_fitting_part _ F F (a i) 0 0 sF sF (fun x hx => fix_of_comm (ha i hi) hx) (fun x _ => rfl)
    (fun x _ => by rw [← Module.End.mul_apply, cF]; rfl) (fun x _ => by rw [← Module.End.mul_apply, cF]; rfl)
    (fun x _ k h => h) (fun z hz => ?_)
  · rw [this, zero_mul]
  · obtain ⟨k, hk⟩ := hn z hz
    refine ⟨k, ?_⟩
    rw [zero_smul, sub_zero, ← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hk, map_zero]

theorem core_S (h1 : L1) (h2 : L2) {ρ : GLw w N →* Module.End ℂ V} (hA : Adm w N ρ)
    {D : GLw w N → ℤ} (hD : IsResultantHeckeFunction w N D) {r : ℕ} (hr : 0 < r) {u : GLw w N} (hu : IsDiagFirstEntryValuation w N r u) {ι : Type}
    (I : Finset ι) (Ψ G : ι → GLw w N → ℤ) (a : ι → Module.End ℂ V) (hΨ : ∀ i ∈ I, HFn (KOs w N) (Ψ i))
    (hG : ∀ i ∈ I, IsParahoricExtensionOfLeviFunction w N (fun m => ctW w N (conv (KOs w N) (Ψ i) D) (m.1 * u⁻¹)) (G i))
    (ha : ∀ i ∈ I, ∀ g, a i * ρ g = ρ g * a i)
    (hgen : subgroupFixedVectors (KPw w N) ρ = ⨆ (B : {B // LR w N B}), (subgroupFixedVectors (KOs w N) ρ).map (hk (KOs w N) ρ B.1))
    (hsc : ∀ T, HFn (KOs w N) T → ∃ s : ℂ, ∀ x ∈ subgroupFixedVectors (KOs w N) ρ, hk (KOs w N) ρ T x = s • x)
    {y : V} {α : Fin N → ℂ} (hy : y ≠ 0) (hE : EigV w N ρ y α) :
    trOn (subgroupFixedVectors (KPw w N) ρ) (∑ i ∈ I, hk (KPw w N) ρ (G i) * a i) = (∑ j, ((qw w : ℂ) ^ (N - 1) / α j) ^ r) *
      trOn (subgroupFixedVectors (KOs w N) ρ) (∑ i ∈ I, hk (KOs w N) ρ (conv (KOs w N) (Ψ i) D) * a i) := by
  obtain ⟨sD, hsD⟩ := hsc D hD.hf
  obtain ⟨c0, _, heig⟩ := hD.eig
  have eD : sD = c0 * ∏ i, ∏ j, ((qw w : ℂ) * α i - α j) := by
    have e := (hsD y hE.1).symm.trans (heig V ρ y α hE)
    exact smul_left_injective ℂ hy e
  have hsc' : ∀ i ∈ I, ∃ s : ℂ, ∀ x ∈ subgroupFixedVectors (KOs w N) ρ, hk (KOs w N) ρ (Ψ i) x = s • x :=
    fun i hi => hsc _ (hΨ i hi)
  choose! sΨ hsΨ using hsc'
  have tT : ∀ i ∈ I, ∀ x ∈ subgroupFixedVectors (KOs w N) ρ, hk (KOs w N) ρ (conv (KOs w N) (Ψ i) D) x = (sΨ i * sD) • x := by
    intro i hi x hx
    rw [Hk.heckeOperator_conv (hΨ i hi) hD.hf hx, hsD x hx, map_smul, hsΨ i hi x hx, smul_smul, mul_comm]
  have lhs := trOn_finset_sum (U := subgroupFixedVectors (KPw w N) ρ) I (fun i => hk (KPw w N) ρ (G i) * a i)
    fun i hi x hx => by rw [Module.End.mul_apply]; exact hk_mem_fixK_of_biinvariant (hG i hi).hF.1 (fix_of_comm (ha i hi) hx)
  have rhs := trOn_finset_sum (U := subgroupFixedVectors (KOs w N) ρ) I (fun i => hk (KOs w N) ρ (conv (KOs w N) (Ψ i) D) * a i)
    fun i hi x hx => by rw [Module.End.mul_apply]; exact Hk.heckeOperator_mem_fixedVectors₃ (Hk.conv_heckeFunction (hΨ i hi) hD.hf) (fix_of_comm (ha i hi) hx)
  have one : ∀ i ∈ I, trOn (subgroupFixedVectors (KPw w N) ρ) (hk (KPw w N) ρ (G i) * a i) =
      (sΨ i * sD) * trOn (UInvertiblePart w N ρ) (a i * hk (KPw w N) ρ (ParahoricDoubleCosetIndicator w N) ^ r) := fun i hi =>
    tr_one h1 hA (Hk.conv_heckeFunction (hΨ i hi) hD.hf) hr hu (hG i hi) (ha i hi) hgen (tT i hi)
  have two : ∀ i ∈ I, trOn (subgroupFixedVectors (KOs w N) ρ) (hk (KOs w N) ρ (conv (KOs w N) (Ψ i) D) * a i) =
      (sΨ i * sD) * trOn (subgroupFixedVectors (KOs w N) ρ) (a i) := fun i hi => by
    rw [← trOn_smul (fun x hx => fix_of_comm (ha i hi) hx)]
    exact trOn_congr fun x hx => by
      rw [Module.End.mul_apply, tT i hi _ (fix_of_comm (ha i hi) hx)]; rfl
  rw [lhs, rhs, Finset.sum_congr rfl one, Finset.sum_congr rfl two, Finset.mul_sum]
  by_cases hα : ∀ i j, α j ≠ (qw w : ℂ) * α i
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [h2 E w N V ρ (a i) y α r hA (ha i hi) hgen hsc hy hE hα]
    ring
  · push Not at hα
    obtain ⟨i0, j0, e⟩ := hα
    have : sD = 0 := by
      rw [eD, Finset.prod_eq_zero (Finset.mem_univ i0) (Finset.prod_eq_zero (Finset.mem_univ j0) (by rw [e, sub_self])),
        mul_zero]
    simp [this]
end Cg
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace Cg
open ParahoricTrace₂
section gen
variable {Γ H : Type} [Group Γ] [Group H] {p : Γ →* H} {a : H →* Γ} {K₁ : Subgroup Γ} {K₀ : Subgroup H}
  {L : Subgroup p.ker}

theorem slice_smul (S : LocalHeckeLift.Sp p a K₁ K₀) (hL : ∀ l : p.ker, (l : Γ) ∈ K₁ ↔ l ∈ L) {b : Γ → ℤ}
    (hb : ∀ k ∈ K₁, ∀ g, b (k * g) = b g ∧ b (g * k) = b g) {k : p.ker} (hk : k ∈ L) (μ : p.ker ⧸ L) (h : H) :
    b (a h * (k • μ).out) = b (a h * μ.out) := by
  obtain ⟨κ, eκ⟩ := QuotientGroup.mk_out_eq_mul L (k * μ.out)
  rw [Hk.smul_out k μ, eκ, Subgroup.coe_mul, ← mul_assoc, (hb _ ((hL _).2 κ.2) _).2, Subgroup.coe_mul,
    ← mul_assoc, (S.comm h _ k.2).eq, mul_assoc, (hb _ ((hL _).2 hk) _).1]

theorem exists_finite_stable_slice_support (S : LocalHeckeLift.Sp p a K₁ K₀) (hL : ∀ l : p.ker, (l : Γ) ∈ K₁ ↔ l ∈ L) {b : Γ → ℤ}
    (hb : ∀ k ∈ K₁, ∀ g, b (k * g) = b g ∧ b (g * k) = b g) (hfin : {δ : Γ ⧸ K₁ | b δ.out ≠ 0}.Finite) :
    ∃ T : Finset (p.ker ⧸ L), (∀ μ ∉ T, ∀ h, b (a h * μ.out) = 0) ∧ ∀ k ∈ L, ∀ μ ∈ T, k • μ ∈ T := by
  obtain ⟨T₀, hT₀⟩ := exT S hL (fun g k hk => (hb k hk g).2) hfin
  refine ⟨T₀.filter fun μ => ∃ h, b (a h * μ.out) ≠ 0, fun μ hμ h => ?_, fun k hk μ hμ => ?_⟩
  · by_contra e
    by_cases h0 : μ ∈ T₀
    · exact hμ (Finset.mem_filter.2 ⟨h0, h, e⟩)
    · exact e (hT₀ μ h0 h)
  · obtain ⟨h0, h, e⟩ := Finset.mem_filter.1 hμ
    have e' : b (a h * (k • μ).out) ≠ 0 := by rwa [slice_smul S hL hb hk]
    exact Finset.mem_filter.2 ⟨by_contra fun h1 => e' (hT₀ _ h1 h), h, e'⟩
end gen

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {E : Type} [Field E] [NumberField E]
  {w : Pl E} {N : ℕ} [NeZero N] {p : Γ →* GLw w N} {a : GLw w N →* Γ}

theorem orb_comm {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : GLw w N →* Module.End ℂ V} {J : Subgroup (GLw w N)}
    {c : Module.End ℂ V} (hc : ∀ g, c * ρ g = ρ g * c) {x : V} (hx : x ∈ HS.orb ρ (subgroupFixedVectors J ρ)) :
    c x ∈ HS.orb ρ (subgroupFixedVectors J ρ) := by
  have : HS.orb ρ (subgroupFixedVectors J ρ) ≤ (HS.orb ρ (subgroupFixedVectors J ρ)).comap c := by
    refine HS.orb_le (fun g f hf => ?_) fun y hy => HS.le_orb _ (fix_of_comm hc hy)
    rw [Submodule.mem_comap] at hf ⊢
    rw [← Module.End.mul_apply, hc, Module.End.mul_apply]
    exact HS.orb_st _ g _ hf
  exact this hx

theorem orb_top (S : IsCommutingSplitting p a) (hp : Continuous p) (ha : Continuous a) {K : Subgroup Γ} (hKo : IsOpen (K : Set Γ))
    (hKc : IsCompact (K : Set Γ)) (SK : LocalHeckeLift.Sp p a K (KOs w N)) {P : Submodule ℂ (Γ → ℂ)} (hP : D.IsIrreducibleSmoothSubrep Γ P)
    (hne : P ⊓ subgroupFixedVectors K (rt Γ) ≠ ⊥) (x : KernelLevelFixedVectors p K P) :
    x ∈ HS.orb (kernelFixedVectorsRep S K hP.2.2.1) (subgroupFixedVectors (KOs w N) (kernelFixedVectorsRep S K hP.2.2.1)) := by
  set ρV := kernelFixedVectorsRep S K hP.2.2.1
  set O := HS.orb ρV (subgroupFixedVectors (KOs w N) ρV)
  obtain ⟨K₁, hK₁o, hx1⟩ := hP.1 _ x.2.1
  set J := KOs w N ⊓ K₁.comap a
  have hJo : IsOpen (J : Set (GLw w N)) := kos_open.inter (hK₁o.preimage ha)
  set KJ := SplitProductSubgroup S J K
  have SJ := Sp_Km S J K
  have hL := coe_mem_Km_iff S J K
  have hKJo : IsOpen (KJ : Set Γ) := isOpen_splitProductSubgroup S hp ha hJo hKo
  have hKJc : IsCompact (KJ : Set Γ) := isCompact_splitProductSubgroup S hp ha hKc SK hJo inf_le_left hKo le_rfl
  set Wv : Submodule ℂ (KernelLevelFixedVectors p K P) := O ⊓ subgroupFixedVectors J ρV
  set W := Wv.map (KernelLevelFixedVectors p K P).subtype
  have hWfix : W ≤ subgroupFixedVectors KJ (rt Γ) := by
    rintro _ ⟨v, hv, rfl⟩
    exact (mem_fixedVectors_kernelLevel_iff S hP.2.2.1 v).1 hv.2
  have hLm : (K.subgroupOf p.ker).map p.ker.subtype = K ⊓ p.ker := Subgroup.subgroupOf_map_subtype _ _
  have hst : ∀ φ, HFn KJ φ → ∀ z ∈ W, hk KJ (rt Γ) φ z ∈ W := by
    intro φ hφ z hz
    obtain ⟨T, hT, hTs⟩ := exists_finite_stable_slice_support SJ hL hφ.1 hφ.2
    set X : p.ker ⧸ K.subgroupOf p.ker → GLw w N → ℤ := fun μ h => φ (a h * μ.out)
    rw [hk_eq_sum_image_opA SJ hL (rt Γ) (fun g k hk => (hφ.1 k hk g).2) hφ.2 (hWfix hz) T hT X id (fun μ _ h => rfl)]
    refine W.sum_mem fun i hi => ?_
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨v, hv, rfl⟩ := hz
    have hX : ∀ k ∈ K.subgroupOf p.ker, ∀ ν, X (k • ν) = X ν := fun k hk ν =>
      funext fun h => slice_smul SJ hL hφ.1 hk ν h
    set c := opA (rt Γ) T X (X μ)
    have hcQ : ∀ f ∈ KernelLevelFixedVectors p K P, c f ∈ KernelLevelFixedVectors p K P := fun f hf =>
      ⟨kernelSumOperator_mem _ T X _ hP.2.2.1 hf.1, by rw [← hLm]; exact kernelSumOperator_mem_fixedVectors _ T X _ hTs hX (by rw [hLm]; exact hf.2)⟩
    set c' := c.restrict hcQ
    have hc' : ∀ g, c' * ρV g = ρV g * c' := fun g => LinearMap.ext fun f => Subtype.ext (by
      show c (rt Γ (a g) f) = rt Γ (a g) (c f)
      rw [← Module.End.mul_apply, kernelSumOperator_comm (Sp_Km S J K) (rt Γ) T X _ g, Module.End.mul_apply])
    have hsl : HFn J (X μ) := SJ.heckeFunction_slice hφ μ.out.2
    have e := coe_heckeOperator_resRep ((rt Γ).comp a) (KernelLevelFixedVectors p K P) (rt_comp_mem_Qs S hP.2.2.1) (X μ) hsl.2 (c' v)
    refine ⟨hk J ρV (X μ) (c' v), ⟨HS.hk_mem (HS.orb_st _) hsl (orb_comm hc' hv.1),
      Hk.heckeOperator_mem_fixedVectors₃ hsl (fix_of_comm hc' hv.2)⟩, ?_⟩
    exact e
  have key := HS.key hKJo hKJc hWfix hst
  have hPK : P ⊓ subgroupFixedVectors K (rt Γ) ≤ W := fun y hy => by
    have hyQ : y ∈ KernelLevelFixedVectors p K P := ⟨hy.1, Hk.mem_subgroupFixedVectors₂.2 fun l hl => Hk.mem_subgroupFixedVectors₂.1 hy.2 l hl.1⟩
    have hy0 : (⟨y, hyQ⟩ : KernelLevelFixedVectors p K P) ∈ subgroupFixedVectors (KOs w N) ρV := by
      rw [mem_fixedVectors_kernelLevel_iff]; rw [← eq_splitProductSubgroup S SK]; exact hy.2
    exact ⟨⟨y, hyQ⟩, ⟨HS.le_orb _ hy0, Hk.mem_subgroupFixedVectors₂.2 fun g hg => Hk.mem_subgroupFixedVectors₂.1 hy0 g hg.1⟩, rfl⟩
  have hPo : P ≤ HS.orb (rt Γ) W := by
    have h1 : HS.orb (rt Γ) (P ⊓ subgroupFixedVectors K (rt Γ)) = P :=
      (hP.2.2.2 _ (HS.orb_le hP.2.2.1 inf_le_left) (HS.orb_st _)).resolve_left fun h =>
        hne (eq_bot_iff.2 (h ▸ HS.le_orb _))
    rw [← h1]
    exact HS.orb_le (HS.orb_st _) (hPK.trans (HS.le_orb _))
  have hxK : (x : Γ → ℂ) ∈ subgroupFixedVectors KJ (rt Γ) := (mem_fixedVectors_splitProductSubgroup S).2
    ⟨Hk.mem_subgroupFixedVectors₂.2 fun g hg => Hk.mem_subgroupFixedVectors₂.1 hx1 _ hg.2, x.2.2⟩
  obtain ⟨v, hv, e⟩ := key ⟨hPo x.2.1, hxK⟩
  have : v = x := Subtype.ext e
  exact this ▸ hv.1
end Cg
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace Cg
open ParahoricTrace₂
section lvl
variable {G : Type} [Group G] {K₂ K₃ : Subgroup G}

def pj (K₂ K₃ : Subgroup G) (q : (G ⧸ K₂) × (K₂ ⧸ K₃.subgroupOf K₂)) : G ⧸ K₃ :=
  ((q.1.out * (q.2.out : G) : G) : G ⧸ K₃)

theorem cosetPairMap_injective (h : K₃ ≤ K₂) : Function.Injective (pj K₂ K₃) := by
  rintro ⟨δ, κ⟩ ⟨δ', κ'⟩ e
  simp only [pj] at e
  rw [QuotientGroup.eq] at e
  have hδ : δ = δ' := by
    rw [← QuotientGroup.out_eq' δ, ← QuotientGroup.out_eq' δ', QuotientGroup.eq]
    have := mul_mem (mul_mem κ.out.2 (h e)) (inv_mem κ'.out.2)
    simpa [mul_assoc] using this
  subst hδ
  refine Prod.ext rfl ?_
  show κ = κ'
  rw [← QuotientGroup.out_eq' κ, ← QuotientGroup.out_eq' κ', QuotientGroup.eq, Subgroup.mem_subgroupOf]
  simpa [mul_assoc] using e

theorem surjective_pj (h : K₃ ≤ K₂) : Function.Surjective (pj K₂ K₃) := by
  intro ε
  obtain ⟨k, ek⟩ := QuotientGroup.mk_out_eq_mul K₂ ε.out
  refine ⟨(((ε.out : G) : G ⧸ K₂), (((k : K₂)⁻¹ : K₂) : K₂ ⧸ K₃.subgroupOf K₂)), ?_⟩
  obtain ⟨j, ej⟩ := QuotientGroup.mk_out_eq_mul (K₃.subgroupOf K₂) ((k : K₂)⁻¹)
  conv_rhs => rw [← QuotientGroup.out_eq' ε]
  simp only [pj]
  rw [QuotientGroup.eq, ek, ej]
  have : (ε.out * (k : G) * (((k : K₂)⁻¹ * (j : K₂) : K₂) : G))⁻¹ * ε.out = ((j : K₂) : G)⁻¹ := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    group
  rw [this]
  exact inv_mem (Subgroup.mem_subgroupOf.1 j.2)

variable [Fintype (K₂ ⧸ K₃.subgroupOf K₂)] {V : Type} [AddCommGroup V] [Module ℂ V]

def levelCosetSum (K₂ K₃ : Subgroup G) [Fintype (K₂ ⧸ K₃.subgroupOf K₂)] (φ : G → ℤ) (g : G) : ℤ :=
  ∑ κ : K₂ ⧸ K₃.subgroupOf K₂, φ (g * κ.out)

theorem levelCosetSum_mul_left {φ : G → ℤ} {k g : G} (hk : ∀ g, φ (k * g) = φ g) : levelCosetSum K₂ K₃ φ (k * g) = levelCosetSum K₂ K₃ φ g := by
  simp only [levelCosetSum, mul_assoc, hk]

theorem levelCosetSum_mul_right (h : K₃ ≤ K₂) {φ : G → ℤ} (hφ : ∀ g, ∀ k ∈ K₃, φ (g * k) = φ g) {k : G} (hk : k ∈ K₂)
    (g : G) : levelCosetSum K₂ K₃ φ (g * k) = levelCosetSum K₂ K₃ φ g := by
  unfold levelCosetSum
  refine Fintype.sum_equiv (MulAction.toPerm (⟨k, hk⟩ : K₂)) _ _ fun κ => ?_
  show φ (g * k * κ.out) = φ (g * ((⟨k, hk⟩ : K₂) • κ).out)
  obtain ⟨j, ej⟩ := QuotientGroup.mk_out_eq_mul (K₃.subgroupOf K₂) ((⟨k, hk⟩ : K₂) * κ.out)
  rw [Hk.smul_out, ej, Subgroup.coe_mul, Subgroup.coe_mul, ← mul_assoc, ← mul_assoc,
    hφ _ _ (Subgroup.mem_subgroupOf.1 j.2)]

theorem mk_cosetPairMap_out (h : K₃ ≤ K₂) (q : (G ⧸ K₂) × (K₂ ⧸ K₃.subgroupOf K₂)) :
    (((pj K₂ K₃ q).out : G) : G ⧸ K₂) = q.1 := by
  obtain ⟨j, ej⟩ := QuotientGroup.mk_out_eq_mul K₃ (q.1.out * (q.2.out : G))
  simp only [pj]
  rw [ej]
  conv_rhs => rw [← QuotientGroup.out_eq' q.1]
  rw [QuotientGroup.eq]
  have : (q.1.out * ↑q.2.out * ↑j)⁻¹ * q.1.out = ((j : G))⁻¹ * ((q.2.out : G))⁻¹ := by group
  rw [this]
  exact mul_mem (inv_mem (h j.2)) (inv_mem q.2.out.2)

theorem hk_eq_hk_lift2 (h : K₃ ≤ K₂) (ρ : G →* Module.End ℂ V) {φ : G → ℤ} (hφ : ∀ g, ∀ k ∈ K₃, φ (g * k) = φ g)
    (hfin : {δ : G ⧸ K₃ | φ δ.out ≠ 0}.Finite) {y : V} (hy : y ∈ subgroupFixedVectors K₂ ρ) :
    hk K₃ ρ φ y = hk K₂ ρ (levelCosetSum K₂ K₃ φ) y := by
  set S₃ := hfin.toFinset
  set S₂ := S₃.image fun ε : G ⧸ K₃ => ((ε.out : G) : G ⧸ K₂)
  have hpj : ∀ q, φ (pj K₂ K₃ q).out = φ (q.1.out * q.2.out) := fun q => LocalHeckeLift.out_r hφ _
  have mem2 : ∀ q : (G ⧸ K₂) × (K₂ ⧸ K₃.subgroupOf K₂), φ (q.1.out * q.2.out) ≠ 0 → q.1 ∈ S₂ := fun q e =>
    Finset.mem_image.2 ⟨pj K₂ K₃ q, hfin.mem_toFinset.2 (by show φ (pj K₂ K₃ q).out ≠ 0; rw [hpj]; exact e),
      mk_cosetPairMap_out h q⟩
  have hS₂ : ∀ δ ∉ S₂, levelCosetSum K₂ K₃ φ δ.out = 0 := fun δ hδ =>
    Finset.sum_eq_zero fun κ _ => by_contra fun e => hδ (mem2 (δ, κ) e)
  have hT : ∀ ε ∉ (S₂ ×ˢ Finset.univ).image (pj K₂ K₃), φ ε.out = 0 := by
    intro ε hε
    by_contra e
    obtain ⟨q, rfl⟩ := surjective_pj h ε
    rw [hpj] at e
    exact hε (Finset.mem_image.2 ⟨q, Finset.mem_product.2 ⟨mem2 q e, Finset.mem_univ _⟩, rfl⟩)
  have hG : ∀ g, ∀ k ∈ K₃, (fun g => φ g • ρ g y) (g * k) = (fun g => φ g • ρ g y) g := fun g k hk => by
    simp only [hφ g k hk, Hk.fix_mul hy g (h hk)]
  rw [Hk.hk_apply_eq_sum_of_support_subset φ _ hT, Hk.hk_apply_eq_sum_of_support_subset _ S₂ hS₂, Finset.sum_image (fun q _ q' _ e => cosetPairMap_injective h e),
    Finset.sum_product]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [levelCosetSum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have e1 := LocalHeckeLift.out_r (K := K₃) (G := fun g => φ g • ρ g y) hG (δ.out * κ.out)
  show φ (pj K₂ K₃ (δ, κ)).out • ρ (pj K₂ K₃ (δ, κ)).out y = _
  rw [show pj K₂ K₃ (δ, κ) = ((δ.out * (κ.out : G) : G) : G ⧸ K₃) from rfl, e1]
  simp only [map_mul, Module.End.mul_apply, Hk.mem_subgroupFixedVectors₂.1 hy _ κ.out.2]
end lvl
end Cg
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace Cg
open ParahoricTrace₂
section lvl
variable {G : Type} [Group G] {K₂ K₃ : Subgroup G} [Fintype (K₂ ⧸ K₃.subgroupOf K₂)]

theorem levelCosetSum_finite_support (h : K₃ ≤ K₂) {φ : G → ℤ} (hφ : ∀ g, ∀ k ∈ K₃, φ (g * k) = φ g)
    (hfin : {δ : G ⧸ K₃ | φ δ.out ≠ 0}.Finite) : {δ : G ⧸ K₂ | levelCosetSum K₂ K₃ φ δ.out ≠ 0}.Finite := by
  refine (hfin.image fun ε : G ⧸ K₃ => ((ε.out : G) : G ⧸ K₂)).subset fun δ hδ => ?_
  obtain ⟨κ, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero hδ
  refine ⟨pj K₂ K₃ (δ, κ), ?_, mk_cosetPairMap_out h _⟩
  show φ (pj K₂ K₃ (δ, κ)).out ≠ 0
  rw [show pj K₂ K₃ (δ, κ) = ((δ.out * (κ.out : G) : G) : G ⧸ K₃) from rfl, LocalHeckeLift.out_r hφ]; exact e
end lvl

variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N] {V : Type} [AddCommGroup V]
  [Module ℂ V]

theorem hk_apply_eq_finsum {G : Type} [Group G] {K : Subgroup G} (ρ : G →* Module.End ℂ V) {φ : G → ℤ}
    (hfin : {δ : G ⧸ K | φ δ.out ≠ 0}.Finite) (y : V) : hk K ρ φ y = ∑ᶠ δ : G ⧸ K, φ δ.out • ρ δ.out y := by
  have hS : ∀ δ ∉ hfin.toFinset, φ δ.out = 0 := fun δ hδ => by by_contra e; exact hδ (hfin.mem_toFinset.2 e)
  rw [Hk.hk_apply_eq_sum_of_support_subset φ _ hS]
  refine (finsum_eq_sum_of_support_subset _ fun δ hδ => ?_).symm
  by_contra e
  exact hδ (by show φ δ.out • _ = 0; rw [hS δ (fun h' => e (Finset.mem_coe.2 h')), zero_smul])

theorem hk_mem_fixK_KPw_of_LR {ρ : GLw w N →* Module.End ℂ V} {B : GLw w N → ℤ} (hB : LR w N B) {y : V}
    (hy : y ∈ subgroupFixedVectors (KOs w N) ρ) : hk (KOs w N) ρ B y ∈ subgroupFixedVectors (KPw w N) ρ := by
  refine Hk.mem_subgroupFixedVectors₂.2 fun k hk => ?_
  have hf : (Function.support fun δ : GLw w N ⧸ KOs w N => B δ.out • ρ δ.out y).Finite :=
    hB.2.2.subset fun δ hδ => fun e => hδ (by simp only [e, zero_smul])
  have hG : ∀ g, ∀ j ∈ KOs w N, (fun g => B g • ρ g y) (g * j) = (fun g => B g • ρ g y) g := fun g j hj => by
    simp only [hB.2.1 j hj g, Hk.fix_mul hy g hj]
  rw [hk_apply_eq_finsum ρ hB.2.2 y, map_finsum _ hf]
  refine Eq.trans ?_ (LocalHeckeLift.fs_left (U := KOs w N) (f := fun g => B g • ρ g y) (k : GLw w N) hG)
  refine finsum_congr fun δ => ?_
  simp only [map_zsmul, hB.1 k hk, map_mul, Module.End.mul_apply]

theorem hk_indicator_one_apply {G : Type} [Group G] {K : Subgroup G} {ρ : G →* Module.End ℂ V} {y : V} (hy : y ∈ subgroupFixedVectors K ρ) :
    hk K ρ ((K : Set G).indicator 1) y = y := by
  have hS : ∀ δ ∉ ({((1 : G) : G ⧸ K)} : Finset (G ⧸ K)), (K : Set G).indicator 1 δ.out = (0 : ℤ) := by
    intro δ hδ
    refine Set.indicator_of_notMem (fun h => hδ ?_) _
    rw [Finset.mem_singleton, ← QuotientGroup.out_eq' δ, QuotientGroup.eq]
    simpa using h
  rw [Hk.hk_apply_eq_sum_of_support_subset _ _ hS, Finset.sum_singleton]
  obtain ⟨k, ek⟩ := QuotientGroup.mk_out_eq_mul K (1 : G)
  rw [ek, one_mul, Set.indicator_of_mem k.2, Pi.one_apply, one_smul, Hk.mem_subgroupFixedVectors₂.1 hy k k.2]

theorem indicator_one_heckeFunction {G : Type} [Group G] {K : Subgroup G} : HFn K ((K : Set G).indicator 1) := by
  refine ⟨fun k hk g => ⟨?_, ?_⟩, ?_⟩
  · by_cases h : g ∈ K
    · rw [Set.indicator_of_mem (mul_mem hk h), Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (by simpa using mul_mem (inv_mem hk) h')]
  · by_cases h : g ∈ K
    · rw [Set.indicator_of_mem (mul_mem h hk), Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (by simpa using mul_mem h' (inv_mem hk))]
  · refine (Set.finite_singleton ((1 : G) : G ⧸ K)).subset fun δ hδ => ?_
    by_contra e
    apply hδ
    refine Set.indicator_of_notMem (fun h => e ?_) _
    rw [Set.mem_singleton_iff, ← QuotientGroup.out_eq' δ, QuotientGroup.eq]
    simpa using h

theorem gen_loc (ρ : GLw w N →* Module.End ℂ V) (horb : ∀ x : V, x ∈ HS.orb ρ (subgroupFixedVectors (KOs w N) ρ)) :
    subgroupFixedVectors (KPw w N) ρ = ⨆ (B : {B // LR w N B}), (subgroupFixedVectors (KOs w N) ρ).map (hk (KOs w N) ρ B.1) := by
  have : Finite (KOs w N ⧸ (KPw w N).subgroupOf (KOs w N)) := HS.fin_idx ParahoricTrace₂.kos_cpt parahoric_open
  let _ := Fintype.ofFinite (KOs w N ⧸ (KPw w N).subgroupOf (KOs w N))
  refine le_antisymm ?_ (iSup_le fun B => ?_)
  swap
  · rintro _ ⟨y, hy, rfl⟩; exact hk_mem_fixK_KPw_of_LR B.2 hy
  set W' := Submodule.span ℂ {z | ∃ φ, HFn (KPw w N) φ ∧ ∃ y ∈ subgroupFixedVectors (KOs w N) ρ, z = hk (KPw w N) ρ φ y}
  have ha : W' ≤ ⨆ (B : {B // LR w N B}), (subgroupFixedVectors (KOs w N) ρ).map (hk (KOs w N) ρ B.1) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨φ, hφ, y, hy, rfl⟩
    have hB : LR w N (levelCosetSum (KOs w N) (KPw w N) φ) :=
      ⟨fun k hk g => levelCosetSum_mul_left fun g => (hφ.1 k hk g).1, fun k hk g => levelCosetSum_mul_right ParahoricTrace₂.localParahoric_le_integral
        (fun g j hj => (hφ.1 j hj g).2) hk g, levelCosetSum_finite_support ParahoricTrace₂.localParahoric_le_integral (fun g j hj => (hφ.1 j hj g).2) hφ.2⟩
    rw [hk_eq_hk_lift2 ParahoricTrace₂.localParahoric_le_integral ρ (fun g j hj => (hφ.1 j hj g).2) hφ.2 hy]
    exact Submodule.mem_iSup_of_mem (⟨_, hB⟩ : {B // LR w N B}) ⟨y, hy, rfl⟩
  have hb : W' ≤ subgroupFixedVectors (KPw w N) ρ := Submodule.span_le.2 fun _ ⟨φ, hφ, y, hy, e⟩ =>
    e ▸ Hk.heckeOperator_mem_fixedVectors₃ hφ (Hk.mem_subgroupFixedVectors₂.2 fun k hk => Hk.mem_subgroupFixedVectors₂.1 hy k (ParahoricTrace₂.localParahoric_le_integral hk))
  have hc : ∀ ψ, HFn (KPw w N) ψ → ∀ x ∈ W', hk (KPw w N) ρ ψ x ∈ W' := by
    intro ψ hψ x hx
    have : W' ≤ W'.comap (hk (KPw w N) ρ ψ) := Submodule.span_le.2 fun _ ⟨φ, hφ, y, hy, e⟩ => by
      rw [e]
      show hk (KPw w N) ρ ψ (hk (KPw w N) ρ φ y) ∈ W'
      rw [← Hk.heckeOperator_conv hψ hφ (Hk.mem_subgroupFixedVectors₂.2 fun k hk => Hk.mem_subgroupFixedVectors₂.1 hy k (ParahoricTrace₂.localParahoric_le_integral hk))]
      exact Submodule.subset_span ⟨_, Hk.conv_heckeFunction hψ hφ, y, hy, rfl⟩
    exact this hx
  have hd : subgroupFixedVectors (KOs w N) ρ ≤ W' := fun y hy => by
    have h1 := hk_indicator_one_apply (K := KPw w N) (ρ := ρ) (Hk.mem_subgroupFixedVectors₂.2 fun k hk => Hk.mem_subgroupFixedVectors₂.1 hy k (ParahoricTrace₂.localParahoric_le_integral hk))
    rw [← h1]
    exact Submodule.subset_span ⟨_, indicator_one_heckeFunction, y, hy, rfl⟩
  have key := HS.key parahoric_open ParahoricTrace₂.isCompact_localParahoric hb hc
  intro x hx
  exact ha (key ⟨HS.orb_le (HS.orb_st _) (hd.trans (HS.le_orb _)) (horb x), hx⟩)
end Cg
end UnitarySimilitudeShimura
end
end
