import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTrace.SummandTraceIdentity
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.ParabolicSubgroup
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace Cg
open ParahoricTrace₂
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} {ψ : Spl B N w} [NeZero N]
  (J : B1.Inc (C := C) ψ)
include J

theorem sdJ : IsCommutingSplitting (cwG ψ) J.ι := ⟨J.splitComponentGL_inclusion, J.comm⟩

theorem parahoricLevel_eq_splitProductSubgroup {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} (hK : GoodAt E₀ K ψ) : LineStabiliser K ψ = SplitProductSubgroup (sdJ J) (KPw w N) K := by
  refine le_antisymm ((Subgroup.closure_le _).2 fun δ hδ => ⟨?_, ?_⟩) fun δ hδ => ?_
  · rw [mem_localParahoric_iff]
    exact ⟨J.w_K hK hδ.1, fun i hi => hδ.2 i hi⟩
  · exact J.rest_K hK hδ.1
  · rw [dec_rest (p := cwG ψ) (a := J.ι) δ]
    refine mul_mem (Subgroup.subset_closure ⟨J.ι_K hK (mem_localParahoric_iff.1 hδ.1).1, fun i hi => ?_⟩)
      (Subgroup.subset_closure ⟨hδ.2, fun i hi => ?_⟩)
    · rw [← B1.val_splitComponentGL, J.splitComponentGL_inclusion]; exact (mem_localParahoric_iff.1 hδ.1).2 i hi
    · rw [← B1.val_splitComponentGL, (sdJ J).p_rest, Units.val_one, Matrix.one_apply_ne hi, map_zero]; exact zero_lt_one

theorem localEmbedding_mem_levi {g : GLw w N} (hg : g ∈ Mw w N) : J.ι g ∈ MM (C := C) ψ := by
  rw [J.iota_mem_levi]
  exact ⟨fun i hi => ((mem_localLevi_iff.1 hg) i hi).1, fun j hj => ((mem_localLevi_iff.1 hg) j hj).2⟩

theorem mem_levi_of_localComponent_eq_one₂ {δ : UnitarySimilitudeGroupType B C} (h : cwG ψ δ = 1) : δ ∈ MM (C := C) ψ := by
  rw [J.mem_levi_aux, ← B1.val_splitComponentGL, h, Units.val_one]; exact B1.bd_one

theorem localComponent_mem_localLevi₂ {δ : UnitarySimilitudeGroupType B C} (h : δ ∈ MM (C := C) ψ) : cwG ψ δ ∈ Mw w N := by
  rw [J.mem_levi_aux] at h
  exact mem_localLevi_iff.2 fun i hi => ⟨h.1 i hi, h.2 i hi⟩

theorem isUni_iff {n : UnitarySimilitudeGroupType B C} : IsUni ψ n ↔ n = J.ι (cwG ψ n) ∧ IsUniW w N (cwG ψ n) :=
  ⟨fun h => ⟨J.isLocalAtPlace_iff.1 h.1, h.2⟩, fun h => ⟨J.isLocalAtPlace_iff.2 h.1, h.2⟩⟩

theorem constantTerm_slice₂ {K : Subgroup (UnitarySimilitudeGroupType B C)} (SK : LocalHeckeLift.Sp (cwG ψ) J.ι K (KOs w N)) {φ : UnitarySimilitudeGroupType B C → ℤ}
    (hφ : ∀ g, ∀ k ∈ K, φ (g * k) = φ g) (m : MM (C := C) ψ) {h : GLw w N} {l : UnitarySimilitudeGroupType B C} (hl : cwG ψ l = 1)
    (e : m.1 = J.ι h * l) : ct K ψ φ m = ctW w N (fun g => φ (J.ι g * l)) h := by
  unfold ct ctW
  set G : UnitarySimilitudeGroupType B C → ℤ := fun g => if ∃ n, IsUni ψ n ∧ ((n * m.1 : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K) = (g : UnitarySimilitudeGroupType B C ⧸ K)
    then φ g else 0
  have h1 : ∀ δ : UnitarySimilitudeGroupType B C ⧸ K, (if ∃ n, IsUni ψ n ∧ ((n * m.1 : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K) = δ then φ δ.out else 0)
      = G δ.out := fun δ => by simp only [G, QuotientGroup.out_eq']
  have hGr : ∀ g, ∀ k ∈ K, G (g * k) = G g := fun g k hk => by
    simp only [G, QuotientGroup.mk_mul_of_mem g hk, hφ g k hk]
  have hGs : ∀ g, G g ≠ 0 → ∃ h', ∃ k ∈ K, g = J.ι h' * l * k := by
    intro g hg
    have hne : ∃ n, IsUni ψ n ∧ ((n * m.1 : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K) = (g : UnitarySimilitudeGroupType B C ⧸ K) := by
      by_contra x; exact hg (if_neg x)
    obtain ⟨n, hn, he⟩ := hne
    rw [QuotientGroup.eq] at he
    refine ⟨cwG ψ n * h, _, he, ?_⟩
    rw [map_mul, ← ((isUni_iff J).1 hn).1, mul_assoc n, ← e]
    group
  rw [finsum_congr h1, SK.sum_sl hl G hGr hGs]
  refine finsum_congr fun η => ?_
  simp only [G]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨n, hn, he⟩
    refine ⟨cwG ψ n, ((isUni_iff J).1 hn).2, ?_⟩
    have e2 : n * m.1 = J.ι (cwG ψ n * h) * l := by
      rw [e, map_mul, ← ((isUni_iff J).1 hn).1, mul_assoc]
    rw [e2] at he
    have := SK.mk_eq hl he
    rwa [QuotientGroup.out_eq'] at this
  · rintro ⟨nw, hn, he⟩
    refine ⟨J.ι nw, (isUni_iff J).2 ⟨by rw [J.splitComponentGL_inclusion], by rw [J.splitComponentGL_inclusion]; exact hn⟩, ?_⟩
    rw [e, ← mul_assoc, ← map_mul, ← SK.sl_mk hl, he]
    rfl
end Cg
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace Cg
open ParahoricTrace₂
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} {ψ : Spl B N w} [NeZero N]
  (J : B1.Inc (C := C) ψ)
include J

theorem localComponentHom_eq_one_of_isOppositeCentral {E₀ : Fld} {q : ℚ} {c : UnitarySimilitudeGroupType B C} (h : IsOppositeCentral E₀ w q c) : cwG ψ c = 1 :=
  Units.ext (by rw [B1.val_splitComponentGL]; exact B1.localComponent_eq_one_of_isOppositeCentral h)

theorem u_dec {E₀ : Fld} {r : ℕ} {u : MM (C := C) ψ} {c : UnitarySimilitudeGroupType B C} (hu : IsUOperatorElement ψ E₀ r u c) :
    u.1 = J.ι (cwG ψ u.1) * c := by
  have h := J.isLocalAtPlace_iff.1 hu.2.1
  rw [map_mul, map_inv, localComponentHom_eq_one_of_isOppositeCentral J hu.1, inv_one, mul_one] at h
  exact eq_mul_of_mul_inv_eq h

theorem isDiagFirstEntryValuation_of {E₀ : Fld} {r : ℕ} {u : MM (C := C) ψ} {c : UnitarySimilitudeGroupType B C} (hu : IsUOperatorElement ψ E₀ r u c) :
    IsDiagFirstEntryValuation w N r (cwG ψ u.1) := ⟨localComponent_mem_localLevi₂ J u.2, hu.2.2.1, hu.2.2.2⟩

theorem heckeFunction_central_mul₂ {K' : Subgroup (UnitarySimilitudeGroupType B C)} {F : UnitarySimilitudeGroupType B C → ℤ} (hF : HFn K' F) {c : UnitarySimilitudeGroupType B C}
    (hcz : c ∈ Subgroup.center (UnitarySimilitudeGroupType B C)) : HFn K' fun g => F (c * g) := by
  have hc : ∀ g, g * c = c * g := fun g => Subgroup.mem_center_iff.1 hcz g
  refine ⟨fun x hx g => ⟨?_, ?_⟩, ?_⟩
  · show F (c * (x * g)) = F (c * g)
    rw [← mul_assoc, ← hc, mul_assoc, (hF.1 x hx _).1]
  · show F (c * (g * x)) = F (c * g)
    rw [← mul_assoc, (hF.1 x hx _).2]
  · refine (hF.2.preimage (MulAction.injective c).injOn).subset fun δ hδ => ?_
    show F (c • δ).out ≠ 0
    rw [Hk.smul_out, LocalHeckeLift.out_r (fun g x hx => (hF.1 x hx g).2)]
    exact hδ

theorem ext_slice {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} (SK : LocalHeckeLift.Sp (cwG ψ) J.ι K (KOs w N))
    (SP : LocalHeckeLift.Sp (cwG ψ) J.ι (LineStabiliser K ψ) (KPw w N)) {T : UnitarySimilitudeGroupType B C → ℤ} (hT : ∀ g, ∀ k ∈ K, T (g * k) = T g) {r : ℕ}
    {u : MM (C := C) ψ} {c : UnitarySimilitudeGroupType B C} (hu : IsUOperatorElement ψ E₀ r u c) (hcz : c ∈ Subgroup.center (UnitarySimilitudeGroupType B C))
    {F : UnitarySimilitudeGroupType B C → ℤ} (hF : Ext K ψ (fun m => ct K ψ T (m * u⁻¹)) F) {l : UnitarySimilitudeGroupType B C} (hl : cwG ψ l = 1) :
    IsParahoricExtensionOfLeviFunction w N (fun m => ctW w N (fun g => T (J.ι g * l)) (m.1 * (cwG ψ u.1)⁻¹)) (fun h => F (c * (J.ι h * l))) := by
  have hc1 := localComponentHom_eq_one_of_isOppositeCentral J hu.1
  have hc : ∀ g, g * c = c * g := fun g => Subgroup.mem_center_iff.1 hcz g
  have hcM : c ∈ MM (C := C) ψ := mem_levi_of_localComponent_eq_one₂ J hc1
  have hlM : l ∈ MM (C := C) ψ := mem_levi_of_localComponent_eq_one₂ J hl
  set uw := cwG ψ u.1
  have hu' := u_dec J hu
  set fg : MM (C := C) ψ → ℤ := fun m => ct K ψ T (m * u⁻¹)
  let Mm : Mw w N → MM (C := C) ψ := fun m => ⟨c * (J.ι m.1 * l), mul_mem hcM (mul_mem (localEmbedding_mem_levi J m.2) hlM)⟩
  have hcw : ∀ m : Mw w N, cwG ψ (Mm m).1 = m.1 := fun m => by
    show cwG ψ (c * (J.ι m.1 * l)) = m.1
    rw [map_mul, map_mul, hc1, J.splitComponentGL_inclusion, hl, one_mul, mul_one]
  have key : ∀ m : Mw w N, ctW w N (fun g => T (J.ι g * l)) (m.1 * uw⁻¹) = fg (Mm m) := by
    intro m
    refine (constantTerm_slice₂ J SK hT (Mm m * u⁻¹) hl ?_).symm
    show c * (J.ι m.1 * l) * u.1⁻¹ = _
    have h2 : l * (J.ι uw)⁻¹ = (J.ι uw)⁻¹ * l := by rw [← map_inv]; exact (J.comm _ l hl).eq.symm
    rw [hu', mul_inv_rev, ← hc (J.ι m.1 * l), map_mul, map_inv]
    calc J.ι m.1 * l * c * (c⁻¹ * (J.ι uw)⁻¹) = J.ι m.1 * (l * (J.ι uw)⁻¹) := by group
      _ = _ := by rw [h2]; group
  have hfr : ∀ g, ∀ x ∈ K.subgroupOf (MM (C := C) ψ), fg (g * x) = fg g := fun g x hx => (hF.hf.1 x hx g).2
  have hMl : ∀ x : Mw w N, ∀ m : Mw w N, Mm (x * m) = ⟨J.ι x.1, localEmbedding_mem_levi J x.2⟩ * Mm m := fun x m =>
    Subtype.ext (by
      show c * (J.ι (x.1 * m.1) * l) = J.ι x.1 * (c * (J.ι m.1 * l))
      rw [map_mul, mul_assoc (J.ι x.1), ← mul_assoc c, ← hc (J.ι x.1), mul_assoc])
  have hMr : ∀ x : Mw w N, ∀ m : Mw w N, Mm (m * x) = Mm m * ⟨J.ι x.1, localEmbedding_mem_levi J x.2⟩ := fun x m =>
    Subtype.ext (by
      show c * (J.ι (m.1 * x.1) * l) = c * (J.ι m.1 * l) * J.ι x.1
      rw [map_mul, mul_assoc (J.ι m.1), (J.comm x.1 l hl).eq]; group)
  have hKx : ∀ x ∈ (KOs w N).subgroupOf (Mw w N), (⟨J.ι x.1, localEmbedding_mem_levi J x.2⟩ : MM (C := C) ψ) ∈
      K.subgroupOf (MM (C := C) ψ) := fun x hx => Subgroup.mem_subgroupOf.2 (SK.aK _ (Subgroup.mem_subgroupOf.1 hx))
  refine ⟨⟨fun x hx m => ⟨?_, ?_⟩, ?_⟩, fun m hm => ?_, SP.heckeFunction_slice (heckeFunction_central_mul₂ J hF.hF hcz) hl,
    fun m hm => ?_, fun g hg => ?_⟩
  · show ctW w N _ ((x * m).1 * uw⁻¹) = ctW w N _ (m.1 * uw⁻¹)
    rw [key, key, hMl, (hF.hf.1 _ (hKx x hx) _).1]
  · show ctW w N _ ((m * x).1 * uw⁻¹) = ctW w N _ (m.1 * uw⁻¹)
    rw [key, key, hMr, hfr _ _ (hKx x hx)]
  ·
    let Φ : Mw w N ⧸ (KOs w N).subgroupOf (Mw w N) → MM (C := C) ψ ⧸ K.subgroupOf (MM (C := C) ψ) :=
      fun η => ((Mm η.out : MM (C := C) ψ) : MM (C := C) ψ ⧸ K.subgroupOf (MM (C := C) ψ))
    have hΦ : Function.Injective Φ := by
      intro η η' e
      simp only [Φ] at e
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at e
      have e2 : (((Mm η.out)⁻¹ * Mm η'.out : MM (C := C) ψ) : UnitarySimilitudeGroupType B C) = J.ι (η.out.1⁻¹ * η'.out.1) := by
        show (c * (J.ι η.out.1 * l))⁻¹ * (c * (J.ι η'.out.1 * l)) = _
        have h3 : (c * (J.ι η.out.1 * l))⁻¹ * (c * (J.ι η'.out.1 * l)) = l⁻¹ * (J.ι (η.out.1⁻¹ * η'.out.1) * l) := by
          rw [map_mul, map_inv]; group
        rw [h3, (J.comm _ l hl).eq, inv_mul_cancel_left]
      rw [e2] at e
      have e3 := SK.pK _ e
      rw [J.splitComponentGL_inclusion] at e3
      rw [← QuotientGroup.out_eq' η, ← QuotientGroup.out_eq' η', QuotientGroup.eq, Subgroup.mem_subgroupOf]
      exact e3
    refine (hF.hf.2.preimage hΦ.injOn).subset fun η hη => ?_
    have hη' : ctW w N (fun g => T (J.ι g * l)) (η.out.1 * uw⁻¹) ≠ 0 := hη
    show fg (Φ η).out ≠ 0
    rw [LocalHeckeLift.out_r hfr, ← key]; exact hη'
  ·
    have hm' : ctW w N (fun g => T (J.ι g * l)) (m.1 * uw⁻¹) ≠ 0 := hm
    rw [key] at hm'
    have hs := hF.sl _ hm'
    refine ⟨fun i hi => ?_, fun i j hi hj => ?_⟩
    · have := hs.1 i hi; rwa [← B1.val_splitComponentGL, hcw] at this
    · have := hs.2 i j hi hj; rwa [← B1.val_splitComponentGL, hcw] at this
  · show F (c * (J.ι m.1 * l)) = ctW w N _ (m.1 * uw⁻¹)
    rw [key]
    refine hF.res (Mm m) ⟨fun i hi => ?_, fun i j hi hj => ?_⟩
    · rw [← B1.val_splitComponentGL, hcw]; exact hm.1 i hi
    · rw [← B1.val_splitComponentGL, hcw]; exact hm.2 i j hi hj
  · obtain ⟨α', hα', β', hβ', m', hm', e'⟩ := hF.supp _ hg
    refine ⟨cwG ψ α', SP.pK _ hα', cwG ψ β', SP.pK _ hβ', ⟨cwG ψ m'.1, localComponent_mem_localLevi₂ J m'.2⟩,
      ⟨fun i hi => ?_, fun i j hi hj => ?_⟩, ?_⟩
    · rw [B1.val_splitComponentGL]; exact hm'.1 i hi
    · rw [B1.val_splitComponentGL]; exact hm'.2 i j hi hj
    · have := congrArg (cwG ψ) e'
      rw [map_mul, map_mul, map_mul, map_mul, hc1, J.splitComponentGL_inclusion, hl, one_mul, mul_one] at this
      exact this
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
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]
  {p : Γ →* GLw w N} {a : GLw w N →* Γ} (S : IsCommutingSplitting p a) {K : Subgroup Γ} {P : Submodule ℂ (Γ → ℂ)}
  (hP : ∀ g, ∀ f ∈ P, rt Γ g f ∈ P)

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
theorem map_subgroupOf_ker_eq_inf : (K.subgroupOf p.ker).map p.ker.subtype = K ⊓ p.ker := Subgroup.subgroupOf_map_subtype _ _
include hP

theorem operator_mem_kernelLevelFixedVectors (T₀ : Finset (p.ker ⧸ K.subgroupOf p.ker)) (hTs : ∀ k ∈ K.subgroupOf p.ker, ∀ μ ∈ T₀, k • μ ∈ T₀)
    {ι : Type} (X : p.ker ⧸ K.subgroupOf p.ker → ι) (hX : ∀ k ∈ K.subgroupOf p.ker, ∀ μ, X (k • μ) = X μ) (i : ι) :
    ∀ f ∈ KernelLevelFixedVectors p K P, opA (rt Γ) T₀ X i f ∈ KernelLevelFixedVectors p K P := fun f hf =>
  ⟨kernelSumOperator_mem _ T₀ X i hP hf.1, by rw [← map_subgroupOf_ker_eq_inf]; exact kernelSumOperator_mem_fixedVectors _ T₀ X i hTs hX (by rw [map_subgroupOf_ker_eq_inf]; exact hf.2)⟩

def Aop (T₀ : Finset (p.ker ⧸ K.subgroupOf p.ker)) (hTs : ∀ k ∈ K.subgroupOf p.ker, ∀ μ ∈ T₀, k • μ ∈ T₀)
    {ι : Type} (X : p.ker ⧸ K.subgroupOf p.ker → ι) (hX : ∀ k ∈ K.subgroupOf p.ker, ∀ μ, X (k • μ) = X μ) (i : ι) :
    Module.End ℂ (KernelLevelFixedVectors p K P) :=
  (opA (rt Γ) T₀ X i).restrict (operator_mem_kernelLevelFixedVectors hP T₀ hTs X hX i)

theorem Aop_comm (T₀ : Finset (p.ker ⧸ K.subgroupOf p.ker)) (hTs : ∀ k ∈ K.subgroupOf p.ker, ∀ μ ∈ T₀, k • μ ∈ T₀)
    {ι : Type} (X : p.ker ⧸ K.subgroupOf p.ker → ι) (hX : ∀ k ∈ K.subgroupOf p.ker, ∀ μ, X (k • μ) = X μ) (i : ι)
    (g : GLw w N) : Aop hP T₀ hTs X hX i * kernelFixedVectorsRep S K hP g = kernelFixedVectorsRep S K hP g * Aop hP T₀ hTs X hX i :=
  LinearMap.ext fun f => Subtype.ext (by
    show opA (rt Γ) T₀ X i (rt Γ (a g) f) = rt Γ (a g) (opA (rt Γ) T₀ X i f)
    rw [← Module.End.mul_apply, kernelSumOperator_comm (Sp_Km S ⊤ ⊤) (rt Γ) T₀ X i g, Module.End.mul_apply])

theorem hk_Km_eq_sum_image {J : Subgroup (GLw w N)} {b : Γ → ℤ} (hb : HFn (SplitProductSubgroup S J K) b) (T₀ : Finset (p.ker ⧸ K.subgroupOf p.ker))
    (hT : ∀ μ ∉ T₀, ∀ h, b (a h * μ.out) = 0) (hTs : ∀ k ∈ K.subgroupOf p.ker, ∀ μ ∈ T₀, k • μ ∈ T₀)
    {ι : Type} (X : p.ker ⧸ K.subgroupOf p.ker → ι) (hX : ∀ k ∈ K.subgroupOf p.ker, ∀ μ, X (k • μ) = X μ)
    (Bf : ι → GLw w N → ℤ) (hB : ∀ μ ∈ T₀, ∀ h, b (a h * μ.out) = Bf (X μ) h)
    (hBf : ∀ μ ∈ T₀, {δ : GLw w N ⧸ J | Bf (X μ) δ.out ≠ 0}.Finite) (z : KernelLevelFixedVectors p K P)
    (hz : (z : Γ → ℂ) ∈ subgroupFixedVectors (SplitProductSubgroup S J K) (rt Γ)) :
    hk (SplitProductSubgroup S J K) (rt Γ) b z =
      ((∑ i ∈ T₀.image X, hk J (kernelFixedVectorsRep S K hP) (Bf i) (Aop hP T₀ hTs X hX i z) : KernelLevelFixedVectors p K P) : Γ → ℂ) := by
  rw [hk_eq_sum_image_opA (Sp_Km S J K) (coe_mem_Km_iff S J K) (rt Γ) (fun g k hk => (hb.1 k hk g).2) hb.2 hz T₀ hT X Bf hB,
    Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.1 hi
  rw [kernelFixedVectorsRep, coe_heckeOperator_resRep _ _ _ _ (hBf μ hμ)]
  rfl

theorem rightTranslate_center_mem_fixed {c : Γ} (hcz : c ∈ Subgroup.center Γ) : ∀ f ∈ KernelLevelFixedVectors p K P, rt Γ c f ∈ KernelLevelFixedVectors p K P := fun f hf =>
  ⟨hP c f hf.1, Hk.mem_subgroupFixedVectors₂.2 fun l _ => by
    rw [← Module.End.mul_apply, ← map_mul, (Subgroup.mem_center_iff.1 hcz l), map_mul, Module.End.mul_apply,
      Hk.mem_subgroupFixedVectors₂.1 hf.2 l (by assumption)]⟩

theorem restrict_central_comm_rV {c : Γ} (hcz : c ∈ Subgroup.center Γ) (g : GLw w N) :
    (rt Γ c).restrict (rightTranslate_center_mem_fixed hP hcz) * kernelFixedVectorsRep S K hP g = kernelFixedVectorsRep S K hP g * (rt Γ c).restrict (rightTranslate_center_mem_fixed hP hcz) :=
  LinearMap.ext fun f => Subtype.ext (by
    show rt Γ c (rt Γ (a g) f) = rt Γ (a g) (rt Γ c f)
    rw [← Module.End.mul_apply, ← map_mul, ← (Subgroup.mem_center_iff.1 hcz (a g)), map_mul, Module.End.mul_apply])

omit hP in
theorem hk_eq_hk_central_translate {K₁ : Subgroup Γ} {F : Γ → ℤ} (hF : HFn K₁ F) {c : Γ} (hcz : c ∈ Subgroup.center Γ) {x : Γ → ℂ}
    (hx : x ∈ subgroupFixedVectors K₁ (rt Γ)) : hk K₁ (rt Γ) F x = hk K₁ (rt Γ) (fun g => F (c * g)) (rt Γ c x) := by
  have hF' : {δ : Γ ⧸ K₁ | F (c * δ.out) ≠ 0}.Finite := by
    refine (hF.2.preimage (MulAction.injective c).injOn).subset fun δ hδ => ?_
    show F (c • δ).out ≠ 0
    rw [Hk.smul_out, LocalHeckeLift.out_r (fun g x hx => (hF.1 x hx g).2)]
    exact hδ
  have hG : ∀ g, ∀ k ∈ K₁, (fun g => F g • rt Γ g x) (g * k) = (fun g => F g • rt Γ g x) g := fun g k hk => by
    simp only [(hF.1 k hk g).2, Hk.fix_mul hx g hk]
  rw [hk_apply_eq_finsum _ hF.2, hk_apply_eq_finsum _ hF', ← LocalHeckeLift.fs_left (U := K₁) (f := fun g => F g • rt Γ g x) c hG]
  refine finsum_congr fun δ => ?_
  show F (c * δ.out) • rt Γ (c * δ.out) x = F (c * δ.out) • rt Γ δ.out (rt Γ c x)
  rw [← Module.End.mul_apply, ← map_mul, (Subgroup.mem_center_iff.1 hcz δ.out)]
end Cg
end UnitarySimilitudeShimura
end
end
