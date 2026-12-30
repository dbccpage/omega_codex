import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.CongruenceSubgroup
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.WhittakerFunctions.FormsOfClass
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.PointMassAction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.LevelIdempotent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.AdjointIdempotent GeneralLinearForms.Proofs₂.ClassAdmissibilityAction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.RecurrenceEigenvector

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

noncomputable def Aon (S : Finset (Pl k)) : Subgroup (G k n) := (glInfiniteComponent : G k n →* _).ker ⊓ ⨅ w : {w : Pl k // w ∉ S}, (gv w.1 : G k n →* _).ker
noncomputable def LevelSubgroupOnPlaces (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (M : (Ad k)ˣ) : Subgroup (G k n) :=
  Aon S ⊓ ⨅ w : {w : Pl k // w ∈ S}, (KlS Bs C w.1 (pv w.1 M.val)).comap (gv w.1)

theorem mem_levelSubgroupOnPlaces_iff (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (M : (Ad k)ˣ) (y : G k n) : y ∈ LevelSubgroupOnPlaces Bs C S M ↔ Near S 0 M y := by
  unfold LevelSubgroupOnPlaces Aon
  simp only [Subgroup.mem_inf, Subgroup.mem_iInf, MonoidHom.mem_ker, Subgroup.mem_comap, Subtype.forall]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨by rw [h1]; simp, fun w hw => h2 w (fun e => hw (Finset.mem_coe.2 e)), fun w => ?_⟩
    by_cases h : w ∈ S
    · exact h3 w h
    · rw [h2 w h]; exact ⟨one_mem _, fun a b => by simp⟩
  · intro h
    exact ⟨⟨infinitePart_eq_one_of_near_zero h, fun w hw => h.2.1 w (fun e => hw (Finset.mem_coe.1 e))⟩, fun w _ => h.2.2 w⟩

theorem ad_single {H : Type} [Group H] (y : H) (c : ℂ) : ClassAdmissibility.ad (Finsupp.single y c) = Finsupp.single y⁻¹ (conj c) := by
  unfold ClassAdmissibility.ad
  rw [Finsupp.mapDomain_single, Finsupp.mapRange_single]
theorem ad_add {H : Type} [Group H] (μ ν : H →₀ ℂ) : ClassAdmissibility.ad (μ + ν) = ClassAdmissibility.ad μ + ClassAdmissibility.ad ν := by
  unfold ClassAdmissibility.ad
  rw [Finsupp.mapDomain_add, Finsupp.mapRange_add (by intros; simp)]
theorem ad_sum {H ι : Type} [Group H] (s : Finset ι) (μ : ι → H →₀ ℂ) : ClassAdmissibility.ad (∑ i ∈ s, μ i) = ∑ i ∈ s, ClassAdmissibility.ad (μ i) := by
  induction s using Finset.induction_on with
  | empty => simp [ClassAdmissibility.ad]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ad_add, ih]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ConverseTheoremPreliminaries.St_f1 → St_eM := by
  intro hb hc f1 k _ _ n S M M'
  have Bs := hb k
  have C := hc k n
  set 𝒦 := LevelSubgroupOnPlaces Bs C S M with h𝒦
  set 𝒦' := LevelSubgroupOnPlaces Bs C S M' with h𝒦'
  have rel : 𝒦'.relIndex 𝒦 ≠ 0 := by
    rw [h𝒦']
    unfold LevelSubgroupOnPlaces
    refine Subgroup.relIndex_inf_ne_zero ?_ (Subgroup.relIndex_iInf_ne_zero fun w => ?_)
    · have le : 𝒦 ≤ Aon S := by rw [h𝒦]; exact inf_le_left
      rw [Subgroup.relIndex_eq_one.2 le]; exact one_ne_zero
    · rw [Subgroup.relIndex_comap]
      intro h0
      refine congruenceSubgroup_relIndex_ne_zero Bs C w.1 (M'.isUnit.map (pv w.1)).ne_zero (f1 k w.1 n).2.1 (Subgroup.relIndex_eq_zero_of_le_right ?_ h0)
      rintro _ ⟨y, hy, rfl⟩
      exact (((mem_levelSubgroupOnPlaces_iff Bs C S M y).1 hy).2.2 w.1).1
  have fi : (𝒦'.subgroupOf 𝒦).FiniteIndex := ⟨rel⟩
  have nor : (𝒦'.subgroupOf 𝒦).Normal := ⟨fun x hx κ => by
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    have hκ := (mem_levelSubgroupOnPlaces_iff Bs C S M κ.1).1 κ.2
    have hκA : κ.1 ∈ Aon S := (Subgroup.mem_inf.1 κ.2).1
    obtain ⟨x1, x2⟩ := Subgroup.mem_inf.1 hx
    refine Subgroup.mem_inf.2 ⟨mul_mem (mul_mem hκA x1) (inv_mem hκA), Subgroup.mem_iInf.2 fun w => ?_⟩
    have := kl_normal Bs C (inv_mem (hκ.2.2 w.1).1) (Subgroup.mem_iInf.1 x2 w : gv w.1 x.1 ∈ PrincipalCongruenceSubgroup₉ w.1 n _)
    rw [inv_inv] at this
    show gv w.1 (κ.1 * x.1 * κ.1⁻¹) ∈ PrincipalCongruenceSubgroup₉ w.1 n _
    rw [map_mul, map_mul, map_inv]
    exact this⟩
  have : Finite (𝒦 ⧸ 𝒦'.subgroupOf 𝒦) := Subgroup.finite_quotient_of_finiteIndex
  have := Fintype.ofFinite (𝒦 ⧸ 𝒦'.subgroupOf 𝒦)
  obtain ⟨N, hN⟩ : ∃ N : ℂ, N = (Fintype.card (𝒦 ⧸ 𝒦'.subgroupOf 𝒦) : ℂ) := ⟨_, rfl⟩
  have N0 : N ≠ 0 := by rw [hN]; exact_mod_cast Fintype.card_ne_zero
  have Nr : conj N⁻¹ = N⁻¹ := by rw [hN, map_inv₀, Complex.conj_natCast]
  obtain ⟨ε, hε⟩ : ∃ ε : G k n →₀ ℂ, ε = ∑ c : 𝒦 ⧸ 𝒦'.subgroupOf 𝒦, Finsupp.single (c.out.1) N⁻¹ := ⟨_, rfl⟩
  have a1 : ∀ F g, act ε F g = ∑ c : 𝒦 ⧸ 𝒦'.subgroupOf 𝒦, N⁻¹ * F (g * c.out.1) := fun F g => by
    rw [hε, act_finset_sum_left, Finset.sum_apply]
    exact Finset.sum_congr rfl fun c _ => act_single _ _ _ _
  have a2 : ∀ F g, act (ClassAdmissibility.ad ε) F g = ∑ c : 𝒦 ⧸ 𝒦'.subgroupOf 𝒦, N⁻¹ * F (g * (c.out.1)⁻¹) := fun F g => by
    rw [hε, ad_sum, act_finset_sum_left, Finset.sum_apply]
    exact Finset.sum_congr rfl fun c _ => by rw [ad_single, act_single, Nr]
  have rep : ∀ F : G k n → ℂ, Lev S M' F → ∀ g (y : 𝒦), F (g * ((y : 𝒦 ⧸ 𝒦'.subgroupOf 𝒦).out).1) = F (g * y.1) := fun F hF g y => by
    have e : (y : 𝒦 ⧸ 𝒦'.subgroupOf 𝒦) = ((y : 𝒦 ⧸ 𝒦'.subgroupOf 𝒦).out : 𝒦 ⧸ 𝒦'.subgroupOf 𝒦) := (QuotientGroup.out_eq' _).symm
    have m := QuotientGroup.eq.1 e
    rw [Subgroup.mem_subgroupOf] at m
    have := hF _ (g * y.1) ((mem_levelSubgroupOnPlaces_iff Bs C S M' _).1 m)
    rw [← this]
    congr 1
    simp [mul_assoc]
  refine ⟨ε, fun y hy => ?_, fun F hF => ⟨fun κ g hκ => ?_, ?_⟩, fun F hF => ?_⟩
  · rw [hε] at hy
    obtain ⟨c, -, hc'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hy)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hc')]
    exact (mem_levelSubgroupOnPlaces_iff Bs C S M _).1 c.out.2
  · rw [a1, a1]
    let κ' : 𝒦 := ⟨κ, (mem_levelSubgroupOnPlaces_iff Bs C S M κ).2 hκ⟩
    rw [← Equiv.sum_comp (Equiv.mulLeft (κ' : 𝒦 ⧸ 𝒦'.subgroupOf 𝒦)) fun c => N⁻¹ * F (g * c.out.1)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have e : (Equiv.mulLeft (κ' : 𝒦 ⧸ 𝒦'.subgroupOf 𝒦)) c = ((κ' * c.out : 𝒦) : 𝒦 ⧸ 𝒦'.subgroupOf 𝒦) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']; rfl
    rw [e, rep F hF]
    simp [κ', mul_assoc]
  · funext g
    rw [a1, a2, ← Equiv.sum_comp (Equiv.inv (𝒦 ⧸ 𝒦'.subgroupOf 𝒦)) fun c => N⁻¹ * F (g * c.out.1)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have e : (Equiv.inv (𝒦 ⧸ 𝒦'.subgroupOf 𝒦)) c = (((c.out)⁻¹ : 𝒦) : 𝒦 ⧸ 𝒦'.subgroupOf 𝒦) := by
      rw [QuotientGroup.mk_inv, QuotientGroup.out_eq']; rfl
    rw [e, rep F hF]
    rfl
  · funext g
    rw [a1, Finset.sum_congr rfl fun c _ => by rw [hF _ g ((mem_levelSubgroupOnPlaces_iff Bs C S M _).1 c.out.2)], Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN, ← mul_assoc, mul_inv_cancel₀ N0, one_mul]

end GeneralLinearForms.Proofs₂.LevelIdempotent
