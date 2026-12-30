import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.GroupTheory.DoubleCosetMass.Part06
noncomputable section
open Classical Pointwise
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass

theorem finsum_eq_finsum_fibers {D C Om : Type} [Field Om] (p : D → C) (F : D → Om)
    (hF : (Function.support F).Finite) :
    ∑ᶠ d, F d = ∑ᶠ c, ∑ᶠ d : {d // p d = c}, F d := by
  have h1 : ∀ c, ∑ᶠ d : {d // p d = c}, F d = ∑ d ∈ hF.toFinset, if p d = c then F d else 0 := by
    intro c
    rw [finsum_subtype_eq_finsum_cond (f := F) (fun d => p d = c)]
    simp only [finsum_eq_if]
    refine finsum_eq_sum_of_support_subset _ fun d hd => ?_
    simp only [Set.Finite.coe_toFinset]
    intro h
    exact hd (by simp [h])
  simp only [h1]
  rw [finsum_sum_comm, finsum_eq_sum F hF]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [finsum_eq_single _ (p d)]
    · simp
    · intro c hc
      exact if_neg hc.symm
  · intro d _
    refine (Set.finite_singleton (p d)).subset fun c hc => ?_
    by_contra h
    exact hc (if_neg fun e => h e.symm)

theorem mem_conj_smul_subgroupOf_iff {G : Type} [Group G] (J H : Subgroup G) (g : G) (n : H) :
    n ∈ (MulAut.conj g • J).subgroupOf H ↔ g⁻¹ * n * g ∈ J := by
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp

theorem card_stabilizer_subgroupOf_conj {G : Type} [Group G] {Γ H : Subgroup G} (hle : Γ ≤ H) (J : Subgroup G) (g : G)
    (n : H) : Nat.card (DoubleCosetStabilizer (Γ.subgroupOf H) ((MulAut.conj g • J).subgroupOf H) n) =
      Nat.card (DoubleCosetStabilizer Γ J (n * g)) := by
  refine Nat.card_congr (Equiv.subtypeEquiv (Subgroup.subgroupOfEquivOfLe hle).toEquiv fun s => ?_)
  rw [mem_conj_smul_subgroupOf_iff]
  simp [mul_assoc, Subgroup.subgroupOfEquivOfLe]

theorem doubleCoset_subgroupOf_conj_mk_eq_iff {G : Type} [Group G] {Γ H : Subgroup G} (hle : Γ ≤ H) (J : Subgroup G) (g : G)
    (n m : H) : (Quot.mk _ n : DoubleCosetQuotient₃ (Γ.subgroupOf H) ((MulAut.conj g • J).subgroupOf H)) = Quot.mk _ m ↔
      (Quot.mk _ (n * g) : DoubleCosetQuotient₃ Γ J) = Quot.mk _ (m * g) := by
  rw [doubleCoset_mk_eq_iff, doubleCoset_mk_eq_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, _, (mem_conj_smul_subgroupOf_iff J H g b).1 hb, by simp [mul_assoc]⟩
  · rintro ⟨a, ha, b, hb, e⟩
    refine ⟨⟨a, hle ha⟩, ha, (⟨a, hle ha⟩ * n)⁻¹ * m, (mem_conj_smul_subgroupOf_iff J H g _).2 ?_, by group⟩
    have : g⁻¹ * (((a * n)⁻¹ * m : G)) * g = b := by
      rw [mul_assoc, mul_assoc, e]; group
    exact this ▸ hb

theorem orbit_decomposition_holds : DoubleCosetMass.MassOrbitDecomposition := by
  intro G Om _ _ _ Γ J H hle f hf
  unfold ms
  rw [finsum_eq_finsum_fibers (fun d : DoubleCosetQuotient₃ Γ J => (Quot.mk _ d.out : DoubleCosetQuotient₃ H J)) _
    (hf.2.1.subset fun c hc h => hc (by simp only [h, zero_div]))]
  refine finsum_congr fun c => Eq.symm ?_
  have hp : ∀ n : H, (Quot.mk _ (Quot.mk _ (n * c.out) : DoubleCosetQuotient₃ Γ J).out : DoubleCosetQuotient₃ H J) = c := fun n => by
    rw [doubleCoset_mk_eq_of_le hle J (Quot.out_eq (Quot.mk _ (n * c.out) : DoubleCosetQuotient₃ Γ J))]
    exact (Quot.sound ⟨n, n.2, 1, one_mem _, (mul_one _).symm⟩).symm.trans (Quot.out_eq c)
  refine finsum_eq_of_bijective (fun x => ⟨Quot.mk _ ((x.out : H) * c.out), hp _⟩) ⟨?_, ?_⟩ fun x => ?_
  · intro x y e
    have := (doubleCoset_subgroupOf_conj_mk_eq_iff hle J _ _ _).2 (congrArg Subtype.val e)
    rwa [Quot.out_eq, Quot.out_eq] at this
  · rintro ⟨d, hd⟩
    obtain ⟨a, ha, b, hb, e⟩ := (doubleCoset_mk_eq_iff H J _ _).1 ((Quot.out_eq c).trans hd.symm)
    refine ⟨Quot.mk _ ⟨a, ha⟩, Subtype.ext ?_⟩
    refine ((doubleCoset_subgroupOf_conj_mk_eq_iff hle J _ _ _).1 (Quot.out_eq _)).trans (Eq.trans ?_ (Quot.out_eq d))
    exact Quot.sound ⟨1, one_mem _, b, hb, by rw [one_mul]; exact e⟩
  · rw [card_stabilizer_subgroupOf_conj hle, eq_of_doubleCoset_mk_eq_of_iv hf.1 (Quot.out_eq _), card_stabilizer_eq_of_doubleCoset_eq Γ J (Quot.out_eq _)]
end PadicSections.G.FunctionFieldLanglands.B2
