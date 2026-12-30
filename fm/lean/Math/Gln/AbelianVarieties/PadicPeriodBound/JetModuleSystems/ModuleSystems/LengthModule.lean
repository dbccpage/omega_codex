import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.StableMembers
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.LawStatements

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical
namespace StableSubobjectModule
variable {F k ι κ J : Type} [Field F] [Field k] {W : LeveledPartitionPartyModel F} {ρ : FieldMatrixRepresentation F k} (m : StableSubobjectModule W ρ) [Fintype ι] [Fintype κ] [Fintype J]
theorem le_of {x y : m.M.Sub ι} (h : m.ε ι x ≤ m.ε ι y) : x ≤ y := ValLat.le_of_rel (le_of_eq (by
  have := m.length_eq_card_mul_length ι (x ⊓ y)
  rw [InfHomClass.map_inf, inf_eq_left.2 h, m.length_eq_card_mul_length] at this
  exact sub_eq_zero.2 (mul_left_cancel₀ (Nat.cast_ne_zero.2 card_ne_zero) this)))
theorem inj {x y : m.M.Sub ι} (h : m.ε ι x = m.ε ι y) : x = y := le_antisymm (m.le_of h.le) (m.le_of h.ge)
theorem mem_inf (f : J → κ → ι) (A : J → m.M.Sub κ) (x) : x ∈ (m.ε ι (Finset.univ.inf fun q => (A q).comap (sel k (f q)))).1 ↔
    ∀ q, x ∘ Prod.map (f q) id ∈ (m.ε κ (A q)).1 := by
  have e : ∀ q, ρ.m (sel k (f q)) = sel F (Prod.map (f q) id) := fun q => by
    ext ⟨a, c⟩ ⟨a', c'⟩
    by_cases h : a' = f q a <;> simp [FieldMatrixRepresentation.m, sel, h, one_apply, eq_comm]
  rw [map_finset_inf]
  refine (Iff.of_eq (congrArg (x ∈ ·) (Sub.coe_finsetInf _ _))).trans ?_
  simp only [Submodule.mem_finsetInf, Finset.mem_univ, forall_const, Function.comp, m.ε_comap, e, Sub.mem_comap_selection_iff]
theorem ε_pi (A : J → m.M.Sub ι) : m.ε _ (Sub.pi A) = piS fun q => m.ε ι (A q) :=
  Sub.ext fun x => by rw [Sub.pi_eq, mem_piS]; exact m.mem_inf _ _ x
theorem ε_pow (U : W.M.Sub Unit) : m.ε ι ((m.up U).pow ι) = HarderNarasimhan.directSumSub fun _ => U := Sub.ext fun x => by
  rw [Sub.pow_eq, Gr.mem_subobjectDirectSum_iff]
  refine (m.mem_inf _ _ x).trans ?_
  simp only [m.ε_up, Sub.mem_pow]
  exact ⟨fun h p => h p.1 ((), p.2), fun h a p => h (a, p.2)⟩
theorem ε_gr (d : ι → ℕ) (s : ι → GG Name) (x) : m.ε ι (gradedTranslateSubmodule m.a d s x) = grS (fun p => d p.1) (fun p => s p.1) (m.ε ι x) := by
  have e : ∀ E : ι → Prop, ρ.m (pjR k E) = pj F fun p => E p.1 := fun E => by
    ext ⟨a, c⟩ ⟨a', c'⟩
    by_cases h : a = a'
    · subst h; by_cases h' : E a <;> simp [FieldMatrixRepresentation.m, pjR, pj, h', one_apply]
    · simp [FieldMatrixRepresentation.m, pjR, pj, h]
  rw [gradedTranslateSubmodule, ← Finset.sup_univ_eq_iSup, map_finset_sup, Finset.sup_univ_eq_iSup]
  refine ((Prod.fst_surjective (β := ρ.B)).iSup_comp _).symm.trans (iSup_congr fun p => ?_)
  rw [Function.comp, m.ε_act, pcR, m.ε_map, InfHomClass.map_inf, m.ε_comap, BotHomClass.map_bot, e, e]; rfl
end StableSubobjectModule
theorem lengthModuleStatement_holds : LevelwiseModuleStatement := by
  intro b F k _ _ W rp L
  have mo := fun j => (nonempty_module_of_leveledPartitionModel (W j) (rp j)).some
  choose f hf using fun (ι : ExponentialSizeIndexSets b) j (x : L.T ι j) => ((mo j).range (ι.ι j)).ge (L.lattice_member_stable x)
  choose g hg using fun (ι : ExponentialSizeIndexSets b) j (y : (mo j).M.Sub (ι.ι j)) => L.lift (((mo j).range (ι.ι j)).le ⟨y, rfl⟩)
  exact ⟨{
    mo := mo
    e := fun {ι j} => ⟨⟨f ι j, g ι j, fun x => L.ext' ((hg _ _ _).trans (hf _ _ _)), fun y => (mo j).inj ((hf _ _ _).trans (hg _ _ _))⟩,
      fun {x y} => ⟨fun h => L.le_of (hf ι j x ▸ hf ι j y ▸ OrderHomClass.mono ((mo j).ε _) h),
        fun h => (mo j).le_of (((hf ι j x).le.trans (OrderHomClass.mono L.e h)).trans (hf ι j y).ge)⟩⟩
    ε_e := hf _ _
    val_e := fun {ι j} x => by
      rw [L.val_e, ← hf, StableSubobjectModule.length_eq_card_mul_length, card_prod, Nat.cast_mul, mul_inv, mul_assoc, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 card_ne_zero)]; rfl
    e_mp := fun θ x => (mo _).inj ((hf _ _ _).trans ((L.e_mp _ _).trans (((mo _).ε_map _ _).trans (congrArg _ (hf _ _ _))).symm))
    e_rn := fun s x => (mo _).inj ((hf _ _ _).trans ((L.e_rn _ _).trans (((mo _).ε_act _ _ _).trans (congrArg _ (hf _ _ _))).symm))
    e_pi := fun x => (mo _).inj ((hf _ _ _).trans ((L.e_pi _).trans (((mo _).ε_pi _).trans (congrArg _ (funext fun _ => hf _ _ _))).symm))
    e_gr := fun d s x h => (mo _).inj ((hf _ _ _).trans ((L.e_gr _ _ _ h).trans (((mo _).ε_gr _ _ _).trans (congrArg _ (hf _ _ _))).symm)) }⟩

end JetModuleSystems
