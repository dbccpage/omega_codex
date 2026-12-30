import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.Statement
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.OrdinarySystems
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ThetaMeasures.EfAuto.CharacteristicZeroChains
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.EfAuto

theorem compactIndMaximalTame_left {p N : ℕ} {K : Type} [Field K] [NumberField K] {T : Set (ArtinAllFields.Cx.Pl K)}
    {J : Subgroup (ArtinAllFields.Cx.GA K N)} {R : Type} [CommRing R] {W : Rep.{0} R J} {f : ArtinAllFields.Cx.GA K N → W}
    (hf : f ∈ compactIndMaximalTame p K N T J W) (c : ArtinAllFields.Cx.GA K N) : (fun a => f (c * a)) ∈ compactIndMaximalTame p K N T J W := by
  obtain ⟨h, C, hC, hs⟩ := hf
  refine ⟨fun b hb g => ?_, (fun a => c⁻¹ * a) '' C, hC.image (continuous_const_mul c⁻¹), fun g hg => hs _ fun b hb hm =>
    hg b hb ⟨_, hm, ?_⟩⟩
  · simpa only [mul_assoc] using h b hb (c * g)
  · simp only [mul_assoc, inv_mul_cancel_left]

theorem s2Valid_holds : S2Valid := by
  intro p N _ K _ _ X R _ T J _ W
  exact
  { act_one := one_smul _
    act_mul := mul_smul
    free := fun _ _ h => mul_eq_right.1 (congrArg ArtinAllFields.Ch.Vx.g h)
    lin := fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    ρ_one := fun _ => by ext; simp
    ρ_mul := fun _ _ _ => by ext; simp [mul_assoc]
    sub_anti := fun _ _ _ _ => le_rfl
    null_anti := fun _ _ _ le _ h a m => h a fun F sh => m F fun v k => sh v (le k)
    sub_act := fun _ _ _ h => compactIndMaximalTame_left h _
    null_act := fun _ _ _ h _ m => h _ (ArtinAllFields.Cx.BorelIwasawa.inv_mul_mem_support_of_smul X m) }

end ThetaMeasures.EfAuto.CharacteristicZeroChains
