import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def on_V {Φ : Type} [Group Φ] [TopologicalSpace Φ] (R B : Subgroup Φ) :
    Submodule (ZMod p) (Φ → ZMod p) where
  carrier := {ψ | (∀ a ∈ B, ∀ b ∈ B, ψ (a * b) = ψ a + ψ b) ∧ (∀ r ∈ R, ψ r = 0) ∧
    IsLocallyConstant (fun z : B => ψ z) ∧ ∀ z, z ∉ B → ψ z = 0}
  add_mem' := by
    rintro f g ⟨f1, f2, f3, f4⟩ ⟨g1, g2, g3, g4⟩
    refine ⟨fun a ha b hb => ?_, fun r hr => ?_, f3.add g3, fun z hz => ?_⟩
    · simp only [Pi.add_apply, f1 a ha b hb, g1 a ha b hb]; abel
    · simp [f2 r hr, g2 r hr]
    · simp [f4 z hz, g4 z hz]
  zero_mem' := ⟨fun _ _ _ _ => by simp, fun _ _ => rfl, IsLocallyConstant.const 0, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨f1, f2, f3, f4⟩
    refine ⟨fun a ha b hb => ?_, fun r hr => ?_, f3.comp (c • ·), fun z hz => ?_⟩
    · simp only [Pi.smul_apply, f1 a ha b hb, smul_add]
    · simp [f2 r hr]
    · simp [f4 z hz]

theorem on_mem_V {Φ : Type} [Group Φ] [TopologicalSpace Φ] {R B : Subgroup Φ} {ψ : Φ → ZMod p} :
    ψ ∈ on_V p R B ↔ (∀ a ∈ B, ∀ b ∈ B, ψ (a * b) = ψ a + ψ b) ∧ (∀ r ∈ R, ψ r = 0) ∧
      IsLocallyConstant (fun z : B => ψ z) ∧ ∀ z, z ∉ B → ψ z = 0 := Iff.rfl

def on_hom {Φ : Type} [Group Φ] (B : Subgroup Φ) (f : Φ → ZMod p)
    (hf : ∀ a ∈ B, ∀ b ∈ B, f (a * b) = f a + f b) : B →* Multiplicative (ZMod p) :=
  MonoidHom.mk' (fun z => Multiplicative.ofAdd (f z)) fun a b =>
    congrArg Multiplicative.ofAdd (hf a a.2 b b.2)

theorem isPGroup_multiplicative_zmod₅ : IsPGroup p (Multiplicative (ZMod p)) :=
  IsPGroup.of_card (n := 1) (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_one])

theorem locallyConstant_character_ext_of_free {Φ : Type} [Group Φ] [TopologicalSpace Φ] {B : Subgroup Φ} {d : ℕ} {x : Fin d → B}
    (hx : FreeSys p B d x) (f f' : Φ → ZMod p) (hf : IsLocallyConstant fun z : B => f z)
    (hf' : IsLocallyConstant fun z : B => f' z) (ha : ∀ a ∈ B, ∀ b ∈ B, f (a * b) = f a + f b)
    (ha' : ∀ a ∈ B, ∀ b ∈ B, f' (a * b) = f' a + f' b) (he : ∀ i, f (x i) = f' (x i)) :
    ∀ z ∈ B, f z = f' z := by
  intro z hz
  have h := (hx (Multiplicative (ZMod p)) (isPGroup_multiplicative_zmod₅ p) fun i => Multiplicative.ofAdd (f' (x i))).unique
    (y₁ := on_hom p B f ha) (y₂ := on_hom p B f' ha')
    ⟨hf.comp Multiplicative.ofAdd, fun i => congrArg Multiplicative.ofAdd (he i)⟩
    ⟨hf'.comp Multiplicative.ofAdd, fun _ => rfl⟩
  exact DFunLike.congr_fun h ⟨z, hz⟩

theorem on_V_fin {Φ : Type} [Group Φ] [TopologicalSpace Φ] (R B : Subgroup Φ) (hB : IsFreeProP p B) :
    Finite (on_V p R B) := by
  obtain ⟨h, a, ha⟩ := hB
  refine Finite.of_injective (fun (f : on_V p R B) (i : Fin h) => (f : Φ → ZMod p) (a i)) ?_
  intro f g hfg
  refine Subtype.ext (funext fun z => ?_)
  by_cases hz : z ∈ B
  · exact locallyConstant_character_ext_of_free p ha _ _ f.2.2.2.1 g.2.2.2.1 f.2.1 g.2.1 (fun i => congrFun hfg i) z hz
  · rw [f.2.2.2.2 z hz, g.2.2.2.2 z hz]

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
