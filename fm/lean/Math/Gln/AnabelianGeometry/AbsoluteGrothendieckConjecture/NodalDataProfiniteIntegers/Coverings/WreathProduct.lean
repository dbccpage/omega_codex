import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open Topology Filter
noncomputable section

@[ext] structure wreathProd₂ (Q P : Type) where
  a : Q → P
  r : Q

section
variable {Q P : Type} [Group Q] [Group P]
instance cv_mul : Mul (wreathProd₂ Q P) := ⟨fun x y => ⟨fun q => x.a q * y.a (q * x.r), x.r * y.r⟩⟩
instance cv_one : One (wreathProd₂ Q P) := ⟨⟨fun _ => 1, 1⟩⟩
instance cv_inv : Inv (wreathProd₂ Q P) := ⟨fun x => ⟨fun q => (x.a (q * x.r⁻¹))⁻¹, x.r⁻¹⟩⟩
@[simp] theorem wreathProd_mul_left (x y : wreathProd₂ Q P) (q : Q) : (x * y).a q = x.a q * y.a (q * x.r) := rfl
@[simp] theorem wreathProd_mul_right (x y : wreathProd₂ Q P) : (x * y).r = x.r * y.r := rfl
@[simp] theorem wreathProd_one_left (q : Q) : (1 : wreathProd₂ Q P).a q = 1 := rfl
@[simp] theorem covering_one_r : (1 : wreathProd₂ Q P).r = 1 := rfl
@[simp] theorem wreathProd_inv_left (x : wreathProd₂ Q P) (q : Q) : (x⁻¹).a q = (x.a (q * x.r⁻¹))⁻¹ := rfl
@[simp] theorem wreathProd_inv_right (x : wreathProd₂ Q P) : (x⁻¹).r = x.r⁻¹ := rfl
instance instGroupWreathProd : Group (wreathProd₂ Q P) := Group.ofLeftAxioms
  (fun x y z => by ext <;> simp [mul_assoc]) (fun x => by ext <;> simp) (fun x => by ext <;> simp)
instance cv_fin [Finite Q] [Finite P] : Finite (wreathProd₂ Q P) :=
  Finite.of_injective (fun x : wreathProd₂ Q P => (x.a, x.r)) fun x y h => by
    ext1
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
def wreathProdRightHom : wreathProd₂ Q P →* Q where
  toFun x := x.r
  map_one' := rfl
  map_mul' _ _ := rfl
end

variable {H F Q P : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group Q] [Group P]

theorem isLocallyConstant_of_eventually_eq_one (C : H →* P) (h : ∀ᶠ g in 𝓝 (1 : H), C g = 1) : IsLocallyConstant C := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have ht : Tendsto (fun y : H => g⁻¹ * y) (𝓝 g) (𝓝 1) :=
    (continuous_const.mul continuous_id).tendsto' g 1 (by simp)
  filter_upwards [ht.eventually h] with y hy
  rw [map_mul, map_inv, inv_mul_eq_one] at hy
  exact hy.symm

theorem eventually_eq_one_of_isLocallyConstant (C : H →* P) (h : IsLocallyConstant C) : ∀ᶠ g in 𝓝 (1 : H), C g = 1 := by
  simpa using h.eventually_eq 1

theorem exists_extend_locallyConstant_hom (j : H →* F) (hj : IsEmbedding j) (φ : H →* P) (hφ : IsLocallyConstant φ) :
    ∃ Φ : F → P, (∀ d : H, Φ (j d) = φ d) ∧ ∀ᶠ a in 𝓝 (1 : F), a ∈ j.range → Φ a = 1 := by
  have k : ∀ d : H, Function.extend j φ 1 (j d) = φ d := fun d => hj.injective.extend_apply _ _ d
  refine ⟨Function.extend j φ 1, k, ?_⟩
  have h := eventually_eq_one_of_isLocallyConstant φ hφ
  rw [hj.isInducing.nhds_eq_comap, eventually_comap, map_one] at h
  filter_upwards [h] with a ha
  rintro ⟨d, rfl⟩
  rw [k, ha d rfl]

theorem exists_induced_hom_wreathProd [Finite Q] (i : H →* F) (hi : Continuous i) (π : F →* Q) (hπ : IsLocallyConstant π) (ρ : Q → F)
    (E : Q → Subgroup F) (Φ : Q → F → P)
    (hm : ∀ (x : Q), ∀ a ∈ E x, ∀ b ∈ E x, Φ x (a * b) = Φ x a * Φ x b)
    (hE : ∀ (x : Q) (g : H), ρ x * i g * (ρ (x * π (i g)))⁻¹ ∈ E x)
    (hs : ∀ (x : Q) (g : H), E (x * π (i g)) = E x ∧ Φ (x * π (i g)) = Φ x)
    (h1 : ∀ x : Q, ∀ᶠ a in 𝓝 (1 : F), a ∈ E x → Φ x a = 1) :
    ∃ C : H →* wreathProd₂ Q P, IsLocallyConstant C ∧ ∀ g : H, (C g).r = π (i g) ∧
      ∀ x : Q, (C g).a x = Φ x (ρ x * i g * (ρ (x * π (i g)))⁻¹) := by
  let C : H →* wreathProd₂ Q P := MonoidHom.mk' (fun g => ⟨fun x => Φ x (ρ x * i g * (ρ (x * π (i g)))⁻¹), π (i g)⟩)
    fun g h => by
      ext x
      · have k := hE (x * π (i g)) h
        rw [(hs x g).1] at k
        rw [wreathProd_mul_left]
        dsimp only
        rw [(hs x g).2, ← hm x _ (hE x g) _ k]
        simp [mul_assoc]
      · simp
  refine ⟨C, isLocallyConstant_of_eventually_eq_one C ?_, fun g => ⟨rfl, fun x => rfl⟩⟩
  have t0 : Tendsto i (𝓝 1) (𝓝 1) := hi.tendsto' 1 1 (map_one i)
  have t1 : ∀ x : Q, Tendsto (fun g : H => ρ x * i g * (ρ x)⁻¹) (𝓝 1) (𝓝 1) := fun x =>
    ((continuous_const.mul hi).mul continuous_const).tendsto' 1 1 (by simp)
  filter_upwards [t0.eventually (eventually_eq_one_of_isLocallyConstant π hπ), eventually_all.2 fun x => (t1 x).eventually (h1 x)] with g g1 g2
  ext x
  · have k := hE x g
    change Φ x (ρ x * i g * (ρ (x * π (i g)))⁻¹) = 1
    rw [g1, mul_one] at k ⊢
    exact g2 x k
  · exact g1

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
