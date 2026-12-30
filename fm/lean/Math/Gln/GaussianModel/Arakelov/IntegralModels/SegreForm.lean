import Gln.GaussianModel.Arakelov.IntegralModels.GenericFibre
import Gln.GaussianModel.Arakelov.Digits.DigitsInRingsCost

noncomputable section
namespace Arakelov.Statement.Model
open MvPolynomial GaussianVarieties GaussianVarieties.Statement GaussianVarieties.Weil RamanujanBound RamanujanBound.Variety Function
variable {X Y : Factor} (𝒳 : Model X)

abbrev comap (g : Morphism Y X) (h : ∃ f : Morphism X Y, LeftInverse f g) : Model Y :=
  { 𝒳 with
    map i := Weil.comp (𝒳.map i) g
    embeds := have ⟨i, e, k⟩ := 𝒳.embeds; have ⟨f, h⟩ := h; ⟨i, Weil.comp f e, fun y => (congrArg f (k _)).trans (h y)⟩ }

theorem ideal_comap {g : Morphism Y X} (h) (s : Surjective g) : (𝒳.comap g h).ideal = 𝒳.ideal :=
  Ideal.ext fun _ => mem_ideal.trans (.trans (s.forall (p := fun x => ∀ t : 𝒳.ι → Qbar, aeval (fun s : 𝒳.Var => t s.1 * (𝒳.map s.1 x).1.rep s.2) _ = 0)).symm mem_ideal.symm)

structure Segre where
  Z : Factor
  dim : Z.d = X.d
  hom : Morphism X Z
  inv : Morphism Z X
  left : LeftInverse inv hom
  right : LeftInverse hom inv
  coord : Z.Var → 𝒳.Poly ℤ
  mem (j) : coord j ∈ 𝒳.forms ℤ 1
  value (x) : ∃ c ≠ 0, ∀ j, aeval (fun s : 𝒳.Var => (𝒳.map s.1 x).1.rep s.2) (coord j) = c * (hom x).1.rep j
  map : Map (𝒳.var Qbar) (Z.blocks.var Qbar)
  [linear : map.Linear]
  deg (g : Unit → ℤ) : map.deg g = fun _ => g ()
  ring (j) : map.ring (((Z.blocks.embedded Qbar).system ()).val j) = 𝒳.reduce Qbar (.map (Int.castRingHom _) (coord j))
  retract : (𝒳.var Qbar).A →ₗ[Qbar] (Z.blocks.var Qbar).A
  retract_ring (f) : retract (map.ring f) = f
  ring_retract (g : Unit → ℤ) : ∀ f ∈ (𝒳.var Qbar).deg fun _ => g (), retract f ∈ (Z.blocks.var Qbar).deg g ∧ map.ring (retract f) = f
  digits {I : Type} {u : I → ℕ} {f} : Digits u f → Digits u (retract <| f ·)

attribute [instance] Segre.linear

variable {𝒳} in
abbrev Segre.model (S : 𝒳.Segre) : Model S.Z := 𝒳.comap S.inv ⟨_, S.right⟩

variable {𝒳} in
theorem Segre.ideal (S : 𝒳.Segre) : S.model.ideal = 𝒳.ideal := 𝒳.ideal_comap _ S.left.surjective

end Arakelov.Statement.Model
