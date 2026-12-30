import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Representability.FreeFunctor
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinSoluble.R.Lift
open Function TensorProduct LinearMap

variable {C : Type} [CommRing C] {J 𝔫 : Ideal C} {E E' E'' X0 X1 X2 Y0 Y1 : Type}
  [AddCommGroup E] [Module C E] [AddCommGroup E'] [Module C E'] [AddCommGroup E''] [Module C E'']
  [AddCommGroup X0] [Module C X0] [AddCommGroup X1] [Module C X1] [AddCommGroup X2] [Module C X2]
  [AddCommGroup Y0] [Module C Y0] [AddCommGroup Y1] [Module C Y1]

theorem rl (d : X0 →ₗ[C] X1) (f : E →ₗ[C] E') (x : X0 ⊗[C] E) :
    d.rTensor E' (f.lTensor X0 x) = f.lTensor X1 (d.rTensor E x) := by
  induction x <;> simp [*]

theorem Kills.torsion (k : Kills J E) : Module.IsTorsionBySet C E J := fun x a => k a a.2 x

@[reducible] def h0 (d : X0 →ₗ[C] X1) : Fn C where
  obj E _ _ := ModuleCat.of C (ker (d.rTensor E))
  map := {
    toFun := fun f => (f.lTensor X0).restrict fun x (hx : d.rTensor _ x = 0) => by simp [rl, hx]
    map_add' := fun f g => LinearMap.ext fun x => Subtype.ext congr($(lTensor_add X0 f g) x.1)
    map_smul' := fun a f => LinearMap.ext fun x => Subtype.ext congr($(lTensor_smul X0 a f) x.1) }
  map_id x := Subtype.ext (lTensor_id_apply _ _ x.1)
  map_map f g x := Subtype.ext (lTensor_comp_apply _ g f x.1).symm

theorem h0_map (d : X0 →ₗ[C] X1) (f : E →ₗ[C] E') (x : ker (d.rTensor E)) :
    ((h0 d).map f x).1 = f.lTensor X0 x.1 := rfl

def chainMapOnH0 {d : X0 →ₗ[C] X1} {d' : Y0 →ₗ[C] Y1} (a : X0 →ₗ[C] Y0) (b : X1 →ₗ[C] Y1)
    (h : ∀ x, d' (a x) = b (d x)) : (h0 d).Hom (h0 d') where
  app E _ _ := (a.rTensor E).restrict fun x (hx : d.rTensor _ x = 0) => by
    rw [mem_ker, ← rTensor_comp_apply, show d' ∘ₗ a = b ∘ₗ d from LinearMap.ext h,
      rTensor_comp_apply, hx, map_zero]
  nat f x := Subtype.ext (rl a f x.1)

structure IsFlatWithVanishingH1 (𝔫 : Ideal C) (d0 : X0 →ₗ[C] X1) (d1 : X1 →ₗ[C] X2) : Prop where
  flat0 : Module.Flat C X0
  flat1 : Module.Flat C X1
  flat2 : Module.Flat C X2
  dd : ∀ x, d1 (d0 x) = 0
  h1 : ∀ (E : Type) [AddCommGroup E] [Module C E], Kills 𝔫 E →
    ∀ x, d1.rTensor E x = 0 → ∃ y, d0.rTensor E y = x

namespace IsFlatWithVanishingH1
variable {d0 : X0 →ₗ[C] X1} {d1 : X1 →ₗ[C] X2} (H : IsFlatWithVanishingH1 𝔫 d0 d1)
include H

theorem dd' (x : X0 ⊗[C] E) : d1.rTensor E (d0.rTensor E x) = 0 := by
  induction x <;> simp [H.dd, *]

theorem step (g : E →ₗ[C] E'') (h : ∀ x, d1.rTensor (ker g) x = 0 → ∃ y, d0.rTensor (ker g) y = x)
    (x) (hx : d1.rTensor E x = 0) (hg : g.lTensor X1 x = 0) :
    ∃ y, d0.rTensor E y = x ∧ g.lTensor X0 y = 0 := by
  have := H.flat1; have := H.flat2
  obtain ⟨z, rfl⟩ := (Module.Flat.lTensor_exact X1 (exact_subtype_ker_map g) x).1 hg
  obtain ⟨y, rfl⟩ := h z (Module.Flat.lTensor_preserves_injective_linearMap _
    (ker g).injective_subtype (by rw [← rl, hx, map_zero]))
  exact ⟨_, rl _ _ y, by rw [← lTensor_comp_apply, comp_ker_subtype]; simp⟩

theorem h1_nil (k : Nil 𝔫 E) : ∀ x, d1.rTensor E x = 0 → ∃ y, d0.rTensor E y = x := by
  obtain ⟨n, k⟩ := k
  refine devissage (𝔫 := 𝔫) le_rfl (fun E _ _ => ∀ x, d1.rTensor E x = 0 → ∃ y, d0.rTensor E y = x)
    (fun ι => H.h1 _ ((kills_quot 𝔫).finsupp ι))
    (fun E E' _ _ _ _ f hf k _ => H.h1 _ (k.of_surjective f hf)) (fun E _ _ N _ a b x hx => ?_) E k
  obtain ⟨y, hy⟩ := b (N.mkQ.lTensor _ x) (by rw [rl, hx, map_zero])
  obtain ⟨y, rfl⟩ := lTensor_surjective X0 N.mkQ_surjective y
  obtain ⟨z, hz, -⟩ := H.step N.mkQ (by rwa [Submodule.ker_mkQ]) (x - d0.rTensor E y)
    (by simp [hx, H.dd']) (by rw [map_sub, ← rl, hy, sub_self])
  exact ⟨z + y, by simp [hz]⟩

theorem isExact (n : ℕ) : (h0 d0).IsExact (𝔫 ^ n) 𝔫 where
  half f g _ hf _ e x hx := by
    have := H.flat0; have := H.flat1
    obtain ⟨z, hz⟩ := (Module.Flat.lTensor_exact X0 e x.1).1 congr($hx.1)
    exact ⟨⟨z, Module.Flat.lTensor_preserves_injective_linearMap f hf
      (by rw [← rl, hz, map_zero]; exact x.2)⟩, Subtype.ext hz⟩
  epi f k hf x := by
    obtain ⟨y, hy⟩ := lTensor_surjective X0 hf x.1
    obtain ⟨z, a, b⟩ := H.step f (H.h1_nil ⟨n, k.sub _⟩) _ (H.dd' y) (by rw [← rl, hy]; exact x.2)
    exact ⟨⟨y - z, by simp [a]⟩, Subtype.ext (by rw [h0_map]; simp [hy, b])⟩
  mono f _ hf x y e :=
    have := H.flat0
    Subtype.ext (Module.Flat.lTensor_preserves_injective_linearMap f hf congr($e.1))
  finitary ι x := by
    have : ∀ x : X0 ⊗[C] (ι →₀ C ⧸ 𝔫), ∀ᶠ s : Finset ι in Filter.atTop,
        ∑ i ∈ s, (Finsupp.lsingle i).lTensor X0 ((Finsupp.lapply i).lTensor X0 x) = x := fun x => by
      induction x with
      | zero => simp
      | tmul a f =>
        filter_upwards [Filter.eventually_ge_atTop f.support] with s hs
        simp only [lTensor_tmul, ← tmul_sum]
        exact congrArg _ ((Finsupp.sum_of_support_subset f hs _ (by simp)).symm.trans f.sum_single)
      | add x y a b => filter_upwards [a, b] with s a b; simp [Finset.sum_add_distrib, a, b]
    obtain ⟨s, hs⟩ := (this x.1).exists
    exact ⟨s, Subtype.ext ((Submodule.coe_sum _ _ _).trans hs)⟩

end IsFlatWithVanishingH1
end ArtinSoluble.R.Lift
