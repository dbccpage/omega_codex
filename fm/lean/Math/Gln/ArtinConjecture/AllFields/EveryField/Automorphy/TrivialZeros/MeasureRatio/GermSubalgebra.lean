import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Cancellation
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.VanishingOrderDefs
import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.Uniqueness
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundaryValues
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio.PtRing
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.EF Filter IsLocalRing

theorem frequently_val_mul_ne_zero {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : L.Loc.Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
    [L.HasQuad K] {𝒯 : Companions₂.Torus K} {t : Bool} {C : Companions₂.CompleteFieldOverPadicComplex p} {m : Emb p K → ℤ}
    {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
    {ι : Λ →+* C.C} (hι : IsPoint ι) {x y : 𝒯.E.𝔸 Λ} (hx : Bdry.IsOver x) (hy : Bdry.IsOver y)
    (fx : ∃ᶠ z in Companions₂.Torus.far 𝔈 𝒯 t C m, 𝒯.E.val ι x z.2 ≠ 0)
    (fy : ∃ᶠ z in Companions₂.Torus.far 𝔈 𝒯 t C m, 𝒯.E.val ι y z.2 ≠ 0) :
    ∃ᶠ z in Companions₂.Torus.far 𝔈 𝒯 t C m, 𝒯.E.val ι (x * y) z.2 ≠ 0 := by
  let _ : NormedAlgebra ℚ_[p] C.C := .restrictScalars ℚ_[p] ℂ_[p] C.C
  obtain ⟨Q, ⟨f, hf, hQ⟩, hi⟩ := (⟨Λ, ι, hι⟩ : Edge.Pointed p C.C).exists_injective
  have := hf
  have : CA.IsCNL Q.S := ⟨⟩
  have oX : Bdry.IsOver (𝒯.E.spec f x) := Edge.isOver_map f 𝒯.E.isHom_id hx
  have oY : Bdry.IsOver (𝒯.E.spec f y) := Edge.isOver_map f 𝒯.E.isHom_id hy
  have vX : ∀ᶠ χ in Edge.near C.C 𝒯.E, 𝒯.E.val Q.ι (𝒯.E.spec f x) χ = 𝒯.E.val ι x χ := by
    have := 𝒯.E.val_spec (C := C.C) Q.pt f hx
    rw [hQ] at this; exact this
  have vY : ∀ᶠ χ in Edge.near C.C 𝒯.E, 𝒯.E.val Q.ι (𝒯.E.spec f y) χ = 𝒯.E.val ι y χ := by
    have := 𝒯.E.val_spec (C := C.C) Q.pt f hy
    rw [hQ] at this; exact this
  have nX : 𝒯.E.spec f x ≠ 0 := by
    intro h0
    obtain ⟨z, h1, h2, h3⟩ := (fx.and_eventually ((Companions₂.Torus.far_near.eventually vX).and
      (Companions₂.Torus.far_near.eventually (Edge.val_zero (C := C.C) 𝒯.E Q.pt)))).exists
    rw [h0] at h2; exact h1 (h2.symm.trans h3)
  by_contra H
  rw [Filter.not_frequently] at H
  have key := Companions₂.HyperplaneSections.cancel (𝔈 := 𝔈) (t := t) (m := m) (I := Unit) (R := C.C) Q.pt hi oX nX
    (f := fun _ _ => (1 : C.C)) (fun _ => Companions₂.Torus.holOn_const _)
    (x := fun _ => 𝒯.E.val Q.ι (𝒯.E.spec f y)) (fun _ => (Edge.overFun_val (C := C.C) 𝒯.E Q.pt oY).1) (by
      filter_upwards [H, Companions₂.Torus.far_near.eventually vX, Companions₂.Torus.far_near.eventually vY,
        Companions₂.Torus.far_near.eventually (Edge.val_mul (C := C.C) 𝒯.E hι hx hy)] with z h a b c
      simp only [Finset.univ_unique, Finset.sum_singleton, smul_eq_mul]
      rw [a, b, one_mul, ← c]; exact not_not.1 h)
  obtain ⟨z, h1, h2, h3⟩ := (fy.and_eventually (key.and (Companions₂.Torus.far_near.eventually vY))).exists
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul] at h2
  exact h1 (h3.symm.trans h2)

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio.PtRing

namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio.PtRing
open ArtinSoluble Gal RankInduction₂ Filter Topology
open ArtinSoluble.L (PField Chars Emb cmType)
open MC (𝕆)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {n : ℕ} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {𝔈 : L.Loc.Curve p} [Fact (7 ≤ p)]
  {σ : Site k u} {P : Pt S N B} {i : Fin D.N} {b : ℤ}

theorem far_mul (c : Test σ P i b) {x y : σ.𝒯.E.𝔸 (𝕆 N.Λ)} (hx : L.Bdry.IsOver x) (hy : L.Bdry.IsOver y)
    (fx : ∃ᶠ z in Companions₂.Torus.far 𝔈 σ.𝒯 k.t C c.m, σ.𝒯.E.val P.ι x z.2 ≠ 0)
    (fy : ∃ᶠ z in Companions₂.Torus.far 𝔈 σ.𝒯 k.t C c.m, σ.𝒯.E.val P.ι y z.2 ≠ 0) :
    ∃ᶠ z in Companions₂.Torus.far 𝔈 σ.𝒯 k.t C c.m, σ.𝒯.E.val P.ι (x * y) z.2 ≠ 0 :=
  frequently_val_mul_ne_zero P.point hx hy fx fy

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio.PtRing

namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio.PtRing
open ArtinSoluble Gal RankInduction₂ Filter Topology
open ArtinSoluble.L (PField Chars Emb cmType)
open MC (𝕆)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {n : ℕ} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {𝔈 : L.Loc.Curve p} [Fact (7 ≤ p)]
  {σ : Site k u} {P : Pt S N B} {i : Fin D.N} {b : ℤ}

section Coord
variable {κ M W : Type} [Field κ] [AddCommGroup M] [Module κ M] [AddCommGroup W] [Module κ W]

def cf {I : Type} (l : M →ₗ[κ] κ) (F : I → M ⊗[κ] W) : I → W := fun x => TensorProduct.lid κ W (l.rTensor W (F x))

theorem expand {ι : Type} [Fintype ι] (bs : Module.Basis ι κ M) (t : M ⊗[κ] W) :
    t = ∑ s, bs s ⊗ₜ TensorProduct.lid κ W ((bs.coord s).rTensor W t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x w =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Module.Basis.coord_apply, ← TensorProduct.smul_tmul,
      ← TensorProduct.sum_tmul, bs.sum_repr]
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
end Coord

section Ring
variable {κ M W : Type} [Field κ] [CommRing M] [Algebra κ M] [CommRing W] [Algebra κ W]

theorem coeff_mul_eq_sum_basis {ι I : Type} [Fintype ι] (bs : Module.Basis ι κ M) (l : M →ₗ[κ] κ) (F F' : I → M ⊗[κ] W) :
    cf l (F * F') = ∑ s, ∑ t, l (bs s * bs t) • (cf (bs.coord s) F * cf (bs.coord t) F') := by
  funext x
  simp only [cf, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply]
  conv_lhs => rw [expand bs (F x), expand bs (F' x)]
  simp only [Finset.sum_mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
end Ring

theorem exists_sub {E : Scal O} (R : ArtinLocalAlgebra E.κ) {I : Type} (𝓡 : Submodule E.κ (I → E.W)) (L : Filter I)
    (one : (1 : I → E.W) ∈ 𝓡) (mul : ∀ x ∈ 𝓡, ∀ y ∈ 𝓡, x * y ∈ 𝓡) (germ : ∀ g : I → E.W, g =ᶠ[L] 0 → g ∈ 𝓡) :
    ∃ 𝒢 : Subalgebra R (I → R ⊗[E.κ] E.W), (∀ F, F ∈ 𝒢 ↔ OrdinaryEigenvalueData.CoordinatesMem 𝓡 F) ∧ ∀ F ∈ 𝒢, ∀ F', F =ᶠ[L] F' → F' ∈ 𝒢 := by
  have key : ∀ F : I → R ⊗[E.κ] E.W, OrdinaryEigenvalueData.CoordinatesMem 𝓡 F ↔ ∀ l : R →ₗ[E.κ] E.κ, cf l F ∈ 𝓡 := fun _ => Iff.rfl
  let bs := Module.finBasis E.κ R
  refine ⟨{ carrier := {F | OrdinaryEigenvalueData.CoordinatesMem 𝓡 F}
            mul_mem' := fun {F G} hF hG => (key _).2 fun l => by
              rw [coeff_mul_eq_sum_basis bs]
              exact Submodule.sum_mem _ fun s _ => Submodule.sum_mem _ fun t _ =>
                𝓡.smul_mem _ (mul _ ((key F).1 hF _) _ ((key G).1 hG _))
            one_mem' := (key _).2 fun l => by
              convert 𝓡.smul_mem (l 1) one using 1
              funext x; simp [cf, Algebra.TensorProduct.one_def]
            add_mem' := fun {F G} hF hG => (key _).2 fun l => by
              convert 𝓡.add_mem ((key F).1 hF l) ((key G).1 hG l) using 1
              funext x; simp [cf]
            zero_mem' := (key _).2 fun l => by
              convert 𝓡.zero_mem using 1
              funext x; simp [cf]
            algebraMap_mem' := fun r => (key _).2 fun l => by
              convert 𝓡.smul_mem (l r) one using 1
              funext x; simp [cf, Algebra.TensorProduct.algebraMap_apply] }, fun F => Iff.rfl, ?_⟩
  intro F hF F' hFF'
  refine (key _).2 fun l => ?_
  have d : cf l F' - cf l F ∈ 𝓡 := germ _ (hFF'.mono fun x h => by simp only [cf, Pi.sub_apply, Pi.zero_apply, h, sub_self])
  convert 𝓡.add_mem ((key F).1 hF l) d using 1
  abel

theorem mul_inverse_mul_inverse_eq_zero {M : Type} [CommMonoidWithZero M] (x y x' y' : M) (h : x' * y' = 0) :
    x * Ring.inverse x' * (y * Ring.inverse y') = 0 := by
  rw [mul_mul_mul_comm, ← Ring.mul_inverse_rev' (Commute.all _ _), mul_comm y' x', h, Ring.inverse_zero, mul_zero]

variable (𝔈) (c : Test σ P i b)

def Gen : Set ((σ.𝒯.G →* Oˣ) → N.E.W) := {F | ∃ (m : An.Two.Maps σ.𝒯.E N.Λ σ.𝒯.d) (a a' : _), c.IsGood 𝔈 (m.edge a) (m.edge a') ∧
  ∀ᶠ χ in σ.generic, letI v a := algebraMap _ (FractionRing (𝕆 N.E.Λ)) (MC.evAt ((Units.map (algebraMap O N.E.Λ).toMonoidHom).comp χ) (m.mc a))
    F χ = 1 ⊗ₜ (v a * Ring.inverse (v a'))}

theorem 𝓡_eq : c.𝓡 𝔈 = Submodule.span _ (Gen 𝔈 c) := rfl

theorem far_neBot : (Companions₂.Torus.far 𝔈 σ.𝒯 k.t C c.m).NeBot := by
  rw [Filter.neBot_iff]; intro h
  have e := Companions₂.Torus.eqOn_of_far (𝔈 := 𝔈) (A := C.C) (f := fun _ => (0 : C.C)) (g := fun _ => 1) (Companions₂.Torus.holOn_const _)
    (Companions₂.Torus.holOn_const _) (by rw [h]; exact Filter.eventually_bot) c.γ.mem_hyp
  exact zero_ne_one e

theorem ne_zero_of_frequently_val_ne_zero {x : σ.𝒯.E.𝔸 (𝕆 N.Λ)} (h : ∃ᶠ y in Companions₂.Torus.far 𝔈 σ.𝒯 k.t C c.m, σ.𝒯.E.val P.ι x y.2 ≠ 0) : x ≠ 0 := by
  letI : NormedAlgebra ℚ_[p] C.C := .restrictScalars ℚ_[p] ℂ_[p] C.C
  rintro rfl
  obtain ⟨y, h1, h2⟩ := (h.and_eventually (Companions₂.Torus.far_near.eventually (L.Edge.val_zero (C := C.C) σ.𝒯.E P.point))).exists
  exact h1 h2

theorem frequently_val_one_ne_zero : ∃ᶠ y in Companions₂.Torus.far 𝔈 σ.𝒯 k.t C c.m, σ.𝒯.E.val P.ι 1 y.2 ≠ 0 := by
  letI : NormedAlgebra ℚ_[p] C.C := .restrictScalars ℚ_[p] ℂ_[p] C.C
  haveI := far_neBot 𝔈 c
  exact ((Companions₂.Torus.far_near.eventually (L.Edge.val_one (C := C.C) σ.𝒯.E P.point)).mono fun y h => by
    rw [h]; exact one_ne_zero).frequently

theorem isGood_one : c.IsGood 𝔈 1 1 := by
  have n1 := ne_zero_of_frequently_val_ne_zero 𝔈 c (frequently_val_one_ne_zero 𝔈 c)
  refine ⟨n1, 1, 1, fun _ => 1, fun _ => 1, (L.Bdry.dagger _ _).one_mem, (L.Bdry.dagger _ _).one_mem, n1, rfl,
    Companions₂.Torus.holOn_const _, Companions₂.Torus.holOn_const _, ?_, dvd_rfl, Or.inr one_ne_zero, frequently_val_one_ne_zero 𝔈 c, .of_forall fun _ => rfl⟩
  rw [Companions₂.Path.jet_const, map_one]; exact one_ne_zero

theorem one_gen : (1 : (σ.𝒯.G →* Oˣ) → N.E.W) ∈ Gen 𝔈 c := by
  obtain ⟨U⟩ := An.Two.nonempty (E := σ.𝒯.E) N.Λ σ.𝒯.ℓ_eq
  refine ⟨U.default, 1, 1, by simpa only [map_one] using isGood_one 𝔈 c, .of_forall fun χ => ?_⟩
  simp only [Pi.one_apply, map_one, Ring.inverse_one, mul_one]
  rfl

theorem germ_mem {g : (σ.𝒯.G →* Oˣ) → N.E.W} (hg : g =ᶠ[σ.generic] 0) : g ∈ c.𝓡 𝔈 := by
  have h1 : 1 + g ∈ c.𝓡 𝔈 := by
    obtain ⟨m, a, a', h, e⟩ := one_gen 𝔈 c
    refine Submodule.subset_span ⟨m, a, a', h, ?_⟩
    filter_upwards [e, hg] with χ e1 e2
    try dsimp only at e1 ⊢
    rw [Pi.add_apply, e1, e2, Pi.zero_apply, add_zero]
  have h2 : (1 : (σ.𝒯.G →* Oˣ) → N.E.W) ∈ c.𝓡 𝔈 := Submodule.subset_span (one_gen 𝔈 c)
  simpa using Submodule.sub_mem _ h1 h2

theorem gen_mul {F F'} (hF : F ∈ Gen 𝔈 c) (hF' : F' ∈ Gen 𝔈 c) : F * F' ∈ c.𝓡 𝔈 := by
  obtain ⟨m, a, a', ⟨-, e, e', f, f', ho, ho', -, eq, hf, hf', j, jd, fc, fr, ev⟩, hv⟩ := hF
  obtain ⟨m₂, b, b', ⟨-, g, g', h, h', go, go', -, eq2, hh, hh', j2, jd2, hc2, fr2, ev2⟩, hv2⟩ := hF'
  have hm : m = m₂ := (An.Two.nonempty (E := σ.𝒯.E) N.Λ σ.𝒯.ℓ_eq).elim fun _ => Subsingleton.elim _ _
  subst hm
  letI : NormedAlgebra ℚ_[p] C.C := .restrictScalars ℚ_[p] ℂ_[p] C.C
  by_cases z : a' * b' = 0
  · refine germ_mem 𝔈 c ?_
    filter_upwards [hv, hv2] with χ h1 h2
    try dsimp only at h1 h2
    rw [Pi.mul_apply, h1, h2, Algebra.TensorProduct.tmul_mul_tmul, mul_inverse_mul_inverse_eq_zero, TensorProduct.tmul_zero, Pi.zero_apply]
    beta_reduce
    rw [← map_mul, ← map_mul, ← map_mul, z, map_zero, map_zero, map_zero]
  have fm := far_mul c go' ho' fr2 fr
  have fm' : ∃ᶠ y in Companions₂.Torus.far 𝔈 σ.𝒯 k.t C c.m, σ.𝒯.E.val P.ι (e' * g') y.2 ≠ 0 := by
    rw [mul_comm]; exact fm
  refine Submodule.subset_span ⟨m, a * b, a' * b', ⟨fun h0 => z (m.edge_injective σ.𝒯.ℓ_eq (h0.trans (map_zero _).symm)),
    e * g, e' * g', f * h, f' * h', (L.Bdry.dagger _ _).mul_mem ho go, (L.Bdry.dagger _ _).mul_mem ho' go',
    ne_zero_of_frequently_val_ne_zero 𝔈 c fm', ?_, hf.mul hh, hf'.mul hh', ?_, ?_, ?_, fm', ?_⟩, ?_⟩
  · rw [map_mul, map_mul]
    linear_combination (m.edge b * g') * eq + (m.edge a' * e) * eq2
  · rw [Companions₂.Path.jet_mul c.γ hf' hh']; exact mul_ne_zero j j2
  · rw [Companions₂.Path.jet_mul c.γ hf' hh', Companions₂.Path.jet_mul c.γ hf hh]; exact mul_dvd_mul jd jd2
  · rcases fc with fc | fc
    · exact Or.inl fc
    · rcases hc2 with hc2 | hc2
      · exact Or.inl hc2
      · exact Or.inr (mul_ne_zero fc hc2)
  · filter_upwards [ev, ev2, Companions₂.Torus.far_near.eventually (L.Edge.val_mul (C := C.C) σ.𝒯.E P.point ho' go'),
      Companions₂.Torus.far_near.eventually (L.Edge.val_mul (C := C.C) σ.𝒯.E P.point ho go)] with y h1 h2 h3 h4
    rw [Pi.mul_apply, Pi.mul_apply, h3, h4]
    linear_combination (h y.2 * σ.𝒯.E.val P.ι g' y.2) * h1 + (f' y.2 * σ.𝒯.E.val P.ι e y.2) * h2
  · filter_upwards [hv, hv2] with χ h1 h2
    try dsimp only at h1 h2 ⊢
    rw [Pi.mul_apply, h1, h2, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    congr 1
    beta_reduce
    simp only [map_mul]
    rw [Ring.mul_inverse_rev' (Commute.all _ _)]
    ring

theorem mul_mem' {x y} (hx' : x ∈ Submodule.span N.E.κ (Gen 𝔈 c)) (hy' : y ∈ Submodule.span N.E.κ (Gen 𝔈 c)) :
    x * y ∈ c.𝓡 𝔈 := by
  induction hx' using Submodule.span_induction with
  | mem x hx =>
    induction hy' using Submodule.span_induction with
    | mem y hy => exact gen_mul 𝔈 c hx hy
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul r y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
  | zero => rw [zero_mul]; exact zero_mem _
  | add x z _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | smul r x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h

theorem mul_mem {x y} (hx : x ∈ c.𝓡 𝔈) (hy : y ∈ c.𝓡 𝔈) : x * y ∈ c.𝓡 𝔈 := mul_mem' 𝔈 c hx hy

variable (R) in
theorem exists_ring_aux : ∃ 𝒢 : Subalgebra R ((σ.𝒯.G →* Oˣ) → R ⊗[N.E.κ] N.E.W), (∀ F, F ∈ 𝒢 ↔ OrdinaryEigenvalueData.CoordinatesMem (c.𝓡 𝔈) F) ∧
    ∀ F ∈ 𝒢, ∀ F', F =ᶠ[σ.generic] F' → F' ∈ 𝒢 :=
  exists_sub R (c.𝓡 𝔈) σ.generic (Submodule.subset_span (one_gen 𝔈 c)) (fun _ hx _ hy => mul_mem 𝔈 c hx hy)
    fun _ hg => germ_mem 𝔈 c hg

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio.PtRing
