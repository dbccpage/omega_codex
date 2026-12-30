import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiInduction.Basic
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries Filter
open Gal XiInduction
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} (B : Base p) (t : Bool) {K : Fld E} [B.Over K.G] {ι R R' : Type} [Fintype ι] [DecidableEq ι]
  [CommRing R] [IsCNL R] [PComplete p R] [CommRing R'] [IsCNL R'] [PComplete p R'] (j : Blk.Unr p →+* R) {x : MatRep K.G ι R} {X S₀ S T : K.Lev}
variable {I : Type} [Fintype I] {F : I → Fld E} (ex : ∀ i, IsInGaloisPExtension K (F i)) (unr : ∀ i, UnramOutside K.G (F i).G S.set)
include unr

set_option maxHeartbeats 800000 in
theorem Xi_inductive (h : Small S x) (k : IsPrimitive (Xi B t j x S)) : ∃ u : ∀ i, 𝕀 R (S.above (ex i).le).LevelClassGroup, (∀ i, IsUnit (u i)) ∧
    Inductive K (pPlaces p) (fun i => S.above (ex i).le) fun i => inc R _ (u i) * Xi B t j (x.pull (Fld.res (ex i).le).toMonoidHom) _ := by
  obtain ⟨u, unit, H⟩ := XiInduction.core B t j ex unr h k
  refine ⟨fun i => push _ (.fst _ _) (u i), fun i => (unit i).map _, fun n χ η fin one rel => ?_⟩
  obtain ⟨μ, _, _, _, _, e, ω, χ, η, pow, inj, rfl, rfl⟩ : ∃ (μ : Type) (_ : CommGroup μ) (_ : TopologicalSpace μ) (_ : IsFiniteZpModule p μ) (_ : DiscreteTopology μ)
      (e : ℕ) (ω : μ →* ℂˣ) (α β : ∀ i, Fin (n i) → (S.above (ex i).le).LevelClassGroup →ₜ* μ), (∀ z : μ, z ^ p ^ e = 1) ∧ (∀ z, ω z = 1 → z = 1) ∧
      (χ = fun i a => ω.comp (α i a).toMonoidHom) ∧ η = fun i a => ω.comp (β i a).toMonoidHom := by
    obtain ⟨e, m⟩ := (eventually_all.2 fun i => eventually_all.2 fun a => (XiInduction.eventually_pow p (fin i a).1).and (XiInduction.eventually_pow p (fin i a).2.1)).exists
    have pow (z : rootsOfUnity (p ^ e) ℂ) : z ^ p ^ e = 1 := Subtype.ext z.2
    have : IsFiniteZpModule p (rootsOfUnity (p ^ e) ℂ) := .of_isPGroup fun z => ⟨e, pow z⟩
    exact ⟨_, _, _, this, inferInstance, e, Subgroup.subtype _, fun i a => ⟨_, IsFiniteZpModule.continuous ((χ i a).codRestrict _ (m i a).1)⟩,
      fun i a => ⟨_, IsFiniteZpModule.continuous ((η i a).codRestrict _ (m i a).2)⟩, pow, fun _ k => Subtype.ext k, rfl, rfl⟩
  obtain ⟨m, _, _, M, H⟩ := H pow
  choose l prim b H using H
  have H₀ := fun i χ => H i χ χ fun _ _ _ _ => rfl
  have H₁ := fun i a => H i (χ i a) (χ i a * η i a) fun w hw g m => mul_eq_left.2 (inj _ ((fin i a).2.2.triv w hw g m))
  obtain ⟨v, vz, hv⟩ := XiInduction.exists_ev (𝕆 R) ω
  obtain ⟨q, qz, can⟩ := XiInduction.exists_cancel S.LevelClassGroup v
  obtain ⟨c, hc⟩ : ∃ c : ℂ →+* _, ∀ z, q (of _ (z, 1)) = c (ω z) :=
    ⟨(algebraMap (TensorProduct ℤ ℂ (𝕆 R)) _).comp (algebraMap ℂ _), fun z => by rw [qz, vz]; rfl⟩
  have tr : q (∏ i, ∏ a, dt M ((mon K.G (chr R S (χ i a * η i a))).map (inc R _))) = q (∏ i, ∏ a, dt M ((mon K.G (chr R S (χ i a))).map (inc R _))) := by
    have E (i) (χ : (S.above (ex i).le).LevelClassGroup →ₜ* μ) :
        ((mon K.G (chr R S χ)).map (inc R _)).map q = (mon K.G (ω.comp (χ.comp (S.above _).toCl).toMonoidHom)).map c := by
      refine MonoidHom.ext fun g => Matrix.ext fun a b => ?_
      simp only [MatRep.map_apply, Matrix.map_apply, mon_apply]
      split
      · rw [chr_apply, inc, mapCoeff_of, hc]; rfl
      · simp only [map_zero]
    simp only [map_prod, map_groupRingDet, E, ← Fintype.prod_sigma']
    refine prod_groupRingDet_eq_of_trace_eq _ c fun g => ?_
    simpa [Fintype.sum_sigma, trace_mon, mul_sub, XiInduction.ind_sub, sub_eq_zero] using congrFun rel g
  have cl (i) : ∏ a, of (𝕆 R) ((χ i a * η i a) (l i), (1 : S.LevelClassGroup)) = ∏ a, of (𝕆 R) (χ i a (l i), (1 : S.LevelClassGroup)) := by
    have : ∏ a, η i a (l i) = 1 := inj _ (by simpa using congr($(one i) (l i)))
    rw [← map_prod, ← map_prod]
    exact congrArg _ (by simp [← prod_mk_prod, Finset.prod_mul_distrib, this])
  simp only [H₁] at tr
  simp only [H₀, Finset.prod_mul_distrib, cl] at tr
  replace tr := can _ _ _ (by
    obtain ⟨P, hP, -, E⟩ := XiInduction.exists_ideal (𝕆 R) S.LevelClassGroup
    simp only [← Finset.prod_mul_distrib, map_prod, E, Ideal.IsPrime.prod_mem_iff]
    rintro ⟨i, -, a, -, m⟩
    exact (E _).1 (prim i (χ i a)) (by rw [H₀, map_mul]; exact P.mul_mem_right _ m)) tr
  have mul (i a) : ω.comp (χ i a).toMonoidHom * ω.comp (η i a).toMonoidHom = ω.comp (χ i a * η i a).toMonoidHom := (ω.comp_mul ..).symm
  have f₁ (i) (χ : (S.above (ex i).le).LevelClassGroup →ₜ* μ) : (ContinuousMonoidHom.fst μ S.LevelClassGroup).comp (χ.prodMap (.id S.LevelClassGroup)) = χ.comp (.fst _ _) := rfl
  have f₂ (i) (χ : (S.above (ex i).le).LevelClassGroup →ₜ* μ) (π) : (ContinuousMonoidHom.fst μ S.LevelClassGroup).comp (χ.prod π) = χ := rfl
  simp only [f₁, f₂, mul, hv, map_mul, map_prod, XiInduction.push_inc, push_push, Finset.prod_mul_distrib] at tr ⊢
  exact tr

theorem primitive_norm (h : Small S x) (k : IsPrimitive (Xi B t j x S)) (i) :
    IsPrimitive (push _ (Cl.map (ex i).le subset_rfl : (S.above (ex i).le).LevelClassGroup →ₜ* S.LevelClassGroup)
      (Xi B t j (x.pull (Fld.res (ex i).le).toMonoidHom) (S.above (ex i).le))) := by
  obtain ⟨u, -, H⟩ := XiInduction.core B t j ex unr h k
  have : IsFiniteZpModule p Unit := .of_isPGroup fun _ => ⟨0, rfl⟩
  obtain ⟨m, _, _, M, H⟩ := H (μ := Unit) (e := 0) fun _ => rfl
  obtain ⟨l, H⟩ := H i
  obtain ⟨prim, b, H⟩ := H 1
  simp only [H 1 fun _ _ _ _ => rfl, map_mul, isPrimitive_mul, push_push] at prim
  exact prim.2.2

end ArtinAllFields.EF.MC
