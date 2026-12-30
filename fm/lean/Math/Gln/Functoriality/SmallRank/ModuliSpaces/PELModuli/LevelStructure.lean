import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianKrullTorsionPointsCardinality
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.TrivialBaseChange
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw
noncomputable section
namespace UnitaryShimuraModels.LevelStructurePoints
open AbS
variable {Ω : Type} [Field Ω] {g : ℕ} (X : AbS Ω g)

theorem pow_eq {T : SmallScheme₄} (t : T ⟶ Sp Ω) (x : X.Pt t) (c : ℕ) :
    (letI := X.L.pointGroup t; (show SchemeHomOver t X.f from x) ^ c) = c • x := by
  letI := X.L.pointGroup t
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [pow_succ, succ_nsmul]
    exact congrArg (fun z : X.Pt t => z + x) ih

theorem finComb_eq {T : SmallScheme₄} (t : T ⟶ Sp Ω) {m : ℕ} (x : Fin m → X.Pt t) (c : Fin m → ℕ) :
    (X.L.finComb t x c : X.Pt t) = ∑ i, c i • x i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h := ih (fun i => x i.succ) (fun i => c i.succ)
    rw [Fin.sum_univ_succ, ← h, ← pow_eq X t (x 0) (c 0)]
    unfold RelativeGroupLaw.finComb
    letI := X.L.pointGroup t
    rw [List.ofFn_succ, List.prod_cons]
    rfl

theorem card_tors [CharZero Ω] {k : Type} [Field k] [IsAlgClosed k] (sk : Ω →+* k) (n : ℕ) (hn : n ≠ 0) :
    Nat.card {x : X.Pt (spm sk) // n • x = 0} = n ^ (2 * g) := by
  letI : Algebra Ω k := sk.toAlgebra
  have h := natCard_torsionBy_algPoints_eq_pow_of_topologicalKrullDim_eq X.L X.comm X.bundle g X.dim k n
    (Nat.cast_ne_zero.2 hn)
  rw [← h]
  exact Nat.card_congr ⟨fun x => ⟨AlgPoints.ofPoint x.1, (AlgPoints.mem_torsionBy_iff n _).2 x.2⟩,
    fun y => ⟨AlgPoints.toPoint y.1, (AlgPoints.mem_torsionBy_iff n _).1 y.2⟩, fun _ => rfl, fun _ => rfl⟩

theorem epi_spm_of_field {k : Type} [Field k] (sk : Ω →+* k) : Epi (spm sk) := by
  letI : Algebra Ω k := sk.toAlgebra
  have hf : (CommRingCat.ofHom sk).hom.FaithfullyFlat :=
    (RingHom.faithfullyFlat_algebraMap_iff (R := Ω) (S := k)).2 inferInstance
  obtain ⟨h1, h2⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom sk)).2 hf
  exact Flat.epi_of_flat_of_surjective _

theorem res_inj {k : Type} [Field k] (sk : Ω →+* k) :
    Function.Injective (Pt.res X (spm sk) (Category.comp_id _) : X.Pt (𝟙 (Sp Ω)) →+ X.Pt (spm sk)) := by
  intro x y h
  haveI := epi_spm_of_field sk
  exact Subtype.ext ((cancel_epi (spm sk)).1 (congrArg Subtype.val h))

variable {X}
theorem fld_indep (n : ℕ) (P : Fin (2 * g) → X.Pt (𝟙 (Sp Ω)))
    (H : ∀ c c' : Fin (2 * g) → Fin n, ∑ i, (c i : ℕ) • P i = ∑ i, (c' i : ℕ) • P i → c = c')
    (k : Type) [Field k] [IsAlgClosed k] (sk : Ω →+* k) (c c' : Fin (2 * g) → Fin n)
    (h : X.L.finComb (Spec.map (CommRingCat.ofHom sk))
        (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i)) (fun i => (c i : ℕ)) =
      X.L.finComb (Spec.map (CommRingCat.ofHom sk))
        (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i)) (fun i => (c' i : ℕ))) :
    c = c' := by
  refine H c c' (res_inj X sk ?_)
  have e : ∀ c : Fin (2 * g) → Fin n, Pt.res X (spm sk) (Category.comp_id _) (∑ i, (c i : ℕ) • P i) =
      X.L.finComb (spm sk) (fun i => Pt.res X (spm sk) (Category.comp_id _) (P i)) (fun i => (c i : ℕ)) := by
    intro c
    rw [finComb_eq, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_nsmul _ _ _
  rw [e, e]
  exact h

theorem fld_span [CharZero Ω] (n : ℕ) (hn : 0 < n) (P : Fin (2 * g) → X.Pt (𝟙 (Sp Ω)))
    (hP : ∀ i, n • P i = 0)
    (H : ∀ c c' : Fin (2 * g) → Fin n, ∑ i, (c i : ℕ) • P i = ∑ i, (c' i : ℕ) • P i → c = c')
    (k : Type) [Field k] [IsAlgClosed k] (sk : Ω →+* k)
    (Q : SchemeHomOver (Spec.map (CommRingCat.ofHom sk)) X.f)
    (hQ : X.L.nsmul (Spec.map (CommRingCat.ofHom sk)) n Q = X.L.one (Spec.map (CommRingCat.ofHom sk))) :
    ∃ c : Fin (2 * g) → Fin n, X.L.finComb (Spec.map (CommRingCat.ofHom sk))
      (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i))
      (fun i => (c i : ℕ)) = Q := by
  let r : X.Pt (𝟙 (Sp Ω)) →+ X.Pt (spm sk) := Pt.res X (spm sk) (Category.comp_id _)
  have hF : ∀ c : Fin (2 * g) → Fin n, n • r (∑ i, (c i : ℕ) • P i) = 0 := fun c => by
    rw [← map_nsmul, Finset.smul_sum]
    simp only [smul_comm n, hP, smul_zero, Finset.sum_const_zero, map_zero]
  let F : (Fin (2 * g) → Fin n) → {x : X.Pt (spm sk) // n • x = 0} := fun c => ⟨_, hF c⟩
  have hinj : Function.Injective F := fun c c' h => H c c' (res_inj X sk (congrArg Subtype.val h))
  have hcard := card_tors X sk n hn.ne'
  haveI : Finite {x : X.Pt (spm sk) // n • x = 0} :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hb : Function.Bijective F := (Function.Injective.bijective_of_nat_card_le hinj (by
    rw [hcard]; simp [Nat.card_eq_fintype_card]))
  obtain ⟨c, hc⟩ := hb.2 ⟨Q, hQ⟩
  refine ⟨c, ?_⟩
  have h1 : r (∑ i, (c i : ℕ) • P i) = Q := congrArg Subtype.val hc
  have e : r (∑ i, (c i : ℕ) • P i) =
      X.L.finComb (spm sk) (fun i => r (P i)) (fun i => (c i : ℕ)) := by
    rw [finComb_eq, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_nsmul _ _ _
  exact e.symm.trans h1
end UnitaryShimuraModels.LevelStructurePoints
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped MonoidalCategory
open AlgebraicGeometry.Polarisation
noncomputable section
namespace UnitaryShimuraModels.LevelStructurePoints
open AbS UnitaryShimuraModels.Cl
variable {Ω : Type} [Field Ω] {g : ℕ}

theorem specMap_algebraMap_self_eq_id : spm (algebraMap Ω Ω) = 𝟙 (Sp Ω) := Spec.map_id _

def toId (X : AbS Ω g) : X.P Ω →+ X.Pt (𝟙 (Sp Ω)) :=
  Pt.res X (𝟙 _) (by rw [Category.id_comp, specMap_algebraMap_self_eq_id])

theorem toId_val (X : AbS Ω g) (x : X.P Ω) : (toId X x).1 = x.1 := Category.id_comp _

theorem toId_inj (X : AbS Ω g) : Function.Injective (toId X) := fun x y h =>
  Subtype.ext ((toId_val X x).symm.trans ((congrArg Subtype.val h).trans (toId_val X y)))

theorem indep {k : Type} [Field k] [NumberField k] {D : Dat k} {X : AbS Ω D.g} (η : D.V →+ X.P Ω)
    (hker : ∀ y, η y = 0 ↔ y ∈ D.Λ) (n : ℕ) (hn : 0 < n) (c c' : Fin (2 * D.g) → Fin n)
    (h : ∑ i, (c i : ℕ) • toId X (η ((n : ℚ)⁻¹ • D.e i)) = ∑ i, (c' i : ℕ) • toId X (η ((n : ℚ)⁻¹ • D.e i))) :
    c = c' := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hy : ∀ i, n • (n : ℚ)⁻¹ • D.e i = D.e i := fun i => by
    rw [← Nat.cast_smul_eq_nsmul ℚ n, smul_smul, mul_inv_cancel₀ hn', one_smul]
  have e : ∀ c : Fin (2 * D.g) → Fin n, ∑ i, (c i : ℕ) • toId X (η ((n : ℚ)⁻¹ • D.e i)) =
      toId X (η (∑ i, (c i : ℕ) • (n : ℚ)⁻¹ • D.e i)) := fun c => by
    simp only [map_sum, map_nsmul]
  rw [e, e] at h
  have h2 := toId_inj X h
  set z : D.V := ∑ i, (c i : ℕ) • (n : ℚ)⁻¹ • D.e i - ∑ i, (c' i : ℕ) • (n : ℚ)⁻¹ • D.e i with hz
  have hzΛ : z ∈ D.Λ := (hker z).1 (by rw [hz, map_sub, h2, sub_self])
  have hsum : ∑ j, ((c j : ℤ) - (c' j : ℤ)) • D.e j = n • z := by
    rw [hz, smul_sub, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ∀ a : ℕ, n • a • (n : ℚ)⁻¹ • D.e j = a • D.e j := fun a => by rw [smul_comm n a, hy]
    rw [hj, hj, sub_smul, natCast_zsmul, natCast_zsmul]
  funext j
  have hd := D.e_ind n _ z hzΛ hsum j
  have h0 := Int.eq_zero_of_abs_lt_dvd hd (by
    have h1 := (c j).2
    have h2 := (c' j).2
    rw [abs_lt]; omega)
  exact Fin.ext (by omega)

theorem ktriv {X : AbS Ω g} {M : X.A.Modules} (h : KEq X M 1) : KernelTrivial X.f X.L M := by
  intro R _ t x hx
  obtain ⟨φ, rfl⟩ := Spec.map_surjective t
  letI : Algebra Ω R := φ.hom.toAlgebra
  exact (one_smul ℕ (show X.P R from x)).symm.trans ((h R x).1 hx)

theorem nonempty_pb_tp_iso_tp_pb {A B : SmallScheme₄} (m : A ⟶ B) {M : B.Modules} (hM : Inv M) (n : ℕ) :
    Nonempty (pb m (tp M n) ≅ tp (pb m M) n) :=
  (cl_eq (h := invertible_pullback m (invertible_tensorPower hM n)) (h' := invertible_tensorPower (invertible_pullback m hM) n)).1 (by
    rw [cl_pullback₂ m (invertible_tensorPower hM n), cl_tensorPower hM, map_nsmul, cl_tensorPower (invertible_pullback m hM), cl_pullback₂ m hM])

theorem locIso {T : Type} [CommRing T] {A : SmallScheme₄} (f : A ⟶ Sp T) {M M' : A.Modules} (e : M ≅ M') :
    LocIsoOnBase f M M' := fun _ => ⟨⊤, trivial, ⟨(Scheme.Modules.pullback _).mapIso e⟩⟩

theorem root {d n : ℕ} (u : PolarisedAbelianScheme g d n Ω) (M : u.A.Modules) (hM : Inv M)
    (hK : KernelTrivial u.f u.L M) (t : ℕ) (ht : 1 ≤ t) (e : Nonempty (u.pol ≅ tp M t)) :
    PolarisedAbelianScheme.HasPrincipalRoot u := by
  refine ⟨Ω, inferInstance, Algebra.id Ω, inferInstance, fun L' hmul => ?_⟩
  have hpb := IsPullback.of_hasPullback u.f (Spec.map (CommRingCat.ofHom (algebraMap Ω Ω)))
  refine ⟨pb (pullback.fst u.f _) M, t, 0, by omega, invertible_pullback _ hM,
    KernelTrivial.pullback_of_isPullback (algebraMap Ω Ω) hpb u.L L' (fun t' P Q => hmul _ t' P Q) M hM hK, ?_⟩
  obtain ⟨e⟩ := e
  obtain ⟨e2⟩ := nonempty_pb_tp_iso_tp_pb (pullback.fst u.f (Spec.map (CommRingCat.ofHom (algebraMap Ω Ω)))) hM t
  exact locIso _ ((Scheme.Modules.pullback _).mapIso e ≪≫ e2 ≪≫ (ρ_ _).symm)
end UnitaryShimuraModels.LevelStructurePoints
end
end
