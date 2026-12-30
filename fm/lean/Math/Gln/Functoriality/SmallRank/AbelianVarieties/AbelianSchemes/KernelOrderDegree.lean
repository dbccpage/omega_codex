import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.CentralDegrees
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Isogenies
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.PolarizationKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianMultiplicationDegree
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace FiniteSubgroupOrder

theorem ord_ker_deg {R : Type} [Field R] {g : ℕ} (X : AbS R g) (β : End X) [IsFinite (Hom.m (End.h β))]
    [Flat (Hom.m (End.h β))] :
    Ord X (fun _ _ _ x => Hom.app (End.h β) _ x = 0) (X.L.endDegree (End.h β).1) := by
  set φ : Hom X X := End.h β with hφdef
  set z : Sp R ⟶ X.A := (X.L.one (𝟙 (Sp R))).1 with hzdef
  have hzY : z ≫ X.f = 𝟙 _ := (X.L.one (𝟙 (Sp R))).2
  have hzero : ∀ (T : Type) [CommRing T] [Algebra R T], (0 : X.P T).1 = spm (algebraMap R T) ≫ z :=
    fun T _ _ => (congrArg Subtype.val (X.L.one_natural (𝟙 _) (spm (algebraMap R T)) (spm (algebraMap R T))
      (Category.comp_id _))).symm
  haveI : IsFinite (pullback.snd (Hom.m φ) z) := inferInstance
  haveI : Flat (pullback.snd (Hom.m φ) z) := inferInstance
  haveI : IsAffine (pullback (Hom.m φ) z) := isAffine_of_isAffineHom (pullback.snd (Hom.m φ) z)
  let φ₀ : CommRingCat.of R ⟶ Γ(pullback (Hom.m φ) z, ⊤) := Spec.preimage ((pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.snd (Hom.m φ) z)
  have hφ₀ : Spec.map φ₀ = (pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.snd (Hom.m φ) z := Spec.map_preimage _
  letI : Algebra R Γ(pullback (Hom.m φ) z, ⊤) := φ₀.hom.toAlgebra
  have hspm : spm (algebraMap R Γ(pullback (Hom.m φ) z, ⊤)) = (pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.snd (Hom.m φ) z := hφ₀
  have hfin : Module.Finite R Γ(pullback (Hom.m φ) z, ⊤) := by
    have : IsFinite (Spec.map φ₀) := by rw [hφ₀]; infer_instance
    exact (IsFinite.SpecMap_iff φ₀).1 this
  have hflat : Module.Flat R Γ(pullback (Hom.m φ) z, ⊤) := by
    have : Flat (Spec.map φ₀) := by rw [hφ₀]; infer_instance
    exact Flat.SpecMap_iff.1 this
  haveI := hfin
  haveI := hflat
  haveI : Module.FinitePresentation R Γ(pullback (Hom.m φ) z, ⊤) := Module.finitePresentation_of_finite R _
  have hfree : Module.Free R Γ(pullback (Hom.m φ) z, ⊤) := Module.free_of_flat_of_isLocalRing
  have hfstX : pullback.fst (Hom.m φ) z ≫ X.f = pullback.snd (Hom.m φ) z := by
    rw [← Hom.over φ, ← Category.assoc, pullback.condition, Category.assoc, hzY, Category.comp_id]
  let k₀ : X.P Γ(pullback (Hom.m φ) z, ⊤) := ⟨(pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.fst _ _, by rw [Category.assoc, hfstX, hspm]⟩
  have hker : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T),
      Hom.app φ _ x = 0 ↔ x.1 ≫ Hom.m φ = spm (algebraMap R T) ≫ z := by
    intro T _ _ x
    rw [← hzero]
    exact ⟨fun h => by rw [← h]; rfl, fun h => Subtype.ext h⟩
  have hrank : Module.finrank R Γ(pullback (Hom.m φ) z, ⊤) = X.L.endDegree (End.h β).1 := by
    haveI : IsFinite (X.L.endKerStr (End.h β).1) := inferInstanceAs (IsFinite (pullback.snd (Hom.m φ) z))
    haveI : Flat (X.L.endKerStr (End.h β).1) := inferInstanceAs (Flat (pullback.snd (Hom.m φ) z))
    have hd : X.L.endDegree (End.h β).1 =
        (X.L.endKerStr (End.h β).1).finrank (IsLocalRing.closedPoint R) :=
      RelativeGroupLaw.endDegree_of_isFinite X.L _
    rw [hd]
    have e : X.L.endKerStr (End.h β).1 =
        (pullback (Hom.m φ) z).isoSpec.hom ≫ spm (algebraMap R Γ(pullback (Hom.m φ) z, ⊤)) := by
      rw [hspm, Iso.hom_inv_id_assoc]
    haveI : IsFinite (spm (algebraMap R Γ(pullback (Hom.m φ) z, ⊤))) := by
      rw [hspm]; infer_instance
    haveI : Flat (spm (algebraMap R Γ(pullback (Hom.m φ) z, ⊤))) := by
      rw [hspm]; infer_instance
    rw [e, Scheme.Hom.finrank_comp_left_of_isIso, Scheme.Hom.finrank_SpecMap_algebraMap,
      Module.rankAtStalk_eq_finrank_of_free]
    first | rfl | simp
  refine ⟨Γ(pullback (Hom.m φ) z, ⊤), inferInstance, inferInstance, k₀, hfin, hfree, hrank,
    fun T _ _ x => ⟨⟨fun hx => ?_, ?_⟩, ?_⟩⟩
  · have w := (hker T x).1 hx
    have hr : Spec.map (Spec.preimage (pullback.lift x.1 (spm (algebraMap R T)) w ≫ (pullback (Hom.m φ) z).isoSpec.hom)) =
        pullback.lift x.1 (spm (algebraMap R T)) w ≫ (pullback (Hom.m φ) z).isoSpec.hom := Spec.map_preimage _
    set r := Spec.preimage (pullback.lift x.1 (spm (algebraMap R T)) w ≫ (pullback (Hom.m φ) z).isoSpec.hom)
    have hcomm : r.hom.comp (algebraMap R Γ(pullback (Hom.m φ) z, ⊤)) = algebraMap R T := by
      have e1 : Spec.map r ≫ Spec.map φ₀ = spm (algebraMap R T) := by
        rw [hr, hφ₀, Category.assoc, Iso.hom_inv_id_assoc]; exact pullback.lift_snd _ _ _
      rw [← Spec.map_comp] at e1
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective e1)
    refine ⟨{ r.hom with commutes' := fun a => RingHom.congr_fun hcomm a }, ?_⟩
    apply Subtype.ext
    show Spec.map (CommRingCat.ofHom r.hom) ≫ (pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.fst _ _ = x.1
    rw [CommRingCat.ofHom_hom, hr, Category.assoc, Iso.hom_inv_id_assoc]
    exact pullback.lift_fst _ _ _
  · rintro ⟨h, rfl⟩
    rw [hker]
    show (spm h.toRingHom ≫ (pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.fst _ _) ≫ Hom.m φ = _
    simp only [Category.assoc]
    rw [pullback.condition, ← Category.assoc (pullback (Hom.m φ) z).isoSpec.inv, ← hspm, ← Category.assoc, specMap_algHom_comp_algebraMap₂]
  · intro h h' e
    have e1 : (spm h.toRingHom ≫ (pullback (Hom.m φ) z).isoSpec.inv) ≫ pullback.fst _ _ =
        (spm h'.toRingHom ≫ (pullback (Hom.m φ) z).isoSpec.inv) ≫ pullback.fst _ _ := by
      have e0 := congrArg Subtype.val e
      simp only [Category.assoc]
      exact e0
    have hsn : ∀ u : Γ(pullback (Hom.m φ) z, ⊤) →ₐ[R] T, (spm u.toRingHom ≫ (pullback (Hom.m φ) z).isoSpec.inv) ≫ pullback.snd (Hom.m φ) z = spm (algebraMap R T) := by
      intro u; rw [Category.assoc, ← hspm, specMap_algHom_comp_algebraMap₂]
    have e2 : spm h.toRingHom ≫ (pullback (Hom.m φ) z).isoSpec.inv = spm h'.toRingHom ≫ (pullback (Hom.m φ) z).isoSpec.inv :=
      pullback.hom_ext e1 (by rw [hsn, hsn])
    have e3 := Spec.map_injective ((cancel_mono _).1 e2)
    exact AlgHom.coe_ringHom_injective (congrArg CommRingCat.Hom.hom e3)
end FiniteSubgroupOrder
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace FiniteSubgroupOrder
section
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {g : ℕ} {X : AbS Ω g}

def KernelTorsionSubgroup (φ : End X) (u : ℕ) : AddSubgroup (X.P Ω) where
  carrier := {x | Hom.app (End.h φ) _ x = 0 ∧ u • x = 0}
  zero_mem' := ⟨map_zero _, smul_zero _⟩
  add_mem' := fun {a b} ha hb => ⟨by rw [map_add, ha.1, hb.1, add_zero], by rw [smul_add, ha.2, hb.2, add_zero]⟩
  neg_mem' := fun {a} ha => ⟨by rw [map_neg, ha.1, neg_zero], by rw [smul_neg, ha.2, neg_zero]⟩

def TS (X : AbS Ω g) (u : ℕ) : AddSubgroup (X.P Ω) where
  carrier := {x | u • x = 0}
  zero_mem' := smul_zero _
  add_mem' := fun {a b} ha hb => by
    show u • (a + b) = 0
    rw [smul_add, show u • a = 0 from ha, show u • b = 0 from hb, add_zero]
  neg_mem' := fun {a} ha => by
    show u • (-a) = 0
    rw [smul_neg, show u • a = 0 from ha, neg_zero]

theorem card_le (β γ : End X) (u v : ℕ) (hu : (u : Ω) ≠ 0) (hu0 : 0 < u)
    (h : Hom.comp (End.h γ) (End.h β) = (u * v) • Hom.id X) [Finite (KernelTorsionSubgroup β u)] [Finite (KernelTorsionSubgroup γ u)] :
    u ^ (2 * g) ≤ Nat.card (KernelTorsionSubgroup β u) * Nat.card (KernelTorsionSubgroup γ u) := by
  have hT : Nat.card (TS X u) = u ^ (2 * g) := Obj.card_tors X u hu
  have hmem : ∀ x : TS X u, Hom.app (End.h β) _ x.1 ∈ KernelTorsionSubgroup γ u := by
    intro x
    have hx : u • x.1 = 0 := x.2
    refine ⟨?_, by rw [← map_nsmul, hx, map_zero]⟩
    rw [← Hom.comp_app, h, Hom.app_nsmul_id, mul_comm, mul_smul, hx, smul_zero]
  let f : TS X u →+ KernelTorsionSubgroup γ u := AddMonoidHom.mk' (fun x => ⟨Hom.app (End.h β) _ x.1, hmem x⟩)
    fun a b => Subtype.ext (map_add _ _ _)
  have h1 := f.ker.card_mul_index
  rw [AddSubgroup.index_ker, hT] at h1
  rw [← h1]
  refine Nat.mul_le_mul ?_ ?_
  · let e : f.ker → KernelTorsionSubgroup β u := fun x => ⟨x.1.1, congrArg Subtype.val x.2, x.1.2⟩
    refine Nat.card_le_card_of_injective e fun a b hab => ?_
    have h4 : (e a).1 = (e b).1 := congrArg Subtype.val hab
    exact Subtype.ext (Subtype.ext h4)
  · exact Nat.card_le_card_of_injective (fun x : f.range => x.1) Subtype.val_injective

theorem field_split (β γ : End X) (u v : ℕ) (hu0 : 0 < u) (hv0 : 0 < v) (huv : Nat.Coprime u v)
    (hu : (u : Ω) ≠ 0) (h1 : γ * β = ((u * v : ℕ) : End X)) (h2 : β * γ = ((u * v : ℕ) : End X)) :
    ∃ A B, Ord X (fun _ _ _ x => Hom.app (End.h β) _ x = 0 ∧ u • x = 0) A ∧
      Ord X (fun _ _ _ x => Hom.app (End.h β) _ x = 0 ∧ v • x = 0) B ∧
      X.L.endDegree (End.h β).1 = A * B ∧ A ∣ u ^ (2 * g) ∧ B ∣ v ^ (2 * g) := by
  have kr := KerRep_of isogOf_holds
  have hpos : 0 < u * v := Nat.mul_pos hu0 hv0
  have hc1 : Hom.comp (End.h γ) (End.h β) = (u * v) • Hom.id X := by
    show (γ * β : End X) = _
    rw [h1, ← nsmul_one]; rfl
  have hc2 : Hom.comp (End.h β) (End.h γ) = (u * v) • Hom.id X := by
    show (β * γ : End X) = _
    rw [h2, ← nsmul_one]; rfl
  obtain ⟨⟨f1, fl1, _⟩, _⟩ := isogOf_holds Ω g X X (End.h β) (End.h γ) (u * v) hpos hc1
  obtain ⟨⟨f2, fl2, _⟩, _⟩ := isogOf_holds Ω g X X (End.h γ) (End.h β) (u * v) hpos hc2
  obtain ⟨D, A, B, hD, hA, hB, e⟩ := ord_split kr (End.h β) (End.h γ) u v hu0 hv0 huv hc1
  obtain ⟨D', A', B', hD', hA', hB', e'⟩ := ord_split kr (End.h γ) (End.h β) u v hu0 hv0 huv hc2
  have eD : D = X.L.endDegree (End.h β).1 := ord_unique X hD (ord_ker_deg X β)
  have eD' : D' = X.L.endDegree (End.h γ).1 := ord_unique X hD' (ord_ker_deg X γ)
  have hdeg : X.L.endDegree (End.h β).1 * X.L.endDegree (End.h γ).1 = (u * v) ^ (2 * g) := by
    have n1 := SpecialisationDegrees.deg_ne_zero X hpos.ne' h1
    have n2 := SpecialisationDegrees.deg_ne_zero X hpos.ne' h2
    have h3 := SpecialisationDegrees.deg_mul X n1 n2
    rw [h1, SpecialisationDegrees.natCast_end] at h3
    have := SpecialisationDegrees.smooth_X X
    rw [← h3]
    exact RelativeGroupLaw.endDegree_nsmul_idPoint_eq_pow Ω X.f X.L X.comm X.bundle g (u * v) hpos
  rw [← eD, ← eD', e, e'] at hdeg
  have hne : (u * v) ^ (2 * g) ≠ 0 := pow_ne_zero _ hpos.ne'
  have hA0 : A ≠ 0 := fun h => hne (by rw [← hdeg, h]; simp)
  have hA'0 : A' ≠ 0 := fun h => hne (by rw [← hdeg, h]; simp)
  have sub : ∀ (φ : End X) (T : Type) [CommRing T] [Algebra Ω T] (x y : X.P T),
      (Hom.app (End.h φ) _ x = 0 ∧ u • x = 0) → (Hom.app (End.h φ) _ y = 0 ∧ u • y = 0) →
      (Hom.app (End.h φ) _ (x - y) = 0 ∧ u • (x - y) = 0) := fun φ T _ _ x y hx hy =>
    ⟨by rw [map_sub, hx.1, hy.1, sub_zero], by rw [smul_sub, hx.2, hy.2, sub_zero]⟩
  have cA : Nat.card (KernelTorsionSubgroup β u) = A :=
    card_of_ord X _ A u hu (sub β) (fun _ _ _ _ h => h.2) hA
  have cA' : Nat.card (KernelTorsionSubgroup γ u) = A' :=
    card_of_ord X _ A' u hu (sub γ) (fun _ _ _ _ h => h.2) hA'
  haveI : Finite (KernelTorsionSubgroup β u) := Nat.finite_of_card_ne_zero (by rw [cA]; exact hA0)
  haveI : Finite (KernelTorsionSubgroup γ u) := Nat.finite_of_card_ne_zero (by rw [cA']; exact hA'0)
  have hle : u ^ (2 * g) ≤ A * A' := by
    have := card_le β γ u v hu hu0 hc1
    rwa [cA, cA'] at this
  have hcop : Nat.Coprime (A * A') v := by
    refine Nat.coprime_of_dvd fun ℓ hℓ h3 h4 => ?_
    have h5 : ℓ ∣ u := by
      rcases (Nat.Prime.dvd_mul hℓ).1 h3 with h6 | h6
      · exact prime_dvd_of_killed (G := KernelTorsionSubgroup β u) u ℓ hℓ (fun x => Subtype.ext x.2.2) (by rw [cA]; exact h6)
      · exact prime_dvd_of_killed (G := KernelTorsionSubgroup γ u) u ℓ hℓ (fun x => Subtype.ext x.2.2) (by rw [cA']; exact h6)
    exact Nat.not_coprime_of_dvd_of_dvd hℓ.one_lt h5 h4 huv
  have hprod : (A * A') * (B * B') = u ^ (2 * g) * v ^ (2 * g) := by
    rw [← mul_pow, ← hdeg]; ring
  have hdiv : A * A' ∣ u ^ (2 * g) :=
    (hcop.pow_right (2 * g)).dvd_of_dvd_mul_right ⟨B * B', hprod.symm⟩
  have hAA : A * A' = u ^ (2 * g) :=
    Nat.le_antisymm (Nat.le_of_dvd (pow_pos hu0 _) hdiv) hle
  have hBB : B * B' = v ^ (2 * g) := by
    rw [hAA] at hprod
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hu0 _) hprod
  exact ⟨A, B, hA, hB, by rw [← eD, e], ⟨A', hAA.symm⟩, ⟨B', hBB.symm⟩⟩
end
end FiniteSubgroupOrder
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace FiniteSubgroupOrder
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w)

theorem exists_quasi (j : ℕ) : ∃ (c : D.Z) (r m : ℕ), j ≤ r ∧ ¬ l.p ∣ m ∧ 0 < m ∧
    (c : D.O) * (l.b₀ : D.O) ^ j = ((l.p ^ r * m : ℕ) : D.O) ∧
    (l.b₀ : D.O) ^ j * (c : D.O) = ((l.p ^ r * m : ℕ) : D.O) := by
  obtain ⟨b', M, hM, hb⟩ := SpecialisationDegrees.exists_mul_eq_nat (b₀_ne l)
  obtain ⟨a, m, hm, hMe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM.ne' l.p l.prime.ne_one
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => hm (h ▸ dvd_zero _)
  have e : l.b₀ ^ j * (b' ^ j * (l.p : D.Z) ^ j) = ((l.p ^ (a * j + j) * m ^ j : ℕ) : D.Z) := by
    rw [← mul_assoc, ← mul_pow, hb, hMe]; push_cast; ring
  refine ⟨b' ^ j * (l.p : D.Z) ^ j, a * j + j, m ^ j, by omega, fun h => hm (l.prime.dvd_of_dvd_pow h),
    pow_pos hm0 j, ?_, ?_⟩
  · have h := congrArg (fun z : D.Z => (z : D.O)) ((mul_comm _ _).trans e)
    simpa using h
  · have h := congrArg (fun z : D.Z => (z : D.O)) e
    simpa using h

theorem tor_iff {R : Type} [CommRing R] (X : AbS R D.g) (ι : D.O →+* End X) (j r : ℕ) (hjr : j ≤ r)
    {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) :
    (Hom.app (End.h (ι ((l.b₀ : D.O) ^ j))) _ x = 0 ∧ (l.p ^ r) • x = 0) ↔ l.Tor ι j x := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    obtain ⟨Y, Y', e⟩ := pow_le l j r hjr
    have e₂ : (l.p : D.Z) ^ j = Y * l.b₀ ^ j + Y' * (l.p : D.Z) ^ r := by rw [e]; ring
    have e' : ((l.p ^ j : ℕ) : D.O) = (Y : D.O) * (l.b₀ : D.O) ^ j + (Y' : D.O) * ((l.p ^ r : ℕ) : D.O) := by
      have h := congrArg (fun z : D.Z => (z : D.O)) e₂
      simpa using h
    rw [← orderActionOnPoints_natCast_apply ι, e', orderActionOnPoints_add_apply, orderActionOnPoints_mul_apply, orderActionOnPoints_mul_apply, orderActionOnPoints_natCast_apply, h2, orderActionOnPoints_apply_zero]
    have h1' : orderActionOnPoints ι ((l.b₀ : D.O) ^ j) x = 0 := h1
    rw [h1', orderActionOnPoints_apply_zero, add_zero]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hjr
    rw [pow_add, mul_comm, mul_smul, h2, smul_zero]

theorem ord_field {Ω : Type} [Field Ω] [IsAlgClosed Ω] (X : AbS Ω D.g) (ι : D.O →+* End X) (j d : ℕ)
    (hd : Ord X (fun _ _ _ x => l.Tor ι j x) d) : d = qw w ^ (j * D.N ^ 2) := by
  obtain ⟨c, r, m, hjr, hm, hm0, hO, hO'⟩ := exists_quasi l j
  haveI : Fact l.p.Prime := ⟨l.prime⟩
  let β : End X := ι ((l.b₀ : D.O) ^ j)
  let γ : End X := ι (c : D.O)
  have h1 : γ * β = ((l.p ^ r * m : ℕ) : End X) := by
    show ι _ * ι _ = _
    rw [← map_mul, hO, map_natCast]
  have h2 : β * γ = ((l.p ^ r * m : ℕ) : End X) := by
    show ι _ * ι _ = _
    rw [← map_mul, hO', map_natCast]
  have hpr0 : 0 < l.p ^ r := pow_pos l.prime.pos r
  have hcop1 : Nat.Coprime l.p m := (Nat.Prime.coprime_iff_not_dvd l.prime).2 hm
  have hcop : Nat.Coprime (l.p ^ r) m := hcop1.pow_left r
  obtain ⟨C, E, hC, hdeg, hCd, hEd⟩ : ∃ C E, Ord X (fun _ _ _ x => Hom.app (End.h β) _ x = 0 ∧ (l.p ^ r) • x = 0) C ∧
      X.L.endDegree (End.h β).1 = C * E ∧ C ∣ (l.p ^ r) ^ (2 * D.g) ∧ E ∣ m ^ (2 * D.g) := by
    by_cases hp : (l.p : Ω) = 0
    · have hmΩ : (m : Ω) ≠ 0 := by
        intro h0
        obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hcop1
        have := congrArg (Int.cast : ℤ → Ω) hab
        push_cast at this
        rw [hp, h0] at this
        simp at this
      obtain ⟨A, B, hA, hB, e, dA, dB⟩ := field_split β γ m (l.p ^ r) hm0 hpr0 hcop.symm hmΩ
        (by rw [mul_comm m]; exact h1) (by rw [mul_comm m]; exact h2)
      exact ⟨B, A, hB, by rw [e, mul_comm], dB, dA⟩
    · obtain ⟨A, B, hA, hB, e, dA, dB⟩ := field_split β γ (l.p ^ r) m hpr0 hm0 hcop
        (by push_cast; exact pow_ne_zero _ hp) h1 h2
      exact ⟨A, B, hA, e, dA, dB⟩
  have hdC : d = C := ord_unique X (ord_congr X (fun T _ _ x => (tor_iff l X ι j r hjr x).symm) hd) hC
  let ιZ : D.Z →+* End X := ι.comp (Subring.center D.O).subtype
  have hD := degCen_holds D.Z Ω D.g X ιZ (l.b₀ ^ j)
  have hιZ : ιZ (l.b₀ ^ j) = β := by simp [ιZ, β]
  rw [hιZ, map_pow, Int.natAbs_pow] at hD
  obtain ⟨f, hf⟩ := exists_residueCard_eq_prime_pow₃ l
  rw [← pow_mul] at hCd
  obtain ⟨t, -, rfl⟩ := (Nat.dvd_prime_pow l.prime).1 hCd
  have hEp : ¬ l.p ∣ E := fun h => hm (l.prime.dvd_of_dvd_pow (h.trans hEd))
  have hE0 : E ≠ 0 := fun h => hEp (h ▸ dvd_zero _)
  have hC0 : l.p ^ t ≠ 0 := pow_ne_zero _ l.prime.ne_zero
  have v1 : padicValNat l.p (X.L.endDegree (End.h β).1) = t := by
    rw [hdeg, padicValNat.mul hC0 hE0, padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hEp, add_zero]
  have hn0 : (Algebra.norm ℤ l.b₀).natAbs ≠ 0 := fun h0 =>
    (Algebra.norm_ne_zero_iff.2 (b₀_ne l)) (Int.natAbs_eq_zero.1 h0)
  have hdeg0 : X.L.endDegree (End.h β).1 ≠ 0 := by rw [hdeg]; exact mul_ne_zero hC0 hE0
  have v2 := congrArg (padicValNat l.p) hD
  rw [padicValNat.pow, padicValNat.pow, padicValNat.pow, norm_b₀ l, hf,
    padicValNat.prime_pow, v1] at v2
  have hrk : D.N ^ 2 * Module.finrank ℤ D.Z = 2 * D.g := D.rkZ
  have hrk0 : 0 < Module.finrank ℤ D.Z := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, mul_zero] at hrk
    have := D.g_pos
    omega
  have ht : t = j * D.N ^ 2 * f := by
    apply Nat.eq_of_mul_eq_mul_left hrk0
    rw [v2, ← hrk]; ring
  rw [hdC, ht, hf, ← pow_mul]
  congr 1
  ring
end FiniteSubgroupOrder

open FiniteSubgroupOrder in
theorem ordTor_holds : OrdTor := by
  intro k _ _ D w l j R _ _ _ X ι
  obtain ⟨c, r, m, hjr, hm, hm0, hO, hO'⟩ := exists_quasi l j
  have hc1 : Hom.comp (End.h (ι (c : D.O))) (End.h (ι ((l.b₀ : D.O) ^ j))) = (l.p ^ r * m) • Hom.id X := by
    show ι _ * ι _ = _
    rw [← map_mul, hO, map_natCast, ← nsmul_one]; rfl
  have hcop : Nat.Coprime (l.p ^ r) m := ((Nat.Prime.coprime_iff_not_dvd l.prime).2 hm).pow_left r
  obtain ⟨D₀, A, B, -, hA, -, -⟩ := ord_split (KerRep_of isogOf_holds) (End.h (ι ((l.b₀ : D.O) ^ j)))
    (End.h (ι (c : D.O))) (l.p ^ r) m (pow_pos l.prime.pos r) hm0 hcop hc1
  have hT : Ord X (fun _ _ _ x => l.Tor ι j x) A := ord_congr X (fun T _ _ x => tor_iff l X ι j r hjr x) hA
  let κ := AlgebraicClosure (IsLocalRing.ResidueField R)
  let σ : R →+* κ := (algebraMap _ κ).comp (IsLocalRing.residue R)
  obtain ⟨X', gA, hb⟩ := bcEx_holds R κ σ D.g X
  obtain ⟨e, he⟩ := Obj.exists_endRingHom_baseChange bcHom_holds hb
  have hK : Ord X (KernelPrimaryTorsion l ι (End.h (ι ((l.b₀ : D.O) ^ j))) j) A :=
    ord_congr X (fun T _ _ x => ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩) hT
  have hK' := order_kernelPrimaryTorsion_baseChange bcPt_holds k D w l R κ σ X X X' X' gA gA ι (e.comp ι) (End.h (ι ((l.b₀ : D.O) ^ j)))
    (End.h ((e.comp ι) ((l.b₀ : D.O) ^ j))) j A hb hb (fun b => he (ι b)) (he _) hK
  have hT' : Ord X' (fun _ _ _ x => l.Tor (e.comp ι) j x) A :=
    ord_congr X' (fun T _ _ x => ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩) hK'
  have hq := ord_field l X' (e.comp ι) j A hT'
  rw [← hq]
  exact hT
end UnitaryShimuraModels
end
end
section
noncomputable section
namespace UnitaryShimuraModels

theorem ordCalc_holds : OrdCalc := ordCalc_of_ordTor isogOf_holds bcPt_holds ordTor_holds
end UnitaryShimuraModels
end
end
