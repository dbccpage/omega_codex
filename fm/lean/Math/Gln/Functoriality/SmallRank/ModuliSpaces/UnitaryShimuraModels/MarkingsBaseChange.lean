import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyCriterion
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LevelStructure
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.HasseInvariant
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.BaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.IffIsoOverField
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
import Mathlib
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.NoetherianSpectrum
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
noncomputable section
namespace UnitaryShimuraModels.ShimuraModelAssembly
open AbS Cl Lvc
variable {k k' : Type} [Field k] [Field k'] {σ : k →+* k'} {g g' : ℕ} {X : AbS k g} {X' : AbS k' g} {gA : X'.A ⟶ X.A}
  {Y : AbS k g'} {Y' : AbS k' g'} {gB : Y'.A ⟶ Y.A}

theorem epi_g (hb : IsBC σ X X' gA) : Epi gA := by
  letI : Algebra k k' := σ.toAlgebra
  have hf : (CommRingCat.ofHom σ).hom.FaithfullyFlat :=
    (RingHom.faithfullyFlat_algebraMap_iff (R := k) (S := k')).2 inferInstance
  obtain ⟨h1, h2⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom σ)).2 hf
  haveI : Flat gA := MorphismProperty.of_isPullback hb.pb.flip h1
  haveI : Surjective gA := MorphismProperty.of_isPullback hb.pb.flip h2
  exact Flat.epi_of_flat_of_surjective _

theorem specMap_algebraMap_comm (σ : k →+* k') : spm σ ≫ spm (algebraMap k k) = spm (algebraMap k' k') ≫ spm σ := by
  simp [spm, Algebra.algebraMap_self]

def pe (hb : IsBC σ X X' gA) {T : SmallScheme₄} (t' : T ⟶ Sp k') : X'.Pt t' ≃+ X.Pt (t' ≫ spm σ) :=
  AddEquiv.ofBijective (push hb t')
    ⟨fun x y h => Subtype.ext (hb.pb.hom_ext (congrArg Subtype.val h) (by rw [x.2, y.2])), push_surj hb t'⟩

def bcQ (hb : IsBC σ X X' gA) : X.P k →+ X'.P k' :=
  (pe hb _).symm.toAddMonoidHom.comp (Pt.res X (spm σ) (specMap_algebraMap_comm σ))

theorem pointBaseChange_comp₂ (hb : IsBC σ X X' gA) (x : X.P k) : (bcQ hb x).1 ≫ gA = spm σ ≫ x.1 := by
  have := (pe hb (spm (algebraMap k' k'))).apply_symm_apply (Pt.res X (spm σ) (specMap_algebraMap_comm σ) x)
  exact congrArg Subtype.val this

theorem pointBaseChange_eq_of_comp (hb : IsBC σ X X' gA) {x : X.P k} {x' : X'.P k'} (h : x'.1 ≫ gA = spm σ ≫ x.1) : bcQ hb x = x' :=
  Subtype.ext (hb.pb.hom_ext ((pointBaseChange_comp₂ hb x).trans h.symm) (by rw [(bcQ hb x).2, x'.2]))

theorem pointBaseChange_injective (hb : IsBC σ X X' gA) : Function.Injective (bcQ hb) := fun x y h => by
  haveI : Epi (spm σ) := LevelStructurePoints.epi_spm_of_field σ
  refine Subtype.ext ((cancel_epi (spm σ)).1 ?_)
  rw [← pointBaseChange_comp₂ hb x, ← pointBaseChange_comp₂ hb y, h]

theorem app_pointBaseChange (hX : IsBC σ X X' gA) (hY : IsBC σ Y Y' gB) (u : Hom X Y) (u' : Hom X' Y')
    (h : Hom.m u' ≫ gB = gA ≫ Hom.m u) (x : X.P k) : Hom.app u' _ (bcQ hX x) = bcQ hY (Hom.app u _ x) := by
  refine (pointBaseChange_eq_of_comp hY ?_).symm
  rw [Hom.app_val, Hom.app_val, Category.assoc, h, ← Category.assoc, pointBaseChange_comp₂, Category.assoc]

theorem exists_torsion_pointBaseChange_eq [CharZero k] [IsAlgClosed k] [IsAlgClosed k'] (hb : IsBC σ X X' gA) (n : ℕ) (hn : 0 < n)
    (x' : X'.P k') (hx : n • x' = 0) : ∃ x : X.P k, n • x = 0 ∧ bcQ hb x = x' := by
  haveI : CharZero k' := charZero_of_injective_ringHom σ.injective
  have c1 := LevelStructurePoints.card_tors X (algebraMap k k) n hn.ne'
  have c2 := LevelStructurePoints.card_tors X' (algebraMap k' k') n hn.ne'
  let F : {x : X.P k // n • x = 0} → {x : X'.P k' // n • x = 0} :=
    fun x => ⟨bcQ hb x.1, by rw [← map_nsmul, x.2, map_zero]⟩
  have hF : Function.Injective F := fun x y h =>
    Subtype.ext (pointBaseChange_injective hb (congrArg Subtype.val h))
  have hfin : Finite {x : X'.P k' // n • x = 0} := Nat.finite_of_card_ne_zero (by
    rw [c2]; exact pow_ne_zero _ hn.ne')
  have hb' : Function.Bijective F := (Nat.bijective_iff_injective_and_card F).2 ⟨hF, by
    change Nat.card {x : X.P k // n • x = 0} = Nat.card {x : X'.P k' // n • x = 0}; rw [c1, c2]⟩
  obtain ⟨⟨x, h1⟩, h2⟩ := hb'.2 ⟨x', hx⟩
  exact ⟨x, h1, congrArg Subtype.val h2⟩
end UnitaryShimuraModels.ShimuraModelAssembly
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
noncomputable section
namespace UnitaryShimuraModels.ShimuraModelAssembly
open AbS Cl Lvc Polarisation
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
section
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {σ : Ω →+* Ω'} {g g' : ℕ}
  {X : AbS Ω g} {X' : AbS Ω' g} {gA : X'.A ⟶ X.A} {Y : AbS Ω g'} {Y' : AbS Ω' g'} {gB : Y'.A ⟶ Y.A}

theorem lIso_iff_cl_eq {Z : AbS Ω g} {M N : Z.A.Modules} (hM : Inv M) (hN : Inv N) : LocallyIsomorphicOnBase Z M N ↔ cl M hM = cl N hN :=
  (locIsoOnBase_iff_nonempty_iso_of_field _ _ _).trans cl_eq.symm

theorem hom_ext_baseChange (hY : IsBC σ Y Y' gB) {u v : Hom X' Y'} (h : Hom.m u ≫ gB = Hom.m v ≫ gB) : u = v :=
  Hom.ext' (hY.pb.hom_ext h ((Hom.over u).trans (Hom.over v).symm))

theorem isIso_baseChange (hX : IsBC σ X X' gA) (hY : IsBC σ Y Y' gB) (u : Hom X Y) (u' : Hom X' Y')
    (h : Hom.m u' ≫ gB = gA ≫ Hom.m u) (hu : IsIso (Hom.m u)) : IsIso (Hom.m u') := by
  have hw : (gB ≫ inv (Hom.m u)) ≫ X.f = Y'.f ≫ spm σ := by
    rw [Category.assoc, (IsIso.inv_comp_eq _).2 (Hom.over u).symm, hY.pb.w]
  let v : Y'.A ⟶ X'.A := hX.pb.lift (gB ≫ inv (Hom.m u)) Y'.f hw
  have v1 : v ≫ gA = gB ≫ inv (Hom.m u) := hX.pb.lift_fst _ _ _
  have v2 : v ≫ X'.f = Y'.f := hX.pb.lift_snd _ _ _
  refine ⟨v, hX.pb.hom_ext ?_ ?_, hY.pb.hom_ext ?_ ?_⟩
  · rw [Category.assoc, v1, ← Category.assoc, h, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
      Category.id_comp]
  · rw [Category.assoc, v2, Hom.over, Category.id_comp]
  · rw [Category.assoc, h, ← Category.assoc, v1, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      Category.id_comp]
  · rw [Category.assoc, Hom.over, v2, Category.id_comp]

theorem oLinear_baseChange {O : Type} [Ring O] (hY : IsBC σ Y Y' gB) {i : O →+* End X} {j : O →+* End Y}
    {i' : O →+* End X'} {j' : O →+* End Y'} (hi : ∀ b, Hom.m (End.h (i' b)) ≫ gA = gA ≫ Hom.m (End.h (i b)))
    (hj : ∀ b, Hom.m (End.h (j' b)) ≫ gB = gB ≫ Hom.m (End.h (j b))) {u : Hom X Y} {u' : Hom X' Y'}
    (h : Hom.m u' ≫ gB = gA ≫ Hom.m u) (hu : IsOrderLinearHom i j u) : IsOrderLinearHom i' j' u' := fun b => by
  apply hom_ext_baseChange hY
  have e := congrArg Hom.m (hu b)
  simp only [Hom.comp_m] at e ⊢
  rw [Category.assoc, h, ← Category.assoc, hi, Category.assoc, e, Category.assoc, hj, ← Category.assoc,
    ← Category.assoc (Hom.m u'), h]

theorem exists_mark_baseChange [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed Ω'] {X : AbS Ω D.g} {X' : AbS Ω' D.g} {gA : X'.A ⟶ X.A}
    (hb : IsBC σ X X' gA) {ι : D.O →+* End X} {ι' : D.O →+* End X'}
    (hi : ∀ b, Hom.m (End.h (ι' b)) ≫ gA = gA ≫ Hom.m (End.h (ι b))) {L : X.A.Modules} {L' : X'.A.Modules}
    (hL : LocallyIsomorphicOnBase X' (pb gA L) L') {t : ℕ} (μ : Mark D X ι L t) :
    ∃ μ' : Mark D X' ι' L' t, ∀ y, (μ'.η y).1 ≫ gA = spm σ ≫ (μ.η y).1 := by
  obtain ⟨e⟩ := (locIsoOnBase_iff_nonempty_iso_of_field X'.f _ _).1 hL
  obtain ⟨ζ, hζ, hw⟩ := μ.weil
  have ht : ∀ (m : ℕ) (y : D.V), m • y ∈ D.Λ → m • bcQ hb (μ.η y) = 0 := fun m y h => by
    rw [← map_nsmul, ← map_nsmul, (μ.ker _).2 h, map_zero]
  refine ⟨⟨(bcQ hb).comp μ.η, fun b y => ?_, fun y => ?_, fun x n hn hx => ?_,
    ⟨(Units.map σ.toMonoidHom).comp ζ, ?_, fun m y y' hm h1 h2 => ?_⟩⟩, fun y => pointBaseChange_comp₂ hb _⟩
  · change bcQ hb (μ.η (b • y)) = orderActionOnPoints ι' b (bcQ hb (μ.η y))
    rw [μ.lin]; exact (app_pointBaseChange hb hb (End.h (ι b)) (End.h (ι' b)) (hi b) _).symm
  · change bcQ hb (μ.η y) = 0 ↔ _
    rw [← μ.ker y, map_eq_zero_iff _ (pointBaseChange_injective hb)]
  · obtain ⟨x0, h0, rfl⟩ := exists_torsion_pointBaseChange_eq hb n hn x hx
    obtain ⟨y, rfl⟩ := μ.surj x0 n hn h0
    exact ⟨y, rfl⟩
  · exact (Units.map_injective σ.injective).comp hζ
  · exact W.iso e.symm (W.bc hb (pointBaseChange_comp₂ hb _) (pointBaseChange_comp₂ hb _) (ht m y h1) (hw m y y' hm h1 h2))
end
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed Ω'] [CharZero Ω']
  {s : 𝓞 k →+* Ω} {σ : Ω →+* Ω'}

omit [CharZero Ω'] in
theorem exists_infiniteLevelPoint_baseChange₂ (hOB : ModuliObjectBaseChange) (hs : IsUnit (s D.dis)) (p : InfiniteLevelPoint₂ D s) : ∃ p' : InfiniteLevelPoint₂ D (σ.comp s), InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange σ p p' := by
  obtain ⟨-, h2, h3⟩ := hOB k D Ω Ω' σ
  obtain ⟨u', gA, hu⟩ := h2 1 p.toPObj
  obtain ⟨μ', hμ⟩ := exists_mark_baseChange hu.1 hu.2.1 hu.2.2 p.μ
  have hK := (h3 p.X u'.X gA p.i u'.i hu.1 hu.2.1).1 s hs p.kott
  have hP : Pos u'.X u'.L := fun κ _ _ sk => by
    obtain ⟨e⟩ := (locIsoOnBase_iff_nonempty_iso_of_field u'.X.f _ _).1 hu.2.2
    rw [Scheme.Modules.geomFibreH0Finrank_eq_of_isPullback σ p.X.f u'.X.f gA hu.1.pb p.L u'.L e κ sk]
    exact p.pos κ _
  exact ⟨{ toPObj := u', pos := hP, kott := hK, μ := μ' }, gA, hu, hμ⟩

omit [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed Ω'] [CharZero Ω'] in
theorem marking_eq_pointBaseChange {p : InfiniteLevelPoint₂ D s} {p' : InfiniteLevelPoint₂ D (σ.comp s)} {g : p'.X.A ⟶ p.X.A} (hb : IsBC σ p.X p'.X g)
    (h : ∀ y, (p'.μ.η y).1 ≫ g = spm σ ≫ (p.μ.η y).1) (y : D.V) : p'.μ.η y = bcQ hb (p.μ.η y) :=
  (pointBaseChange_eq_of_comp hb (h y)).symm

theorem rel_fwd (bh : HomBaseChange) {p q : InfiniteLevelPoint₂ D s} {p' q' : InfiniteLevelPoint₂ D (σ.comp s)} {δ : D.G} (hp : InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange σ p p')
    (hq : InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange σ q q') (h : Rel δ p q) : Rel δ p' q' := by
  obtain ⟨gp, hp1, hp2⟩ := hp
  obtain ⟨gq, hq1, hq2⟩ := hq
  obtain ⟨m, c, c', φ, hm, hc, hc', hl, hcl, hη⟩ := h
  obtain ⟨b, hb⟩ := bh Ω Ω' σ D.g D.g p.X p'.X gp q.X q'.X gq hp1.1 hq1.1
  have hw := (hb φ).1
  refine ⟨m, c, c', b φ, hm, hc, hc', oLinear_baseChange hq1.1 hp1.2.1 hq1.2.1 hw hl, ?_, fun y => ?_⟩
  · rw [HeckeRelationCalculus.sameCl_tensorPower_pullback_iff _ q'.inv p'.inv]
    rw [HeckeRelationCalculus.sameCl_tensorPower_pullback_iff _ q.inv p.inv] at hcl
    intro T t x y
    have e : ∀ z : p'.X.Pt t, Obj.pu hq1.1 t _ rfl (Hom.app (b φ) t z) = Hom.app φ _ (Obj.pu hp1.1 t _ rfl z) :=
      fun z => Subtype.ext (by
        change (z.1 ≫ Hom.m (b φ)) ≫ gq = (z.1 ≫ gp) ≫ Hom.m φ
        rw [Category.assoc, hw, Category.assoc])
    rw [Obj.pairing_baseChange hq1.1 q.inv q'.inv hq1.2.2 rfl, Obj.pairing_baseChange hp1.1 p.inv p'.inv hp1.2.2 rfl, e, e]
    exact hcl _ _ _ _
  · rw [marking_eq_pointBaseChange hp1.1 hp2, marking_eq_pointBaseChange hq1.1 hq2, app_pointBaseChange hp1.1 hq1.1 φ (b φ) hw, hη]
end UnitaryShimuraModels.ShimuraModelAssembly
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels.ShimuraModelAssembly
open Polynomial
variable {O : Type} [Ring O] [IsDomain O] [Module.Finite ℤ O] [CharZero O]

omit [CharZero O] in
theorem exists_left_inv (x : O) (hx : x ≠ 0) : ∃ (y : O) (ν : ℤ), ν ≠ 0 ∧ y * x = ν := by
  have hint : IsIntegral ℤ x := IsIntegral.of_finite ℤ x
  obtain ⟨p₀, hm, h0⟩ := hint
  let A : Set ℕ := {n | ∃ p : ℤ[X], p ≠ 0 ∧ aeval x p = 0 ∧ p.natDegree = n}
  have hA : A.Nonempty := ⟨_, p₀, hm.ne_zero, by simpa [aeval_def] using h0, rfl⟩
  obtain ⟨p, hp, hpx, hd⟩ := Nat.sInf_mem hA
  have hmin : ∀ q : ℤ[X], q ≠ 0 → aeval x q = 0 → p.natDegree ≤ q.natDegree := fun q h1 h2 => by
    rw [hd]; exact Nat.sInf_le ⟨q, h1, h2, rfl⟩
  have e : aeval x p.divX * x + ((p.coeff 0 : ℤ) : O) = 0 := by
    have := congrArg (aeval x) (divX_mul_X_add p)
    rw [hpx, map_add, map_mul, aeval_X, aeval_C] at this
    simpa using this
  by_cases hc : p.coeff 0 = 0
  · exfalso
    rw [hc, Int.cast_zero, add_zero] at e
    have h1 : aeval x p.divX = 0 := (mul_eq_zero.1 e).resolve_right hx
    have h2 : p.divX ≠ 0 := fun h => hp (by
      have := divX_mul_X_add p
      rw [h, hc] at this
      simpa using this.symm)
    have h3 := hmin _ h2 h1
    have h4 : p.natDegree ≠ 0 := fun h => h2 (by
      rw [divX_eq_zero_iff]; rw [eq_C_of_natDegree_eq_zero h, coeff_C_zero, hc])
    rw [natDegree_divX_eq_natDegree_tsub_one] at h3
    omega
  · refine ⟨-aeval x p.divX, p.coeff 0, hc, ?_⟩
    rw [neg_mul]; exact neg_eq_of_add_eq_zero_right e

variable {Ω W : Type} [Field Ω] [AddCommGroup W] [Module Ω W] [Nontrivial W]

theorem indep_L {I : Type} [DecidableEq I] (t : Subring.center O →+* Ω) (ρ : O →+* Module.End Ω W)
    (hρ : ∀ (z : Subring.center O) (v : W), ρ z v = t z • v) (n : ℕ) :
    ∀ (S : Finset I), S.card = n → ∀ e : I → Ω,
      (∀ a : I → Subring.center O, ∑ l ∈ S, t (a l) * e l = 0 → ∀ l ∈ S, a l = 0) →
      ∀ x : I → O, ∑ l ∈ S, e l • ρ (x l) = 0 → ∀ l ∈ S, x l = 0 := by
  induction n with
  | zero => intro S hS e _ x _ l hl; simp [Finset.card_eq_zero.1 hS] at hl
  | succ n ih =>
    intro S hS e he x hx
    by_contra hne
    push Not at hne
    obtain ⟨l₀, hl₀, hx₀⟩ := hne
    obtain ⟨y, ν, hν, hy⟩ := exists_left_inv (x l₀) hx₀
    let x' : I → O := fun l => y * x l
    have R' : ∑ l ∈ S, e l • ρ (x' l) = 0 := by
      have := congrArg (fun q => ρ y * q) hx
      simpa [Finset.mul_sum, mul_smul_comm, x', map_mul] using this
    have he' : ∀ a : I → Subring.center O, ∑ l ∈ S.erase l₀, t (a l) * e l = 0 → ∀ l ∈ S.erase l₀, a l = 0 := by
      intro a ha l hl
      have h1 := he (Function.update a l₀ 0) (by
        rw [← Finset.add_sum_erase S _ hl₀, Function.update_self, map_zero, zero_mul, zero_add, ← ha]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]) l (Finset.mem_of_mem_erase hl)
      rwa [Function.update_of_ne (Finset.ne_of_mem_erase hl)] at h1
    have hcomm : ∀ (b : O), ∀ l ∈ S.erase l₀, b * x' l = x' l * b := by
      intro b l hl
      have h2 : ∑ l ∈ S.erase l₀, e l • ρ (b * x' l - x' l * b) = 0 := by
        have h3 : ρ b * (∑ l ∈ S, e l • ρ (x' l)) - (∑ l ∈ S, e l • ρ (x' l)) * ρ b = 0 := by
          rw [R']; simp
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib] at h3
        rw [← Finset.add_sum_erase S _ hl₀] at h3
        have h4 : x' l₀ = (ν : O) := hy
        have h5 : ρ b * e l₀ • ρ (x' l₀) - e l₀ • ρ (x' l₀) * ρ b = 0 := by
          rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← map_mul, ← map_mul, h4,
            (Int.cast_commute ν b).eq, sub_self, smul_zero]
        rw [h5, zero_add] at h3
        rw [← h3]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sub, map_mul ρ b, map_mul ρ (x' j), smul_sub, mul_smul_comm, smul_mul_assoc]
      have h6 := ih (S.erase l₀) (by rw [Finset.card_erase_of_mem hl₀, hS]; rfl) e he' _ h2 l hl
      exact sub_eq_zero.1 h6
    have descentField1 : ∀ l ∈ S, x' l ∈ Subring.center O := fun l hl => by
      rw [Subring.mem_center_iff]
      intro b
      by_cases h : l = l₀
      · subst h
        have h4 : x' l = (ν : O) := hy
        rw [h4]; exact (Int.cast_commute ν b).eq.symm
      · exact hcomm b l (Finset.mem_erase.2 ⟨h, hl⟩)
    classical
    let z : I → Subring.center O := fun l => if h : l ∈ S then ⟨x' l, descentField1 l h⟩ else 0
    have hz : ∀ l ∈ S, (z l : O) = x' l := fun l hl => by simp [z, hl]
    obtain ⟨v, hv⟩ := exists_ne (0 : W)
    have R3 : (∑ l ∈ S, t (z l) * e l) • v = 0 := by
      have := LinearMap.congr_fun R' v
      rw [LinearMap.zero_apply, LinearMap.sum_apply] at this
      rw [Finset.sum_smul, ← this]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [← hz l hl, LinearMap.smul_apply, hρ, smul_smul, mul_comm]
    have h7 := he z ((smul_eq_zero.1 R3).resolve_right hv) l₀ hl₀
    have h8 := hz l₀ hl₀
    rw [h7] at h8
    have h9 : (ν : O) = 0 := by rw [← (show x' l₀ = (ν : O) from hy), ← h8]; rfl
    exact hν (by exact_mod_cast h9)
end UnitaryShimuraModels.ShimuraModelAssembly
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels.ShimuraModelAssembly
variable {O : Type} [Ring O] [IsDomain O] [Module.Finite ℤ O] [CharZero O]
variable {Ω W : Type} [Field Ω] [AddCommGroup W] [Module Ω W] [Nontrivial W]

theorem indep_omega {J : Type} [Fintype J] (t : Subring.center O →+* Ω) (ht : Function.Injective t)
    (ρ : O →+* Module.End Ω W) (hρ : ∀ (z : Subring.center O) (v : W), ρ z v = t z • v) (b : J → O)
    (hZ : ∀ z : J → Subring.center O, ∑ j, (z j : O) * b j = 0 → ∀ j, z j = 0) (c : J → Ω)
    (hc : ∑ j, c j • ρ (b j) = 0) : ∀ j, c j = 0 := by
  classical
  letI : Algebra (Subring.center O) Ω := t.toAlgebra
  haveI : FaithfulSMul (Subring.center O) Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 ht
  let Z := Subring.center O
  let F := FractionRing Z
  letI : Algebra F Ω := FractionRing.liftAlgebra Z Ω
  have hal : ∀ z : Z, algebraMap F Ω (algebraMap Z F z) = t z := fun z =>
    (IsScalarTower.algebraMap_apply Z F Ω z).symm
  let E := Module.Basis.ofVectorSpace F Ω
  let S : Finset _ := Finset.univ.biUnion fun j => (E.repr (c j)).support
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors Z)
    ((Finset.univ : Finset J) ×ˢ S) (fun p => E.repr (c p.1) p.2)
  have hq : ∀ j l, ∃ q : Z, l ∈ S → algebraMap Z F q = (d : Z) • E.repr (c j) l := fun j l => by
    by_cases hl : l ∈ S
    · obtain ⟨q, hq⟩ := hd (j, l) (Finset.mem_product.2 ⟨Finset.mem_univ _, hl⟩)
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose q hq using hq
  have hsub : ∀ j, (E.repr (c j)).support ⊆ S := fun j =>
    Finset.subset_biUnion_of_mem (fun j => (E.repr (c j)).support) (Finset.mem_univ j)
  have key : ∀ j, t d * c j = ∑ l ∈ S, t (q j l) * E l := fun j => by
    have h1 : c j = ∑ l ∈ S, E.repr (c j) l • E l := by
      conv_lhs => rw [← E.linearCombination_repr (c j), Finsupp.linearCombination_apply]
      exact Finsupp.sum_of_support_subset _ (hsub j) _ (by simp)
    conv_lhs => rw [h1]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← hal (q j l), hq j l hl, ← hal d, Algebra.smul_def, ← mul_assoc, Algebra.smul_def (↑d : Z), map_mul]
  have hm : ∀ (z : Z) (x : O), ρ ((z : O) * x) = t z • ρ x := fun z x => by
    ext v
    rw [map_mul, Module.End.mul_apply, hρ]; rfl
  have hL := indep_L t ρ hρ S.card S rfl (fun l => E l) (fun a ha l hl => by
    have h1 := linearIndependent_iff'.1 E.linearIndependent S (fun l => algebraMap Z F (a l)) (by
      rw [← ha]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def, hal]) l hl
    exact IsFractionRing.injective Z F (by rw [h1, map_zero]))
    (fun l => ∑ j, (q j l : O) * b j) (by
      have h0 : t d • ∑ j, c j • ρ (b j) = 0 := by rw [hc, smul_zero]
      rw [Finset.smul_sum] at h0
      rw [← h0]
      simp only [map_sum, hm, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, key, Finset.sum_smul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_smul, mul_comm])
  have hq0 : ∀ l ∈ S, ∀ j, q j l = 0 := fun l hl => hZ (fun j => q j l) (hL l hl)
  intro j
  have hr : E.repr (c j) = 0 := by
    ext l
    by_cases hl : l ∈ S
    · have h1 := hq j l hl
      rw [hq0 l hl j, map_zero, Algebra.smul_def] at h1
      have hd0 : algebraMap Z F (d : Z) ≠ 0 := fun h =>
        nonZeroDivisors.ne_zero d.2 (IsFractionRing.injective Z F (by rw [h, map_zero]))
      exact (mul_eq_zero.1 h1.symm).resolve_left hd0
    · by_contra h
      exact hl (hsub j (Finsupp.mem_support_iff.2 h))
  simpa using hr

theorem scalar_of_comm [FiniteDimensional Ω W] [IsAlgClosed Ω] (f : Module.End Ω W)
    (h : ∀ B : Module.End Ω W, f * B = B * f) : ∃ μ : Ω, ∀ v, f v = μ • v := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual Ω W, φ v = 1 := by
    have : ∃ φ : Module.Dual Ω W, φ v ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hv0 ((Module.forall_dual_apply_eq_zero_iff Ω v).1 hh)
    obtain ⟨φ, h1⟩ := this
    exact ⟨(φ v)⁻¹ • φ, by simp [h1]⟩
  refine ⟨μ, fun w => ?_⟩
  have h1 := LinearMap.congr_fun (h (LinearMap.smulRight φ w)) v
  simpa [Module.End.mul_apply, hφ, hv.apply_eq_smul] using h1

theorem scalar_of_indep {J : Type} [Fintype J] [FiniteDimensional Ω W] [IsAlgClosed Ω] (B : J → Module.End Ω W)
    (hB : ∀ c : J → Ω, ∑ j, c j • B j = 0 → ∀ j, c j = 0) (hc : Fintype.card J = Module.finrank Ω W ^ 2)
    (f : Module.End Ω W) (hf : ∀ j, f * B j = B j * f) : ∃ μ : Ω, ∀ v, f v = μ • v := by
  have li : LinearIndependent Ω B := Fintype.linearIndependent_iff.2 fun c h j => hB c h j
  have hs := li.span_eq_top_of_card_eq_finrank' (by
    rw [hc, Module.finrank_linearMap, sq])
  refine scalar_of_comm f fun A => ?_
  have hA : A ∈ Submodule.span Ω (Set.range B) := by rw [hs]; trivial
  induction hA using Submodule.span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hf j
  | zero => simp
  | add x y _ _ h1 h2 => rw [mul_add, add_mul, h1, h2]
  | smul a x _ h1 => rw [mul_smul_comm, smul_mul_assoc, h1]
end UnitaryShimuraModels.ShimuraModelAssembly
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels.ShimuraModelAssembly
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {s : 𝓞 k →+* Ω} {σ : Ω →+* Ω'}

theorem markedPoint_baseChange {i : Lev D} {p : InfiniteLevelPoint₂ D s} {p' : InfiniteLevelPoint₂ D (σ.comp s)} {u : NaiveModuliObject₂ i Ω} {u' : NaiveModuliObject₂ i Ω'} {gp : p'.X.A ⟶ p.X.A}
    {g : u'.X.A ⟶ u.X.A} (hu : IsBC σ u.X u'.X g) (hp : ∀ y, (p'.μ.η y).1 ≫ gp = spm σ ≫ (p.μ.η y).1)
    {θ : Hom p.X u.X} {θ' : Hom p'.X u'.X} (hw : Hom.m θ' ≫ g = gp ≫ Hom.m θ) (z : D.V) (P : u.X.Pt (𝟙 _))
    (P' : u'.X.Pt (𝟙 _)) (hP : P'.1 ≫ g = spm σ ≫ P.1)
    (h : (p.μ.η z).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ P.1) :
    (p'.μ.η z).1 ≫ Hom.m θ' = spm (algebraMap Ω' Ω') ≫ P'.1 := by
  refine hu.pb.hom_ext ?_ ?_
  · rw [Category.assoc, hw, ← Category.assoc, hp z, Category.assoc, h, Category.assoc, hP, ← Category.assoc,
      ← Category.assoc, specMap_algebraMap_comm]
  · rw [Category.assoc, Hom.over, (p'.μ.η z).2, Category.assoc, P'.2, Category.comp_id]

theorem levelImage_baseChange₂ (bh : HomBaseChange) {i : Lev D} {p : InfiniteLevelPoint₂ D s} {p' : InfiniteLevelPoint₂ D (σ.comp s)} {u : NaiveModuliObject₂ i Ω} {u' : NaiveModuliObject₂ i Ω'}
    {g : u'.X.A ⟶ u.X.A} (hp : InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange σ p p') (hu : u.IsNaiveObjectBaseChange₂ σ u' g) (h : IsImageAtLevel₂ i p u) : IsImageAtLevel₂ i p' u' := by
  obtain ⟨gp, hp1, hp2⟩ := hp
  obtain ⟨hu1, hu2, ⟨eL⟩, hu4, hu5⟩ := hu
  obtain ⟨θ, hiso, hl, hL, h4, h5⟩ := h
  obtain ⟨b, hb⟩ := bh Ω Ω' σ D.g D.g p.X p'.X gp u.X u'.X g hp1.1 hu1
  have hw := (hb θ).1
  have hU : Inv (A := u.X.A) u.u.pol := u.u.pol_isInvertible
  have hU' : Inv (A := u'.X.A) u'.u.pol := u'.u.pol_isInvertible
  refine ⟨b θ, isIso_baseChange hp1.1 hu1 θ _ hw hiso, oLinear_baseChange hu1 hp1.2.1 hu2 hw hl, ?_,
    fun j => markedPoint_baseChange hu1 hp2 hw _ (u.u.P j) (u'.u.P j) (hu4 j) (h4 j),
    fun r => markedPoint_baseChange hu1 hp2 hw _ (u.Q r) (u'.Q r) (hu5 r) (h5 r)⟩
  have c1 := (lIso_iff_cl_eq (invertible_pullback _ hU) (invertible_tensorPower p.inv _)).1 hL
  have c2 := (lIso_iff_cl_eq (invertible_pullback gp p.inv) p'.inv).1 hp1.2.2
  have c3 : cl _ (invertible_pullback g hU) = cl _ hU' := cl_eq.2 ⟨eL⟩
  rw [lIso_iff_cl_eq (invertible_pullback _ hU') (invertible_tensorPower p'.inv _), cl_pullback₂ _ hU', ← c3, cl_pullback₂ g hU, picPullback_comp, hw, ← picPullback_comp,
    ← cl_pullback₂ (Hom.m θ) hU (invertible_pullback _ hU), c1, cl_tensorPower p.inv, map_nsmul, cl_tensorPower p'.inv, ← c2, cl_pullback₂ gp p.inv]

theorem isDifferential_comp₅ {g : ℕ} {X Y Z : AbS Ω g} {d : X.Lie} {d' : Y.Lie} {d'' : Z.Lie} {φ : Hom X Y} {ψ : Hom Y Z}
    {F : d.V →ₗ[Ω] d'.V} {E : d'.V →ₗ[Ω] d''.V} (h1 : Lie.IsDifferentialOf d' d'' ψ E) (h2 : Lie.IsDifferentialOf d d' φ F) :
    Lie.IsDifferentialOf d d'' (Hom.comp ψ φ) (E ∘ₗ F) := fun T _ _ I h a v => by
  rw [Hom.comp_app, h2, h1]; rfl

theorem N_pos (D : Dat k) : 0 < D.N := by
  rcases Nat.eq_zero_or_pos D.N with h | h
  · have := D.rkZ; have := D.g_pos; simp_all
  · exact h

theorem lie_vec (hD : ExistsUniqueLieDifferential) (p : InfiniteLevelPoint₂ D s) (d : p.X.Lie) (Da : Module.End Ω d.V)
    (hDa : Lie.IsDifferentialOf d d (End.h (p.i D.a)) Da) : ∃ v : d.V, v ≠ 0 ∧ Da v = s (D.τ D.a) • v := by
  obtain ⟨d₀, Dv, hv, -, hr⟩ := p.kott
  have h0 : LinearMap.ker (Dv D.a - s (D.τ D.a) • (1 : Module.End Ω d₀.V)) ≠ ⊥ := fun h => by
    have h1 := hr ⟨⊥, Ideal.isPrime_bot⟩
    rw [h, Module.rankAtStalk_eq_zero_of_subsingleton] at h1
    exact (N_pos D).ne h1
  obtain ⟨v₀, hv₀, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨D0, e0, -⟩ := hD Ω _ _ p.X p.X d₀ d (Hom.id p.X)
  obtain ⟨D1, e1, -⟩ := hD Ω _ _ p.X p.X d d₀ (Hom.id p.X)
  have i0 : Lie.IsDifferentialOf d₀ d₀ (Hom.id p.X) LinearMap.id := Adm.isD_id d₀
  have c1 : D1 ∘ₗ D0 = LinearMap.id := (hD Ω _ _ p.X p.X d₀ d₀ (Hom.id p.X)).unique
    (by simpa using isDifferential_comp₅ e1 e0) i0
  have c2 : Da ∘ₗ D0 = D0 ∘ₗ Dv D.a := (hD Ω _ _ p.X p.X d₀ d (End.h (p.i D.a))).unique
    (by simpa using isDifferential_comp₅ hDa e0) (by simpa using isDifferential_comp₅ e0 (hv D.a))
  refine ⟨D0 v₀, fun h => hne ?_, ?_⟩
  · have := LinearMap.congr_fun c1 v₀
    simpa [h] using this.symm
  · have h2 := LinearMap.congr_fun c2 v₀
    have h3 : Dv D.a v₀ = s (D.τ D.a) • v₀ := by
      have := LinearMap.mem_ker.1 hv₀
      simpa [sub_eq_zero] using this
    simp only [LinearMap.comp_apply] at h2
    rw [h2, h3, map_smul]
end UnitaryShimuraModels.ShimuraModelAssembly
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels.ShimuraModelAssembly
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed Ω'] [CharZero Ω']
  {s : 𝓞 k →+* Ω} {σ : Ω →+* Ω'}

theorem hom_det (rig : Rigid) (bh : HomBaseChange) {p : InfiniteLevelPoint₂ D s} {p' : InfiniteLevelPoint₂ D (σ.comp s)} (hp : InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange σ p p') {δ : D.G} {m : ℕ}
    {φ : Hom p.X p.X} {φ' : Hom p'.X p'.X} {g : p'.X.A ⟶ p.X.A} (hb : p.toPObj.IsPolarisedObjectBaseChange σ p'.toPObj g)
    (hg : ∀ y, (p'.μ.η y).1 ≫ g = spm σ ≫ (p.μ.η y).1)
    (h1 : ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p.μ.η (m • y))
    (h2 : ∀ y, Hom.app φ' _ (p'.μ.η (δ • y)) = p'.μ.η (m • y)) : Hom.m φ' ≫ g = g ≫ Hom.m φ := by
  obtain ⟨b, hbb⟩ := bh Ω Ω' σ D.g D.g p.X p'.X g p.X p'.X g hb.1 hb.1
  have hw := (hbb φ).1
  have : b φ = φ' := HeckeRelationCalculus.ptDet rig _ _ fun x n hn hx => by
    obtain ⟨y, rfl⟩ := p'.μ.surj x n hn hx
    have e : y = δ • (δ⁻¹ • y) := (smul_inv_smul δ y).symm
    rw [e, h2, marking_eq_pointBaseChange hb.1 hg, app_pointBaseChange hb.1 hb.1 φ (b φ) hw, h1, ← marking_eq_pointBaseChange hb.1 hg]
  rw [← this]; exact hw

theorem lieScal_baseChange (rig : Rigid) (hD : ExistsUniqueLieDifferential) (hB : LieAlgebraBaseChange) (bh : HomBaseChange) {p : InfiniteLevelPoint₂ D s} {p' : InfiniteLevelPoint₂ D (σ.comp s)}
    (hp : InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange σ p p') {δ : D.G} {m : ℕ} {φ : Hom p.X p.X} {φ' : Hom p'.X p'.X} {μ : Ω} {μ' : Ω'}
    (h1 : ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p.μ.η (m • y))
    (h2 : ∀ y, Hom.app φ' _ (p'.μ.η (δ • y)) = p'.μ.η (m • y)) (l1 : LieScal p φ μ) (l2 : LieScal p' φ' μ') :
    μ' = σ μ := by
  obtain ⟨g, hb, hg⟩ := id hp
  have hw := hom_det rig bh hp hb hg h1 h2
  obtain ⟨d, Da, Dφ, a1, a2, a3⟩ := l1
  obtain ⟨d', Da', Dφ', b1, b2, b3⟩ := l2
  obtain ⟨v, hv, hav⟩ := lie_vec hD p d Da a1
  letI : Algebra Ω Ω' := σ.toAlgebra
  obtain ⟨e, he⟩ := hB Ω Ω' D.g p.X p'.X g hb.1 d d'
  have c1 := Adm.Dv_eq_conj_baseChange hD p.X p'.X g hb.1 d d' e he (p.i D.a) (p'.i D.a) (hb.2.1 _)
  have c2 := Adm.Dv_eq_conj_baseChange hD p.X p'.X g hb.1 d d' e he φ φ' hw
  rw [← Adm.eq_Dv_of_isD d hD _ _ a1, ← Adm.eq_Dv_of_isD d' hD _ _ b1] at c1
  rw [← Adm.eq_Dv_of_isD d hD _ _ a2, ← Adm.eq_Dv_of_isD d' hD _ _ b2] at c2
  have ts : ∀ (c : Ω) (w : d.V), (1 : Ω') ⊗ₜ[Ω] (c • w) = σ c • ((1 : Ω') ⊗ₜ[Ω] w) := fun c w => by
    have : σ c = c • (1 : Ω') := by rw [Algebra.smul_def, mul_one]; rfl
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, this, TensorProduct.smul_tmul]
  have app : ∀ (E : Module.End Ω d.V) (w : d.V), e.conj (E.baseChange Ω') (e (1 ⊗ₜ w)) = e (1 ⊗ₜ E w) :=
    fun E w => by
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]
  have hv' : e (1 ⊗ₜ v) ≠ 0 := fun h => hv (by
    have h1 : (1 : Ω') ⊗ₜ[Ω] v = 0 := e.map_eq_zero_iff.1 h
    have := Module.FaithfullyFlat.tensorProduct_mk_injective (A := Ω) (B := Ω') d.V
    exact this (by simpa using h1))
  have e1 : Da' (e (1 ⊗ₜ v)) = (σ.comp s) (D.τ D.a) • e (1 ⊗ₜ v) := by
    rw [c1, app, hav, ts, map_smul]; rfl
  have e2 := b3 _ e1
  rw [c2, app, a3 v hav, ts, map_smul] at e2
  exact (smul_left_injective _ hv' e2).symm
end UnitaryShimuraModels.ShimuraModelAssembly
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryShimuraModels
namespace ShimuraModelAssembly
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k}

theorem toKw_injective (w : FinitePlace₂ k) : Function.Injective (integersToCompletion w) :=
  (algebraMap k (Kw w)).injective.comp (RingOfIntegers.coe_injective)

theorem eps_lt : (WithZero.exp (-(1 : ℕ) : ℤ) : WithZero (Multiplicative ℤ)) < 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num

theorem loc_indep (l : Loc D w) : ∃ b : Fin D.N × Fin D.N → D.O, ∀ z : Fin D.N × Fin D.N → D.Z,
    ∑ j, (z j : D.O) * b j = 0 → ∀ j, z j = 0 := by
  classical
  let E : Fin D.N × Fin D.N → Matrix (Fin D.N) (Fin D.N) (Kw w) := fun p => Matrix.single p.1 p.2 1
  have hE : ∀ p, IsIntegralMatrix₅ (E p) := fun p i j => by
    by_cases h : i = p.1 ∧ j = p.2
    · simp [E, h]
    · have : E p i j = 0 := by
        simp only [E, Matrix.single_apply]
        rw [if_neg (by tauto)]
      simp [this]
  choose b hb using fun p => l.ρ_surj 1 (E p) (hE p)
  refine ⟨b, fun z hz => ?_⟩
  let c : Fin D.N × Fin D.N → Kw w := fun p => integersToCompletion w (D.τ (z p))
  let B : Fin D.N × Fin D.N → Matrix (Fin D.N) (Fin D.N) (Kw w) := fun p => (l.ρ (b p)).unop
  have R : ∑ p, c p • B p = 0 := by
    have h1 := congrArg (fun x => (l.ρ x).unop) hz
    simp only [map_sum, map_zero, MulOpposite.unop_zero, Finset.unop_sum, map_mul, MulOpposite.unop_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [l.ρ_cen (z p)]
    ext i j
    simp [B, c, Matrix.scalar_apply, mul_comm]
  have hc0 : ∀ p, c p = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨q, hq⟩ := hne
    obtain ⟨p₀, -, hp₀⟩ := Finset.exists_max_image Finset.univ (fun p => Valued.v (c p)) ⟨q, Finset.mem_univ q⟩
    have hv0 : Valued.v (c p₀) ≠ 0 := fun h => hq (by
      have := hp₀ q (Finset.mem_univ q)
      rw [h] at this
      exact (Valuation.zero_iff _).1 (le_antisymm this zero_le))
    have he := congrFun (congrFun R p₀.1) p₀.2
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at he
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)] at he
    have hent : ∀ p i j, Valued.v (B p i j - E p i j) ≤ WithZero.exp (-(1 : ℕ) : ℤ) := fun p i j => by
      have := hb p i j
      simpa [B] using this
    have h1 : Valued.v (B p₀ p₀.1 p₀.2) = 1 := by
      have h2 : E p₀ p₀.1 p₀.2 = 1 := by simp [E]
      have h3 := hent p₀ p₀.1 p₀.2
      rw [h2] at h3
      have h4 : B p₀ p₀.1 p₀.2 = 1 + (B p₀ p₀.1 p₀.2 - 1) := by ring
      rw [h4]
      exact Valuation.map_one_add_of_lt _ (lt_of_le_of_lt h3 eps_lt)
    have h5 : Valued.v (∑ p ∈ Finset.univ.erase p₀, c p * B p p₀.1 p₀.2) < Valued.v (c p₀) := by
      refine Valuation.map_sum_lt _ hv0 fun p hp => ?_
      have hne : p ≠ p₀ := Finset.ne_of_mem_erase hp
      have h6 : E p p₀.1 p₀.2 = 0 := by
        simp only [E, Matrix.single_apply]
        rw [if_neg]
        rintro ⟨a, b⟩
        exact hne (Prod.ext a b)
      have h7 := hent p p₀.1 p₀.2
      rw [h6, sub_zero] at h7
      rw [map_mul]
      calc Valued.v (c p) * Valued.v (B p p₀.1 p₀.2) ≤ Valued.v (c p₀) * WithZero.exp (-(1 : ℕ) : ℤ) :=
            mul_le_mul' (hp₀ p (Finset.mem_univ p)) h7
        _ < Valued.v (c p₀) * 1 := by
            exact (mul_lt_mul_iff_right₀ (zero_lt_iff.2 hv0)).2 eps_lt
        _ = _ := mul_one _
    have h8 : Valued.v (c p₀ * B p₀ p₀.1 p₀.2) = Valued.v (c p₀) := by rw [map_mul, h1, mul_one]
    rw [eq_neg_of_add_eq_zero_left he, Valuation.map_neg] at h8
    exact absurd h8 h5.ne
  intro j
  apply Subtype.ext
  exact congrArg Subtype.val (D.τ_inj (toKw_injective w (by rw [map_zero, map_zero]; exact hc0 j)))
end ShimuraModelAssembly

open AbS in
theorem lieScalEx_of_lieD (hD : ExistsUniqueLieDifferential) : LieScalEx := by
  intro k _ _ D w l Ω _ _ _ s p φ hs hφ
  haveI : CharZero D.O := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective ℤ D.O)
  obtain ⟨d, Dv, hv, hz, hr⟩ := p.kott
  obtain ⟨Df, hDf, -⟩ := hD Ω _ _ p.X p.X d d φ
  have comm : ∀ b, Df * Dv b = Dv b * Df := fun b =>
    (hD Ω _ _ p.X p.X d d (Hom.comp φ (End.h (p.i b)))).unique (Adm.isD_comp d hDf (hv b))
      (by rw [hφ b]; exact Adm.isD_comp d (hv b) hDf)
  let c := s (D.τ D.a)
  let W : Submodule Ω d.V := LinearMap.ker (Dv D.a - c • (1 : Module.End Ω d.V))
  have hmem : ∀ v, v ∈ W ↔ Dv D.a v = c • v := fun v => by
    simp [W, sub_eq_zero]
  have ca : ∀ b, Dv D.a * Dv b = Dv b * Dv D.a := fun b => by
    rw [← map_mul, ← map_mul, (Subring.mem_center_iff.1 D.a.2 b).symm]
  have st : ∀ b, ∀ v ∈ W, Dv b v ∈ W := fun b v hv' => by
    rw [hmem] at hv' ⊢
    have := LinearMap.congr_fun (ca b) v
    simp only [Module.End.mul_apply] at this
    rw [this, hv', map_smul]
  have sf : ∀ v ∈ W, Df v ∈ W := fun v hv' => by
    rw [hmem] at hv' ⊢
    have := LinearMap.congr_fun (comm D.a) v
    simp only [Module.End.mul_apply] at this
    rw [← this, hv', map_smul]
  let ρ : D.O →+* Module.End Ω W :=
    { toFun := fun b => (Dv b).restrict (st b)
      map_one' := by ext v; simp
      map_mul' := fun a b => by ext v; simp
      map_zero' := by ext v; simp
      map_add' := fun a b => by ext v; simp }
  let f : Module.End Ω W := Df.restrict sf
  let t : D.Z →+* Ω := s.comp D.τ
  have ht : Function.Injective t := hs.comp D.τ_inj
  have hρ : ∀ (z : D.Z) (v : W), ρ z v = t z • v := fun z v => Subtype.ext (hz z v ((hmem _).1 v.2))
  have hfin : Module.finrank Ω W = D.N := by
    rw [← hr ⟨⊥, Ideal.isPrime_bot⟩, Module.rankAtStalk_eq_finrank_of_free]; rfl
  haveI : Nontrivial W := Module.nontrivial_of_finrank_pos (R := Ω) (by rw [hfin]; exact ShimuraModelAssembly.N_pos D)
  obtain ⟨b, hb⟩ := ShimuraModelAssembly.loc_indep l
  obtain ⟨μ, hμ⟩ := ShimuraModelAssembly.scalar_of_indep (fun j => ρ (b j)) (fun c hc j => ShimuraModelAssembly.indep_omega t ht ρ hρ b hb c hc j)
    (by rw [hfin]; simp [sq]) f (fun j => by
      ext v
      exact LinearMap.congr_fun (comm (b j)) v.1)
  exact ⟨μ, d, Dv D.a, Df, hv D.a, hDf, fun v h => congrArg Subtype.val (hμ ⟨v, (hmem v).2 h⟩)⟩
end UnitaryShimuraModels
end
end
