import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.HighDegreeVanishing.FreeActionOnLattices
noncomputable section
open scoped Classical Pointwise Topology
namespace ArtinAllFieldsProofs.NeatLevelResolution.CoefficientLatticeDecomposition
open CategoryTheory Function ArtinAllFields.Ch ArtinAllFields.Ch.Sys ArtinAllFields.Cx ArtinAllFields.EF.Sh
set_option linter.unusedSectionVars false
variable {p N : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] (X : Side p K) {S : Set (Pl K)} {A : Set (Pos K)}
  {U : Subgroup (GA K N)}

def quotRho {G : Type} [Group G] (V : Rep.{0} R G) (J : Ideal R) : Representation R G (V ⧸ (J • ⊤ : Submodule R V)) where
  toFun g := Submodule.mapQ (J • ⊤ : Submodule R V) (J • ⊤) (V.ρ g) (Submodule.smul_top_le_comap_smul_top J (V.ρ g))
  map_one' := by ext v; simp
  map_mul' g h := by ext v; simp

def quotRep {G : Type} [Group G] (V : Rep.{0} R G) (J : Ideal R) : Rep.{0} R G := Rep.of (quotRho V J)

def quotMap {G : Type} [Group G] (V : Rep.{0} R G) (J : Ideal R) : V ⟶ quotRep V J :=
  Rep.ofHom ⟨(J • ⊤ : Submodule R V).mkQ, fun g => by ext v; rfl⟩

theorem quotMap_apply {G : Type} [Group G] (V : Rep.{0} R G) (J : Ideal R) (v : V) :
    (quotMap V J).hom v = Submodule.Quotient.mk (p := (J • ⊤ : Submodule R V)) v := rfl

theorem quotMap_surj {G : Type} [Group G] (V : Rep.{0} R G) (J : Ideal R) : Surjective (quotMap V J).hom :=
  Submodule.mkQ_surjective _

theorem quotMap_eq_zero {G : Type} [Group G] (V : Rep.{0} R G) (J : Ideal R) {v : V} :
    (quotMap V J).hom v = 0 ↔ v ∈ (J • ⊤ : Submodule R V) := Submodule.Quotient.mk_eq_zero _

theorem smul_quot {G : Type} [Group G] (V : Rep.{0} R G) {J : Ideal R} {r : R} (hr : r ∈ J) (w : quotRep V J) : r • w = 0 := by
  obtain ⟨v, rfl⟩ := quotMap_surj V J w
  rw [← map_smul, quotMap_eq_zero]
  exact Submodule.smul_mem_smul hr trivial

theorem isAt_quot (J : Ideal R) {V : Rep.{0} R (GA K N)} (h : IsAt S V) : IsAt S (quotRep V J) := by
  refine ⟨fun w => ?_, fun g => ?_⟩
  · obtain ⟨v, rfl⟩ := quotMap_surj V J w
    exact (h.1 v).mono fun g e => by rw [← Rep.hom_comm_apply, e]
  · ext w
    obtain ⟨v, rfl⟩ := quotMap_surj V J w
    rw [← Rep.hom_comm_apply, ← Rep.hom_comm_apply, h.2]

section
variable {H : Type} [Group H] {𝔅 : Set (GA K N × H × R)}

theorem isMap_hom {V V' : Rep.{0} R H} (φ : V ⟶ V') :
    (X.sys (coef S U (indSub 𝔅 V)) A).IsMap (X.sys (coef S U (indSub 𝔅 V')) A) id id (φ.hom ∘ ·) where
  act _ _ := rfl
  lin _ _ := ⟨fun _ _ _ _ => funext fun _ => map_add φ.hom _ _, fun _ _ _ => funext fun _ => map_smul φ.hom _ _⟩
  eqv _ _ _ _ _ := rfl
  sub := fun _ _ f ⟨a, b, c, C, k, e⟩ => ⟨fun x => (indMap 𝔅 φ ⟨_, a x⟩).2,
    fun u h x => congrArg φ.hom (b u h x), c.mono fun _ h x => congrArg φ.hom (h x), C, k, fun x h => by simp [e x h]⟩
  null _ _ f _ h := mem_vanish.2 fun y m => by
    rw [List.map_id] at m
    simp [mem_vanish.1 h y m]
end

section
variable (V : Rep.{0} R (GA K N)) (J : Ideal R)

theorem lift_coef (lv : IsLevelSubgroup p U) (hV : IsAt S V) (w) (hw : w ∈ coef S U (indSub (idRel N R S) (quotRep V J))) :
    ∃ a ∈ coef S U (indSub (idRel N R S) V), (quotMap V J).hom ∘ a = w := by
  obtain ⟨E, e⟩ := exists_lattices p V lv (S := S) (𝔅 := idRel N R S) ExactFreeChains.off_id
  obtain ⟨E', e'⟩ := exists_lattices p (quotRep V J) lv (S := S) (𝔅 := idRel N R S) ExactFreeChains.off_id
  obtain ⟨E₀, e₀⟩ := ExactFreeChains.exists_id (S := S) (V := V) hV
  obtain ⟨E₀', e₀'⟩ := ExactFreeChains.exists_id (S := S) (V := quotRep V J) (isAt_quot J hV)
  have su : Surjective (indMap (idRel N R S) (quotMap V J)) := fun u' => by
    obtain ⟨v', rfl⟩ := E₀'.surjective u'
    obtain ⟨v, rfl⟩ := quotMap_surj V J v'
    refine ⟨E₀ v, Subtype.ext (funext fun g => ?_)⟩
    rw [indMap_apply, e₀, e₀', Rep.hom_comm_apply]
  obtain ⟨z, hz⟩ := Finsupp.mapRange_surjective _ (map_zero _) su (E'.symm ⟨w, hw⟩)
  refine ⟨(E z).1, (E z).2, funext fun a => ?_⟩
  have := congrArg (fun y => (E' y).1 a) hz
  simp only [LinearEquiv.apply_symm_apply, e', Finsupp.mapRange_apply, indMap_apply] at this
  rw [comp_apply, e, this]

theorem mem_smul_top_of_quotMap_eq_zero (lv : IsLevelSubgroup p U) (hV : IsAt S V) {G} (m : G ∈ coef S U (indSub (idRel N R S) V)) (z : ∀ x, (quotMap V J).hom (G x) = 0) :
    (⟨G, m⟩ : coef S U (indSub (idRel N R S) V)) ∈ (J • ⊤ : Submodule R (coef S U (indSub (idRel N R S) V))) := by
  obtain ⟨E, e⟩ := exists_lattices p V lv (S := S) (𝔅 := idRel N R S) ExactFreeChains.off_id
  obtain ⟨E₀, e₀⟩ := ExactFreeChains.exists_id (S := S) (V := V) hV
  obtain ⟨y, hy⟩ := E.surjective ⟨G, m⟩
  rw [← hy]
  refine Submodule.smul_top_le_comap_smul_top J E.toLinearMap ?_
  rw [← Finsupp.sum_single y]
  refine Submodule.sum_mem _ fun l _ => Submodule.smul_top_le_comap_smul_top J (Finsupp.lsingle l) ?_
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective l
  obtain ⟨v, hv⟩ := E₀.surjective (y a)
  have hv' : V.ρ a⁻¹ v = G a := by rw [← e₀, hv, ← e, hy]
  have : v ∈ (J • ⊤ : Submodule R V) := by
    rw [← quotMap_eq_zero]
    have k := z a
    rw [← hv', Rep.hom_comm_apply] at k
    have := congrArg ((quotRep V J).ρ a) k
    rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply, map_zero] at this
  rw [← hv]
  exact Submodule.smul_top_le_comap_smul_top J E₀.toLinearMap this
end

section
variable (V : Rep.{0} R (GA K N)) (J : Ideal R)

theorem exact_mod_of (lv : IsLevelSubgroup p U) (hV : IsAt S V) {n : ℤ}
    (ex : ExactAt (X.sys (coef S U (indSub (idRel N R S) (quotRep V J))) A).Ch n) :
    ∀ x ∈ DifferentialGrading.X (M := (X.sys (coef S U (indSub (idRel N R S) V)) A).Ch) n,
      d x ∈ (J • ⊤ : Submodule R (X.sys (coef S U (indSub (idRel N R S) V)) A).Ch) →
      ∃ y, x - d y ∈ (J • ⊤ : Submodule R (X.sys (coef S U (indSub (idRel N R S) V)) A).Ch) := by
  have v : (X.sys (coef S U (indSub (idRel N R S) V)) A).Valid := X.valid_sys
  have w : (X.sys (coef S U (indSub (idRel N R S) (quotRep V J))) A).Valid := X.valid_sys
  have hm := isMap_hom X (S := S) (U := U) (A := A) (𝔅 := idRel N R S) (quotMap V J)
  have hT := hm.isHom v w
  set T := (X.sys (coef S U (indSub (idRel N R S) V)) A).map (X.sys (coef S U (indSub (idRel N R S) (quotRep V J))) A) id
    ((quotMap V J).hom ∘ ·) with hTdef
  have ann : ∀ r ∈ J, ∀ t : (X.sys (coef S U (indSub (idRel N R S) (quotRep V J))) A).Ch, r • t = 0 := by
    intro r hr t
    induction t using Ch.ind with
    | add a b ha hb => rw [smul_add, ha, hb, add_zero]
    | of s a m =>
      rw [← ((Sys.isCo_of (X.sys (coef S U (indSub (idRel N R S) (quotRep V J))) A)).lin s).smul r a m]
      have : r • a = 0 := funext fun x => smul_quot V hr (a x)
      rw [this]
      have := ((Sys.isCo_of (X.sys (coef S U (indSub (idRel N R S) (quotRep V J))) A)).lin s).smul 0 a m
      rwa [zero_smul, zero_smul] at this
  have kill : ∀ y ∈ (J • ⊤ : Submodule R (X.sys (coef S U (indSub (idRel N R S) (quotRep V J))) A).Ch), y = 0 := fun y hy =>
    Submodule.smul_induction_on hy (fun r hr t _ => ann r hr t) (fun a b ha hb => by rw [ha, hb, add_zero])
  intro x hx hdx
  have c1 : T (d x) = 0 := kill _ (Submodule.smul_top_le_comap_smul_top J T hdx)
  obtain ⟨y', hy'⟩ := ex (T x) (by simpa using hT.deg hx) (by rw [hT.comm, c1])
  obtain ⟨y, rfl⟩ := Bd.map_surj hm (fun s w m => lift_coef V J lv hV w m) y'
  refine ⟨y, ?_⟩
  have mem : x - d y ∈ LinearMap.ker T := by
    rw [LinearMap.mem_ker, map_sub, ← hT.comm, hy', sub_self]
  rw [hm.ker v w] at mem
  refine Submodule.span_le.2 ?_ mem
  rintro _ ⟨s, F, m, n, rfl⟩
  have m' : (quotMap V J).hom ∘ F ∈ coef S U (indSub (idRel N R S) (quotRep V J)) := hm.sub [default] (by simp) F m
  have mc := cut_mem (fun b h => h.2 ▸ isUnit_one) m m'
  have md : F - (fun a => if ((quotMap V J).hom ∘ F) a = 0 then 0 else F a) ∈ coef S U (indSub (idRel N R S) V) := sub_mem m mc
  have e : (X.sys (coef S U (indSub (idRel N R S) V)) A).of s F =
      (X.sys (coef S U (indSub (idRel N R S) V)) A).of s (F - (fun a => if ((quotMap V J).hom ∘ F) a = 0 then 0 else F a)) := by
    have := ((Sys.isCo_of (X.sys (coef S U (indSub (idRel N R S) V)) A)).lin s).add _ md _ mc
    rw [sub_add_cancel] at this
    rw [this, Sys.of_null (a := fun a => if ((quotMap V J).hom ∘ F) a = 0 then 0 else F a), add_zero]
    refine mem_vanish.2 fun y hy => ?_
    have := mem_vanish.1 n y (by simpa using hy)
    simp only [Function.comp_apply] at this
    simp [this]
  rw [e]
  have j := mem_smul_top_of_quotMap_eq_zero V J lv hV md fun x => by
    by_cases h : (quotMap V J).hom (F x) = 0 <;> simp [h]
  exact Submodule.smul_top_le_comap_smul_top J ((Sys.isCo_of (X.sys (coef S U (indSub (idRel N R S) V)) A)).lin s).lm j
end

theorem rankAt_of_htpy {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [ArtinAllFields.Ch.DifferentialGrading M] (hd : ArtinAllFields.Ch.IsDifferentialGraded R M)
    (h : Module.End R M) (dh : ArtinAllFields.Ch.Deg 1 h) (i : ℤ) (eq : ∀ x ∈ ArtinAllFields.Ch.DifferentialGrading.X (-i), x = ArtinAllFields.Ch.d (h x) + h (ArtinAllFields.Ch.d x)) :
    ArtinAllFields.OperatorCalculus.RankAt (.id R) (𝟙 hd.cx) i 0 := by
  let a : hd.cx.X i ⟶ hd.cx.X (i - 1) := ModuleCat.ofHom (hd.block hd h i (i - 1))
  let b : hd.cx.X (i + 1) ⟶ hd.cx.X i := ModuleCat.ofHom (hd.block hd h (i + 1) i)
  refine ⟨1, isUnit_one, a, b, 0, 0, ?_⟩
  convert Submodule.zero_mem _
  ext x
  apply hd.val_injective
  have h1 := hd.block_apply hd (e := 1) (i := i) (j := i - 1) dh (by omega) x
  have h2 := hd.val_d (i := i - 1) (j := i) (by omega) ((hd.block hd h i (i - 1)) x)
  have h3 := hd.val_d (i := i) (j := i + 1) (by omega) x
  have h4 := hd.block_apply hd (e := 1) (i := i + 1) (j := i) dh (by omega) ((ModuleCat.Hom.hom (hd.cx.d i (i + 1))) x)
  have e := eq _ (hd.val_mem x)
  have c1 : hd.val i ((a ≫ hd.cx.d (i - 1) i).hom x) = ArtinAllFields.Ch.d (h (hd.val i x)) := by
    change hd.val i ((hd.cx.d (i - 1) i).hom (hd.block hd h i (i - 1) x)) = _
    rw [h2]; exact congrArg ArtinAllFields.Ch.d h1
  have c2 : hd.val i ((hd.cx.d i (i + 1) ≫ b).hom x) = h (ArtinAllFields.Ch.d (hd.val i x)) := by
    change ((hd.block hd h (i + 1) i ((hd.cx.d i (i + 1)).hom x)) : M) = _
    rw [h4, ← h3]; rfl
  simp only [ModuleCat.hom_sub, LinearMap.sub_apply, map_sub, one_smul, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, c1, c2, Limits.zero_comp]
  rw [sub_zero, sub_sub, ← e, sub_self]

end ArtinAllFieldsProofs.NeatLevelResolution.CoefficientLatticeDecomposition
