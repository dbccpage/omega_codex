import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChangeLemmas
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace FiniteSubgroupOrder
section
variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] {g : ℕ} {X : AbS R g} {X' : AbS R' g}
  {gX : X'.A ⟶ X.A}

theorem specMap_algebraMap_tower₂ (T : Type) [CommRing T] [Algebra R T] [Algebra R' T] [IsScalarTower R R' T] :
    spm (algebraMap R' T) ≫ spm (algebraMap R R') = spm (algebraMap R T) := by
  rw [IsScalarTower.algebraMap_eq R R' T, spm, spm, spm, CommRingCat.ofHom_comp, Spec.map_comp]

def bx (hb : PointBaseChange) (hX : IsBC (algebraMap R R') X X' gX) (T : Type) [CommRing T] [Algebra R T]
    [Algebra R' T] [IsScalarTower R R' T] : X'.P T →+ X.P T :=
  (Pt.res X (𝟙 _) (by rw [Category.id_comp, specMap_algebraMap_tower₂])).comp
    (Classical.choose (hb R R' (algebraMap R R') g X X' gX hX _ (spm (algebraMap R' T)))).toAddMonoidHom

variable (hb : PointBaseChange) (hX : IsBC (algebraMap R R') X X' gX) (T : Type) [CommRing T] [Algebra R T]
    [Algebra R' T] [IsScalarTower R R' T]

theorem algebraPointBaseChange_val (x : X'.P T) : (bx hb hX T x).1 = x.1 ≫ gX := by
  show 𝟙 _ ≫ _ = _
  rw [Category.id_comp]
  exact Classical.choose_spec (hb R R' (algebraMap R R') g X X' gX hX _ (spm (algebraMap R' T))) x

theorem algebraPointBaseChange_injective : Function.Injective (bx hb hX T) := fun x y h => by
  apply Subtype.ext
  apply hX.pb.hom_ext
  · rw [← algebraPointBaseChange_val hb hX, ← algebraPointBaseChange_val hb hX, h]
  · rw [x.2, y.2]

theorem bx_surjective : Function.Surjective (bx hb hX T) := fun y => by
  refine ⟨⟨hX.pb.lift y.1 (spm (algebraMap R' T)) (by rw [y.2, specMap_algebraMap_tower₂]), hX.pb.lift_snd _ _ _⟩, ?_⟩
  apply Subtype.ext
  exact (algebraPointBaseChange_val hb hX T _).trans (hX.pb.lift_fst _ _ _)
end
end FiniteSubgroupOrder
end UnitaryShimuraModels
end
end
section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels
namespace ClosedImmersionIso

theorem isIso_ci {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (hφ : Function.Injective φ)
    {Q : SmallScheme₄} (q : Q ⟶ Sp A) [IsClosedImmersion q] (s : Sp B ⟶ Q) (h : s ≫ q = spm φ) : IsIso q := by
  obtain ⟨hQ, hs⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine q
  have hinj : Function.Injective q.appTop := by
    have e : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (spm φ).appTop =
        CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).inv :=
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm
    have e2 : (spm φ).appTop = q.appTop ≫ s.appTop := by rw [← h]; simp
    have e3 : (spm φ).appTop = (Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫ CommRingCat.ofHom φ ≫
        (Scheme.ΓSpecIso (CommRingCat.of B)).inv := by rw [← e, Iso.hom_inv_id_assoc]
    have ea : ∀ x, (spm φ).appTop x = (Scheme.ΓSpecIso (CommRingCat.of B)).inv
        (φ ((Scheme.ΓSpecIso (CommRingCat.of A)).hom x)) := fun x => by rw [e3]; rfl
    intro a b hab
    have h2 : (spm φ).appTop a = (spm φ).appTop b := by
      rw [e2, CommRingCat.comp_apply, CommRingCat.comp_apply, hab]
    rw [ea, ea] at h2
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).hom).1
      (hφ ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of B)).inv).1 h2))
  haveI : IsIso q.appTop := (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj, hs⟩
  have : MorphismProperty.isomorphisms Scheme q :=
    (HasAffineProperty.iff_of_isAffine (P := MorphismProperty.isomorphisms Scheme)).2 ⟨hQ, inferInstance⟩
  exact this

end ClosedImmersionIso

theorem closedSubschemeOfGenericPoint_holds : IntegralClosureCorrespondence.ClosedSubschemeOfGenericPoint := by
  intro Ω _ 𝒪 X M c hc m t h
  haveI := hc
  haveI : IsIso (pullback.snd c m) :=
    ClosedImmersionIso.isIso_ci 𝒪.subtype Subtype.val_injective (pullback.snd c m) (pullback.lift t (spm 𝒪.subtype) h)
      (pullback.lift_snd _ _ _)
  exact ⟨inv (pullback.snd c m) ≫ pullback.fst c m, by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

theorem cxY_holds : IntegralClosureCorrespondence.CxY := by
  intro R K _ _ _ _ _ _ Z X T fZ fX fT jZ b₁ b₂ hq hl hsep hp hZ h₁ h₂
  haveI := hq; haveI := hl; haveI := hp
  let g₁ := pullback.fst fZ fX ≫ fZ
  let M := pullback g₁ fX
  let pr : M ⟶ Z := pullback.fst g₁ fX ≫ pullback.fst fZ fX
  let p₁ : M ⟶ X := pullback.fst g₁ fX ≫ pullback.snd fZ fX
  let p₂ : M ⟶ X := pullback.snd g₁ fX
  let fM : M ⟶ Sp R := pr ≫ fZ
  have c₁ : pullback.fst fZ fX ≫ fZ = pullback.snd fZ fX ≫ fX := pullback.condition
  have c₂ : pullback.fst g₁ fX ≫ g₁ = pullback.snd g₁ fX ≫ fX := pullback.condition
  have hp1 : p₁ ≫ fX = fM := by
    simp only [p₁, fM, pr, Category.assoc]; rw [c₁]
  have hp2 : p₂ ≫ fX = fM := ((Category.assoc _ _ _).trans c₂).symm
  let mk : ∀ {W : SmallScheme₄} (P : W ⟶ Z) (u v : W ⟶ X), P ≫ fZ = u ≫ fX → P ≫ fZ = v ≫ fX → (W ⟶ M) :=
    fun P u v e₁ e₂ => pullback.lift (pullback.lift P u e₁) v (by simp only [g₁]; rw [pullback.lift_fst_assoc]; exact e₂)
  have mk_pr : ∀ {W : SmallScheme₄} (P : W ⟶ Z) (u v : W ⟶ X) (e₁ : P ≫ fZ = u ≫ fX) (e₂ : P ≫ fZ = v ≫ fX),
      mk P u v e₁ e₂ ≫ pr = P := fun P u v e₁ e₂ => by simp only [mk, pr, pullback.lift_fst_assoc, pullback.lift_fst]
  have mk_p₁ : ∀ {W : SmallScheme₄} (P : W ⟶ Z) (u v : W ⟶ X) (e₁ : P ≫ fZ = u ≫ fX) (e₂ : P ≫ fZ = v ≫ fX),
      mk P u v e₁ e₂ ≫ p₁ = u := fun P u v e₁ e₂ => by simp only [mk, p₁, pullback.lift_fst_assoc, pullback.lift_snd]
  have mk_p₂ : ∀ {W : SmallScheme₄} (P : W ⟶ Z) (u v : W ⟶ X) (e₁ : P ≫ fZ = u ≫ fX) (e₂ : P ≫ fZ = v ≫ fX),
      mk P u v e₁ e₂ ≫ p₂ = v := fun P u v e₁ e₂ => by simp only [mk, p₂, pullback.lift_snd]
  have ext : ∀ {W : SmallScheme₄} (x y : W ⟶ M), x ≫ pr = y ≫ pr → x ≫ p₁ = y ≫ p₁ → x ≫ p₂ = y ≫ p₂ → x = y := by
    intro W x y e0 e1 e2
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simpa [pr] using e0
      · simpa [p₁] using e1
    · simpa [p₂] using e2
  haveI : IsProper (pullback.fst fZ fX) := MorphismProperty.pullback_fst _ _ inferInstance
  haveI : QuasiCompact g₁ := by simp only [g₁]; infer_instance
  haveI : LocallyOfFiniteType g₁ := by simp only [g₁]; infer_instance
  haveI : IsProper (pullback.fst g₁ fX) := MorphismProperty.pullback_fst _ _ inferInstance
  haveI : IsProper pr := by simp only [pr]; infer_instance
  haveI : QuasiCompact fM := by simp only [fM]; infer_instance
  haveI : LocallyOfFiniteType fM := by simp only [fM]; infer_instance
  have eZ : jZ ≫ fZ = fT ≫ spm (algebraMap R K) := hZ.w
  have eb₁ : jZ ≫ fZ = b₁ ≫ fX := by rw [eZ, h₁]
  have eb₂ : jZ ≫ fZ = b₂ ≫ fX := by rw [eZ, h₂]
  let j₀ : T ⟶ M := mk jZ b₁ b₂ eb₁ eb₂
  have hj : j₀ ≫ pr = jZ := mk_pr jZ b₁ b₂ eb₁ eb₂
  have hj₁ : j₀ ≫ p₁ = b₁ := mk_p₁ jZ b₁ b₂ eb₁ eb₂
  have hj₂ : j₀ ≫ p₂ = b₂ := mk_p₂ jZ b₁ b₂ eb₁ eb₂
  have h : j₀ ≫ fM = fT ≫ spm (algebraMap R K) := by
    simp only [fM]; rw [reassoc_of% hj]; exact eZ
  let Pb := pullback fM (spm (algebraMap R K))
  let L : T ⟶ Pb := pullback.lift j₀ fT h
  let q : Pb ⟶ T := hZ.lift (pullback.fst fM _ ≫ pr) (pullback.snd fM _)
    (by rw [Category.assoc]; exact pullback.condition)
  have hq1 : q ≫ jZ = pullback.fst fM _ ≫ pr := hZ.lift_fst _ _ _
  have hq2 : q ≫ fT = pullback.snd fM _ := hZ.lift_snd _ _ _
  have hLq : L ≫ q = 𝟙 T := by
    apply hZ.hom_ext
    · rw [Category.assoc, hq1, pullback.lift_fst_assoc, hj, Category.id_comp]
    · rw [Category.assoc, hq2, pullback.lift_snd, Category.id_comp]
  have hs : IsPullback q (pullback.fst fM (spm (algebraMap R K))) jZ pr := by
    refine IsPullback.of_right (h₁₂ := fT) (h₂₂ := fZ) (v₁₂ := jZ) (v₁₃ := spm (algebraMap R K)) ?_ hq1 ?_
    · rw [hq2]; exact (IsPullback.of_hasPullback fM (spm (algebraMap R K))).flip
    · exact hZ.flip
  haveI : IsSeparated q := MorphismProperty.of_isPullback (P := @IsSeparated) hs.flip inferInstance
  haveI : IsClosedImmersion (L ≫ q) := by rw [hLq]; infer_instance
  haveI : IsClosedImmersion L := IsClosedImmersion.of_comp L q
  obtain ⟨Y, c, j, hc, hjc, hpb, hfl⟩ := (clos_holds R K).1 M T fM fT j₀ h ‹_›
  haveI := hc
  refine ⟨Y, c ≫ fM, c ≫ pr, c ≫ p₁, c ≫ p₂, j, inferInstance, hfl, hpb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Category.assoc, fM]
  · rw [Category.assoc, hp1]
  · rw [Category.assoc, hp2]
  · rw [reassoc_of% hjc]; exact hj
  · rw [reassoc_of% hjc]; exact hj₁
  · rw [reassoc_of% hjc]; exact hj₂
  · intro W x y e0 e1 e2
    rw [← cancel_mono c]
    exact ext _ _ (by simpa using e0) (by simpa using e1) (by simpa using e2)
  · intro Ω _ 𝒪 P u v t e₁ e₂ t0 t1 t2
    let m := mk P u v e₁ e₂
    have m0 : m ≫ pr = P := mk_pr P u v e₁ e₂
    have m1 : m ≫ p₁ = u := mk_p₁ P u v e₁ e₂
    have m2 : m ≫ p₂ = v := mk_p₂ P u v e₁ e₂
    have ht : (t ≫ j) ≫ c = spm 𝒪.subtype ≫ m := by
      apply ext
      · rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% hjc, hj, t0, m0]
      · rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% hjc, hj₁, t1, m1]
      · rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% hjc, hj₂, t2, m2]
    obtain ⟨y, hy⟩ := closedSubschemeOfGenericPoint_holds Ω 𝒪 c hc m (t ≫ j) ht
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [reassoc_of% hy]; exact m0
    · rw [reassoc_of% hy]; exact m1
    · rw [reassoc_of% hy]; exact m2

end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
open scoped Matrix
noncomputable section
namespace UnitaryShimuraModels
namespace CongruentChainConstruction
open AbS IntegralClosureCorrespondence

variable {c : Ctx}

theorem unit_of_not_mem (x : 𝓞 c.k) (hx : x ∉ c.w.asIdeal) : IsUnit (c.s x) := by
  obtain ⟨a, b, hb, hab⟩ := c.w.isMaximal.exists_inv hx
  by_contra hu
  have h1 : c.s x ∈ maximalIdeal c.𝒪 := hu
  have h2 : c.s b ∈ maximalIdeal c.𝒪 := c.ov b hb
  have h3 : (1 : c.𝒪) ∈ maximalIdeal c.𝒪 := by
    rw [← map_one c.s, ← hab, map_add, map_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) h2
  exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal c.𝒪).ne_top h3

theorem bez (c : Ctx) {n : ℕ} (hn : ¬ c.l.p ∣ n) : ∃ a b : ℤ, (n : ℤ) * a = 1 + (c.l.p : ℤ) * b := by
  have hco : Nat.Coprime c.l.p n := (Nat.Prime.coprime_iff_not_dvd c.l.prime).2 hn
  have h := Nat.gcd_eq_gcd_ab c.l.p n
  rw [hco.gcd_eq_one] at h
  refine ⟨Nat.gcdB c.l.p n, - Nat.gcdA c.l.p n, ?_⟩
  push_cast at h
  linarith

theorem nat_not_mem {n : ℕ} (hn : ¬ c.l.p ∣ n) : (n : 𝓞 c.k) ∉ c.w.asIdeal := by
  intro hm
  obtain ⟨a, b, hab⟩ := bez c hn
  have h1 : ((n : ℤ) * a - (c.l.p : ℤ) * b : 𝓞 c.k) = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 c.k) hab
    push_cast at this ⊢
    rw [this]; ring
  have h2 : (1 : 𝓞 c.k) ∈ c.w.asIdeal := by
    rw [← h1]
    push_cast
    exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hm) (Ideal.mul_mem_right _ _ c.l.p_mem)
  exact (Ideal.ne_top_iff_one _).1 c.w.isPrime.ne_top h2

theorem cxOk_holds : LevelInvertibleOnBase := by
  intro c h
  have hnat : ∀ n : ℕ, ¬ c.l.p ∣ n → IsUnit ((n : ℕ) : h.R) := fun n hn => by
    have h1 := unit_of_not_mem _ (nat_not_mem (c := c) hn)
    rw [map_natCast] at h1
    refine isUnit_of_map_unit h.r _ ?_
    rwa [map_natCast]
  refine ⟨hnat _ h.good.1, hnat _ h.good.2.1, ?_⟩
  have h1 := unit_of_not_mem _ c.l.dis_notMem
  rw [← h.hs] at h1
  exact isUnit_of_map_unit h.r _ h1

theorem et_pts {i : Lev c.D} (hg : c.l.Good i) {y : c.D.V} (hy : i.Pts y) : c.l.Et y := by
  rcases hy with ⟨j, rfl⟩ | ⟨r, rfl⟩
  · obtain ⟨a, b, hab⟩ := bez c hg.1
    refine ⟨(i.n : c.D.Z), ⟨?_, (a : c.D.Z), 0, (b : c.D.Z), ?_⟩, ?_⟩
    · rw [map_natCast]; exact nat_not_mem hg.1
    · have := congrArg (Int.cast : ℤ → c.D.Z) hab
      push_cast at this
      rw [this]; ring
    · have hn : (i.n : ℚ) ≠ 0 := by have := i.hn; exact_mod_cast (by omega : i.n ≠ 0)
      have h1 : (((i.n : c.D.Z) : c.D.Z) : c.D.O) = (i.n : c.D.O) := by simp
      rw [h1, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hn, one_smul]
      exact c.D.e_mem j
  · exact hg.2.2 r

theorem mem_line {K : Type} [Field K] {n : ℕ} [NeZero n] (v : Fin n → K) :
    v ∈ Submodule.span K {(Pi.single 0 1 : Fin n → K)} ↔ ∀ i, i ≠ 0 → v i = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩ i hi
    simp [hi]
  · intro h
    refine ⟨v 0, funext fun i => ?_⟩
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi, h i hi]

theorem diagonal_apply_of_ne (r : ℕ) {i j : Fin c.D.N} (h : i ≠ j) : dg c r i j = 0 :=
  Matrix.diagonal_apply_ne _ h

theorem dg_apply_of_ne_zero (r : ℕ) {i j : Fin c.D.N} (hi : i ≠ 0) : dg c r i j = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [dg, hi]
  · simp [diagonal_apply_of_ne r h, h]

theorem diagonal_mulVec_of_ne_zero (r : ℕ) (v : Fin c.D.N → Kw c.w) {i : Fin c.D.N} (hi : i ≠ 0) : (dg c r *ᵥ v) i = v i := by
  simp [dg, Matrix.mulVec_diagonal, hi]

theorem comap_diagonal_span_single (r : ℕ) : (Submodule.span (Kw c.w) {(Pi.single 0 1 : Fin c.D.N → Kw c.w)}).comap
    (dg c r).mulVecLin = Submodule.span (Kw c.w) {(Pi.single 0 1 : Fin c.D.N → Kw c.w)} := by
  ext v
  rw [Submodule.mem_comap, mem_line, mem_line]
  refine forall₂_congr fun i hi => ?_
  rw [Matrix.mulVecLin_apply, diagonal_mulVec_of_ne_zero r v hi]

theorem exists_isIntegralVector_diagonal_mulVec_sub_mem (r : ℕ) (y : Fin c.D.N → Kw c.w) (_ : IntV y) : ∃ y', IntV y' ∧
    dg c r *ᵥ y - y' ∈ Submodule.span (Kw c.w) {(Pi.single 0 1 : Fin c.D.N → Kw c.w)} := by
  refine ⟨Function.update y 0 0, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · subst hi; simp
    · simpa [hi] using ‹IntV y› i
  · rw [mem_line]
    intro i hi
    simp [diagonal_mulVec_of_ne_zero r y hi, hi]

theorem res_eq {B : c.B} (hB : B.IsStrictlyHenselianSubring) {X : SmallScheme₄} {y y' : Sp B.O ⟶ X}
    (h : spm ((residue c.𝒪).comp B.inc) ≫ y = spm ((residue c.𝒪).comp B.inc) ≫ y') :
    spm (Ideal.Quotient.mk (maximalIdeal B.O ^ (0 + 1))) ≫ y =
      spm (Ideal.Quotient.mk (maximalIdeal B.O ^ (0 + 1))) ≫ y' := by
  set φ : B.O →+* c.κ := (residue c.𝒪).comp B.inc with hφ
  have hk : ∀ a ∈ maximalIdeal B.O ^ (0 + 1), φ a = 0 := fun a ha => by
    have ha' : a ∈ maximalIdeal B.O := by simpa using ha
    refine (residue_eq_zero_iff _).2 ?_
    intro hu
    exact ha' (isUnit_of_map_unit B.inc _ hu)
  let f := Ideal.Quotient.lift _ φ hk
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha' : φ a = 0 := hx
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    simp only [zero_add, pow_one]
    intro hu
    have := hu.map φ
    rw [ha'] at this
    exact not_isUnit_zero this
  have hsur : Function.Surjective f := Ideal.Quotient.lift_surjective_of_surjective _ hk hB.2
  let e := RingEquiv.ofBijective f ⟨hinj, hsur⟩
  have : IsIso (CommRingCat.ofHom f) := (e.toCommRingCatIso).isIso_hom
  have hc : spm φ = spm f ≫ spm (Ideal.Quotient.mk (maximalIdeal B.O ^ (0 + 1))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  rw [hc, Category.assoc, Category.assoc] at h
  exact (cancel_epi _).1 h

structure ModelChainState (c : Ctx) (h : ProjectiveModelSetting c) (B : c.B) (z : Sp c.κ ⟶ h.S.X) : Type 1 where
  p : c.P
  y : Sp B.O ⟶ h.S.X
  N : c.M B p
  ov : h.Over B p y
  std : N.Std c.l
  red : h.Red p z

theorem step (rc : RedCalc) (ac : Act) (cr : CanRat) (ig : IgusaCalculus) {h : ProjectiveModelSetting c} {B : c.B} (hB : B.IsStrictlyHenselianSubring)
    {z : Sp c.κ ⟶ h.S.X} {r : ℕ} {d : c.D.G} {σ : c.κ →+* c.κ} (hFr : c.l.FrT d r) (hd : c.l.cw d = dg c r)
    (hσ : ∀ x, σ x = x ^ qw c.w ^ r) (hσr : σ.comp ((residue c.𝒪).comp h.r) = (residue c.𝒪).comp h.r)
    (hz : spm σ ≫ z = z) (s : ModelChainState c h B z) : ∃ s' : ModelChainState c h B z, Rel d s.p s'.p := by
  have hdis : IsUnit ((c.𝒪.subtype.comp c.s) c.D.dis) :=
    (unit_of_not_mem _ c.l.dis_notMem).map c.𝒪.subtype
  obtain ⟨q, hq⟩ := ac c.k c.D c.Ω _ s.p d hdis
  obtain ⟨y', hy'⟩ := cr c h B s.p q s.N s.y d r hB s.ov s.std hq hFr
    (fun i hi => by rw [hd]; exact diagonal_apply_of_ne r hi)
    (fun i j hi _ => by rw [hd]; exact dg_apply_of_ne_zero r hi)
    (fun j hj => by rw [hd]; exact diagonal_apply_of_ne r hj.symm)
  obtain ⟨⟨N⟩, hred⟩ := (rc c h).2.2.2.1 B q y' hy'
  have hstd : N.Std c.l := by
    have h1 := (ig c).1 B B s.p q s.N N d hq
    have h2 : s.N.W c.l = _ := s.std
    rw [h2, hd, comap_diagonal_span_single] at h1
    exact h1
  obtain ⟨g, hg, hgy⟩ := (ig c).2.1 B B s.p q s.N N d r σ hq hFr hσ (fun y hy => by
    have h2 : s.N.W c.l = _ := s.std
    rw [h2, hd]; exact exists_isIntegralVector_diagonal_mulVec_sub_mem r y hy)
  have hz' := ((rc c h).2.2.2.2.1 B B s.p q s.N N z _ σ s.red hred hσr).2
    ⟨g, hg, fun y hy => hgy y (et_pts h.good hy)⟩
  rw [hz] at hz'
  rw [hz'] at hred
  exact ⟨⟨q, y', N, hy', hstd, hred⟩, hq⟩

theorem exists_seq {α : Type 1} (R : α → α → Prop) (st : ∀ a, ∃ b, R a b) (a₀ : α) :
    ∃ S : ℕ → α, S 0 = a₀ ∧ ∀ j, R (S j) (S (j + 1)) := by
  choose f hf using st
  exact ⟨fun n => Nat.rec a₀ (fun _ a => f a) n, rfl, fun j => hf _⟩

theorem congruentPointChain_of_contract (rc : RedCalc) (ac : Act) (cr : CanRat) (ig : IgusaCalculus) (ct : Contract) (rl : RelCalc) :
    CongruentPointChain := by
  intro c h B₀ p M₀ z r d σ hr hstd hFr hd hσ hσr hz hred
  obtain ⟨B, y₀, hB, hov⟩ := (rc c h).2.2.1 p
  obtain ⟨⟨N₀⟩, -⟩ := (rc c h).2.2.2.1 B p y₀ hov
  have hstd₀ : N₀.Std c.l := by
    have h1 := (ig c).1 B₀ B p p M₀ N₀ 1 ((rl c.k c.D c.Ω _).1 p)
    rw [map_one, Matrix.mulVecLin_one, Submodule.comap_id] at h1
    exact h1.trans hstd
  obtain ⟨S, hS0, hrel⟩ := exists_seq (fun s s' : ModelChainState c h B z => Rel d s.p s'.p)
    (step rc ac cr ig hB hFr hd hσ hσr hz) ⟨p, y₀, N₀, hov, hstd₀, hred⟩
  have hres : ∀ j, spm ((residue c.𝒪).comp B.inc) ≫ (S j).y = z := fun j =>
    ((rc c h).1 (S j).p).unique ((rc c h).2.2.2.1 B _ _ (S j).ov).2 (S j).red
  have hinP : c.l.InP d := fun i hi => by rw [hd]; exact diagonal_apply_of_ne r hi
  have hlow : ∀ i j, i ≠ 0 → j ≠ 0 → c.l.cw d i j = if i = j then 1 else 0 :=
    fun i j hi _ => by rw [hd]; exact dg_apply_of_ne_zero r hi
  have key : ∀ j, spm (Ideal.Quotient.mk (maximalIdeal B.O ^ (j + 1))) ≫ (S j).y =
      spm (Ideal.Quotient.mk (maximalIdeal B.O ^ (j + 1))) ≫ (S (j + 1)).y := by
    intro j
    induction j with
    | zero => exact res_eq hB ((hres 0).trans (hres 1).symm)
    | succ j ih =>
      obtain ⟨θ, hm, hcg⟩ := ((rc c h).2.2.2.2.2.2 B _ _ (S j).N (S (j + 1)).N _ _ (j + 1) hB (S j).ov
        (S (j + 1)).ov (Nat.succ_pos j)).1 ih
      obtain ⟨θ', hi, hc, ht⟩ := ct c B (S j).p (S (j + 1)).p (S (j + 1)).p (S (j + 1 + 1)).p (S j).N
        (S (j + 1)).N (S (j + 1)).N (S (j + 1 + 1)).N d r (j + 1) θ hB (hrel j) (hrel (j + 1)) (S j).std
        (S (j + 1)).std hFr hinP hlow hr (Nat.succ_pos j) hcg hm.1
      exact ((rc c h).2.2.2.2.2.2 B _ _ (S (j + 1)).N (S (j + 1 + 1)).N _ _ (j + 1 + 1) hB (S (j + 1)).ov
        (S (j + 1 + 1)).ov (Nat.succ_pos _)).2 ⟨θ', ⟨hi, fun y hy => ht y y (et_pts h.good hy)
          (et_pts h.good hy) (hm.2 y hy)⟩, hc⟩
  exact ⟨B, fun j => (S j).p, fun j => (S j).y, fun j => (S j).N, hB, by simp only [hS0], hrel,
    fun j => (S j).ov, fun j => (S j).std, fun j => (S j).red, key⟩

end CongruentChainConstruction
end UnitaryShimuraModels
end
end
section
open NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace UnitaryShimuraModels.PointsWithModels
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w) [NeZero D.N]

theorem mul_low {a : D.G} (ha : l.InP a) (b : D.G) {i : Fin D.N} (hi : i ≠ 0) (j : Fin D.N) :
    l.cw (a * b) i j = ∑ t ∈ Finset.univ.erase 0, l.cw a i t * l.cw b t j := by
  rw [map_mul, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), ha i hi, zero_mul, zero_add]
theorem mul_00 (a : D.G) {b : D.G} (hb : l.InP b) : l.cw (a * b) 0 0 = l.cw a 0 0 * l.cw b 0 0 := by
  rw [map_mul, Matrix.mul_apply, Finset.sum_eq_single 0 (fun t _ ht => by rw [hb t ht, mul_zero]) (by simp)]
variable {l}
theorem inParabolic_mul {a b : D.G} (ha : l.InP a) (hb : l.InP b) : l.InP (a * b) := fun i hi => by
  rw [mul_low l ha b hi]
  exact Finset.sum_eq_zero fun t ht => by rw [hb t (Finset.ne_of_mem_erase ht), mul_zero]
theorem inParabolic_one₂ : l.InP 1 := fun i hi => by rw [map_one, Matrix.one_apply_ne hi]
theorem localComponent_mulVec_single_zero {a : D.G} (ha : l.InP a) : l.cw a *ᵥ Pi.single 0 1 = l.cw a 0 0 • Pi.single 0 1 := by
  ext i; by_cases hi : i = 0
  · subst hi; simp
  · simp [hi, ha i hi]
theorem parahoric_entry_zero_zero_ne_zero {a : D.G} (ha : l.InP a) : l.cw a 0 0 ≠ 0 := fun h => by
  have := congrArg (l.cw a⁻¹ *ᵥ ·) (localComponent_mulVec_single_zero ha)
  simp only [Matrix.mulVec_mulVec, IgusaPoints.localComponent_inv_mul₃, h, zero_smul, Matrix.mulVec_zero, Matrix.one_mulVec] at this
  simpa using congrFun this 0
theorem inParabolic_inv {a : D.G} (ha : l.InP a) : l.InP a⁻¹ := fun i hi => by
  have := congrArg (l.cw a⁻¹ *ᵥ ·) (localComponent_mulVec_single_zero ha)
  simp only [Matrix.mulVec_mulVec, IgusaPoints.localComponent_inv_mul₃, Matrix.mulVec_smul, Matrix.one_mulVec] at this
  have := congrFun this i
  simpa [hi, parahoric_entry_zero_zero_ne_zero ha] using this
theorem inv_00 {a : D.G} (ha : l.InP a) : l.cw a⁻¹ 0 0 * l.cw a 0 0 = 1 := by
  rw [← mul_00 l _ ha, inv_mul_cancel, map_one, Matrix.one_apply_eq]
theorem comap_std {a : D.G} (ha : l.InP a) :
    (Submodule.span (Kw w) {(Pi.single 0 1 : Fin D.N → Kw w)}).comap (l.cw a).mulVecLin =
      Submodule.span (Kw w) {(Pi.single 0 1 : Fin D.N → Kw w)} := by
  have key : ∀ {b : D.G}, l.InP b → ∀ y ∈ Submodule.span (Kw w) {(Pi.single 0 1 : Fin D.N → Kw w)},
      l.cw b *ᵥ y ∈ Submodule.span (Kw w) {(Pi.single 0 1 : Fin D.N → Kw w)} := fun hb y hy => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [Matrix.mulVec_smul, localComponent_mulVec_single_zero hb]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  ext y
  refine ⟨fun h => ?_, key ha y⟩
  have := key (inParabolic_inv ha) _ h
  rwa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, IgusaPoints.localComponent_inv_mul₃, Matrix.one_mulVec] at this

def Uni (l : Loc D w) (a : D.G) : Prop := ∀ i j, i ≠ 0 → j ≠ 0 → l.cw a i j = if i = j then 1 else 0
theorem low_uni_r {a b : D.G} (ha : l.InP a) (hb : Uni l b) {i j : Fin D.N} (hi : i ≠ 0) (hj : j ≠ 0) :
    l.cw (a * b) i j = l.cw a i j := by
  rw [mul_low l ha b hi, Finset.sum_eq_single j]
  · rw [hb j j hj hj, if_pos rfl, mul_one]
  · intro t ht e; rw [hb t j (Finset.ne_of_mem_erase ht) hj, if_neg e, mul_zero]
  · intro h; exact absurd (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩) h
theorem low_uni_l {a b : D.G} (ha : l.InP a) (hb : Uni l a) {i j : Fin D.N} (hi : i ≠ 0) :
    l.cw (a * b) i j = l.cw b i j := by
  rw [mul_low l ha b hi, Finset.sum_eq_single i]
  · rw [hb i i hi hi, if_pos rfl, one_mul]
  · intro t ht e; rw [hb i t hi (Finset.ne_of_mem_erase ht), if_neg (Ne.symm e), zero_mul]
  · intro h; exact absurd (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩) h

omit [NeZero D.N] in
theorem sim_mul {a b : D.G} (ha : D.Sim a 1) (hb : D.Sim b 1) : D.Sim (a * b) 1 := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨u', hu'⟩ := hb
  refine ⟨u'.trans u, fun y y' => ?_⟩
  rw [mul_smul, mul_smul, hu, one_smul, hu']; rfl
omit [NeZero D.N] in
theorem sim_inv {a : D.G} (ha : D.Sim a 1) : D.Sim a⁻¹ 1 := by
  obtain ⟨u, hu⟩ := ha
  refine ⟨u.symm, fun y y' => ?_⟩
  have := hu (a⁻¹ • y) (a⁻¹ • y')
  rw [smul_inv_smul, smul_inv_smul, one_smul] at this
  rw [one_smul, this, AddEquiv.symm_apply_apply]
theorem inN_mul (la : LocAlg) {a b : D.G} (ha : l.InMirabolicUnitSubgroup a) (hb : l.InMirabolicUnitSubgroup b) : l.InMirabolicUnitSubgroup (a * b) :=
  ⟨inParabolic_mul ha.1 hb.1, by rw [mul_00 l a hb.1, map_mul, ha.2.1, hb.2.1, one_mul],
    fun i j hi hj => by rw [low_uni_l ha.1 ha.2.2.1 hi, hb.2.2.1 i j hi hj],
    ((la k D w l).2.2.2.2.2.1 a b ha.2.2.2.1 hb.2.2.2.1).1, sim_mul ha.2.2.2.2 hb.2.2.2.2⟩
theorem inN_inv (la : LocAlg) {a : D.G} (ha : l.InMirabolicUnitSubgroup a) : l.InMirabolicUnitSubgroup a⁻¹ :=
  ⟨inParabolic_inv ha.1, by have := congrArg Valued.v (inv_00 ha.1); rwa [map_mul, ha.2.1, mul_one, map_one] at this,
    fun i j hi hj => by
      rw [← low_uni_l (b := a⁻¹) ha.1 ha.2.2.1 hi, mul_inv_cancel, map_one, Matrix.one_apply],
    ((la k D w l).2.2.2.2.2.1 a a ha.2.2.2.1 ha.2.2.2.1).2, sim_inv ha.2.2.2.2⟩
theorem slope_r {a n : D.G} (ha : l.Slope a) (hn : l.InMirabolicUnitSubgroup n) : l.Slope (a * n) :=
  ⟨inParabolic_mul ha.1 hn.1, fun i j hi hj => by
    rw [low_uni_r ha.1 hn.2.2.1 hi hj, mul_00 l a hn.1, map_mul, hn.2.1, mul_one]; exact ha.2 i j hi hj⟩
theorem slope_l {a n : D.G} (ha : l.Slope a) (hn : l.InMirabolicUnitSubgroup n) : l.Slope (n * a) :=
  ⟨inParabolic_mul hn.1 ha.1, fun i j hi hj => by
    rw [low_uni_l hn.1 hn.2.2.1 hi, mul_00 l n ha.1, map_mul, hn.2.1, one_mul]; exact ha.2 i j hi hj⟩

def Bd (l : Loc D w) (a : D.G) (r : WithZero (Multiplicative ℤ)) : Prop :=
  ∀ i j, i ≠ 0 → j ≠ 0 → Valued.v (l.cw a i j) ≤ r
theorem bd_mul {a b : D.G} {r s} (ha : l.InP a) (h : Bd l a r) (h' : Bd l b s) : Bd l (a * b) (r * s) :=
  fun i j hi hj => by
    rw [mul_low l ha b hi]
    refine Valuation.map_sum_le _ fun t ht => ?_
    rw [map_mul]
    exact mul_le_mul' (h i t hi (Finset.ne_of_mem_erase ht)) (h' t j (Finset.ne_of_mem_erase ht) hj)
theorem le_exp (x : WithZero (Multiplicative ℤ)) : ∃ n : ℕ, x ≤ WithZero.exp (n : ℤ) := by
  rcases eq_or_ne x 0 with h | h
  · exact ⟨0, by simp [h]⟩
  · refine ⟨(WithZero.log x).toNat, ?_⟩
    rw [← WithZero.exp_log h, WithZero.exp_le_exp, WithZero.log_exp]; omega
theorem bd_ex (a : D.G) : ∃ n : ℕ, Bd l a (WithZero.exp (n : ℤ)) := by
  choose f hf using fun ij : Fin D.N × Fin D.N => le_exp (Valued.v (l.cw a ij.1 ij.2))
  refine ⟨Finset.univ.sup f, fun i j _ _ => (hf (i, j)).trans ?_⟩
  rw [WithZero.exp_le_exp]
  exact_mod_cast Finset.le_sup (f := f) (Finset.mem_univ (i, j))
theorem lt_le {x : WithZero (Multiplicative ℤ)} {t : ℤ} (h : x < WithZero.exp t) : x ≤ WithZero.exp (t - 1) := by
  rcases eq_or_ne x 0 with h0 | h0
  · simp [h0]
  · rw [← WithZero.exp_log h0] at h ⊢
    rw [WithZero.exp_lt_exp] at h; rw [WithZero.exp_le_exp]; omega
theorem slope_bd {a : D.G} (ha : l.Slope a) : ∃ t : ℤ, Valued.v (l.cw a 0 0) = WithZero.exp t ∧
    Bd l a (WithZero.exp (t - 1)) := by
  have h0 : Valued.v (l.cw a 0 0) ≠ 0 := by simpa using parahoric_entry_zero_zero_ne_zero ha.1
  refine ⟨_, (WithZero.exp_log h0).symm, fun i j hi hj => lt_le ?_⟩
  rw [WithZero.exp_log h0]; exact ha.2 i j hi hj
theorem slope_conj {γ δ : D.G} (hγ : l.Slope γ) (hδ : l.InP δ) : ∃ n : ℕ, l.Slope (δ⁻¹ * γ ^ n * δ) := by
  obtain ⟨t, ht, hb⟩ := slope_bd hγ
  have key : ∀ n : ℕ, l.InP (γ ^ n) ∧ Valued.v (l.cw (γ ^ n) 0 0) = WithZero.exp (n * t) ∧
      Bd l (γ ^ n) (WithZero.exp (n * (t - 1))) := fun n => by
    induction n with
    | zero => exact ⟨by simpa using inParabolic_one₂, by simp, fun i j _ _ => by
        rw [pow_zero, map_one, Matrix.one_apply]; split_ifs <;> simp⟩
    | succ n ih =>
      rw [pow_succ]
      refine ⟨inParabolic_mul ih.1 hγ.1, ?_, ?_⟩
      · rw [mul_00 l _ hγ.1, map_mul, ih.2.1, ht, ← WithZero.exp_add]; congr 1; push_cast; ring
      · have := bd_mul ih.1 ih.2.2 hb
        rw [← WithZero.exp_add] at this
        convert this using 2; push_cast; ring
  obtain ⟨a, ha⟩ := bd_ex (l := l) δ⁻¹
  obtain ⟨b, hb'⟩ := bd_ex (l := l) δ
  obtain ⟨k1, k2, k3⟩ := key (a + b + 1)
  have p1 := inParabolic_mul (inParabolic_inv hδ) k1
  refine ⟨a + b + 1, inParabolic_mul p1 hδ, fun i j hi hj => ?_⟩
  refine (bd_mul p1 (bd_mul (inParabolic_inv hδ) ha k3) hb' i j hi hj).trans_lt ?_
  rw [mul_00 l _ hδ, mul_00 l _ k1, mul_right_comm (l.cw δ⁻¹ 0 0), inv_00 hδ, one_mul, k2, ← WithZero.exp_add, ← WithZero.exp_add,
    WithZero.exp_lt_exp]
  push_cast; nlinarith

theorem diag_conj (la : LocAlg) {γ : D.G} (hγ : l.Slope γ) :
    ∃ ν, l.InMirabolicUnitSubgroup ν ∧ l.Diag (ν⁻¹ * γ * ν) ∧ l.Slope (ν⁻¹ * γ * ν) := by
  classical
  obtain ⟨t, ht, hb⟩ := slope_bd hγ
  let A : Matrix (Fin D.N) (Fin D.N) (Kw w) :=
    Matrix.scalar _ (l.cw γ 0 0) - Matrix.of fun i j => if i = 0 ∨ j = 0 then 0 else l.cw γ i j
  have hA : ∀ (y : Fin D.N → Kw w) j, (y ᵥ* A) j =
      y j * l.cw γ 0 0 - ∑ i, y i * if i = 0 ∨ j = 0 then 0 else l.cw γ i j := fun y j => by
    simp only [A, Matrix.vecMul_sub, Pi.sub_apply, Matrix.scalar_apply, Matrix.vecMul_diagonal]; rfl
  have inj : Function.Injective fun y : Fin D.N → Kw w => y ᵥ* A := by
    refine (injective_iff_map_eq_zero A.vecMulLinear).2 fun y hy => ?_
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => Valued.v (y i)) ⟨0, Finset.mem_univ _⟩
    have e : y j * l.cw γ 0 0 = ∑ i, y i * if i = 0 ∨ j = 0 then 0 else l.cw γ i j := by
      rw [← sub_eq_zero, ← hA]; exact congrFun hy j
    have e2 : Valued.v (y j) * WithZero.exp t ≤ Valued.v (y j) * WithZero.exp (t - 1) := by
      rw [← ht, ← map_mul, e]
      refine Valuation.map_sum_le _ fun i _ => ?_
      rw [map_mul]
      refine mul_le_mul' (hj i (Finset.mem_univ _)) ?_
      split_ifs with h
      · simp
      · exact hb i j (fun e => h (.inl e)) fun e => h (.inr e)
    have e3 : Valued.v (y j) = 0 := by
      by_contra h0
      have := le_of_mul_le_mul_left e2 (zero_lt_iff.2 h0)
      rw [WithZero.exp_le_exp] at this; omega
    funext i
    have := hj i (Finset.mem_univ _)
    rw [e3, le_zero_iff] at this
    simpa using this
  obtain ⟨y, hy⟩ := Matrix.vecMul_surjective_iff_isUnit.2 (Matrix.vecMul_injective_iff_isUnit.1 inj)
    fun j => if j = 0 then 0 else -l.cw γ 0 j
  have y0 : y 0 = 0 := by
    have := congrFun hy 0
    simp only [hA] at this
    simpa [parahoric_entry_zero_zero_ne_zero hγ.1] using this
  let E : Matrix (Fin D.N) (Fin D.N) (Kw w) := Matrix.of fun i j => if i = 0 then y j else 0
  have EE : E * E = 0 := by
    ext i j; simp [E, Matrix.mul_apply, y0]
  obtain ⟨ν, h1, h2, h3⟩ := l.sec ⟨1 + E, 1 - E, by simp [mul_sub, add_mul, EE], by simp [sub_mul, mul_add, EE]⟩ 0
  have c : ∀ i j, l.cw ν i j = (if i = j then 1 else 0) + if i = 0 then y j else 0 := fun i j => by
    rw [h1]; simp [E, Matrix.one_apply]
  have hν : l.InMirabolicUnitSubgroup ν := ⟨fun i hi => by simp [c, hi], by simp [c, y0], fun i j hi _ => by simp [c, hi], h3,
    by simpa using h2⟩
  have sl := slope_r (slope_l hγ (inN_inv la hν)) hν
  refine ⟨ν, hν, ⟨sl.1, fun j hj => ?_⟩, sl⟩
  have e1 : l.cw (ν * (ν⁻¹ * γ * ν)) 0 j = l.cw (γ * ν) 0 j := by congr 2; group
  have e2 := congrFun hy j
  simp only [hA, hj, or_false, if_false] at e2
  rw [map_mul, map_mul l.cw γ, Matrix.mul_apply, Matrix.mul_apply] at e1
  simp only [c, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] at e1
  have e3 : ∑ i, y i * l.cw (ν⁻¹ * γ * ν) i j = ∑ i, y i * if i = 0 then 0 else l.cw γ i j :=
    Finset.sum_congr rfl fun i _ => by
      by_cases hi : i = 0
      · simp [hi, y0]
      · rw [if_neg hi, low_uni_r (slope_l hγ (inN_inv la hν)).1 hν.2.2.1 hi hj,
          low_uni_l (inN_inv la hν).1 (inN_inv la hν).2.2.1 hi]
  rw [e3] at e1
  linear_combination e1 + e2
end UnitaryShimuraModels.PointsWithModels
end
end
