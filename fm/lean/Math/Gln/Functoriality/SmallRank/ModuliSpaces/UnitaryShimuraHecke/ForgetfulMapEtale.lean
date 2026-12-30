import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.DescentFromPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliBaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.CountablyManyConjugates
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Torsion.JacobianTorsionFiniteEtaleSubscheme
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Uniqueness
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.ReducedOfEtale
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels
open AbS

theorem HeckeMaps.torsionLocal_of_glue (ob : ModuliObjectBaseChange) (gl : Glue) (lc : LevelStructureCalculus) : HeckeMaps.TorsLoc := by
  intro k _ _ D i M hM K _ _ s₀ S hs₀ T _ w hw s u hu r
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := S.red
  have : IsReduced (Sp T) := isReduced_of_isOpenImmersion w
  obtain ⟨h1, -⟩ := HeckeMaps.shimuraModel_locallyOfFiniteType_isSeparated₂ S
  have := u.X.bundle.proper
  have hs : spm s = w ≫ S.f := by
    rw [← S.pt_over s u, hu]
    rfl
  have : LocallyOfFiniteType (spm s) := by rw [hs]; infer_instance
  let q := Fin.castAdd (2 * D.g) r
  apply Subtype.ext
  refine (gl K Ω (algebraMap K Ω) (Sp T) u.X.A (w ≫ S.f) (u.X.f ≫ spm s)).1 inferInstance _ _ ?_ ?_
    fun x hx => ?_
  · rw [← Category.assoc, (i.m • u.Q q).2, Category.id_comp, hs]
  · rw [← Category.assoc, (0 : u.X.Pt (𝟙 _)).2, Category.id_comp, hs]
  · obtain ⟨ψ, rfl⟩ := Hf.exists_ringHom_spm_eq x
    obtain ⟨uψ, gA, hb⟩ := (ob k D T Ω ψ).1 (i.full M hM) u
    have e1 : S.pt (ψ.comp s) uψ = spm ψ ≫ w ≫ S.c := by rw [S.pt_bc s ψ u uψ gA hb, hu]
    have hsc : spm ψ ≫ w ≫ S.f = spm (ψ.comp s) := by
      rw [← hs, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    obtain ⟨u₁, p, hu₁, hp⟩ := HeckeMaps.pts S hs₀ lc (ψ.comp s) (spm ψ ≫ w) (by rw [Category.assoc]; exact hsc)
    have iso : uψ.Iso u₁ := (S.pt_iff _ uψ u₁).1 (by rw [e1, hu₁, Category.assoc])
    have hψ : i.m • uψ.Q q = 0 := HeckeMaps.tors_iso iso _ (HeckeMaps.torsion_nsmul_eq_zero_of_level hp r)
    have hh : spm ψ ≫ 𝟙 (Sp T) = spm ψ := Category.comp_id _
    have e2 : Obj.pu hb.1 (𝟙 _) (spm ψ) (Category.id_comp _) (uψ.Q q) = Pt.res u.X (spm ψ) hh (u.Q q) :=
      Subtype.ext (by rw [Obj.pushforwardPoint_val, Pt.res_val]; exact hb.2.2.2.2 q)
    have e3 : Pt.res u.X (spm ψ) hh (i.m • u.Q q) = Pt.res u.X (spm ψ) hh 0 := by
      rw [map_nsmul, ← e2, ← map_nsmul, hψ, map_zero, map_zero]
    have := congrArg Subtype.val e3
    simpa only [Pt.res_val] using this

theorem EtFor_pf2 (fe : HeckeMaps.ForgetFE) (bc : AbelianSchemeBaseChangeExists) (bh : HomBaseChange) (gl : Glue) (lc : LevelStructureCalculus) (en : Entry)
    (rc : RelCalc) : EtFor :=
  etaleForget_of_forgetLocal (HeckeMaps.ForgetLoc_of (moduliObjectBaseChange_of_homBaseChange bc bh) (HeckeMaps.torsionLocal_of_glue (moduliObjectBaseChange_of_homBaseChange bc bh) gl lc) lc en rc) fe gl lc en rc
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels.HeckeMaps
open AbS
variable {T : Type} [CommRing T] {g : ℕ}

theorem exists_finite_etale_torsion_subscheme (X : AbS T g) {N : ℕ} (hN : 0 < N) (hu : IsUnit (N : T)) :
    ∃ (B : SmallScheme₄) (b : B ⟶ Sp T) (ι : X.Pt b), IsFinite b ∧ Etale b ∧ Mono ι.1 ∧
      ∀ (E : SmallScheme₄) (t : E ⟶ Sp T) (y : X.Pt t), N • y = 0 ↔ ∃ z : E ⟶ B, z ≫ ι.1 = y.1 := by
  obtain ⟨B, _, _, _, _, ι, h1, _, h2⟩ :=
    X.bundle.exists_finite_etale_isClosedImmersion_nsmul_eq_one_iff_of_isUnit X.L X.comm g X.dim N hN hu
  refine ⟨Sp B, spm (algebraMap T B), ⟨ι, h1⟩, ?_, ?_, inferInstance, fun E t y => h2 E t y⟩
  · exact (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)
  · exact (HasRingHomProperty.Spec_iff (P := @Etale)).2 (RingHom.etale_algebraMap.2 inferInstance)

theorem tup (X : AbS T g) {N : ℕ} (hN : 0 < N) (hu : IsUnit (N : T)) (n : ℕ) :
    ∃ (P : SmallScheme₄) (ρ : P ⟶ Sp T) (q : Fin n → X.Pt ρ), IsFinite ρ ∧ Etale ρ ∧ (∀ j, N • q j = 0) ∧
      (∀ (E : SmallScheme₄) (t : E ⟶ Sp T) (y : Fin n → X.Pt t), (∀ j, N • y j = 0) →
        ∃ z : E ⟶ P, z ≫ ρ = t ∧ ∀ j, z ≫ (q j).1 = (y j).1) ∧
      ∀ (E : SmallScheme₄) (z z' : E ⟶ P), z ≫ ρ = z' ≫ ρ → (∀ j, z ≫ (q j).1 = z' ≫ (q j).1) → z = z' := by
  induction n with
  | zero =>
    exact ⟨Sp T, 𝟙 _, Fin.elim0, inferInstance, inferInstance, fun j => j.elim0,
      fun E t y _ => ⟨t, Category.comp_id _, fun j => j.elim0⟩,
      fun E z z' h _ => by simpa using h⟩
  | succ n ih =>
    obtain ⟨P, ρ, q, hf, he, ht, hex, hun⟩ := ih
    obtain ⟨B, b, ι, hfb, heb, hm, hb⟩ := exists_finite_etale_torsion_subscheme X hN hu
    have hc : pullback.snd ρ b ≫ b = pullback.fst ρ b ≫ ρ := pullback.condition.symm
    let q' : Fin (n + 1) → X.Pt (pullback.fst ρ b ≫ ρ) :=
      Fin.cons (Pt.res X (pullback.snd ρ b) hc ι) (fun j => Pt.res X (pullback.fst ρ b) rfl (q j))
    have hι : N • ι = 0 := by
      refine (hb B b ι).2 ⟨𝟙 _, Category.id_comp _⟩
    refine ⟨pullback ρ b, pullback.fst ρ b ≫ ρ, q', inferInstance, inferInstance, fun j => ?_,
      fun E t y hy => ?_, fun E z z' h hq => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp only [q', Fin.cons_zero]; rw [← map_nsmul, hι, map_zero]
      · simp only [q', Fin.cons_succ]; rw [← map_nsmul, ht, map_zero]
    · obtain ⟨z₀, h1, h2⟩ := hex E t (fun j => y j.succ) (fun j => hy _)
      obtain ⟨w, hw⟩ := (hb E t (y 0)).1 (hy 0)
      have hwb : w ≫ b = t := by
        rw [← ι.2, ← Category.assoc, hw, (y 0).2]
      refine ⟨pullback.lift z₀ w (by rw [h1, hwb]), by rw [pullback.lift_fst_assoc, h1], fun j => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [q', Fin.cons_zero, Pt.res_val, pullback.lift_snd_assoc, hw]
      · simp only [q', Fin.cons_succ, Pt.res_val, pullback.lift_fst_assoc, h2]
    · apply pullback.hom_ext
      · refine hun E _ _ (by simpa only [Category.assoc] using h) fun j => ?_
        have := hq j.succ
        simpa only [q', Fin.cons_succ, Pt.res_val, Category.assoc] using this
      · rw [← cancel_mono ι.1]
        have := hq 0
        simpa only [q', Fin.cons_zero, Pt.res_val, Category.assoc] using this

theorem exists_affine_representing_tuples (X : AbS T g) {N : ℕ} (hN : 0 < N) (hu : IsUnit (N : T)) (n : ℕ) :
    ∃ (C : Type) (_ : CommRing C) (φ : T →+* C) (q : Fin n → X.Pt (spm φ)), IsFinite (spm φ) ∧
      Etale (spm φ) ∧ (∀ j, N • q j = 0) ∧
      (∀ (E : SmallScheme₄) (t : E ⟶ Sp T) (y : Fin n → X.Pt t), (∀ j, N • y j = 0) →
        ∃ z : E ⟶ Sp C, z ≫ spm φ = t ∧ ∀ j, z ≫ (q j).1 = (y j).1) ∧
      ∀ (E : SmallScheme₄) (z z' : E ⟶ Sp C), z ≫ spm φ = z' ≫ spm φ → (∀ j, z ≫ (q j).1 = z' ≫ (q j).1) →
        z = z' := by
  obtain ⟨P, ρ, q, hf, he, ht, hex, hun⟩ := tup X hN hu n
  have : IsAffine P := isAffine_of_isAffineHom ρ
  obtain ⟨C, _, ⟨e⟩⟩ := Md.aff_iso P
  obtain ⟨φ, hφ⟩ := Md.exists_specMap_eq (e.hom ≫ ρ)
  refine ⟨C, inferInstance, φ, fun j => Pt.res X e.hom hφ.symm (q j), ?_, ?_, fun j => ?_,
    fun E t y hy => ?_, fun E z z' h hq => ?_⟩
  · rw [hφ]; infer_instance
  · rw [hφ]; infer_instance
  · rw [← map_nsmul, ht, map_zero]
  · obtain ⟨z, h1, h2⟩ := hex E t y hy
    refine ⟨z ≫ e.inv, by rw [hφ]; simpa using h1, fun j => ?_⟩
    simpa only [Pt.res_val, Category.assoc, Iso.inv_hom_id_assoc] using h2 j
  · rw [hφ] at h
    rw [← cancel_mono e.hom]
    refine hun E _ _ (by simpa only [Category.assoc] using h) fun j => ?_
    simpa only [Pt.res_val, Category.assoc] using hq j
end UnitaryShimuraModels.HeckeMaps
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels.HeckeMaps
open AbS Md
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {T C E : Type} [CommRing T] [CommRing C]
  [CommRing E]

def add {i : Lev D} (M : ℕ) (hM : 0 < M) (v : NaiveModuliObject₂ i T) (q : Fin (2 * D.g) → v.X.Pt (𝟙 _))
    (hq : ∀ j, (i.m * M) • q j = 0) : NaiveModuliObject₂ (i.full M hM) T where
  u := v.u
  theta := v.theta
  ι := v.ι
  nrm := v.nrm
  ros := v.ros
  Q := Fin.append v.Q q
  Q_tors s := by
    refine Fin.addCases (fun a => ?_) (fun j => ?_) s
    · rw [Fin.append_left]
      show (i.m * M) • v.Q a = 0
      rw [mul_comm, mul_smul, v.Q_tors, smul_zero]
    · rw [Fin.append_right]
      exact hq j

theorem add_new {i : Lev D} {M : ℕ} {hM : 0 < M} (v : NaiveModuliObject₂ i T) (q : Fin (2 * D.g) → v.X.Pt (𝟙 _)) (hq) (j) :
    ((add M hM v q hq).Q (Fin.natAdd i.r j)).1 = (q j).1 :=
  congrArg Subtype.val (Fin.append_right _ _ _)

theorem add_point_castAdd₂ {i : Lev D} {M : ℕ} {hM : 0 < M} (v : NaiveModuliObject₂ i T) (q : Fin (2 * D.g) → v.X.Pt (𝟙 _)) (hq) (a) :
    ((add M hM v q hq).Q (Fin.castAdd (2 * D.g) a)).1 = (v.Q a).1 :=
  congrArg Subtype.val (Fin.append_left _ _ _)

theorem localBaseChange_of_baseChange {l : Lev D} {φ : T →+* C} {u : NaiveModuliObject₂ l T} {u' : NaiveModuliObject₂ l C} {a : u'.X.A ⟶ u.X.A}
    (h : u.IsNaiveObjectBaseChange₂ φ u' a) : NaiveObjectLocalBaseChange φ u u' a :=
  ⟨⟨h.1, PolarisedLocalBaseChange.picClass_sub_mem_of_pullback_iso h.2.2.1, h.2.2.2.1⟩, h.2.1, h.2.2.2.2⟩

theorem localBaseChange_cancel {l : Lev D} {φ : T →+* C} {ψ : C →+* E} {χ : T →+* E} {u : NaiveModuliObject₂ l T} {u' : NaiveModuliObject₂ l C}
    {u'' : NaiveModuliObject₂ l E} {a : u'.X.A ⟶ u.X.A} {κ : u''.X.A ⟶ u.X.A} (h : NaiveObjectLocalBaseChange φ u u' a) (h' : NaiveObjectLocalBaseChange χ u u'' κ)
    (e : ψ.comp φ = χ) : ∃ b, b ≫ a = κ ∧ NaiveObjectLocalBaseChange ψ u' u'' b := by
  obtain ⟨b, h1, hb⟩ := h.b.cancel h'.b e
  refine ⟨b, h1, hb, fun c => ?_, fun s => ?_⟩
  · apply h.b.bc.pb.hom_ext
    · rw [Category.assoc, h1, h'.ι, Category.assoc, h.ι, ← Category.assoc, h1]
    · rw [Category.assoc, Category.assoc, Hom.over (End.h (u'.ι c)), hb.bc.pb.w, ← Category.assoc,
        Hom.over (End.h (u''.ι c)), ← hb.bc.pb.w]
  · apply h.b.bc.pb.hom_ext
    · rw [Category.assoc, h1, h'.Q, Category.assoc, h.Q, ← e, specMap_ringHom_comp₂, Category.assoc]
    · rw [Category.assoc, hb.bc.pb.w, ← Category.assoc, (u''.Q s).2, Category.assoc, (u'.Q s).2]
      simp

theorem localBaseChange_forget {i : Lev D} {M : ℕ} {hM : 0 < M} {φ : T →+* C} {u : NaiveModuliObject₂ (i.full M hM) T}
    {u' : NaiveModuliObject₂ (i.full M hM) C} {a : u'.X.A ⟶ u.X.A} (h h') (b : NaiveObjectLocalBaseChange φ u u' a) :
    NaiveObjectLocalBaseChange φ (forget u h) (forget u' h') a :=
  ⟨b.b, b.ι, fun _ => b.Q _⟩

variable {K : Type} [Field K] [CharZero K] {s₀ : 𝓞 k →+* K} {i : Lev D} {M : ℕ} {hM : 0 < M}

theorem exists_lift_localBaseChange_add {φ : T →+* C} {v : NaiveModuliObject₂ i T} {vC : NaiveModuliObject₂ i C} {gC : vC.X.A ⟶ v.X.A} (hC : NaiveObjectLocalBaseChange φ v vC gC)
    (q : Fin (2 * D.g) → vC.X.Pt (𝟙 _)) (hq : ∀ j, (i.m * M) • q j = 0)
    {e : T →+* E}
    (ex : ∀ y : Fin (2 * D.g) → v.X.Pt (spm e), (∀ j, (i.m * M) • y j = 0) →
      ∃ ζ : C →+* E, ζ.comp φ = e ∧ ∀ j, spm ζ ≫ (q j).1 ≫ gC = (y j).1)
    (u : NaiveModuliObject₂ (i.full M hM) E) (h) {κ : u.X.A ⟶ v.X.A} (hκ : NaiveObjectLocalBaseChange e v (forget u h) κ) :
    ∃ ζ : C →+* E, ζ.comp φ = e ∧ ∃ b, NaiveObjectLocalBaseChange ζ (add M hM vC q hq) u b := by
  let y : Fin (2 * D.g) → v.X.Pt (spm e) := fun j =>
    Obj.pu hκ.b.bc (𝟙 _) (spm e) (Category.id_comp _) (u.Q (Fin.natAdd i.r j))
  have hy : ∀ j, (i.m * M) • y j = 0 := fun j => by
    show (i.m * M) • Obj.pu hκ.b.bc (𝟙 _) (spm e) (Category.id_comp _) (u.Q (Fin.natAdd i.r j)) = 0
    rw [← map_nsmul]
    have := u.Q_tors (Fin.natAdd i.r j)
    erw [this, map_zero]
  obtain ⟨ζ, h1, h2⟩ := ex y hy
  obtain ⟨b, hb1, hb⟩ := localBaseChange_cancel hC hκ h1
  refine ⟨ζ, h1, b, hb.b, hb.ι, fun s => ?_⟩
  refine Fin.addCases (fun a => ?_) (fun j => ?_) s
  · exact (hb.Q a).trans (congrArg (spm ζ ≫ ·) (add_point_castAdd₂ vC q hq a).symm)
  · refine Eq.trans ?_ (congrArg (spm ζ ≫ ·) (add_new vC q hq j).symm)
    let x : Sp E ⟶ u.X.A := (u.Q (Fin.natAdd i.r j)).1
    let b' : u.X.A ⟶ vC.X.A := b
    have hx : x ≫ u.X.f = 𝟙 _ := (u.Q (Fin.natAdd i.r j)).2
    have hw : b' ≫ vC.X.f = u.X.f ≫ spm ζ := hb.b.bc.pb.w
    have hb1' : b' ≫ gC = κ := hb1
    show x ≫ b' = spm ζ ≫ (q j).1
    apply hC.b.bc.pb.hom_ext
    · rw [Category.assoc, hb1', Category.assoc, h2 j]
      rfl
    · show (x ≫ b') ≫ vC.X.f = (spm ζ ≫ (q j).1) ≫ vC.X.f
      have hq' : (q j).1 ≫ vC.X.f = 𝟙 _ := (q j).2
      rw [Category.assoc, hw, ← Category.assoc, hx, Category.assoc, hq']
      simp

theorem point_comp_of_localBaseChange (ob : ModuliObjectBaseChange) (S : Sh (i.full M hM) s₀) {s : K →+* C} {ζ : C →+* E}
    {uC : NaiveModuliObject₂ (i.full M hM) C} {u : NaiveModuliObject₂ (i.full M hM) E} {b : u.X.A ⟶ uC.X.A} (h : NaiveObjectLocalBaseChange ζ uC u b) :
    S.pt (ζ.comp s) u = spm ζ ≫ S.pt s uC := by
  obtain ⟨u₁, g₁, b₁⟩ := (ob k D C E ζ).1 _ uC
  obtain ⟨θ, -, hθ⟩ := localBaseChange_cancel (ψ := RingHom.id _) h (localBaseChange_of_baseChange b₁) (RingHom.id_comp _)
  rw [← S.pt_bc s ζ uC u₁ g₁ b₁]
  exact ((S.pt_iff _ u₁ u).2 (NaiveObjectLocalBaseChange.iso_iff.2 ⟨θ, hθ⟩)).symm

theorem inj_pt (ob : ModuliObjectBaseChange) (S : Sh (i.full M hM) s₀) {φ : T →+* C} {v : NaiveModuliObject₂ i T} {vC : NaiveModuliObject₂ i C}
    {gC : vC.X.A ⟶ v.X.A} (hC : NaiveObjectLocalBaseChange φ v vC gC) (q : Fin (2 * D.g) → vC.X.Pt (𝟙 _))
    (hq : ∀ j, (i.m * M) • q j = 0) (s : K →+* C) (hn : IsUnit (i.n : E)) (ζ₁ ζ₂ : C →+* E)
    (e₁ : ζ₁.comp φ = ζ₂.comp φ) (es : ζ₂.comp s = ζ₁.comp s)
    (hp : spm ζ₁ ≫ S.pt s (add M hM vC q hq) = spm ζ₂ ≫ S.pt s (add M hM vC q hq)) (j) :
    spm ζ₁ ≫ (q j).1 ≫ gC = spm ζ₂ ≫ (q j).1 ≫ gC := by
  obtain ⟨u₁, g₁, b₁⟩ := (ob k D C E ζ₁).1 _ (add M hM vC q hq)
  obtain ⟨u₂, g₂, b₂⟩ := (ob k D C E ζ₂).1 _ (add M hM vC q hq)
  have n₁ := localBaseChange_of_baseChange b₁
  have n₂ := localBaseChange_of_baseChange b₂
  have p₁ := S.pt_bc s ζ₁ _ u₁ g₁ b₁
  have p₂ := S.pt_bc s ζ₂ _ u₂ g₂ b₂
  rw [es] at p₂
  have iso : u₁.Iso u₂ := (S.pt_iff _ u₁ u₂).1 (p₁.trans (hp.trans p₂.symm))
  obtain ⟨θ, nθ⟩ := NaiveObjectLocalBaseChange.iso_iff.1 iso
  have A₁ : PolarisedLocalBaseChange (ζ₁.comp φ) v.u u₁.u (g₁ ≫ gC) := hC.b.comp n₁.b rfl
  have A₂ : PolarisedLocalBaseChange (ζ₁.comp φ) v.u u₂.u (g₂ ≫ gC) := hC.b.comp n₂.b e₁.symm
  have A₃ : PolarisedLocalBaseChange (ζ₁.comp φ) v.u u₁.u (θ ≫ g₂ ≫ gC) := A₂.comp nθ.b (RingHom.id_comp _)
  have heq := PolarisedLocalBaseChange.uniq i.hn hn A₁ A₃
  have c₁ := n₁.Q (Fin.natAdd i.r j)
  have c₂ := n₂.Q (Fin.natAdd i.r j)
  have c₃ := nθ.Q (Fin.natAdd i.r j)
  have c₁' : (u₁.Q (Fin.natAdd i.r j)).1 ≫ g₁ = spm ζ₁ ≫ (q j).1 :=
    c₁.trans (congrArg (spm ζ₁ ≫ ·) (add_new vC q hq j))
  have c₂' : (u₂.Q (Fin.natAdd i.r j)).1 ≫ g₂ = spm ζ₂ ≫ (q j).1 :=
    c₂.trans (congrArg (spm ζ₂ ≫ ·) (add_new vC q hq j))
  rw [specMap_ringHom_id₆, Category.id_comp] at c₃
  let x₁ : Sp E ⟶ u₁.X.A := (u₁.Q (Fin.natAdd i.r j)).1
  let x₂ : Sp E ⟶ u₂.X.A := (u₂.Q (Fin.natAdd i.r j)).1
  let g₁' : u₁.X.A ⟶ vC.X.A := g₁
  let g₂' : u₂.X.A ⟶ vC.X.A := g₂
  let qq : Sp E ⟶ vC.X.A := spm ζ₁ ≫ (q j).1
  calc spm ζ₁ ≫ (q j).1 ≫ gC = (x₁ ≫ g₁') ≫ gC := by
        rw [← Category.assoc]; exact congrArg (· ≫ gC) c₁'.symm
    _ = x₁ ≫ g₁' ≫ gC := Category.assoc _ _ _
    _ = x₁ ≫ θ ≫ g₂' ≫ gC := congrArg (x₁ ≫ ·) heq
    _ = (x₁ ≫ θ) ≫ g₂' ≫ gC := (Category.assoc _ _ _).symm
    _ = x₂ ≫ g₂' ≫ gC := congrArg (· ≫ g₂' ≫ gC) c₃
    _ = (x₂ ≫ g₂') ≫ gC := (Category.assoc _ _ _).symm
    _ = spm ζ₂ ≫ (q j).1 ≫ gC := by
        rw [← Category.assoc (spm ζ₂)]; exact congrArg (· ≫ gC) c₂'
end UnitaryShimuraModels.HeckeMaps
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels.HeckeMaps
open AbS Md
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {T C E : Type} [CommRing T] [CommRing C]
  [CommRing E] {K : Type} [Field K] [CharZero K] {s₀ : 𝓞 k →+* K} {i : Lev D} {M : ℕ} {hM : 0 < M}

theorem lift_red {l : Lev D} (S : Sh l s₀) {Z : SmallScheme₄} [IsReduced Z] (f : Z ⟶ S.M)
    (h : Set.range f.base ⊆ Set.range S.c.base) : ∃ g : Z ⟶ S.X, g ≫ S.c = f := by
  have := S.cl
  have : Surjective (pullback.snd S.c f) := ⟨fun z => by
    have hz : z ∈ Set.range (pullback.snd S.c f).base := by
      rw [Scheme.Pullback.range_snd]
      exact h ⟨z, rfl⟩
    exact hz⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd S.c f)
  exact ⟨inv (pullback.snd S.c f) ≫ pullback.fst S.c f, by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

theorem torsion_nsmul_add_point_castAdd_eq_zero₂ {v : NaiveModuliObject₂ i T} {q : Fin (2 * D.g) → v.X.Pt (𝟙 _)} (hq : ∀ j, (i.m * M) • q j = 0)
    (r : Fin i.r) : i.m • (add M hM v q hq).Q (Fin.castAdd (2 * D.g) r) = 0 := by
  have e : (add M hM v q hq).Q (Fin.castAdd (2 * D.g) r) = v.Q r := Fin.append_left _ _ _
  rw [e]
  exact v.Q_tors r

theorem forget_add_iso {v : NaiveModuliObject₂ i T} {q : Fin (2 * D.g) → v.X.Pt (𝟙 _)} (hq : ∀ j, (i.m * M) • q j = 0) (h) :
    (forget (add M hM v q hq) h).Iso v :=
  NaiveObjectLocalBaseChange.iso_iff.2 ⟨𝟙 v.X.A, (NaiveObjectLocalBaseChange.refl v).b, (NaiveObjectLocalBaseChange.refl v).ι, fun s =>
    (congrArg (· ≫ 𝟙 v.X.A) (add_point_castAdd₂ v q hq s)).trans ((NaiveObjectLocalBaseChange.refl v).Q s)⟩

theorem point_forget_eq (S' : Sh i s₀) {s : K →+* T} {φ : T →+* C} {v : NaiveModuliObject₂ i T} {vC : NaiveModuliObject₂ i C}
    {gC : vC.X.A ⟶ v.X.A} (bC : v.IsNaiveObjectBaseChange₂ φ vC gC) (q : Fin (2 * D.g) → vC.X.Pt (𝟙 _))
    (hq : ∀ j, (i.m * M) • q j = 0) {ψ : C →+* E} {u₁ : NaiveModuliObject₂ (i.full M hM) E}
    {g₁ : u₁.X.A ⟶ (add M hM vC q hq).X.A} (b₁ : (add M hM vC q hq).IsNaiveObjectBaseChange₂ ψ u₁ g₁) (h) :
    S'.pt (ψ.comp (φ.comp s)) (forget u₁ h) = spm ψ ≫ spm φ ≫ S'.pt s v := by
  have b' := baseChange_forget₃ (torsion_nsmul_add_point_castAdd_eq_zero₂ hq) h b₁
  exact (S'.pt_bc (φ.comp s) ψ (forget (add M hM vC q hq) (torsion_nsmul_add_point_castAdd_eq_zero₂ hq)) _ g₁ b').trans
    (congrArg (spm ψ ≫ ·) (((S'.pt_iff _ _ _).2 (forget_add_iso hq _)).trans (S'.pt_bc s φ v vC gC bC)))

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

theorem pt_W (ob : ModuliObjectBaseChange) (lc : LevelStructureCalculus) (rc : RelCalc) {S : Sh (i.full M hM) s₀} {S' : Sh i s₀}
    (hs₀ : Function.Injective s₀) {a : S.X ⟶ S'.X} (ha : IsHeckeMap₂ S S' 1 a) {s : K →+* T} {φ : T →+* C}
    {v : NaiveModuliObject₂ i T} {vC : NaiveModuliObject₂ i C} {gC : vC.X.A ⟶ v.X.A} (bC : v.IsNaiveObjectBaseChange₂ φ vC gC)
    (q : Fin (2 * D.g) → vC.X.Pt (𝟙 _)) (hq : ∀ j, (i.m * M) • q j = 0) (x : Sp Ω ⟶ S.X) (ψ : C →+* Ω)
    (hx : x ≫ S.c = spm ψ ≫ S.pt (φ.comp s) (add M hM vC q hq)) :
    x ≫ a ≫ S'.c = spm ψ ≫ spm φ ≫ S'.pt s v := by
  obtain ⟨u₁, g₁, b₁⟩ := (ob k D C Ω ψ).1 _ (add M hM vC q hq)
  have p₁ := S.pt_bc (φ.comp s) ψ _ u₁ g₁ b₁
  have hxf : x ≫ S.f = spm (ψ.comp (φ.comp s)) := by
    show x ≫ S.c ≫ S.π = _
    rw [← Category.assoc, hx, ← p₁, S.pt_over]
  obtain ⟨u', p, hu', hp⟩ := pts S hs₀ lc _ x hxf
  have e₁ : S.pt _ u' = S.pt _ u₁ := hu'.trans (hx.trans p₁.symm)
  have iso : u'.Iso u₁ := (S.pt_iff _ u' u₁).1 e₁
  have iso₂ : u₁.Iso u' := (S.pt_iff _ u₁ u').1 e₁.symm
  have h' := torsion_nsmul_eq_zero_of_level hp
  have h₁ : ∀ r, i.m • u₁.Q (Fin.castAdd _ r) = 0 := fun r => tors_iso iso₂ _ (h' r)
  have e := ha.2 Ω _ p p u' (forget u' h') x ((rc k D Ω _).1 p) hp (level_forget h' hp) hu'.symm
  rw [e, (S'.pt_iff _ _ _).2 (iso_forget h' h₁ iso)]
  exact point_forget_eq S' bC q hq b₁ h₁

theorem pt_S (ob : ModuliObjectBaseChange) (lc : LevelStructureCalculus) (rc : RelCalc) {S : Sh (i.full M hM) s₀} {S' : Sh i s₀}
    (hs₀ : Function.Injective s₀) {a : S.X ⟶ S'.X} (ha : IsHeckeMap₂ S S' 1 a) {s : K →+* T} {φ : T →+* C}
    {v : NaiveModuliObject₂ i T} {vC : NaiveModuliObject₂ i C} {gC : vC.X.A ⟶ v.X.A} (bC : v.IsNaiveObjectBaseChange₂ φ vC gC)
    (q : Fin (2 * D.g) → vC.X.Pt (𝟙 _)) (hq : ∀ j, (i.m * M) • q j = 0) {w : Sp T ⟶ S'.X}
    (hv : S'.pt s v = w ≫ S'.c) (e : T →+* Ω)
    (ex : ∀ y : Fin (2 * D.g) → v.X.Pt (spm e), (∀ j, (i.m * M) • y j = 0) →
      ∃ ζ : C →+* Ω, ζ.comp φ = e ∧ ∀ j, spm ζ ≫ (q j).1 ≫ gC = (y j).1)
    (x : Sp Ω ⟶ S.X) (hx : x ≫ S.f = spm (e.comp s)) (hw : x ≫ a = spm e ≫ w) :
    ∃ ζ : C →+* Ω, ζ.comp φ = e ∧ x ≫ S.c = spm ζ ≫ S.pt (φ.comp s) (add M hM vC q hq) := by
  obtain ⟨u, p, hu, hp⟩ := pts S hs₀ lc _ x hx
  have h := torsion_nsmul_eq_zero_of_level hp
  have E1 := ha.2 Ω _ p p u (forget u h) x ((rc k D Ω _).1 p) hp (level_forget h hp) hu.symm
  obtain ⟨vΩ, gΩ, bΩ⟩ := (ob k D T Ω e).1 i v
  have E2 := S'.pt_bc s e v vΩ gΩ bΩ
  have iso : (forget u h).Iso vΩ := (S'.pt_iff _ _ _).1 (by
    rw [← E1, E2, hv, ← Category.assoc, hw, Category.assoc])
  obtain ⟨θ, nθ⟩ := NaiveObjectLocalBaseChange.iso_iff.1 iso
  have hκ := (localBaseChange_of_baseChange bΩ).comp nθ (RingHom.id_comp _)
  obtain ⟨ζ, h1, b, hb⟩ := exists_lift_localBaseChange_add (localBaseChange_of_baseChange bC) q hq ex u h hκ
  refine ⟨ζ, h1, ?_⟩
  have := point_comp_of_localBaseChange ob S (s := φ.comp s) hb
  rw [← this, ← hu]
  congr 1
  rw [← h1]
  rfl

theorem pt_mono (ob : ModuliObjectBaseChange) (S : Sh (i.full M hM) s₀) {s : K →+* T} {φ : T →+* C} {v : NaiveModuliObject₂ i T}
    {vC : NaiveModuliObject₂ i C} {gC : vC.X.A ⟶ v.X.A} (bC : v.IsNaiveObjectBaseChange₂ φ vC gC) (q : Fin (2 * D.g) → vC.X.Pt (𝟙 _))
    (hq : ∀ j, (i.m * M) • q j = 0)
    (hun : ∀ (W : SmallScheme₄) (z z' : W ⟶ Sp C), z ≫ spm φ = z' ≫ spm φ →
      (∀ j, z ≫ (q j).1 ≫ gC = z' ≫ (q j).1 ≫ gC) → z = z')
    {W : SmallScheme₄} (z₁ z₂ : W ⟶ Sp C) (h₁ : z₁ ≫ spm φ = z₂ ≫ spm φ)
    (h₂ : z₁ ≫ S.pt (φ.comp s) (add M hM vC q hq) = z₂ ≫ S.pt (φ.comp s) (add M hM vC q hq)) : z₁ = z₂ := by
  refine GenericFibreUniqueness.ext_aff fun B _ r => ?_
  obtain ⟨ζ₁, hζ₁⟩ := exists_specMap_eq (r ≫ z₁)
  obtain ⟨ζ₂, hζ₂⟩ := exists_specMap_eq (r ≫ z₂)
  have e₁ : ζ₁.comp φ = ζ₂.comp φ := eq_of_specMap_eq₄ (by
    rw [specMap_ringHom_comp₂, specMap_ringHom_comp₂, hζ₁, hζ₂, Category.assoc, Category.assoc, h₁])
  have es : ζ₂.comp (φ.comp s) = ζ₁.comp (φ.comp s) := by
    rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, e₁]
  have hn : IsUnit (i.n : B) := by
    have hK : IsUnit (i.n : K) := (Nat.cast_ne_zero.2 (by have := i.hn; omega)).isUnit
    simpa using hK.map (ζ₁.comp (φ.comp s))
  have := inj_pt ob S (localBaseChange_of_baseChange bC) q hq (φ.comp s) hn ζ₁ ζ₂ e₁ es (by
    rw [hζ₁, hζ₂, Category.assoc, Category.assoc, h₂])
  rw [← hζ₁, ← hζ₂]
  exact hun _ _ _ (by rw [hζ₁, hζ₂, Category.assoc, Category.assoc, h₁]) this
end UnitaryShimuraModels.HeckeMaps
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace HeckeMaps
open AbS Md
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {T : Type} [CommRing T]
  {K : Type} [Field K] [CharZero K] {s₀ : 𝓞 k →+* K} {i : Lev D} {M : ℕ} {hM : 0 < M}

theorem isFinite_etale_pullback_heckeMap (ob : ModuliObjectBaseChange) (gl : Glue) (lc : LevelStructureCalculus) (rc : RelCalc) {S : Sh (i.full M hM) s₀}
    {S' : Sh i s₀} (hs₀ : Function.Injective s₀) {a : S.X ⟶ S'.X} (ha : IsHeckeMap₂ S S' 1 a)
    (w : Sp T ⟶ S'.X) (hw : IsOpenImmersion w) :
    IsFinite (pullback.snd a w) ∧ Etale (pullback.snd a w) := by
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let σ := algebraMap K Ω
  obtain ⟨h1, h1'⟩ := shimuraModel_locallyOfFiniteType_isSeparated₂ S
  obtain ⟨h2, h3⟩ := shimuraModel_locallyOfFiniteType_isSeparated₂ S'
  have := S.red
  have := S'.red
  have := S.cl
  have := S'.cl
  have := mono_c S
  have := mono_c S'
  have : IsLocallyNoetherian S'.X := noeth S'.f
  obtain ⟨s, hs⟩ := Hf.exists_ringHom_spm_eq (w ≫ S'.f)
  obtain ⟨v, hv⟩ := S'.pt_surj s (w ≫ S'.c) (by rw [Category.assoc]; exact hs.symm)
  have hN : 0 < i.m * M := Nat.mul_pos i.hm hM
  have hNu : IsUnit ((i.m * M : ℕ) : T) := by
    have hK : IsUnit ((i.m * M : ℕ) : K) := (Nat.cast_ne_zero.2 hN.ne').isUnit
    simpa using hK.map s
  obtain ⟨C, _, φ, qt, hfin, het, htq, hex, hun⟩ := exists_affine_representing_tuples v.X hN hNu (2 * D.g)
  obtain ⟨vC, gC, bC⟩ := (ob k D T C φ).1 i v
  have nC := localBaseChange_of_baseChange bC
  choose q hq0 using fun j => Obj.exists_pu_eq nC.b.bc (𝟙 _) (spm φ) (Category.id_comp _) (qt j)
  have hq : ∀ j, (i.m * M) • q j = 0 := fun j => Obj.pushforwardPoint_injective nC.b.bc _ _ (Category.id_comp _) (by
    rw [map_nsmul, hq0, htq, map_zero])
  have hqv : ∀ j, (q j).1 ≫ gC = (qt j).1 := fun j => congrArg Subtype.val (hq0 j)
  have EX : ∀ {E : Type} [CommRing E] (e : T →+* E) (y : Fin (2 * D.g) → v.X.Pt (spm e)),
      (∀ j, (i.m * M) • y j = 0) →
      ∃ ζ : C →+* E, ζ.comp φ = e ∧ ∀ j, spm ζ ≫ (q j).1 ≫ gC = (y j).1 := fun {E} _ e y hy => by
    obtain ⟨z, hz1, hz2⟩ := hex (Sp E) (spm e) y hy
    obtain ⟨ζ, rfl⟩ := exists_specMap_eq z
    refine ⟨ζ, eq_of_specMap_eq₄ (by rw [specMap_ringHom_comp₂, hz1]), fun j => ?_⟩
    rw [hqv, hz2]
  have UN : ∀ (W : SmallScheme₄) (z z' : W ⟶ Sp C), z ≫ spm φ = z' ≫ spm φ →
      (∀ j, z ≫ (q j).1 ≫ gC = z' ≫ (q j).1 ≫ gC) → z = z' := fun W z z' h h' =>
    hun W z z' h fun j => by simpa only [hqv] using h' j
  let uC := add M hM vC q hq
  let cC := S.pt (φ.comp s) uC
  have : IsReduced (Sp T) := isReduced_of_isOpenImmersion w
  have : IsLocallyNoetherian (Sp T) := isLocallyNoetherian_of_isOpenImmersion w
  have : IsReduced (Sp C) := isReduced_of_etale (spm φ)
  obtain ⟨U, hU⟩ := S.opn
  have hU' : ∀ x : S.M, x ∈ U ↔ x ∈ Set.range S.c.base := fun x =>
    hU x (Ideal.eq_bot_of_prime _)
  let Z : (Sp C).Opens := cC ⁻¹ᵁ U
  have hZc : IsClosed (Set.range Z.ι.base) := by
    have e : Set.range Z.ι.base = cC.base ⁻¹' Set.range S.c.base := by
      rw [Scheme.Opens.range_ι]
      ext x
      exact hU' _
    rw [e]
    exact S.c.isClosedEmbedding.isClosed_range.preimage cC.continuous
  have : IsClosedImmersion Z.ι := IsClosedImmersion.of_isPreimmersion _ hZc
  have : IsReduced (Z : SmallScheme₄) := isReduced_of_isOpenImmersion Z.ι
  let p : (Z : SmallScheme₄) ⟶ Sp T := Z.ι ≫ spm φ
  obtain ⟨g, hg⟩ := lift_red S (Z.ι ≫ cC) (by
    rintro _ ⟨z, rfl⟩
    exact (hU' _).1 z.2)
  have hf : p ≫ w ≫ S'.f = g ≫ S.f := by
    show _ = g ≫ S.c ≫ S.π
    have hcC : cC ≫ S.π = spm (φ.comp s) := S.pt_over _ _
    rw [← hs, ← Category.assoc g, hg, Category.assoc Z.ι cC, hcC, specMap_ringHom_comp₂]
    simp [p]
  have : LocallyOfFiniteType (g ≫ S.f) := by rw [← hf]; infer_instance
  have hW : g ≫ a = p ≫ w := by
    refine (gl K Ω σ (Z : SmallScheme₄) S'.X (g ≫ S.f) S'.f).1 h3 _ _ (by rw [Category.assoc, ha.1])
      (by rw [Category.assoc]; exact hf) fun x hx => ?_
    obtain ⟨ψ, hψ⟩ := exists_specMap_eq (x ≫ Z.ι)
    have := pt_W ob lc rc hs₀ ha bC q hq (x ≫ g) ψ (by
      rw [Category.assoc, hg, ← Category.assoc, hψ])
    rw [← cancel_mono S'.c]
    simp only [Category.assoc] at this ⊢
    rw [this, hv, ← Category.assoc, hψ]
    simp [p]
  let β : (Z : SmallScheme₄) ⟶ pullback a w := pullback.lift g p hW
  have hβ1 : β ≫ pullback.fst a w = g := pullback.lift_fst _ _ _
  have hβ2 : β ≫ pullback.snd a w = p := pullback.lift_snd _ _ _
  have : IsReduced (pullback a w) := isReduced_of_isOpenImmersion (pullback.fst a w)
  have : IsSeparated a := by
    have : IsSeparated (a ≫ S'.f) := by rw [ha.1]; exact h1'
    exact IsSeparated.of_comp a S'.f
  have hp : IsProper β := by
    have : IsProper (β ≫ pullback.snd a w) := by rw [hβ2]; infer_instance
    exact IsProper.of_comp β (pullback.snd a w)
  have hm : Mono β := ⟨fun b₁ b₂ h => by
    rw [← cancel_mono Z.ι]
    refine pt_mono ob S (s := s) bC q hq UN _ _ ?_ ?_
    · have := congrArg (· ≫ pullback.snd a w) h
      simpa only [Category.assoc, hβ2, p] using this
    · have := congrArg (· ≫ pullback.fst a w ≫ S.c) h
      simpa only [Category.assoc, hβ1, reassoc_of% hβ1, hg] using this⟩
  have : LocallyOfFiniteType (β ≫ pullback.fst a w ≫ S.f) := by
    rw [← Category.assoc, hβ1]; infer_instance
  have hiso : IsIso β := by
    refine (gl K Ω σ (pullback a w) (Z : SmallScheme₄) (pullback.fst a w ≫ S.f)
      (β ≫ pullback.fst a w ≫ S.f)).2.2 β rfl hp hm fun y hy => ?_
    obtain ⟨e, he⟩ := exists_specMap_eq (y ≫ pullback.snd a w)
    have hes : e.comp s = σ := eq_of_specMap_eq₄ (by
      rw [specMap_ringHom_comp₂, he, hs, Category.assoc, ← pullback.condition_assoc, ha.1, ← Category.assoc] 
      exact hy)
    obtain ⟨ζ, hζ1, hζ2⟩ := pt_S ob lc rc hs₀ ha bC q hq hv e (EX e) (y ≫ pullback.fst a w)
      (by rw [hes, Category.assoc]; exact hy)
      (by rw [he, Category.assoc, pullback.condition, Category.assoc])
    have hz : Set.range (spm ζ).base ⊆ Set.range Z.ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t, rfl⟩
      refine (hU' _).2 ?_
      refine ⟨(y ≫ pullback.fst a w).base t, ?_⟩
      have := congrArg (fun f : Sp Ω ⟶ S.M => f.base t) hζ2
      simpa [cC, uC] using this
    let z' := IsOpenImmersion.lift Z.ι (spm ζ) hz
    have hz' : z' ≫ Z.ι = spm ζ := IsOpenImmersion.lift_fac _ _ _
    refine ⟨z', ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, hβ1, ← cancel_mono S.c, Category.assoc, Category.assoc, hg, ← Category.assoc, hz',
        ← hζ2, Category.assoc]
    · rw [Category.assoc, hβ2]
      show z' ≫ Z.ι ≫ spm φ = _
      rw [← Category.assoc, hz', ← he, ← hζ1, specMap_ringHom_comp₂]
  have e : pullback.snd a w = inv β ≫ p := by rw [IsIso.eq_inv_comp, hβ2]
  rw [e]
  exact ⟨inferInstance, inferInstance⟩
end HeckeMaps

theorem HeckeMaps.forget_finite_etale₂ (ob : ModuliObjectBaseChange) (gl : Glue) (lc : LevelStructureCalculus) (rc : RelCalc) : HeckeMaps.ForgetFE := by
  intro k _ _ D i M hM K _ _ s₀ S S' hs₀ a ha
  constructor
  · exact IsZariskiLocalAtTarget.of_openCover (P := @IsFinite) S'.X.affineCover fun j =>
      (HeckeMaps.isFinite_etale_pullback_heckeMap ob gl lc rc hs₀ ha (S'.X.affineCover.f j) (S'.X.affineCover.map_prop j)).1
  · exact IsZariskiLocalAtTarget.of_openCover (P := @Etale) S'.X.affineCover fun j =>
      (HeckeMaps.isFinite_etale_pullback_heckeMap ob gl lc rc hs₀ ha (S'.X.affineCover.f j) (S'.X.affineCover.map_prop j)).2

theorem EtFor_pf3 (bc : AbelianSchemeBaseChangeExists) (bh : HomBaseChange) (gl : Glue) (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) : EtFor :=
  EtFor_pf2 (HeckeMaps.forget_finite_etale₂ (moduliObjectBaseChange_of_homBaseChange bc bh) gl lc rc) bc bh gl lc en rc
end UnitaryShimuraModels
end
end
