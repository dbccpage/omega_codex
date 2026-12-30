import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.ForgetfulMapEtale
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs02
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.ModuliSchemeExistence
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.ObjectBaseChange
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS AbelianSchemeBaseChangeExists HomBaseChange Glue Sp spm)
open AbS

theorem Hk.torsLoc_of_objectBaseChange (ob : ObjectBaseChangeCompatibility) (gl : Glue) (lc : LevelStructureCalculus) : Hk.TorsLoc := by
  intro k _ _ D i M hM K _ _ s₀ S hs₀ T _ w hw s u hu r
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := S.red
  have : IsReduced (Sp T) := isReduced_of_isOpenImmersion w
  obtain ⟨h1, -⟩ := Hk.shimuraIntegralModel_finiteType_separated S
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
    obtain ⟨u₁, p, hu₁, hp⟩ := Hk.pts S hs₀ lc (ψ.comp s) (spm ψ ≫ w) (by rw [Category.assoc]; exact hsc)
    have iso : uψ.Iso u₁ := (S.pt_iff _ uψ u₁).1 (by rw [e1, hu₁, Category.assoc])
    have hψ : i.m • uψ.Q q = 0 := Hk.tors_iso iso _ (Hk.torsion_of_levelImage hp r)
    have hh : spm ψ ≫ 𝟙 (Sp T) = spm ψ := Category.comp_id _
    have e2 : Obj.pu hb.1 (𝟙 _) (spm ψ) (Category.id_comp _) (uψ.Q q) = Pt.res u.X (spm ψ) hh (u.Q q) :=
      Subtype.ext (by rw [Obj.pushforwardPoint_val, Pt.res_val]; exact hb.2.2.2.2 q)
    have e3 : Pt.res u.X (spm ψ) hh (i.m • u.Q q) = Pt.res u.X (spm ψ) hh 0 := by
      rw [map_nsmul, ← e2, ← map_nsmul, hψ, map_zero, map_zero]
    have := congrArg Subtype.val e3
    simpa only [Pt.res_val] using this

theorem EtFor_pf2 (fe : Hk.ForgetFE) (bc : AbelianSchemeBaseChangeExists) (bh : HomBaseChange) (gl : Glue) (lc : LevelStructureCalculus) (en : Entry)
    (rc : RelCalc) : EtFor :=
  etale_forget_of_forgetLoc (Hk.ForgetLoc_of (objectBaseChange_of_baseChange bc bh) (Hk.torsLoc_of_objectBaseChange (objectBaseChange_of_baseChange bc bh) gl lc) lc en rc) fe gl lc en rc
end SG

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG.Hk
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeMaps
open AbS Md
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {T C E : Type} [CommRing T] [CommRing C]
  [CommRing E]

def add {i : Lev D} (M : ℕ) (hM : 0 < M) (v : NaiveModuliObject₃ i T) (q : Fin (2 * D.g) → v.X.Pt (𝟙 _))
    (hq : ∀ j, (i.m * M) • q j = 0) : NaiveModuliObject₃ (i.full M hM) T where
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

theorem add_new {i : Lev D} {M : ℕ} {hM : 0 < M} (v : NaiveModuliObject₃ i T) (q : Fin (2 * D.g) → v.X.Pt (𝟙 _)) (hq) (j) :
    ((add M hM v q hq).Q (Fin.natAdd i.r j)).1 = (q j).1 :=
  congrArg Subtype.val (Fin.append_right _ _ _)

theorem add_Q_castAdd {i : Lev D} {M : ℕ} {hM : 0 < M} (v : NaiveModuliObject₃ i T) (q : Fin (2 * D.g) → v.X.Pt (𝟙 _)) (hq) (a) :
    ((add M hM v q hq).Q (Fin.castAdd (2 * D.g) a)).1 = (v.Q a).1 :=
  congrArg Subtype.val (Fin.append_left _ _ _)

theorem nb_of_baseChange₂ {l : Lev D} {φ : T →+* C} {u : NaiveModuliObject₃ l T} {u' : NaiveModuliObject₃ l C} {a : u'.X.A ⟶ u.X.A}
    (h : u.IsNaiveObjectBaseChange₃ φ u' a) : IsNaiveBaseChangeMorphism φ u u' a :=
  ⟨⟨h.1, PolarisedLocalBaseChange.picClass_sub_mem_of_pullback_iso h.2.2.1, h.2.2.2.1⟩, h.2.1, h.2.2.2.2⟩

theorem naiveBaseChange_cancel₂ {l : Lev D} {φ : T →+* C} {ψ : C →+* E} {χ : T →+* E} {u : NaiveModuliObject₃ l T} {u' : NaiveModuliObject₃ l C}
    {u'' : NaiveModuliObject₃ l E} {a : u'.X.A ⟶ u.X.A} {κ : u''.X.A ⟶ u.X.A} (h : IsNaiveBaseChangeMorphism φ u u' a) (h' : IsNaiveBaseChangeMorphism χ u u'' κ)
    (e : ψ.comp φ = χ) : ∃ b, b ≫ a = κ ∧ IsNaiveBaseChangeMorphism ψ u' u'' b := by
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


variable {K : Type} [Field K] [CharZero K] {s₀ : 𝓞 k →+* K} {i : Lev D} {M : ℕ} {hM : 0 < M}

theorem exists_lift_torsionScheme {φ : T →+* C} {v : NaiveModuliObject₃ i T} {vC : NaiveModuliObject₃ i C} {gC : vC.X.A ⟶ v.X.A} (hC : IsNaiveBaseChangeMorphism φ v vC gC)
    (q : Fin (2 * D.g) → vC.X.Pt (𝟙 _)) (hq : ∀ j, (i.m * M) • q j = 0)
    {e : T →+* E}
    (ex : ∀ y : Fin (2 * D.g) → v.X.Pt (spm e), (∀ j, (i.m * M) • y j = 0) →
      ∃ ζ : C →+* E, ζ.comp φ = e ∧ ∀ j, spm ζ ≫ (q j).1 ≫ gC = (y j).1)
    (u : NaiveModuliObject₃ (i.full M hM) E) (h) {κ : u.X.A ⟶ v.X.A} (hκ : IsNaiveBaseChangeMorphism e v (forget u h) κ) :
    ∃ ζ : C →+* E, ζ.comp φ = e ∧ ∃ b, IsNaiveBaseChangeMorphism ζ (add M hM vC q hq) u b := by
  let y : Fin (2 * D.g) → v.X.Pt (spm e) := fun j =>
    Obj.pu hκ.b.bc (𝟙 _) (spm e) (Category.id_comp _) (u.Q (Fin.natAdd i.r j))
  have hy : ∀ j, (i.m * M) • y j = 0 := fun j => by
    show (i.m * M) • Obj.pu hκ.b.bc (𝟙 _) (spm e) (Category.id_comp _) (u.Q (Fin.natAdd i.r j)) = 0
    rw [← map_nsmul]
    have := u.Q_tors (Fin.natAdd i.r j)
    erw [this, map_zero]
  obtain ⟨ζ, h1, h2⟩ := ex y hy
  obtain ⟨b, hb1, hb⟩ := naiveBaseChange_cancel₂ hC hκ h1
  refine ⟨ζ, h1, b, hb.b, hb.ι, fun s => ?_⟩
  refine Fin.addCases (fun a => ?_) (fun j => ?_) s
  · exact (hb.Q a).trans (congrArg (spm ζ ≫ ·) (add_Q_castAdd vC q hq a).symm)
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

theorem pt_comp_of_nb (ob : ObjectBaseChangeCompatibility) (S : Sh (i.full M hM) s₀) {s : K →+* C} {ζ : C →+* E}
    {uC : NaiveModuliObject₃ (i.full M hM) C} {u : NaiveModuliObject₃ (i.full M hM) E} {b : u.X.A ⟶ uC.X.A} (h : IsNaiveBaseChangeMorphism ζ uC u b) :
    S.pt (ζ.comp s) u = spm ζ ≫ S.pt s uC := by
  obtain ⟨u₁, g₁, b₁⟩ := (ob k D C E ζ).1 _ uC
  obtain ⟨θ, -, hθ⟩ := naiveBaseChange_cancel₂ (ψ := RingHom.id _) h (nb_of_baseChange₂ b₁) (RingHom.id_comp _)
  rw [← S.pt_bc s ζ uC u₁ g₁ b₁]
  exact ((S.pt_iff _ u₁ u).2 (IsNaiveBaseChangeMorphism.iso_iff.2 ⟨θ, hθ⟩)).symm

theorem inj_pt (ob : ObjectBaseChangeCompatibility) (S : Sh (i.full M hM) s₀) {φ : T →+* C} {v : NaiveModuliObject₃ i T} {vC : NaiveModuliObject₃ i C}
    {gC : vC.X.A ⟶ v.X.A} (hC : IsNaiveBaseChangeMorphism φ v vC gC) (q : Fin (2 * D.g) → vC.X.Pt (𝟙 _))
    (hq : ∀ j, (i.m * M) • q j = 0) (s : K →+* C) (hn : IsUnit (i.n : E)) (ζ₁ ζ₂ : C →+* E)
    (e₁ : ζ₁.comp φ = ζ₂.comp φ) (es : ζ₂.comp s = ζ₁.comp s)
    (hp : spm ζ₁ ≫ S.pt s (add M hM vC q hq) = spm ζ₂ ≫ S.pt s (add M hM vC q hq)) (j) :
    spm ζ₁ ≫ (q j).1 ≫ gC = spm ζ₂ ≫ (q j).1 ≫ gC := by
  obtain ⟨u₁, g₁, b₁⟩ := (ob k D C E ζ₁).1 _ (add M hM vC q hq)
  obtain ⟨u₂, g₂, b₂⟩ := (ob k D C E ζ₂).1 _ (add M hM vC q hq)
  have n₁ := nb_of_baseChange₂ b₁
  have n₂ := nb_of_baseChange₂ b₂
  have p₁ := S.pt_bc s ζ₁ _ u₁ g₁ b₁
  have p₂ := S.pt_bc s ζ₂ _ u₂ g₂ b₂
  rw [es] at p₂
  have iso : u₁.Iso u₂ := (S.pt_iff _ u₁ u₂).1 (p₁.trans (hp.trans p₂.symm))
  obtain ⟨θ, nθ⟩ := IsNaiveBaseChangeMorphism.iso_iff.1 iso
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
end SG.Hk

end
end
end MiddleDegreeVanishing
