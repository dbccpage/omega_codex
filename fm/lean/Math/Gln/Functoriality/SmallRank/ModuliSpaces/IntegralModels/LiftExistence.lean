import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.Correspondences
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChangeLemmas
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.CountablyManyConjugates
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.PointsWithModels
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.FiniteAlgebras
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.SubgroupBaseChange
section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace IntegralClosureCorrespondence
open AbS Cl Lvc
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {i : Lev D}

theorem lv_of_iso {p : InfiniteLevelPoint₂ D s} {u u' : NaiveModuliObject₂ i Ω} (h : IsImageAtLevel₂ i p u) (e : u.Iso u') : IsImageAtLevel₂ i p u' := by
  obtain ⟨θ, hθ, hl, hp, h1, h2⟩ := h
  obtain ⟨φ, hφ, l, q, a1, a2⟩ := e
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  have hL' : Inv u'.u.pol := u'.u.pol_isInvertible
  have hp' := (lIso_pb_iff_pbc_cl_eq hL (invertible_tensorPower p.inv _)).1 hp
  have q' := (lIso_pb_iff_pbc_cl_eq hL' hL).1 q
  refine ⟨Hom.comp φ θ, by simp only [Hom.comp_m]; infer_instance, ?_, ?_, fun j => ?_, fun r => ?_⟩
  · rw [isOrderLinearHom_iff] at hl l ⊢
    intro b
    simp only [Hom.comp_m, Category.assoc]
    rw [← Category.assoc, hl b, Category.assoc, l b]
  · refine (lIso_pb_iff_pbc_cl_eq hL' (invertible_tensorPower p.inv _)).2 ?_
    rw [Hom.comp_m, ← picPullback_comp, q', hp']
  · have e1 := congrArg (· ≫ Hom.m φ) (h1 j)
    simp only [Category.assoc] at e1
    exact e1.trans ((Category.assoc _ _ _).trans (congrArg (fun t => spm (algebraMap Ω Ω) ≫ t) (a1 j)))
  · have e1 := congrArg (· ≫ Hom.m φ) (h2 r)
    simp only [Category.assoc] at e1
    exact e1.trans ((Category.assoc _ _ _).trans (congrArg (fun t => spm (algebraMap Ω Ω) ≫ t) (a2 r)))

def addTorsionSections {T : Type} [CommRing T] (u : NaiveModuliObject₂ i T) (M : ℕ) (hM : 0 < M) (q : Fin (2 * D.g) → u.X.Pt (𝟙 _))
    (hq : ∀ l, (i.m * M) • q l = 0) : NaiveModuliObject₂ (i.full M hM) T where
  u := u.u
  theta := u.theta
  ι := u.ι
  nrm := u.nrm
  ros := u.ros
  Q := Fin.append u.Q q
  Q_tors := fun s => by
    refine Fin.addCases (fun a => ?_) (fun l => ?_) s
    · rw [Fin.append_left]
      show (i.m * M) • u.Q a = 0
      rw [mul_comm, mul_smul, u.Q_tors, smul_zero]
    · rw [Fin.append_right]; exact hq l

theorem addTorsionSections_castAdd {T : Type} [CommRing T] (u : NaiveModuliObject₂ i T) (M : ℕ) (hM : 0 < M) (q : Fin (2 * D.g) → u.X.Pt (𝟙 _))
    (hq : ∀ l, (i.m * M) • q l = 0) (a : Fin i.r) : ((addTorsionSections u M hM q hq).Q (Fin.castAdd _ a)).1 = (u.Q a).1 := by
  show ((Fin.append u.Q q) (Fin.castAdd _ a)).1 = _
  rw [Fin.append_left]
theorem addTorsionSections_natAdd {T : Type} [CommRing T] (u : NaiveModuliObject₂ i T) (M : ℕ) (hM : 0 < M) (q : Fin (2 * D.g) → u.X.Pt (𝟙 _))
    (hq : ∀ l, (i.m * M) • q l = 0) (l : Fin (2 * D.g)) : ((addTorsionSections u M hM q hq).Q (Fin.natAdd _ l)).1 = (q l).1 := by
  show ((Fin.append u.Q q) (Fin.natAdd _ l)).1 = _
  rw [Fin.append_right]
theorem full_left (M : ℕ) (hM : 0 < M) (a : Fin i.r) : (i.full M hM).x (Fin.castAdd _ a) = i.x a := by
  simp [Lev.full]
theorem full_right (M : ℕ) (hM : 0 < M) (l : Fin (2 * D.g)) :
    (i.full M hM).x (Fin.natAdd _ l) = (M : ℚ)⁻¹ • D.e l := by
  simp [Lev.full]

end IntegralClosureCorrespondence
end UnitaryShimuraModels
end
end
section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace IntegralClosureCorrespondence
open AbS

theorem ext_gen {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω} {X S : SmallScheme₄} (f : X ⟶ S) [IsSeparated f]
    (a b : Sp 𝒪 ⟶ X) (h : a ≫ f = b ≫ f) (hg : spm 𝒪.subtype ≫ a = spm 𝒪.subtype ≫ b) : a = b := by
  haveI : IsDominant (spm 𝒪.subtype) := ⟨by
    have := Hf.dense_of_inj (ι := Unit) (fun _ => Ω) (fun _ => 𝒪.subtype)
      (fun t ht => 𝒪.subtype_injective (by rw [ht (), map_zero]))
    rw [Set.iUnion_const] at this
    exact this⟩
  exact ext_of_isDominant_of_isSeparated f h (spm 𝒪.subtype) hg

variable (c : Ctx) (h : ProjectiveModelSetting c) {B : c.B} {p : c.P} {y : Sp B.O ⟶ h.S.X}

theorem obj_ex (db : ModelUniquenessDescent) (ob : ModuliObjectBaseChange) (bp : PointBaseChange) (bhm : HomBaseChange) (Lm : ℕ) (hLm : 0 < Lm) (hB : B.IsStrictlyHenselianSubring)
    (hov : h.Over B p y) (M : c.M B p) :
    ∃ (U : NaiveModuliObject₂ (h.i.full Lm hLm) c.𝒪) (UΩ : NaiveModuliObject₂ (h.i.full Lm hLm) c.Ω) (uκ : NaiveModuliObject₂ h.i c.κ)
      (qκ : Fin (2 * c.D.g) → uκ.X.Pt (𝟙 _)) (hqκ : ∀ l, (h.i.m * Lm) • qκ l = 0)
      (gΩ : UΩ.X.A ⟶ U.X.A) (gκ : (addTorsionSections uκ Lm hLm qκ hqκ).X.A ⟶ U.X.A)
      (φ : Hom M.v.X (addTorsionSections uκ Lm hLm qκ hqκ).X) (ψ : Hom (addTorsionSections uκ Lm hLm qκ hqκ).X M.v.X),
      h.S.pt ((residue c.𝒪).comp h.r) uκ = spm ((residue c.𝒪).comp B.inc) ≫ y ≫ h.S.c ∧
      U.IsNaiveObjectBaseChange₂ c.𝒪.subtype UΩ gΩ ∧ U.IsNaiveObjectBaseChange₂ (residue c.𝒪) (addTorsionSections uκ Lm hLm qκ hqκ) gκ ∧ IsImageAtLevel₂ (h.i.full Lm hLm) p UΩ ∧
      (∀ l : Fin (2 * c.D.g), (M.sp ((Lm : ℚ)⁻¹ • c.D.e l)).1 ≫ Hom.m φ = (qκ l).1) ∧
      (∀ l : Fin (2 * c.D.g), (qκ l).1 ≫ Hom.m ψ = (M.sp ((Lm : ℚ)⁻¹ • c.D.e l)).1) := by
  obtain ⟨u, r₀, hLv, hr₀, hy1, hy2⟩ := hov
  obtain ⟨uB, huB⟩ := h.S.pt_surj r₀ (y ≫ h.S.c) (by rw [Category.assoc]; exact hy1)
  obtain ⟨uO, g₁, h₁⟩ := (ob c.k c.D _ _ B.inc).1 h.i uB
  obtain ⟨uΩ, g₂, h₂⟩ := (ob c.k c.D _ _ c.𝒪.subtype).1 h.i uO
  obtain ⟨uκ, g₃, h₃⟩ := (ob c.k c.D _ _ (residue c.𝒪)).1 h.i uO
  have e1 := h.S.pt_bc r₀ B.inc uB uO g₁ h₁
  have e2 := h.S.pt_bc (B.inc.comp r₀) c.𝒪.subtype uO uΩ g₂ h₂
  rw [hr₀] at e1 e2
  have hsub : c.𝒪.subtype.comp B.inc = B.O.subtype := by
    ext x; exact B.inc_val x
  have e3 : h.S.pt (c.𝒪.subtype.comp h.r) uΩ = h.S.pt (c.𝒪.subtype.comp h.r) u := by
    rw [e2, e1, huB, ← hy2, ← hsub, ← specMap_comp_specMap₁₈]
    simp only [Category.assoc]
  have hLvΩ : IsImageAtLevel₂ h.i p uΩ := lv_of_iso hLv ((h.S.pt_iff _ _ _).1 e3.symm)
  obtain ⟨θ, hθ, hol, hpl, hP, hQ⟩ := id hLvΩ
  haveI := hθ
  let g₁₂ : uΩ.X.A ⟶ uB.X.A := g₂ ≫ g₁
  have hbaseChangeOneTwo : IsBC B.O.subtype uB.X uΩ.X g₁₂ := by
    have := IsBC.comp h₁.1 h₂.1
    rwa [hsub] at this
  obtain ⟨-, -, -, dh⟩ := db c
  obtain ⟨φ₀, hφ₀⟩ := dh B _ _ M.u.X uB.X p.X uΩ.X M.gA g₁₂ θ hB M.bc hbaseChangeOneTwo
  obtain ⟨θ', hθ'⟩ := Lvc.exists_inv θ
  obtain ⟨ψ₀, hψ₀⟩ := dh B _ _ uB.X M.u.X uΩ.X p.X g₁₂ M.gA θ' hB hbaseChangeOneTwo M.bc
  let yl : Fin (2 * c.D.g) → c.D.V := fun l => (Lm : ℚ)⁻¹ • c.D.e l
  choose ζ hζ1 hζ2 hζ3 using fun l => M.specialisation_spec (yl l)
  obtain ⟨e₁, he₁⟩ := bp _ _ B.inc _ uB.X uO.X g₁ h₁.1 (Sp c.𝒪) (𝟙 _)
  obtain ⟨e₂, he₂⟩ := bp _ _ c.𝒪.subtype _ uO.X uΩ.X g₂ h₂.1 (Sp c.Ω) (𝟙 _)
  obtain ⟨e₃, he₃⟩ := bp _ _ (residue c.𝒪) _ uO.X uκ.X g₃ h₃.1 (Sp c.κ) (𝟙 _)
  let qB : Fin (2 * c.D.g) → uB.X.Pt (𝟙 (Sp c.𝒪) ≫ spm B.inc) := fun l =>
    ⟨ζ l ≫ Hom.m φ₀, by rw [Category.assoc, Hom.over, hζ1, Category.id_comp]⟩
  let q : Fin (2 * c.D.g) → uO.X.Pt (𝟙 _) := fun l => e₁.symm (qB l)
  have hq1 : ∀ l, (q l).1 ≫ g₁ = ζ l ≫ Hom.m φ₀ := fun l => by
    rw [← he₁]; simp [q, qB]
  have hηz : ∀ l, ((h.i.m * Lm) • yl l) ∈ c.D.Λ := fun l => (h.i.full Lm hLm).hx (Fin.natAdd _ l) |> fun t => by
    have := t
    simpa [Lev.full, Fin.append_right] using this
  have hid : ∀ (A : Type) [CommRing A], 𝟙 (Sp A) ≫ spm (algebraMap A A) = 𝟙 (Sp A) := fun A _ => by
    simp
  let qΩ : Fin (2 * c.D.g) → uΩ.X.Pt (𝟙 _) := fun l =>
    Pt.res uΩ.X (𝟙 _) (hid c.Ω) (Hom.app θ _ (p.μ.η (yl l)))
  have hqΩ : ∀ l, (h.i.m * Lm) • qΩ l = 0 := fun l => by
    simp only [qΩ]
    rw [← map_nsmul, ← map_nsmul, ← map_nsmul, (p.μ.ker _).2 (hηz l), map_zero, map_zero]
  have hqΩ1 : ∀ l, (qΩ l).1 = (p.μ.η (yl l)).1 ≫ Hom.m θ := fun l => by
    simp [qΩ]
  have hsepO : IsSeparated uO.X.f := by
    haveI := uO.X.bundle.proper; infer_instance
  have hgen : ∀ l, (qΩ l).1 ≫ g₂ = spm c.𝒪.subtype ≫ (q l).1 := fun l => by
    apply h₁.1.pb.hom_ext
    · rw [Category.assoc, Category.assoc, hq1, hqΩ1]
      have a3 : spm c.𝒪.subtype ≫ ζ l ≫ Hom.m φ₀ = (p.μ.η (yl l)).1 ≫ M.gA ≫ Hom.m φ₀ := by
        rw [← Category.assoc, hζ2 l, Category.assoc]
      rw [a3, ← hφ₀]
      simp only [g₁₂, Category.assoc]
    · rw [Category.assoc, h₂.1.pb.w, ← Category.assoc, (qΩ l).2, Category.assoc, (q l).2]
      simp
  have hq : ∀ l, (h.i.m * Lm) • q l = 0 := fun l => by
    let resO := Pt.res uO.X (t := 𝟙 (Sp c.𝒪)) (t' := 𝟙 (Sp c.Ω) ≫ spm c.𝒪.subtype) (spm c.𝒪.subtype) (by simp)
    have hres : resO (q l) = e₂ (qΩ l) := Subtype.ext (by rw [he₂, hgen]; rfl)
    have h0 : resO ((h.i.m * Lm) • q l) = resO 0 := by
      rw [map_nsmul, hres, ← map_nsmul, hqΩ, map_zero, map_zero]
    have h1 := congrArg Subtype.val h0
    refine Subtype.ext (ext_gen uO.X.f _ _ (by rw [((h.i.m * Lm) • q l).2, (0 : uO.X.Pt (𝟙 _)).2]) h1)
  let U := addTorsionSections uO Lm hLm q hq
  let UΩ := addTorsionSections uΩ Lm hLm qΩ hqΩ
  let qκ : Fin (2 * c.D.g) → uκ.X.Pt (𝟙 _) := fun l =>
    e₃.symm (Pt.res uO.X (spm (residue c.𝒪)) (by simp) (q l))
  have hqκ : ∀ l, (h.i.m * Lm) • qκ l = 0 := fun l => by
    simp only [qκ]
    rw [← map_nsmul, ← map_nsmul, hq, map_zero, map_zero]
  have hqκ1 : ∀ l, (qκ l).1 ≫ g₃ = spm (residue c.𝒪) ≫ (q l).1 := fun l => by
    rw [← he₃]; simp [qκ]
  let Uκ := addTorsionSections uκ Lm hLm qκ hqκ
  let ρ := (residue c.𝒪).comp B.inc
  have hκB : IsBC ρ uB.X uκ.X (g₃ ≫ g₁) := IsBC.comp h₁.1 h₃.1
  obtain ⟨b₁, hb₁⟩ := bhm _ _ ρ _ _ M.u.X M.v.X M.gv uB.X uκ.X (g₃ ≫ g₁) M.bcv.1 hκB
  obtain ⟨b₂, hb₂⟩ := bhm _ _ ρ _ _ uB.X uκ.X (g₃ ≫ g₁) M.u.X M.v.X M.gv hκB M.bcv.1
  have h5 : ∀ l, (qκ l).1 ≫ g₃ ≫ g₁ = spm (residue c.𝒪) ≫ ζ l ≫ Hom.m φ₀ := fun l => by
    rw [← Category.assoc, hqκ1, Category.assoc, hq1]
  have hA : ∀ l, (M.sp (yl l)).1 ≫ Hom.m (b₁ φ₀) = (qκ l).1 := fun l => by
    apply hκB.pb.hom_ext
    · rw [Category.assoc, (hb₁ φ₀).1, ← Category.assoc, ← hζ3 l, Category.assoc, h5]
    · rw [Category.assoc, Hom.over, (M.sp _).2, (qκ l).2]
      simp [spm]
  have hB' : ∀ l, (qκ l).1 ≫ Hom.m (b₂ ψ₀) = (M.sp (yl l)).1 := fun l => by
    apply M.bcv.1.pb.hom_ext
    · haveI := M.u.X.bundle.proper
      have hz : ζ l ≫ Hom.m φ₀ ≫ Hom.m ψ₀ = ζ l := by
        refine ext_gen M.u.X.f _ _ (by rw [Category.assoc, Category.assoc, Hom.over, Hom.over]) ?_
        calc spm c.𝒪.subtype ≫ ζ l ≫ Hom.m φ₀ ≫ Hom.m ψ₀
            = (spm c.𝒪.subtype ≫ ζ l) ≫ Hom.m φ₀ ≫ Hom.m ψ₀ := (Category.assoc _ _ _).symm
          _ = (p.μ.η (yl l)).1 ≫ (M.gA ≫ Hom.m φ₀) ≫ Hom.m ψ₀ := by rw [hζ2]; simp
          _ = (p.μ.η (yl l)).1 ≫ Hom.m θ ≫ (g₁₂ ≫ Hom.m ψ₀) := by rw [← hφ₀]; simp
          _ = (p.μ.η (yl l)).1 ≫ Hom.m θ ≫ Hom.m θ' ≫ M.gA := by rw [← hψ₀]
          _ = (p.μ.η (yl l)).1 ≫ M.gA := by rw [hθ']; simp
          _ = spm c.𝒪.subtype ≫ ζ l := (hζ2 l).symm
      rw [Category.assoc, (hb₂ ψ₀).1, ← Category.assoc, h5]
      simp only [Category.assoc]
      rw [hz, hζ3]
    · rw [Category.assoc, Hom.over, (qκ l).2, (M.sp _).2]
      simp [spm]
  have hptκ : h.S.pt ((residue c.𝒪).comp h.r) uκ = spm ((residue c.𝒪).comp B.inc) ≫ y ≫ h.S.c := by
    rw [h.S.pt_bc h.r (residue c.𝒪) uO uκ g₃ h₃, e1, huB, ← specMap_comp_specMap₁₈]
    simp only [Category.assoc]
  refine ⟨U, UΩ, uκ, qκ, hqκ, g₂, g₃, b₁ φ₀, b₂ ψ₀, hptκ, ⟨h₂.1, h₂.2.1, h₂.2.2.1, h₂.2.2.2.1, fun s => ?_⟩,
    ⟨h₃.1, h₃.2.1, h₃.2.2.1, h₃.2.2.2.1, fun s => ?_⟩, ⟨θ, hθ, hol, hpl, hP, fun r => ?_⟩, fun l => ?_, fun l => ?_⟩
  · refine Fin.addCases (fun a => ?_) (fun l => ?_) s
    · rw [addTorsionSections_castAdd, addTorsionSections_castAdd]; exact h₂.2.2.2.2 a
    · rw [addTorsionSections_natAdd, addTorsionSections_natAdd]; exact hgen l
  · refine Fin.addCases (fun a => ?_) (fun l => ?_) s
    · rw [addTorsionSections_castAdd, addTorsionSections_castAdd]; exact h₃.2.2.2.2 a
    · rw [addTorsionSections_natAdd, addTorsionSections_natAdd]; exact hqκ1 l
  · refine Fin.addCases (fun a => ?_) (fun l => ?_) r
    · rw [full_left, addTorsionSections_castAdd]; exact hQ a
    · rw [full_right, addTorsionSections_natAdd, hqΩ1]
      have hs : spm (algebraMap c.Ω c.Ω) = 𝟙 _ := by simp [spm]
      have hs' : ∀ {Z : SmallScheme₄} (t : Sp c.Ω ⟶ Z), spm (algebraMap c.Ω c.Ω) ≫ t = t := fun t => by
        rw [hs, Category.id_comp]
      exact (hs' _).symm
  · exact hA l
  · exact hB' l

end IntegralClosureCorrespondence
end UnitaryShimuraModels
end
end
section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace IntegralClosureCorrespondence
open AbS

theorem fac_local {L : Type} [CommRing L] [IsLocalRing L] {Y : SmallScheme₄} (x : Sp L ⟶ Y) (U : Y.Opens)
    (hU : IsAffineOpen U) (hx : x.base (closedPoint L) ∈ U) :
    ∃ α : Γ(Y, U) →+* L, spm α ≫ hU.fromSpec = x := by
  refine ⟨(Y.presheaf.germ U _ hx ≫ Scheme.stalkClosedPointTo x).hom, ?_⟩
  have h1 := Scheme.Spec_stalkClosedPointTo_fromSpecStalk x
  rw [← IsAffineOpen.fromSpecStalk_eq_fromSpecStalk hU hx, IsAffineOpen.fromSpecStalk, ← Category.assoc,
    ← Spec.map_comp] at h1
  exact h1

theorem spec_pre {A R : Type} [CommRing A] [CommRing R] (x : Sp A ⟶ Sp R) : ∃ ρ : R →+* A, spm ρ = x := by
  obtain ⟨f, hf⟩ := Scheme.Spec.map_surjective x
  exact ⟨f.unop.hom, by rw [← hf]; rfl⟩

theorem spm_comp_fromSpec_cancel {A A₀ : Type} [CommRing A] [CommRing A₀] {Y : SmallScheme₄} {U : Y.Opens} (hU : IsAffineOpen U)
    {α α' : Γ(Y, U) →+* A} (e : spm α ≫ hU.fromSpec = spm α' ≫ hU.fromSpec) : α = α' := by
  have := (cancel_mono hU.fromSpec).1 e
  have h2 := Spec.map_injective this
  exact congrArg CommRingCat.Hom.hom h2

variable (c : Ctx) (h : ProjectiveModelSetting c)

theorem sl' (sl : SpecialPointIsReduction) {Y : SmallScheme₄} (f : Y ⟶ Sp h.R) [LocallyOfFiniteType f] (z : Sp c.κ ⟶ Y)
    (hz : z ≫ f = spm ((residue c.𝒪).comp h.r))
    (hex : ∃ y : Y, y ⤳ z.base (closedPoint _) ∧ (f.base y).asIdeal = ⊥) :
    ∃ y : Sp c.𝒪 ⟶ Y, y ≫ f = spm h.r ∧ spm (residue c.𝒪) ≫ y = z := by
  let σ : h.R →+* c.Ω := c.𝒪.subtype.comp h.r
  have injσ : Function.Injective σ := c.𝒪.subtype_injective.comp h.inj
  letI : Algebra h.R c.Ω := σ.toAlgebra
  haveI : FaithfulSMul h.R c.Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 injσ
  haveI : Algebra.IsAlgebraic h.R c.Ω := by
    refine ⟨fun z => ?_⟩
    obtain ⟨P, hP0, hP⟩ := h.alg z
    obtain ⟨Q, hQ⟩ := Polynomial.map_surjective (c.𝒪.subtype.comp h.r).rangeRestrict
      (c.𝒪.subtype.comp h.r).rangeRestrict_surjective P
    refine ⟨Q, fun h0 => hP0 (by rw [← hQ, h0, Polynomial.map_zero]), ?_⟩
    rw [← hQ, Polynomial.aeval_def, Polynomial.eval₂_map] at hP
    exact hP
  exact sl h.R c.Ω c.𝒪 h.r rfl Y f z hz hex

theorem eq_pt (sl : SpecialPointIsReduction) {Y X : SmallScheme₄} (g : Y ⟶ Sp h.R) [LocallyOfFiniteType g] (f : X ⟶ Sp h.R)
    [LocallyOfFiniteType f] (c₁ c₂ : Y ⟶ X) (h1 : c₁ ≫ f = g) (h2 : c₂ ≫ f = g) (yh : Sp c.κ ⟶ Y)
    (hyh : yh ≫ g = spm ((residue c.𝒪).comp h.r)) (B : c.B) (r₀ : h.R →+* B.O) (hr₀ : B.inc.comp r₀ = h.r)
    (ys : ℕ → (Sp B.O ⟶ X)) (w : ℕ → (Sp c.𝒪 ⟶ Y)) (J : Set ℕ) (hJ : J.Infinite)
    (hw : ∀ j ∈ J, w j ≫ g = spm h.r ∧ spm (residue c.𝒪) ≫ w j = yh ∧ w j ≫ c₂ = spm B.inc ≫ ys j ∧
      w j ≫ c₁ = spm B.inc ≫ ys (j + 1))
    (hc : ∀ j, spm (Ideal.Quotient.mk (maximalIdeal B.O ^ (j + 1))) ≫ ys j =
      spm (Ideal.Quotient.mk (maximalIdeal B.O ^ (j + 1))) ≫ ys (j + 1)) :
    ∃ w' : Sp c.𝒪 ⟶ Y, w' ≫ g = spm h.r ∧ spm (residue c.𝒪) ≫ w' = yh ∧ w' ≫ c₁ = w' ≫ c₂ := by
  classical
  obtain ⟨j₀, hj₀⟩ := hJ.nonempty
  let ρ₀ : B.O →+* c.κ := (residue c.𝒪).comp B.inc
  have hfac : ∀ j, ∃ ρb : (B.O ⧸ maximalIdeal B.O ^ (j + 1)) →+* c.κ, ρb.comp (Ideal.Quotient.mk _) = ρ₀ := by
    intro j
    refine ⟨Ideal.Quotient.lift _ ρ₀ fun a ha => ?_, Ideal.Quotient.lift_comp_mk _ _ _⟩
    have h3 : a ∈ maximalIdeal B.O := Ideal.pow_le_self (by omega) ha
    have h4 : B.inc a ∈ maximalIdeal c.𝒪 := fun hu => h3 (isUnit_of_map_unit B.inc a hu)
    exact (residue_eq_zero_iff _).2 h4
  have hcong : ∀ j, spm ρ₀ ≫ ys j = spm ρ₀ ≫ ys (j + 1) := fun j => by
    obtain ⟨ρb, hρb⟩ := hfac j
    rw [← hρb, ← specMap_comp_specMap₁₈, Category.assoc, Category.assoc, hc j]
  have hyc : yh ≫ c₁ = yh ≫ c₂ := by
    obtain ⟨-, a2, a3, a4⟩ := hw j₀ hj₀
    have e : ∀ {Z : SmallScheme₄} (t : Sp B.O ⟶ Z), spm (residue c.𝒪) ≫ spm B.inc ≫ t = spm ρ₀ ≫ t := fun t => by
      rw [← Category.assoc, specMap_comp_specMap₁₈]
    rw [← a2]
    simp only [Category.assoc]
    rw [a3, a4, e, e]; exact (hcong j₀).symm
  have hcl : ∀ {A A' : Type} [CommRing A] [CommRing A'] [IsLocalRing A] [IsLocalRing A'] (φ : A →+* A') [IsLocalHom φ],
      (spm φ).base (closedPoint A') = closedPoint A := fun φ _ => IsLocalRing.comap_closedPoint φ
  let y₀ : Y := yh.base (closedPoint c.κ)
  have hpt : ∀ j ∈ J, (w j).base (closedPoint c.𝒪) = y₀ := fun j hj => by
    obtain ⟨-, a2, -, -⟩ := hw j hj
    simp only [y₀]
    rw [← a2, Scheme.Hom.comp_base, TopCat.comp_app, hcl]
  have hy12 : c₁ y₀ = c₂ y₀ := by
    have := congrArg (fun t : Sp c.κ ⟶ X => t.base (closedPoint c.κ)) hyc
    simpa using this
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (c₂ y₀)) isOpen_univ
  have hyU0 : y₀ ∈ c₁ ⁻¹ᵁ V ⊓ c₂ ⁻¹ᵁ V := ⟨by show c₁ y₀ ∈ V; rw [hy12]; exact hxV, hxV⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, hUle⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hyU0 (c₁ ⁻¹ᵁ V ⊓ c₂ ⁻¹ᵁ V).2
  have hU1 : U ≤ c₁ ⁻¹ᵁ V := fun x hx => (hUle hx).1
  have hU2 : U ≤ c₂ ⁻¹ᵁ V := fun x hx => (hUle hx).2
  have hV' : IsAffineOpen V := hV
  have hU' : IsAffineOpen U := hU
  let φ₁ := (c₁.appLE V U hU1).hom
  let φ₂ := (c₂.appLE V U hU2).hom
  have hφ₁ : spm φ₁ ≫ hV'.fromSpec = hU'.fromSpec ≫ c₁ := IsAffineOpen.SpecMap_appLE_fromSpec c₁ hV' hU' hU1
  have hφ₂ : spm φ₂ ≫ hV'.fromSpec = hU'.fromSpec ≫ c₂ := IsAffineOpen.SpecMap_appLE_fromSpec c₂ hV' hU' hU2
  obtain ⟨ρ', hρ'⟩ := spec_pre (hU'.fromSpec ≫ g)
  obtain ⟨ρv, hρv⟩ := spec_pre (hV'.fromSpec ≫ f)
  have hinj : ∀ {A A' : Type} [CommRing A] [CommRing A'] {a b : A →+* A'}, spm a = spm b → a = b := fun e => by
    have := Spec.map_injective e
    exact congrArg CommRingCat.Hom.hom this
  have hφρ₁ : φ₁.comp ρv = ρ' := hinj (by
    rw [← specMap_comp_specMap₁₈, hρv, ← Category.assoc, hφ₁, Category.assoc, h1, hρ'])
  have hφρ₂ : φ₂.comp ρv = ρ' := hinj (by
    rw [← specMap_comp_specMap₁₈, hρv, ← Category.assoc, hφ₂, Category.assoc, h2, hρ'])
  have hFT : ρv.FiniteType := by
    haveI : LocallyOfFiniteType (spm ρv) := by rw [hρv]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := CommRingCat.ofHom ρv)).1 inferInstance
  have hFT' : ρ'.FiniteType := by
    haveI : LocallyOfFiniteType (spm ρ') := by rw [hρ']; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := CommRingCat.ofHom ρ')).1 inferInstance
  letI : Algebra h.R Γ(X, V) := ρv.toAlgebra
  haveI : Algebra.FiniteType h.R Γ(X, V) := hFT
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra h.R Γ(X, V)).FG)
  let Jd : Ideal Γ(Y, U) := Ideal.span ((fun a => φ₁ a - φ₂ a) '' (s : Set Γ(X, V)))
  have hJall : ∀ a, φ₁ a - φ₂ a ∈ Jd := fun a => by
    have hmem : a ∈ Algebra.adjoin h.R (s : Set Γ(X, V)) := hs ▸ Algebra.mem_top
    induction hmem using Algebra.adjoin_induction with
    | mem x hx => exact Ideal.subset_span ⟨x, hx, rfl⟩
    | algebraMap r =>
      have e1 : φ₁ (algebraMap h.R Γ(X, V) r) = ρ' r := congrArg (· r) hφρ₁
      have e2 : φ₂ (algebraMap h.R Γ(X, V) r) = ρ' r := congrArg (· r) hφρ₂
      rw [e1, e2, sub_self]; exact Ideal.zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add, map_add, add_sub_add_comm]; exact Ideal.add_mem _ hx hy
    | mul x y _ _ hx hy =>
      have : φ₁ (x * y) - φ₂ (x * y) = φ₁ x * (φ₁ y - φ₂ y) + φ₂ y * (φ₁ x - φ₂ x) := by
        rw [map_mul, map_mul]; ring
      rw [this]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_left _ _ hx)
  obtain ⟨αh, hαh⟩ := fac_local yh U hU' hyU
  have hαφ : αh.comp φ₁ = αh.comp φ₂ := spm_comp_fromSpec_cancel (A₀ := c.κ) hV' (by
    rw [← specMap_comp_specMap₁₈, ← specMap_comp_specMap₁₈, Category.assoc, Category.assoc, hφ₁, hφ₂, ← Category.assoc, ← Category.assoc, hαh, hyc])
  have hαρ : αh.comp ρ' = (residue c.𝒪).comp h.r := hinj (by
    rw [← specMap_comp_specMap₁₈, hρ', ← Category.assoc, hαh, hyh])
  have hJker : ∀ a ∈ Jd, αh a = 0 := fun a ha => by
    have : Jd ≤ RingHom.ker αh := Ideal.span_le.2 (by
      rintro _ ⟨x, -, rfl⟩
      have := congrArg (· x) hαφ
      simp only [RingHom.comp_apply] at this
      show αh (φ₁ x - φ₂ x) = 0
      rw [map_sub, this, sub_self])
    exact this ha
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible h.R
  let t : Γ(Y, U) := ρ' ϖ
  let Pt' : Ideal Γ(Y, U) := RingHom.ker αh
  haveI : Pt'.IsPrime := RingHom.ker_isPrime _
  have hmain : ∀ (a : Γ(Y, U)) (n : ℕ), a ∉ Pt' → a * t ^ n ∉ Jd := by
    intro a n ha hmem
    obtain ⟨τ, hτ⟩ := IsDiscreteValuationRing.exists_irreducible B.O
    have hrinj : Function.Injective r₀ := by
      have : Function.Injective (B.inc.comp r₀) := by rw [hr₀]; exact h.inj
      exact Function.Injective.of_comp this
    have hne : (r₀ ϖ) ^ n ≠ 0 := pow_ne_zero _ (fun h0 => hϖ.ne_zero (hrinj (by rw [h0, map_zero])))
    obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne hτ
    obtain ⟨j, hjJ, hje⟩ := hJ.exists_gt e
    obtain ⟨a1, a2, a3, a4⟩ := hw j hjJ
    obtain ⟨αj, hαj⟩ := fac_local (w j) U hU' (by rw [hpt j hjJ]; exact hyU)
    have hp1 : (ys j).base (closedPoint B.O) ∈ V := by
      have := congrArg (fun t : Sp c.𝒪 ⟶ X => t.base (closedPoint c.𝒪)) a3
      simp only [Scheme.Hom.comp_base, TopCat.comp_app, hpt j hjJ, hcl] at this
      rw [← this]; exact hxV
    have hp2 : (ys (j + 1)).base (closedPoint B.O) ∈ V := by
      have := congrArg (fun t : Sp c.𝒪 ⟶ X => t.base (closedPoint c.𝒪)) a4
      simp only [Scheme.Hom.comp_base, TopCat.comp_app, hpt j hjJ, hcl] at this
      rw [← this]; show c₁ y₀ ∈ V; rw [hy12]; exact hxV
    obtain ⟨β, hβ⟩ := fac_local (ys j) V hV' hp1
    obtain ⟨β', hβ'⟩ := fac_local (ys (j + 1)) V hV' hp2
    have e2 : αj.comp φ₂ = B.inc.comp β := spm_comp_fromSpec_cancel (A₀ := c.𝒪) hV' (by
      rw [← specMap_comp_specMap₁₈, ← specMap_comp_specMap₁₈, Category.assoc, Category.assoc, hφ₂, hβ, ← Category.assoc, hαj, a3])
    have e1 : αj.comp φ₁ = B.inc.comp β' := spm_comp_fromSpec_cancel (A₀ := c.𝒪) hV' (by
      rw [← specMap_comp_specMap₁₈, ← specMap_comp_specMap₁₈, Category.assoc, Category.assoc, hφ₁, hβ', ← Category.assoc, hαj, a4])
    have ec : (Ideal.Quotient.mk (maximalIdeal B.O ^ (j + 1))).comp β =
        (Ideal.Quotient.mk (maximalIdeal B.O ^ (j + 1))).comp β' := spm_comp_fromSpec_cancel (A₀ := B.O) hV' (by
      rw [← specMap_comp_specMap₁₈, ← specMap_comp_specMap₁₈, Category.assoc, Category.assoc, hβ, hβ', hc j])
    have hsub : Jd ≤ (Ideal.map B.inc (maximalIdeal B.O ^ (j + 1))).comap αj := Ideal.span_le.2 (by
      rintro _ ⟨x, -, rfl⟩
      have f1 := congrArg (· x) e1
      have f2 := congrArg (· x) e2
      simp only [RingHom.comp_apply] at f1 f2
      show αj (φ₁ x - φ₂ x) ∈ Ideal.map B.inc (maximalIdeal B.O ^ (j + 1))
      rw [map_sub, f1, f2, ← map_sub]
      refine Ideal.mem_map_of_mem _ ?_
      have f3 := congrArg (· x) ec
      simp only [RingHom.comp_apply] at f3
      exact (Ideal.Quotient.eq.1 f3.symm))
    have hmem2 := hsub hmem
    have hαr : αj.comp ρ' = h.r := hinj (by rw [← specMap_comp_specMap₁₈, hρ', ← Category.assoc, hαj, a1])
    have hres : (residue c.𝒪).comp αj = αh := spm_comp_fromSpec_cancel (A₀ := c.κ) hU' (by
      rw [← specMap_comp_specMap₁₈, Category.assoc, hαj, a2, hαh])
    have hunit : IsUnit (αj a) := by
      rw [← residue_ne_zero_iff_isUnit]
      intro h0
      exact ha (show αh a = 0 by rw [← hres]; exact h0)
    rw [Ideal.mem_comap, map_mul, Ideal.unit_mul_mem_iff_mem _ hunit, map_pow] at hmem2
    have ht : αj t = B.inc (r₀ ϖ) := by
      have f1 := congrArg (· ϖ) hαr
      have f2 := congrArg (· ϖ) hr₀
      simp only [RingHom.comp_apply] at f1 f2
      exact f1.trans f2.symm
    rw [ht, ← map_pow, hu, (IsDiscreteValuationRing.irreducible_iff_uniformizer τ).1 hτ,
      Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hmem2
    obtain ⟨o, ho⟩ := hmem2
    have hincinj : Function.Injective B.inc := fun x y e => Subtype.ext (by
      have := congrArg (fun t : c.𝒪 => (t : c.Ω)) e
      simpa [B.inc_val] using this)
    have hτ0 : B.inc τ ≠ 0 := fun h0 => hτ.ne_zero (hincinj (by rw [h0, map_zero]))
    obtain ⟨k, hk⟩ : ∃ k, j + 1 = e + (k + 1) := ⟨j - e, by omega⟩
    simp only [map_mul, map_pow] at ho
    rw [hk, pow_add, mul_comm (B.inc u.1), mul_assoc] at ho
    have h6 := mul_left_cancel₀ (pow_ne_zero e hτ0) ho
    have h7 : IsUnit (B.inc τ ^ (k + 1) * o) := by
      rw [← h6]; exact u.isUnit.map B.inc
    have h8 : IsUnit (B.inc τ) := by
      have := isUnit_of_mul_isUnit_left h7
      rw [pow_succ] at this
      exact isUnit_of_mul_isUnit_right this
    exact hτ.not_isUnit (isUnit_of_map_unit B.inc τ h8)
  let S : Submonoid Γ(Y, U) := Pt'.primeCompl ⊔ Submonoid.powers t
  have hdisj : Disjoint (Jd : Set Γ(Y, U)) S := Set.disjoint_left.2 fun x hx hS => by
    obtain ⟨a, ha, b, ⟨n, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 hS
    exact hmain a n ha hx
  obtain ⟨P, hP, hJP, hPS⟩ := Ideal.exists_le_prime_disjoint Jd S hdisj
  have hPP : ∀ x ∈ P, αh x = 0 := fun x hx => by
    by_contra h0
    exact Set.disjoint_left.1 hPS hx (Submonoid.mem_sup_left (show x ∈ Pt'.primeCompl from h0))
  have htP : t ∉ P := fun hx => Set.disjoint_left.1 hPS hx (Submonoid.mem_sup_right ⟨1, by simp⟩)
  let mk := Ideal.Quotient.mk Jd
  have hmk : Function.Surjective mk := Ideal.Quotient.mk_surjective
  let ρb : h.R →+* Γ(Y, U) ⧸ Jd := mk.comp ρ'
  let αb : (Γ(Y, U) ⧸ Jd) →+* c.κ := Ideal.Quotient.lift Jd αh hJker
  have hαb : αb.comp mk = αh := Ideal.Quotient.lift_comp_mk _ _ _
  haveI : LocallyOfFiniteType (spm ρb) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := CommRingCat.ofHom ρb)).2
      (RingHom.FiniteType.comp (RingHom.FiniteType.of_surjective _ hmk) hFT')
  have hz : spm αb ≫ spm ρb = spm ((residue c.𝒪).comp h.r) := by
    rw [specMap_comp_specMap₁₈, ← hαρ, ← hαb]
  have hker : RingHom.ker mk ≤ P := by rw [Ideal.mk_ker]; exact hJP
  haveI hPm : (P.map mk).IsPrime := Ideal.map_isPrime_of_surjective hmk hker
  have hmemP : ∀ x, mk x ∈ P.map mk → x ∈ P := fun x hx => by
    have := (Ideal.mem_map_iff_of_surjective mk hmk).1 hx
    obtain ⟨y, hy, e⟩ := this
    have : x - y ∈ RingHom.ker mk := by rw [RingHom.mem_ker, map_sub, e, sub_self]
    have := P.add_mem (hker this) hy
    simpa using this
  let yp : PrimeSpectrum (Γ(Y, U) ⧸ Jd) := ⟨P.map mk, hPm⟩
  have hex : ∃ y : Sp (Γ(Y, U) ⧸ Jd), y ⤳ (spm αb).base (closedPoint c.κ) ∧
      ((spm ρb).base y).asIdeal = ⊥ := by
    refine ⟨yp, (PrimeSpectrum.le_iff_specializes _ _).1 ?_, ?_⟩
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective mk hmk).1 hx
      show αb (mk a) ∈ (closedPoint c.κ).asIdeal
      have : αb (mk a) = 0 := (congrArg (· a) hαb).trans (hPP a ha)
      rw [this]; exact Ideal.zero_mem _
    · refine le_antisymm (fun x hx => ?_) bot_le
      rw [Ideal.mem_bot]
      by_contra h0
      have h3 : ρ' x ∈ P := hmemP _ hx
      obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hϖ
      rw [map_mul, map_pow] at h3
      rcases hP.mem_or_mem h3 with h4 | h4
      · exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h4 (u.isUnit.map ρ'))
      · exact htP (hP.mem_of_pow_mem _ h4)
  obtain ⟨y', hy1, hy2⟩ := sl' c h sl (spm ρb) (spm αb) hz hex
  have hmφ : mk.comp φ₁ = mk.comp φ₂ := RingHom.ext fun a => Ideal.Quotient.eq.2 (hJall a)
  refine ⟨y' ≫ spm mk ≫ hU'.fromSpec, ?_, ?_, ?_⟩
  · simp only [Category.assoc]
    rw [← hρ', specMap_comp_specMap₁₈]; exact hy1
  · rw [← Category.assoc, hy2, ← Category.assoc, specMap_comp_specMap₁₈, hαb, hαh]
  · simp only [Category.assoc]
    rw [← hφ₁, ← hφ₂, ← Category.assoc (spm mk), ← Category.assoc (spm mk), specMap_comp_specMap₁₈, specMap_comp_specMap₁₈, hmφ]

end IntegralClosureCorrespondence
end UnitaryShimuraModels
end
end
section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace IntegralClosureCorrespondence
open AbS

variable (c : Ctx) (h : ProjectiveModelSetting c)

abbrev BaseFractionField : Type := FractionRing h.R
abbrev s₀K : 𝓞 c.k →+* BaseFractionField c h := (algebraMap h.R (BaseFractionField c h)).comp h.s₀

theorem injσ : Function.Injective (c.𝒪.subtype.comp h.r) := c.𝒪.subtype_injective.comp h.inj
instance charR : CharZero h.R := (c.𝒪.subtype.comp h.r).charZero
instance charK : CharZero (BaseFractionField c h) := IsFractionRing.charZero h.R
def sK : BaseFractionField c h →+* c.Ω := IsFractionRing.lift (injσ c h)
theorem sK_comp_algebraMap : (sK c h).comp (algebraMap h.R (BaseFractionField c h)) = c.𝒪.subtype.comp h.r := by
  ext x; exact IsFractionRing.lift_algebraMap (injσ c h) x
theorem sK_comp_eq_subtype_comp : (sK c h).comp (s₀K c h) = c.𝒪.subtype.comp c.s := by
  rw [s₀K, ← RingHom.comp_assoc, sK_comp_algebraMap, ← h.hs]; rfl
theorem structureMap_baseFractionField_injective : Function.Injective (s₀K c h) := (IsFractionRing.injective h.R (BaseFractionField c h)).comp h.inj₀

structure Env (d : c.D.G) (Lm : ℕ) (hLm : 0 < Lm) : Type 1 where
  S₂ : Sh (h.i.full Lm hLm) h.s₀
  T : Sh (h.i.full Lm hLm) (s₀K c h)
  S' : Sh h.i (s₀K c h)
  jM : T.M ⟶ S₂.M
  jT : T.X ⟶ S₂.X
  hjT : IsPullback jT T.f S₂.f (spm (algebraMap h.R (BaseFractionField c h)))
  hjc : jT ≫ S₂.c = T.c ≫ jM
  hjp : ∀ (A : Type) [CommRing A] (s : BaseFractionField c h →+* A) (u : NaiveModuliObject₂ (h.i.full Lm hLm) A),
    T.pt s u ≫ jM = S₂.pt (s.comp (algebraMap h.R (BaseFractionField c h))) u
  e : S'.X ⟶ h.S.X
  he : IsPullback e S'.f h.S.f (spm (algebraMap h.R (BaseFractionField c h)))
  hcomp : ∀ (A : Type) [CommRing A] (s : BaseFractionField c h →+* A) (u : NaiveModuliObject₂ h.i A) (x : Sp A ⟶ S'.X),
    x ≫ S'.c = S'.pt s u → x ≫ e ≫ h.S.c = h.S.pt (s.comp (algebraMap h.R (BaseFractionField c h))) u
  a₁ : T.X ⟶ S'.X
  a₂ : T.X ⟶ S'.X
  ha₁ : IsHeckeMap₂ T S' d a₁
  ha₂ : IsHeckeMap₂ T S' 1 a₂

variable {c h}

theorem nonempty_env₂ (ok : LevelInvertibleOnBase) (she : ShEx) (hT : ∀ (K : Type) [Field K] [Algebra h.R K] [IsFractionRing h.R K] (j : Lev c.D)
    (T : Sh j ((algebraMap h.R K).comp h.s₀)), IsProper T.f) (d : c.D.G) (Lm : ℕ) (hLm : 0 < Lm)
    (H₁ : ∀ (K : Type) [Field K] [CharZero K] (s₀ : 𝓞 c.k →+* K)
      (S : Sh (h.i.full Lm hLm) s₀) (S' : Sh h.i s₀), Function.Injective s₀ → IsProper S'.f → ∃ a, IsHeckeMap₂ S S' d a)
    (H₂ : ∀ (K : Type) [Field K] [CharZero K] (s₀ : 𝓞 c.k →+* K)
      (S : Sh (h.i.full Lm hLm) s₀) (S' : Sh h.i s₀), Function.Injective s₀ → IsProper S'.f → ∃ a, IsHeckeMap₂ S S' 1 a) :
    Nonempty (Env c h d Lm hLm) := by
  obtain ⟨⟨S₂⟩, hS₂⟩ := she c.k c.D (h.i.full Lm hLm) h.R h.s₀ h.inj₀ (ok c h)
  obtain ⟨T, jM, jT, hjT, hjc, hjp⟩ := (hS₂ S₂).1 (BaseFractionField c h) (nonZeroDivisors h.R)
  obtain ⟨-, hS⟩ := she c.k c.D h.i h.R h.s₀ h.inj₀ (ok c h)
  obtain ⟨S', jM', e, he, hc', hp'⟩ := (hS h.S).1 (BaseFractionField c h) (nonZeroDivisors h.R)
  obtain ⟨a₁, ha₁⟩ := H₁ (BaseFractionField c h) _ T S' (structureMap_baseFractionField_injective c h) (hT (BaseFractionField c h) h.i S')
  obtain ⟨a₂, ha₂⟩ := H₂ (BaseFractionField c h) _ T S' (structureMap_baseFractionField_injective c h) (hT (BaseFractionField c h) h.i S')
  exact ⟨⟨S₂, T, S', jM, jT, hjT, hjc, hjp, e, he, fun A _ s u x hx => by
    rw [← Category.assoc x, Category.assoc, hc', ← Category.assoc, hx, hp'], a₁, a₂, ha₁, ha₂⟩⟩

variable {d : c.D.G} {Lm : ℕ} {hLm : 0 < Lm} (E : Env c h d Lm hLm)
include E

theorem pt_gen (cl : ClosedSubschemeOfGenericPoint) {U : NaiveModuliObject₂ (h.i.full Lm hLm) c.𝒪} {UΩ : NaiveModuliObject₂ (h.i.full Lm hLm) c.Ω} {gΩ : UΩ.X.A ⟶ U.X.A}
    (hBC : U.IsNaiveObjectBaseChange₂ c.𝒪.subtype UΩ gΩ) {p : c.P} (hLv : IsImageAtLevel₂ (h.i.full Lm hLm) p UΩ) :
    ∃ (t : Sp c.Ω ⟶ E.T.X) (P : Sp c.𝒪 ⟶ E.S₂.X), t ≫ E.T.f = spm (sK c h) ∧ t ≫ E.T.c = E.T.pt (sK c h) UΩ ∧
      P ≫ E.S₂.c = E.S₂.pt h.r U ∧ t ≫ E.jT = spm c.𝒪.subtype ≫ P := by
  have hadm : UΩ.Adm ((sK c h).comp (s₀K c h)) := by
    rw [sK_comp_eq_subtype_comp]; exact Lvc.admissible_of_level hLv
  obtain ⟨t, ht⟩ := (E.T.adm (sK c h) UΩ (sK c h).injective).2 hadm
  have hgen : (t ≫ E.jT) ≫ E.S₂.c = spm c.𝒪.subtype ≫ E.S₂.pt h.r U := by
    rw [Category.assoc, E.hjc, ← Category.assoc, ht, E.hjp, sK_comp_algebraMap]
    exact E.S₂.pt_bc h.r c.𝒪.subtype U UΩ gΩ hBC
  obtain ⟨P, hP⟩ := cl c.Ω c.𝒪 E.S₂.c E.S₂.cl _ _ hgen
  haveI := E.S₂.cl
  refine ⟨t, P, ?_, ht, hP, ?_⟩
  · show t ≫ E.T.c ≫ E.T.π = _
    rw [← Category.assoc, ht, E.T.pt_over]
  · rw [← cancel_mono E.S₂.c, hgen, Category.assoc, hP]

theorem comp_eq_pt_of_lv {δ : c.D.G} {a : E.T.X ⟶ E.S'.X} (ha : IsHeckeMap₂ E.T E.S' δ a) {t : Sp c.Ω ⟶ E.T.X}
    {UΩ : NaiveModuliObject₂ (h.i.full Lm hLm) c.Ω} {p p' : c.P} (hr : Rel δ p p') {u : NaiveModuliObject₂ h.i c.Ω} (hu : IsImageAtLevel₂ h.i p' u)
    (hLv : IsImageAtLevel₂ (h.i.full Lm hLm) p UΩ) (ht : t ≫ E.T.c = E.T.pt (sK c h) UΩ) :
    (t ≫ a ≫ E.e) ≫ h.S.c = h.S.pt (c.𝒪.subtype.comp h.r) u := by
  have hs := (sK_comp_eq_subtype_comp c h).symm
  have h1 := ha.2 c.Ω (sK c h) (castInfiniteLevelPoint hs p) (castInfiniteLevelPoint hs p') UΩ u t (castInfiniteLevelPoint_rel hs hr) ((lv_castInfiniteLevelPoint_iff hs).2 hLv)
    ((lv_castInfiniteLevelPoint_iff hs).2 hu) ht
  have h2 := E.hcomp c.Ω (sK c h) u (t ≫ a) (by rw [Category.assoc]; exact h1)
  rw [sK_comp_algebraMap] at h2
  simpa using h2

end IntegralClosureCorrespondence
end UnitaryShimuraModels
end
end
section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace IntegralClosureCorrespondence
open AbS

theorem addTorsionSections_iso {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {T : Type} [CommRing T]
    {u u' : NaiveModuliObject₂ i T} (M : ℕ) (hM : 0 < M)
    (θ : Hom u.X u'.X) (h1 : IsIso (Hom.m θ)) (h2 : IsOrderLinearHom u.ι u'.ι θ) (h3 : LocallyIsomorphicOnBase u.X (pb (Hom.m θ) u'.u.pol) u.u.pol)
    (h4 : ∀ j, (u.u.P j).1 ≫ Hom.m θ = (u'.u.P j).1) (h5 : ∀ s, (u.Q s).1 ≫ Hom.m θ = (u'.Q s).1)
    (q : Fin (2 * D.g) → u.X.Pt (𝟙 _)) (hq) (q' : Fin (2 * D.g) → u'.X.Pt (𝟙 _)) (hq')
    (hqq : ∀ l, (q l).1 ≫ Hom.m θ = (q' l).1) : (addTorsionSections u M hM q hq).Iso (addTorsionSections u' M hM q' hq') := by
  refine ⟨θ, h1, h2, h3, h4, fun s => ?_⟩
  refine Fin.addCases (fun a => ?_) (fun l => ?_) s
  · rw [addTorsionSections_castAdd, addTorsionSections_castAdd]; exact h5 a
  · rw [addTorsionSections_natAdd, addTorsionSections_natAdd]; exact hqq l

variable {c : Ctx} {h : ProjectiveModelSetting c}

theorem seq_pts (db : ModelUniquenessDescent) (ob : ModuliObjectBaseChange) (bp : PointBaseChange) (bhm : HomBaseChange) (sl : SpecialPointIsReduction) (cl : ClosedSubschemeOfGenericPoint) (yy : CxY) (qp : QuasiProjectiveStructure)
    (tor : TorsionPointsFinite) (rel : RelCalc) (rc : RedCalc) {d : c.D.G} {Lm : ℕ} {hLm : 0 < Lm} (E : Env c h d Lm hLm)
    {z : Sp c.κ ⟶ h.S.X} {B₁ : c.B} {ps : ℕ → c.P} {ys : ℕ → (Sp B₁.O ⟶ h.S.X)} (Ns : ∀ j, c.M B₁ (ps j))
    (hSH : B₁.IsStrictlyHenselianSubring) (hRel : ∀ j, Rel d (ps j) (ps (j + 1))) (hOv : ∀ j, h.Over B₁ (ps j) (ys j))
    (hRed : ∀ j, h.Red (ps j) z)
    (hcg : ∀ j, spm (Ideal.Quotient.mk (maximalIdeal B₁.O ^ (j + 1))) ≫ ys j =
      spm (Ideal.Quotient.mk (maximalIdeal B₁.O ^ (j + 1))) ≫ ys (j + 1)) :
    ∃ (j₁ : ℕ) (uκ : NaiveModuliObject₂ h.i c.κ) (qκ : Fin (2 * c.D.g) → uκ.X.Pt (𝟙 _)) (hqκ : ∀ l, (h.i.m * Lm) • qκ l = 0)
      (φ : Hom (Ns j₁).v.X (addTorsionSections uκ Lm hLm qκ hqκ).X)
      (Pw : Sp c.𝒪 ⟶ E.S₂.X) (v₁ v₂ : Sp c.𝒪 ⟶ h.S.X) (t : Sp c.Ω ⟶ E.T.X),
      (∀ l : Fin (2 * c.D.g), ((Ns j₁).sp ((Lm : ℚ)⁻¹ • c.D.e l)).1 ≫ Hom.m φ = (qκ l).1) ∧
      spm (residue c.𝒪) ≫ Pw ≫ E.S₂.c = E.S₂.pt ((residue c.𝒪).comp h.r) (addTorsionSections uκ Lm hLm qκ hqκ) ∧
      Pw ≫ E.S₂.f = spm h.r ∧ v₂ ≫ h.S.f = spm h.r ∧ spm (residue c.𝒪) ≫ v₂ = z ∧ v₁ = v₂ ∧
      t ≫ E.T.f = spm (sK c h) ∧ t ≫ E.jT = spm c.𝒪.subtype ≫ Pw ∧ t ≫ E.a₁ ≫ E.e = spm c.𝒪.subtype ≫ v₁ ∧
      t ≫ E.a₂ ≫ E.e = spm c.𝒪.subtype ≫ v₂ := by
  obtain ⟨rc1, -, -, rc4, -, -, -⟩ := rc c h
  have hρ : ∀ j, spm ((residue c.𝒪).comp B₁.inc) ≫ ys j = z := fun j =>
    (rc1 (ps j)).unique (rc4 _ _ _ (hOv j)).2 (hRed j)
  choose U UΩ uκ qκ hqκ gΩ gκ φ ψ hpt hBC hBCκ hLv hφ hψ using fun j =>
    obj_ex c h db ob bp bhm Lm hLm hSH (hOv j) (Ns j)
  choose t P ht1 ht2 hP1 hP2 using fun j => pt_gen E cl (hBC j) (hLv j)
  choose u r₀ hu1 hu2 hu3 hu4 using hOv
  obtain ⟨q1, q2, q3⟩ := qp E.S₂.π E.S₂.qp
  haveI := E.S₂.cl
  haveI := h.S.cl
  haveI : IsProper h.S.f := h.proper
  obtain ⟨Y, g, pZ, c₁, c₂, j, hlft, hfl, hpb, hg0, hg1, hg2, hj0, hj1, hj2, hjm, hlift⟩ :=
    yy h.R (BaseFractionField c h) E.S₂.f h.S.f E.T.f E.jT (E.a₁ ≫ E.e) (E.a₂ ≫ E.e) inferInstance inferInstance inferInstance h.proper
      E.hjT (by rw [Category.assoc, E.he.w, ← Category.assoc, E.ha₁.1])
      (by rw [Category.assoc, E.he.w, ← Category.assoc, E.ha₂.1])
  have hPf : ∀ j, P j ≫ E.S₂.f = spm h.r := fun j => by
    show P j ≫ E.S₂.c ≫ E.S₂.π = _
    rw [← Category.assoc, hP1, E.S₂.pt_over]
  have hvf : ∀ j, (spm B₁.inc ≫ ys j) ≫ h.S.f = spm h.r := fun j => by
    rw [Category.assoc, hu3, specMap_comp_specMap₁₈, hu2]
  have hsubi : c.𝒪.subtype.comp B₁.inc = B₁.O.subtype := by
    ext x; exact B₁.inc_val x
  have hOs : ∀ j, (spm c.𝒪.subtype ≫ spm B₁.inc ≫ ys j) ≫ h.S.c = h.S.pt (c.𝒪.subtype.comp h.r) (u j) := fun j => by
    rw [← hu4 j, ← hsubi, ← specMap_comp_specMap₁₈]
    simp only [Category.assoc]
  have hb1 : ∀ j, t j ≫ E.a₁ ≫ E.e = spm c.𝒪.subtype ≫ spm B₁.inc ≫ ys (j + 1) := fun j => by
    rw [← cancel_mono h.S.c, hOs, comp_eq_pt_of_lv E E.ha₁ (hRel j) (hu1 (j + 1)) (hLv j) (ht2 j)]
  have hb2 : ∀ j, t j ≫ E.a₂ ≫ E.e = spm c.𝒪.subtype ≫ spm B₁.inc ≫ ys j := fun j => by
    obtain ⟨r1, -⟩ := rel c.k c.D c.Ω (c.𝒪.subtype.comp c.s)
    rw [← cancel_mono h.S.c, hOs, comp_eq_pt_of_lv E E.ha₂ (r1 (ps j)) (hu1 j) (hLv j) (ht2 j)]
  choose w hw0 hw1 hw2 using fun j => hlift c.Ω c.𝒪 (P j) (spm B₁.inc ≫ ys (j + 1)) (spm B₁.inc ≫ ys j) (t j)
    (by rw [hPf, hvf]) (by rw [hPf, hvf]) (hP2 j) (hb1 j) (hb2 j)
  have hiso : ∀ j, (uκ j).Iso (uκ 0) := fun j => (h.S.pt_iff _ _ _).1 (by
    rw [hpt j, hpt 0, ← Category.assoc, ← Category.assoc, hρ, hρ])
  choose θ e1 e2 e3 e4 e5 using hiso
  have hN : 0 < h.i.m * Lm := Nat.mul_pos h.i.hm hLm
  have hF := tor c.κ _ (uκ 0).X (h.i.m * Lm) hN
  let τ : ℕ → Fin (2 * c.D.g) → (uκ 0).X.Pt (𝟙 _) := fun j l => Hom.app (θ j) (𝟙 _) (qκ j l)
  have hτ : ∀ j l, (h.i.m * Lm) • τ j l = 0 := fun j l => by
    simp only [τ]; rw [← map_nsmul, hqκ, map_zero]
  haveI := hF.to_subtype
  let lab : ℕ → (Fin (2 * c.D.g) → {x : (uκ 0).X.Pt (𝟙 _) | (h.i.m * Lm) • x = 0}) := fun j l => ⟨τ j l, hτ j l⟩
  obtain ⟨y₀, hy₀⟩ := Finite.exists_infinite_fiber lab
  let J : Set ℕ := lab ⁻¹' {y₀}
  have hJ : J.Infinite := Set.infinite_coe_iff.1 hy₀
  have hτeq : ∀ j ∈ J, ∀ l, τ j l = (y₀ l).1 := fun j hj l => by
    have : lab j = y₀ := hj
    exact congrArg Subtype.val (congrFun this l)
  let V := addTorsionSections (uκ 0) Lm hLm (fun l => (y₀ l).1) (fun l => (y₀ l).2)
  have hV : ∀ j ∈ J, (addTorsionSections (uκ j) Lm hLm (qκ j) (hqκ j)).Iso V := fun j hj =>
    addTorsionSections_iso Lm hLm (θ j) (e1 j) (e2 j) (e3 j) (e4 j) (e5 j) _ _ _ _ fun l => by
      rw [← hτeq j hj l]; rfl
  have hL : ∀ j ∈ J, spm (residue c.𝒪) ≫ P j ≫ E.S₂.c = E.S₂.pt ((residue c.𝒪).comp h.r) V := fun j hj => by
    rw [hP1, ← E.S₂.pt_bc h.r (residue c.𝒪) (U j) _ (gκ j) (hBCκ j)]
    exact (E.S₂.pt_iff _ _ _).2 (hV j hj)
  have hLeq : ∀ j ∈ J, ∀ j' ∈ J, spm (residue c.𝒪) ≫ P j = spm (residue c.𝒪) ≫ P j' := fun j hj j' hj' => by
    rw [← cancel_mono E.S₂.c, Category.assoc, Category.assoc, hL j hj, hL j' hj']
  obtain ⟨j₁, hj₁⟩ := hJ.nonempty
  have hz2 : ∀ j, spm (residue c.𝒪) ≫ spm B₁.inc ≫ ys j = z := fun j => by
    rw [← Category.assoc, specMap_comp_specMap₁₈, hρ]
  have hwg : ∀ j, w j ≫ g = spm h.r := fun j => by
    rw [← hg0, ← Category.assoc, hw0, hPf]
  have hw' : ∀ j ∈ J, w j ≫ g = spm h.r ∧ spm (residue c.𝒪) ≫ w j = spm (residue c.𝒪) ≫ w j₁ ∧
      w j ≫ c₂ = spm B₁.inc ≫ ys j ∧ w j ≫ c₁ = spm B₁.inc ≫ ys (j + 1) := fun j hj => by
    refine ⟨hwg j, hjm _ _ _ ?_ ?_ ?_, hw2 j, hw1 j⟩
    · simp only [Category.assoc]; rw [hw0, hw0, hLeq j hj j₁ hj₁]
    · simp only [Category.assoc]; rw [hw1, hw1, hz2, hz2]
    · simp only [Category.assoc]; rw [hw2, hw2, hz2, hz2]
  obtain ⟨w', a1, a2, a3⟩ := eq_pt c h sl g h.S.f c₁ c₂ hg1 hg2 (spm (residue c.𝒪) ≫ w j₁)
    (by rw [Category.assoc, hwg, specMap_comp_specMap₁₈]) B₁ (r₀ 0) (hu2 0) ys w J hJ hw' hcg
  have hgen : (spm c.𝒪.subtype ≫ w') ≫ g = spm (sK c h) ≫ spm (algebraMap h.R (BaseFractionField c h)) := by
    rw [Category.assoc, a1, specMap_comp_specMap₁₈, specMap_comp_specMap₁₈, sK_comp_algebraMap]
  let t' := hpb.lift _ _ hgen
  have ht'1 : t' ≫ j = spm c.𝒪.subtype ≫ w' := hpb.lift_fst _ _ _
  have ht'2 : t' ≫ E.T.f = spm (sK c h) := hpb.lift_snd _ _ _
  refine ⟨j₁, uκ j₁, qκ j₁, hqκ j₁, φ j₁, w' ≫ pZ, w' ≫ c₁, w' ≫ c₂, t', hφ j₁, ?_, ?_, ?_, ?_, a3, ht'2, ?_, ?_, ?_⟩
  · have e6 : spm (residue c.𝒪) ≫ w' ≫ pZ = spm (residue c.𝒪) ≫ P j₁ := by
      rw [← Category.assoc, a2, Category.assoc, hw0]
    rw [← Category.assoc (spm _), e6, Category.assoc, hP1]
    exact (E.S₂.pt_bc h.r (residue c.𝒪) (U j₁) _ (gκ j₁) (hBCκ j₁)).symm
  · rw [Category.assoc, hg0, a1]
  · rw [Category.assoc, hg2, a1]
  · rw [← Category.assoc, a2, Category.assoc, hw2, hz2]
  · rw [← hj0, ← Category.assoc, ht'1, Category.assoc]
  · rw [← hj1, ← Category.assoc, ht'1, Category.assoc]
  · rw [← hj2, ← Category.assoc, ht'1, Category.assoc]

theorem fix_ex (db : ModelUniquenessDescent) (ob : ModuliObjectBaseChange) (bp : PointBaseChange) (bhm : HomBaseChange) (sl : SpecialPointIsReduction) (cl : ClosedSubschemeOfGenericPoint) (yy : CxY) (qp : QuasiProjectiveStructure)
    (tor : TorsionPointsFinite) (rel : RelCalc) (rc : RedCalc) (ws : SpecialisationMapProperties) (lv : LevelStructureCalculus) (act : Act) (ent : Entry) {d : c.D.G} {r Lm : ℕ} {hLm : 0 < Lm}
    (E : Env c h d Lm hLm) (hLt : Lm • c.l.col (Pi.single 0 ((uni c) ^ (r + 1))⁻¹) ∈ c.D.Λ)
    {z : Sp c.κ ⟶ h.S.X} {B₁ : c.B} {ps : ℕ → c.P} {ys : ℕ → (Sp B₁.O ⟶ h.S.X)} (Ns : ∀ j, c.M B₁ (ps j))
    (hSH : B₁.IsStrictlyHenselianSubring) (hRel : ∀ j, Rel d (ps j) (ps (j + 1))) (hOv : ∀ j, h.Over B₁ (ps j) (ys j))
    (hStd : ∀ j, (Ns j).Std c.l) (hRed : ∀ j, h.Red (ps j) z)
    (hcg : ∀ j, spm (Ideal.Quotient.mk (maximalIdeal B₁.O ^ (j + 1))) ≫ ys j =
      spm (Ideal.Quotient.mk (maximalIdeal B₁.O ^ (j + 1))) ≫ ys (j + 1)) :
    ∃ (p' : c.P) (B' : c.B) (M' : c.M B' p') (a : c.D.G), a ∈ h.i.K ∧ Rel (d * a) p' p' ∧ h.Red p' z ∧
      M'.sp (c.l.col (Pi.single 0 ((uni c) ^ (r + 1))⁻¹)) = 0 := by
  obtain ⟨j₁, uκ, qκ, hqκ, φ, Pw, v₁, v₂, t, hφ, hPκ, hPf, hv2, hv2z, hv12, ht1, ht2, ht3, ht4⟩ :=
    seq_pts db ob bp bhm sl cl yy qp tor rel rc E Ns hSH hRel hOv hRed hcg
  obtain ⟨rc1, -, rc3, rc4, -, -, -⟩ := rc c h
  haveI := E.S₂.cl
  haveI := h.S.cl
  let s₁ := (sK c h).comp (s₀K c h)
  have unit : IsUnit (s₁ c.D.dis) := by
    refine IsUnit.mk0 _ fun h0 => ?_
    have h1 : c.D.dis = 0 := ((sK c h).injective.comp (structureMap_baseFractionField_injective c h)) (by simpa [s₁] using h0)
    exact c.D.a_ne (sub_eq_zero.1 h1)
  obtain ⟨uT, huT⟩ := E.T.pt_surj (sK c h) (t ≫ E.T.c) (by rw [Category.assoc]; exact ht1)
  have hadm : uT.Adm s₁ := (E.T.adm (sK c h) uT (sK c h).injective).1 ⟨t, huT.symm⟩
  obtain ⟨p₀, hp₀⟩ := ((lv c.k c.D c.Ω s₁ (h.i.full Lm hLm) unit).1 uT).1 hadm
  have hs := sK_comp_eq_subtype_comp c h
  have unit' : IsUnit ((c.𝒪.subtype.comp c.s) c.D.dis) := by rw [← hs]; exact unit
  let p' : c.P := castInfiniteLevelPoint hs p₀
  have hLv₀ : IsImageAtLevel₂ (h.i.full Lm hLm) p' uT := (lv_castInfiniteLevelPoint_iff hs).2 hp₀
  obtain ⟨B', y', hSH', hOv'⟩ := rc3 p'
  obtain ⟨⟨M'⟩, -⟩ := rc4 B' p' y' hOv'
  obtain ⟨U', UΩ', uκ', qκ', hqκ', gΩ', gκ', φ', ψ', hpt', hBC', hBCκ', hLv', hφ', hψ'⟩ :=
    obj_ex c h db ob bp bhm Lm hLm hSH' hOv' M'
  obtain ⟨r1, r2, r3, -⟩ := rel c.k c.D c.Ω (c.𝒪.subtype.comp c.s)
  have hI : UΩ'.Iso uT := ((lv c.k c.D c.Ω _ (h.i.full Lm hLm) unit').2.2 p' p' UΩ' uT hLv' hLv₀).2
    ⟨1, one_mem _, r1 p'⟩
  obtain ⟨q1, q2, q3⟩ := qp E.S₂.π E.S₂.qp
  have hgen : E.S₂.pt h.r U' = Pw ≫ E.S₂.c := by
    refine ext_gen E.S₂.π _ _ ?_ ?_
    · rw [E.S₂.pt_over, Category.assoc]; exact hPf.symm
    · rw [← E.S₂.pt_bc h.r c.𝒪.subtype U' UΩ' gΩ' hBC', ← Category.assoc, ← ht2, Category.assoc, E.hjc,
        ← Category.assoc, ← huT, E.hjp, sK_comp_algebraMap]
      exact (E.S₂.pt_iff _ _ _).2 hI
  have hκ : E.S₂.pt ((residue c.𝒪).comp h.r) (addTorsionSections uκ Lm hLm qκ hqκ) =
      E.S₂.pt ((residue c.𝒪).comp h.r) (addTorsionSections uκ' Lm hLm qκ' hqκ') := by
    rw [← hPκ, E.S₂.pt_bc h.r (residue c.𝒪) U' _ gκ' hBCκ', hgen]
  obtain ⟨θ, -, -, -, -, hQ⟩ := (E.S₂.pt_iff _ _ _).1 hκ
  have hθ : ∀ l, (qκ l).1 ≫ Hom.m θ = (qκ' l).1 := fun l => by
    have := hQ (Fin.natAdd _ l)
    rwa [addTorsionSections_natAdd, addTorsionSections_natAdd] at this
  let N := Ns j₁
  let G : Hom N.v.X M'.v.X := Hom.comp ψ' (Hom.comp θ φ)
  have hG : ∀ l, Hom.app G _ (N.sp ((Lm : ℚ)⁻¹ • c.D.e l)) = M'.sp ((Lm : ℚ)⁻¹ • c.D.e l) := fun l => by
    apply Subtype.ext
    rw [Hom.app_val]
    have f1 := congrArg (· ≫ Hom.m θ ≫ Hom.m ψ') (hφ l)
    have f2 := congrArg (· ≫ Hom.m ψ') (hθ l)
    simp only [G, Hom.comp_m, Category.assoc] at f1 f2 ⊢
    exact f1.trans (f2.trans (hψ' l))
  let t₀ := c.l.col (Pi.single 0 ((uni c) ^ (r + 1))⁻¹)
  have hW : (Pi.single 0 1 : Fin c.D.N → Kw c.w) ∈ N.W c.l := by
    rw [hStd j₁]; exact Submodule.mem_span_singleton_self _
  have hN0 : N.sp t₀ = 0 := by
    have := hW ((uni c) ^ (r + 1))⁻¹
    have e : ((uni c) ^ (r + 1))⁻¹ • (Pi.single 0 1 : Fin c.D.N → Kw c.w) = Pi.single 0 ((uni c) ^ (r + 1))⁻¹ := by
      ext i; by_cases hi : i = 0 <;> simp [hi, Pi.single_apply]
    rwa [e] at this
  obtain ⟨cc, zz, hzz, hy⟩ := c.D.e_span Lm _ hLm hLt
  have hLq : (Lm : ℚ) ≠ 0 := by exact_mod_cast hLm.ne'
  have ht₀ : t₀ = ∑ j, cc j • ((Lm : ℚ)⁻¹ • c.D.e j) + zz := by
    have h1 : (Lm : ℚ) • t₀ = (Lm : ℚ) • (∑ j, cc j • ((Lm : ℚ)⁻¹ • c.D.e j) + zz) := by
      rw [Nat.cast_smul_eq_nsmul, smul_add, Finset.smul_sum, Nat.cast_smul_eq_nsmul ℚ Lm zz]
      refine hy.trans ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm, smul_smul, mul_inv_cancel₀ hLq, one_smul]
    exact smul_right_injective _ hLq h1
  have hz₁ := (ws c B₁ (ps j₁) N).2.1 zz hzz
  have hz₂ := (ws c B' p' M').2.1 zz hzz
  have hM' : M'.sp t₀ = 0 := by
    have e1 : M'.sp t₀ = Hom.app G _ (N.sp t₀) := by
      rw [ht₀, map_add, map_add, hz₁, hz₂, add_zero, add_zero, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, map_zsmul, map_zsmul, hG]
    rw [e1, hN0, map_zero]
  obtain ⟨p₁, hp₁⟩ := act c.k c.D c.Ω _ p' d unit'
  obtain ⟨u₀, hu₀⟩ := ent c.k c.D c.Ω _ h.i p'
  obtain ⟨u₁, hu₁⟩ := ent c.k c.D c.Ω _ h.i p₁
  have g1 := comp_eq_pt_of_lv E E.ha₁ hp₁ hu₁ hLv₀ huT.symm
  have g2 := comp_eq_pt_of_lv E E.ha₂ (r1 p') hu₀ hLv₀ huT.symm
  have heq : h.S.pt (c.𝒪.subtype.comp h.r) u₀ = h.S.pt (c.𝒪.subtype.comp h.r) u₁ := by
    rw [← g1, ← g2, ht3, ht4, hv12]
  have hiso : u₀.Iso u₁ := (h.S.pt_iff _ _ _).1 heq
  obtain ⟨a, ha, hra⟩ := ((lv c.k c.D c.Ω _ h.i unit').2.2 p' p₁ u₀ u₁ hu₀ hu₁).1 hiso
  refine ⟨p', B', M', a⁻¹, inv_mem ha, r2 d a⁻¹ p' p₁ p' hp₁ (r3 a p' p₁ hra), ⟨u₀, v₂, hu₀, hv2, ?_, hv2z⟩, hM'⟩
  rw [← Category.assoc, ← ht4]; exact g2

end IntegralClosureCorrespondence
end UnitaryShimuraModels
end
end
section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels
open AbS IntegralClosureCorrespondence CongruentChainConstruction ClosedImmersionIso

theorem liftEx_of_heckeFull_of_contract (db : ModelUniquenessDescent) (ob : ModuliObjectBaseChange) (bp : PointBaseChange) (bhm : HomBaseChange) (sl : SpecialPointIsReduction) (rel : RelCalc) (rc : RedCalc)
    (ws : SpecialisationMapProperties) (lv : LevelStructureCalculus) (act : Act) (ent : Entry) (she : ShEx) (hf : HeckeFull) (cr : CanRat) (ig : IgusaCalculus)
    (ct : Contract) (ir : IgusaOfEqualReduction) (la : LocAlg) : LiftEx := by
  intro c h B p M hfin hsm hT hStd
  obtain ⟨z, hz, -⟩ := (rc c h).1 p
  have hzf : z ≫ h.S.f = spm ((residue c.𝒪).comp h.r) := by
    obtain ⟨u, y, -, hy1, -, hy3⟩ := id hz
    rw [← hy3, Category.assoc, hy1, IntegralClosureCorrespondence.specMap_comp_specMap₁₈]
  obtain ⟨r, σ, hr, hσ1, hσ2, hσ3⟩ := fixedByFrobeniusPower_holds c h z hfin hzf
  obtain ⟨d, hd1, hd2⟩ := existsCanonicalQuotientElement_holds c r hr
  obtain ⟨B₁, ps, ys, Ns, hSH, hp0, hRel, hOv, hStd', hRed, hcg⟩ :=
    congruentPointChain_of_contract rc act cr ig ct rel c h B p M z r d σ hr hStd hd1 hd2 hσ1 hσ2 hσ3 hz
  obtain ⟨M₁, hM₁, H₁⟩ := hf c.k c.D h.i h.i d
  obtain ⟨M₂, hM₂, H₂⟩ := hf c.k c.D h.i h.i 1
  obtain ⟨Mt, hMt, hMt'⟩ := c.D.tors (c.l.col (Pi.single 0 ((uni c) ^ (r + 1))⁻¹))
  have hLm : 0 < M₁ * M₂ * Mt := Nat.mul_pos (Nat.mul_pos hM₁ hM₂) hMt
  obtain ⟨E⟩ := nonempty_env₂ (c := c) (h := h) cxOk_holds she hT d _ hLm
    (fun K _ _ s₀ S S' hi hp => H₁ _ hLm ⟨M₂ * Mt, by ring⟩ K s₀ S S' hi hp)
    (fun K _ _ s₀ S S' hi hp => H₂ _ hLm ⟨M₁ * Mt, by ring⟩ K s₀ S S' hi hp)
  have hLt : (M₁ * M₂ * Mt) • c.l.col (Pi.single 0 ((uni c) ^ (r + 1))⁻¹) ∈ c.D.Λ := by
    rw [mul_smul]; exact nsmul_mem hMt' _
  obtain ⟨p', B', M', a, ha, hRa, hRp, hsp⟩ := fix_ex db ob bp bhm sl closedSubschemeOfGenericPoint_holds cxY_holds quasiProjectiveStructure_holds torsionPointsFinite_holds rel rc ws lv act ent
    E hLt Ns hSH hRel hOv hStd' hRed hcg
  exact splitLiftOfFixedPoint_of_redCalc ws ig ir rc la rel act ent lv c h B B' p p' M M' z r d a hr hStd hd2 hz hRp ha hRa hsp

end UnitaryShimuraModels
end
end
