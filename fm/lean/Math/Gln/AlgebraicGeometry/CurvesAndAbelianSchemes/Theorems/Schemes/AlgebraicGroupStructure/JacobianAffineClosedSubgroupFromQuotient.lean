import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.AffineHom
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_pullback_iso_pullback_of_comp_eq_one_iff

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace KernelTorsorIso

variable {k : Type u} [CommRing k]

theorem map_one {G Q : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} {fQ : Q ⟶ Spec (CommRingCat.of k)}
    (L : RelativeGroupLaw k f) (LQ : RelativeGroupLaw k fQ) (q : SchemeHomOver f fQ)
    (hq : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) :
    NeronModelInfra.schemeHomOverComp (L.one t) q = LQ.one t := by
  letI := LQ.pointGroup t
  have h : NeronModelInfra.schemeHomOverComp (L.one t) q * NeronModelInfra.schemeHomOverComp (L.one t) q =
      NeronModelInfra.schemeHomOverComp (L.one t) q := by
    show LQ.mul t _ _ = _
    rw [← hq, L.one_mul]
  exact mul_eq_right.mp h

theorem map_inv {G Q : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} {fQ : Q ⟶ Spec (CommRingCat.of k)}
    (L : RelativeGroupLaw k f) (LQ : RelativeGroupLaw k fQ) (q : SchemeHomOver f fQ)
    (hq : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp (L.inv t x) q = LQ.inv t (NeronModelInfra.schemeHomOverComp x q) := by
  letI := LQ.pointGroup t
  have h : NeronModelInfra.schemeHomOverComp (L.inv t x) q * NeronModelInfra.schemeHomOverComp x q = 1 := by
    show LQ.mul t _ _ = LQ.one t
    rw [← hq, L.inv_mul_cancel, map_one L LQ q hq]
  exact eq_inv_of_mul_eq_one_left h

theorem inv_natural {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
    {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (t' : T' ⟶ Spec (CommRingCat.of k))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv t x) =
      L.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by
  letI := L.pointGroup t'
  have h : GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv t x) * GoodReductionJacobian.schemeHomOverComp ψ hψ x = 1 := by
    show L.mul t' _ _ = L.one t'
    rw [← L.mul_natural, L.inv_mul_cancel, L.one_natural]
  exact eq_inv_of_mul_eq_one_left h

end KernelTorsorIso

theorem solution
    (k : Type u) [CommRing k]
    {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f)
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i]
    {Q : Scheme.{u}} (fQ : Q ⟶ Spec (CommRingCat.of k)) (LQ : RelativeGroupLaw k fQ)
    (q : SchemeHomOver f fQ)
    (hq : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
    (hker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp x q = LQ.one t ↔
        ∃ y : SchemeHomOver t (i ≫ f),
          NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x) :
    ∃ e : pullback q.1 q.1 ≅ pullback (i ≫ f) f, e.hom ≫ pullback.snd (i ≫ f) f = pullback.snd q.1 q.1 := by
  classical

  let t : pullback q.1 q.1 ⟶ Spec (CommRingCat.of k) := pullback.snd q.1 q.1 ≫ f
  have hfst : pullback.fst q.1 q.1 ≫ f = t := by
    show _ = pullback.snd q.1 q.1 ≫ f
    calc pullback.fst q.1 q.1 ≫ f = (pullback.fst q.1 q.1 ≫ q.1) ≫ fQ := by rw [Category.assoc, q.2]
      _ = (pullback.snd q.1 q.1 ≫ q.1) ≫ fQ := by rw [pullback.condition]
      _ = pullback.snd q.1 q.1 ≫ f := by rw [Category.assoc, q.2]
  let x : SchemeHomOver t f := ⟨pullback.fst q.1 q.1, hfst⟩
  let y : SchemeHomOver t f := ⟨pullback.snd q.1 q.1, rfl⟩
  have hxy : NeronModelInfra.schemeHomOverComp x q = NeronModelInfra.schemeHomOverComp y q :=
    Subtype.ext pullback.condition

  let z : SchemeHomOver t f := L.mul t x (L.inv t y)
  have hz : NeronModelInfra.schemeHomOverComp z q = LQ.one t := by
    letI := LQ.pointGroup t
    show NeronModelInfra.schemeHomOverComp (L.mul t x (L.inv t y)) q = 1
    rw [hq, KernelTorsorIso.map_inv L LQ q hq, hxy]
    exact mul_inv_cancel _
  obtain ⟨n, hn⟩ := (hker t z).mp hz
  have hn1 : n.1 ≫ i = z.1 := congrArg Subtype.val hn

  let t' : pullback (i ≫ f) f ⟶ Spec (CommRingCat.of k) := pullback.snd (i ≫ f) f ≫ f
  let n' : SchemeHomOver t' (i ≫ f) := ⟨pullback.fst (i ≫ f) f, pullback.condition⟩
  let y' : SchemeHomOver t' f := ⟨pullback.snd (i ≫ f) f, rfl⟩
  let in' : SchemeHomOver t' f := NeronModelInfra.schemeHomOverComp n' (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)
  have hin' : NeronModelInfra.schemeHomOverComp in' q = LQ.one t' := (hker t' in').mpr ⟨n', rfl⟩
  let w : SchemeHomOver t' f := L.mul t' in' y'
  have hw : w.1 ≫ q.1 = y'.1 ≫ q.1 := by
    have := hq t' in' y'
    rw [hin', LQ.one_mul] at this
    exact congrArg Subtype.val this

  let φ : pullback q.1 q.1 ⟶ pullback (i ≫ f) f :=
    pullback.lift n.1 (pullback.snd q.1 q.1) (by rw [n.2])
  let ψ : pullback (i ≫ f) f ⟶ pullback q.1 q.1 := pullback.lift w.1 y'.1 hw
  have hφ : φ ≫ t' = t := by show φ ≫ pullback.snd _ _ ≫ f = _; rw [pullback.lift_snd_assoc]
  have hψ : ψ ≫ t = t' := by show ψ ≫ pullback.snd _ _ ≫ f = _; rw [pullback.lift_snd_assoc]

  have hφin : GoodReductionJacobian.schemeHomOverComp φ hφ in' = z :=
    Subtype.ext (by simp only [GoodReductionJacobian.schemeHomOverComp_coe, in', NeronModelInfra.schemeHomOverComp_coe,
      n', φ, pullback.lift_fst_assoc, hn1])
  have hφy : GoodReductionJacobian.schemeHomOverComp φ hφ y' = y :=
    Subtype.ext (by simp only [GoodReductionJacobian.schemeHomOverComp_coe, y', y, φ, pullback.lift_snd])
  have hψx : GoodReductionJacobian.schemeHomOverComp ψ hψ x = w :=
    Subtype.ext (by simp only [GoodReductionJacobian.schemeHomOverComp_coe, x, ψ, pullback.lift_fst])
  have hψy : GoodReductionJacobian.schemeHomOverComp ψ hψ y = y' :=
    Subtype.ext (by simp only [GoodReductionJacobian.schemeHomOverComp_coe, y, y', ψ, pullback.lift_snd])
  refine ⟨⟨φ, ψ, ?_, ?_⟩, pullback.lift_snd _ _ _⟩
  ·
    apply pullback.hom_ext
    · rw [Category.assoc, Category.id_comp]
      show φ ≫ ψ ≫ pullback.fst q.1 q.1 = x.1
      rw [pullback.lift_fst]
      have : GoodReductionJacobian.schemeHomOverComp φ hφ w = x := by
        show GoodReductionJacobian.schemeHomOverComp φ hφ (L.mul t' in' y') = x
        rw [L.mul_natural, hφin, hφy]
        show L.mul t (L.mul t x (L.inv t y)) y = x
        rw [L.mul_assoc, L.inv_mul_cancel, L.mul_one]
      exact congrArg Subtype.val this
    · rw [Category.assoc, Category.id_comp]
      show φ ≫ ψ ≫ pullback.snd q.1 q.1 = pullback.snd q.1 q.1
      rw [pullback.lift_snd, pullback.lift_snd]
  ·
    apply pullback.hom_ext
    · rw [Category.assoc, Category.id_comp]
      show ψ ≫ φ ≫ pullback.fst (i ≫ f) f = pullback.fst (i ≫ f) f
      rw [pullback.lift_fst, ← cancel_mono i, Category.assoc, hn1]
      have : GoodReductionJacobian.schemeHomOverComp ψ hψ z = in' := by
        show GoodReductionJacobian.schemeHomOverComp ψ hψ (L.mul t x (L.inv t y)) = in'
        rw [L.mul_natural, KernelTorsorIso.inv_natural, hψx, hψy]
        show L.mul t' (L.mul t' in' y') (L.inv t' y') = in'
        rw [L.mul_assoc, L.mul_inv_cancel, L.mul_one]
      exact congrArg Subtype.val this
    · rw [Category.assoc, Category.id_comp]
      show ψ ≫ φ ≫ pullback.snd (i ≫ f) f = pullback.snd (i ≫ f) f
      rw [pullback.lift_snd, pullback.lift_snd]
end S_GoodReductionJacobian_RelativeGroupLaw_exists_pullback_iso_pullback_of_comp_eq_one_iff
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_pullback_iso_pullback_of_comp_eq_one_iff
    (k : Type u) [CommRing k]
    {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f)
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i]
    {Q : Scheme.{u}} (fQ : Q ⟶ Spec (CommRingCat.of k)) (LQ : RelativeGroupLaw k fQ)
    (q : SchemeHomOver f fQ)
    (hq : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
    (hker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp x q = LQ.one t ↔
        ∃ y : SchemeHomOver t (i ≫ f),
          NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x) :
    ∃ e : pullback q.1 q.1 ≅ pullback (i ≫ f) f, e.hom ≫ pullback.snd (i ≫ f) f = pullback.snd q.1 q.1 := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_pullback_iso_pullback_of_comp_eq_one_iff.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_connectedSpace_pullback_of_comp_eq_one_iff

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace LiftConn

variable {k : Type u} [Field k]

section grp

variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
  {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))

lemma mul_inv_mul_cancel (x y : SchemeHomOver t f) :
    L.mul t x (L.mul t (L.inv t x) y) = y := by
  rw [← L.mul_assoc, L.mul_inv_cancel, L.one_mul]

lemma eq_one_of_mul_self (a : SchemeHomOver t f) (h : L.mul t a a = a) : a = L.one t := by
  calc a = L.mul t (L.one t) a := (L.one_mul t a).symm
    _ = L.mul t (L.mul t (L.inv t a) a) a := by rw [L.inv_mul_cancel]
    _ = L.mul t (L.inv t a) (L.mul t a a) := by rw [L.mul_assoc]
    _ = L.mul t (L.inv t a) a := by rw [h]
    _ = L.one t := L.inv_mul_cancel t a

end grp

section main

variable {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
  {N : Scheme.{u}} (i : N ⟶ G)
  {Q : Scheme.{u}} {fQ : Q ⟶ Spec (CommRingCat.of k)} (LQ : RelativeGroupLaw k fQ)
  (q : SchemeHomOver f fQ)
  (hq : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
    NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
      LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
  (hker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
    NeronModelInfra.schemeHomOverComp x q = LQ.one t ↔
      ∃ y : SchemeHomOver t (i ≫ f),
        NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x)

include hq in

lemma comp_one_eq_one {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) :
    NeronModelInfra.schemeHomOverComp (L.one t) q = LQ.one t := by
  apply eq_one_of_mul_self LQ t
  rw [← hq, L.one_mul]

include hq in

lemma comp_inv_mul_eq_one {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x y : SchemeHomOver t f)
    (h : NeronModelInfra.schemeHomOverComp x q = NeronModelInfra.schemeHomOverComp y q) :
    NeronModelInfra.schemeHomOverComp (L.mul t (L.inv t x) y) q = LQ.one t := by
  rw [hq, ← h, ← hq, L.inv_mul_cancel, comp_one_eq_one L LQ q hq]

include hq hker in

theorem connectedSpace_pullback [GeometricallyConnected (i ≫ f)] [Surjective q.1]
    {K : Type u} [Field K] (y : Spec (CommRingCat.of K) ⟶ Q) :
    ConnectedSpace ↑(pullback q.1 y) := by
  classical
  let F : Scheme.{u} := pullback q.1 y
  let prG : F ⟶ G := pullback.fst q.1 y
  let prK : F ⟶ Spec (CommRingCat.of K) := pullback.snd q.1 y
  have hcond : prG ≫ q.1 = prK ≫ y := pullback.condition
  have hqf : q.1 ≫ fQ = f := q.2

  obtain ⟨s0⟩ : Nonempty ↑(Spec (CommRingCat.of K)) := inferInstance
  obtain ⟨p, -⟩ := prK.surjective s0

  let pt : Spec (F.residueField p) ⟶ F := F.fromSpecResidueField p
  let σ : Spec (F.residueField p) ⟶ Spec (CommRingCat.of k) := pt ≫ prK ≫ y ≫ fQ

  let NK : Scheme.{u} := pullback (i ≫ f) σ
  have hNK : ConnectedSpace ↑NK :=
    pullback_of_geometrically (GeometricallyConnected.geometrically_connectedSpace (f := i ≫ f))
      _ σ
  let tN : NK ⟶ Spec (CommRingCat.of k) := pullback.snd (i ≫ f) σ ≫ σ
  have hNcond : pullback.fst (i ≫ f) σ ≫ i ≫ f = pullback.snd (i ≫ f) σ ≫ σ := by
    simpa only [Category.assoc] using (pullback.condition (f := i ≫ f) (g := σ))
  let x1 : SchemeHomOver tN f :=
    ⟨pullback.snd (i ≫ f) σ ≫ pt ≫ prG, by
      simp only [tN, σ, Category.assoc, ← hqf]
      rw [reassoc_of% hcond]⟩
  let x2 : SchemeHomOver tN f := ⟨pullback.fst (i ≫ f) σ ≫ i, by
      simp only [tN, Category.assoc]; exact hNcond⟩
  have hx2 : NeronModelInfra.schemeHomOverComp x2 q = LQ.one tN := by
    refine (hker tN x2).mpr ⟨⟨pullback.fst (i ≫ f) σ, hNcond⟩, ?_⟩
    exact Subtype.ext rfl

  let θG : NK ⟶ G := (L.mul tN x1 x2).1
  have hθG : θG ≫ q.1 = (pullback.snd (i ≫ f) σ ≫ pt ≫ prK) ≫ y := by
    have h1 : θG ≫ q.1 = (NeronModelInfra.schemeHomOverComp (L.mul tN x1 x2) q).1 := rfl
    rw [h1, hq, hx2, LQ.mul_one]
    show (pullback.snd (i ≫ f) σ ≫ pt ≫ prG) ≫ q.1 = _
    simp only [Category.assoc, hcond]
  let θ : NK ⟶ F := pullback.lift θG (pullback.snd (i ≫ f) σ ≫ pt ≫ prK) hθG

  let FK : Scheme.{u} := pullback prK (pt ≫ prK)
  let π : FK ⟶ F := pullback.fst prK (pt ≫ prK)
  have hFKcond : π ≫ prK = pullback.snd prK (pt ≫ prK) ≫ pt ≫ prK := pullback.condition
  have hπ : Function.Surjective π := π.surjective
  let tF : FK ⟶ Spec (CommRingCat.of k) := π ≫ prK ≫ y ≫ fQ
  let uu : SchemeHomOver tF f := ⟨π ≫ prG, by
      simp only [tF, Category.assoc, ← hqf]
      rw [reassoc_of% hcond]⟩
  let pK : SchemeHomOver tF f := ⟨pullback.snd prK (pt ≫ prK) ≫ pt ≫ prG, by
      simp only [tF, Category.assoc, ← hqf]
      rw [reassoc_of% hcond, ← reassoc_of% hFKcond]⟩
  have hpu : NeronModelInfra.schemeHomOverComp pK q = NeronModelInfra.schemeHomOverComp uu q := by
    apply Subtype.ext
    show (pullback.snd prK (pt ≫ prK) ≫ pt ≫ prG) ≫ q.1 = (π ≫ prG) ≫ q.1
    simp only [Category.assoc, hcond]
    rw [← reassoc_of% hFKcond]
  have hx : NeronModelInfra.schemeHomOverComp (L.mul tF (L.inv tF pK) uu) q = LQ.one tF :=
    comp_inv_mul_eq_one L LQ q hq tF pK uu hpu
  obtain ⟨n, hn⟩ := (hker tF _).mp hx
  have hn1 : n.1 ≫ i = (L.mul tF (L.inv tF pK) uu).1 := congrArg Subtype.val hn
  have hψw : n.1 ≫ i ≫ f = pullback.snd prK (pt ≫ prK) ≫ σ := by
    rw [n.2]
    simp only [tF, σ]
    rw [← reassoc_of% hFKcond]
  let ψ : FK ⟶ NK := pullback.lift n.1 (pullback.snd prK (pt ≫ prK)) hψw
  have hψt : ψ ≫ tN = tF := by
    simp only [ψ, tN, pullback.lift_snd_assoc, tF, σ]
    rw [← reassoc_of% hFKcond]
  have hψθG : ψ ≫ θG = π ≫ prG := by
    have hnat := L.mul_natural tN tF ψ hψt x1 x2
    have e1 : GoodReductionJacobian.schemeHomOverComp ψ hψt x1 = pK := by
      apply Subtype.ext
      simp only [GoodReductionJacobian.schemeHomOverComp_coe, x1, pK, ψ, pullback.lift_snd_assoc]
    have e2 : GoodReductionJacobian.schemeHomOverComp ψ hψt x2 = L.mul tF (L.inv tF pK) uu := by
      apply Subtype.ext
      simp only [GoodReductionJacobian.schemeHomOverComp_coe, x2, ψ, pullback.lift_fst_assoc]
      exact hn1
    have hval := congrArg Subtype.val hnat
    rw [e1, e2, mul_inv_mul_cancel L tF pK uu] at hval
    simpa only [GoodReductionJacobian.schemeHomOverComp_coe] using hval
  have hψθ : ψ ≫ θ = π := by
    apply pullback.hom_ext
    · simp only [θ, Category.assoc, pullback.lift_fst]
      exact hψθG
    · simp only [θ, Category.assoc, pullback.lift_snd]
      simp only [ψ, pullback.lift_snd_assoc]
      exact hFKcond.symm
  have hθ : Function.Surjective θ := by
    intro z
    obtain ⟨w, rfl⟩ := hπ z
    exact ⟨ψ w, by rw [← Scheme.Hom.comp_apply, hψθ]⟩
  exact hθ.connectedSpace θ.continuous

include hq hker in
theorem geometricallyConnected [GeometricallyConnected (i ≫ f)] [Surjective q.1] :
    GeometricallyConnected q.1 := by
  refine ⟨fun K _ y Z fst snd h => ?_⟩
  have : ConnectedSpace ↑(pullback q.1 y) := connectedSpace_pullback L i LQ q hq hker y
  exact (h.isoPullback.inv.surjective).connectedSpace h.isoPullback.inv.continuous

include hq hker in
theorem connectedSpace_preimage [GeometricallyConnected (i ≫ f)] [Surjective q.1]
    (h : ℕ) [SmoothOfRelativeDimension h q.1]
    {M : Scheme.{u}} (j : M ⟶ Q) [ConnectedSpace ↑M] :
    ConnectedSpace ↑(pullback j q.1) := by
  have : GeometricallyConnected q.1 := geometricallyConnected L i LQ q hq hker
  have : Smooth q.1 := SmoothOfRelativeDimension.smooth h q.1
  have : UniversallyOpen q.1 := inferInstance
  infer_instance

end main

end LiftConn

theorem solution
    (k : Type u) [Field k]
    {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f)
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i]
    {Q : Scheme.{u}} (fQ : Q ⟶ Spec (CommRingCat.of k)) (LQ : RelativeGroupLaw k fQ)
    (q : SchemeHomOver f fQ)
    (hq : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
    (hker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp x q = LQ.one t ↔
        ∃ y : SchemeHomOver t (i ≫ f),
          NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x)
    [IsAffine N] [GeometricallyConnected (i ≫ f)]
    (h : ℕ) [SmoothOfRelativeDimension h q.1] [Surjective q.1] [QuasiCompact q.1]
    {M : Scheme.{u}} (j : M ⟶ Q) [IsClosedImmersion j] [ConnectedSpace M] :
    ConnectedSpace ↥(pullback q.1 j) := by
  have : GeometricallyConnected q.1 := LiftConn.geometricallyConnected L i LQ q hq hker
  have : Smooth q.1 := SmoothOfRelativeDimension.smooth h q.1
  have : UniversallyOpen q.1 := inferInstance
  infer_instance
end S_GoodReductionJacobian_RelativeGroupLaw_connectedSpace_pullback_of_comp_eq_one_iff
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.connectedSpace_pullback_of_comp_eq_one_iff
    (k : Type u) [Field k]
    {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f)
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i]
    {Q : Scheme.{u}} (fQ : Q ⟶ Spec (CommRingCat.of k)) (LQ : RelativeGroupLaw k fQ)
    (q : SchemeHomOver f fQ)
    (hq : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
    (hker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp x q = LQ.one t ↔
        ∃ y : SchemeHomOver t (i ≫ f),
          NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x)
    [IsAffine N] [GeometricallyConnected (i ≫ f)]
    (h : ℕ) [SmoothOfRelativeDimension h q.1] [Surjective q.1] [QuasiCompact q.1]
    {M : Scheme.{u}} (j : M ⟶ Q) [IsClosedImmersion j] [ConnectedSpace M] :
    ConnectedSpace ↥(pullback q.1 j) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_connectedSpace_pullback_of_comp_eq_one_iff.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isAffine_isClosedImmersion_of_isAffine_of_comp_eq_one_iff

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace ChevalleyAffineSubgroupLift

variable {k : Type u} [CommRing k]

theorem map_one {G Q : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} {fQ : Q ⟶ Spec (CommRingCat.of k)}
    (L : RelativeGroupLaw k f) (LQ : RelativeGroupLaw k fQ) (q : SchemeHomOver f fQ)
    (hq : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) :
    NeronModelInfra.schemeHomOverComp (L.one t) q = LQ.one t := by
  letI := LQ.pointGroup t
  have h : NeronModelInfra.schemeHomOverComp (L.one t) q * NeronModelInfra.schemeHomOverComp (L.one t) q =
      NeronModelInfra.schemeHomOverComp (L.one t) q := by
    show LQ.mul t _ _ = _
    rw [← hq, L.one_mul]
  exact mul_eq_right.mp h

theorem map_inv {G Q : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} {fQ : Q ⟶ Spec (CommRingCat.of k)}
    (L : RelativeGroupLaw k f) (LQ : RelativeGroupLaw k fQ) (q : SchemeHomOver f fQ)
    (hq : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp (L.inv t x) q = LQ.inv t (NeronModelInfra.schemeHomOverComp x q) := by
  letI := LQ.pointGroup t
  have h : NeronModelInfra.schemeHomOverComp (L.inv t x) q * NeronModelInfra.schemeHomOverComp x q = 1 := by
    show LQ.mul t _ _ = LQ.one t
    rw [← hq, L.inv_mul_cancel, map_one L LQ q hq]
  exact eq_inv_of_mul_eq_one_left h

end ChevalleyAffineSubgroupLift

theorem solution
    (k : Type u) [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f)
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] [IsAffine N] [GeometricallyConnected (i ≫ f)]
    {Q : Scheme.{u}} (fQ : Q ⟶ Spec (CommRingCat.of k)) (LQ : RelativeGroupLaw k fQ)
    (q : SchemeHomOver f fQ) (h : ℕ) [SmoothOfRelativeDimension h q.1] [Surjective q.1]
    [QuasiCompact q.1]
    (hq : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
    (hker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp x q = LQ.one t ↔
        ∃ y : SchemeHomOver t (i ≫ f),
          NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x)
    {M : Scheme.{u}} (j : M ⟶ Q) [IsClosedImmersion j] [IsAffine M] [ConnectedSpace M]
    (LM : RelativeGroupLaw k (j ≫ fQ)) (m : ℕ) [SmoothOfRelativeDimension m (j ≫ fQ)]
    (hj : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (j ≫ fQ)),
      NeronModelInfra.schemeHomOverComp (LM.mul t x y) (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ) =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ))
          (NeronModelInfra.schemeHomOverComp y (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ))) :
    ∃ (P : Scheme.{u}) (ι : P ⟶ G) (LP : RelativeGroupLaw k (ι ≫ f)),
      IsClosedImmersion ι ∧ IsAffine P ∧ ConnectedSpace P ∧
      SmoothOfRelativeDimension (h + m) (ι ≫ f) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (ι ≫ f)),
        NeronModelInfra.schemeHomOverComp (LP.mul t x y) (⟨ι, rfl⟩ : SchemeHomOver (ι ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨ι, rfl⟩ : SchemeHomOver (ι ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨ι, rfl⟩ : SchemeHomOver (ι ≫ f) f))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
        (∃ y : SchemeHomOver t (ι ≫ f),
            NeronModelInfra.schemeHomOverComp y (⟨ι, rfl⟩ : SchemeHomOver (ι ≫ f) f) = x) ↔
          ∃ z : SchemeHomOver t (j ≫ fQ),
            NeronModelInfra.schemeHomOverComp z (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ) =
              NeronModelInfra.schemeHomOverComp x q) := by
  classical

  let P : Scheme.{u} := pullback q.1 j
  let ι : P ⟶ G := pullback.fst q.1 j
  let π : P ⟶ M := pullback.snd q.1 j
  have hιf : ι ≫ f = π ≫ j ≫ fQ := by
    show pullback.fst q.1 j ≫ f = pullback.snd q.1 j ≫ j ≫ fQ
    calc pullback.fst q.1 j ≫ f = (pullback.fst q.1 j ≫ q.1) ≫ fQ := by rw [Category.assoc, q.2]
      _ = (pullback.snd q.1 j ≫ j) ≫ fQ := by rw [pullback.condition]
      _ = pullback.snd q.1 j ≫ j ≫ fQ := by rw [Category.assoc]

  haveI : Flat q.1 := by haveI := SmoothOfRelativeDimension.smooth h q.1; infer_instance
  have hqaff : IsAffineHom q.1 := by
    haveI : MorphismProperty.DescendsAlong (@IsAffineHom : MorphismProperty Scheme.{u})
        (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
      AlgebraicGeometry.IsAffineHom.descendsAlong_surjective_inf_flat_inf_quasiCompact
    obtain ⟨e, he⟩ :=
      GoodReductionJacobian.RelativeGroupLaw.exists_pullback_iso_pullback_of_comp_eq_one_iff k f L i fQ LQ q hq hker
    haveI : IsAffineHom (pullback.snd (i ≫ f) f) := MorphismProperty.pullback_snd _ _ inferInstance
    have hsnd : IsAffineHom (pullback.snd q.1 q.1) := by
      rw [← he]; infer_instance
    exact MorphismProperty.of_pullback_snd_of_descendsAlong (P := @IsAffineHom)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (f := q.1) (g := q.1)
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hsnd
  haveI : IsAffineHom π := MorphismProperty.pullback_snd _ _ hqaff
  have hPaff : IsAffine P := isAffine_of_isAffineHom π

  let toG : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}, SchemeHomOver t (ι ≫ f) → SchemeHomOver t f :=
    fun a => NeronModelInfra.schemeHomOverComp a (⟨ι, rfl⟩ : SchemeHomOver (ι ≫ f) f)
  let toM : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}, SchemeHomOver t (ι ≫ f) → SchemeHomOver t (j ≫ fQ) :=
    fun a => ⟨a.1 ≫ π, by rw [Category.assoc, ← hιf, ← Category.assoc]; exact a.2⟩
  have hGM : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (a : SchemeHomOver t (ι ≫ f)),
      NeronModelInfra.schemeHomOverComp (toG a) q =
        NeronModelInfra.schemeHomOverComp (toM a) (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ) := by
    intro T t a
    apply Subtype.ext
    show (a.1 ≫ ι) ≫ q.1 = (a.1 ≫ π) ≫ j
    rw [Category.assoc, Category.assoc, pullback.condition]

  let mkP : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t f) (z : SchemeHomOver t (j ≫ fQ)),
      NeronModelInfra.schemeHomOverComp x q = NeronModelInfra.schemeHomOverComp z (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ) →
      SchemeHomOver t (ι ≫ f) :=
    fun x z hxz => ⟨pullback.lift x.1 z.1 (congrArg Subtype.val hxz), by
      rw [← Category.assoc]; erw [pullback.lift_fst]; exact x.2⟩
  have toG_mkP : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t f) (z : SchemeHomOver t (j ≫ fQ))
      (hxz : NeronModelInfra.schemeHomOverComp x q = NeronModelInfra.schemeHomOverComp z (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ)),
      toG (mkP x z hxz) = x := fun x z hxz => Subtype.ext (pullback.lift_fst _ _ _)
  have toM_mkP : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t f) (z : SchemeHomOver t (j ≫ fQ))
      (hxz : NeronModelInfra.schemeHomOverComp x q = NeronModelInfra.schemeHomOverComp z (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ)),
      toM (mkP x z hxz) = z := fun x z hxz => Subtype.ext (pullback.lift_snd _ _ _)
  have toG_inj : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (a b : SchemeHomOver t (ι ≫ f)),
      toG a = toG b → a = b := fun a b hab =>
    Subtype.ext ((cancel_mono ι).mp (congrArg Subtype.val hab))
  have toG_comp : ∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (t' : T' ⟶ Spec (CommRingCat.of k))
      (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (c : SchemeHomOver t (ι ≫ f)),
      toG (GoodReductionJacobian.schemeHomOverComp ψ hψ c) = GoodReductionJacobian.schemeHomOverComp ψ hψ (toG c) :=
    fun t t' ψ hψ c => Subtype.ext (Category.assoc _ _ _)
  let LP : RelativeGroupLaw k (ι ≫ f) :=
    { mul := fun t a b => mkP (L.mul t (toG a) (toG b)) (LM.mul t (toM a) (toM b))
        (by rw [hq, hj, hGM, hGM])
      one := fun t => mkP (L.one t) (LM.one t)
        (by rw [ChevalleyAffineSubgroupLift.map_one L LQ q hq, ChevalleyAffineSubgroupLift.map_one LM LQ ⟨j, rfl⟩ hj])
      inv := fun t a => mkP (L.inv t (toG a)) (LM.inv t (toM a))
        (by rw [ChevalleyAffineSubgroupLift.map_inv L LQ q hq, ChevalleyAffineSubgroupLift.map_inv LM LQ ⟨j, rfl⟩ hj, hGM])
      mul_assoc := fun t a b c => toG_inj _ _ (by simp only [toG_mkP]; rw [L.mul_assoc])
      one_mul := fun t a => toG_inj _ _ (by simp only [toG_mkP]; rw [L.one_mul])
      mul_one := fun t a => toG_inj _ _ (by simp only [toG_mkP]; rw [L.mul_one])
      inv_mul_cancel := fun t a => toG_inj _ _ (by simp only [toG_mkP]; rw [L.inv_mul_cancel])
      mul_natural := fun t t' ψ hψ a b => toG_inj _ _ (by
        rw [toG_comp]
        simp only [toG_mkP]
        rw [L.mul_natural, toG_comp, toG_comp]) }
  refine ⟨P, ι, LP, MorphismProperty.pullback_fst _ _ ‹IsClosedImmersion j›, hPaff, ?_, ?_, ?_, ?_⟩
  ·
    exact GoodReductionJacobian.RelativeGroupLaw.connectedSpace_pullback_of_comp_eq_one_iff k f L i fQ LQ q hq hker h j
  · haveI := smoothOfRelativeDimension_isStableUnderBaseChange h
    haveI : SmoothOfRelativeDimension h π := MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension h) _ _ inferInstance
    rw [hιf]; infer_instance
  · intro T t a b
    exact toG_mkP (L.mul t (toG a) (toG b)) (LM.mul t (toM a) (toM b)) (by rw [hq, hj, hGM, hGM])
  · intro T t x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨toM a, (hGM a).symm⟩
    · rintro ⟨z, hz⟩
      exact ⟨mkP x z hz.symm, toG_mkP x z hz.symm⟩
end S_GoodReductionJacobian_RelativeGroupLaw_exists_isAffine_isClosedImmersion_of_isAffine_of_comp_eq_one_iff
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_isAffine_isClosedImmersion_of_isAffine_of_comp_eq_one_iff
    (k : Type u) [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f)
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] [IsAffine N] [GeometricallyConnected (i ≫ f)]
    {Q : Scheme.{u}} (fQ : Q ⟶ Spec (CommRingCat.of k)) (LQ : RelativeGroupLaw k fQ)
    (q : SchemeHomOver f fQ) (h : ℕ) [SmoothOfRelativeDimension h q.1] [Surjective q.1]
    [QuasiCompact q.1]
    (hq : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
    (hker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp x q = LQ.one t ↔
        ∃ y : SchemeHomOver t (i ≫ f),
          NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x)
    {M : Scheme.{u}} (j : M ⟶ Q) [IsClosedImmersion j] [IsAffine M] [ConnectedSpace M]
    (LM : RelativeGroupLaw k (j ≫ fQ)) (m : ℕ) [SmoothOfRelativeDimension m (j ≫ fQ)]
    (hj : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (j ≫ fQ)),
      NeronModelInfra.schemeHomOverComp (LM.mul t x y) (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ) =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ))
          (NeronModelInfra.schemeHomOverComp y (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ))) :
    ∃ (P : Scheme.{u}) (ι : P ⟶ G) (LP : RelativeGroupLaw k (ι ≫ f)),
      IsClosedImmersion ι ∧ IsAffine P ∧ ConnectedSpace P ∧
      SmoothOfRelativeDimension (h + m) (ι ≫ f) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (ι ≫ f)),
        NeronModelInfra.schemeHomOverComp (LP.mul t x y) (⟨ι, rfl⟩ : SchemeHomOver (ι ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨ι, rfl⟩ : SchemeHomOver (ι ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨ι, rfl⟩ : SchemeHomOver (ι ≫ f) f))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
        (∃ y : SchemeHomOver t (ι ≫ f),
            NeronModelInfra.schemeHomOverComp y (⟨ι, rfl⟩ : SchemeHomOver (ι ≫ f) f) = x) ↔
          ∃ z : SchemeHomOver t (j ≫ fQ),
            NeronModelInfra.schemeHomOverComp z (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ) =
              NeronModelInfra.schemeHomOverComp x q) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isAffine_isClosedImmersion_of_isAffine_of_comp_eq_one_iff.solution
end
