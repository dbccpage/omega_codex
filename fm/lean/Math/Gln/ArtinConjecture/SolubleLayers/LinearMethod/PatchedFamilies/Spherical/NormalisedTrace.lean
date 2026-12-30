import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Spherical.IntegralTraces
import Gln.ArtinConjecture.GaloisFields.Families.TraceApproximation.RationalLimit
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Density
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.SimpleUnobstructed
import Gln.ArtinConjecture.GaloisFields.Families.SimplePoints.RankAtPoint
noncomputable section
namespace ArtinSoluble.SphericalTraceIntegrality
open ArtinGalois.Fam Filter Topology Polynomial
open DworkFamily.St (Ql)
local notation:10000 n "!" => Nat.factorial n
variable {B : ArtinGalois.Fam.Base} {D : Datum B} {c : Coef B} {H : Type} {C : Cx D c H} {R : ℕ} (bd : ∀ n, C.rk n D.β ≤ R)

include bd in
theorem cohomologyDim_dvd_factorial {n} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} (h : C.hdim (f.comp (prT D c n)) D.β ≠ 0) : C.hdim (f.comp (prT D c n)) D.β ∣ R ! :=
  Nat.dvd_factorial (Nat.pos_of_ne_zero h) ((Nat.sub_le ..).trans ((Submodule.finrank_le _).trans (by
    rw [Module.finrank_fin_fun, ArtinGaloisProofs.f6_kt1.rk_pt]; exact bd n)))

include bd in
theorem trace_root (h : H) : ∃ Q : (bT D c)[X], Q.Monic ∧ ∀ n (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) z, C.hdim (f.comp (prT D c n)) D.β ≠ 0 →
    C.TrOn (f.comp (prT D c n)) h (C.hdim (f.comp (prT D c n)) D.β * z) → Q.eval₂ (f.comp (prT D c n)) (R ! * z) = 0 := by
  let T (r) : Matrix (Fin r) (Fin r) (bT D c) := fun a b n =>
    if k : a.1 < C.rk n D.β ∧ b.1 < C.rk n D.β then algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (C.opH n h D.β ⟨a, k.1⟩ ⟨b, k.2⟩) else 0
  obtain ⟨Q, m, k⟩ := sum_roots (Ql B.p) (monic_prod_of_monic (Finset.Iic R) _ fun r _ => (T r).charpoly_monic) R !
  refine ⟨Q, m, fun n f z ne ⟨x, M, _, ind, act, tr⟩ => ?_⟩
  obtain ⟨d, e⟩ := cohomologyDim_dvd_factorial bd ne
  have := k (f.comp (prT D c n)) (d • M.charpoly.roots) (by simp [IsAlgClosed.card_roots_eq_natDegree, e, mul_comm]) fun r m => by
    rw [eval₂_finset_prod]
    refine Finset.prod_eq_zero (Finset.mem_Iic.2 ((ArtinGaloisProofs.f6_kt1.rk_pt n f (C.rk · D.β)).trans_le (bd n))) ?_
    rw [← eval_map, ← Matrix.charpoly_map]
    exact root_sub (fun _ => ArtinGaloisProofs.f7_71.hY_mulVec_mem_Bc C n f h) ind act (isRoot_of_mem_roots (Multiset.mem_of_mem_nsmul m))
  rwa [Multiset.sum_nsmul, ← Matrix.trace_eq_sum_roots_charpoly, tr, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, mul_comm d, ← e] at this

variable [CanP] {φ₀ : RamanujanSelberg.G D.K D.N → ℂ}

structure Ap {𝔊 : Loci D c} (𝓕 : FamilyThroughAnchor 𝔊 φ₀) where
  χ : Arith D
  x : 𝓕.TT →+* Ql B.p
  φ : ℕ → RamanujanSelberg.G D.K D.N → ℂ
  appr : 𝓕.Appr χ x φ
  sph : ∀ᶠ n in hyperfilter ℕ, ArtinGalois.Aut.Sph (φ n)

def Ap.f {𝔊 : Loci D c} {𝓕 : FamilyThroughAnchor 𝔊 φ₀} (j : Ap 𝓕) : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p := j.appr.2.1.choose
theorem Ap.spec {𝔊 : Loci D c} {𝓕 : FamilyThroughAnchor 𝔊 φ₀} (j : Ap 𝓕) :
    (∀ᶠ n in hyperfilter ℕ, IsForm n j.χ (j.φ n) ∧ EvF n j.χ (j.φ n) (j.f n)) ∧ ArtinGalois.Fam.IsLim (j.x.comp 𝓕.πT) j.f := j.appr.2.1.choose_spec

variable (up : Up) (fake : FamilyThroughAnchorTheorems)
include up fake

theorem Ap.dense {𝔊 : Loci D c} (𝓕 : FamilyThroughAnchor 𝔊 φ₀) (a) (h : ∀ j : Ap 𝓕, j.x a = 0) : a = 0 := of_not_not fun n => by
  obtain ⟨H, C, rfl, h0, -⟩ := up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨⟨-, -, -, -, _, -, -, -, ex, -⟩, -, -, -, -, -, -, -, -, d, -⟩ := (fake B D c H C 𝓕.can h0).2 _ 𝓕
  obtain ⟨χ, x, _, ⟨cl, -⟩, n⟩ := d a n
  obtain ⟨φ, l, s⟩ := (ex χ (x.comp (algebraMap 𝓕.A _)) cl).1
  exact n (h ⟨χ, x, φ, ⟨cl, l, s.mono fun _ => (·.2)⟩, s.mono fun _ => (·.1)⟩)

theorem Ap.unr {𝔊 : Loci D c} {𝓕 : FamilyThroughAnchor 𝔊 φ₀} {w} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) (u : UnrAt w φ₀) (j : Ap 𝓕) : ∀ᶠ n in hyperfilter ℕ, UnrAt w (j.φ n) := by
  obtain ⟨H, C, rfl, h0, -⟩ := up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨⟨-, -, -, -, _, -, -, -, -, d⟩, -⟩ := (fake B D c H C 𝓕.can h0).2 _ 𝓕
  exact (d j.χ (j.x.comp (algebraMap 𝓕.A _)) j.φ j.appr.1 ⟨j.appr.2.1, j.sph.and j.appr.2.2⟩).mono fun n d => (d.2.1 w hw).2 u

include bd in
theorem trace_lim (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hC : C.FamilyComplexHypotheses ∧ C.OperatorEigenvalueHypotheses) {𝓕 : FamilyThroughAnchor C.loci φ₀} (h : H) :
    (∀ j : Ap 𝓕, ∀ᶠ n in hyperfilter ℕ, C.hdim ((j.f n).comp (prT D c n)) D.β ≠ 0) ∧ ∀ z : Ap 𝓕 → ℕ → Ql B.p,
    (∀ j : Ap 𝓕, ∀ᶠ n in hyperfilter ℕ, C.TrOn ((j.f n).comp (prT D c n)) h (C.hdim ((j.f n).comp (prT D c n)) D.β * z j n)) →
    ∃ a, ∀ j, Tendsto (R ! * z j ·) (hyperfilter ℕ) (𝓝 (j.x a)) := by
  obtain ⟨u, v, v0, k⟩ := TwistedEulerPolynomialsAnalytic.pTr_holds up hO hS (densityImplication_holds hO) fake B D c H C _ 𝓕 hC.1 hC.2 h
  choose ne s t s0 e k using fun j : Ap 𝓕 => k _ _ _ j.appr j.f j.spec.1 j.spec.2
  refine ⟨ne, fun z tr => ?_⟩
  have lim (j) := ((k j _ (tr j)).congr' ((ne j).mono fun n h => mul_div_cancel_left₀ (z j n) (Nat.cast_ne_zero.2 h))).const_mul (R ! : Ql B.p)
  obtain ⟨Q, m, root⟩ := trace_root bd h
  have : IsIntegrallyClosed 𝓕.TT := ((fake B D c H C 𝓕.can hC.1).2 _ 𝓕).2.2.2.2.2.2.1
  obtain ⟨a, ea⟩ := dvd_of_dense (Ap.dense up fake 𝓕) (u := R ! * u) v0 (m.map 𝓕.πT) fun j => ⟨R ! * (j.x (t j) / j.x (s j)), by
    have := congrArg j.x (e j)
    simp only [map_mul, map_natCast, ← mul_div_assoc, eq_div_iff (s0 j)] at this ⊢
    linear_combination (R ! : Ql B.p) * this, by
    refine tendsto_nhds_unique_of_eventuallyEq ?_ tendsto_const_nhds (((ne j).and (tr j)).mono fun n a => root n _ _ a.1 a.2)
    rw [eval₂_map]
    simp only [eval₂_eq_sum_range]
    exact tendsto_finset_sum _ fun i _ => (j.spec.2 _).mul ((lim j).pow i)⟩
  refine ⟨a, fun j => ?_⟩
  convert lim j using 2
  rw [← mul_div_assoc, eq_div_iff (s0 j), ← map_natCast j.x, ← map_mul, ← map_mul]
  exact congrArg _ (mul_left_cancel₀ v0 (by linear_combination (R ! : 𝓕.TT) * e j - s j * ea))
end ArtinSoluble.SphericalTraceIntegrality
