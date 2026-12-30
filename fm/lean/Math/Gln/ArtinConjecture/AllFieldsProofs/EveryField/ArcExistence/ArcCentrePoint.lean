import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ParallelLoci
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.CentreClosedPoint
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.UnitBallField
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.MovingCorner
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.PointOrdinarity
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.NewtonAlongLine
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.SaturationWitness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.ArcExistence
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An
open ArtinAllFields.Pat (OO)
open ArtinAllFields.EF.LocalAtP (PlainUniversalRingEmpty plainDataHom uP)

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {D : Setting p} {A : D.Cls} {W : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] {𝔫 : Sh.Num D.K}

section Minor
variable {R : Type} [CommRing R]

theorem minor_vec {κ ι : Type} [Fintype κ] [DecidableEq κ] (v : ι → κ → R) (𝔭 : Ideal R) [h𝔭 : 𝔭.IsPrime]
    (H : ∃ u ∉ 𝔭, ∀ y : κ → R, ∃ c : ι →₀ R, ∀ k, u * y k - c.sum (fun i a => a * v i k) ∈ 𝔭) :
    ∃ δ ∉ 𝔭, ∀ (C : Type) [Field C] (q : R →+* C), q δ ≠ 0 →
      Submodule.span C (Set.range fun i => fun k => q (v i k)) = ⊤ := by
  obtain ⟨u, hu, hy⟩ := H
  let K := FractionRing (R ⧸ 𝔭)
  let φ : R →+* K := (algebraMap (R ⧸ 𝔭) K).comp (Ideal.Quotient.mk 𝔭)
  have hφ : ∀ r, φ r = 0 ↔ r ∈ 𝔭 := by
    intro r
    simp only [φ, RingHom.comp_apply]
    rw [map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ 𝔭) K), Ideal.Quotient.eq_zero_iff_mem]
  have hu' : φ u ≠ 0 := fun h => hu ((hφ u).1 h)
  have hspan : Submodule.span K (Set.range fun i => fun k => φ (v i k)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [pi_eq_sum_univ x]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    obtain ⟨c, hc⟩ := hy (Pi.single k (1 : R))
    have e : (fun j => if k = j then (1 : K) else 0) = (φ u)⁻¹ • ∑ i ∈ c.support, φ (c i) • fun j => φ (v i j) := by
      funext j
      have h2 : φ (u * (Pi.single k (1 : R) : κ → R) j) = φ (c.sum fun i a => a * v i j) := by
        rw [← sub_eq_zero, ← map_sub]; exact (hφ _).2 (hc j)
      simp only [map_mul, Finsupp.sum, map_sum] at h2
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← h2]
      rw [inv_mul_cancel_left₀ hu']
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj, Ne.symm hkj]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  obtain ⟨b, hbs, hbspan, hbli⟩ := exists_linearIndependent K (Set.range fun i => fun k => φ (v i k))
  have hbfin : b.Finite := hbli.setFinite
  have : Fintype b := hbfin.fintype
  have hb' : Submodule.span K (Set.range ((↑) : b → κ → K)) = ⊤ := by rw [Subtype.range_coe, hbspan, hspan]
  have hcard : Fintype.card b = Fintype.card κ :=
    (Module.finrank_eq_card_basis (Module.Basis.mk hbli hb'.ge)).symm.trans (Module.finrank_fintype_fun_eq_card K)
  let e : κ ≃ b := Fintype.equivOfCardEq hcard.symm
  have hg : ∀ k, ∃ i, (fun j => φ (v i j)) = ((e k : b) : κ → K) := fun k => hbs (e k).2
  choose g hg using hg
  let A : Matrix κ κ R := Matrix.of fun k j => v (g k) j
  refine ⟨A.det, ?_, ?_⟩
  · intro hmem
    have h0 : φ A.det = 0 := (hφ _).2 hmem
    rw [RingHom.map_det] at h0
    have hli : LinearIndependent K (φ.mapMatrix A).row := by
      have : (φ.mapMatrix A).row = fun k => ((e k : b) : κ → K) := by
        funext k; rw [← hg k]; rfl
      rw [this]; exact hbli.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hli)).ne_zero h0
  · intro C _ q hq
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · exact eq_top_iff.2 fun x _ => by rw [Subsingleton.elim x 0]; exact zero_mem _
    have hU : IsUnit (q.mapMatrix A) := by
      rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]; exact hq.isUnit
    have hli := Matrix.linearIndependent_rows_iff_isUnit.2 hU
    rw [eq_top_iff, ← hli.span_eq_top_of_card_eq_finrank (by rw [Module.finrank_fintype_fun_eq_card])]
    refine Submodule.span_mono ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨g k, rfl⟩

theorem minor_mat {n : ℕ} {ι : Type} (f : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) R) (𝔭 : Ideal R) [𝔭.IsPrime]
    (h : ∃ u ∉ 𝔭, ∀ y ∈ (⊤ : Submodule R (Matrix (Fin (n + 1)) (Fin (n + 1)) R)), u • y ∈ Submodule.span R (Set.range f) ⊔ 𝔭 • ⊤) :
    ∃ δ ∉ 𝔭, ∀ (C : Type) [Field C] (q : R →+* C), q δ ≠ 0 →
      ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) C, M ∈ Submodule.span C (Set.range fun g => (f g).map q) := by
  obtain ⟨u, hu, hy⟩ := h
  have ht' : ∀ x ∈ (𝔭 • ⊤ : Submodule R (Matrix (Fin (n + 1)) (Fin (n + 1)) R)), ∀ i j, x i j ∈ 𝔭 := by
    intro x hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr m _ i j
      simpa using Ideal.mul_mem_right (m i j) 𝔭 hr
    · intro x y hx hy i j
      simpa using add_mem (hx i j) (hy i j)
  obtain ⟨δ, hδ, hq⟩ := minor_vec (κ := Fin (n + 1) × Fin (n + 1)) (fun g k => f g k.1 k.2) 𝔭 ⟨u, hu, fun y => by
    obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.1 (hy (Matrix.of fun i j => y (i, j)) trivial)
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hs
    refine ⟨c, fun k => ?_⟩
    have h1 := congrFun (congrFun hst k.1) k.2
    have hs' : (c.sum fun i a => a • f i) k.1 k.2 = c.sum fun i a => a * f i k.1 k.2 := by
      simp [Finsupp.sum, Matrix.sum_apply]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hs'] at h1
    have : u * y k - c.sum (fun i a => a * f i k.1 k.2) = t k.1 k.2 := by
      rw [← h1]; ring
    rw [this]; exact ht' t ht _ _⟩
  refine ⟨δ, hδ, fun C _ q hqδ M => ?_⟩
  have hs := hq C q hqδ
  let L := LinearEquiv.curry C C (Fin (n + 1)) (Fin (n + 1))
  have : Submodule.span C (Set.range fun g => (f g).map q) =
      (Submodule.span C (Set.range fun g => fun k : Fin (n + 1) × Fin (n + 1) => q (f g k.1 k.2))).map L.toLinearMap := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  rw [this, hs, Submodule.map_top, LinearEquiv.range]
  trivial

end Minor

omit [Fact (7 ≤ p)] [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] in
theorem x_sub_r_mem (S : D.K.Lev) (g : D.K.G) (i k : Fin (2 * D.b + 1)) :
    ((uP (OO W) D Empty (2 * D.b)).x g).y i k - (uP (OO W) D Empty (2 * D.b)).r ↑g i k ∈ LocalAtP.plainSolutionIdeal (OO W) 0 (↑D.F) S := by
  simp only [LocalAtP.plainSolutionIdeal, Ser.cut, Submodule.mem_iInf]
  intro B _ _ _ f _ hΦ
  have hx := congrArg (fun e => e.y i k) (hΦ.x g)
  simp only [uP, LocalAtP.Pl.of, RankInduction₂.Sol.of, RankInduction₂.ElementCoordinate.of, Matrix.add_apply, Matrix.of_apply] at hx ⊢
  rw [RingHom.mem_ker, map_sub, map_add, map_add, add_left_cancel hx, sub_self]

omit [Fact (7 ≤ p)] in
theorem gam_le : D.Γ ≤ D.K.G := by
  intro g hg
  have hg' := Subgroup.mem_inf.1 hg
  have h1 : (eps p) g = 1 := hg'.2
  exact D.mem_K g hg'.1 (by rw [h1]; simp)

omit [Fact (7 ≤ p)] [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] in
theorem c1_core (S : D.K.Lev) (m : ℕ) :
    RankInduction₂.Cond.ideal (OO W) { RankInduction₂.blk D 0 with zero := .univ } (uP (OO W) D Empty (2 * D.b)).toLoc ≤ LocalAtP.parallelDiagonalIdeal (OO W) 0 (LocalAtP.quiet D m) S := by
  refine Ideal.span_le.2 fun r hr => ?_
  cases hr with
  | zero j _ =>
    unfold LocalAtP.parallelDiagonalIdeal LocalAtP.conditionSolutionIdeal
    exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span (RankInduction₂.Cond.Eqn.zero j (Set.mem_univ _))))
  | w => exact LocalAtP.Lo.blk_core (b := 0) (Ideal.subset_span .w)
  | tri v g i k h => exact LocalAtP.Lo.blk_core (b := 0) (Ideal.subset_span (.tri v g i k h))
  | chr v g i => exact LocalAtP.Lo.blk_core (b := 0) (Ideal.subset_span (.chr v g i))
  | tors v g j h => exact LocalAtP.Lo.blk_core (b := 0) (Ideal.subset_span (.tors v g j h))
  | wt v g i h e hI => exact LocalAtP.Lo.blk_core (b := 0) (Ideal.subset_span (.wt v g i h e hI))
  | cut v g i k h => exact LocalAtP.Lo.blk_core (b := 0) (Ideal.subset_span (.cut v g i k h))
  | half v g i k h _ => exact h.elim
  | tie v g i k h => exact h.elim
  | modp a h _ => exact h.elim

omit [Fact (7 ≤ p)] [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] in
theorem centre_le_pt (𝔅 : LocalAtP.Bases (OO W) A) (a : ℕ) : ∀ᶠ S in RankInduction₂.high A, centreOf 𝔅 a S ≤ 𝔅.pt a (2 * D.b) := by
  filter_upwards [((𝔅.isBase a (2 * D.b)).isLocus).filter_mono RankInduction₂.high_le,
    (LocalAtP.Lo.eventually_far_un (𝔅.isBase a (2 * D.b))).filter_mono RankInduction₂.high_le] with S hL hU
  have h := LocalAtP.Lo.par_blk (D := D) (b := 0) (n := 2 * D.b)
  exact (hL { RankInduction₂.blk D 0 with zero := .univ } ⟨⟨h.1.1, h.1.2⟩, h.2, h.3, h.4⟩ ((c1_core S _).trans hU.core)).le

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
theorem point_core (𝔅 : LocalAtP.Bases (OO W) A) (a : ℕ) : ∀ᶠ S in RankInduction₂.high A, ∀ (𝔣 : RankInduction₂.Frame W (2 * D.b) S) (z : ParallelLocusPoint 𝔣 𝔫 (𝔅.P a _ 0 S)), z.IsGen →
    ∀ (C : CompleteFieldOverPadicComplex p) (e : 𝕆 (OO W) →+* C), Function.Injective e → IsPoint e →
      (∀ c : W, e (algebraMap (OO W) (𝕆 (OO W)) (MC.const W (OO W) c)) = algebraMap ℂ_[p] C (Ints.e c)) →
    ∀ T : Finset (PlainUniversalRingEmpty (OO W) D (2 * D.b)), (∀ h ∈ T, h ∉ centreOf 𝔅 a S) →
    ∃ q : PlainUniversalRingEmpty (OO W) D (2 * D.b) →+* C, centreOf 𝔅 a S ≤ RingHom.ker q ∧ (∀ h ∈ T, q h ≠ 0) ∧
      q.comp (algebraMap (OO W) _) = e.comp (algebraMap (OO W) (𝕆 (OO W))) ∧
      (∀ i, q ((uP (OO W) D Empty _).t i) = 0) ∧
      ((Ideal.Quotient.mk (RingHom.ker q)).comp (algebraMap (OO W) (PlainUniversalRingEmpty (OO W) D (2 * D.b)))).Finite ∧
      (∀ r, ‖q r‖ ≤ 1) ∧ (∀ r ∈ maximalIdeal (PlainUniversalRingEmpty (OO W) D (2 * D.b)), ‖q r‖ < 1) ∧
      ∀ q' : z.R →+* C, q'.comp z.s.toRingHom = q →
        ∀ u : D.B.PrimesAboveP D.K.K, D.B.place u.emb ∈ D.V →
          IsOrd (cpt ((z.rep !An.inP u).map q') u) D.h ∧ V2 (cpt ((z.rep !An.inP u).map q') u) ⊤ (D.h 0 - D.h ⊤) := by
  filter_upwards [((𝔅.isBase a (2 * D.b)).isLocus).filter_mono RankInduction₂.high_le,
    (LocalAtP.Lo.eventually_far_un (𝔅.isBase a (2 * D.b))).filter_mono RankInduction₂.high_le] with S hL hU
  intro 𝔣 z hz C e he hpt hc T hT
  have hpar := LocalAtP.Lo.par_blk (D := D) (b := 0) (n := 2 * D.b)
  have cpar : LocalAtP.IsPar { RankInduction₂.blk D 0 with zero := .univ } (2 * D.b) := ⟨⟨hpar.1.1, hpar.1.2⟩, hpar.2, hpar.3, hpar.4⟩
  have hl := hL { RankInduction₂.blk D 0 with zero := .univ } cpar ((c1_core S _).trans hU.core)
  set cz0 : RankInduction₂.Cond D.K := { RankInduction₂.blk D 0 with zero := .univ }
  change LocalAtP.IsLocus _ cz0 S (centreOf 𝔅 a S) at hl
  set 𝔓 := centreOf 𝔅 a S
  have q𝔓 : 𝔓.IsPrime := hl.min.1.1
  have le𝔓 : LocalAtP.conditionSolutionIdeal (OO W) 0 D.F cz0 S ≤ 𝔓 := hl.min.1.2
  have mp : ¬ cz0.modp := fun h => h.elim
  have hpn : (p : PlainUniversalRingEmpty (OO W) D (2 * D.b)) ∉ 𝔓 := fun h => mp (hl.p_mem.1 h)
  obtain ⟨us, hus, sm⟩ := (hU.smooth.mono q𝔓 (le_sup_left.trans le𝔓) hl.le).isOpen
  have st : LocalAtP.Std D (0 : LocalAtP.Exp Empty (2 * D.b)) D.F := LocalAtP.Lo.std
  haveI := st.isCNL_quotient_plainSolutionIdeal₂ (O := OO W) (S := S)
  obtain ⟨ua, hua, sat⟩ := sat_witness (le_sup_left (b := RankInduction₂.Cond.ideal (OO W) cz0 (uP (OO W) D Empty (2 * D.b)).toLoc)) le𝔓
    (hl.smooth 𝔓 q𝔓 le_rfl hl.le hl.avoids).2.ge
  set f : OO W →+* C := e.comp (algebraMap (OO W) (𝕆 (OO W))) with hf'
  have hf : IsPoint f := pointO e hpt
  obtain ⟨h1, h2⟩ := pt_small hf
  letI : Algebra (OO W) (C : Type) := f.toAlgebra
  haveI : CharZero (C : Type) := charZero_of_injective_algebraMap (algebraMap ℂ_[p] (C : Type)).injective
  have hinj : Function.Injective (algebraMap (OO W) (C : Type)) :=
    LocalAtP.TripodSolutions.EqualComponents.inj_of_finite (p := p) (A := OO W) (O := OO W) inferInstance _ (NeZero.ne _)
  set G := insert us (insert ua T) with hG
  have hG' : ∀ r ∈ G, r ∉ 𝔓 := by simpa [hG, hus, hua] using hT
  obtain ⟨Nm, z₁, hz₁, le₁, -, hX, -⟩ := LocalAtP.TripodSolutions.EqualComponents.exists_spread (p := p) (C := (C : Type)) q𝔓 (LocalAtP.RealPair.noeth hl) hpn (Algebra.ofId (OO W) _)
    (v₀ := Algebra.ofId (OO W) (C : Type)) (Module.Finite.of_surjective (Algebra.ofId (OO W) (C : Type)).rangeRestrict.toLinearMap (Algebra.ofId (OO W) (C : Type)).rangeRestrict_surjective)
    (by
      intro r hr
      have : r = 0 := hinj (by rw [map_zero]; exact hr)
      simp [this])
    (X := (G : Set (PlainUniversalRingEmpty (OO W) D (2 * D.b)))) G.finite_toSet.countable (F := 1) Polynomial.monic_one q𝔓 le_rfl
    (fun B _ _ φ _ => by rw [Polynomial.map_one]; exact ⟨Polynomial.Splits.one, fun k _ => by simp⟩)
  haveI := hz₁
  haveI := Nm.cnl
  haveI : CharZero Nm.Λ := ⟨fun m k h => Nat.cast_injective (R := (C : Type)) (by simpa using congrArg Subtype.val h)⟩
  have z0 : ∀ r ∈ G, z₁ r ≠ 0 := fun r hr h => hG' r hr (hX r hr h)
  have pl := (st.plainSolutionIdeal_le z₁).1 ((le_sup_left.trans le𝔓).trans le₁)
  obtain ⟨Fl, -, fl⟩ := LocalAtP.Lo.of_isPlLoc pl.toIsPlainLocalData ((LocalAtP.Lo.ideal_le_ker z₁).1 ((le_sup_right.trans le𝔓).trans le₁) : cz0.ideal (OO W) _ = ⊥)
  obtain ⟨F, hFc, hF, ball⟩ := ball_exists_field h1 h2 Nm
  haveI := hFc
  letI : Algebra ℤ_[p] Nm.Λ := ((algebraMap (OO W) Nm.Λ).comp (padicIntHom p (OO W))).toAlgebra
  have zc : ∀ b : ℤ_[p], Nm.Λ.val.toRingHom (algebraMap ℤ_[p] Nm.Λ b) = algebraMap (PadicAlgCl p) (C : Type) (algebraMap ℤ_[p] _ b) :=
    fun b => LocalAtP.CriticalPoints₂.Pn.algebraMap_padicIntHom_eq_algebraMap h1 b
  have ep (g : D.K.G) (h : ℤ) : (RankInduction₂.epow ℤ_[p] g h : Nm.Λ) = RankInduction₂.epow (OO W) g h :=
    congrArg (algebraMap (OO W) Nm.Λ) (map_padicIntHom₂ (padicIntHom p (OO W)) _)
  have toZ {v : RankInduction₂.WildPrime D.K} {y : Gal.Dec v.1 → Gal.Mat (2 * D.b) Nm.Λ} (h : LocalAtP.Lo.At cz0 v (OO W) Nm.Λ y) : LocalAtP.Lo.At cz0 v ℤ_[p] Nm.Λ y :=
    ⟨h.tri, h.one, h.mul, h.cont, h.tors, fun g i k m hI => (h.wt g i k m hI).trans (ep _ _).symm, h.cut, h.half, h.tie⟩
  have ofZ {v : RankInduction₂.WildPrime D.K} {y : Gal.Dec v.1 → Gal.Mat (2 * D.b) Nm.Λ} (h : LocalAtP.Lo.At cz0 v ℤ_[p] Nm.Λ y) : LocalAtP.Lo.At cz0 v (OO W) Nm.Λ y :=
    ⟨h.tri, h.one, h.mul, h.cont, h.tors, fun g i k m hI => (h.wt g i k m hI).trans (ep _ _), h.cut, h.half, h.tie⟩
  set P₀ := ((uP (OO W) D Empty (2 * D.b)).map z₁).toLoc with hP₀
  have small (v : RankInduction₂.WildPrime D.K) (g : Gal.Dec v.1) (i : Fin (2 * D.b + 1)) : ‖Nm.Λ.val.toRingHom (LocalAtP.Lo.ys P₀ v g i i) - 1‖ < 1 := by
    have e1 : LocalAtP.Lo.ys P₀ v g i i = P₀.δ v g i := congrArg (fun Q : RankInduction₂.Loc D.K (2 * D.b) Nm.Λ => Q.δ v g i) fl
    have e2 : P₀.δ v g i = 1 + z₁ (Ser.X (OO W) (.inl (.loc (.par (.δ v g i))))) := by
      simp [hP₀, LocalAtP.uP, LocalAtP.Pl.of, RankInduction₂.Sol.of, RankInduction₂.Loc.of, RankInduction₂.Par.of, RankInduction₂.Loc.map]
    rw [e1, e2, map_add, map_one, add_sub_cancel_left]
    exact (num_norm h1 h2 Nm).2 _ (IsLocalRing.mem_maximalIdeal _ |>.2 fun u => (IsLocalRing.mem_maximalIdeal _).1 (Ser.X_mem _) (hz₁.1 _ u))
  choose c hcl hcv using fun v => Corner.exists_dir (C := (C : Type)) Nm.Λ.val.toRingHom zc Subtype.val_injective F hF
    (fun x hx hn => ⟨⟨x, ball x hx hn⟩, rfl⟩) (fun u => num_cont h1 h2 Nm) (toZ (Fl.loc v)) (small v)
  obtain ⟨a', ha', arc⟩ := pt_exists_arc Nm cpar mp z₁ (le𝔓.trans le₁) (sm _ (RingHom.ker_isPrime z₁.toRingHom) ((le_sup_left.trans le𝔓).trans le₁) (z0 us (by simp [hG])))
    c (fun v x => ofZ (hcl v x))
  obtain ⟨π, hπ0, hπlt, -, hπ⟩ := exists_unif h1 h2 Nm
  have hinjπ : Function.Injective fun k : ℕ => a' * π ^ k := fun k m h => by
    have h' := congrArg (fun x : Nm.Λ => ‖(x : C)‖) (mul_left_cancel₀ ha' h)
    simp only [SubmonoidClass.coe_pow, norm_pow] at h'
    exact (pow_right_strictAnti₀ (norm_pos_iff.2 hπ0) hπlt).injective h'
  have good := hinjπ.tendsto_cofinite.eventually (Filter.eventually_all.2 hcv)
  rw [Nat.cofinite_eq_atTop] at good
  have avoid : ∀ᶠ k : ℕ in atTop, ∀ r ∈ G, ¬ π ^ k ∣ z₁ r := by
    refine (G.eventually_all).2 fun r hr => ?_
    have pos : 0 < ‖(z₁ r : C)‖ := norm_pos_iff.2 fun h => z0 r hr (Subtype.ext h)
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hπlt).eventually (gt_mem_nhds pos)] with k hk
    rintro ⟨w, hw⟩
    have : ‖(z₁ r : C)‖ ≤ ‖(π : C)‖ ^ k := by
      rw [hw]; simpa using mul_le_of_le_one_right (pow_nonneg (norm_nonneg (π : C)) k) ((num_norm h1 h2 Nm).1 w)
    linarith
  obtain ⟨k, k0, kv, kG⟩ := ((eventually_ge_atTop 1).and (good.and avoid)).exists
  have πm : π ∈ maximalIdeal Nm.Λ := (IsLocalRing.mem_maximalIdeal _).2 ((num_small h1 h2 Nm).2 hπlt)
  obtain ⟨y, near, mem, eq⟩ := arc (π ^ k) (Ideal.pow_mem_of_mem _ πm k k0)
  have yG : ∀ r ∈ G, y r ≠ 0 := fun r hr h => kG r hr (by simpa [h] using near r)
  haveI hy' : IsLocalHom y := (Ser.isLocalHom_iff y).2 fun i =>
    (Submodule.sub_mem_iff_left _ ((Ser.isLocalHom_iff z₁).1 hz₁ i)).1 (Ideal.mem_of_dvd _ (near _) (Ideal.pow_mem_of_mem _ πm k k0))
  have le𝔓y : 𝔓 ≤ RingHom.ker y := fun r hr => by
    have h : y (ua * r) = 0 := mem (sat r hr)
    rw [map_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (yG ua (by simp [hG]))
  set Y : LocalAtP.Lo.TriangularComponentFamily D (2 * D.b) Nm.Λ := fun v g => LocalAtP.Lo.ys P₀ v g + (a' * π ^ k) • c v g with hY
  refine ⟨Nm.Λ.val.toRingHom.comp y.toRingHom, fun r hr => ?_, fun r hr h => yG r (by simp [hG, hr]) (Subtype.ext h), ?_, fun j => ?_, ?_, fun r => (num_norm h1 h2 Nm).1 (y r),
    fun r hr => (num_norm h1 h2 Nm).2 (y r) (fun u => hr (hy'.1 r u)), fun q' hq' u hu => ?_⟩
  · show ((y r : Nm.Λ) : C) = 0
    rw [show y r = 0 from le𝔓y hr]; rfl
  · ext r
    show ((y (algebraMap (OO W) _ r) : Nm.Λ) : C) = f r
    rw [AlgHom.commutes]; rfl
  · show ((y ((uP (OO W) D Empty _).t j) : Nm.Λ) : C) = 0
    rw [show y ((uP (OO W) D Empty _).t j) = 0 from le𝔓y ((hl.t_mem j).2 (Set.mem_univ _))]; rfl
  · exact ker_finite Nm y
  · have hq (r) : q' (z.s r) = (y r : C) := RingHom.congr_fun hq' r
    refine Frame.main z hz u q' hu (fun j => ?_) (fun v i h => ?_) (fun v g => (Y v g).map Nm.Λ.val) (fun v hv g i k' l => ?_) (fun v g => ?_) (fun v i k' => ?_) (fun v hv => kv v hv) (fun b => ?_)
    · show q' (z.s ((uP (OO W) D Empty _).t j)) = 0
      rw [hq, show y ((uP (OO W) D Empty _).t j) = 0 from le𝔓y ((hl.t_mem j).2 (Set.mem_univ _))]; rfl
    · change q' (z.s (((uP (OO W) D Empty _).j v).y i i)) = 0 at h
      rw [hq] at h
      have e1 : ((uP (OO W) D Empty (2 * D.b)).j v).y i i = 1 + Ser.X (OO W) (.inl (.j v (.y i i))) := by
        simp [LocalAtP.uP, LocalAtP.Pl.of, RankInduction₂.Sol.of, RankInduction₂.ElementCoordinate.of]
      have hu' : IsUnit (((uP (OO W) D Empty (2 * D.b)).j v).y i i) := by
        rw [e1]
        by_contra hn
        exact (maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 ((Submodule.add_mem_iff_left _ (Ser.X_mem _)).1 ((IsLocalRing.mem_maximalIdeal _).2 hn)))
      exact (hu'.map y).ne_zero (Subtype.ext h)
    · have := (hcl v (a' * π ^ k)).tri g i k' (by simpa [hv, Gal.Out] using l)
      simp [hY, this]
    · ext i k'
      show q' (z.s (((uP (OO W) D Empty _).c v g).y i k')) = _
      rw [hq, show y (((uP (OO W) D Empty _).c v g).y i k') = LocalAtP.Lo.par Y v g i k' from congrArg (fun Q : RankInduction₂.Loc D.K (2 * D.b) Nm.Λ => (Q.c v g).y i k') eq]
      unfold LocalAtP.Lo.par; split <;> rfl
    · exact (num_cont h1 h2 Nm).1 ((hcl v (a' * π ^ k)).cont i k')
    · rw [const_algebraMap_padicInt b, ← z.s.commutes]
      exact (hq _).trans ((congrArg Subtype.val (y.commutes _)).trans (zc b))

theorem arc_point (𝔅 : LocalAtP.Bases (OO W) A) (a : ℕ) : ∀ᶠ S in RankInduction₂.high A, ∀ (𝔣 : RankInduction₂.Frame W (2 * D.b) S) (z : ParallelLocusPoint 𝔣 𝔫 (𝔅.P a _ 0 S)), z.IsGen →
    ∀ (C : CompleteFieldOverPadicComplex p) (e : 𝕆 (OO W) →+* C), Function.Injective e → IsPoint e →
      (∀ c : W, e (algebraMap (OO W) (𝕆 (OO W)) (MC.const W (OO W) c)) = algebraMap ℂ_[p] C (Ints.e c)) →
    ∀ T : Finset (PlainUniversalRingEmpty (OO W) D (2 * D.b)), (∀ h ∈ T, h ∉ centreOf 𝔅 a S) →
    ∃ q : PlainUniversalRingEmpty (OO W) D (2 * D.b) →+* C, centreOf 𝔅 a S ≤ RingHom.ker q ∧ (∀ h ∈ T, q h ≠ 0) ∧
      q.comp (algebraMap (OO W) _) = e.comp (algebraMap (OO W) (𝕆 (OO W))) ∧
      (∀ i, q ((uP (OO W) D Empty _).t i) = 0) ∧
      ((Ideal.Quotient.mk (RingHom.ker q)).comp (algebraMap (OO W) (PlainUniversalRingEmpty (OO W) D (2 * D.b)))).Finite ∧
      (∀ r, ‖q r‖ ≤ 1) ∧ (∀ r ∈ maximalIdeal (PlainUniversalRingEmpty (OO W) D (2 * D.b)), ‖q r‖ < 1) ∧
      ∀ q' : z.R →+* C, q'.comp z.s.toRingHom = q →
        (∀ a : Matrix (Fin D.N) (Fin D.N) C, a ∈ Submodule.span C (Set.range fun g => ((z.sol.x g).y).map q')) ∧
        ∀ u : D.B.PrimesAboveP D.K.K, D.B.place u.emb ∈ D.V →
          IsOrd (cpt ((z.rep !An.inP u).map q') u) D.h ∧ V2 (cpt ((z.rep !An.inP u).map q') u) ⊤ (D.h 0 - D.h ⊤) := by
  filter_upwards [point_core 𝔅 a, centre_le_pt 𝔅 a] with S hS hle
  have := (𝔅.isBase a (2 * D.b)).prime
  obtain ⟨δ, hδ, hspan⟩ := minor_mat _ _ (𝔅.isBase a (2 * D.b)).spans
  intro 𝔣 z hz C e he hpt hc T hT
  obtain ⟨q, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS 𝔣 z hz C e he hpt hc (insert δ T)
    (by intro h hh; rcases Finset.mem_insert.1 hh with rfl | hh; exacts [fun hc => hδ (hle hc), hT h hh])
  refine ⟨q, h1, fun h hh => h2 h (Finset.mem_insert_of_mem hh), h3, h4, h5, h6, h7, fun q' hq' => ⟨fun m => ?_, h8 q' hq'⟩⟩
  have key : (fun g => ((z.sol.x g).y).map q') = fun g : D.K.G => ((uP (OO W) D Empty (2 * D.b)).r ↑g).map q := by
    funext g; ext i k
    have hmem : ((uP (OO W) D Empty (2 * D.b)).x g).y i k - (uP (OO W) D Empty (2 * D.b)).r ↑g i k ∈ 𝔅.P a _ 0 S :=
      hz.sol (by unfold LocalAtP.conditionSolutionIdeal; exact Ideal.mem_sup_left (x_sub_r_mem S g i k))
    have h0 : z.s (((uP (OO W) D Empty (2 * D.b)).x g).y i k - (uP (OO W) D Empty (2 * D.b)).r ↑g i k) = 0 := by
      rw [← RingHom.mem_ker, hz.ker]; exact hmem
    have h0' : q (((uP (OO W) D Empty (2 * D.b)).x g).y i k - (uP (OO W) D Empty (2 * D.b)).r ↑g i k) = 0 := by
      rw [← hq']; exact (congrArg q' h0).trans (map_zero q')
    rw [map_sub, sub_eq_zero] at h0'
    simp only [Matrix.map_apply]; rw [← h0', ← hq']; rfl
  rw [key]
  refine Submodule.span_mono ?_ (hspan C q (h2 δ (Finset.mem_insert_self δ T)) m)
  rintro _ ⟨g, rfl⟩
  exact ⟨⟨g, gam_le g.2⟩, rfl⟩

end ArtinAllFieldsProofs.ArcExistence
