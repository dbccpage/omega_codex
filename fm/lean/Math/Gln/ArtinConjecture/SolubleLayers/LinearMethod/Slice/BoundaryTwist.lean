import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.DominantTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.BoundaryTwist.AnticyclotomicHomomorphism
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.BoundaryTwist.SimpleZeros
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.BoundaryTwist.BoundaryCurve
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.ExistenceOfSolutions
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Charts
open G (Spec Full SkewPair polys rk deg Distinct)
open G.Can (BundledLayer Case Ker)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O O' ι κ σ : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe}

theorem Meas.Laws.exists_family (hM : M.Laws) {T : SliceModulus D} {z : σ → Marked p} (h : IsPairs T z) (l : ∀ i, G.Line D.toR (z i).w) :
    ∃ y : Gen X, T ≤ y.x.T ∧ y.x.Anti ∧ (∀ i, y.x.Passes (pairs D z i)) ∧
      ∃ a : Cl D.K.toSubgroup y.x.T.S →ₜ* Multiplicative ℤ_[p], (∀ w ∈ y.x.T.S, ∃ g ∈ w.D, g ∈ D.K ∧ a (cl D.K _ g) ≠ 1) ∧
        (∃ w ∉ D.pR, ∃ g ∈ w.I, g ∈ D.K ∧ a (cl D.K _ g) ≠ 1) ∧
        ∀ g ∈ D.K, a (cl D.K _ g) ≠ 1 → ∀ P : Polynomial X.Λ, y.V.red (P.eval₂ y.x.tw.coef (y.x.tw.ch g)) = 0 → ∀ n, P.coeff n ∈ X.𝔓 := by
  obtain ⟨S, a, kill, free, ell, mv, q, qT, τ, τI, aτ⟩ := SliceBoundaryTwist.exists_char h
  obtain ⟨B, _, _, _, j, _, P, hP, inj, ov, hb⟩ := SliceBoundaryTwist.exists_zeros hM l h.good
  choose b b1 b2 b3 b4 using hb
  have hp : (p : B) ∈ P := by simpa using ov.ge X.p_mem
  obtain ⟨χ, -, χ1, χb⟩ := free.exists_char _ (IsLocalRing.le_maximalIdeal hP.ne_top hp) b b1
  obtain ⟨O, _, _, i, f, 𝔮, _, ii, rfl, f1, f2, f3⟩ := SliceBoundaryTwist.exists_curve S.edge a ell j P hp χ χ1
  obtain ⟨Ω, _, _, _, _, -⟩ := LagrangianBundles.exists_algClosure O
  let _ := (i.comp j).toAlgebra
  have iΩ := FaithfulSMul.algebraMap_injective O Ω
  have : CharZero Ω := charZero_of_injective_ringHom (f := (algebraMap O Ω).comp (i.comp j)) (iΩ.comp (ii.comp inj))
  have := LagrangianBundles.uncountable_of_padic (((algebraMap O Ω).comp (i.comp j)).comp (algebraMap ℤ_[p] _))
  obtain ⟨V, k, k1, k2⟩ := exists_val (X := X) (algebraMap O Ω) 𝔮 (((RingHom.injective_iff_ker_eq_bot _).1 iΩ).trans_le bot_le) ov
  have ik : Injective k := .of_comp (f := V.inc) (by rwa [← k1] at iΩ)
  let T' : SliceModulus D := ⟨T.lv ⊔ ⟨S.S, S.level⟩, fun _ h => .inl (T.R_subset h), fun w => Or.imp (T.cStable w) (S.cStable w),
    fun w h n => h.elim (T.good w · n) fun h => (S.good w h n).1⟩
  have le : S.S ⊆ T'.S := Set.subset_union_right
  let x : Pt X V.O := ⟨T', (k.comp f).comp (proj X le)⟩
  let π := (D.classGroupToMinusQuotient S.S).comp (Cl.map le_rfl le)
  have hπ (g : D.GK) : π (cl D.K T'.S g) = D.toT S.S g := congrArg (D.classGroupToMinusQuotient S.S) ((Cl.map_cl _ _ g.2).trans (cl_coe g))
  have iw (r) : x.tw.iwasawaTwist r = k (f (algebraMap _ _ (Iwasawa.push X.Λ π (Iwasawa.mapCoeff _ (.id X.Λ) r)))) :=
    congrArg (k.comp f) (Edge.map_algebraMap (isHom_proj le) (.id X.Λ) r)
  have co : x.tw.coef = (k.comp i).comp j := RingHom.ext fun r => (iw _).trans (by
    rw [Iwasawa.mapCoeff_algebraMap, AlgHom.commutes]; exact congrArg k (f1 r))
  have ch (g : D.GK) : x.tw.ch g = k (f (S.edge.univ X.Λ (D.toT S.S g))) := (iw _).trans (by
    rw [Iwasawa.mapCoeff_of, Iwasawa.push_of, hπ, Edge.coe_univ])
  have an : x.Anti := ⟨S, le, _, rfl⟩
  have ha (g : D.GK) : a.comp π (cl D.K T'.S g) = a (D.toT S.S g) := congrArg a (hπ g)
  refine ⟨⟨Ω, V, x, by rw [co]; exact ik.comp (ii.comp inj), fun r => by rw [co, ← ov]; exact k2 _⟩, Set.subset_union_left, an,
    hM.passes_pairs an fun s => ?_, a.comp π, fun w hw => ?_, ⟨q, fun m => qT (m.elim (T.lv.level.2 ·) (T.R_subset ·)), τ, τI, τ.2, (ha τ).trans_ne aτ⟩,
    fun g hg n H (e : V.red (H.eval₂ x.tw.coef (x.tw.ch g)) = 0) m => ov.le ?_⟩
  · have e : x.tw.ch (z s).φ = k.comp i (b s) := (ch ⟨_, (h.deep s).isFrob.1⟩).trans (by rw [f2 _ (kill s).2, χb]; rfl)
    refine ⟨h.deep s, not_or_intro (h.notMem s) (kill s).1, ?_, ?_, ?_⟩
    · rw [e, co, ← Polynomial.hom_eval₂, b2, map_zero]
    · rw [e, co, ← Polynomial.hom_eval₂, V.isUnit_iff]; exact mt (k2 _).1 (b3 s)
    · rw [e, co, ← map_neg, ← Polynomial.hom_eval₂, V.isUnit_iff]; exact mt (k2 _).1 (b4 s)
  · obtain ⟨g, m, n⟩ := mv w hw
    exact ⟨g, m, g.2, (ha g).trans_ne n⟩
  · rw [ch ⟨g, hg⟩, co, ← Polynomial.eval₂_map, ← Polynomial.hom_eval₂, k2] at e
    simpa using f3 _ ((ha ⟨g, hg⟩).symm.trans_ne n) _ e m

end ArtinSoluble.L.SliceTheory
