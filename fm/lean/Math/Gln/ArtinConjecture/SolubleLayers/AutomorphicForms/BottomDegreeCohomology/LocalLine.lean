import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.ParabolicSubgroups
open Matrix
open scoped Kronecker Matrix.Norms.Operator
namespace ArtinSoluble.X.F3
open LocalHarmonicAnalysis UnitaryBaseChange

namespace BotLoc
open UnitaryBaseChange.Sy UnitaryBaseChange.ExteriorWeightCohomology UnitaryBaseChange.ExteriorMultiplicationMatrices AutomorphicCohomology.ComplexPlaceStatements
variable {N d d' r : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {k : Fin N → ℤ}

def Deg {E : Type} [Zero E] (r : ℕ) (v : Finset (ιP N) × δ → E) : Prop := ∀ p, p.1.card ≠ r → v p = 0

theorem Deg.mul {v : Finset (ιP N) × δ → ℂ} (h : Deg r v) {A : Matrix (Finset (ιP N) × δ) (Finset (ιP N) × δ) ℂ}
    (hA : ∀ p q, A p q ≠ 0 → q.1.card = p.1.card) : Deg r (A *ᵥ v) := fun p hp =>
  Finset.sum_eq_zero fun q _ => mul_eq_zero_of_ne_zero_imp_eq_zero fun e => h q ((hA p q e).trans_ne hp)

theorem Deg.lam {v : Finset (ιP N) × δ → ℂ} (h : Deg r v) (A : Matrix (ιP N) (ιP N) ℂ) (B : Matrix δ δ ℂ) : Deg r ((Lam A ⊗ₖ B) *ᵥ v) :=
  h.mul fun p q e => by_contra fun n => left_ne_zero_of_mul e (Lam_deg' A p.1 q.1 (Ne.symm n))

def Line (c : (complexGLSymmetricSpace N).CoefficientSystem δ) (k : Fin N → ℤ) (r : ℕ) : Prop :=
  ∃ v, v ≠ 0 ∧ HasTorusWeight c k v ∧ Deg r v ∧ ∀ u, HasTorusWeight c k u → Deg r u → ∃ t : ℂ, u = t • v

open AutomorphicCohomology.PermutedWeightBasis AutomorphicCohomology.TorusWeightExponents AutomorphicCohomology.TorusWeightDegree in
theorem line {a b : Fin N → ℤ} {ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ} {ξ' : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d' ℂ} {s : ℝ} {c} {π : Equiv.Perm (Fin N)}
    (ha : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (hb : DefiniteUnitaryGroup.IsHighestWeightRep b ξ') (hc : IsTensorCoefficientSystem ξ ξ' s c) (hk : ∀ i, k i = b (π i).rev - a (π i) - twoRhoArrangement π i) : Line c k (N * (N - 1) / 2) := by
  obtain ⟨B1, B1', x, k1, p1, p1', x0, xa, xs, t1⟩ := perm_basis ha π
  obtain ⟨B2, B2', y, k2, p2, p2', y0 : ∀ i, _ = b (π i).rev, ya, ys, t2⟩ := perm_basis hb (π.trans Fin.revPerm)
  have hA := AutomorphicCohomology.TorusWeightExponents.core hc p1 p1' p2 p2' t1 t2
  obtain ⟨S, hS : S.map (eN N).toEmbedding = _⟩ := (eN N).finsetCongr.surjective (positivePairs (twoRhoArrangement π))
  have cS : S.card = N * (N - 1) / 2 := by rw [← AutomorphicCohomology.PermutedWeightBasis.card_pos π, ← hS, Finset.card_map]
  have inj {u v} (e : WeightBasisChange (N := N) B1' B2' *ᵥ u = WeightBasisChange B1' B2' *ᵥ v) : u = v := by
    simpa only [mulVec_mulVec, ai_mul_am_eq_one p1 p2, one_mulVec] using congrArg (InverseBasisChangeMatrix B1 B2 *ᵥ ·) e
  obtain ⟨v, dv, hv⟩ : ∃ v, Deg (N * (N - 1) / 2) v ∧ WeightBasisChange B1' B2' *ᵥ v = Pi.single (S, k1, k2) 1 :=
    ⟨InverseBasisChangeMatrix B1 B2 *ᵥ Pi.single (S, k1, k2) 1, Deg.lam (fun p h => Pi.single_eq_of_ne (by rintro rfl; exact h cS) _) _ _,
      by rw [mulVec_mulVec, weightBasisChange_mul_Ai p1' p2', one_mulVec]⟩
  refine ⟨v, fun e => by simpa [e] using hv.symm, fun z hz => inj ?_, dv, fun u hu du => ⟨(WeightBasisChange B1' B2' *ᵥ u) (S, k1, k2), inj (funext fun q => ?_)⟩⟩
  · rw [mulVec_smul, mulVec_mulVec, hA, ← mulVec_mulVec, hv, diagonal_mulVec_single, ← Pi.single_smul, mul_one, smul_eq_mul, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun i _ => ?_]
    rw [← zpow_add₀ (fun e => by simpa [e] using hz i), ← zpow_zero (z i)]
    have := twoRhoArrangement_wt π i
    congr 1; simp only [AutomorphicCohomology.TorusWeightExponents.mm, hS, x0, y0, hk]; omega
  rw [mulVec_smul, hv]
  by_cases e : q = (S, k1, k2)
  · simp [e]
  rw [Pi.smul_apply, Pi.single_eq_of_ne e, smul_zero]
  contrapose! e
  have w (i) : wtS (q.1.map (eN N).toEmbedding) i + x q.2.1 i - y q.2.2 i = a (π i) - b (π i).rev + twoRhoArrangement π i := by
    have := wt_ne hA hu e i
    rw [hk, AutomorphicCohomology.TorusWeightExponents.mm] at this; omega
  obtain ⟨fX, fY⟩ := force π _ (xa _ _ strictAnti_rr.antitone) (ya _ _ strictAnti_rr.antitone) w
  have e1 : q.2.1 = k1 := by_contra fun h => (xs _ h _ strictAnti_rr).ne fX
  have e2 : q.2.2 = k2 := by_contra fun h => (ys _ h _ strictAnti_rr).ne fY
  replace w (i) : wtS (q.1.map (eN N).toEmbedding) i = twoRhoArrangement π i := by have := w i; rw [e1, e2, x0, y0] at this; omega
  refine Prod.ext (Finset.eq_of_subset_of_card_le ?_ ((not_imp_comm.1 (du.lam _ _ q) e).trans cS.symm).le).symm (Prod.ext e1 e2)
  rw [← Finset.map_subset_map (f := (eN N).toEmbedding), hS, ← off_eq (twoRhoArrangement_inj π) (twoRhoArrangement_wt π) w]
  exact Finset.filter_subset _ _

open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E LocalHarmonicAnalysis.Lr.G UnitaryBaseChange.Wt AutomorphicCohomology.PrincipalSeriesWeightVector AutomorphicCohomology.FrobeniusReciprocityComplex in
theorem frob {c : (complexGLSymmetricSpace N).CoefficientSystem δ} {Y : SymplecticTransfer.URep (GL (Fin N) ℂ)} {u₀ : Y.E} (h0 : u₀ ≠ 0)
    (m : Maps (MonoidHom.id _) (Submodule.span ℂ (principalSeriesKFinite fun i => chC (k i) 0)) (LocalHarmonicAnalysis.Lr.MatrixCoefficientModule Y u₀)) (l : Line c k r)
    (hW : ∀ p q, ∃ F, SmoothG F ∧ ∀ κ ∈ UnitaryMaximalCompact ℂ (Fin N), F κ = c.W κ p q) :
    ∃ x₀ : Finset (ιP N) × δ → Y.E, x₀ ≠ 0 ∧ ∀ x : Finset (ιP N) × δ → Y.E, (x ∈ c.RelativeLieCochains (ur Y) ∧ Deg r x) ↔ ∃ t : ℂ, x = t • x₀ := by
  obtain ⟨v, v0, hv, dv, uniq⟩ := l
  obtain ⟨S, hS⟩ := ex_iso (k := k) (u := 0) h0 (fun _ => rfl) m
  obtain ⟨F, hF⟩ : ∃ F : Finset (ιP N) × δ → PP k 0, ∀ p, ∀ κ ∈ UnitaryMaximalCompact ℂ (Fin N), (F p).1 κ = (ExteriorTensorAction c κ⁻¹ *ᵥ v) p := by
    choose f f1 f2 using AutomorphicCohomology.PrincipalSeriesWeightVector.ex_fun c hW hv; exact ⟨fun p => ⟨_, f1 p⟩, f2⟩
  have z {f} : (S f).1 = 0 ↔ f.1 = 0 := by rw [Submodule.coe_eq_zero, Submodule.coe_eq_zero, S.map_eq_zero_iff]
  have mem : (fun p => (S (F p)).1) ∈ c.RelativeLieCochains (ur Y) := AutomorphicCohomology.FrobeniusReciprocityComplex.co_iff.2 fun κ hκ p => (rel_iff S hS F hκ p).2 fun g => by
    obtain ⟨b, y, hy, t, rfl⟩ := iwasawa_decomposition₂ g
    exact fun_rel _ (fun p => (F p).2) hF hκ p t hy
  refine ⟨fun p => (S (F p)).1, fun e => v0 (funext fun p => ?_), fun x => ⟨fun ⟨hx, dx⟩ => ?_, ?_⟩⟩
  · have := (hF p 1 (one_mem _)).symm
    rwa [inv_one, exteriorTensorAction_one, one_mulVec, z.1 (congrFun e p)] at this
  · obtain ⟨G, rfl⟩ : ∃ G : Finset (ιP N) × δ → PP k 0, (fun p => (S (G p)).1) = x :=
      ⟨fun q => S.symm ⟨x q, AutomorphicCohomology.FrobeniusReciprocityComplex.ent_kf hx q⟩, by simp only [LinearEquiv.apply_symm_apply]⟩
    have r (κ hκ p) := (rel_iff (w := c) S hS G (κ := κ) hκ p).1 (AutomorphicCohomology.FrobeniusReciprocityComplex.co_iff.1 hx κ hκ p)
    obtain ⟨t, e⟩ := uniq (fun q => (G q).1 1) (fun z hz => funext fun q => by
      rw [← r _ (tz_mem_KU z hz) q 1, Finset.sum_congr rfl fun q' _ => by rw [one_mul, apply_tz_eq_prod_zpow_mul (G q').2, mul_left_comm], ← Finset.mul_sum]
      rfl) fun p h => congrFun (z.1 (dx p h)) 1
    refine ⟨t, funext fun p => ?_⟩
    have : G p = t • F p := Subtype.ext <| principalSeries_ext_maximalCompact (G p).2 (t • F p).2 fun y => by
      rw [← r _ (inv_mem y.2) p y.1, mul_inv_cancel, sum_mv, e, mulVec_smul]
      exact congrArg (t * ·) (hF p _ y.2).symm
    rw [this, S.map_smul]; rfl
  · rintro ⟨t, rfl⟩
    exact ⟨Submodule.smul_mem _ t mem, fun p h => smul_eq_zero_of_right t (z.2 (principalSeries_ext_maximalCompact (F p).2 (Submodule.zero_mem _) fun y =>
      (hF p _ y.2).trans (dv.mul (fun _ _ => card_eq_of_exteriorTensorAction_ne_zero c _) p h)))⟩

end BotLoc

theorem bot_loc {N d d' : ℕ} {a b : Fin N → ℤ} {ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ} {ξ' : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d' ℂ} {s : ℝ}
    {c : (complexGLSymmetricSpace N).CoefficientSystem (Fin d × Fin d')} {Y : SymplecticTransfer.URep (GL (Fin N) ℂ)} {u₀ : Y.E} (ha : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (hb : DefiniteUnitaryGroup.IsHighestWeightRep b ξ')
    (hc : AutomorphicCohomology.ComplexPlaceStatements.IsTensorCoefficientSystem ξ ξ' s c) (h0 : u₀ ≠ 0) (hp : AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀)
      (Finset.univ.val.map fun j : Fin N => (b j.rev - a j - ((N : ℤ) - 1 - 2 * j), (0 : ℂ)))) :
    ∃ x₀ : Finset (Sy.ιP N) × (Fin d × Fin d') → Y.E, x₀ ≠ 0 ∧ ∀ x, (x ∈ c.RelativeLieCochains (ur Y) ∧ ∀ p, p.1.card ≠ N * (N - 1) / 2 → x p = 0) ↔ ∃ t : ℂ, x = t • x₀ := by
  obtain ⟨e, -, he, m⟩ := hp
  have z : ∀ x ∈ Finset.univ.val.map e, x.2 = 0 := he ▸ Multiset.forall_mem_map_iff.2 fun _ _ => rfl
  have e1 := congrArg (Multiset.map fun p : ℤ × ℂ => (p.1 : ℂ)) he
  rw [Multiset.map_map, Multiset.map_map] at e1
  obtain ⟨π, hπ⟩ := UnitaryBaseChange.ExteriorWeightCohomology.ex_perm e1.symm
  rw [UnitaryBaseChange.ExteriorWeightCohomology.kFiniteCoefficientSpan_eq] at m
  simp only [fun i => Multiset.forall_mem_map_iff.1 z i (Finset.mem_univ i)] at m
  refine BotLoc.frob h0 m (BotLoc.line (π := π) ha hb hc fun i => Int.cast_injective (α := ℂ) (hπ i)) fun p q =>
    ⟨fun g => ξ g p.1 q.1 * ξ' (AutomorphicRepresentationsGL.Loc.cjG g) p.2 q.2, ?_, fun κ hκ => ?_⟩
  · refine AutomorphicRepresentationsGL.Loc.smoothG_mul (UnitaryBaseChange.Wt.Alg.sm ha.1 _ _) (AutomorphicRepresentationsGL.Loc.smoothG_comp (UnitaryBaseChange.Wt.Alg.sm hb.1 p.2 q.2) (θ := AutomorphicRepresentationsGL.Loc.cjG) fun i j => ?_)
    exact ⟨fun x => starRingEnd ℂ (x i j), (Complex.conjCLE.contDiff.comp (by fun_prop)).contDiffOn, fun _ => rfl⟩
  · have := congrArg (‖det ·‖) (AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hκ)
    simp only [det_mul, det_conjTranspose, norm_mul, norm_star, det_one, norm_one] at this
    rw [hc, show ‖κ.val.det‖ = 1 by nlinarith [norm_nonneg κ.val.det], Real.one_rpow, Complex.ofReal_one, one_smul]
    rfl

end ArtinSoluble.X.F3
