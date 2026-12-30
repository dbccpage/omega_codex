import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.Statement
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.SmallParameters
open NumberField Filter Complex
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FontaineMazurTheory.TensorNiceness
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open SolubleTowers.SmallParameters (R rec_cl good_of out_gen)
variable {x : Pt} {ψ : AddChar x.K Circle} {N : ℕ}
structure Seg (ψ : AddChar x.K Circle) (φ : Par x) (β : SymplecticTransfer.Blocks N) (Δ : ∀ i, Rp (GLv (β.B i) x.v))
    (ρ : Rp (GLv (Fin N) x.v)) : Prop where
  lt : IsLanglandsType β Δ
  good : ∀ i, (Δ i).Good
  gp : ∀ i, IsGenericClass ψ (cl (Δ i))
  one : ∀ i, ∃ a ∈ φ, rec' x _ (Δ i) = {a}
  sum : ∑ i, rec' x _ (Δ i) = φ
  gρ : ρ.Good
  rρ : rec' x _ ρ = φ
  sup : supp (cl ρ) = (Finset.univ.val.map fun i => cl (Δ i)).bind supp
theorem seg_ex (Z : SupercuspidalCorrespondenceExists) (G : GoodPsi x ψ) (φ : Par x) (hd : parameterDim (l := locOf x) φ = N) :
    ∃ (β : SymplecticTransfer.Blocks N) (Δ : ∀ i, Rp (GLv (β.B i) x.v)) (ρ : Rp (GLv (Fin N) x.v)), Seg ψ φ β Δ ρ := by
  have Rc := (LocalCoefficients.recs Z).1 x
  have H := LocalCoefficients.wlf.laws x
  obtain ⟨β, a, e, c, m⟩ := AutomorphicComparison.exists_blocks (n := N) φ (fun a => (locOf x).dim a.1) Prod.snd (fun _ _ => H.dim_pos _) hd
  choose Δ g using fun i => Rc.surj (β.B i) {a i} (by simp [parameterDim, c])
  obtain ⟨ρ, g', q⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.ex_quo (π := Δ) (z := 0) fun i => (g i).1
  choose D s k r using fun i => AutomorphicRepresentationsGL.Lt.seg_ex LocalCoefficients.wlf (LocalCoefficients.ht Z) (g i).1 (g i).2
  refine ⟨β, Δ, ρ, ⟨fun i => (a i).2, m, fun i => ⟨_, _, _, s i, AutomorphicRepresentationsGL.Lt.expo LocalCoefficients.wlf (LocalCoefficients.ht Z) (D i).sc.2.1 (r i)⟩⟩, fun i => (g i).1,
    fun i => ⟨_, _, (s i).2.1, LocalHarmonicAnalysis.LinkedSegments.class_reindex _ (g i).1, LocalHarmonicAnalysis.DescendingProductExponents.qGen _ _ _ _ _ _ _ G (s i)⟩,
    fun i => ⟨a i, by rw [e]; exact AutomorphicComparison.mem_sum_sing.2 ⟨i, rfl⟩, (g i).2⟩, ?_, g', ?_, ?_⟩
  · rw [e]; exact Finset.sum_congr rfl fun i _ => (g i).2
  · rw [Rc.lang _ β Δ a ρ g (AutomorphicRepresentationsGL.Lc.noPrec m) g' q, e]
  · have Q : LocalHarmonicAnalysis.LinkedSegments.IsQuotientOfProduct₂ (cl ρ) (List.ofFn fun i => cl (Δ i)) := ⟨N, ρ, β, Δ, g', rfl, ⟨fun i => (g i).1, rfl⟩, q⟩
    rw [Q.sq.supp, Fin.univ_val_map, Multiset.bind, Multiset.map_coe, Multiset.join, Multiset.sum_coe]
section
variable {φ : Par x} {β : SymplecticTransfer.Blocks N} {Δ : ∀ i, Rp (GLv (β.B i) x.v)} {ρ : Rp (GLv (Fin N) x.v)}
def SegmentClasses (β : SymplecticTransfer.Blocks N) (Δ : ∀ i, Rp (GLv (β.B i) x.v)) : Multiset (Cl x) := Finset.univ.val.map fun i => cl (Δ i)
theorem Seg.gen (h : Seg ψ φ β Δ ρ) : (∀ a ∈ SegmentClasses β Δ, 0 < dm a ∧ IsGenericClass ψ a) ∧ rk (SegmentClasses β Δ) = N := by
  have d : LocalHarmonicAnalysis.LinkedSegments.Dat β Δ _ := ⟨h.good, rfl⟩
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    exact ⟨d.pos _ (d.mem i), h.gp i⟩
  · have := d.sum
    rw [rk, SegmentClasses, Fin.univ_val_map, Multiset.map_coe, Multiset.sum_coe]
    exact this
theorem Seg.sum_map_segmentClasses_eq (Z : SupercuspidalCorrespondenceExists) (h : Seg ψ φ β Δ ρ) : ((SegmentClasses β Δ).map R).sum = φ := by
  rw [← h.sum, SegmentClasses, Multiset.map_map]
  exact Finset.sum_congr rfl fun i _ => rec_cl Z (h.good i)
theorem Seg.ccm (h : Seg ψ φ β Δ ρ) (N0 : 0 < N) : ccM ((SegmentClasses β Δ).bind supp) = cc (cl ρ) := by
  rw [SegmentClasses, ← h.sup, BaseChangeAndInduction.multisetCentralChar_support (by simpa [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card h.gρ])]
theorem Seg.unr (Z : SupercuspidalCorrespondenceExists) (h : Seg ψ φ β Δ ρ) (u : Unr (l := locOf x) φ) {b : ℝ} (sm : ∀ a ∈ φ, |a.2| ≤ b) :
    ∀ a ∈ SegmentClasses β Δ, ∃ z : ℂ, |z.re| ≤ b ∧ a = BaseChangeAndInduction.ch (nu x z) := fun a ha => by
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
  have P := LocalLanglandsCorrespondence.recs.locP Z
  obtain ⟨p, hp, e⟩ := h.one i
  obtain ⟨⟨c, j⟩, t⟩ := p
  obtain rfl : j = 0 := (u _ hp).1
  have p0 := (h.gen.1 _ ha).1
  have e' : rec' x _ (cl (Δ i)).out.2 = {((c, 0), t)} := (rec_cl Z (h.good i)).trans e
  have go := good_of p0
  have hb : Cu (cl (Δ i)) := by
    rw [← LocalHarmonicAnalysis.LinkedSegments.cl_out (cl (Δ i))]
    exact LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_supercuspidal ⟨⟨0, go.1⟩⟩ go.2.1 ((((LocalCoefficients.recs Z).1 x).sc _ _ ⟨⟨0, go.1⟩⟩ go.2.1).2 ⟨c, t, e'⟩)
  obtain ⟨c', ec⟩ := LocalLanglandsCorrespondence.exp.core Z hb
  have et : nx (cl (Δ i)) = t := by
    have := Multiset.singleton_inj.1 (ec.symm.trans e')
    exact congrArg Prod.snd this
  have ub : Unr (l := locOf x) (rec' x _ (cl (Δ i)).out.2) := by
    rw [e']; intro a ha; rw [Multiset.mem_singleton.1 ha]; exact u _ hp
  obtain ⟨y, y0, hy⟩ := (P.cas x _ _ go.2.1).2 ub
  obtain ⟨z, ez⟩ := AutomorphicTensorProduct.ParahoricSubgroups.cusp_fix (ρ := (cl (Δ i)).out.2) (μ := 0) (by rwa [LocalHarmonicAnalysis.LinkedSegments.cl_out]) ⟨y, y0, fun k hk => hy k (AutomorphicTensorProduct.ParahoricSubgroups.parahoricSubgroup_le_integralGL hk)⟩
  rw [LocalHarmonicAnalysis.LinkedSegments.cl_out] at ez
  refine ⟨z, ?_, ez⟩
  rw [← SolubleTowers.SmallParameters.exponent_normPower_eq_re (x := x) z, ← ez, et]
  exact sm _ hp
end
theorem fac_eq (Z : SupercuspidalCorrespondenceExists) (G : GoodPsi x ψ) {D : Multiset (Cl x)} (hG : ∀ a ∈ D, 0 < dm a ∧ IsGenericClass ψ a) {φ : Par x} (hs : (D.map R).sum = φ)
    {m : ℕ} {ρ' : Rp (GLv (Fin m) x.v)} (m0 : 0 < m) (g' : ρ'.Good) (w' : Generic ρ' ψ) {P Pd : Cl x → Polynomial ℂ} {ε : Cl x → ℂ → ℂ}
    (L : ∀ a ∈ D, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ' a.out.2 ψ (P a) (Pd a) (ε a)) (s : ℂ) :
    (D.map fun a => evq x.v (P a) s).prod = ParameterLFactorInv (l := locOf x) (tenP (rec' x _ ρ') φ) s ∧
    (D.map fun a => evq x.v (Pd a) s).prod = ParameterLFactorInv (l := locOf x) (dualP (tenP (rec' x _ ρ') φ)) s ∧
    (D.map fun a => ε a s).prod = epsPsi x ψ (tenP (l := locOf x) (rec' x _ ρ') φ) s := by
  have F := SolubleTowers.SmallParameters.fac (D := D) (ψ := ψ) (rec' x _ ρ') s
  rw [hs] at F
  have T : ∀ a ∈ D, evq x.v (P a) s = ParameterLFactorInv (tenP (rec' x _ ρ') (R a)) s ∧
      evq x.v (Pd a) s = ParameterLFactorInv (dualP (tenP (rec' x _ ρ') (R a))) s ∧ ε a s = epsPsi x ψ (tenP (rec' x _ ρ') (R a)) s := fun a ha =>
    ((LocalCoefficients.recs Z).1 x).pair m a.out.1 ρ' a.out.2 ψ (P a) (Pd a) (ε a) m0 (good_of (hG a ha).1).1 g' (good_of (hG a ha).1).2.1 G w'
      (out_gen (hG a ha).1 (hG a ha).2) (L a ha) s
  refine ⟨?_, ?_, ?_⟩
  · rw [F.1]; exact congrArg _ (Multiset.map_congr rfl fun a ha => (T a ha).1)
  · rw [F.2.1]; exact congrArg _ (Multiset.map_congr rfl fun a ha => (T a ha).2.1)
  · rw [F.2.2]; exact congrArg _ (Multiset.map_congr rfl fun a ha => (T a ha).2.2)
theorem centralCharacter_of_rec_eq_tenP (Z : SupercuspidalCorrespondenceExists) {n n' : ℕ} {π : Rp (GLv (Fin n) x.v)} {π' : Rp (GLv (Fin n') x.v)} {ρ : Rp (GLv (Fin N) x.v)}
    (g : π.Good) (g' : π'.Good) (gρ : ρ.Good) (e : rec' x _ ρ = tenP (l := locOf x) (rec' x _ π) (rec' x _ π')) :
    cc (cl ρ) = cc (cl π) ^ n' * cc (cl π') ^ n := by
  have Rc := (LocalCoefficients.recs Z).1 x
  obtain ⟨σ, s, h⟩ := LocalLanglandsCorrespondence.recs.isWeilChar_paramChar (rec' x _ π)
  obtain ⟨σ', s', h'⟩ := LocalLanglandsCorrespondence.recs.isWeilChar_paramChar (rec' x _ π')
  have d := Rc.dim _ π g
  have d' := Rc.dim _ π' g'
  rw [Fintype.card_fin] at d d'
  refine MonoidHom.ext fun z => Units.ext ?_
  obtain ⟨w, rfl⟩ := LocalCoefficients.wlf.rc.surj x z
  have a := Rc.cc _ π _ _ σ g (BaseChangeAndInduction.cc_spec g) s h.symm w
  have a' := Rc.cc _ π' _ _ σ' g' (BaseChangeAndInduction.cc_spec g') s' h'.symm w
  have b := Rc.cc _ ρ _ _ (LocalLanglandsCorrespondence.cst.reindexedKronecker σ σ') gρ (BaseChangeAndInduction.cc_spec gρ) (LocalLanglandsCorrespondence.cst.smooth_reindexedKronecker s s')
    (by rw [LocalLanglandsCorrespondence.cst.ch_reindexedKronecker, ← h, ← h', e, LocalLanglandsCorrespondence.recs.chP_tenP]) w
  rw [← b, LocalLanglandsCorrespondence.cst.det_reindexedKronecker, a, a', d, d']
  simp
end FontaineMazurTheory.TensorNiceness
