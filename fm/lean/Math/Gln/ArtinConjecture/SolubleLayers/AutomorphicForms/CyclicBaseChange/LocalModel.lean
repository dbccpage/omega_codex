import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.ShintaniTransport
noncomputable section
set_option backward.isDefEq.respectTransparency false
open AutomorphicComparison (Rp GLv)
open scoped SimpleTraceFormula SimpleTraceFormula.SpectralComparison
namespace ArtinSoluble.X.CyclicBaseChange₂.Model
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsCorrespondence
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open LocalHarmonicAnalysis.GeometricLemma (nx)
variable {x y : WeilDeligneTheory.Pt} {n d : ℕ} (hn : 0 < n)

theorem good (T : Cusp x.k (Fin n)) : (T.loc x.v).Good := (LocalCoefficients.locF_holds _ _ T x.v).1.1

theorem pos (hn : 0 < n) (T : Cusp x.k (Fin n)) : 0 < dm (cl (T.loc x.v)) := by rwa [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (good T), Fintype.card_fin]

theorem isobaricWeilCharacter_singleton (T : Cusp x.k (Fin n)) : wI x {AutomorphicTensorProduct.cf T hn} = chP x (rec' x _ (T.loc x.v)) := congrArg (chP x) (Multiset.singleton_bind _ _)

theorem wI_eq_sum_supp (T : Cusp x.k (Fin n)) : wI x {AutomorphicTensorProduct.cf T hn} = ((supp (cl (T.loc x.v))).map (wc x)).sum := by
  obtain ⟨g, w, G, -⟩ := CyclicBaseChange.Top.inn.glob x.k n T x.v hn
  exact (isobaricWeilCharacter_singleton hn T).trans ((LocalLanglandsCorrespondence.M.rs LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal x).1 n _ _ hn G g w)

theorem isobaricWeilCharacter_singleton_of_supercuspidal {π : Rp (GLv (Fin n) x.v)} (h : AutomorphicRepresentationsGL.SC π) {T : Cusp x.k (Fin n)} (i : IsIsomorphicRep (T.loc x.v) π) : wI x {AutomorphicTensorProduct.cf T hn} = wc x (cl π) := by
  rw [wI_eq_sum_supp, LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso i, LocalHarmonicAnalysis.LinkedSegments.Cu.supp ⟨n, π, h, rfl⟩, Multiset.map_singleton, Multiset.sum_singleton]

theorem expo (le : x.k ≤ y.k) (hP : y.P = x.P) {c : Cl x} (h : Cu c) {φ : Par y} (e : chP y φ = restrictConjCharacter y.W 1 (wc x c)) {p} (m : p ∈ φ) : p.2 = nx c := by
  obtain ⟨a, ha⟩ := LocalLanglandsCorrespondence.exp.core LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal h
  rw [wc, ha, ← ((LocalLanglandsCorrespondence.parameterRestrictionInduction_holds x y 1 le (one_mem _) (by simpa using hP)).1 _).1, ((LocalLanglandsCorrespondence.M.rs LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal y).2 _ _).1] at e
  have key (j : ℕ) (hj : j ≤ p.1.2) : p.2 + ((p.1.2 : ℝ) / 2 - j) = nx c := by
    have := LocalLanglandsCorrespondence.exp.mem_sup.2 ⟨p, m, j, hj, rfl⟩
    rw [e] at this
    obtain ⟨q, mq, i, hi, eq⟩ := LocalLanglandsCorrespondence.exp.mem_sup.1 this
    obtain ⟨_, o, mq⟩ := Multiset.mem_bind.1 mq
    obtain rfl := Multiset.mem_singleton.1 o
    obtain ⟨_, mi, rfl⟩ := Multiset.mem_map.1 mq
    obtain ⟨_, -, rfl⟩ := Multiset.mem_map.1 mi
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    simpa using congrArg Prod.snd eq
  have := key 0 (Nat.zero_le _)
  rw [Nat.cast_zero] at this
  linarith [key _ le_rfl]

theorem exponent_eq_zero_of_unitary (le : x.k ≤ y.k) (hP : y.P = x.P) {c : Cl x} (h : Cu c) {T : Cusp y.k (Fin n)} (u : T.Unitary)
    (e : wI y {AutomorphicTensorProduct.cf T hn} = restrictConjCharacter y.W 1 (wc x c)) : nx c = 0 := by
  refine AutomorphicTensorProduct.ex_uniq (pos hn T) (AutomorphicTensorProduct.ex_of_supp (pos hn T) fun b m => ?_) (AutomorphicTensorProduct.cc_unit u y.v)
  have cu := LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp (pos hn T) b m
  obtain ⟨a, ha⟩ := LocalLanglandsCorrespondence.exp.core LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal cu
  have : chP y ((supp (cl (T.loc y.v))).bind fun b => rec' y _ b.out.2) = restrictConjCharacter y.W 1 (wc x c) := by
    rw [← e, wI_eq_sum_supp, chP, Multiset.map_bind, Multiset.sum_bind]; rfl
  rw [← expo le hP h this (p := ((a, 0), nx b)) (Multiset.mem_bind.2 ⟨b, m, by rw [ha]; exact Multiset.mem_singleton_self _⟩)]
  exact AutomorphicTensorProduct.hasCentralExponent_of_cuspidal cu

theorem unitz {π : Rp (GLv (Fin n) x.v)} (h : AutomorphicRepresentationsGL.SC π) (z : nx (cl π) = 0) (c : y.K ≃+* x.K) : LocalHarmonicAnalysis.IsUnitarizableSmooth (AutomorphicRepresentationsGL.Ld.pull c π).π := by
  obtain ⟨a, ha⟩ := LocalLanglandsCorrespondence.exp.core LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal (c := cl π) ⟨n, π, h, rfl⟩
  obtain ⟨f, i⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_eq.1 (LocalHarmonicAnalysis.LinkedSegments.cl_out (cl π)).symm
  rw [z] at ha
  obtain ⟨δ, i⟩ := ((LocalLanglandsCorrespondence.recs.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).z93 x _ π ⟨⟨0, h.1⟩⟩ h.2.1).2 ⟨_, ((LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.rr LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).iso _ _ f _ _ h.2.1 i).trans ha⟩
  obtain ⟨e, he⟩ : ∃ e : π.Y ≃ₗ[ℂ] δ.V, ∀ g y, e (π.π g y) = δ.π g (e y) := i
  exact ⟨(δ.ip.comp e.toLinearMap).compl₂ e.toLinearMap, fun _ n => δ.ip_pos _ (e.map_ne_zero_iff.2 n), fun _ _ => δ.ip_symm _ _,
    fun _ a b => (congrArg₂ (δ.ip · ·) (he _ a) (he _ b)).trans (δ.ip_inv _ _ _)⟩

theorem parameterCharacter_pull {c : y.K ≃+* x.K} (tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) (h : ∀ a, Cu a → wc x a = wc y (BaseChangeAndInduction.pull c.toRingHom a)) (T : Cusp x.k (Fin n)) :
    chP y (rec' y _ (AutomorphicRepresentationsGL.Ld.pull c (T.loc x.v))) = wI x {AutomorphicTensorProduct.cf T hn} := by
  obtain ⟨g, -, G, -, gp, -⟩ := CyclicBaseChange.Top.inn.glob x.k n T x.v hn
  have e : BaseChangeAndInduction.pull c.toRingHom (cl (T.loc x.v)) = cl (AutomorphicRepresentationsGL.Ld.pull c (T.loc x.v)) := BaseChangeAndInduction.pull_cl _ _
  obtain ⟨m, ρ, g', q, k⟩ := BaseChangeAndInduction.generic_pull_class (x := x) tp (a := cl (T.loc x.v)) gp
  have hm := pos hn T
  rw [← BaseChangeAndInduction.rank_pull_class tp, ← q, LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g', Fintype.card_fin] at hm
  rw [← LocalLanglandsCorrespondence.recs.rec_out LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal (tp.good g), ← e, ← q, LocalLanglandsCorrespondence.recs.rec_out LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal g',
    (LocalLanglandsCorrespondence.M.rs LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal y).1 m ρ _ hm (BaseChangeAndInduction.goodPsi_pull (x := x) tp G) g' ((BaseChangeAndInduction.generic_class_iff_generic g').1 ⟨m, ρ, g', rfl, k⟩), q, BaseChangeAndInduction.supp_pull tp (pos hn T), wI_eq_sum_supp, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun a m => (h a (LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp (pos hn T) a m)).symm)

theorem repIso_of_character_eq (le : x.k ≤ y.k) (hP : y.P = x.P) {c : Cl x} (h : Cu c) (z : nx c = 0) {A B : Rp (GLv (Fin n) y.v)} (a : A.Good) (b : B.Good)
    (hA : chP y (rec' y _ A) = restrictConjCharacter y.W 1 (wc x c)) (hB : chP y (rec' y _ B) = restrictConjCharacter y.W 1 (wc x c)) : IsIsomorphicRep A B :=
  (LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.rr LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).inj _ _ _ a b <| LocalLanglandsCorrespondence.exP y _ _ (fun p m => by rw [expo le hP h hA m, z]; simp) (fun p m => by rw [expo le hP h hB m, z]; simp)
    (((LocalLanglandsCorrespondence.M.rs LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal y).2 _ _).1.1 (hA.trans hB.symm))

theorem shintani_of_iso {e : SimpleTraceFormula.LocalCyclicExtension x.v y.v d} {π ρ : Rp (GLv (Fin n) x.v)} {A B : Rp (GLv (Fin n) y.v)} (g : π.Good) (a : A.Good) (b : B.Good)
    (i : IsIsomorphicRep π ρ) (j : IsIsomorphicRep A B) : ShintaniIdentity e π A → ShintaniIdentity e ρ B := by
  rintro ⟨Λ, t, h⟩
  obtain ⟨j, hj⟩ := j
  refine ⟨Λ, ⟨t.add, t.smul, fun φ l z => t.zero φ l (LinearMap.ext fun v => ?_), t.inv⟩, fun φ f m s => (h φ f m s).trans (SimpleTraceFormula.SmoothConvolutionOperator.tr_iso g.1 i m.down)⟩
  exact j.map_eq_zero_iff.1 ((SimpleTraceFormula.SmoothConvolutionOperator.op_map a.1 b.1 l j.toLinearMap hj v).trans (LinearMap.congr_fun z _))

theorem main {x' y' : WeilDeligneTheory.Pt} (le : x.k ≤ y.k) (hP : y.P = x.P) (hd : 0 < d) {e : SimpleTraceFormula.LocalCyclicExtension x.v y.v d} {e' : SimpleTraceFormula.LocalCyclicExtension x'.v y'.v d} (m : Same e e')
    (ta : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso m.a) (tb : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso m.b) (W : y'.W = y.W)
    (ha : ∀ c, Cu c → wc x' c = wc x (BaseChangeAndInduction.pull m.a.toRingHom c)) (hb : ∀ c, Cu c → wc y' c = wc y (BaseChangeAndInduction.pull m.b.toRingHom c))
    {π : Rp (GLv (Fin n) x.v)} (h : AutomorphicRepresentationsGL.SC π) {T : Cusp y.k (Fin n)} (u : T.Unitary) (eq : wI y {AutomorphicTensorProduct.cf T hn} = restrictConjCharacter y.W 1 (wc x (cl π)))
    (real : ∀ ρ : Rp (GLv (Fin n) x'.v), AutomorphicRepresentationsGL.SC ρ → LocalHarmonicAnalysis.IsUnitarizableSmooth ρ.π → ∃ (τ : Cusp x'.k (Fin n)) (S : Cusp y'.k (Fin n)), IsIsomorphicRep (τ.loc x'.v) ρ ∧
      ShintaniIdentity e' (τ.loc x'.v) (S.loc y'.v) ∧ wI y' {AutomorphicTensorProduct.cf S hn} = restrictConjCharacter y'.W 1 (wI x' {AutomorphicTensorProduct.cf τ hn})) : ShintaniIdentity e π (T.loc y.v) := by
  have cu : Cu (cl π) := ⟨n, π, h, rfl⟩
  have z := exponent_eq_zero_of_unitary hn le hP cu u eq
  have sc := ta.symm.sc h
  obtain ⟨τ, S, i, sh, r⟩ := real _ sc (unitz h z _)
  have back : BaseChangeAndInduction.pull m.a.toRingHom (cl (AutomorphicRepresentationsGL.Ld.pull m.a.symm π)) = cl π :=
    (congrArg (BaseChangeAndInduction.pull m.a.toRingHom) (BaseChangeAndInduction.pull_cl m.a.symm.toRingHom π).symm).trans (BaseChangeAndInduction.pull_symm' _ _)
  rw [isobaricWeilCharacter_singleton_of_supercuspidal hn sc i, ha _ ⟨n, _, sc, rfl⟩, back, W, ← parameterCharacter_pull hn tb hb] at r
  rw [← LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso i, BaseChangeAndInduction.pull_cl] at back
  exact shintani_of_iso (ta.good (good τ)) (tb.good (good S)) (good T) (LocalHarmonicAnalysis.LinkedSegments.iso_of_class_eq₂ (ta.good (good τ)) h.2.1 back)
    (repIso_of_character_eq le hP cu z (tb.good (good S)) (good T) r ((isobaricWeilCharacter_singleton hn T).symm.trans eq)) (m.shintaniIdentity_transport hn hd (good τ) (good S) sh)

end ArtinSoluble.X.CyclicBaseChange₂.Model
