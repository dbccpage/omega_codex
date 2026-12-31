import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.IsometricExtensions
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.Classes
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SegmentSubmodule
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace rect
theorem paramChar_restrict_of_transport {x y : Pt} {s : G} (e : y.P = s • x.P) (h : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr s x.k y.k) (φ : Par x) :
    chP y (resP x y s φ) = restrictConjCharacter y.W s (chP x φ) := funext fun g => by
  by_cases hg : g ∈ y.W
  · have t : WeilDeligneTheory.tau weil y g = WeilDeligneTheory.tau weil x (s⁻¹ * g * s) := Units.ext (by
      simp only [WeilDeligneTheory.tau, Units.val_mk0, nrm, AutomorphicRepresentationsGL.GaloisRepresentationBasics.trd e h g]
      rw [show GaloisComparison.qq y.k y.P = GaloisComparison.qq x.k x.P from AutomorphicRepresentationsGL.GaloisRepresentationBasics.residue_card_eq e h])
    rw [parameterCharacter_eq_invariant weil y, AutomorphicRepresentationsGL.GaloisRepresentationBasics.Z_tr e h φ _ hg, restrictConjCharacter_of_mem hg, parameterCharacter_eq_invariant weil x, t]
  · rw [parameterCharacter_eq_invariant weil y]
    exact (Z_not y _ _ hg).trans (restrictConjCharacter_of_not_mem hg).symm
theorem tr_self {k : Fld} {s : G} (hs : s ∈ Gal k) : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr s k k := fun g =>
  ⟨fun h => mul_mem (mul_mem hs h) (inv_mem hs), fun h => by
    have := mul_mem (mul_mem (inv_mem hs) h) hs
    simpa [mul_assoc] using this⟩
theorem rec_P (h : SupercuspidalCorrespondenceExists) (x : Pt) {s : G} (hP) (ho) (hs : s ∈ Gal x.k) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : Rp (GLv ι x.v)) (g : ρ.Good) :
    rec' (⟨x.k, x.fd, x.v, s • x.P, hP, ho⟩ : Pt) ι ρ = resP x ⟨x.k, x.fd, x.v, s • x.P, hP, ho⟩ s (rec' x ι ρ) := by
  have fix : ∀ a : x.k, (a : Qb) = s a := fun a => (mem_Gal.1 hs a a.2).symm
  have := (LocalCoefficients.recs h).2 x ⟨x.k, x.fd, x.v, s • x.P, hP, ho⟩ s (RingEquiv.refl x.K) rfl continuous_id
    (fun a => ⟨a, fix a, rfl⟩) (fun b => ⟨b, fix b⟩) ι ρ g
  rw [this]
  congr 2
theorem isobaricParam_smul_prime (h : SupercuspidalCorrespondenceExists) (x : Pt) {s : G} (hP) (ho) (hs : s ∈ Gal x.k) (A : Isob x.k) :
    parI (⟨x.k, x.fd, x.v, s • x.P, hP, ho⟩ : Pt) A = resP x ⟨x.k, x.fd, x.v, s • x.P, hP, ho⟩ s (parI x A) := by
  simp only [parI, resP, Multiset.bind_assoc]
  refine Multiset.bind_congr fun π _ => ?_
  exact rec_P h x hP ho hs _ (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π.f x.v)
theorem sum_add' {x : Pt} (M N : Multiset (Cl x)) : ((M + N).map (wc x)).sum = (M.map (wc x)).sum + (N.map (wc x)).sum := by
  simp
theorem isobaricChar_eq_sum_isobaricSupport (h : SupercuspidalCorrespondenceExists) (g : BaseChangeAndInduction.Glob) (S : RecS) (x : Pt) (A : Isob x.k) :
    wI x A = ((isobaricSupport A x.v).map (wc x)).sum := by
  have R := S h x
  induction A using Multiset.induction_on with
  | empty => simp [wI, parI, isobaricSupport, chP]; rfl
  | cons π A ih =>
    have G := g x.k π.rk π.f x.v π.2
    have e : chP x (π.f.par x) = ((supp (cl (x := x) (π.f.loc x.v))).map (wc x)).sum :=
      R.1 π.rk _ (ψv x.v) π.2 G.2.2.1 G.1 G.2.1
    have a : wI x (π ::ₘ A) = chP x (π.f.par x) + wI x A := by
      simp only [wI, parI, Multiset.cons_bind]
      exact (R.2 _ _).2.2.1
    have b : isobaricSupport (π ::ₘ A) x.v = supp (localComponentClass π.f x.v) + isobaricSupport A x.v := by simp [isobaricSupport]
    rw [a, b]
    exact (congrArg₂ (· + ·) e ih).trans (sum_add' (supp (cl (x := x) (π.f.loc x.v))) (isobaricSupport A x.v)).symm
theorem supercuspidal_supI (g : BaseChangeAndInduction.Glob) {k : Fld} [NumberField k] (A : Isob k) (v : AutomorphicTensorProduct.Pl k) : ∀ b ∈ isobaricSupport A v, Cu b := fun b hb => by
  obtain ⟨π, -, hπ⟩ := Multiset.mem_bind.1 hb
  have G := g k π.rk π.f v π.2
  exact LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp (by rw [G.2.2.2.1]; exact π.2) b hπ
theorem sum_pull {x y : Pt} (c : x.K ≃+* y.K) (M : Multiset (Cl y)) (M' : Multiset (Cl x))
    (e : M = M'.map (pull c.symm.toRingHom)) (H : ∀ b ∈ M, wc x (pull c.toRingHom b) = wc y b) :
    (M'.map (wc x)).sum = (M.map (wc y)).sum := by
  have : M' = M.map (pull c.toRingHom) := by
    rw [e, Multiset.map_map]
    exact ((Multiset.map_congr rfl fun a _ => pull_symm' c a).trans (Multiset.map_id _)).symm
  rw [this, Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl H)
end rect
open rect in
theorem recT (T : PairTransport) (I : SpanMemReciprocityFamily) (F : ReciprocityFamilyProperties) (_S : RecS) : ReciprocityTransport := fun h => by
  refine ⟨fun x y e l hD he b hb => ?_, fun x s hP ho A hs => ?_⟩
  · obtain ⟨ψ, G⟩ := LocalHarmonicAnalysis.DescendingProductExponents.psi y
    obtain ⟨f1, f2, f3⟩ := F h y ψ G
    obtain ⟨ψ', p1, p2, p3⟩ := T x y e ψ (ReciprocityFamily y) l hD he f1 f2 f3
    have m : (({pull e b}, wc y b) : SupportCharacterPair x) ∈ pullbackFamily₂ e (ReciprocityFamily y) :=
      ⟨({b}, wc y b), ⟨fun a ha => by rw [Multiset.mem_singleton.1 ha]; exact hb, by simp⟩, by simp⟩
    have := (I h x ψ' _ p1 p2 p3 _ (Sp.base _ m)).2
    simpa using this.symm
  · rw [wI, isobaricParam_smul_prime h x hP ho hs, paramChar_restrict_of_transport (x := x) (y := ⟨x.k, x.fd, x.v, s • x.P, hP, ho⟩) (s := s) rfl (tr_self hs)]
    rfl
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace rect
theorem pull_pt {x y : Pt} (f : x.K →+* y.K) (a : Cl y) :
    @BaseChangeAndInduction.pull (ptV y.k y.v) (ptV x.k x.v) f a = (@BaseChangeAndInduction.pull y x f a : Cl x) := by
  unfold BaseChangeAndInduction.pull
  rfl
end rect
open rect in
theorem exT (h : SupercuspidalCorrespondenceExists) (g : BaseChangeAndInduction.Glob) (T : ReciprocityTransport) (S : RecS) : ExT := by
  intro x y l A A' hD E
  obtain ⟨f, hf, -⟩ := WeilDeligneTheory.F.ext x y l
  obtain ⟨c, hc, sp⟩ : ∃ c : x.K ≃+* y.K, c.toRingHom = f ∧ BaseChangeAndInduction.IsSplitCompletionIso (incl l.1) x.v y.v c :=
    ⟨tr.eqv l hD hf, tr.eqv_hom l hD hf, tr.split_equiv_of_decomposition_eq l hD hf⟩
  have e0 := E x.v y.v c sp
  have e1 : (isobaricSupport A' y.v : Multiset (Cl y)) = (isobaricSupport A x.v : Multiset (Cl x)).map (pull c.symm.toRingHom) :=
    e0.trans (congrArg (fun p => Multiset.map p (isobaricSupport A x.v)) (funext fun a => pull_pt (x := y) (y := x) c.symm.toRingHom a))
  have H : ∀ b ∈ (isobaricSupport A' y.v : Multiset (Cl y)), wc x (pull c.toRingHom b) = wc y b := fun b hb => by
    rw [hc]
    exact (T h).1 x y f l hD hf b (supercuspidal_supI g A' y.v b hb)
  exact (isobaricChar_eq_sum_isobaricSupport h g S y A').trans ((sum_pull c _ _ e1 H).symm.trans (isobaricChar_eq_sum_isobaricSupport h g S x A).symm)
end LocalLanglandsCorrespondence
end
end
