import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FiniteComponents.SatakeParametersOfVectors
import Gln.ArtinConjecture.GaloisFields.Assembly.CyclicBaseChange.Prerequisites
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
open NumberField Filter
namespace ArtinSoluble.X.A12
open ArtinGalois.Aut ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs
namespace ConductorInfCharCompat
variable {F : Type} [Field F] [NumberField F] {f : RamanujanSelberg.Form F}

theorem eq_of_eventually_satake_eq₂ {K : Type} [Field K] [NumberField K] {n : ℕ} {P Q : AutomorphicRepresentationsGL.Cusp K (Fin n)} (n0 : 0 < n) (h : ∀ᶠ v in cofinite, RamanujanSelberg.satR P v = RamanujanSelberg.satR Q v) : P = Q := by
  obtain ⟨e, k⟩ := RankinSelbergTheory.Main.isobaric_strong_multiplicity_one K 1 1 (fun _ => n) (fun _ => n) (fun _ => P) (fun _ => Q) (fun _ => n0) (fun _ => n0) rfl (by
    filter_upwards [h, (LocalHarmonicAnalysis.flathAll K n P).unr, (LocalHarmonicAnalysis.flathAll K n Q).unr] with v e a b
    obtain ⟨-, l, s, t⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n P v
    obtain ⟨-, l', s', t'⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n Q v
    obtain ⟨α, p⟩ := s.1 (a _ l)
    obtain ⟨α', p'⟩ := s'.1 (b _ l')
    exact ⟨fun _ => α, fun _ => α', fun _ => p, fun _ => p', by simp only [← t α p, ← t' α' p', e]⟩)
  obtain ⟨_, u⟩ := k 0
  exact LocalHarmonicAnalysis.multiplicityOne₄ K n _ _ u

theorem unique (s : Sph f.φ) (τ) : ∃! l, HasFormInfinitesimalCharacter f τ l := by
  obtain ⟨P, u, l⟩ := RamanujanSelberg.down F f
  have loc (v) := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds _ _ _ P v l).1
  obtain ⟨⟨m, pos, φ, c⟩, rfl : m = f.n, sat, i⟩ := RamanujanSelberg.up F ⟨⟨_, P⟩, f.pos, u⟩
  refine ⟨P.inf τ, ⟨φ, Submodule.subset_span ⟨s, c, .of_forall fun v a e => (loc v a e).2 ▸ sat v (loc v a e).1⟩, c.ne, i τ⟩, fun l ⟨ψ, m, n, i⟩ => ?_⟩
  obtain ⟨g, g0⟩ := Function.ne_iff.1 f.cusp.ne
  obtain ⟨Q, -, q⟩ := RamanujanSelberg.down F ⟨f.n, f.pos, ψ, (ArtinGaloisProofs.F8B_cen.cen_main f.cusp s m n).1.1⟩
  obtain rfl : P = Q := eq_of_eventually_satake_eq₂ f.pos ((s.and (ArtinGaloisProofs.F8B_cen.good_of_mem f.cusp s g0 m).sat).mono fun v ⟨⟨a, e⟩, k⟩ =>
    (loc v a e).2.trans ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds _ _ _ Q v q).1 a (k a e)).2.symm)
  exact (q.2 τ l i).symm

theorem infinitesimalCharacter_eq (s : Sph f.φ) {τ l} (h : HasFormInfinitesimalCharacter f τ l) : formInfinitesimalCharacter f τ = l := by
  rw [formInfinitesimalCharacter, dif_pos ⟨l, h⟩]; exact (unique s τ).unique (Exists.choose_spec _) h

theorem of_rec {π} (h : RepOf f π) {τ a P} (r : π.RecAt τ a) (c : HasComplexParameter₂ a P) : formInfinitesimalCharacter f τ = P.map fun c => c.2 + (c.1 : ℂ) / 2 := by
  obtain ⟨L, L2, -⟩ := ArtinGalois.EJ.jLent_holds
  obtain ⟨b, l, u, w, rfl⟩ := c
  obtain ⟨cusp, -, ψ, m, n, -⟩ := (L.ck.1.2.1 F).1 _ π h.1 h.2.1
  have s : Sph f.φ := h.2.2.mono fun _ => .imp fun _ => And.left
  have k := L.ck.2.1.2.2.2.1 F _ π τ a b l u r w
  obtain ⟨_, sm⟩ : ∃ l, RamanujanSelberg.HasInfinitesimalCharacter τ ψ l := by
    obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F f.n
    obtain ⟨P, o⟩ := L2.auxiliaryHypotheses₃.dn F _ e he π h.1
    obtain ⟨φ, hφ, rfl⟩ := (L2.auxiliaryHypotheses₃.of F _ e he f.pos π P o).2.1.le m
    exact ⟨_, (RamanujanSelberg.AdelicModelIsomorphism.inf_iff (he := he) φ τ _).2 (RamanujanSelberg.kFiniteVectorInfChar RamanujanSelberg.capAlg RamanujanSelberg.capCalc RamanujanSelberg.capelliOnPrincipalSeries_holds RamanujanSelberg.stdS RamanujanSelberg.smT F _ P φ hφ τ)⟩
  rw [show ∑ i, ({(l i, u i)} : Multiset _) = Finset.univ.val.map fun i => (l i, u i) from Multiset.bind_singleton _ _, Multiset.map_map]
  refine infinitesimalCharacter_eq s ⟨ψ, Submodule.subset_span ⟨s, cusp ψ m n, ?_⟩, n, ?_⟩
  · filter_upwards [h.2.2, ArtinGaloisProofs.FormLocalComponentsFinite.vecSat L2 F _ π h.1 ψ m n] with v ⟨a, x, y⟩ z b e
    exact ArtinGaloisProofs.FormLocalComponentsFinite.sat_unique f.cusp.ne x e ▸ z a y
  exact ⟨fun e => ⟨by simp, (sm.1 e).2.1, fun z => congrFun (sub_eq_zero.1 (h.1.2.1.le (k.1 e z ψ m)))⟩,
    fun e c o => ⟨by simp, (sm.2 e c o).2.1, fun z => congrFun (sub_eq_zero.1 (h.1.2.1.le (k.2 e c o z ψ m)))⟩⟩

end ConductorInfCharCompat

theorem conductorDictionaryOfArtin_holds : ArtinGalois.BaseChangeLemmaOfInputs.ConductorDictionaryOfArtin := by
  intro _ _ con aw llc _ _ _ comp F _ _ f s
  refine ⟨fun v => ?_, ConductorInfCharCompat.unique s, ?_⟩
  · obtain ⟨a, ε, r, L⟩ := llc.2.2.1
    obtain ⟨loc, unr, -⟩ := comp a ε r L F f s
    obtain ⟨⟨σ, l, -⟩, uniq⟩ := loc v
    have same {V : LocalCorrespondence.WD (LocalCorrespondence.lf v) f.n} {c d} (h : WeilDeligneDictionary.IsCond V c) (k : WeilDeligneDictionary.IsCond V d) : c = d := h.1.elim fun M t => mod_cast (h.2 M t).symm.trans (k.2 M t)
    have iso {V U : LocalCorrespondence.WD (LocalCorrespondence.lf v) f.n} {c} := WeilDeligneDictionary.isoCond _ _ V U c
    have c := (aw a ε r L _ _ (r _ _ σ)).1
    have : weilDeligneArtinConductor ε (r _ _ σ) = aExp f v := Nat.sInf_mem (s := {c : ℕ | ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ V, HasFiniteLocalParameter r v f.φ V → weilDeligneArtinConductor ε V = c})
      ⟨weilDeligneArtinConductor ε (r _ _ σ), fun a' ε' r' L' V ⟨τ, k, i⟩ => same (aw _ _ _ L' _ _ V).1 <| iso i <| iso ((L'.2.2.inj _ _ _ _).1 (uniq σ τ l k)) <|
        iso (llc.2.2.2.2.2.1 _ _ _ _ _ _ L L' _ _ σ) c⟩ a ε r L _ ⟨σ, l, Z.Form.FC.iso_refl _⟩
    rw [this] at c
    rw [unr]
    exact ⟨fun e => ⟨σ, l, (con.1 _ _ _).1 (e ▸ c)⟩, fun ⟨τ, k, u⟩ => same (iso ((L.2.2.inj _ _ _ _).1 (uniq σ τ l k)) c) ((con.1 _ _ _).2 u)⟩
  rintro a ε r - ⟨n, _, _, co, _, _, _⟩ ⟨e, π, ψ, h, rc, -, -, x⟩ w hw
  obtain rfl : f.n = n := e
  have k (τ) (e : InfinitePlace.mk τ = w) := ConductorInfCharCompat.of_rec h (rc.2 τ) (x τ (e ▸ hw))
  have ne := mt ComplexEmbedding.isReal_iff.2 (InfinitePlace.isComplex_iff.1 hw)
  constructor <;> rw [k _ (by simp)] <;> simp [ne, neg_div, sub_eq_add_neg]

end ArtinSoluble.X.A12
