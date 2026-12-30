import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.TubularNeighbourhoodLift
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.NeighbouringLayers
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.UniformBoundedness
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.Building
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum
open CategoryTheory Ch ArtinAllFields.Cx Multiplicative

def SmithTheory.bound (N s d : ℕ) : ℕ := (SmithTheory.exists_bdd N s d (SmithTheory.exists_buildingTube_isGood N s d).choose).choose

theorem SmithTheory.section_src {p N : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] (G : Type) [Group G]
    (X : Side p K) (S) (π : Submodule R (GA K N → W)) :
    let t := (X.sys (coef S (cong p K N) π) .univ).map (srcSys G X (coef S (cong p K N) π)) (·, 1) id
    IsHom 0 t ∧ ∀ x, Sys.map _ _ Prod.fst id (t x) = x := by
  have a : (X.sys (coef S (cong p K N) π) .univ).IsMap (srcSys G X (coef S (cong p K N) π)) id (·, 1) id :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => id, fun _ _ _ _ h => funext fun a => h a fun _ _ => .inr (.inr trivial)⟩
  have b : (srcSys G X (coef S (cong p K N) π)).IsMap (X.sys (coef S (cong p K N) π) .univ) id Prod.fst id :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => id, by rintro _ _ _ _ rfl; exact zero_mem _⟩
  refine ⟨a.isHom X.valid_sys (Vals.valid_src (W := fun _ => W) (j := ()) X.valid_sys), Sys.Ch.ind' (by simp) (fun s n f m => ?_) (by simp +contextual)⟩
  rw [a.map_of m, b.map_of (a.sub s n f m)]; simp [Function.comp_def]

theorem SmithTheory.IsOver.ind_mem {p N : ℕ} [Fact p.Prime] {K L R Q Q₀ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [CommRing R] {X : Side p K} {T}
    {Y : Side p L} {S i θ₀ θ} {m : Q₀ → Q} {χ : Torus N L →* Rˣ} {χ₀ : Torus N K →* Rˣ} (h : IsOver X T θ₀ Y S θ i m)
    (res : ∀ t, χ (part S ∘ ideleMap i ∘ t) = χ₀ (part T ∘ t)) :
    ∀ f ∈ ind Y S (permRep θ χ), (fun a q => f (adelicGeneralLinearMap i a) (m q)) ∈ ind X T (permRep θ₀ χ₀) := fun f hf b t k a =>
  funext ((θ₀ (part T ∘ t)).surjective.forall.2 fun q => by
    simpa [adelicGeneralLinearMap_part, h.lev, ← res, h.eqv] using
      congrFun (hf _ (ideleMap i ∘ t) ((isTri_adelicGeneralLinearMap h.side).2 k) (adelicGeneralLinearMap i a)) (θ (part S ∘ ideleMap i ∘ t) (m q)))

namespace Stage
variable {p N n c₀ i s d : ℕ} [Fact p.Prime] [NeZero N] {k : Type} [Field k] [CharP k p] [PerfectRing k p] [Algebra (ZMod p) k] [Algebra ℤ_[p] k]
  [StableData p] [Stable p] {K : ℕ → Type} [∀ k, Field (K k)] [∀ k, NumberField (K k)] {X : ∀ k, Side p (K k)} {S : ∀ k, Set (Pl (K k))}
  {E D Q B C α : Type} [Preorder C] [CommGroup D] [CommGroup Q] [Finite Q] {ι : ∀ k, E → K k} {g : MulAut Q} {τ : ∀ k, Torus (K k) N →* D × Q}
  {la : ∀ i, (Af (K i))ˣ → α → k × D} (T : Stage n X S ι g c₀ τ la) (h : i < n) (U : Levels C g) (V : LatMap p B g n)
  (deep : IsNeatQuotient p n S τ (⨆ c, U.U c))

omit [Fact p.Prime] [PerfectRing k p] [Algebra (ZMod p) k] [Algebra ℤ_[p] k] [StableData p] [Stable p] in
theorem _root_.ArtinAllFields.SphereSpectrum.SmithTheory.char_groupRing : (p : MonoidAlgebra k D) = 0 := by rw [← map_natCast (algebraMap k _), CharP.cast_eq_zero, map_zero]

include deep

theorem bdd_toLayer (l : i ≤ n) (sm cl) {c : Ker N N (K i) k} (Z : letI := T.act; SphericalZetaLift (T.galLev i l) c) (hs : (S i).ncard ≤ s) (hd : deg (K i) ≤ d) (j) :
    SmithTheory.Bdd (1 : Module.End (MonoidAlgebra k D) ((T.toLayer l U V sm cl Z).X.obj j)) (SmithTheory.exists_bdd_one N s d).choose :=
  letI := T.act
  (SmithTheory.exists_bdd_one N s d).choose_spec p _ _ _ (X i) (S i) (T.θ l U j.1) _ (T.galLev i l).1 SmithTheory.char_groupRing hs hd (T.smooth_θ U l sm _) (T.neat_theta_of_neatAt U l (deep.at _))

attribute [local irreducible] Sys.map eqZeta SmithTheory.br

set_option maxHeartbeats 600000 in
theorem layer_comparison_of_reduces (sm₀ sm cl₀ cl) {e₀ : Ker N N (K i) k} {e : Ker N N (K (i + 1)) k} (Z₀ : letI := T.act; SphericalZetaLift (T.galLev i h.le) e₀)
    (Z : letI := T.act; SphericalZetaLift (T.galLev (i + 1) h) e) (hs : ∀ i ≤ n, (S i).ncard ≤ s) (hd : ∀ i ≤ n, deg (K i) ≤ d) (u : (MonoidAlgebra k D)ˣ)
    (red : letI := T.act; BrauerQuotient.Reduces (X i) (S i) (X (i + 1)) (S (i + 1)) (T.emb i h) (ofAdd (p ^ i : ℕ) : Cyc p (i + 1))
      Z.f (fun s U => algebraMap k _ (Z.e s U)) Z₀.f (fun s U => algebraMap k _ (Z₀.e s U)) u.1) :
    Nonempty (Pat.LayerLinkData (T.toLayer h.le U V sm₀ cl₀ Z₀) (T.toLayer (i := i + 1) h U V sm cl Z) ((𝟭 C).prod (GammaSpaceModel.Mid.down B (GammaSpaceModel.step p i)).toFunctor)
      ((𝟭 C).prod (GammaSpaceModel.Mid.up B (GammaSpaceModel.step p i)).toFunctor) (fun c => (𝟙 c.1, GammaSpaceModel.Mid.c B (GammaSpaceModel.step p i))) (SmithTheory.bound N s d)) := by
  let _ := T.act; let _ := T.actDown i
  let χ := (MonoidAlgebra.of k D).toHomUnits
  let up := (𝟭 C).prod (GammaSpaceModel.Mid.up B (GammaSpaceModel.step p i)).toFunctor
  let dn := (𝟭 C).prod (GammaSpaceModel.Mid.down B (GammaSpaceModel.step p i)).toFunctor
  have char := SmithTheory.char_groupRing (p := p) (k := k) (D := D)
  obtain ⟨P, good⟩ := (SmithTheory.exists_buildingTube_isGood N s d).choose_spec p (K i) (Cyc p (i + 1)) (X i) (S i) (T.galLev i h.le).1 (hs i h.le) (hd i h.le)
  obtain ⟨W, tb, inv⟩ := T.exists_tubes h U V sm deep good
  have fx := T.isFix h U V sm
  have res := T.isRes h sm χ
  have bd (c) := (SmithTheory.exists_bdd N s d (SmithTheory.exists_buildingTube_isGood N s d).choose).choose_spec (fx c) res (T.neat_theta_of_neatAt U h (deep.at c)) char (hs _ h) (hd _ h)
  have tbs : SmithTheory.IsTubes (Q := fun j : C × SingleObj (GammaSpaceModel.Mid B (GammaSpaceModel.step p i)) => Pts p U (i + 1) j.1) (X (i + 1)) (S (i + 1)) (T.emb i h) P
      (SmithTheory.pullVals (T.vals (k := i + 1) h U V χ) up) fun j => W j.1 :=
    ⟨T.galLev (i + 1) h, fun σ a => by obtain ⟨j, rfl⟩ := Cyc.exists_nat σ; rw [← T.emb_gal, ← T.actDown_nat], fun j => (tb j.1).valid,
      fun j => (tb j.1).projective (fx _) res good, fun φ f a q ne => ⟨_, _, ne, fun x => inv _ _ φ.1.le φ.2 x a q⟩⟩
  have me : ((SmithTheory.pullVals (T.vals (k := i + 1) h U V χ) up).scalars (Pat.mono D k)).HasMeans p :=
    ⟨fun j => (T.hasMeans (i := i + 1) h U V).closed ((Pat.ix _ up).obj j), fun φ => (T.hasMeans (i := i + 1) h U V).isMean ((Pat.ix _ up).map φ)⟩
  let ν (c : C) : Equiv.Perm (Pts p U (i + 1) c) := ⟨SmithTheory.midPerm h U V c (GammaSpaceModel.Mid.c B _), fun q => Pts.proj le_rfl ((SmithTheory.midPerm h U V c (GammaSpaceModel.Mid.c B _)).symm q),
    fun _ => by simp, fun _ => by simp⟩
  have hν (c) : SmithTheory.midPerm h U V c (GammaSpaceModel.Mid.c B _) = ν c := Equiv.ext fun _ => rfl
  simp only [hν] at fx tb bd
  refine ⟨⟨tbs.obj me, fun j => (P.down (X i) (X (i + 1)) (T.emb i h) (W j.1) (coef (S (i + 1)) (cong p _ N) ((T.vals (k := i + 1) h U V χ).π (up.obj j)))
      (coef (S i) (cong p _ N) ((T.vals h.le U V χ).π (dn.obj j))) (SmithTheory.incl p i U j.1) :),
    fun j => (P.up (X (i + 1)) (T.emb i h) (W j.1) (coef (S (i + 1)) (cong p _ N) ((T.vals (k := i + 1) h U V χ).π (up.obj j))) :), ?_, ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩⟩
  · refine tbs.sph me (T.hasMeans h.le U V) (T.galLev i h.le) (T.isProj h.le U V sm₀ χ) dn (.id _)
      (fun j => ⟨⟨SmithTheory.pullFn 1 (T.emb i h) (SmithTheory.incl p i U j.1), fun _ _ => rfl⟩, fun _ _ => rfl⟩) (fun j => (tb j.1).isMap_down (fx _) res) (fun _ _ => rfl) ?_ fun _ _ => rfl
    rintro a b ⟨l, (w : GammaSpaceModel.Mid B (GammaSpaceModel.step p i))⟩ f
    refine funext₂ fun x q => congrArg₂ f ?_ ?_
    · show adelicGeneralLinearMap (gal _ w.right⁻¹) (1 * adelicGeneralLinearMap _ x) = 1 * adelicGeneralLinearMap _ (adelicGeneralLinearMap (gal _ (GammaSpaceModel.cycMap (GammaSpaceModel.step p i) w.right)⁻¹) x)
      rw [one_mul, one_mul, ← adelicGeneralLinearMap_comp, ← adelicGeneralLinearMap_comp, ← map_inv]
      exact congrArg (adelicGeneralLinearMap · x) (RingHom.ext fun a => (tbs.eqv _ a).symm)
    · have := SmithTheory.midPerm_incl h U V b.1 w⁻¹ q
      rw [map_inv, map_inv, map_inv] at this
      exact congrArg (Pts.proj l.le) this
  · exact tbs.sph me (T.hasMeans (i := i + 1) h U V) (T.galLev (i + 1) h) (T.isProj (i := i + 1) h U V sm χ) up (generalLinearEmbeddingMap (T.emb i h)) (fun _ => .id) (fun j => (tb j.1).isMap_up (fx _) res)
      (fun _ => tbs.gk _) (fun _ _ => rfl) fun _ _ => rfl
  · exact (bd j.1).1
  · exact ((bd j.1).2 T.actDown_gen good (tb j.1) :)
  · have pm := (tb j.1).isPerm (fx _) res char T.actDown_gen good
    exact ⟨.of pm.isDifferentialGraded0, _, _, pm, good.equiv _ _ _ (SmithTheory.projective_inducedCoefficientModule _ (χ.comp ((MonoidHom.fst _ _).comp (τ i))) (T.galLev i h.le).1 (fx j.1).smooth₀
      (IsLocallyConstant.comp sm₀ fun x => χ x.1)), fun x => ((tb j.1).legs (fx _) res x).1⟩
  have sec := SmithTheory.section_src (Cyc p i) (X i) (S i) ((T.vals h.le U V χ).π (dn.obj j))
  refine ⟨_, ⟨_, _, u, (fx j.1).isPerm res (.inr ⟨rfl, rfl⟩) char, (fx j.1).isPerm res (.inl ⟨rfl, rfl⟩) char, fun x _ => (fx j.1).brauerOnChains_map res x,
    sec.1, sec.2, fun a => ?_⟩, fun x => ((tb j.1).legs (fx _) res x).2⟩
  obtain ⟨z, st⟩ := red (fun x => .single (la _ x a).2 (la _ x a).1)
    ⟨cl.smooth.comp fun y => MonoidAlgebra.single (y a).2 (y a).1, fun _ _ => by rw [cl.princ], fun _ _ u => by rw [cl.unram _ _ u]⟩
    (fun x => by rw [T.ideleFunction_gal_invariant (i + 1) h]) _ _ ((T.vals (k := i + 1) h U V χ).π (up.obj j)) ((T.vals h.le U V χ).π (dn.obj j)) (.funLeft _ _ (ν j.1).symm)
    (.funLeft _ _ (SmithTheory.incl p i U j.1)) (by
      let F : Equiv.Perm (Pts p U (i + 1) j.1) →* Module.End (MonoidAlgebra k D) (Pts p U (i + 1) j.1 → MonoidAlgebra k D) :=
        ⟨⟨fun ν => .funLeft _ _ ν.symm, rfl⟩, fun _ _ => rfl⟩
      exact (F.map_pow _ p).symm.trans (congrArg F (fx j.1).pow))
    (fun w => funext fun q => congrArg w ((Equiv.symm_apply_eq _).2 (((fx j.1).fixed _).1 ⟨q, rfl⟩).symm))
    ((T.vals (k := i + 1) h U V χ).mem (up.map (X := j) (Y := j) (𝟙 j.1, GammaSpaceModel.Mid.c B (GammaSpaceModel.step p i)))) ((fx j.1).emb.ind_mem res.res)
  simp only [Function.comp_def, T.embedding_compat] at st
  exact ⟨z, ⟨st.isHom, st.eqv⟩, st.htpy, (fx j.1).induces res char (Z₀ := u.1 • (T.toLayer h.le U V sm₀ cl₀ Z₀).Z a (dn.obj j)) st⟩

end ArtinAllFields.SphereSpectrum.Stage
