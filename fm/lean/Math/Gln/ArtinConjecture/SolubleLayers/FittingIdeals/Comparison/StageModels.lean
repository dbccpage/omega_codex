import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.ComparisonMaps
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.GlobalComparison
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.GlobalNaturality
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.LocalComparison
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.BundleFamily
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.ComplexPair

noncomputable section
namespace ArtinSoluble.R.ModelComparison₂
open Function ArtinSoluble.Cech Setting Glue

variable {p : ℕ} [Fact p.Prime] {D : Setting p} [D.Strict] {X : Slice D} [X.Principal] {C : X.Bundles} {j : Relabel D}
  {K : D.Cover X.toSliceRing 5}

variable (C j) in
structure AllRed : Prop where
  red : ∀ o {B : D.Layer} {Q}, B.IsBottom X.n → B.Sufficient (⊥ : D.Pt X.toSliceRing) Q → AtGauss (C.W o) j (o.elim ∅ D.strictAt) B Q

variable {a a' : (K.probing X.n).Stage}

def stageProbes (a : (K.probing X.n).Stage) : Finset D.Probe := Finset.univ.biUnion a.Q

theorem splitsQ (a : (K.probing X.n).Stage) : a.L.L.Splits (stageProbes a) := a.good.splits

theorem stageProbes_mono (h : a ≤ a') : stageProbes a ⊆ stageProbes a' := Finset.biUnion_mono fun i _ => h.2 i

theorem layer_le (h : a ≤ a') : a'.L.L ≤ a.L.L := h.1

abbrev middle (h : a ≤ a') : (K.probing X.n).Stage := ⟨a.L, a'.Q, (K.probing X.n).anti h.1 a'.good⟩

def repsOf (a : (K.probing X.n).Stage) (t : Bool) : Reps a.L.L t := Classical.arbitrary _

theorem isLam_exp {B : D.Layer} {g g'} (h : B.IsLam j.lam g g') : B.toGal g' = B.toGal g ^ j.exp B := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := B.exists_exponent
  obtain ⟨m, o, hm⟩ := j.exists_exp (k + l)
  rw [pow_add] at hm
  rw [hk m o (dvd_of_mul_right_dvd hm), ← j.toGal_pw_eq_pow_exp,
    j.toGal_pw_eq_zpow_of_odd (m := m) (hl _) o.natCast (by simpa using dvd_of_mul_left_dvd hm), zpow_natCast]

namespace AllRed
variable (H : AllRed C j) (V : Small X) (S : Type) [CommRing S] [Algebra (Iwasawa X.Λ D.Γ) S]
  (ha : a.L.L.HasBottom X.n a.L.L) (ha' : a'.L.L.HasBottom X.n a'.L.L)

include H ha in
theorem fits (o : Option Bool) : Fits j (o.elim ∅ D.strictAt) a.L.L (stageProbes a) ((C.glue K).datum o a) := by
  have sub : ∀ I, ((C.glue K).datum o a).faceIndexUnion I ⊆ stageProbes a := fun I q hq =>
    let ⟨i, _, h⟩ := Datum.mem_faceIndexUnion.1 hq
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩
  refine ⟨H.red o ha.bottom, rfl, sub, ha, splitsQ a, fun I y hy => ?_⟩
  rw [K.onFace_iff] at hy
  obtain ⟨i, hi⟩ := I.nonempty
  refine (a.good.suff i y (hy i hi)).mono (fun q hq => Datum.mem_faceIndexUnion.2 ⟨i, hi, hq⟩) ((splitsQ a).subset (sub I)) fun q hq => ?_
  obtain ⟨i, hi, h⟩ := Datum.mem_faceIndexUnion.1 hq
  exact (a.good.suff i y (hy i hi)).simple q h

def cX : Std V S j (V.residualModelX (splitsQ a)) ((C.glue K).datum none a) := (nonempty_std V S (H.fits ha none) _).some

def cY (t) : Cmp (algebraMap _ S ∘ K.lift) (V.mat3 S (V.localModelOverBottom (repsOf a t))) (fun _ _ => False)
    (((C.glue K).inc (.bar _ K.lift S) t).coker.obj a) :=
  (V.exists_local_comparison_over_homLoc (repsOf a t) (splitsQ a) (C.glue K) a (H.cX V S ha) (H.fits ha (some t)) (H.fits ha none).red).choose

theorem overLoc (t) : (H.cX V S ha).toCmp.Over (H.cY V S ha t) (V.toMatrixComplexHom S (V.homLoc (repsOf a t) (splitsQ a)))
    (((C.glue K).inc (.bar _ K.lift S) t).toCoker.app a) :=
  (V.exists_local_comparison_over_homLoc (repsOf a t) (splitsQ a) (C.glue K) a (H.cX V S ha) (H.fits ha (some t)) (H.fits ha none).red).choose_spec

theorem comparison_over_cocycleModelHom (h : a ≤ a') {g g'} (hg : a.L.L.IsLam j.lam g g') : (H.cX V S ha).toCmp.Over (H.cX V S ha').toCmp
    (V.toMatrixComplexHom S (V.cocycleModelHom (splitsQ a) (splitsQ a') (layer_le h) (stageProbes_mono h) g)) (((C.glue K).sys (.bar _ K.lift S) none).map h g') :=
  Std.over _ _ (splitsQ a) (splitsQ a') (layer_le h) (stageProbes_mono h) ha.bottom.isAnticyclotomic.abelian ((C.glue K).datum_mono _ h) rfl
    (isLam_exp hg) _ (fun _ => rfl) (fun _ => rfl) rfl (H.cX (a := middle h) V S ha) rfl rfl

theorem comparison_over_localModelHom (h : a ≤ a') {g g'} (hg : a.L.L.IsLam j.lam g g') (t) : (H.cY V S ha t).Over (H.cY V S ha' t)
    (V.toMatrixComplexHom S (V.localModelHom (repsOf a t) (repsOf a' t) (layer_le h) g)) (((C.glue K).inc (.bar _ K.lift S) t).coker.map h g') :=
  (H.comparison_over_cocycleModelHom V S ha ha' h hg).quot (H.overLoc V S ha t) (H.overLoc V S ha' t) _ _
    (fun I => toCoker_surj ((((C.glue K).inc (.bar _ K.lift S) t).app a).app I) 1)
    (fun I => ((C.glue K).inc (.bar _ K.lift S) t).toCoker.nat h g' I 1) fun I x hx =>
      letI := V.mod (onFace_kill (uS X S) (algebraMap _ S ∘ K.lift) I)
      V.loc_nat (repsOf a t) (repsOf a' t) (splitsQ a) (splitsQ a') (layer_le h) (stageProbes_mono h) g (x := x)
        (funext fun i => hx (.inl i) id)

include H V in
theorem modelsXY (hd : Deep (algebraMap _ S ∘ K.lift) (S ⧸ Ideal.span {uS X S})) : Glue.Family.ModelsXY (F := D.frame X.n j.lam) S (C.glue K) :=
  ⟨fun _ ha => (H.cX V S ha).toCmp.hasModel hd False.elim, fun t _ ha => (H.cY V S ha t).hasModel hd False.elim⟩

end ArtinSoluble.R.ModelComparison₂.AllRed

namespace ArtinSoluble.R.ModelComparison₂.AllRed
open Function ArtinSoluble.Cech Setting Glue
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} [X.Principal] {C : X.Bundles} {j : Relabel D}
  {K : D.Cover X.toSliceRing 5} {a a' : (K.probing X.n).Stage}
variable (H : AllRed C j) (V : Small X) (S : Type) [CommRing S] [Algebra (Iwasawa X.Λ D.Γ) S]
  (ha : a.L.L.HasBottom X.n a.L.L) (ha' : a'.L.L.HasBottom X.n a'.L.L)

def cS (t) : Std V S j (V.residualModelS (splitsQ a) t) ((C.glue K).datum (some t) a) := (nonempty_std V S (H.fits ha (some t)) _).some

theorem overS (h : a ≤ a') (t) : (H.cS V S ha t).toCmp.Over (H.cS V S ha' t).toCmp
    (V.toMatrixComplexHom S (V.symbolModelHom (splitsQ a) (splitsQ a') (layer_le h) (stageProbes_mono h) t)) (((C.glue K).sys (.bar _ K.lift S) (some t)).map h 1) :=
  Std.over _ _ (splitsQ a) (splitsQ a') (layer_le h) (stageProbes_mono h) ha.bottom.isAnticyclotomic.abelian ((C.glue K).datum_mono _ h) rfl
    (g := 1) (by rw [map_one, one_pow]) _
    (fun x => by rw [show baseLayerConj (layer_le h) 1 x = ⟨x, h.1 x.2⟩ from Subtype.ext (by simp [baseLayerConj])]; rfl)
    (fun _ => (map_one V.ρ).symm) rfl (H.cS (a := middle h) V S ha t) rfl rfl

include H V in
theorem models (hd : Deep (algebraMap _ S ∘ K.lift) (S ⧸ Ideal.span {uS X S})) :
    Glue.Family.Models (F := D.frame X.n j.lam) (C.glue K) S where
  sys
    | none, _, ha => (H.cX V S ha).toCmp.hasModel hd fun h => (h rfl).elim
    | some t, _, ha => (H.cS V S ha t).toCmp.hasModel hd fun _ => inferInstance
  Y t _ ha := (H.cY V S ha t).hasModel hd False.elim

end AllRed
end ArtinSoluble.R.ModelComparison₂
