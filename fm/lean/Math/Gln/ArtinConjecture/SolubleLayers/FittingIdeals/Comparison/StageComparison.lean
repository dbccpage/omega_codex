import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.StageModels
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.GlobalClosedPoint
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.LocalClosedPoint

noncomputable section
namespace ArtinSoluble.R.ModelComparison₂
open Function ArtinSoluble.Cech Setting Glue IsLocalRing T2

variable {p : ℕ} [Fact p.Prime] {D : Setting p} [D.Strict] {X : Slice D} [X.Principal] {C : X.Bundles} {j : Relabel D}
  {K : D.Cover X.toSliceRing 5} {S : Type} [CommRing S] [Algebra (Iwasawa X.Λ D.Γ) S] {𝔫 : Ideal S}
  {A : Coeff (algebraMap X.Λ (Iwasawa X.Λ D.Γ) X.u) K.lift S} {π : A.Hom (.bar _ K.lift S)}

variable (C j 𝔫 π) in
structure Inputs : Prop where
  H : AllRed C j
  base : Base (uS X S) (algebraMap _ S ∘ K.lift) 𝔫
  le : (maximalIdeal (Iwasawa X.Λ D.Γ)).map (algebraMap _ S) ≤ 𝔫
  red : ∀ a, (((C.glue K).change π none).two.app a).IsRed (uS X S)
  redY : ∀ t a, (((C.glue K).changeY π t).two.app a).IsRed (uS X S)

theorem lam_one (B : D.Layer) (l) : B.IsLam l 1 1 := ⟨0, fun _ _ _ => by rw [map_one, one_pow]⟩

theorem conj_dom {B B' : D.Layer} (h : B' ≤ B) {g x : D.GK} (hg : g ∈ D.basisVectorStabilizer) (hx : x ∈ B'.sub ⊓ D.basisVectorStabilizer) :
    g * x * g⁻¹ ∈ B.sub ⊓ D.basisVectorStabilizer :=
  ⟨Subgroup.Normal.conj_mem (H := B.sub) inferInstance x (h hx.1) g, D.basisVectorStabilizer.mul_mem (D.basisVectorStabilizer.mul_mem hg hx.2) (inv_mem hg)⟩

theorem conj_locDom {n l t} {B B' : D.Adm n} (h : B ≤ B') {g : D.GK} (hg : g ∈ D.basisVectorStabilizer) {ω : Place p × D.GK}
    (hω : (D.frame n l).LocDom t B' ω) : (D.frame n l).LocDom t B (g • ω.1, g * ω.2 * g⁻¹) :=
  ⟨smul_mem_side g hω.1, show (g * ω.2 * g⁻¹) • g • ω.1 = g • ω.1 by
    rw [mul_smul, inv_smul_smul, mul_smul, show ω.2 • ω.1 = ω.1 from hω.2.1], conj_dom h hg hω.2.2⟩

namespace Inputs
variable (I : Inputs C j 𝔫 π) (V : Small X)
include I

theorem kill (x : S ⧸ 𝔫) : uS X S • x = 0 := by
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.2 I.base.mem, zero_mul]

theorem closed : letI := V.mod I.kill; ∀ r ∈ maximalIdeal V.R, ∀ x : S ⧸ 𝔫, r • x = 0 := fun r hr x => by
  change V.lift S r • x = 0
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.2 (V.lift_mem I.le hr), zero_mul]

theorem exists_global_comparison_degree_zero : ∃ R : Realises ((D.frame X.n j.lam).stages (K.probing X.n)) (((C.glue K).sys A none).two.sys (tor S false (S ⧸ 𝔫)))
    (fun _ x => x = 0) (S ⧸ 𝔫) (fun _ (ω : Unit) => ω) (fun _ _ => True) (fun _ _ => True),
    ∀ a ha x ω, True → R.j a ((I.H.cX (a := a) V S ha).t0 I.base (I.red a) x) ω = mvec (V.InvariantCoordinateMatrix.map (V.lift S)) x.1 ω := by
  let := V.mod I.kill
  have rd := fun (a : (K.probing X.n).Stage) (ha : a.L.L.HasBottom X.n a.L.L) =>
    V.reads_lift I.kill (V.readsX0 (I.closed V) (splitsQ a) ha.bottom.isAnticyclotomic)
  refine exists_realises ((D.frame X.n j.lam).stages (K.probing X.n)) ((C.glue K).sys A none) _ _ rd
    (fun a ha => (I.H.cX (a := a) V S ha).t0 I.base (I.red a)) (fun a ha => (Cmp.t0_bij ..).2)
    (fun a ha x => (LinearMap.map_eq_zero_iff _ (Cmp.t0_bij ..).1).trans Subtype.ext_iff) (fun _ => lam_one _ _) (fun _ => rfl)
    (fun _ _ _ _ => id) (fun _ _ _ _ => id) fun {a a'} h ha ha' g hg g' hl x => ?_
  obtain ⟨x', e, e'⟩ := (I.H.comparison_over_cocycleModelHom V S ha ha' h hl).t0 I.base (I.red a) (I.red a') (two_nat ((C.glue K).change π none) h g') x
  exact ⟨x', e, fun ω _ => (congrArg (mvec _ · _) e').trans (congrFun (V.invariantCoordinateMatrix_natural (I.closed V) hg x.1) ω)⟩

theorem exists_X1 : ∃ R : Realises ((D.frame X.n j.lam).stages (K.probing X.n)) (((C.glue K).sys A none).two.sys (tor S true (S ⧸ 𝔫)))
    (fun _ x => x = 0) (S ⧸ 𝔫) (fun g x => g * x * g⁻¹) (fun a x => x ∈ a.L.L.sub ⊓ D.basisVectorStabilizer) (fun a => (D.frame X.n j.lam).IsH1 a.L),
    ∀ (a : (K.probing X.n).Stage) ha x, ∀ ω ∈ a.L.L.sub ⊓ D.basisVectorStabilizer,
      R.j a ((I.H.cX (a := a) V S ha).t1 I.base (I.red a) x) ω = mvec ((V.CocycleCoordinateMatrix (splitsQ a)).map (V.lift S)) x.1 ω := by
  let := V.mod I.kill
  have rd := fun (a : (K.probing X.n).Stage) (ha : a.L.L.HasBottom X.n a.L.L) =>
    V.reads_lift I.kill (V.readsX1 (I.closed V) j.lam (splitsQ a) ha.bottom.isAnticyclotomic)
  refine exists_realises ((D.frame X.n j.lam).stages (K.probing X.n)) ((C.glue K).sys A none) _ _ rd
    (fun a ha => (I.H.cX (a := a) V S ha).t1 I.base (I.red a)) (fun a ha => Cmp.t1_surj _ _ _)
    (fun a ha x => (I.H.cX (a := a) V S ha).t1_eq_zero I.base (I.red a) x) (fun _ => lam_one _ _) (fun _ => by simp)
    (fun _ _ _ e h => ⟨charOn_congr e h.1, fun g hg ht => (e g hg).trans (h.2 g hg ht)⟩)
    (fun h _ hg _ => conj_dom h.1 hg) fun {a a'} h ha ha' g hg g' hl x => ?_
  obtain ⟨x', e, e'⟩ := (I.H.comparison_over_cocycleModelHom V S ha ha' h hl).t1 I.base (I.red a) (I.red a') (two_nat ((C.glue K).change π none) h g') x
  exact ⟨x', e, fun ω hω => (congrArg (mvec _ · _) e').trans
    (V.cocycleCoordinateMatrix_natural (I.closed V) (splitsQ a) (splitsQ a') (layer_le h) (stageProbes_mono h) hg (x := x.1) x.2 hω)⟩

theorem exists_local_comparison_degree_zero (t) : ∃ R : Realises ((D.frame X.n j.lam).stages (K.probing X.n)) (((C.glue K).inc A t).coker.two.sys (tor S false (S ⧸ 𝔫)))
    (fun _ x => x = 0) (S ⧸ 𝔫) (fun g (v : Place p) => g • v) (fun _ v => v ∈ (D.strictAt t)) (fun a => (D.frame X.n j.lam).IsLoc0 t a.L),
    ∀ a ha x, ∀ ω ∈ (D.strictAt t),
      R.j a ((I.H.cY (a := a) V S ha t).t0 I.base (I.redY t a) x) ω = mvec ((V.LocalInvariantCoordinateMatrix (repsOf a t)).map (V.lift S)) x.1 ω := by
  let := V.mod I.kill
  have rd := fun (a : (K.probing X.n).Stage) (ha : a.L.L.HasBottom X.n a.L.L) =>
    V.reads_lift I.kill (V.readsY0 (I.closed V) j.lam (repsOf a t) ha.bottom.isAnticyclotomic)
  refine exists_realises ((D.frame X.n j.lam).stages (K.probing X.n)) ((C.glue K).inc A t).coker _ _ rd
    (fun a ha => (I.H.cY (a := a) V S ha t).t0 I.base (I.redY t a)) (fun a ha => (Cmp.t0_bij ..).2)
    (fun a ha x => (LinearMap.map_eq_zero_iff _ (Cmp.t0_bij ..).1).trans Subtype.ext_iff) (fun _ => lam_one _ _) (one_smul _)
    (fun _ _ _ e h v hv g hg => (e _ (smul_mem_side g hv)).trans ((h v hv g hg).trans (e v hv).symm))
    (fun _ g _ _ => smul_mem_side g) fun {a a'} h ha ha' g hg g' hl x => ?_
  obtain ⟨x', e, e'⟩ := (I.H.comparison_over_localModelHom V S ha ha' h hl t).t0 I.base (I.redY t a) (I.redY t a') (two_nat ((C.glue K).changeY π t) h g') x
  exact ⟨x', e, fun ω hω => (congrArg (mvec _ · _) e').trans
    (V.localInvariantCoordinateMatrix_natural (I.closed V) (repsOf a t) (repsOf a' t) (layer_le h) hg x.1 hω)⟩

theorem exists_local_comparison_degree_one (t) : ∃ R : Realises ((D.frame X.n j.lam).stages (K.probing X.n)) (((C.glue K).inc A t).coker.two.sys (tor S true (S ⧸ 𝔫)))
    (fun _ x => x = 0) (S ⧸ 𝔫) (fun g (ω : Place p × D.GK) => (g • ω.1, g * ω.2 * g⁻¹)) (fun a => (D.frame X.n j.lam).LocDom t a.L)
    (fun a => (D.frame X.n j.lam).IsLoc1 t a.L), ∀ (a : (K.probing X.n).Stage) ha x ω, (D.frame X.n j.lam).LocDom t a.L ω →
      R.j a ((I.H.cY (a := a) V S ha t).t1 I.base (I.redY t a) x) ω = mvec ((V.LocalCocycleCoordinateMatrix (repsOf a t)).map (V.lift S)) x.1 ω := by
  let := V.mod I.kill
  have rd := fun (a : (K.probing X.n).Stage) (ha : a.L.L.HasBottom X.n a.L.L) =>
    V.reads_lift I.kill (V.readsY1 (I.closed V) j.lam (repsOf a t) ha.bottom.isAnticyclotomic)
  refine exists_realises ((D.frame X.n j.lam).stages (K.probing X.n)) ((C.glue K).inc A t).coker _ _ rd
    (fun a ha => (I.H.cY (a := a) V S ha t).t1 I.base (I.redY t a)) (fun a ha => Cmp.t1_surj _ _ _)
    (fun a ha x => (I.H.cY (a := a) V S ha t).t1_eq_zero I.base (I.redY t a) x) (fun _ => lam_one _ _) (fun _ => by simp)
    (fun _ _ _ e h => ⟨fun v hv => charOn_congr (fun x hx => e (v, x) ⟨hv, hx⟩) (h.1 v hv),
      fun ω hω g hg => (e _ (conj_locDom le_rfl hg.2 hω)).trans ((h.2 ω hω g hg).trans (e ω hω).symm)⟩)
    (fun h _ hg _ => conj_locDom h.1 hg) fun {a a'} h ha ha' g hg g' hl x => ?_
  obtain ⟨x', e, e'⟩ := (I.H.comparison_over_localModelHom V S ha ha' h hl t).t1 I.base (I.redY t a) (I.redY t a') (two_nat ((C.glue K).changeY π t) h g') x
  exact ⟨x', e, fun ω hω => (congrArg (mvec _ · _) e').trans
    (V.localCocycleCoordinateMatrix_natural (I.closed V) (repsOf a t) (repsOf a' t) (layer_le h) hg (x := x.1) x.2 hω.1 hω.2)⟩

include V

theorem truthXY : Nonempty (Tri.TruthXY ((D.frame X.n j.lam).stages (K.probing X.n)) 𝔫 ((C.glue K).tri A)) := by
  let := V.mod I.kill
  obtain ⟨X0, h0⟩ := I.exists_global_comparison_degree_zero V
  obtain ⟨X1, h1⟩ := I.exists_X1 V
  choose Y0 k0 using I.exists_local_comparison_degree_zero V
  choose Y1 k1 using I.exists_local_comparison_degree_one V
  refine ⟨X0, X1, Y0, Y1, fun t a ha z v hv => ?_, fun t a ha z ω hω => ?_,
    fun {a} ha => V.spans (I.H.cX (a := a) V S ha).toCmp I.base I.le (I.red a),
    fun t a ha => V.spans (I.H.cY (a := a) V S ha t) I.base I.le (I.redY t a)⟩
  · obtain ⟨x, rfl⟩ := ((I.H.cX (a := a) V S ha).t0_bij I.base (I.red a)).2 z
    obtain ⟨x', e, e'⟩ := (I.H.overLoc (a := a) V S ha t).t0 I.base (I.red a) (I.redY t a) ((C.glue K).change_loc π t a) x
    have := k0 t a ha x' v hv
    rw [e, e'] at this
    refine this.trans (Eq.trans ?_ (h0 a ha x () trivial).symm)
    exact (V.localInvariantCoordinateMatrix_homLoc (I.closed V) (repsOf a t) (splitsQ a) x.1 x.2 v).trans
      (show x.1 0 = mvec V.InvariantCoordinateMatrix x.1 () by simp [mvec, Small.InvariantCoordinateMatrix, Pi.single_apply])
  · obtain ⟨x, rfl⟩ := (I.H.cX (a := a) V S ha).t1_surj I.base (I.red a) z
    obtain ⟨x', e, e'⟩ := (I.H.overLoc (a := a) V S ha t).t1 I.base (I.red a) (I.redY t a) ((C.glue K).change_loc π t a) x
    have := k1 t a ha x' ω hω
    rw [e, e'] at this
    refine this.trans (Eq.trans ?_ (h1 a ha x ω.2 hω.2.2).symm)
    exact (V.localCocycleCoordinateMatrix_homLoc (I.closed V) (repsOf a t) (splitsQ a) (x := x.1) x.2 hω.1 hω.2).trans
      (show (V.residualModelX (splitsQ a)).T.P.ev x.1 (Lines.inK _ (ω.2 : 𝔾 p)) 0 = mvec (V.CocycleCoordinateMatrix (splitsQ a)) x.1 ω.2 by
        simp [Small.CocycleCoordinateMatrix, FunctorComplex.mv_rows, dot_apply, Pi.single_apply])

end ArtinSoluble.R.ModelComparison₂.Inputs

namespace ArtinSoluble.R.ModelComparison₂.Inputs
open Function ArtinSoluble.Cech Setting Glue IsLocalRing T2

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} [X.Principal] {C : X.Bundles} {j : Relabel D}
  {K : D.Cover X.toSliceRing 5} {S : Type} [CommRing S] [Algebra (Iwasawa X.Λ D.Γ) S] {𝔫 : Ideal S}
  {A : Coeff (algebraMap X.Λ (Iwasawa X.Λ D.Γ) X.u) K.lift S} {π : A.Hom (.bar _ K.lift S)}
  (I : Inputs C j 𝔫 π) (V : Small X) (redS : ∀ t a, (((C.glue K).change π (some t)).two.app a).IsRed (uS X S))
include I V redS

theorem injS (t) {a a' : (K.probing X.n).Stage} (h : a ≤ a') (ha : a.L.L.HasBottom X.n a.L.L) (ha' : a'.L.L.HasBottom X.n a'.L.L) :
    Injective ((tor S true (S ⧸ 𝔫)).map (((C.glue K).sys A (some t)).two.res h)) := by
  let := V.mod I.kill
  refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun z hz => ?_)
  obtain ⟨x, rfl⟩ := (I.H.cS V S ha t).t1_surj I.base (redS t a) z
  obtain ⟨x', e, e'⟩ := (I.H.overS V S ha ha' h t).t1 I.base (redS t a) (redS t a')
    (two_nat ((C.glue K).change π (some t)) h 1) x
  obtain ⟨y, hy⟩ := (Cmp.t1_eq_zero _ _ _ _).1 (e.trans hz)
  rw [Subsingleton.elim y 0, mv_zero, e'] at hy
  have hB : mvec (V.residualModelS (splitsQ a) t).T.P.B x.1 = 0 := funext fun i => congrFun x.2 (.inl i)
  refine (Cmp.t1_eq_zero _ _ _ _).2 ⟨0, ((V.residualModelS (splitsQ a) t).T.D0_eq hB).2 fun s => ?_⟩
  have := (V.symbolModelHom (splitsQ a) (splitsQ a') (layer_le h) (stageProbes_mono h) t).ev_φ1 hB s
  rw [show mvec (V.symbolModelHom (splitsQ a) (splitsQ a') (layer_le h) (stageProbes_mono h) t).φ1 x.1 = 0 from hy.symm, LinearMap.map_zero] at this
  exact ((mv_zero _).trans (this.trans (matVec_one _))).symm

theorem truth : Nonempty (Tri.Truth ((D.frame X.n j.lam).stages (K.probing X.n)) 𝔫 ((C.glue K).tri A)) :=
  (I.truthXY V).map fun T => { T with
    S := fun t _ _ h => I.injS V redS t h
    spanS := fun t a ha => V.spans (I.H.cS (a := a) V S ha t).toCmp I.base I.le (redS t a) }

end Inputs
end ArtinSoluble.R.ModelComparison₂
