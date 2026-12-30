import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.Tower
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.SliceExtension
open Function KuriharaNumbers Polynomial

variable {p : ℕ} [Fact p.Prime] {B : Base p} {L L' : LimitField p} [B.Over L.toSubgroup] [B.Over L'.toSubgroup] {Λ Λ' O ι G : Type}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
  [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [PComplete p Λ'] [IsAdicComplete (IsLocalRing.maximalIdeal Λ') Λ']
  [CommRing O] [Fintype ι] [DecidableEq ι] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (f : Λ →+* Λ') [IsLocalHom f] {θ : Sys B L Λ} {x : BoundaryTwist B L Λ' O}

theorem spec_algebraMap_iwasawa (E : Edge p G) (a : Iwasawa Λ G) : E.spec f (algebraMap _ _ a) = algebraMap _ _ (Iwasawa.mapCoeff G f a) := by
  simpa only [pow_zero, mul_one] using Edge.spec_term (E := E) f a 0

theorem spec_inj (E : Edge p G) (inj : Injective f) : Injective (E.spec f) := by
  rw [RingHom.injective_iff_ker_eq_bot] at inj ⊢
  rw [Edge.ker_spec, inj, Ideal.map_bot]

def sys (θ : Sys B L Λ) : Sys B L Λ' := ⟨fun T => Edge.spec _ f (θ.meas T), fun w => (θ.H w).map f⟩
abbrev tw (x : BoundaryTwist B L Λ' O) : BoundaryTwist B L Λ O := ⟨x.T, x.f.comp (Edge.spec _ f)⟩

theorem iw_tw_eq_iw_mapCoeff (a) : (tw f x).iwasawaTwist a = x.iwasawaTwist (Iwasawa.mapCoeff _ f a) := congrArg x.f (spec_algebraMap_iwasawa f _ a)
theorem character_eq_of_sliceExtension (g) : (tw f x).ch g = x.ch g := (iw_tw_eq_iw_mapCoeff f _).trans (congrArg x.iwasawaTwist (by simp))
theorem coef_tw : (tw f x).coef = x.coef.comp f := RingHom.ext fun a => by
  simp only [BoundaryTwist.coef, RingHom.comp_apply]; rw [iw_tw_eq_iw_mapCoeff, Iwasawa.mapCoeff_algebraMap]

theorem lower_spec {S T : KuriharaLevel L} (h : S ≤ T) (a : Rg B Λ T) : lower h (Edge.spec _ f a) = Edge.spec _ f (lower h a) := (Edge.spec_map f _ a).symm
theorem norm_spec {T : KuriharaLevel L} (h : L' ≤ L) (a : Rg B Λ (T.res h)) : KuriharaNumbers.norm T h (Edge.spec _ f a) = Edge.spec _ f (KuriharaNumbers.norm T h a) := (Edge.spec_map f _ a).symm

theorem mul_tw {η : 𝔾 p → O} (h : x.T.IsFin η) : (tw f x).mul η = tw f (x.mul η) := by
  obtain ⟨c, k, m, e⟩ := BoundaryTwist.isMul h
  refine BoundaryTwist.IsMul.eq_mk (x := tw f x) ⟨fun g l => ((character_eq_of_sliceExtension f (x := x.mul η) g).trans (c g l)).trans (by rw [character_eq_of_sliceExtension]), k, m, fun a => ?_⟩
  have s := Edge.spec_map f m a
  exact ((congrArg (x.mul η).f s).trans (e _)).trans (congrArg x.f s.symm)

theorem euler_sys (S w φ) : (sys f θ).base.euler S w φ = Iwasawa.mapCoeff _ f (θ.base.euler S w φ) := by
  simp only [System.euler, Sys.base, sys, aeval_def, hom_eval₂, eval₂_map]
  congr 1
  exacts [RingHom.ext (by simp), by simp]

theorem normRel {S} (h : θ.NormRel S) : (sys f θ).NormRel S where
  level := h.level
  H_smul w n g m := congrArg (Polynomial.map f) (h.H_smul w n g m)
  lower_eq T T' le s w n e φ fr := (lower_spec f le _).trans (by rw [h.lower_eq T T' le s w n e φ fr, map_mul, spec_algebraMap_iwasawa, euler_sys]; rfl)

theorem eul_sys (inj : Injective f) (Z) : θ.eul (tw f x) Z = (sys f θ).eul x Z := (iw_tw_eq_iw_mapCoeff f _).trans <| congrArg x.iwasawaTwist <| by
  have i : Injective (Iwasawa.mapCoeff (Cl L.toSubgroup x.T.S) f) := fun a b e =>
    (Fam.edge B L x.T.S).algebraMap_injective (spec_inj f _ inj (by rw [spec_algebraMap_iwasawa, spec_algebraMap_iwasawa, e]))
  simp only [System.eul, euler_sys]
  exact ((Iwasawa.mapCoeff _ f).toMonoidHom.map_finprod_of_injective i _).trans (finprod_congr fun _ => MonoidHom.map_finprod_Prop _ _)

theorem lead_sys (inj : Injective f) {Q : ι → Marked p} (t : θ.Thru (tw f x) Q) : (sys f θ).lead x Q = θ.lead (tw f x) Q := by
  have t' : (sys f θ).Thru x Q := ⟨t.odd, t.complex, normRel f t.norm, fun w n => by simp [sys, t.const w n], t.new,
    fun i => by simp [sys, t.root i], fun i => (character_eq_of_sliceExtension f _).symm.trans (t.one i)⟩
  refine t'.toLead.eq fun T h _ => ?_
  have le : x.T ≤ ⟨T.S, T.level⟩ := Lead.le_plus.trans h
  obtain ⟨c, e, v⟩ := t.expands le fun i => h (Lead.mem_plus i)
  have un {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (E : Edge p G) (g) : E.spec f (E.univ Λ g) = (E.univ Λ' g).1 := by simp [Edge.spec, Edge.univ]
  have e := (congrArg (Edge.spec _ f) e).trans (Expansion.map_form ..)
  simp only [comp_def, RingHom.map_sub, RingHom.map_one, un] at e
  refine ⟨_, e, fun J => ((congrArg x.f (lower_spec f le (c J))).trans (v J)).trans ?_⟩
  rw [eul_sys f inj, Sys.eul_toLead]; rfl

end LagrangianBundles.SliceExtension

namespace SliceTheory
open Function KuriharaNumbers LagrangianBundles.SliceExtension

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X X' : R.Slice D.toR} {M : Meas X} (E : X.Ext X')

include E in
theorem level_ext (L) : X'.level L = X.level L := by unfold R.Slice.level; rw [E.n]

def Meas.map (M : Meas X) (E : X.Ext X') : Meas X' := ⟨fun t b L T => Edge.spec _ E.f (M.Θ t b L T), fun L w => (M.H L w).map E.f⟩

theorem Meas.map_sys (t b L) : (M.map E).sys t b L = LagrangianBundles.SliceExtension.sys E.f (M.sys t b L) := by
  refine congrArg (KuriharaNumbers.Sys.mk _) (funext fun w => ?_)
  have z (a) : E.f (algebraMap ℤ_[p] _ a) = algebraMap ℤ_[p] _ a := (IsHausdorff.eq_iff_smodEq (I := IsLocalRing.maximalIdeal X'.Λ)).2 fun n => by
    obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n a)
    rw [SModEq.sub_mem, eq_add_of_sub_eq e]
    simpa [← mul_sub] using Ideal.mul_mem_right (E.f (algebraMap ℤ_[p] _ c) - algebraMap ℤ_[p] _ c) _ (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p X'.Λ) n)
  cases b <;> simp [Meas.sys, Meas.map, R.Setting.eulerPoly, Polynomial.map_comp, z, R.Setting.branch]

variable (hM : M.Layers) (inj : Injective E.f)
include hM inj

theorem Meas.Layers.map : (M.map E).Layers := by
  have ax {P : Polynomial X.Λ} {φ} (h : P.map (Ideal.Quotient.mk X.𝔓) = (X.V φ).charpolyRev) : (P.map E.f).map (Ideal.Quotient.mk X'.𝔓) = (X'.V φ).charpolyRev := by
    rw [Polynomial.map_map, E.comm, ← Polynomial.map_map, h, show X'.V φ = (X.V φ).map E.bar by rw [E.V]; rfl]
    refine ((Polynomial.mapRingHom E.bar).map_det _).trans (congrArg Matrix.det (Matrix.ext fun i j => ?_))
    by_cases e : i = j <;> simp [e]
  refine ⟨⟨funext fun w => by rw [E.H, ← hM.H_K]; rfl, fun w n => by simp [E.H, hM.H_coeff_zero w n],
    fun w n => E.H w ▸ Polynomial.natDegree_map_le.trans (hM.H_natDegree w n), fun w n g m => by rw [E.H, E.H, hM.H_smul w n g m],
    fun w n => by simp [E.H, Polynomial.reflect_map, hM.H_c w n], fun w n φ f => E.H w ▸ ax (hM.H_axis w n φ f), ?roots, ?norm, ?conj, ?artin, ?ω, ?fe⟩,
    ?clean, fun s w n => ?const, fun s w n k => by rw [E.H, ← hM.LayerPolynomial_split s w n k]; rfl, fun s w n φ f => ax (hM.HL_axis s w ?lv φ f), ?cg, ?cω⟩
  case lv => simpa only [level_ext E] using n
  case const => simp [Meas.map, hM.LayerPolynomial_coeff_zero s w (by simpa only [level_ext E] using n)]
  case roots =>
    intro L w n B _ j α i e
    exact (Polynomial.map_map ..).trans (hM.roots L w n B (j.comp E.f) α (i.comp inj) (by rwa [E.H, Polynomial.map_map] at e))
  case norm => intro t b L h; rw [Meas.map_sys]; exact LagrangianBundles.SliceExtension.normRel _ (hM.normRel t b L h)
  case clean => intro t L s c; rw [Meas.map_sys]; exact LagrangianBundles.SliceExtension.normRel _ (hM.clean t s (E.n ▸ c))
  case conj =>
    intro t L g m hg T hT l r
    have := (hM.conj t L g m hg T hT l r).map (Edge.spec _ E.f)
    rw [Edge.spec_map] at this; exact this
  case fe =>
    intro t L hL T hT d
    have := (hM.fe t L hL T hT d).map (Edge.spec _ E.f)
    rw [Edge.spec_map] at this; exact this
  case ω =>
    intro t T r
    have := (hM.artinω t T r).map (Edge.spec _ E.f)
    rw [RingHom.map_mul, ← norm_spec] at this; exact this
  case artin =>
    intro t L L' O _ _ x σ _ η d i l r u
    have := hM.artin t L L' O (tw E.f x) σ η d (by rw [coef_tw]; exact i.comp inj) l r u
    have fin (s) : x.T.IsFin (η s) := by
      obtain ⟨k, hk⟩ := d.degree
      let ν : L.U.toSubgroup →* O := ⟨⟨(η s ·), d.triv s 1 (one_mem _)⟩, fun a b => d.mul s a a.2 b b.2⟩
      refine KuriharaLevel.isFin_of (k := k) (d.mul s) (fun g m => ?_) L'.U (fun g _ => d.triv s g) fun w n g a b => d.triv s g (u w n ⟨a, L.le_K b⟩)
      obtain ⟨c, e⟩ : ν.ker.index ∣ L'.U.toSubgroup.relIndex L.U := Subgroup.index_dvd_of_le fun g => d.triv s g
      rw [← hk, d.card, e, pow_mul, show η s g ^ _ = 1 from (ν.map_pow _ _).symm.trans (ν.ker.pow_index_mem ⟨g, m⟩), one_pow]
    rw [Finset.prod_congr rfl fun s _ => congrArg (M.sys t false L).val (mul_tw E.f (fin s))] at this
    exact this.trans (.of_eq (congrArg x.f (norm_spec E.f d.le _).symm))
  case cg =>
    intro B L h T r u
    obtain ⟨b, v, e, k⟩ := hM.congr B L h T r u
    refine ⟨fun t => Edge.spec _ E.f (b t), v.map E.f, by rw [← RingHom.map_mul, e, Edge.spec_algebraMap]; rfl, fun t => ?_⟩
    have := map_dvd (Edge.spec _ E.f) (k t)
    rw [map_natCast, RingHom.map_sub, RingHom.map_mul, RingHom.map_pow, ← norm_spec] at this; exact this
  case cω =>
    intro T r
    obtain ⟨b, v, e, k⟩ := hM.congrω T r
    refine ⟨fun t => Edge.spec _ E.f (b t), v.map E.f, by rw [← RingHom.map_mul, e, Edge.spec_algebraMap]; rfl, fun t => ?_⟩
    have := congrArg (Edge.spec _ E.f) (k t)
    rw [RingHom.map_mul, map_prod, ← norm_spec] at this; exact this

variable {S : LagrangianBundles.Lev D} {L : D.Layer} {Q : Finset D.Probe} {K : Type} [Field K] (j : S.edge.𝔸 X'.Λ →+* K)

omit hM inj in
theorem tw_anti {U : LimitField p} [D.B.Over U.toSubgroup] (hU : U ≤ D.K) (T : KuriharaLevel U) (h : S.S ⊆ T.S) :
    tw E.f ((antiTw X' hU T h).map j) = (antiTw X hU T h).map (j.comp (S.edge.spec E.f)) :=
  congrArg (BoundaryTwist.mk T) (RingHom.ext fun a => congrArg j (Edge.spec_map E.f (isHom_anti hU h) a).symm)

theorem Meas.Layers.map_layerLeadingForm (s : L.Safe) (k : L.Splits Q) (t J) : j ((M.map E).layerLeadingForm S L Q t J) = j.comp (S.edge.spec E.f) (M.layerLeadingForm S L Q t J) := by
  have th := hM.layerSystem_through_anticyclotomicTwist (S := S) s k t subset_rfl (allGood_layerLevel X L S)
  have lv (T) (h : S.S ⊆ T.S) (e : T = layerLevel X L S) : antiTw X' L.le_K T h = antiTw X' L.le_K (layerLevel X L S) Set.subset_union_left := by subst e; rfl
  rw [layerLeadingForm, layerLeadingForm, dif_pos s, dif_pos s, ← th.lead_map, ← ((hM.map E inj).layerSystem_through_anticyclotomicTwist (S := S) s k t subset_rfl (allGood_layerLevel X' L S)).lead_map,
    lv (layerLevel X' L S) _ (by simp only [layerLevel, level_ext E]), show (M.map E).layerSystem t s = LagrangianBundles.SliceExtension.sys E.f (M.layerSystem t s) from map_sys E t false (.of (lay s)), lead_sys E.f inj] <;> rw [tw_anti]
  exact th.map _

theorem Meas.Layers.map_blkForm (k : L.Splits Q) (η : L.Gal →* K) (t J) :
    ∑ g, j ((hM.map E inj).blkForm S L Q t J g) * η g = ∑ g, j.comp (S.edge.spec E.f) (hM.blkForm S L Q t J g) * η g := by
  obtain ⟨b, ν, hν, e⟩ := exists_branch η
  have r := (blkLv_spec L S).2
  have m := (mul_tw E.f (x := (antiTw X' le_rfl _ (blkLv_spec L S).1).map j) (hν.isFin r.2.1)).symm.trans (congrArg (BoundaryTwist.mul · _) (tw_anti E j _ _ _))
  simp only [e]
  rw [blkForm_eq _ k _ hν, blkForm_eq _ k _ hν, blkAt, blkAt, show (M.map E).baseFieldSystem t b = LagrangianBundles.SliceExtension.sys E.f (M.baseFieldSystem t b) from map_sys E t b .K, lead_sys E.f inj] <;> rw [m]
  exact hM.baseFieldSystem_through_mul_ofGal k (x := (antiTw X le_rfl _ (blkLv_spec L S).1).map (j.comp (S.edge.spec E.f))) r
    (fun q => (congrArg (j.comp (S.edge.spec E.f)) (antiTw_ch_probe_eq_one (blkLv_spec L S).1 q)).trans (RingHom.map_one _)) t b hν

theorem Meas.Layers.map_solved {N 𝓒} (h : hM.tower.Solved S (j.comp (S.edge.spec E.f)) N 𝓒) : (hM.map E inj).tower.Solved S j N 𝓒 := by
  obtain ⟨lam, w, n, h⟩ := h
  refine ⟨lam, w, n, fun L Q m s k => (h L Q m s k).imp (fun h => ?_) fun r n => ⟨fun m => ?_, fun Y f m => ?_⟩⟩
  · have cg {F F' : LagrangianBundles.Forms D.toR K} (h : LagrangianBundles.Solves L Q F lam w) (l : ∀ t J, F'.lay L Q t J = F.lay L Q t J)
        (b : ∀ (η : L.Gal →* K) t J, ∑ g, F'.blk L Q t J g * η g = ∑ g, F.blk L Q t J g * η g) : LagrangianBundles.Solves L Q F' lam w :=
      ⟨funext₂ l ▸ h.toIsPair, h.iso, h.inv, h.pull, h.drop, fun a t η => by
        have b (n : ℕ) := b (η ^ n)
        simp only [MonoidHom.pow_apply] at b
        simpa only [LagrangianBundles.HasBlock, RingHom.id_apply, b] using h.block a t η⟩
    exact cg h (hM.map_layerLeadingForm E inj j s k) (hM.map_blkForm E inj j k)
  · obtain ⟨a, e⟩ := (r n).both m
    exact ⟨S.edge.spec E.f a, e⟩
  · obtain ⟨a, e⟩ := (r n).tensor Y f m
    exact ⟨_, (congrArg j (spec_algebraMap_iwasawa E.f S.edge a).symm).trans e⟩

end ArtinSoluble.L.SliceTheory
