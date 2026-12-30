import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.Roots
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.InfiniteOrder
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Statement
import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPoints
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Universal
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Basic
noncomputable section
namespace ArtinAllFields.BaseChange₃.JBaseChange
open ArtinSoluble Iwasawa Fld IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {n N : ℕ} {O R : Type} [CommRing O] [IsCoef p O]
  [CommRing R] [IsLocalRing R] {Th : Theory E O} {ψ : F.G → ZMod p}

omit [IsLocalRing R] in
theorem isUniv_of_along {B : Type} [CommRing B] [IsLocalRing B] {𝔰 : Ideal (S.𝔸 O N)} {u : Pt O (S.Tor N) B}
    (h : S.IsSeedPt 𝔰) (k : Sheet.IsAlong p (S.eis O N) 𝔰 u) : AdicCompletionLimits.IsUniv u := by
  refine ⟨by rw [Pt.centre, k.comap]; exact h, ⟨k.complete, fun a ha => not_not.1 fun hu => ha hu⟩, k.noetherian, k.flat, fun b m => ?_, fun {R} _ {y} hy => ?_⟩
  · obtain ⟨c, hc, a, e⟩ := k.dense b m
    exact ⟨c, fun hu => hc (by rw [← k.comap]; exact hu), a, e⟩
  · obtain ⟨g, e, -⟩ := k.lift R y hy.complete fun a ha => hy.isUnit a fun hu => ha (by rw [← k.comap]; exact hu)
    exact ⟨g, e⟩

theorem quot_on (P : Th.ComplexesTheorems) (hT : T.Large) {B : Type} [CommRing B] [IsLocalRing B] {u : Pt O (T.Tor (n + 1)) B} (hu : T.IsChart u) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsLocalRing C) (q : B →+* C), Function.Surjective q ∧ RingHom.ker q = Th.sheet u ∧
      Th.IsPointOfSheet (u.map q) ∧ (u.map q).centre = u.centre := by
  have := hu.noetherian
  obtain ⟨C, _, _, _, q, _, su, e⟩ := AdicCompletionLimits.exists_quot (le_maximalIdeal (P.sheet_ne_top hT hu.near))
  exact ⟨C, _, ‹_›, q, su, e, (P.on_map_iff hT hu.near (hu.near.map_finite (.of_surjective _ su))).2 e.ge, u.centre_map q⟩

theorem hecke_split (P : Th.ComplexesTheorems) (C : Th.Congruence) (h : F.IsStep F' ψ) (hψ : ψ ∈ T.homs (ZMod p)) (hT : T.Large)
    (hT' : (T.above h.le).Large) (hsh : ∀ v ∈ T, Van ψ v ∨ v ∈ pPlaces p ∨ v.IsDeep F.G) {x : Pt O (T.Tor (n + 1)) R} (hx : Th.IsPointOfSheet x)
    (ht : T.IsTransverse (T.ratios x.centre) ψ) (hs : (T.above h.le).IsSeedPt (bc x h.le).centre)
    {𝔱 : Ideal (T.𝔸 O (n + 1))} (le : 𝔱 ≤ x.centre) (h𝔱 : T.IsSeedPt 𝔱) (ht' : T.IsTransverse (T.ratios 𝔱) ψ)
    (hs' : (T.above h.le).IsSeedPt (baseChangeSeed h.le 𝔱)) {w : Place p} (hw : w ∉ T) (hv : Van ψ w)
    (hc : ∀ i j, i < j → ¬ T.Collides (T.ratios 𝔱 i j) w) : Th.hecke (bc x h.le) (F'.prime w) = Th.hecke x (F.prime w) := by
  have hw' : w ∉ T.above h.le := hw
  obtain ⟨B, _, _, u, g₀, rfl, hce, cu, ku⟩ := hx.near.exists_along
  obtain ⟨B₁, _, _, q, suq, kq, onq, cq⟩ := quot_on P hT cu
  obtain ⟨g₁, rfl⟩ := AdicCompletionLimits.exists_factor suq (kq.le.trans ((P.on_map_iff hT cu.near hx.near).1 hx))
  have onbq : Th.IsPointOfSheet (bc (u.map q) h.le) := on_baseChange P C h hψ hT hT' hsh onq (by rw [cq, ← hce]; exact ht)
    (by rw [Pt.centre_pull, cq, ← hce, ← Pt.centre_pull]; exact hs)
  have onbx : Th.IsPointOfSheet (bc ((u.map q).map g₁) h.le) := on_baseChange P C h hψ hT hT' hsh hx ht hs
  have key : Th.hecke (bc (u.map q) h.le) (F'.prime w) = Th.hecke (u.map q) (F.prime w) := by
    obtain ⟨B', _, _, v, cv, kv⟩ := h𝔱.exists_along
    have := cu.noetherian
    have := cv.noetherian
    have hvc : v.centre = 𝔱 := kv.comap
    obtain ⟨g, rfl⟩ := (isUniv_of_along hx.near.seed ku).lift (x := v) (AdicCompletionLimits.over_of_near cv.near (by rw [hvc, ← hce]; exact le))
    have fl : g.Flat := (isUniv_of_along hx.near.seed ku).flat cv.near cv.flat
    obtain ⟨B₁', _, _, q', suq', kq', onq', cq'⟩ := quot_on P hT cv
    have r1 := P.comap_sheet hT cu fl cv.near
    obtain ⟨g', eg⟩ := AdicCompletionLimits.exists_factor suq (g := q'.comp g) (by rw [kq, ← RingHom.comap_ker, kq', r1])
    have inj : Function.Injective g' := (injective_iff_map_eq_zero g').2 fun a ha => by
      obtain ⟨b, rfl⟩ := suq a
      have : b ∈ Ideal.comap g (RingHom.ker q') := RingHom.mem_ker.2 ((DFunLike.congr_fun eg b).trans ha)
      rw [kq', r1, ← kq] at this
      exact this
    have e : (u.map q).map g' = (u.map g).map q' := by
      change g'.comp (q.comp u) = q'.comp (g.comp u)
      rw [← RingHom.comp_assoc, ← eg, RingHom.comp_assoc]
    have ct : ((u.map g).map q').centre = 𝔱 := cq'.trans hvc
    have onv : Th.IsPointOfSheet (bc ((u.map g).map q') h.le) := on_baseChange P C h hψ hT hT' hsh onq' (by rw [ct]; exact ht')
      (by rw [Pt.centre_pull, ct]; exact hs')
    obtain ⟨φ, hφ⟩ := Place.exists_isFrob F.K w
    obtain ⟨α, -, e1, e2⟩ := hecke_baseChange_eq_prod_roots P C h hψ hT hT' hsh onq' (by rw [ct]; exact ht') (by rw [Pt.centre_pull, ct]; exact hs')
      hw (.inr hv) (by rw [ct]; exact hc) (φ := ⟨φ, hφ.mem⟩) hφ
    simp only [hv ⟨φ, hφ.mem⟩ hφ.mem_D, if_pos, pow_one] at e2
    refine Polynomial.map_injective g' inj ?_
    rw [← (P.atLevel hT n).hecke_map (u.map q) g' onq.near (e ▸ onq') w hw,
      ← (P.atLevel hT' n).hecke_map (bc (u.map q) h.le) g' onbq.near (show Th.IsPointOfSheet (bc ((u.map q).map g') h.le) from e ▸ onv) w hw']
    show Th.hecke (bc ((u.map q).map g') h.le) _ = _
    rw [e]
    exact e2.trans e1.symm
  have e1 := (P.atLevel hT n).hecke_map (u.map q) g₁ onq.near hx w hw
  have e2 := (P.atLevel hT' n).hecke_map (bc (u.map q) h.le) g₁ onbq.near onbx w hw'
  exact e2.trans ((congrArg (Polynomial.map g₁) key).trans e1.symm)

theorem seed_above_up (h : F.IsStep F' ψ) (hS : S.HasSplitArtinAndInjectiveUnits) (hT : T.HasSplitArtinAndInjectiveUnits) (hT' : (T.above h.le).HasSplitArtinAndInjectiveUnits)
    (le : S ≤ T) {𝔰 : Ideal (S.𝔸 O N)} (h𝔱 : T.IsSeedPt (upSeed le 𝔰))
    (seed : (T.above h.le).IsSeed fun i j => ((S.ratios 𝔰 i j).comap (down le)).comap (norm T h.le)) :
    (T.above h.le).IsSeedPt (baseChangeSeed h.le (upSeed le 𝔰)) := by
  obtain ⟨he, hr, -⟩ := ratios_baseChangeSeed h.le hT hT' h𝔱.eis_le
  refine ⟨have := h𝔱.prime; inferInstance, he, ?_⟩
  rw [hr, (ratios_upSeed hS hT le).1]
  exact seed

theorem baseChange (P : Th.ComplexesTheorems) (C : Th.Congruence) : Th.BaseChange := by
  intro F F' S S' ψ hst n R _ _ x hx ht x' hx' hs
  obtain ⟨h, e, hψ, deep, hS, hS'⟩ := hst
  obtain ⟨set', il⟩ := S'
  change S.set = set' at e
  subst e
  change (S.above h.le).Large at hS'
  change x' = bc x h.le at hx'
  change (S.above h.le).IsSeedPt x'.centre at hs
  subst hx'
  have hsh : ∀ v ∈ S, Van ψ v ∨ v ∈ pPlaces p ∨ v.IsDeep F.G := fun v hv => .inr (deep v hv)
  have onb : Th.IsPointOfSheet (bc x h.le) := on_baseChange P C h hψ hS hS' hsh hx ht hs
  refine ⟨onb, fun w hw hsplit => ?_⟩
  have hv : Van ψ w := fun g hg => (h.ker g).1 (hsplit ⟨hg, g.2⟩)
  have h𝔰 := hx.near.seed
  have hU := P.hypU hS
  have hpl : ∀ i j, i < j → IsPlain S (S.ratios x.centre i j) := fun i j lt => (ratios_free hS.toFull h𝔰 lt.ne).1
  let 𝒬 : Set (Place p) := {v | v.IsDeep F.G ∧ v ≠ w ∧ ∀ i j, i < j → ¬ S.Collides (S.ratios x.centre i j) v}
  have h𝒬 : 𝒬 ∈ fresh F := (fresh_deep.mono fun _ a => a.1).and (((fresh_avoid (X := {w}) ((Set.finite_singleton w).image _)).mono fun v a => show v ≠ w from fun e => a 1 (by rw [one_smul]; exact e)).and
    (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => Filter.eventually_imp_distrib_left.2 fun lt => (hpl i j lt).fresh))
  obtain ⟨T₀, le0, new0, hw0, gw, gwD, gw0⟩ := eventually_exists_not_isOfFinOrder hw 𝒬 h𝒬
  have deep0 : S.DeepLE T₀ := ⟨le0, fun v hv hvS => (new0 v hv hvS).1⟩
  have hT₀ := full_mono hS.toFull deep0
  obtain ⟨s0, -⟩ := isSeedPt_up hU (hypU_of_full hT₀) le0 h𝔰 fun i j lt v hv hvS => (new0 v hv hvS).2.2 i j lt
  obtain ⟨T₁, le1, new1, hT₁, s1, tr1⟩ := exists_level_isSeedPt_isTransverse hT₀ h (S.homs_mono le0 hψ) s0 𝒬 h𝒬
  have le01 : S ≤ T₁ := le0.trans le1
  rw [upSeed_upSeed (hypU_of_full hT₀) le0 le1] at s1 tr1
  obtain ⟨𝔱, t1, hmin⟩ := exists_general s1
  have h𝔱 : T₁.IsSeedPt 𝔱 := hmin.prop
  have hw1 : w ∉ T₁ := fun m => (new1 w m hw0).2.1 rfl
  have ord : ∃ g : F.G, ↑g ∈ w.D ∧ ¬ IsOfFinOrder (T₁.toCl g) := ⟨gw, gwD, fun f => gw0 (by
    have f' := MonoidHom.isOfFinOrder (Cl.map le_rfl le1 : T₁.LevelClassGroup →ₜ* T₀.LevelClassGroup).toMonoidHom f
    convert f' using 1
    exact (cl_coe gw).symm.trans ((Cl.map_cl le_rfl le1 gw.2).symm.trans (congrArg _ (cl_coe gw))))⟩
  have hc1 : ∀ i j, i < j → ¬ T₁.Collides (T₁.ratios 𝔱 i j) w := fun i j lt =>
    general_spares (P.hypU hT₁) hmin ord (ratios_mem_quots lt.ne)
  have hpl1 : ∀ i j, i < j → IsPlain T₁ (T₁.ratios 𝔱 i j) := fun i j lt => (ratios_free hT₁.toFull h𝔱 lt.ne).1
  have : ∀ i j, (T₁.ratios 𝔱 i j).IsPrime := fun i j => by
    have := h𝔱.prime
    exact inferInstance
  have hp : ∀ i j, (p : T₁.Λ) ∈ T₁.ratios 𝔱 i j := fun i j => by
    rw [Ideal.mem_comap, map_natCast]
    exact h𝔱.eis_le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have : ∀ i j, (S.ratios x.centre i j).IsPrime := fun i j => by
    have := h𝔰.prime
    exact inferInstance
  have hpS : ∀ i j, (p : S.Λ) ∈ S.ratios x.centre i j := fun i j => by
    rw [Ideal.mem_comap, map_natCast]
    exact h𝔰.eis_le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  let 𝒬' : Set (Place p) := {v | v ∈ 𝒬 ∧ ∀ i j, i < j → ¬ T₁.Collides (T₁.ratios 𝔱 i j) v}
  have h𝒬' : 𝒬' ∈ fresh F := Filter.Eventually.and h𝒬
    (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => Filter.eventually_imp_distrib_left.2 fun lt => (hpl1 i j lt).fresh)
  obtain ⟨T, le2, new2, hT, hT', -, -, seedA⟩ := exists_level_isSeed_above hT₁.toFull h (S.homs_mono le01 hψ) hp h𝔱.seed
    (tr1 𝔱 t1 hmin) 𝒬' h𝒬'
  have le : S ≤ T := le01.trans le2
  have new : ∀ v ∈ T, v ∉ S → v ∈ 𝒬 := fun v hv hvS => by
    by_cases a : v ∈ T₁
    · by_cases b : v ∈ T₀
      · exact new0 v b hvS
      · exact new1 v a b
    · exact (new2 v hv a).1
  obtain ⟨s, trs⟩ := isSeedPt_up hU (P.hypU hT) le h𝔰 fun i j lt v hv hvS => (new v hv hvS).2.2 i j lt
  obtain ⟨t, trt⟩ := isSeedPt_up (P.hypU hT₁) (P.hypU hT) le2 h𝔱 fun i j lt v hv hvS => (new2 v hv hvS).2 i j lt
  obtain ⟨x₂, hx₂, hu, hpull, hcentre, hlow⟩ := exists_raise P hS hT le hx s
  have seedS : (T.above h.le).IsSeedPt (baseChangeSeed h.le (upSeed le x.centre)) := by
    refine seed_above_up h hU (P.hypU hT) (P.hypU hT') le s ?_
    have e0 : (S.above h.le).IsSeed fun i j => (S.ratios x.centre i j).comap (norm S h.le) := by
      have := hs.seed
      change (S.above h.le).IsSeed ((S.above h.le).ratios (baseChangeSeed h.le x.centre)) at this
      rwa [(ratios_baseChangeSeed h.le hU (P.hypU hS') h𝔰.eis_le).2.1] at this
    have e := isSeed_up e0 (T := T.above h.le) le fun i j lt v hv hvS c =>
      (new v hv hvS).2.2 i j lt ((collides_norm (hpS i j) h.le).1 c)
    convert e using 1
    funext i j
    exact (Ideal.comap_comap (norm T h.le) (down le)).trans ((congrArg (Ideal.comap · _) (norm_down le h.le).symm).trans
      (Ideal.comap_comap (down (S := S.above h.le) (T := T.above h.le) le) (norm S h.le)).symm)
  have hsT : (T.above h.le).IsSeedPt (bc x₂ h.le).centre := by rw [Pt.centre_pull, hcentre]; exact seedS
  have ht₂ : T.IsTransverse (T.ratios x₂.centre) ψ := hcentre ▸ trs ψ hψ ht
  have hshT : ∀ v ∈ T, Van ψ v ∨ v ∈ pPlaces p ∨ v.IsDeep F.G := fun v hv => by
    by_cases a : v ∈ S
    · exact hsh v a
    · exact .inr (.inr (new v hv a).1)
  have hwT : w ∉ T := fun m => (new w m hw).2.1 rfl
  have ψT := S.homs_mono le hψ
  have main : Th.hecke (bc x₂ h.le) (F'.prime w) = Th.hecke x₂ (F.prime w) :=
    hecke_split P C h ψT hT hT' hshT hx₂ ht₂ hsT (𝔱 := upSeed le2 𝔱)
      (by rw [hcentre, ← upSeed_upSeed (P.hypU hT₁) le01 le2]; exact Ideal.comap_mono t1) t
      (trt ψ (S.homs_mono le01 hψ) (tr1 𝔱 t1 hmin))
      (seed_above_up h (P.hypU hT₁) (P.hypU hT) (P.hypU hT') le2 t seedA)
      hwT hv fun i j lt c => hc1 i j lt (by rw [(ratios_upSeed (P.hypU hT₁) (P.hypU hT) le2).1] at c; exact (collides_down le2).1 c)
  have hbT : Th.IsPointOfSheet (bc x₂ h.le) := on_baseChange P C h ψT hT hT' hshT hx₂ ht₂ hsT
  have e : (bc x₂ h.le).pull ((S.above h.le).toTor (T.above h.le) _ le_rfl) = bc x h.le := by rw [pull_baseChange h.le le, hpull]
  have low := levels P (S := S.above h.le) (T := T.above h.le) hS' hT' le (bc x₂ h.le) hbT.near (unramified_baseChange h.le hu)
    (bc x h.le) e.symm onb.near
  exact ((low.hecke hbT w hwT).symm.trans main).trans (hlow.hecke hx₂ w hwT)

end ArtinAllFields.BaseChange₃.JBaseChange
