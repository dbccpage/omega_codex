import Gln.ArtinConjecture.AllFields.PatchedComplexes.Continuation.GenericPoint

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ColonsAlongFlatMaps
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.CyclicPatchedModules ArtinAllFields.Fld.Lev

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : EisensteinContinuation₃.Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}

theorem descend_sat {A R : Type} [CommRing A] [CommRing R] [IsNoetherianRing A] [IsNoetherianRing R] [IsLocalRing R] {f : A →+* R} (fl : f.Flat) {bd J 𝔞 : Ideal A}
    {T X : Ideal R} (hX : ∀ r, r ∈ X ↔ ∃ k : ℕ, ∀ β ∈ bd ^ k, f β * r ∈ T) {I : ℕ → Ideal A} (hI : ∀ M, (I M).map f = T ⊔ J.map f ^ M) {m : ℕ} {b : A}
    (h : f b ∈ X ⊔ J.map f ^ m ⊔ 𝔞.map f) : ∃ d, IsUnit (f d) ∧ ∃ y ∈ 𝔞, f (d * b - y) ∈ X ⊔ J.map f ^ m := by
  suffices le : X ⊔ J.map f ^ m ≤ ((X ⊔ J.map f ^ m).comap f).map f by
    obtain ⟨d, hd, k⟩ := descend fl (((sup_le_sup_right le _).trans (Ideal.map_sup f _ 𝔞).ge) h)
    obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.1 k
    exact ⟨d, not_not.1 hd, y, hy, by rwa [← e, add_sub_cancel_right]⟩
  refine sup_le (fun x hx => ?_) (by rw [← Ideal.map_pow]; exact Ideal.map_mono (Ideal.map_le_iff_le_comap.1 le_sup_right))
  obtain ⟨k, hk⟩ := (hX x).1 hx
  obtain ⟨M, hM⟩ := exists_colon_le T (J.map f) ((bd ^ k).map f) m
  have : x ∈ Ideal.map f ((I M).colon ((bd ^ k : Ideal A) : Set A)) := mem_map_colon fl (IsNoetherian.noetherian _) fun β hβ => (hI M).ge (Ideal.mem_sup_left (hk β hβ))
  refine Ideal.map_mono (le_trans (fun c hc => ?_) (Ideal.comap_mono (hM.trans (sup_le le_sup_right ?_)))) this
  · refine Submodule.mem_colon.2 fun r hr => ?_
    rw [smul_eq_mul, ← hI]
    refine Submodule.span_induction (p := fun r _ => f c * r ∈ (I M).map f) ?_ (by simp) (fun u v _ _ a b => by rw [mul_add]; exact add_mem a b)
      (fun a u _ w => by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ w) hr
    rintro _ ⟨β, hβ, rfl⟩
    rw [← map_mul]
    exact Ideal.mem_map_of_mem f (by simpa using Submodule.mem_colon.1 hc β hβ)
  · intro r hr
    refine Ideal.mem_sup_left ((hX r).2 ⟨k, fun β hβ => ?_⟩)
    rw [mul_comm]
    exact Submodule.mem_colon.1 hr _ (Ideal.mem_map_of_mem f hβ)

variable (H : IsReal Pa Th) {a : At Pa σ 𝔤 c} {s : σ.Seed} (sm : a.Smooth s) (𝔞 : Ideal σ.B) (m : ℕ) (b : σ.B)
include H sm

theorem _root_.ArtinAllFields.CyclicPatchedModules.At.descend_here (hb : a.f b ∈ a.X (n + 2) ⊔ a.𝔧 ^ m ⊔ 𝔞.map a.f) : ∃ d ∉ 𝔤.comap σ.π, ∃ y ∈ 𝔞, s.φ (d * b - y) ∈ s.𝔪 ^ m := by
  have goodG := a.good fun _ => true
  obtain ⟨w, hwG, -⟩ := goodG.exists_word H.imports goodG a.sec
  let G := (maximalIdeal a.R).comap a.f
  have cG := cuts_loc H a a.f goodG hwG G rfl
  have leG : GenericPointIdeal σ ≤ G := Ideal.map_le_iff_le_comap.2 (goodG.global.trans_eq (by rw [Pt.pull_id, ← a.base_eq]; rfl))
  have hI : ∀ M, (fam a w G M).map a.f = a.T₀ (fun _ => true) (n + 2) ⊔ (GenericPointIdeal σ).map a.f ^ M := by
    intro M
    have ht : a.T₀ (fun _ => true) (n + 2) = Pa.movedModuleIdeal a.z (fun _ => true) (.id _) a.pt ⊔ ((tors O _).map σ.δ).map a.f := by
      rw [At.T₀, At.T, head_eq, Ideal.map_map]; rfl
    rw [ht]
    refine fam_map H a w a.f G rfl leG (le_refl (maximalIdeal a.R)) cG (fun M L => ?_) M
    obtain ⟨v, hv⟩ := goodG.defines H.imports hwG
    refine (hv _ (Ideal.Quotient.mk _) ⟨L + 1, ?_⟩).2.1
    rw [Ideal.zero_eq_bot]
    refine (Ideal.map_pow _ _ _).symm.trans ?_
    rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]; exact le_sup_right
  rw [← map_Jb_eq a] at hb
  obtain ⟨d, hd, y, hy, k⟩ := descend_sat a.stalk.flat (mem_X a) hI hb
  exact ⟨d, fun q => a.centre.ge q hd, y, hy, by rwa [mem_iff H a s sm, ← map_Jb_eq a]⟩

theorem _root_.ArtinAllFields.CyclicPatchedModules.At.descend_there (hb : s.φ b ∈ s.𝔪 ^ m ⊔ 𝔞.map s.φ) : ∃ d, s.φ d ∉ s.𝔪 ∧ ∃ y ∈ 𝔞, s.φ (d * b - y) ∈ s.𝔪 ^ m := by
  classical
  haveI : FFinite p σ.B := .of_completeNoetherianLocal p σ.B
  haveI := sm.eis_regular
  haveI := (sm.regular (n + 2) (by omega) le_rfl).1
  obtain ⟨R', _, _, f', g, chart, fl', _, gf, su, kg⟩ := EisensteinContinuation₃.isSheet_chart H.partI σ.large σ.stalk.flat σ.stalk.etale s.sheet
  haveI := chart.noetherian
  have goodG := a.good fun _ => true
  haveI hlg : IsLocalHom g := .of_surjective g su
  have cenX : (maximalIdeal s.X).comap s.φ = (maximalIdeal R').comap f' := by
    rw [← gf, ← Ideal.comap_comap, IsLocalRing.maximalIdeal_comap g]
  have goodP : Pa.IsGoodPt a.z (fun _ => true) (.id _) (f'.comp a.y) := by
    refine a.isGoodPt H _ f' (EisensteinContinuation₃.Spot.Seed.good H.partI s) ?_
    have := IsLocalHom.of_surjective s.ρ s.onto
    rw [← cenX, Ideal.comap_comap, show s.ψ.comp σ.π = s.ρ.comp s.φ from RingHom.ext fun b => (s.comm b).symm, ← Ideal.comap_comap, IsLocalRing.maximalIdeal_comap s.ρ]
  obtain ⟨w, hwG, hwP, -⟩ := goodG.exists_word H.imports goodP a.sec
  set G := (maximalIdeal a.R).comap a.f
  set P := (maximalIdeal R').comap f'
  obtain ⟨mp, prim'⟩ := seed_primary H.partI s
  have cP := cuts_loc H a f' goodP hwP P rfl
  have leP : GenericPointIdeal σ ≤ P := Ideal.map_le_iff_le_comap.2 (goodP.global.trans_eq (by rw [Pt.pull_id, ← a.base_eq]; rfl))
  have near : S.Near (σ.δ.map f') := chart.near
  have hI : ∀ M, (fam a w P M).map f' = (Th.T (σ.δ.map f') ⊔ ((tors O _).map σ.δ).map f') ⊔ (GenericPointIdeal σ).map f' ^ M := by
    refine fam_map H a w f' P rfl leP (Ideal.map_le_iff_le_comap.2 near.seed.eis_le) cP fun M L => ?_
    set K := (GenericPointIdeal σ).map f' ^ (M + 1) ⊔ (S.eis O _).map (σ.δ.map f') ^ (L + 1)
    have hK : K ≤ maximalIdeal R' := sup_le ((Ideal.pow_le_self M.succ_ne_zero).trans (Ideal.map_le_iff_le_comap.2 leP))
      ((Ideal.pow_le_self L.succ_ne_zero).trans (Ideal.map_le_iff_le_comap.2 near.seed.eis_le))
    haveI := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hK)
    haveI : IsLocalRing (R' ⧸ K) := .of_surjective' _ Ideal.Quotient.mk_surjective
    haveI hq : IsLocalHom (Ideal.Quotient.mk K) := .of_surjective _ Ideal.Quotient.mk_surjective
    have iP := H.imports.isGoodPt_map (δ := .id _) (y := f'.comp a.y) (e := fun _ => true) (Ideal.Quotient.mk K) σ.large j.1.succ_pos a.word
      (ultra_map (ultra_head a) f')
    rw [← RingHom.comp_assoc] at iP
    have bq : base (((Ideal.Quotient.mk K).comp f').comp a.y) = (σ.δ.map f').map (Ideal.Quotient.mk K) := by rw [← a.base_eq]; rfl
    have nil : S.Nil ((σ.δ.map f').map (Ideal.Quotient.mk K)) := by
      refine ⟨by rw [Pt.centre_map]; exact near.seed, L + 1, ?_⟩
      intro x hx
      refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right ?_)
      rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hx
    rw [(at_seed H.imports (iP.1.2 goodP) ((iP.2 w).2 hwP) (bq ▸ nil)).1, bq]
    refine Eq.trans (H.gives.T_eq σ.large _ nil).symm ?_
    exact (H.partI.atLevel σ.large (n + 1)).T_map _ _ near (ArtinAllFields.AdicCompletionLimits.near_of_nil nil)
  have hX : ∀ r, r ∈ RingHom.ker g ↔ ∃ k : ℕ, ∀ β ∈ bdB σ ^ k, f' β * r ∈ Th.T (σ.δ.map f') ⊔ ((tors O _).map σ.δ).map f' := fun r => by
    rw [kg, mem_sheet_all (H.partI.upTo σ.large) chart, Ideal.map_map]
    refine exists_congr fun k => ⟨fun h β hβ => ?_, fun h x hx => h _ (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hx)⟩
    rw [← Ideal.map_pow] at hβ
    refine Submodule.mem_colon_singleton.1 ((Submodule.span_le (p := Submodule.comap (f'.toSemilinearMap) ((Th.T (σ.δ.map f') ⊔ (tors O _).map (σ.δ.map f')).colon ({r} : Set R')))).2 ?_ hβ)
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.mem_colon_singleton.2 (h x hx)
  have key : ∀ (k : ℕ) r, g r ∈ s.𝔪 ^ k ↔ r ∈ RingHom.ker g ⊔ (GenericPointIdeal σ).map f' ^ k := fun k r => by
    rw [seed_𝔪, ← gf, ← Ideal.map_map, ← Ideal.map_pow (f := g), ← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ su, sup_comm]
  rw [← gf, ← Ideal.map_map] at hb
  obtain ⟨x, hx, _, hz', e⟩ := Submodule.mem_sup.1 hb
  obtain ⟨z, hz, rfl⟩ := (Ideal.mem_map_iff_of_surjective g su).1 hz'
  have := Submodule.add_mem_sup ((key m (f' b - z)).1 (by rwa [map_sub, ← RingHom.comp_apply, ← e, add_sub_cancel_right])) hz
  rw [sub_add_cancel] at this
  obtain ⟨d, hd, y, hy, k⟩ := descend_sat fl' hX hI this
  rw [← gf]
  exact ⟨d, fun q => mp.ne_top (Ideal.eq_top_of_isUnit_mem _ q (hd.map g)), y, hy, (key m _).2 k⟩

end ArtinAllFieldsProofs.ColonsAlongFlatMaps
