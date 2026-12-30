import Gln.ArtinConjecture.AllFields.PatchedComplexes.Continuation.GenericPoint

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ColonsAlongFlatMaps
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.CyclicPatchedModules ArtinAllFields.Fld.Lev

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : EisensteinContinuation₃.Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}

variable (σ) in
abbrev toLoc (P : Ideal σ.B) [P.IsPrime] (M : ℕ) : σ.B →+* Localization.AtPrime P ⧸ (GenericPointIdeal σ ^ (M + 1)).map (algebraMap σ.B (Localization.AtPrime P)) :=
  (Ideal.Quotient.mk _).comp (algebraMap σ.B _)

theorem loc_hom {R : Type} [CommRing R] (f : σ.B →+* R) (P : Ideal σ.B) [P.IsPrime] (hP : ∀ d ∉ P, IsUnit (f d)) (M : ℕ)
    (hJ : (GenericPointIdeal σ ^ (M + 1)).map f = ⊥) : ∃ g : _ →+* R, g.comp (toLoc σ P M) = f := by
  let l : Localization.AtPrime P →+* R := IsLocalization.lift (M := P.primeCompl) (g := f) fun y => hP y.1 y.2
  have hl : l.comp (algebraMap σ.B _) = f := IsLocalization.lift_comp _
  refine ⟨Ideal.Quotient.lift _ l fun x hx => ?_, hl⟩
  have := Ideal.mem_map_of_mem l hx
  rwa [Ideal.map_map, hl, hJ, Ideal.mem_bot] at this

theorem exists_frac (P : Ideal σ.B) [P.IsPrime] (M : ℕ) (r) : ∃ d ∉ P, ∃ b, toLoc σ P M d * r = toLoc σ P M b := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨⟨b, d⟩, e⟩ := IsLocalization.surj P.primeCompl r
  refine ⟨d.1, d.2, b, ?_⟩
  rw [RingHom.comp_apply, RingHom.comp_apply, ← map_mul, ← e, mul_comm]

variable (H : IsReal Pa Th)
include H

set_option maxHeartbeats 1000000 in
theorem continues_hecke (a : At Pa σ 𝔤 c) (s : σ.Seed) (sm : a.Smooth s) {w : ℕ → List (S.LevelClassGroup → S.𝔸 O (n + 2))}
    (hw : Pa.IsMoveWord a.z (fun _ => true) (.id _) a.pt w) (hw' : Pa.IsMoveWord a.z (fun _ => true) (.id _) (s.φ.comp a.y) w)
    {𝔞 : Ideal a.R} {val : _ → a.R}
    (df : OperatorCalculus.Defines a.pt (maximalIdeal a.R) (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) 𝔞 val)
    {v : Place p} (hv : v ∉ S) (i : ℕ) : a.Continues s ((Th.hecke (σ.δ.map s.φ) (F.prime v)).coeff i)
      (val (OperatorCalculus.seq fun _ => (Pa.ch (.id (S.Tor (n + 2)))).hecke _ (F.prime v) i)) := by
  classical
  intro m
  haveI : FFinite p σ.B := .of_completeNoetherianLocal p σ.B
  haveI := sm.eis_regular
  haveI := (sm.regular (n + 2) (by omega) le_rfl).1
  obtain ⟨R', _, _, f', g, chart, fl', _, gf, su, kg⟩ := EisensteinContinuation₃.isSheet_chart H.partI σ.large σ.stalk.flat σ.stalk.etale s.sheet
  haveI := chart.noetherian
  haveI : IsNoetherianRing s.X := isNoetherianRing_of_surjective R' s.X g su
  haveI : FFinite p s.X := .of_surjective g su
  have at1 := H.partI.atLevel σ.large (n + 1)
  have Tbot : Th.T (σ.δ.map s.φ) = ⊥ := by
    have e : (σ.δ.map f').map g = σ.δ.map s.φ := by rw [Pt.map_map, gf]
    rw [← e, at1.T_map _ g chart.near (e ▸ s.sheet.on.near), Ideal.map_eq_bot_iff_le_ker, kg]
    intro r hr
    exact (at1.mem_sheet _ chart.near chart.flat r).2 ⟨0, fun b _ => Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hr)⟩
  have goodG := a.good fun _ => true
  have cenρ : (maximalIdeal s.X).comap s.φ = ((maximalIdeal s.D).comap s.ψ).comap σ.π := by
    have := IsLocalHom.of_surjective s.ρ s.onto
    rw [Ideal.comap_comap, show s.ψ.comp σ.π = s.ρ.comp s.φ from RingHom.ext fun b => (s.comm b).symm, ← Ideal.comap_comap, IsLocalRing.maximalIdeal_comap s.ρ]
  have goodP : Pa.IsGoodPt a.z (fun _ => true) (.id _) (s.φ.comp a.y) := a.isGoodPt H _ s.φ (EisensteinContinuation₃.Spot.Seed.good H.partI s) cenρ
  set G := (maximalIdeal a.R).comap a.f
  set P := (maximalIdeal s.X).comap s.φ
  obtain ⟨mp, prim'⟩ := seed_primary H.partI s
  haveI := mp
  haveI hQp : (s.𝔢.comap σ.π).IsPrime := seed_comap s ▸ Ideal.comap_isPrime _ _
  set Q := s.𝔢.comap σ.π
  obtain ⟨ne, comapG₀⟩ := comap_smooth H a s sm
  have comapG : (a.X (n + 2) ⊔ a.𝔧).comap a.f = Q := comapG₀
  have QG : Q ≤ G := comapG ▸ Ideal.comap_mono (le_maximalIdeal ne)
  have QP : Q ≤ P := by rw [show Q = s.𝔪.comap s.φ from (seed_comap s).symm]; exact Ideal.comap_mono (le_maximalIdeal mp.ne_top)
  have leG : GenericPointIdeal σ ≤ G := Ideal.map_le_iff_le_comap.2 (goodG.global.trans_eq (by rw [Pt.pull_id, ← a.base_eq]; rfl))
  have leP : GenericPointIdeal σ ≤ P := Ideal.map_le_iff_le_comap.2 (goodP.global.trans_eq (by rw [Pt.pull_id, ← a.base_eq]; rfl))
  have cG := cuts_loc H a a.f goodG hw G rfl m
  have cP := cuts_loc H a s.φ goodP hw' P rfl m
  set fs := OperatorCalculus.seq fun _ : ℕ => (Pa.ch (.id (S.Tor (n + 2)))).hecke (S.ends (fun _ => true) (n + 2)) (F.prime v) i
  obtain ⟨rG, hrG⟩ := cG.exists_val fs
  obtain ⟨rP, hrP⟩ := cP.exists_val fs
  obtain ⟨d₁, hd₁, b₁, e₁⟩ := exists_frac G m rG
  obtain ⟨d₂, hd₂, b₂, e₂⟩ := exists_frac P m rP
  obtain ⟨ν, hν⟩ := goodG.defines H.imports hw
  have hG : a.f d₁ * val fs - a.f b₁ ∈ a.X (n + 2) ⊔ a.𝔧 ^ m := by
    refine mem_of_forall_sup (le_refl (maximalIdeal a.R)) fun L => ?_
    set K := (GenericPointIdeal σ).map a.f ^ (m + 1) ⊔ maximalIdeal a.R ^ L with hK
    have nil : IsNilpotent ((maximalIdeal a.R).map (Ideal.Quotient.mk K)) := by
      refine ⟨L, ?_⟩
      rw [Ideal.zero_eq_bot]
      refine (Ideal.map_pow _ _ _).symm.trans ?_
      rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]; exact le_sup_right
    obtain ⟨k, hk⟩ := loc_hom ((Ideal.Quotient.mk K).comp a.f) G (fun d hd => (not_not.1 hd : IsUnit (a.f d)).map (Ideal.Quotient.mk K)) m (by
      rw [← Ideal.map_map, Ideal.map_pow a.f, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]; exact le_sup_left)
    obtain ⟨-, hI, hV⟩ := df _ (Ideal.Quotient.mk K) nil
    have kv := cG.val_map k hrG
    rw [← RingHom.comp_assoc, hk, RingHom.comp_assoc] at kv
    have dmem := (hV fs).iff.1 kv
    rw [(hν _ (Ideal.Quotient.mk K) nil).2.1] at dmem
    have ek := congrArg k e₁
    rw [map_mul, ← RingHom.comp_apply k, ← RingHom.comp_apply k, hk, RingHom.comp_apply, RingHom.comp_apply] at ek
    have mem : Ideal.Quotient.mk K (a.f d₁ * val fs - a.f b₁) ∈ (Pa.movedModuleIdeal a.z (fun _ => true) (.id _) a.pt).map (Ideal.Quotient.mk K) := by
      rw [map_sub, map_mul, ← ek, ← mul_sub]; exact Ideal.mul_mem_left _ _ dmem
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, hK] at mem
    refine SetLike.le_def.1 (sup_le ?_ (sup_le ?_ le_sup_right)) mem
    · refine le_sup_of_le_left (le_sup_of_le_left fun r hr => (mem_X a r).2 ⟨0, fun β _ => Ideal.mul_mem_left _ _ ?_⟩)
      rw [At.T₀, At.T, head_eq]; exact Ideal.mem_sup_left hr
    · rw [← map_Jb_eq a]; exact le_sup_of_le_left (le_sup_of_le_right (Ideal.pow_le_pow_right m.le_succ))
  have hP : s.φ d₂ * (Th.hecke (σ.δ.map s.φ) (F.prime v)).coeff i - s.φ b₂ ∈ s.𝔪 ^ m := by
    have he : (S.eis O _).map (σ.δ.map s.φ) ≤ maximalIdeal s.X := Ideal.map_le_iff_le_comap.2 s.sheet.on.near.seed.eis_le
    refine mem_of_forall_sup he fun L => ?_
    set K := (GenericPointIdeal σ).map s.φ ^ (m + 1) ⊔ (S.eis O _).map (σ.δ.map s.φ) ^ (L + 1) with hK
    have hle : K ≤ maximalIdeal s.X := sup_le ((Ideal.pow_le_self m.succ_ne_zero).trans (Ideal.map_le_iff_le_comap.2 leP))
      ((Ideal.pow_le_self L.succ_ne_zero).trans he)
    haveI := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hle)
    haveI : IsLocalRing (s.X ⧸ K) := .of_surjective' _ Ideal.Quotient.mk_surjective
    haveI : IsLocalHom (Ideal.Quotient.mk K) := .of_surjective _ Ideal.Quotient.mk_surjective
    have iP := H.imports.isGoodPt_map (δ := .id _) (y := s.φ.comp a.y) (e := fun _ => true) (Ideal.Quotient.mk K) σ.large j.1.succ_pos a.word
      (ultra_map (ultra_head a) s.φ)
    rw [← RingHom.comp_assoc] at iP
    set x := σ.δ.map s.φ
    have bq : base (((Ideal.Quotient.mk K).comp s.φ).comp a.y) = x.map (Ideal.Quotient.mk K) := by simp only [x]; rw [← a.base_eq]; rfl
    have nil : S.Nil (x.map (Ideal.Quotient.mk K)) := by
      refine ⟨by rw [Pt.centre_map]; exact s.sheet.on.near.seed, L + 1, ?_⟩
      intro b hb
      refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right ?_)
      rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hb
    have nr := ArtinAllFields.AdicCompletionLimits.near_of_nil nil
    have on : Th.IsPointOfSheet (x.map (Ideal.Quotient.mk K)) := ⟨nr, by rw [at1.sheet_map _ _ s.sheet.on.near nr, s.sheet.on.eq_bot, Ideal.map_bot]⟩
    have hT : Th.T (x.map (Ideal.Quotient.mk K)) = ⊥ := by rw [at1.T_map _ _ s.sheet.on.near nr, Tbot, Ideal.map_bot]
    have onD : Pa.toEnds.IsPointOfLocus (fun _ => true) (x.map (Ideal.Quotient.mk K)) := ⟨nil, (H.gives.T_eq σ.large _ nil).symm.trans hT⟩
    obtain ⟨sI, sV⟩ := at_seed H.imports (iP.1.2 goodP) ((iP.2 w).2 hw') (bq ▸ nil)
    have val' := sV v hv i
    rw [bq, ← H.gives.hecke_eq σ.large _ onD v hv, at1.hecke_map _ _ s.sheet.on.near on v hv, Polynomial.coeff_map] at val'
    rw [bq] at sI
    replace sI := sI.trans ((H.gives.T_eq σ.large _ nil).symm.trans hT)
    obtain ⟨k, hk⟩ := loc_hom ((Ideal.Quotient.mk K).comp s.φ) P (fun d hd => (not_not.1 hd : IsUnit (s.φ d)).map (Ideal.Quotient.mk K)) m (by
      rw [← Ideal.map_map, Ideal.map_pow s.φ, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]; exact le_sup_left)
    have kv := cP.val_map k hrP
    rw [← RingHom.comp_assoc, hk] at kv
    have dmem := val'.iff.1 kv
    rw [sI, Ideal.mem_bot, sub_eq_zero] at dmem
    have ek := congrArg k e₂
    rw [map_mul, ← RingHom.comp_apply k, ← RingHom.comp_apply k, hk, RingHom.comp_apply, RingHom.comp_apply, ← dmem, ← map_mul] at ek
    have mem : s.φ d₂ * (Th.hecke x (F.prime v)).coeff i - s.φ b₂ ∈ K := Ideal.Quotient.eq.1 ek
    rw [seed_𝔪]
    exact SetLike.le_def.1 (sup_le (le_sup_of_le_left (Ideal.pow_le_pow_right m.le_succ)) (le_sup_of_le_right (Ideal.pow_le_pow_right L.le_succ))) mem
  set z := d₂ * b₁ - d₁ * b₂
  have hz : a.f z ∈ a.X (n + 2) ⊔ a.𝔧 ^ m := by
    obtain ⟨kG, hkG⟩ := loc_hom (toLoc σ Q m) G
      (fun d hd => (IsLocalization.map_units (Localization.AtPrime Q) (⟨d, fun q => hd (QG q)⟩ : Q.primeCompl)).map (Ideal.Quotient.mk ((GenericPointIdeal σ ^ (m + 1)).map (algebraMap σ.B (Localization.AtPrime Q))))) m (by
        rw [← Ideal.map_map, Ideal.map_quotient_self])
    obtain ⟨kP, hkP⟩ := loc_hom (toLoc σ Q m) P
      (fun d hd => (IsLocalization.map_units (Localization.AtPrime Q) (⟨d, fun q => hd (QP q)⟩ : Q.primeCompl)).map (Ideal.Quotient.mk ((GenericPointIdeal σ ^ (m + 1)).map (algebraMap σ.B (Localization.AtPrime Q))))) m (by
        rw [← Ideal.map_map, Ideal.map_quotient_self])
    have vG := cG.val_map kG hrG
    have vP := cP.val_map kP hrP
    rw [← RingHom.comp_assoc, hkG] at vG
    rw [← RingHom.comp_assoc, hkP] at vP
    have eG := congrArg kG e₁
    rw [map_mul, ← RingHom.comp_apply kG, ← RingHom.comp_apply kG, hkG] at eG
    have eP := congrArg kP e₂
    rw [map_mul, ← RingHom.comp_apply kP, ← RingHom.comp_apply kP, hkP] at eP
    obtain ⟨d, hd, mem⟩ := fam_pull H a w QG m cG (x := z) (Ideal.mem_sup_left (by
      show toLoc σ Q m z ∈ _
      rw [map_sub, map_mul, map_mul, ← eG, ← eP, ← mul_assoc, ← mul_assoc, mul_comm (toLoc σ Q m d₂), ← mul_sub]
      exact Ideal.mul_mem_left _ _ (vG.iff.1 vP)))
    have hT₀ : ∀ M L : ℕ, OperatorCalculus.ideal (((Ideal.Quotient.mk ((GenericPointIdeal σ).map a.f ^ (M + 1) ⊔ maximalIdeal a.R ^ (L + 1))).comp a.f).comp a.y)
        (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) =
        (Pa.movedModuleIdeal a.z (fun _ => true) (.id _) a.pt).map (Ideal.Quotient.mk ((GenericPointIdeal σ).map a.f ^ (M + 1) ⊔ maximalIdeal a.R ^ (L + 1))) := fun M L => by
      refine (hν _ (Ideal.Quotient.mk _) ⟨L + 1, ?_⟩).2.1
      rw [Ideal.zero_eq_bot]
      refine (Ideal.map_pow _ _ _).symm.trans ?_
      rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]; exact le_sup_right
    have im := fam_map H a w a.f G rfl leG (le_refl (maximalIdeal a.R)) (fun M => cuts_loc H a a.f goodG hw G rfl M) hT₀ (m + 1)
    have : a.f d * a.f z ∈ a.X (n + 2) ⊔ a.𝔧 ^ m := by
      rw [← map_mul]
      have mm := Ideal.mem_map_of_mem a.f mem
      rw [im] at mm
      refine SetLike.le_def.1 (sup_le ?_ ?_) mm
      · refine le_sup_of_le_left fun r hr => (mem_X a r).2 ⟨0, fun β _ => Ideal.mul_mem_left _ _ ?_⟩
        rw [At.T₀, At.T, head_eq]; rw [Ideal.map_map] at hr; exact hr
      · rw [← map_Jb_eq a]; exact le_sup_of_le_right (Ideal.pow_le_pow_right m.le_succ)
    refine primary_of_regular inferInstance m (fun q => hd ?_) this
    rw [← comapG]; exact q
  have hz' : s.φ z ∈ s.𝔪 ^ m := (mem_iff H a s sm m z).2 hz
  refine ⟨d₁, fun q => hd₁ ?_, b₁, ?_, hG⟩
  · show d₁ ∈ G; rw [show G = 𝔤.comap σ.π from a.centre]; exact q
  · have u : IsUnit (s.φ d₂) := not_not.1 hd₂
    have key : s.φ d₂ * (s.φ d₁ * (Th.hecke (σ.δ.map s.φ) (F.prime v)).coeff i - s.φ b₁) =
        s.φ d₁ * (s.φ d₂ * (Th.hecke (σ.δ.map s.φ) (F.prime v)).coeff i - s.φ b₂) - s.φ z := by
      simp only [z, map_sub, map_mul]; ring
    rw [← Ideal.unit_mul_mem_iff_mem _ u, key]
    exact sub_mem (Ideal.mul_mem_left _ _ hP) hz'

end ArtinAllFieldsProofs.ColonsAlongFlatMaps
