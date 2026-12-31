import Gln.ArtinConjecture.AllFields.PatchedComplexes.Continuation.Hecke

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ColonsAlongFlatMaps
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.CyclicPatchedModules ArtinAllFields.Fld.Lev

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : EisensteinContinuation₃.Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}

variable (H : IsReal Pa Th) (a : At Pa σ 𝔤 c) (s : σ.Seed) (sm : a.Smooth s) {w : ℕ → List (S.LevelClassGroup → S.𝔸 O (n + 2))}
    (hw : Pa.IsMoveWord a.z (fun _ => true) (.id _) a.pt w) (hw' : Pa.IsMoveWord a.z (fun _ => true) (.id _) (s.φ.comp a.y) w)
    {𝔞 : Ideal a.R} {val : _ → a.R}
    (df : OperatorCalculus.Defines a.pt (maximalIdeal a.R) (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) 𝔞 val)
include H hw df

theorem val_frac (m : ℕ) {fs rG d₁ b₁} (hrG : OperatorCalculus.Val ((toLoc σ ((maximalIdeal a.R).comap a.f) m).comp a.y) (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) fs rG)
    (e₁ : toLoc σ ((maximalIdeal a.R).comap a.f) m d₁ * rG = toLoc σ ((maximalIdeal a.R).comap a.f) m b₁) : a.f d₁ * val fs - a.f b₁ ∈ a.X (n + 2) ⊔ a.𝔧 ^ m := by
  have goodG := a.good fun _ => true
  let G := (maximalIdeal a.R).comap a.f
  have leG : GenericPointIdeal σ ≤ G := Ideal.map_le_iff_le_comap.2 (goodG.global.trans_eq (by rw [Pt.pull_id, ← a.base_eq]; rfl))
  have cG := cuts_loc H a a.f goodG hw G rfl m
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
  exact hG

theorem all_coeff (m : ℕ) : ∃ (d : _) (y : _) (φ : _ →ₗ[ℕ → S.𝔸 O (n + 2)] ℕ → S.𝔸 O (n + 2)), IsUnit (a.pt d) ∧
    ∀ f, a.pt d * val f - a.pt (φ ((f.f (topDeg F (n + 2))).hom y)) ∈ a.X (n + 2) ⊔ a.𝔧 ^ m := by
  have goodG := a.good fun _ => true
  let G := (maximalIdeal a.R).comap a.f
  have leG : GenericPointIdeal σ ≤ G := Ideal.map_le_iff_le_comap.2 (goodG.global.trans_eq (by rw [Pt.pull_id, ← a.base_eq]; rfl))
  have cG := cuts_loc H a a.f goodG hw G rfl m
  obtain ⟨d, u, y, φ, e, h⟩ := cG.exists_coeff
  refine ⟨d, y, φ, ?_, fun f => val_frac H a hw df m (h f) ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) ((mul_comm _ _).trans e)).trans (one_mul _)))⟩
  obtain ⟨k, hk⟩ := loc_hom ((residue a.R).comp a.f) G (fun d hd => (not_not.1 hd : IsUnit (a.f d)).map (residue a.R)) m
    ((Ideal.map_eq_bot_iff_le_ker _).2 fun x hx => (residue_eq_zero_iff _).2 (leG (Ideal.pow_le_self m.succ_ne_zero hx)))
  have : IsUnit (k.comp (toLoc σ G m) (a.y d)) := (IsUnit.of_mul_eq_one_right _ e).map k
  rw [hk] at this
  exact isUnit_of_map_unit (residue a.R) _ this

include sm hw'

set_option maxHeartbeats 1000000 in
theorem all_cross {C : Type} [CommRing C] (m : ℕ) (γ : s.X →+* C) (le : s.𝔪 ^ m ≤ RingHom.ker γ) (fs) {b₀ d₀ : σ.B} (h : a.f d₀ * val fs - a.f b₀ ∈ a.X (n + 2) ⊔ a.𝔧 ^ m) :
    ∃ r, OperatorCalculus.Val (γ.comp (s.φ.comp a.y)) (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) fs r ∧ γ (s.φ d₀) * r = γ (s.φ b₀) := by
  classical
  haveI : FFinite p σ.B := .of_completeNoetherianLocal p σ.B
  haveI := sm.eis_regular
  haveI := (sm.regular (n + 2) (by omega) le_rfl).1
  obtain ⟨R', _, _, f', g, chart, fl', _, gf, su, kg⟩ := EisensteinContinuation₃.isSheet_chart H.partI σ.large σ.stalk.flat σ.stalk.etale s.sheet
  haveI := chart.noetherian
  haveI : IsNoetherianRing s.X := isNoetherianRing_of_surjective R' s.X g su
  haveI : FFinite p s.X := .of_surjective g su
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
  obtain ⟨rG, hrG⟩ := cG.exists_val fs
  obtain ⟨rP, hrP⟩ := cP.exists_val fs
  obtain ⟨d₁, hd₁, b₁, e₁⟩ := exists_frac G m rG
  obtain ⟨d₂, hd₂, b₂, e₂⟩ := exists_frac P m rP
  obtain ⟨ν, hν⟩ := goodG.defines H.imports hw
  have hG := val_frac H a hw df m hrG e₁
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
  obtain ⟨k, hk⟩ := loc_hom (γ.comp s.φ) P (fun d hd => (not_not.1 hd : IsUnit (s.φ d)).map γ) m (by
    rw [← Ideal.map_map, Ideal.map_pow s.φ, Ideal.map_eq_bot_iff_le_ker, ← seed_𝔪]; exact (Ideal.pow_le_pow_right m.le_succ).trans le)
  have kv := cP.val_map k hrP
  rw [← RingHom.comp_assoc, hk, RingHom.comp_assoc] at kv
  have ek := congrArg k e₂
  rw [map_mul, ← RingHom.comp_apply k, ← RingHom.comp_apply k, hk, RingHom.comp_apply, RingHom.comp_apply] at ek
  have key := le ((mem_iff H a s sm m (d₀ * b₂ - d₂ * b₀)).2 ((Ideal.unit_mul_mem_iff_mem _ (not_not.1 hd₁ : IsUnit (a.f d₁))).1 (by
    convert sub_mem (sub_mem (Ideal.mul_mem_left _ (a.f (d₁ * d₂)) h) (Ideal.mul_mem_left _ (a.f (d₀ * d₂)) hG)) (Ideal.mul_mem_left _ (a.f d₀) hz) using 1
    simp only [z, map_sub, map_mul]; ring)))
  simp only [RingHom.mem_ker, map_sub, map_mul] at key
  exact ⟨_, kv, ((not_not.1 hd₂ : IsUnit (s.φ d₂)).map γ).mul_left_cancel (by linear_combination key + γ (s.φ d₀) * ek)⟩

end ArtinAllFieldsProofs.ColonsAlongFlatMaps
