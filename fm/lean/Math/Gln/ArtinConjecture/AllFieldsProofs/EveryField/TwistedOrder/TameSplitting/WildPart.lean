import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Character
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation.AuxiliaryLevel
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Edge
import Gln.ArtinConjecture.AllFields.Monodromy.PrincipalUnitPowers
import Gln.ArtinConjecture.AllFields.Lifts.Tori.LocalTorsion
import Gln.ArtinConjecture.AllFields.GaloisPoints.ContributingFamilies
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SymbolVanishing.CentralTwistLift
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.TameSplitting.CommonKernel
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.WildCharacterExtension.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionTameTwist
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped An
variable [Algebra (Z2 p) R] [IsDomain R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ} {x : MatRep F.G ν R} {ι : 𝕆 R →+* C}


theorem eta_of_loc {a : F.G →* Rˣ} (small : ∀ g, (a g).1 - 1 ∈ maximalIdeal R) {e : ℤ}
    (loc : ∀ (v : B.PrimesAboveP F.K) g, a (B.loc F.K v.emb g) = padicIntHom p R ↑(fixingCyclotomicCharacter g ^ if v = u then e else 0)) :
    ∃ η : 𝒯.G →* Rˣ, ∀ g, η (𝒯.π g) = a (B.loc F.K u.emb g) := by
  have odd : p ≠ 2 := by have : 7 ≤ p := Fact.out; omega
  have one_of (y : ℤ_[p]ˣ) (n : ℕ) (pos : 0 < n) (hn : y ^ n = 1) (hq : (p : ℤ_[p]) ∣ (y : ℤ_[p]) - 1) : y = 1 := by
    obtain ⟨t, ht⟩ := ArtinAllFields.OnePow.nat_pow odd hq n
    have e1 : (1 + ((y : ℤ_[p]) - 1)) ^ n = 1 := by rw [add_sub_cancel, ← Units.val_pow_eq_pow_val, hn, Units.val_one]
    rw [e1] at ht
    have z : ((y : ℤ_[p]) - 1) * n * (1 + p * t) = 0 := by linear_combination -ht
    rcases mul_eq_zero.1 z with z | z
    · rcases mul_eq_zero.1 z with z | z
      · exact Units.ext (sub_eq_zero.1 z)
      · exact absurd z (Nat.cast_ne_zero.2 pos.ne')
    · exact absurd z (GaloisLifts.LocalTorusTorsion.unit_one_add t).ne_zero
  have dvd_of (x : ℤ_[p]) (hx : padicIntHom p R x ∈ maximalIdeal R) : (p : ℤ_[p]) ∣ x := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p]
    by_contra hn
    exact (IsLocalRing.mem_maximalIdeal _).1 hx ((IsLocalRing.notMem_maximalIdeal.1 hn).map (padicIntHom p R))
  have ker : 𝒯.π.toMonoidHom.ker ≤ (a.comp (B.loc F.K u.emb).toMonoidHom).ker := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg ⊢
    have hu : unitLog₂ (fixingCyclotomicCharacter g) = 1 := by rw [← 𝒯.d_π]; exact (congrArg 𝒯.d hg).trans (map_one _)
    obtain ⟨n, pos, hn⟩ := ((P.padicLogarithm_eq_zero_iff (ArtinAllFields.EF.MC.Det.norm_unit (fixingCyclotomicCharacter g))).1 (by
      rw [P.padicLog_algebraMap (PadicInt.norm_units _), ← ArtinAllFields.EF.MC.Det.coe_unitLog_eq_padicLog, hu]; simp)).exists_pow_eq_one
    have hy : fixingCyclotomicCharacter g ^ n = 1 := Units.ext (PadicInt.ext ((algebraMap _ (PadicAlgCl p)).injective (by simpa using hn)))
    have hl := loc u g
    rw [if_pos rfl] at hl
    have hs := small (B.loc F.K u.emb g)
    have y1 : fixingCyclotomicCharacter g ^ e = 1 := by
      refine one_of _ n pos (by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hy, one_zpow]) (dvd_of _ ?_)
      rw [map_sub, map_one, ← hl]; exact hs
    apply Units.ext
    simpa [y1] using hl
  exact ⟨𝒯.π.toMonoidHom.liftOfRightInverse _ (Function.rightInverse_surjInv 𝒯.onto) ⟨_, ker⟩,
    fun g => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ g⟩


variable (p) in
def WildFree (T : F.Lev) : Prop := ∀ w ∈ pPlaces p, ∀ f : ↥(w.D ⊓ F.G) →ₜ* Multiplicative ℤ_[p], ∃ δ : F.G → ℤ_[p],
  ArtinSoluble.C.Lev.IsHom (K := F.K) T.set δ ∧ (∀ (g : F.G) (hg : ↑g ∈ w.D), δ g = (f ⟨g, hg, g.2⟩).toAdd) ∧
    ∀ v ∈ pPlaces p, v ∉ w.prime F.G → ArtinSoluble.C.Lev.Zero (K := F.K) δ v.D

theorem eventually_deepLE_and_wildFree (fld : IsFixedField F.G) : ∀ᶠ T in mods (Gal.wildLev F) S, S.DeepLE T ∧ WildFree p T := ArtinAllFieldsProofs.WildCharacterExtension.WildPlaceExtension.main S



theorem loc_conj {w : Place p} (hw : w ∈ pPlaces p) {g : F.G} (hg : ↑g ∈ w.D) :
    ∃ (v : B.PrimesAboveP F.K) (s : ↥(IntermediateField.fixingSubgroup (B.fld F.K v.emb))) (k : F.G),
      ((B.loc F.K v.emb s : F.G) : 𝔾 p) = ↑(k * g * k⁻¹) ∧ B.place v.emb ∈ pPlaces p := by
  obtain ⟨g₀, -, rfl⟩ := B.exists_place hw
  obtain ⟨k, hk, hkw⟩ : B.place g₀ ∈ Place.prime (F.K : Subgroup (𝔾 p)) (B.place (B.pr F.K g₀).emb) :=
    (B.pr_eq_iff_place_mem_prime).1 (Base.PrimesAboveP.prime_of_embedding_eq _)
  have hm : k⁻¹ * ↑g * k ∈ (B.place (B.pr F.K g₀).emb).D := by
    rw [← hkw] at hg
    exact (Place.conj_mem_D_smul (g := k) (x := k⁻¹ * ↑g * k)).1 (by rw [show k * (k⁻¹ * ↑g * k) * k⁻¹ = ↑g by group]; exact hg)
  obtain ⟨s, hs⟩ := B.mem_D.1 hm
  have hsF : s ∈ IntermediateField.fixingSubgroup (B.fld F.K (B.pr F.K g₀).emb) := by
    rw [B.fixingSubgroup_fld]
    show B.dec _ s ∈ (F.K : Subgroup (𝔾 p))
    rw [hs]; exact mul_mem (mul_mem (inv_mem hk) g.2) hk
  refine ⟨B.pr F.K g₀, ⟨s, hsF⟩, ⟨k, hk⟩⁻¹, ?_, ?_⟩
  · show B.dec _ s = _
    rw [hs]; simp
  · rw [← hkw] at hw
    have := (Gal.wildLev F).isLevel.stable k⁻¹ (inv_mem hk) _ hw
    rw [inv_smul_smul] at this; exact this

theorem prime_dvd_of_padicIntHom_mem_maximalIdeal (x : ℤ_[p]) (hx : padicIntHom p R x ∈ maximalIdeal R) : (p : ℤ_[p]) ∣ x := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p]
  by_contra hn
  exact (IsLocalRing.mem_maximalIdeal _).1 hx ((IsLocalRing.notMem_maximalIdeal.1 hn).map (padicIntHom p R))

theorem a_tors {a : F.G →* Rˣ} {T : F.Lev} (has : T.Has a) (small : ∀ g, (a g).1 - 1 ∈ maximalIdeal R) {e : ℤ}
    (loc : ∀ (v : B.PrimesAboveP F.K) g, a (B.loc F.K v.emb g) = padicIntHom p R ↑(fixingCyclotomicCharacter g ^ if v = u then e else 0))
    {v : F.Prime} (hv : Gal.Wild v) {g : F.G} (hg : g ∈ Gal.Tors v) : a g = 1 := by
  have odd : p ≠ 2 := by have : 7 ≤ p := Fact.out; omega
  obtain ⟨n, pos, hn⟩ := (ArtinAllFields.EisensteinLadder.SymbolVanishing.fin_tors (S := T) hg).exists_pow_eq_one
  have han : a g ^ n = 1 := by rw [← T.desc_toCl has, ← map_pow, hn, map_one]
  obtain ⟨v', s, k, hvs, -⟩ := loc_conj (B := B) hv (Subgroup.mem_subgroupOf.1 hg.1)
  have hconj : (B.loc F.K v'.emb s : F.G) = k * g * k⁻¹ := Subtype.ext hvs
  have ea : a g = a (B.loc F.K v'.emb s) := by rw [hconj, map_mul, map_mul, map_inv, mul_comm (a k), mul_inv_cancel_right]
  have hx : ((a g : Rˣ) : R) = padicIntHom p R ↑(fixingCyclotomicCharacter s ^ if v' = u then e else 0) := by rw [ea]; exact loc v' s
  generalize (↑(fixingCyclotomicCharacter s ^ if v' = u then e else 0) : ℤ_[p]) = x at hx
  have hq : (p : ℤ_[p]) ∣ x - 1 := prime_dvd_of_padicIntHom_mem_maximalIdeal (R := R) (x - 1) (by rw [map_sub, map_one, ← hx]; exact small g)
  obtain ⟨t, ht⟩ := ArtinAllFields.OnePow.nat_pow odd hq n
  have e1 : (padicIntHom p R x) ^ n = 1 := by rw [← hx, ← Units.val_pow_eq_pow_val, han, Units.val_one]
  have e2 := congrArg (padicIntHom p R) ht
  rw [add_sub_cancel, map_pow, e1, map_add, map_one, map_mul, map_mul, map_natCast] at e2
  have e3 : padicIntHom p R (x - 1) * (n : R) * padicIntHom p R (1 + p * t) = 0 := by linear_combination -e2
  have hu : padicIntHom p R (1 + p * t) ≠ 0 := ((GaloisLifts.LocalTorusTorsion.unit_one_add t).map (padicIntHom p R)).ne_zero
  have e4 : padicIntHom p R (x - 1) = 0 := by
    rcases mul_eq_zero.1 e3 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact h
      · obtain ⟨q, hq'⟩ := hq
        obtain ⟨j, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
          (Nat.cast_ne_zero.2 pos.ne' : (n : ℤ_[p]) ≠ 0) PadicInt.irreducible_p
        have h' := congrArg (padicIntHom p R) hw
        rw [map_natCast, h, map_mul, map_pow, map_natCast] at h'
        have hp0 : (p : R) = 0 := pow_eq_zero_iff'.1 ((w.isUnit.map (padicIntHom p R)).mul_right_eq_zero.1 h'.symm) |>.1
        rw [hq', map_mul, map_natCast, hp0, zero_mul]
    · exact absurd h hu
  have h1 : padicIntHom p R x = 1 := by rw [← sub_eq_zero, ← map_one (padicIntHom p R), ← map_sub]; exact e4
  exact Units.ext (hx.trans h1)

theorem tors_kill (h : Good X (X ⊔ S) x) (deep : S.IsDeep) (l1 : S.L1) (f1 : F.F1) {a : F.G →* Rˣ} (has : S.Has a) (small : ∀ g, (a g).1 - 1 ∈ maximalIdeal R) {e : ℤ}
    (loc : ∀ (v : B.PrimesAboveP F.K) g, a (B.loc F.K v.emb g) = padicIntHom p R ↑(fixingCyclotomicCharacter g ^ if v = u then e else 0)) {T : F.Lev} (dp : (X ⊔ S).DeepLE T) (c : T.LevelClassGroup) (o : IsOfFinOrder c) : T.desc a c = 1 := by
  have hXS : ∀ w ∈ X, w ∈ S → w ∈ pPlaces p := fun w hx hs => (deep w hs).resolve_right fun d => d.1 (h.fixed w hx)
  let T₀ : F.Lev := ⟨T.set \ (X.set \ S.set), ⟨⟨fun g hg w hw => ⟨T.isLevel.stable g hg w hw.1, fun hx => hw.2
      ⟨inv_smul_smul g w ▸ X.isLevel.stable g⁻¹ (inv_mem hg) _ hx.1, fun hs => hx.2 (S.isLevel.stable g hg w hs)⟩⟩,
    T.isLevel.finite.subset (Set.image_mono Set.sdiff_subset)⟩,
    fun w hw => ⟨T.isLevel.pPlaces_subset hw, fun hx => hx.2 (S.isLevel.pPlaces_subset hw)⟩⟩⟩
  have le₀ : T₀ ≤ T := fun w hw => hw.1
  have hS₀ : S ≤ T₀ := fun w hw => ⟨(le_sup_right.trans dp.le) hw, fun hx => hx.2 hw⟩
  have deep₀ : T₀.IsDeep := fun w hw => by
    by_cases hs : w ∈ S
    · exact deep w hs
    · refine .inr (dp.deep w hw.1 fun hxs => ?_)
      rcases hxs with hx | hx
      · exact hw.2 ⟨hx, hs⟩
      · exact hs hx
  have l1₀ : T₀.L1 := fun η hη hd => l1 η (Gal.CharacterFamilies.homs_of_new hη fun v hv hv' x hx =>
      hd v.place ((T₀.mem_primes).1 hv) (Gal.CharacterFamilies.deep_of_new deep₀ hv hv') x (Place.I_le_D _ hx))
    fun w hw d g hg => hd w (hS₀ hw) d g hg
  have has₀ : T₀.Has a := has.mono hS₀
  have hasT : T.Has a := has.mono (le_sup_right.trans dp.le)
  have key : T₀.desc a (Fld.Lev.lower le₀ c) = 1 :=
    MC.FlagPathCongruence.torsion_le f1 l1₀ deep₀ (U := (T₀.desc a).ker) (fun v hv g hg => by
      rw [MonoidHom.mem_ker, T₀.desc_toCl has₀]; exact a_tors has₀ small loc hv hg)
      ((Fld.Lev.lower le₀).toMonoidHom.isOfFinOrder o)
  rw [← T.toCl_out c] at key ⊢
  rw [show Fld.Lev.lower le₀ (T.toCl (T.out c)) = T₀.toCl (T.out c) from congrArg T₀.toCl (Subtype.ext (by simp)),
    T₀.desc_toCl has₀] at key
  rw [T.desc_toCl hasT]; exact key

theorem sat_of_tameKer {T : F.Lev} (wf : WildFree p T) {c : T.LevelClassGroup} (hc : c ∈ ArtinAllFields.EF.MC.tameKer (Gal.wildLev F).set ∅ T) :
    ∃ d ∈ Subgroup.closure {y : T.LevelClassGroup | ∃ w ∈ pPlaces p, ∃ g : F.G, ↑g ∈ w.D ∧ T.toCl g = y}, IsOfFinOrder (c / d) :=
  TameCharacterCommonKernel.Extends.sat (fun v hv f => by
    obtain ⟨δ, hom, here, away⟩ := wf v.place hv f
    obtain ⟨l, hl⟩ := ArtinAllFields.EF.MC.Annihilation.exists_cl hom
    have e (g : F.G) : (l (T.toCl g)).toAdd = δ g := (congrFun hl g).symm
    exact ⟨l, fun g hg => Multiplicative.toAdd.injective ((e g).trans (here g hg)),
      fun w hw n g hg => Multiplicative.toAdd.injective ((e g).trans (away w hw n g hg))⟩) hc

theorem wild_eq {a : F.G →* Rˣ} {e : ℤ} {T : F.Lev} (has : T.Has a)
    (loc : ∀ (v : B.PrimesAboveP F.K) g, a (B.loc F.K v.emb g) = padicIntHom p R ↑(fixingCyclotomicCharacter g ^ if v = u then e else 0))
    (r : Retr 𝒯 (Gal.wildLev F) T) {η : 𝒯.G →* Rˣ} (hη : ∀ g, η (𝒯.π g) = a (B.loc F.K u.emb g))
    {w : Place p} (hw : w ∈ pPlaces p) {g : F.G} (hg : ↑g ∈ w.D) : T.desc a (T.toCl g) = η (r.φ (T.toCl g)) := by
  rw [T.desc_toCl has]
  obtain ⟨v, s, k, hv, hvp⟩ := loc_conj (B := B) hw hg
  have hconj : (B.loc F.K v.emb s : F.G) = k * g * k⁻¹ := Subtype.ext hv
  have ea : a g = a (B.loc F.K v.emb s) := by rw [hconj, map_mul, map_mul, map_inv, mul_comm (a k), mul_inv_cancel_right]
  have ec : T.toCl g = T.toCl (B.loc F.K v.emb s) := by
    rw [hconj, map_mul, map_mul, map_inv, mul_comm (T.toCl k), mul_inv_cancel_right]
  rw [ea, ec]
  by_cases hvu : v = u
  · subst hvu; rw [r.here s, hη s]
  · have h1 : a (B.loc F.K v.emb s) = 1 := Units.ext (by rw [loc v s, if_neg hvu]; simp)
    have h2 : r.φ (T.toCl (B.loc F.K v.emb s)) = 1 := r.away.triv (B.place v.emb) ⟨hvp, fun hmem => hvu (by
        have := (B.pr_eq_iff_place_mem_prime (L := F.K)).2 hmem
        rw [Base.PrimesAboveP.prime_of_embedding_eq, Base.PrimesAboveP.prime_of_embedding_eq] at this; exact this.symm)⟩ (B.loc F.K v.emb s) (B.mem_D.2 ⟨_, rfl⟩)
    rw [h1, h2, map_one]

theorem tameKer_split (h : Good X (X ⊔ S) x) (deep : S.IsDeep) (l1 : S.L1) (f1 : F.F1) {a : F.G →* Rˣ} (has : S.Has a) (small : ∀ g, (a g).1 - 1 ∈ maximalIdeal R) {e : ℤ}
    (loc : ∀ (v : B.PrimesAboveP F.K) g, a (B.loc F.K v.emb g) = padicIntHom p R ↑(fixingCyclotomicCharacter g ^ if v = u then e else 0)) :
    ∀ᶠ T' in mods (Gal.wildLev F) (X ⊔ S), ∀ r : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T', ∀ η : 𝒯.G →* Rˣ, (∀ g, η (𝒯.π g) = a (B.loc F.K u.emb g)) →
      ∀ c ∈ ArtinAllFields.EF.MC.tameKer (Gal.wildLev F).set ∅ T', T'.desc a c = η (r.1.φ c) := by
  filter_upwards [eventually_deepLE_and_wildFree (S := X ⊔ S) h.fld] with T' ⟨dp, wf⟩ r η hη c hc
  have hasT : T'.Has a := has.mono (le_sup_right.trans dp.le)
  obtain ⟨d, hd, o⟩ := sat_of_tameKer wf hc
  have hχ : d ∈ (T'.desc a / η.comp r.1.φ.toMonoidHom).ker := by
    refine (Subgroup.closure_le _).2 ?_ hd
    rintro _ ⟨w, hw, g, hg, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.div_apply, MonoidHom.comp_apply, div_eq_one]
    exact wild_eq hasT loc r.1 hη hw hg
  rw [MonoidHom.mem_ker, MonoidHom.div_apply, MonoidHom.comp_apply, div_eq_one] at hχ
  have ht : T'.desc a (c / d) = 1 := tors_kill h deep l1 f1 has small loc dp _ o
  have hφ : r.1.φ (c / d) = 1 := (isOfFinOrder_iff_eq_one _).1 (r.1.φ.toMonoidHom.isOfFinOrder o)
  rw [map_div, div_eq_one] at ht hφ
  rw [ht, hφ]; exact hχ

end ArtinAllFieldsProofs.RetractionTameTwist
