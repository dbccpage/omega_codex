import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalBlockLemma.FromCountAndTangent
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.Tangent.Main

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

noncomputable section
namespace ArtinAllFieldsProofs.BlockTangentBound
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.LocalBlockTriangular ArtinAllFieldsProofs.LocalErasingSmoothness ArtinAllFieldsProofs.ErasingExistenceDerivation Module
open scoped Classical

section gen
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b : ℕ}

abbrev Tgt (O : Type) [CommRing O] [IsScal p O] (D : Setting p) (n b : ℕ) (Zt : Set ℕ) : Ideal (𝕃 O D.K n) :=
  locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt

abbrev er (O : Type) [CommRing O] [IsScal p O] (D : Setting p) (n b : ℕ) : 𝕃 O D.K n →ₐ[O] 𝕃 O D.K n :=
  (ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b)).hom O

theorem univLocal_map_erase_eq_eraseP :
    (uL O D.K n).map (er O D n b) = eraseP (Zer D b) (uL O D.K n) := ArtinAllFieldsProofs.BlockCountTangentBound.univLocal_map_eraseLoc _

theorem erase_y_of_not_across {v : WildPrime D.K} (g : Dec v.1) {i k : Fin (n + 1)} (h : ¬ Across (Zer D b v) i k) :
    er O D n b (((uL O D.K n).c v g).y i k) = ((uL O D.K n).c v g).y i k := by
  have := congrArg (fun P : Loc D.K n (𝕃 O D.K n) => (P.c v g).y i k) (univLocal_map_erase_eq_eraseP (O := O) (D := D) (n := n) (b := b))
  simpa [eraseP, eraseEntriesAcross, h] using this

theorem erase_delta (v : WildPrime D.K) (g : Dec v.1) (i : Fin (n + 1)) :
    er O D n b ((uL O D.K n).δ v g i) = (uL O D.K n).δ v g i := by
  have := congrArg (fun P : Loc D.K n (𝕃 O D.K n) => P.δ v g i) (univLocal_map_erase_eq_eraseP (O := O) (D := D) (n := n) (b := b))
  simpa [eraseP] using this

theorem erase_e (v : WildPrime D.K) (g : Dec v.1) (j) :
    er O D n b (((uL O D.K n).c v g).e j) = ((uL O D.K n).c v g).e j := by
  have := congrArg (fun P : Loc D.K n (𝕃 O D.K n) => (P.c v g).e j) (univLocal_map_erase_eq_eraseP (O := O) (D := D) (n := n) (b := b))
  simpa [eraseP] using this

theorem erase_t₂ (j : Fin n) : er O D n b ((uL O D.K n).t j) = (uL O D.K n).t j := by
  have := congrArg (fun P : Loc D.K n (𝕃 O D.K n) => P.t j) (univLocal_map_erase_eq_eraseP (O := O) (D := D) (n := n) (b := b))
  simpa [eraseP] using this

theorem erase_w : er O D n b (uL O D.K n).w = (uL O D.K n).w := by
  have := congrArg (fun P : Loc D.K n (𝕃 O D.K n) => P.w) (univLocal_map_erase_eq_eraseP (O := O) (D := D) (n := n) (b := b))
  simpa [eraseP] using this

variable {Zt : Set ℕ} {𝔮 : Ideal (𝕃 O D.K n)} (hT : Tgt O D n b Zt ≤ 𝔮) (hc : conditionLocalIdeal O (blk D b) ≤ 𝔮)
include hc

theorem exists_derivation_quot_cloc {δ : 𝕃 O D.K n ⧸ Tgt O D n b Zt → 𝕃 O D.K n ⧸ 𝔮} (hδ : Smo.Der (Ideal.Quotient.factor hT) δ)
    (fx : ∀ x, er O D n b x = x → δ (Ideal.Quotient.mk (Tgt O D n b Zt) x) = 0) :
    ∃ δ', Smo.Der (Ideal.Quotient.factor hc) δ' ∧
      ∀ x, δ' (Ideal.Quotient.mk (conditionLocalIdeal O (blk D b)) x) = δ (Ideal.Quotient.mk (Tgt O D n b Zt) x) := by
  have h0 : Smo.Der (Ideal.Quotient.mk 𝔮) fun x => δ (Ideal.Quotient.mk (Tgt O D n b Zt) x) :=
    hδ.comp (Ideal.Quotient.mk _) fun x => Ideal.Quotient.factor_mk hT x
  let I : Ideal (𝕃 O D.K n) :=
    { carrier := {x | x ∈ 𝔮 ∧ δ (Ideal.Quotient.mk (Tgt O D n b Zt) x) = 0}
      zero_mem' := ⟨𝔮.zero_mem, by rw [map_zero]; exact der_zero hδ⟩
      add_mem' := fun {x y} hx hy => ⟨𝔮.add_mem hx.1 hy.1, by rw [h0.add, hx.2, hy.2, add_zero]⟩
      smul_mem' := fun r x hx => ⟨𝔮.smul_mem r hx.1, by
        rw [smul_eq_mul, h0.mul, hx.2, Ideal.Quotient.eq_zero_iff_mem.2 hx.1]; ring⟩ }
  have inT {r} (h : r ∈ Tgt O D n b Zt) : δ (Ideal.Quotient.mk (Tgt O D n b Zt) r) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem.2 h]; exact der_zero hδ
  have le : conditionLocalIdeal O (blk D b) ≤ I := by
    refine sup_le (fun x hx => ⟨hc (locs_le_cloc_cond _ hx), inT (Ideal.mem_sup_left hx)⟩) (Ideal.span_le.2 fun r hr => ?_)
    refine ⟨hc (eqn_mem hr), ?_⟩
    cases hr with
    | tri v g i k o =>
      by_cases a : Across (Zer D b v) i k
      · exact inT (Ideal.mem_sup_right (Ideal.mem_sup_left (Ideal.mem_sup_left
          (Ideal.subset_span (BlockTri.tri v g i k o (ArtinAllFieldsProofs.BlockCountTangentBound.wt_none a))))))
      · exact fx _ (erase_y_of_not_across g a)
    | chr v g i =>
      exact fx _ (by rw [map_sub, erase_y_of_not_across g (ArtinAllFieldsProofs.ErasingSubstitution.not_across_self _ _), erase_delta])
    | cut v g i k h => simp [ArtinAllFields.EF.RankInduction₂.blk, Across] at h
    | w => exact fx _ erase_w
    | tors v g j hg => exact fx _ (erase_e v g j)
    | wt v g i h hw hg =>
      exact fx _ (by simp [erase_delta, epow])
    | zero j hj => exact fx _ (erase_t₂ j)
    | half v g i k ht hA => simp [ArtinAllFields.EF.RankInduction₂.blk] at ht
    | tie v g i k ht => simp [ArtinAllFields.EF.RankInduction₂.blk] at ht
    | modp x hm hx => simp [ArtinAllFields.EF.RankInduction₂.blk] at hm
  obtain ⟨δ', h1, h2⟩ := Smo.Der.desc (φ := Ideal.Quotient.factor hc) h0 (Ideal.Quotient.mk (conditionLocalIdeal O (blk D b)))
    Ideal.Quotient.mk_surjective (fun x => Ideal.Quotient.factor_mk hc x)
    fun x hx => (le (Ideal.Quotient.eq_zero_iff_mem.1 hx)).2
  exact ⟨δ', h1, h2⟩

end gen

theorem blockTanGoal : ArtinAllFieldsProofs.BlockCountTangentBound.BlockTanGoal := by
  intro p _ O _ _ D n b hn L Zt 𝔮 P hle
  have hp : 𝔮.IsPrime := P.prime
  intro a var π hπC hπX
  have hc : conditionLocalIdeal O (ArtinAllFields.EF.RankInduction₂.blk D b) ≤ 𝔮 := P.flag
  have : IsCNL (𝕃 O D.K n ⧸ 𝔮) := Smo.isCompleteNoetherianLocal_quotient_of_le ((le_sup_left : locs O D.K n ≤ _).trans P.le) le_rfl hp
  have s := ArtinAllFieldsProofs.BlockCountTangentBound.pi_surjective_blk L Zt 𝔮 P hle a var π hπC hπX
  have inj := IsFractionRing.injective (𝕃 O D.K n ⧸ 𝔮) (FractionRing (𝕃 O D.K n ⧸ 𝔮))
  choose SS hSS hSmem using
    fun q : {q : WildPrime D.K × Fin (n + 1) × Fin (n + 1) // FreeErased (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) q.1 q.2.1 q.2.2} =>
      pos_space (𝔠 := ArtinAllFields.EF.RankInduction₂.blk D b) hc hp P.avoids q.1.1 (L q.1.1) q.2.1
  let R (q : WildPrime D.K × Fin (n + 1) × Fin (n + 1)) (hq : FreeErased (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) q.1 q.2.1 q.2.2) :
      ({j : Fin a // posOf L (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) (var j) = q} → FractionRing (𝕃 O D.K n ⧸ 𝔮)) →ₗ[FractionRing (𝕃 O D.K n ⧸ 𝔮)]
        (Option (Fin (q.1.1.place.locDeg D.K.G + 1)) → FractionRing (𝕃 O D.K n ⧸ 𝔮)) :=
    { toFun := fun w o => w (fib L (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) var q hq o), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have Rinj (q) (hq : FreeErased (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) q.1 q.2.1 q.2.2) : Function.Injective (R q hq) := by
    intro w w' h
    funext j
    obtain ⟨o, rfl⟩ := fib_surj L (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) var q hq j
    exact congrFun h o
  let S' : ∀ q : WildPrime D.K × Fin (n + 1) × Fin (n + 1), Submodule (FractionRing (𝕃 O D.K n ⧸ 𝔮))
      ({j : Fin a // posOf L (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) (var j) = q} → FractionRing (𝕃 O D.K n ⧸ 𝔮)) :=
    fun q => if hq : FreeErased (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) q.1 q.2.1 q.2.2 then (SS ⟨q, hq⟩).comap (R q hq) else ⊤
  have hS : ∀ q : WildPrime D.K × Fin (n + 1) × Fin (n + 1),
      finrank (FractionRing (𝕃 O D.K n ⧸ 𝔮)) (S' q) ≤ q.1.1.place.locDeg D.K.G + 1 := by
    intro q
    by_cases hq : FreeErased (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) q.1 q.2.1 q.2.2
    · have e : S' q = (SS ⟨q, hq⟩).comap (R q hq) := dif_pos hq
      rw [e]
      refine le_trans ?_ (hSS ⟨q, hq⟩)
      rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (R q hq) (Rinj q hq) _)]
      exact Submodule.finrank_mono (Submodule.map_comap_le _ _)
    · have : IsEmpty {j : Fin a // posOf L (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) (var j) = q} :=
        ⟨fun j => hq (j.2 ▸ posOf_free L (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) (var j.1))⟩
      refine le_trans (Submodule.finrank_le _) ?_
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_eq_zero]
      exact Nat.zero_le _
  have hst : ∀ u ∈ Submodule.span (FractionRing (𝕃 O D.K n ⧸ 𝔮))
      (tanVecs ((Ideal.Quotient.factor P.le).comp π) (RingHom.ker π)), ∀ q,
      (∀ i, hgt (posOf L (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) (var i)) < hgt q → u i = 0) →
        ArtinAllFieldsProofs.ErasingExistenceDerivation.blk (fun j => posOf L (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) (var j)) q u ∈ S' q := by
    intro u hu q hlow
    by_cases hq : FreeErased (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) q.1 q.2.1 q.2.2
    swap
    · have e : S' q = ⊤ := dif_neg hq
      rw [e]; exact Submodule.mem_top
    have e : S' q = (SS ⟨q, hq⟩).comap (R q hq) := dif_pos hq
    rw [e, Submodule.mem_comap]
    obtain ⟨s0, hs0, d, hd, e⟩ := span_clear _ _ hu
    obtain ⟨δ₀, hδ₀, hπδ⟩ := Smo.Der.desc (φ := Ideal.Quotient.factor P.le) hd.1 π s (fun _ => rfl) fun x hx => hd.2.2 x hx
    have fx (x : 𝕃 O D.K n) (hx : er O D n b x = x) :
        δ₀ (Ideal.Quotient.mk (Tgt O D n b Zt) x) = 0 := by
      have e : Ideal.Quotient.mk (Tgt O D n b Zt) x =
          π (MvPowerSeries.C (Ideal.Quotient.mk (ArtinAllFieldsProofs.LocalBlockTriangular.K0 O D n b Zt) x)) := by
        rw [hπC]
        change _ = Ideal.Quotient.mk _ (er O D n b x)
        rw [hx]
      rw [e, hπδ, hd.2.1]
    obtain ⟨δ, hδ, hδ'⟩ := exists_derivation_quot_cloc P.le hc hδ₀ fx
    have hoff : ∀ (v : WildPrime D.K) (g : Dec v.1) (i k : Fin (n + 1)), ¬ Across ((ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) v) i k →
        δ (Ideal.Quotient.mk (conditionLocalIdeal O (ArtinAllFields.EF.RankInduction₂.blk D b)) (((uL O D.K n).c v g).y i k)) = 0 :=
      fun v g i k h => by rw [hδ']; exact fx _ (erase_y_of_not_across g h)
    have ht : ∀ j, δ (Ideal.Quotient.mk (conditionLocalIdeal O (ArtinAllFields.EF.RankInduction₂.blk D b)) ((uL O D.K n).t j)) = 0 :=
      fun j => by rw [hδ']; exact fx _ (erase_t₂ j)
    have val (q' : WildPrime D.K × Fin (n + 1) × Fin (n + 1)) (hq' : FreeErased (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) q'.1 q'.2.1 q'.2.2) (o) :
        algebraMap _ (FractionRing (𝕃 O D.K n ⧸ 𝔮))
          (δ (Ideal.Quotient.mk (conditionLocalIdeal O (ArtinAllFields.EF.RankInduction₂.blk D b)) (((uL O D.K n).c q'.1 (gen (L q'.1) o)).y q'.2.1 q'.2.2))) =
        algebraMap _ _ s0 * u (fib L (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) var q' hq' o).1 := by
      rw [← e, ← hπδ, hπX, fib_val, hδ', univLocal_offDiagonal_entry_eq_X _ _ hq'.1]
    have hgen : ∀ q' : WildPrime D.K × Fin (n + 1) × Fin (n + 1), FreeErased (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) q'.1 q'.2.1 q'.2.2 →
        hgt q' < hgt q → ∀ o,
          δ (Ideal.Quotient.mk (conditionLocalIdeal O (ArtinAllFields.EF.RankInduction₂.blk D b)) (((uL O D.K n).c q'.1 (gen (L q'.1) o)).y q'.2.1 q'.2.2)) = 0 := by
      intro q' hq' hlt o
      have h0 := val q' hq' o
      rw [hlow _ (by rw [(fib L (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) var q' hq' o).2]; exact hlt), mul_zero] at h0
      exact inj (by rw [h0, map_zero])
    have hv0 := vanish hc hp hδ hoff ht L (hgt q) hgen
    have law := law_at hc hp hδ hoff ht hq (fun q' hq' hlt => hv0 q' hq' hlt)
    have mem := hSmem ⟨q, hq⟩ hδ law
    have hs0' : algebraMap _ (FractionRing (𝕃 O D.K n ⧸ 𝔮)) s0 ≠ 0 := fun h => hs0 (inj (by rw [h, map_zero]))
    have eq : R q hq (ArtinAllFieldsProofs.ErasingExistenceDerivation.blk (fun j => posOf L (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) (var j)) q u) =
        (algebraMap _ (FractionRing (𝕃 O D.K n ⧸ 𝔮)) s0)⁻¹ • fun o => algebraMap _ (FractionRing (𝕃 O D.K n ⧸ 𝔮))
          (δ (Ideal.Quotient.mk (conditionLocalIdeal O (ArtinAllFields.EF.RankInduction₂.blk D b)) (((uL O D.K n).c q.1 (gen (L q.1) o)).y q.2.1 q.2.2))) := by
      funext o
      simp only [R, ArtinAllFieldsProofs.ErasingExistenceDerivation.blk, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, val q hq o]
      field_simp
    rw [eq]
    exact Submodule.smul_mem _ _ mem
  have main := finrank_le_of_filt (K := FractionRing (𝕃 O D.K n ⧸ 𝔮)) (fun j => posOf L (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) (var j)) hgt S'
    (fun q => q.1.1.place.locDeg D.K.G + 1) hS (posSet L (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) var) _
    (fun u _ i hi => absurd (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hi) hst
  rw [nPos_eq L (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) var]
  have ha := a_eq L (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) var
  have h2 : ∑ q ∈ posSet L (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) var, (q.1.1.place.locDeg D.K.G + 2) =
      ∑ q ∈ posSet L (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) var, (q.1.1.place.locDeg D.K.G + 1) + (posSet L (ArtinAllFields.EF.RankInduction₂.blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) var).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  omega

end ArtinAllFieldsProofs.BlockTangentBound
