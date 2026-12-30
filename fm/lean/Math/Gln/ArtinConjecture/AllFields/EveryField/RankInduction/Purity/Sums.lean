import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Clear
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.DirectSums.Chart
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.DirectSums.Smoothness
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.DirectSums.Quotient
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n b c k : ℕ} {S T : D.K.Lev}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 O D.K n)} {C : Cut n}

theorem sums_le_sum {x : Ideal (𝒰 O D.K n)} (h : (zer D b {C.edge}).all O n S ≤ x) : sums O C b S ≤ sum C x := DirectSums.sums_le.trans (Ideal.comap_mono h)
theorem zero_condition_all_le_sums : (zer D b {C.edge}).all O n S ≤ sums O C b S := by
  have m {r} (e : (RankInduction₂.blk D b).Eqn O (uS O D.K n).toLoc r) : r ∈ sums O C b S := Ideal.mem_sup_left (Ideal.mem_sup_right e.mem)
  refine sup_le (le_sup_of_le_left le_sup_left) (Ideal.span_le.2 fun r e => ?_)
  induction e with
  | w => exact m .w
  | tri v g i k a => exact m (.tri v g i k a)
  | chr v g i => exact m (.chr v g i)
  | tors v g j a => exact m (.tors v g j a)
  | wt v g i x a b => exact m (.wt v g i x a b)
  | cut v g i k a => exact m (.cut v g i k a)
  | half _ _ _ _ a | tie _ _ _ _ a | modp _ a => exact False.elim a
  | zero j a =>
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨(uS O D.K n).t j,
      sub_eq_self.2 ((congrArg (·.t j) (map_sumMap (O := O) (D := D) (C := C))).trans ((DirectSums.isSum_sumSol _).t j a))⟩)
theorem sumMap_sub_mem_tIdeal : (∀ r, sumMap O D C (C.constituentSubMap O _ r) - C.constituentSubMap O _ r ∈ tIdeal O D n {C.edge}) ∧
    (∀ r, sumMap O D C (C.other O _ r) - C.other O _ r ∈ tIdeal O D n {C.edge}) ∧ ∀ r, sumMap O D C (C.data₃ O _ r) - C.data₃ O _ r ∈ tIdeal O D n {C.edge} := by
  obtain ⟨d₀, d₁, d₂⟩ := C.data₃_comp (O := O) (D := D)
  refine ⟨fun r => ?_, fun r => ?_, DirectSums.data₃_sub _ _ _ ?_ ((DirectSums.prod_mono bot_le).trans (C.prod_le le_rfl)) (by rw [DirectSums.sumMap_sub (DirectSums.half₁ C), d₁])
    (by rw [DirectSums.sumMap_other, d₂]) fun v i => ?_⟩
  · rw [← AlgHom.comp_apply, DirectSums.sumMap_sub (DirectSums.half₁ C), sub_self]; exact zero_mem _
  · rw [← AlgHom.comp_apply, DirectSums.sumMap_other, sub_self]; exact zero_mem _
  · rw [DirectSums.pt, map_sumMap]; exact (DirectSums.isSum_sumSol _).t
  · rw [DirectSums.pt, map_sumMap, ← AlgHom.comp_apply, d₀]; exact (DirectSums.dat_co (.id O _) (.η v i)).symm
theorem DirectSums.summand_sum (h : DirectSums.Half C c k) : summand (sum C 𝔭) c k = summand 𝔭 c k := (Ideal.comap_comapₐ _ _).trans (by rw [DirectSums.sumMap_sub h])
theorem ends_le : ends₃ O C S ≤ ((zer D b {C.edge}).all O n S).comap (C.data₃ O D.K) := by
  refine sup_le ((DirectSums.prod_mono (Ideal.comap_mono (DirectSums.other_le (b := b)))).trans (C.prod_le (Ideal.span_le.2 ?_))) ?_
  · rintro _ ⟨j, a, rfl⟩; exact Ideal.mem_sup_right (Cond.Eqn.mem (.zero j a))
  · rw [Ideal.map_le_iff_le_comap, Ideal.comap_comapₐ, C.data₃_comp.1]
    exact fun r m => Ideal.mem_comap.2 (DirectSums.mem_of_pts fun _ _ _ _ _ _ l => (DirectSums.good l).ker (fixed_le (b := b) (Ideal.mem_sup_left (Ideal.mem_sup_left m))))

variable (e : C.k' = 0)
include e

theorem quotRep_apply {R : Type} [CommRing R] {f : 𝒰 O D.K n →+* R} (h : sols O n S ⊔ tIdeal O D n {C.edge} ≤ RingHom.ker f) (ψ : D.K.G →* R) (g) :
    quotRep C f ψ g = ψ g • (quot O C g).map f := DirectSums.quotRep_eq e h ψ g

variable (y : IsBase A 𝔶)
include y

theorem sums_smooth (b) : ∀ᶠ S in high A, ∀ 𝔰, Clear (C.c + b) 𝔶 S 𝔰 → SmoothAt (Algebra.ofId O _) ⊥ (sums O C (C.c + b) S) (sum C 𝔰) := by
  filter_upwards [high_le far_isLevel, high_le (y.summand (Summands₂.cut_le C)).eventually_isUnobstructed, high_le (y.summand (Summands₂.cut_le' C)).eventually_isUnobstructed] with S hS U₁ U₂ 𝔰 h
  obtain ⟨u, nu, hu⟩ := DirectSums.exists_res y hS.1 C
  have := h.prime
  refine DirectSums.smooth_of_parts hu inferInstance (sums_le_sum (h.zero_condition_all_le _)) (fun m => nu (h.le m)) fun c k H => ?_
  have U : IsUnobstructed₃ (summand 𝔶 c k) S := by obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := H; exacts [U₁, U₂]
  have l := (DirectSums.part_le H).trans (Ideal.comap_mono (h.zero_condition_all_le _))
  have l' : summand 𝔰 c k ≤ summand 𝔶 c k := Ideal.comap_mono h.le
  have V : (RankInduction₂.blk D (C.c + b)).Valid n := Cond.Std.valid (b := C.c + b) ⟨fun _ _ _ => rfl, fun _ => False.elim⟩
  have le := H.le
  have δ (v g i) : subMap O D.K n c k ((uS O D.K k).δ v g i) = (uS O D.K n).δ v g (sh c i) := congrArg (·.δ v g i) (map_subMap (O := O) le)
  rw [DirectSums.summand_sum H, ← FlaggedLoci.coef_neg (O := O) (𝔠 := DirectSums.part D (C.c + b) c) id]
  refine U.smoothAt ⟨⟨fun v i _ j _ => V.gap v (c + i) (by omega) (c + j) (by omega), fun _ => False.elim⟩, le_sup_right.trans (l.trans l')⟩
    ⟨inferInstance, l, l', fun v i j ne => ?_⟩
  simp only [Ideal.mem_comap, map_sub, map_mul, FlaggedLoci.map_epow, δ]
  exact h.avoids 1 v ((Summands₂.sh_inj le).ne ne)

theorem sums_twist (b) : ∀ᶠ S in high A, ∃ u ∉ sum C 𝔶, ∀ ψ ∈ S.homs O, (∀ v, Wild v → ∀ g ∈ Dec v, ψ g = 0) →
    ∃ d ∈ Tan (Ideal.Quotient.mkₐ O (sums O C b S)) (sums O C b S), ∀ g i l, d (quot O C g i l) = Ideal.Quotient.mk _ (ψ g • (u * quot O C g i l)) := by
  filter_upwards [high_le far_isLevel] with S hS
  obtain ⟨u, nu, hu⟩ := DirectSums.exists_res y hS.1 C
  refine ⟨u, nu, fun ψ m z => ?_⟩
  by_cases ne : sums O C b S = ⊤
  · have := Ideal.Quotient.subsingleton_iff.2 ne
    exact ⟨0, Submodule.zero_mem _, fun _ _ _ => Subsingleton.elim ..⟩
  have : IsCNL (𝒰 O D.K n ⧸ sums O C b S) := DirectSums.isCNL_quotient_of_all_le (𝔠 := RankInduction₂.blk D b) (S := S) le_sup_left ne
  have := DirectSums.res_quot (I := sums O C b S)
  obtain ⟨δ, hδ, T, -, -, st⟩ := exists_twist (n := C.k') m
  obtain ⟨d, hd, a, a'⟩ := DirectSums.exists_field hu (b := b) (DirectSums.le_ker_mk le_rfl) hδ (st _ fun v _ _ _ g a _ => z v.1 v.2 g a).1
  exact DirectSums.quot_tw e m.1 hδ T hd a a'

theorem sums_down (b) : ∀ᶠ S in high A, ∀ 𝔰 𝔮 J 𝔯, Clear (C.c + b) 𝔶 S 𝔰 → Btw (sums O C (C.c + b) S) 𝔮 (sum C 𝔰) → (p : 𝒰 O D.K n) ∉ 𝔮 →
    (∀ j : Fin n, j.1 ≠ C.edge → (uS O D.K n).t j ∉ 𝔮) → J = hecke ((blk D b).locus (summand 𝔶 C.c C.k) S) → IsNoetherianRing (𝕋 O D.K C.k ⧸ J) →
    Btw (ends₃ O C S ⊔ J.map (C.in₁ O _) ⊔ (fixed O n (C.c + b) S).map (C.in₀ O _)) 𝔯 (𝔮.comap (C.data₃ O _)) →
    ∃ 𝔮', Btw (sums O C (C.c + b) S) 𝔮' 𝔮 ∧ 𝔮'.comap (C.data₃ O _) = 𝔯 := by
  have le := Summands₂.cut_le C
  filter_upwards [high_le far_isLevel, high_le (y.summand le).eventually_isUnobstructed] with S hS (U : IsUnobstructed₃ _ S) 𝔰 𝔮 J 𝔯 h q ch t hJ N r
  subst hJ
  have := q.prime
  have P : DirectSums.part D (C.c + b) C.c = RankInduction₂.blk D b := congrArg DirectSums.wc (show _ = (RankInduction₂.blk D b).wt from funext₂ fun v i => Option.ext fun x => by
    rw [FlaggedLoci.blk_wt, FlaggedLoci.blk_wt, show (D.b + ↑(C.c + b) - ↑(C.c + i) : ℤ) = D.b + b - i by omega]
    exact and_congr_left' (and_congr_right' (by omega)))
  have a : (RankInduction₂.blk D b).At _ := U.at_of_std (b := b) ⟨fun _ _ _ => rfl, fun _ => False.elim⟩
  have w : Btw ((RankInduction₂.blk D b).all O _ S) (summand 𝔮 C.c C.k) (summand 𝔰 C.c C.k) :=
    ⟨inferInstance, by rw [← P]; exact (DirectSums.part_le (DirectSums.half₁ C)).trans (Ideal.comap_mono (zero_condition_all_le_sums.trans q.ge)),
      (Ideal.comap_mono q.le).trans (DirectSums.summand_sum (DirectSums.half₁ C)).le⟩
  have I := (h.summand le).inner ⟨w.1, (h.summand le).locus_le U a.1 w, w.3⟩ (by rwa [Ideal.mem_comap, map_natCast]) fun j => by
    rw [Ideal.mem_comap, show subMap O D.K n C.c C.k ((uS O D.K _).t j) = _ from (congrArg (·.t j) (map_subMap (O := O) (D := D) le)).trans (Summands₂.blockParameter_eq le ..)]
    exact t _ (by have := DirectSums.spec C; rw [Summands₂.ed_val_eq_add]; omega)
  obtain ⟨𝔮', a, l, l', c⟩ := ((DirectSums.base r.ge).smooth e q.prime q.ge r.le (by rw [P]; exact (U.nice a).ge)
    (Inner.smooth (y.summand le) hS.1 U (wt := (RankInduction₂.blk D b).wt) a (Y := (RankInduction₂.blk D b).locus _ S) rfl I).2).goingDown r.prime le_rfl r.le
  exact ⟨𝔮', ⟨a, le_sup_left.trans l, l'⟩, c⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃
