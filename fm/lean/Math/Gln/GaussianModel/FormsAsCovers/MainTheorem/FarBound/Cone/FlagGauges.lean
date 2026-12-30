import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.ApproximateSurjection
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.InvariantSubquotients

noncomputable section

namespace FormsAsCovers.Summit.Far.Cone

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Tiles Finset
open scoped ENNReal Pointwise

variable {K F Φ G ι : Type} [OpField K] [OpField F] [OpField Φ] [Consts K F] [Consts K Φ] {Λ : Degrees K Φ} {A : Subring Φ} {P : Lat Λ} {η e : ℝ}
  {Y Z Z' : Submodule P.V.R P.N} {x : G → Φ} {w : Word G}

set_option maxHeartbeats 400000

attribute [local irreducible] length

theorem between_sup (a : P.Between Z) (b : P.Between Z') : P.Between (Z ⊔ Z') := ⟨le_sup_of_le_left a.lo, sup_le a.hi b.hi, fun {_ x} m =>
  show Z ⊔ Z' ≤ (Z ⊔ Z').comap (P.φ x) from sup_le (fun _ k => Submodule.mem_sup_left (a.stable m _ k)) fun _ k => Submodule.mem_sup_right (b.stable m _ k)⟩

theorem between_inf (a : P.Between Z) (b : P.Between Z') : P.Between (Z ⊓ Z') := ⟨le_inf a.lo b.lo, inf_le_of_left_le a.hi, fun m _ k => ⟨a.stable m _ k.1, b.stable m _ k.2⟩⟩

theorem span_mono (l : Z ≤ Z') : P.span A Z ≤ P.span A Z' := Gauge.closure_mono _ (times_le.2 fun _ m _ k => mem_times m (l k))

variable (w P A x) in
abbrev Word.piece (Z Z' : Submodule P.V.R P.N) : ℝ := w.of (P.φ <| x ·) (P.span A Z) (P.span A Z')

variable (P A x η) in
structure IsTightWithSymbols : Prop extends P.Tight A η where
  tame : Λ.IsTame A
  kept ⦃Z : Submodule P.V.R P.N⦄ : P.Between Z → Kept (P.φ <| x ·) (P.span A Z)

variable (w P A x e) in
def Word.Adds : Prop := ∀ ⦃Y Z Z'⦄, P.Between Y → P.Between Z → P.Between Z' → Z' ≤ Z → Z ≤ Y → w.piece A P x Y Z + w.piece A P x Z Z' ≤ w.piece A P x Y Z' + e

theorem Word.Fits.map {M M' H : Type} [Mul M] [Mul M'] [FunLike H M M'] [MulHomClass H M M'] {x : G → M} (h : w.Fits x) (φ : H) : w.Fits (φ <| x ·) := fun m g n a => (h m g n a).map φ

namespace IsTightWithSymbols

variable (h : IsTightWithSymbols A P η x)
include h

theorem fin (a : Y ≤ P.span A P.hi) (b : P.span A P.lo ≤ Z) : length P.V Y Z ≠ ∞ := ne_top_of_le_ne_top (pair_ne (P.pair h.tame)) ((length P.V).mono a b)

theorem fin' (a : P.Between Y) (b : P.Between Z) : length P.V (P.span A Y) (P.span A Z) ≠ ∞ := h.fin (span_mono a.hi) (span_mono b.lo)

theorem inf_le (a : P.Between Y) (b : P.Between Z) : length P.V (P.span A Y ⊓ P.span A Z) (Y ⊓ Z ⊔ P.span A P.lo) ≤ .ofReal (3 * η) := by
  have : length P.V ((Y ⊔ P.span A P.lo) ⊓ (Z ⊔ P.span A P.lo)) (Y ⊓ Z ⊔ P.span A P.lo) ≤ .ofReal η := by
    rw [sup_comm Y, sup_inf_assoc_of_le _ le_sup_right, sup_comm, show Y ⊓ (Z ⊔ P.span A P.lo) = Y ⊓ (Z ⊔ P.hi ⊓ P.span A P.lo) by
      rw [inf_comm P.hi, ← sup_inf_assoc_of_le _ b.hi]; have := a.hi; order]
    refine (gauge_sups ..).trans ?_
    rw [Gauge.self, add_zero]; refine (gauge_infs ..).trans ?_
    simpa [sup_comm Z] using ((length P.V).anti_right b.lo).trans h.ker
  refine (((length P.V).triangle ..).trans (add_le_add ((gauge_infs ..).trans (add_le_add (h.coker a) (h.coker b))) this)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by simp), ENNReal.ofReal_ofNat]; ring

variable (fits : w.Fits x)
include fits

theorem sub_mem (a : P.Between Y) (b : P.Between Z) (c : P.Between Z') (k : Z' ≤ Z) (l : Z ≤ Y) :
    w.piece A P x Y Z' - w.piece A P x Y Z ∈ Set.Icc 0 (w.piece A P x Z Z') := by
  simpa only [inf_of_le_right (span_mono l)] using (fits.map P.φ).sub_mem (h.kept a) (h.kept c) (h.fin' a c) (h.kept b) (span_mono k)

theorem adds (le : ∀ Z : ℕ → _, Monotone Z → (∀ i, P.Between (Z i)) → ∑ i ∈ range 4, w.piece A P x (Z (i + 1)) (Z i) ≤ w.piece A P x P.hi P.lo + e) : w.Adds A P e x :=
  fun Y Z Z' a b c k l => by
    have := le (fun | 0 => P.lo | 1 => Z' | 2 => Z | 3 => Y | _ => P.hi) (monotone_nat_of_le_succ fun | 0 => c.lo | 1 => k | 2 => l | 3 => a.hi | _ + 4 => le_rfl)
      fun | 0 => P.between_lo | 1 => c | 2 => b | 3 => a | _ + 4 => P.between_hi
    simp only [sum_range_succ, sum_range_zero] at this
    linarith [(h.sub_mem fits P.between_hi a P.between_lo a.lo a.hi).2, (h.sub_mem fits a c P.between_lo c.lo (k.trans l)).2]

theorem modular (adds : w.Adds A P e x) (a : P.Between Y) (b : P.Between Z) : letI F := w.piece A P x P.hi; |F (Y ⊔ Z) + F (Y ⊓ Z) - F Y - F Z| ≤ e + w.cost * (3 * η) := by
  have s := between_sup a b; have i := between_inf a b; have t := P.between_hi
  have up := (fits.map P.φ).le_of_le (h.kept a) (h.kept i) (h.fin' a i) (h.kept s) (h.kept b) (span_mono le_sup_left) (span_mono inf_le_right) (span_mono le_sup_right)
  have same := (fits.map P.φ).le_of_onto (h.kept a) (h.kept b) (h.fin' a b) (h.kept s) (h.kept b) (span_mono le_sup_left) le_rfl (P.span_sup ..)
  have down := ((fits.map P.φ).sub_mem (h.kept a) (h.kept i) (h.fin' a i) (h.kept b) (span_mono inf_le_right)).2.trans ((fits.map P.φ).mem.2.trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_le_of_le_ofReal (by linarith [h.nonneg]) ((Gauge.anti_right _ (sup_le le_word (span_mono i.lo))).trans (h.inf_le a b))) w.cost_gauge_bound_nonneg))
  replace same := same.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos w.cost_gauge_bound_nonneg
    (sub_nonpos.2 (ENNReal.toReal_mono (h.fin' s b) (Gauge.mono_left _ (span_mono (A := A) le_sup_left))))))
  rw [Gauge.real, P.span_sup, ENNReal.toReal_zero] at up
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [adds t s b le_sup_right s.hi, adds t a i inf_le_left a.hi, (h.sub_mem fits t s b le_sup_right s.hi).2, (h.sub_mem fits t a i inf_le_left a.hi).2,
    mul_nonneg w.cost_gauge_bound_nonneg h.nonneg]

theorem piece_le (a : P.Between Y) (b : P.Between Z) : w.piece A P x Y Z ≤ w.cost * ((length P.V).real Y Z + η) := by
  refine (fits.map P.φ).mem.2.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg h.nonneg) ?_) w.cost_gauge_bound_nonneg)
  rw [add_comm, ENNReal.ofReal_add h.nonneg (by exact ENNReal.toReal_nonneg), Gauge.real, ENNReal.ofReal_toReal (ne_top_of_le_ne_top (pair_ne P.base) ((length P.V).mono a.hi b.lo))]
  exact ((length P.V).triangle ..).trans (add_le_add (h.coker a) ((gauge_sup_le (span_mono b.lo)).trans (Gauge.anti_right _ le_word)))

theorem piece_map {θ : Module.End P.V.R P.N} (c : ∀ a, Commute θ (P.φ a)) (a : P.Between Y) (b : P.Between Z) (k : P.hi ≤ P.hi.comap θ) (l : Y ≤ Z.comap θ)
    (onto : P.hi ≤ P.hi.map θ ⊔ Z) : w.piece A P x P.hi Z ≤ w.piece A P x P.hi Y := by
  have eq (Y) : times P.φ A (Submodule.map θ Y) = (times P.φ A Y).map θ := by simp only [times, Submodule.map_iSup, ← Submodule.map_comp, ← Module.End.mul_eq_comp, (c _).eq]
  have takes {Y Z} (l : Y ≤ Submodule.comap θ Z) : P.span A Y ≤ (P.span A Z).comap θ :=
    closure_le_comap (Gauge.eq_zero _ ((eq Y).ge.trans (times_le.2 fun _ m _ k => mem_times m (Submodule.map_le_iff_le_comap.2 l k))))
  have := (fits.map P.φ).le_of_map (h.kept P.between_hi) (h.kept a) (h.fin' P.between_hi a) (fun _ => c _) (h.kept P.between_hi) (h.kept b) (takes k) (takes l) (span_mono b.hi)
  rwa [Gauge.real, show length P.V (P.span A P.hi) ((P.span A P.hi).map θ ⊔ P.span A Z) = 0 from (Gauge.closure_left ..).trans (Gauge.eq_zero _ ((times_le.2 fun _ m _ k => mem_times m (onto k)).trans (times_sup.trans_le
    (sup_le_sup ((eq _).trans_le (Submodule.map_mono (Gauge.le_closure ..))) (Gauge.le_closure ..))))), ENNReal.toReal_zero, mul_zero, add_zero] at this

end IsTightWithSymbols

theorem exists_mean [Fintype ι] [Nonempty ι] {w : ι → Word G} {x : ι → G → Φ} {A : ι → Subring Φ} {C ε m : ℝ} (C0 : 0 < C) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (m0 : 0 < m)
    (len : P.base.space.len ≤ m) (h : ∀ i, IsTightWithSymbols (A i) P (ε ^ 3 * m / 6) (x i) ∧ (w i).Fits (x i) ∧ (w i).cost ≤ C ∧ (w i).Adds (A i) P (C * (ε ^ 3 * m / 2)) (x i))
    {ξ : Module.End P.V.R P.N} (comm : ∀ a, Commute ξ (P.φ a)) (keeps : ξ ∈ P.base.ring) (nil : IsNilpotent (P.base.act ξ)) (a : P.Between Y) (b : P.Between Z) (le : Z ≤ Y) :
    ∃ n > 0, ∃ U W : Fin n → Submodule P.V.R P.N, (∀ j, W j ≤ U j ∧ ∀ Z ∈ ({U j, W j} : Set _), P.Between Z ∧ Z ≤ Z.comap ξ) ∧
      ∀ i, |∑ j, ((w i).piece (A i) P (x i) (U j) (W j) - (w i).piece (A i) P (x i) Y Z)| ≤ n * (C * (181 * Fintype.card ι * (ε * m))) := by
  let X := P.base.ops fun a : Σ c, Λ.sec c => P.φ a.2
  let ρ : P.base.ring →+* Module.End P.V.R X.M := ⟨⟨⟨(P.base.act ·), Pair.act_one⟩, fun a b => Pair.act_mul a.2 b.2⟩, Pair.act_zero, fun a b => Pair.act_add a.2 b.2⟩
  let S := Subring.centralizer (Set.range P.φ ∪ {ξ}) |>.comap P.base.ring.subtype
  have on {θ} (m : θ ∈ P.base.ring) {U W} (l : U ≤ Submodule.comap (P.base.act θ) W) : P.base.preimage U ≤ (P.base.preimage W).comap θ := by
    rintro _ ⟨v, k, rfl⟩; exact ⟨⟨_, m.1 _ v.2⟩, (congrArg (· ∈ W) (Pair.act_cls m v)).mp (l k), rfl⟩
  have ring {c a} (m : a ∈ Λ.sec c) : P.φ a ∈ P.base.ring := ⟨P.between_hi.stable m, P.stable m⟩
  have up {U} (u : U ∈ submodules X) : P.Between (P.base.preimage U) := ⟨P.base.le_preimage P.le _, Submodule.map_subtype_le .., fun m => on (ring m) (u ⟨_, _, m⟩)⟩
  have down {Z} (z : P.Between Z) : P.base.image Z ∈ submodules X ∧ P.base.preimage (P.base.image Z) = Z :=
    ⟨fun g _ ⟨v, k, e⟩ => ⟨_, z.stable g.2.2 _ k, e ▸ (Pair.act_cls (ring g.2.2) v).symm⟩, le_antisymm (fun _ ⟨v, ⟨u, k, e⟩, q⟩ =>
      q ▸ (Z.sub_mem_iff_right k).1 (z.lo ((P.base.cls_eq_zero (v := u - v)).1 (by rw [map_sub, e, sub_self])))) fun v k => ⟨⟨v, z.hi k⟩, ⟨_, k, rfl⟩, rfl⟩⟩
  have cube := mul_le_mul_of_nonneg_right (pow_le_of_le_one ε0.le ε1 three_ne_zero) m0.le
  have mem : ⟨ξ, keeps⟩ ∈ S := by rintro _ (⟨a, rfl⟩ | rfl); exacts [(comm a).symm, rfl]
  let 𝔞 := S.toAddSubmonoid.map ((AddMonoidHom.mulLeft (P.base.act ξ)).comp ρ.toAddMonoidHom)
  have shifts : AreShifts X 𝔞 (P.base.act ξ) := ⟨Set.forall_mem_image.2 fun θ m => Ops.isHom_iff.2 fun g _ =>
    (Pair.commute (comm _)).mul_left (Pair.commute (m _ (.inl ⟨_, rfl⟩)).symm), Set.forall_mem_image.2 fun θ m => (Pair.commute (m _ (.inr rfl))).isNilpotent_mul_right nil,
    fun n => ⟨_, S.pow_mem mem n, (congrArg (P.base.act ξ * ·) (map_pow ρ ..)).trans (pow_succ' ..).symm⟩⟩
  obtain ⟨n, pos, p, near⟩ := shifts.exists_mean ε0 ε1 m0 len (down b).1 (down a).1 (Submodule.map_mono (Submodule.comap_mono le))
    (F := fun i U => (w i).piece (A i) P (x i) P.hi (P.base.preimage U) / C) fun i => by
      obtain ⟨h, fits, cost, adds⟩ := h i
      refine ⟨fun U u W v => ?_, fun U u W v l => ?_, fun c k U u => congrArg (· / C) ?_⟩
      · simp only [← add_div, ← sub_div, abs_div, abs_of_pos C0, div_le_iff₀' C0]
        rw [show P.base.preimage (U ⊔ W) = P.base.preimage U ⊔ P.base.preimage W by
          simp only [Pair.preimage, ← Submodule.map_sup]; congr 1
          rw [← Submodule.map_sup_comap_of_surjective P.base.cls_surjective, Submodule.comap_map_eq_self (le_sup_of_le_left (LinearMap.ker_le_comap _))],
          show P.base.preimage (U ⊓ W) = P.base.preimage U ⊓ P.base.preimage W by rw [Pair.preimage, Submodule.comap_inf, Submodule.map_inf _ (Submodule.injective_subtype _)]; rfl]
        linarith [h.modular fits adds (up u) (up v), mul_le_mul_of_nonneg_right cost h.nonneg]
      · have s := h.sub_mem fits P.between_hi (up v) (up u) (Submodule.map_mono (Submodule.comap_mono l)) (up v).hi
        rw [← sub_div, abs_of_nonneg (div_nonneg s.1 C0.le), div_le_iff₀' C0]
        refine s.2.trans ((h.piece_le fits (up v) (up u)).trans (mul_le_mul cost (add_le_add ?_ (by linarith [h.nonneg])) (add_nonneg ENNReal.toReal_nonneg h.nonneg) C0.le))
        rw [Gauge.real, ← P.base.length_image (up v).hi, Pair.image_preimage]; exact (real_eq_dim _ W U).trans_le (by rw [sup_of_le_left l])
      have key {θ} (m : θ ∈ S) (onto : Function.Surjective (ρ θ)) {U W} (u : U ∈ submodules X) (v : W ∈ submodules X) (l : U ≤ W.comap (ρ θ)) :=
        h.piece_map fits (θ := θ) (fun a => (m _ (.inl ⟨a, rfl⟩)).symm) (up u) (up v) θ.2.1 (on θ.2 l) fun z k => by
          obtain ⟨y, e⟩ := onto.comp P.base.cls_surjective (P.base.cls ⟨z, k⟩)
          exact Submodule.mem_sup.2 ⟨_, ⟨y, y.2, rfl⟩, _, (up v).lo (P.base.cls_eq_zero.1 ((map_sub ..).trans (sub_eq_zero.2 (e.symm.trans (Pair.act_cls θ.2 y))))), add_sub_cancel ..⟩
      have v := map_mem (a := 1 + c) (fun g _ v => by simp [shifts.hom c k g trivial]) u
      obtain ⟨n, zero⟩ := (shifts.nil c k).neg; have inv := geom_sum_mul_neg (-c) n; have onto := ((Module.End.isUnit_iff _).1 (shifts.nil c k).isUnit_one_add).2
      obtain ⟨θ, m, rfl⟩ : c ∈ S.map ρ := let ⟨θ, m, e⟩ := k; ⟨_, S.mul_mem mem m, (map_mul ..).trans e⟩
      replace inv : Function.LeftInverse (ρ (∑ i ∈ range n, (-θ) ^ i)) (1 + ρ θ : Module.End _ _) := fun v => by
        rw [zero, sub_zero, sub_neg_eq_add] at inv; simp only [map_sum, map_pow, map_neg]; exact LinearMap.congr_fun inv v
      exact (key (S.add_mem S.one_mem m) (by rwa [map_add, map_one]) u v (by rw [map_add, map_one]; exact Submodule.le_comap_map ..)).antisymm
        (key (sum_mem fun i _ => pow_mem (neg_mem m) i) inv.surjective v u (Submodule.map_le_iff_le_comap.2 fun v => (congrArg (· ∈ U) (inv v)).mpr))
  refine ⟨n, pos, fun j => P.base.preimage (p j).1.2, fun j => P.base.preimage (p j).1.1, fun j => ⟨Submodule.map_mono (Submodule.comap_mono (p j).2.1), ?_⟩, fun i => ?_⟩
  · rintro _ (rfl | rfl); exacts [(p j).2.2.2.imp up (on keeps), (p j).2.2.1.imp up (on keeps)]
  obtain ⟨h, fits, -, adds⟩ := h i
  replace near := near i
  simp only [(down a).2, (down b).2, ← sub_div, ← sum_div, abs_div, abs_of_pos C0, div_le_iff₀' C0] at near
  have two {Y Z} (a : P.Between Y) (b l) := And.intro (adds P.between_hi a (Z' := Z) b l a.hi) (h.sub_mem fits P.between_hi a b l a.hi).2
  refine (sub_le_iff_le_add.1 (abs_sub_abs_le_abs_sub ..)).trans ((add_le_add (show _ ≤ ∑ _ : Fin n, C * (ε * m) from ?_) near).trans ?_)
  · rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [two a b le, two (up (p j).2.2.2.1) (up (p j).2.2.1.1) (Submodule.map_mono (Submodule.comap_mono (p j).2.1)), mul_le_mul_of_nonneg_left cube C0.le, mul_nonneg C0.le h.nonneg]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [le_mul_of_one_le_right (by positivity : 0 ≤ n * (C * (ε * m))) (Nat.one_le_cast.2 (Fintype.card_pos (α := ι)))]

end FormsAsCovers.Summit.Far.Cone
