import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.SplittingUniqueness.TrivialStepRank
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.SplittingUniqueness.Gluing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.InversePoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.HomologyLemmas

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V]
def hbT (R : Pt p V → Pt p V → Prop) : Prop := HoldsOffThinSet fun Ψ : Pt p (V × V) => R (Ψ.comp (.inl _ _)) (Ψ.comp (.inr _ _))
theorem one_mem_finiteOrderCharacters : (1 : Pt p V) ∈ FiniteOrderCharacters₂ p V := IsLocallyConstant.const 1
theorem continuous_character_coprod₂ {ψ χ : Pt p V} (a : Continuous ψ) (b : Continuous χ) : Continuous (ψ.coprod χ) := (a.comp continuous_fst).mul (b.comp continuous_snd)
theorem continuous_character_comp_inl_inr {Ψ : Pt p (V × V)} (a : Continuous Ψ) : Continuous (Ψ.comp (.inl _ _)) ∧ Continuous (Ψ.comp (.inr _ _)) := ⟨a.comp (.prodMk_left 1), a.comp (.prodMk_right 1)⟩
theorem yk_eq_self_of_not_le {N : Set (V → V)} {ψ : Pt p V} {C : Submodule ℂ_[p] (V → ℂ_[p])} [FiniteDimensional ℂ_[p] C] (s : IsStableCocycleSubmodule N ψ C) (h : ∀ S', IsSimpleStep₃ N ψ S' C → ¬ yk N ψ C ≤ S') : yk N ψ C = C := by
  have l : yk N ψ C ≤ C := sup_le s.1 (span_le.2 (by rintro _ ⟨k, m, c, n, rfl⟩; exact sub_mem (s.2.2 k m c n) n))
  exact by_contra fun n => let ⟨S, a, b⟩ := exists_cn_ge_of_lt (st_of_yk_le s le_rfl l) s (l.lt_of_ne n); h S b a
omit [TopologicalSpace V] in
theorem finrank_coboundaries_eq_one₃ {ψ : Pt p V} (n : ψ ≠ 1) : finrank ℂ_[p] (TwistedCoboundaries ψ) = 1 := finrank_span_singleton fun o => n (MonoidHom.ext fun y => sub_eq_zero.1 (congrFun o y))
variable [IsTopologicalGroup V] [CompactSpace V] (f : HasFreeFiniteRankHomology p (V × V)) {R : Pt p V → Pt p V → Prop} {P : Pt p V → Prop}
include f
theorem hbT_of_th_left (h : HoldsOffThinSet P) : hbT fun ψ _ => P ψ := th_pullback_of_surjective f (fun y => (y, 1)) one_mem_finiteOrderCharacters (by fun_prop) (fun _ _ => (mul_one _).symm) (fun ψ c => ⟨ψ.coprod 1, continuous_character_coprod₂ c continuous_const, by simp⟩) h
theorem hbT_of_th_mul (h : HoldsOffThinSet P) : hbT fun ψ χ => P (ψ * χ) := th_pullback_of_surjective f (fun y => (y, y)) one_mem_finiteOrderCharacters (by fun_prop) (fun _ _ => by simp [← map_mul]) (fun ψ c => ⟨ψ.coprod 1, continuous_character_coprod₂ c continuous_const, by simp⟩) h
theorem hbT_swap (h : hbT R) : hbT fun ψ χ => R χ ψ := by
  simpa only [hbT, MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr] using th_pullback_of_surjective f Prod.swap (ω := fun Ψ => (Ψ.comp (.inr _ _)).coprod (Ψ.comp (.inl _ _))) one_mem_finiteOrderCharacters continuous_swap
    (fun _ ⟨_, _⟩ => by simp [← map_mul]) (fun Ψ c => ⟨(Ψ.comp (.inr _ _)).coprod (Ψ.comp (.inl _ _)), continuous_character_coprod₂ (continuous_character_comp_inl_inr c).2 (continuous_character_comp_inl_inr c).1, by simp⟩) h
theorem cocycleOrthogonal_to (h : hbT R) : hbT fun ψ χ => R (hbI (ψ * χ)) ψ := by
  simpa only [hbT, MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr] using th_pullback_of_surjective f (fun y : V × V => (y.1⁻¹ * y.2, y.1⁻¹)) (ω := fun Ψ => (hbI (Ψ.comp (.inl _ _) * Ψ.comp (.inr _ _))).coprod (Ψ.comp (.inl _ _))) one_mem_finiteOrderCharacters (by fun_prop)
    (fun Ψ ⟨a, b⟩ => show Ψ (a⁻¹, 1) * Ψ (1, a⁻¹) * Ψ (b, 1) = Ψ _ * 1 by simp [← map_mul]) (fun Ψ c => ⟨(Ψ.comp (.inr _ _)).coprod (hbI (Ψ.comp (.inl _ _) * Ψ.comp (.inr _ _))), continuous_character_coprod₂ (continuous_character_comp_inl_inr c).2 (continuous_hbI ((continuous_character_comp_inl_inr c).1.mul (continuous_character_comp_inl_inr c).2)), by
      rw [MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr, show hbI (Ψ.comp (.inr _ _) * hbI _) = Ψ.comp (.inl _ _) from MonoidHom.ext fun y => by simp [hbI_apply, hb_ne], MonoidHom.coprod_unique]⟩) h
end
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {G K : Subgroup (MulAut Q)} {U O : Subgroup Q}
theorem exists_of_eventually_deep {R} (h : HoldsForDeepGroups p G U R) : ∃ N, R N := let ⟨O, d, c, h⟩ := h; ⟨_, h O le_rfl d le_rfl c⟩
omit [TopologicalSpace Q] in
theorem commutator_self_le : ⁅K, K⁆ ≤ K := Subgroup.commutator_le.2 fun _ a _ b => mul_mem (mul_mem (mul_mem a b) (inv_mem a)) (inv_mem b)
variable [IsTopologicalGroup Q]
theorem stepClass_of_open_le (l : O ≤ U) (o : IsOpen (O : Set Q)) {N} {ψ : Pt p O} {S' S} (h : R2' U N ψ S' S) : R2' O N ψ S' S := by
  obtain ⟨a, b, c, d, h⟩ := h
  obtain ⟨a', c', e⟩ := exists_extension_of_additive_on_open o (fun y : O => a y) (c.1.comp continuous_subtype_val) fun s t => c.2.2 _ (l s.2) _ (l t.2)
  obtain ⟨b', d', f⟩ := exists_extension_of_additive_on_open o (fun y : O => b y) (d.1.comp continuous_subtype_val) fun s t => d.2.2 _ (l s.2) _ (l t.2)
  exact ⟨a', b', c', d', fun s t k => h s t (by convert k using 1; ext y; simp [e, f])⟩
theorem exists_ho_eq_restrict_cocycle (o : IsOpen (O : Set Q)) (h : O ≤ U) {ζ : Pt p U} (z : ∀ y, ζ (Subgroup.inclusion h y) = 1) {c} (m : c ∈ ContinuousTwistedCocycles ζ) : ∃ l, IsZeroExtendedHom O l ∧ ∀ y : O, l y = c (Subgroup.inclusion h y) :=
  exists_extension_of_additive_on_open o (fun y => c (Subgroup.inclusion h y)) ((mem_Zc_iff_continuous_cocycle.1 m).1.comp (continuous_subtype_val.subtype_mk _)) fun s t => by rw [map_mul, (mem_Zc_iff_continuous_cocycle.1 m).2, z, one_mul]
theorem comp_sub_mem_coboundaries_of_homologyTrivial {ζ : Pt p U} (o : IsOpen (ζ.ker.map U.subtype : Set Q)) (l : K ≤ HomologyTrivialStabilizer p G (ζ.ker.map U.subtype)) (s : IsStableCocycleSubmodule (rs K U) ζ (ContinuousTwistedCocycles ζ)) (n : ζ ≠ 1) {k} (m : k ∈ rs K U) {c} (z : c ∈ ContinuousTwistedCocycles ζ) : c ∘ k - c ∈ TwistedCoboundaries ζ := by
  have d := (mem_Zc_iff_continuous_cocycle.1 (sub_mem (s.2.2 k m c z) z)).2
  obtain ⟨κ, m, e⟩ := m
  obtain ⟨f, f1, f2⟩ := exists_ho_eq_restrict_cocycle o (Subgroup.map_subtype_le _) (by rintro ⟨_, y, a, rfl⟩; exact a) z
  have v : ∀ y, ζ y = 1 → (c ∘ k - c) y = 0 := fun y a => sub_eq_zero.2 (by
    have := congrFun ((mem_nn_iff.1 (l m)).2.2 f f1) y
    rw [Function.comp, ← e] at this
    exact (f2 ⟨k y, e y ▸ ((mem_nn_iff.1 (l m)).2.1 _).2 ⟨y, a, rfl⟩⟩).symm.trans (this.trans (f2 ⟨y, y, a, rfl⟩)))
  generalize c ∘ k - c = w at *
  obtain ⟨t, a⟩ := not_forall.1 fun o => n (MonoidHom.ext o)
  refine mem_bc_iff_smul.2 ⟨w t / (ζ t - 1), funext fun y => ?_⟩
  have := d (t * y) ((t * y)⁻¹ * (y * t))
  rw [mul_inv_cancel_left, v ((t * y)⁻¹ * (y * t)) (by rw [map_mul, map_inv, map_mul, map_mul, mul_comm (ζ y), inv_mul_cancel₀ (mul_ne_zero (hb_ne ζ t) (hb_ne ζ y))]), d, d] at this
  show w t / (ζ t - 1) * (ζ y - 1) = w y
  rw [div_mul_eq_mul_div, div_eq_iff (show ζ t - 1 ≠ 0 from sub_ne_zero.2 a)]
  linear_combination this
end
theorem general_point_and_pq_zc_eq_bc (bf : BoundedFunctionRingProperties) (kp : PrimitivesFromValuesAndPairing) : ForAllGroupsAndSublayers fun p _ _ _ _ _ _ _ U => HasFreeFiniteRankHomology p U ∧ HasFreeFiniteRankHomology p (U × U) ∧ IsDomain (Br p U) ∧ IsDomain (Br p (U × U)) ∧ HoldsOffThinSet (fun ψ : Pt p U => ψ ≠ 1) ∧ (∀ R : Pt p U → Prop, HoldsOffThinSet R → HoldsAtGeneralFiniteOrderPoints R) ∧
    (∃ ψ : Pt p U, IsGenericPointOf Set.univ ψ) ∧ ∀ α β : Pt p U, Continuous α → Continuous β → α * β = 1 → pq β (ContinuousTwistedCocycles α) = TwistedCoboundaries β := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 U le o
  obtain ⟨f1, f2, -⟩ := kf_holds p Q g a b G₀ p2 hQ h3 h4 h5 U U o o
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5 U o
  obtain ⟨_, _, v1, v2, v3, v4⟩ := ub_of_uv hQ u
  obtain ⟨-, b1, b2, -⟩ := bf p U _ x χ v1 v2 v3 v4
  obtain ⟨_, -, k⟩ := kp p Q g a b G₀ p2 hQ h3 h4 h5 U h x χ (U × U) u f2 ((uc p _).comp (.inl _ _)) ((uc p _).comp (.inr _ _)) ⟨fun y => (y, 1), 1, by fun_prop, one_mem_finiteOrderCharacters, fun _ _ => (mul_one _).symm⟩
    ⟨fun y => (1, y), 1, by fun_prop, one_mem_finiteOrderCharacters, fun _ _ => (mul_one _).symm⟩
  exact ⟨f1, f2, (boundedRingNoetherianFactorial_holds p _ f1).2.1.1, (boundedRingNoetherianFactorial_holds p _ f2).2.1.1, th_of_eval_ne_zero hQ u (mvPowerSeries_X_ne_zero (.inl ⟨0, zero_lt_two.trans_le u.2.1.1⟩)) fun _ _ => comp_ne_one_of_eval_X_ne_zero u, b1, b2,
    fun α β c d e => ((k ⟨α.coprod β, continuous_character_coprod₂ c d⟩ α β (α.coprod_comp_inl β).symm (α.coprod_comp_inr β).symm).2 e).1⟩
theorem splitting_unique_mod_part (bf : BoundedFunctionRingProperties) (kp : PrimitivesFromValuesAndPairing) (un : SpansStabiliseUniformly) (yk' : YK') (ul : CommonConstituentsAreRare) : ForAllGroupsAndSublayers fun p _ _ _ _ _ G _ U => ∀ (X : Fa p U) r, IsRationalStableFamily G X → Tm G X → HoldsOffThinSet (fun ψ => finrank ℂ_[p] (X ψ) = r + 1) →
    HoldsForDeepGroups p G U fun N => hbT fun ψ χ => HasUniqueSplitting N ψ χ (X ψ) (TwistedCoboundaries χ) (X χ) (X (ψ * χ)) := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 U le o X r ra tm rk
  have au : ∀ {T}, ForAllGroupsAndSublayers T → T p Q κ.range U₀ U := fun h => h p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le o
  obtain ⟨f1, f2, _, _, n1, tg, -⟩ := au (general_point_and_pq_zc_eq_bc bf kp)
  obtain ⟨k1, k2⟩ := au eventually_commutator_of_eventually
  have := f1.1
  obtain ⟨N₀, ⟨dj, -⟩, lN, s0, t0⟩ := exists_of_eventually_deep (ev_and₂ (au ul) (ev_and₂ (au un) (ev_and₂ ra.2 tm)))
  have gd := Th_and_of_isDomain n1 rk
  obtain ⟨ζ, z, dj, z1, z2⟩ := exists_finiteOrderCharacter_and dj (tg _ gd)
  have zc := z.continuous
  have oz : IsOpen (ζ.ker.map U.subtype : Set Q) := o.isOpenMap_subtype_val _ (z {1})
  refine ev_mono₃ (ev_and₂ (k2 _ ((Subgroup.map_subtype_le _).trans le) oz _ ra.2) (ev_and₂ lN ra.2)) ?_
  rintro _ ⟨⟨K, l, rfl, s⟩, lN, s1⟩
  have H := k1 _ (commutator_self_le.trans (l.trans inf_le_left))
  obtain ⟨χ, -, c, dj, lN, t0, ⟨c1, c2⟩, c3, c4⟩ := exists_point_of_holdsOffThinSubset (Th_and_of_isDomain dj (Th_and_of_isDomain (lN Bool (cond · 1 ζ) (by rintro (_ | _); exacts [z, one_mem_finiteOrderCharacters])) (Th_and_of_isDomain t0 (Th_and_of_isDomain gd
    (th_pullback_of_surjective f1 id (ω := (· * ζ)) z continuous_id (fun _ _ => rfl) (fun ψ c => ⟨ψ * hbI ζ, c.mul (continuous_hbI zc), by simp only [mul_assoc, mul_comm (hbI ζ), mul_hbI_eq_one, mul_one]⟩) gd)))))
  rw [mul_comm] at dj c3 c4
  have F : ∀ ψ χ : Pt p U, (ψ ≠ 1 ∧ finrank ℂ_[p] (X ψ) = r + 1) ∧ (χ ≠ 1 ∧ finrank ℂ_[p] (X χ) = r + 1) ∧ ψ * χ ≠ 1 ∧ finrank ℂ_[p] (X (ψ * χ)) = r + 1 → ψ ≠ 1 ∧ χ ≠ 1 ∧ ψ * χ ≠ 1 ∧ finrank ℂ_[p] (X ψ) = r + 1 ∧
      finrank ℂ_[p] (TwistedCoboundaries χ) = 1 ∧ finrank ℂ_[p] (X χ) = r + 1 ∧ finrank ℂ_[p] (X (ψ * χ)) = r + 1 := fun ψ χ h => ⟨h.1.1, h.2.1.1, h.2.2.1, h.1.2, finrank_coboundaries_eq_one₃ h.2.1.1, h.2.1.2, h.2.2.2⟩
  obtain ⟨φ, m, n, w⟩ := ((au yk' U U U le_rfl le_rfl le_rfl K (·.comp (.inl _ _)) (·.comp (.inl _ _)) (·.comp (.inr _ _)) (fun Ψ => X (Ψ.comp (.inl _ _))) (fun Ψ => X (Ψ.comp (.inl _ _))) (fun Ψ => TwistedCoboundaries (Ψ.comp (.inr _ _)))
    (fun Ψ => X (Ψ.comp (.inr _ _))) (fun Ψ => X (Ψ.comp (.inl _ _) * Ψ.comp (.inr _ _))) ![r + 1, 1, r + 1, r + 1] _ _ _ (le_inf (l.trans inf_le_left) (l.trans inf_le_left))
    (fun Ψ => ⟨fun _ => rfl, fun _ => rfl, MonoidHom.ext fun _ => rfl, (Submodule.map_id _).symm, .rfl, .rfl, .rfl⟩) (sb_pullback_of_sat f2 (fun y => (y, 1)) one_mem_finiteOrderCharacters (by fun_prop) (fun _ _ => (mul_one _).symm) ra.1 s)
    ⟨∅, nofun, fun Ψ c => ⟨by simp, st_bc_of_hbN (k1 _ (l.trans inf_le_left)) (continuous_character_comp_inl_inr c).2⟩⟩ (sb_pullback_of_sat f2 (fun y => (1, y)) one_mem_finiteOrderCharacters (by fun_prop) (fun _ _ => (mul_one _).symm) ra.1 s)
    (sb_pullback_of_sat f2 (fun y => (y, y)) one_mem_finiteOrderCharacters (by fun_prop) (fun _ _ => by simp [← map_mul]) ra.1 s) (fun Ψ => le_sup_left.trans (congrFun ra.1 _).le)
    (holdsOffThinSubset_mono (Th_and_of_isDomain (hbT_of_th_left f2 gd) (Th_and_of_isDomain (hbT_swap f2 (hbT_of_th_left f2 gd)) (hbT_of_th_mul f2 gd))) fun Ψ _ _ h => by have q := F _ _ h; exact ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, Fin.forall_fin_succ.2 ⟨q.2.2.2.2.1, Fin.forall_fin_two.2 q.2.2.2.2.2⟩⟩)).2 (ζ.coprod χ) (continuous_character_coprod₂ zc c)
    (by
      have q := F ((ζ.coprod χ).comp (.inl _ _)) ((ζ.coprod χ).comp (.inr _ _)) (by rw [MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr]; exact ⟨⟨z1, z2⟩, ⟨c1, c2⟩, c3, c4⟩)
      exact ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, Fin.forall_fin_succ.2 ⟨q.2.2.2.2.1, Fin.forall_fin_two.2 q.2.2.2.2.2⟩⟩)).1 (by
      simp only [MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr]
      intro S B e h v m w n
      have : FiniteDimensional ℂ_[p] (X χ) := .of_finrank_pos (by omega)
      have sD := s0 (ζ * χ) (zc.mul c)
      have z0 : ∀ w ∈ TwistedCoboundaries χ, S v w = 0 := fun w n => (h v m w ((s0 χ c).1 n)).2.1 (.inr n)
      rw [e]
      refine ⟨le_comap_of_equivariant_mod (s0 χ c) sD t0 dj (S v) (fun w n => (h v m w n).1) (fun w n => z0 w n ▸ zero_mem _) (fun w n k i => ?_) n, by split_ifs with q; exacts [z0 w q ▸ zero_mem _, trivial]⟩
      obtain ⟨β, β1, β2⟩ := lN k i
      have a1 := β2 true w
      have a2 := β2 false (S v w)
      simp only [cond, one_mul, mul_comm χ] at a1 a2
      convert sub_mem (map_sum_smul_comp_sub_mem (D := X (ζ * χ)) (T := S v) (c := w) (fun j i => ?_) β1) (sD.1 (a2 (h v m w n).1)) using 1
      · rw [sub_eq_zero.1 ((map_sub ..).symm.trans (z0 _ (a1 ((s0 χ c).2.1 n))))]; abel
      have q := comp_sub_mem_coboundaries_of_homologyTrivial oz (commutator_self_le.trans (l.trans inf_le_right)) (stable_cocycles_of_characterPreserving H zc) z1 i ((s0 ζ zc).2.1 m)
      have := (h _ ((s0 ζ zc).1 q) _ ((s1 χ c).2.2 j i w n)).2.1 (.inl q)
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
      exact this ▸ ((e w).le ((h v m w n).2.2 j i)).1)
  exact ⟨φ, m, ⟨_, trivial, continuous_character_coprod₂ zc c, n⟩, fun Ψ _ => w Ψ⟩
theorem sg_of_sg_zc_bc (bf : BoundedFunctionRingProperties) (kp : PrimitivesFromValuesAndPairing) (ks : SaturatedFamilies₂) (un : SpansStabiliseUniformly) (sw : SplittingSymmetries) (yk' : YK') (ul : CommonConstituentsAreRare) : ForAllGroupsAndSublayers fun p _ _ _ _ _ G _ U => ∀ (X Y : Fa p U) r, IsRationalStableFamily G X → IsRationalStableFamily G Y → Tm G X → HoldsOffThinSet (fun ψ => finrank ℂ_[p] (X ψ) = r + 1) →
    X ≤ Y → X ≤ pp X → SplitsOffThinSet G ContinuousTwistedCocycles TwistedCoboundaries X X → SplitsOffThinSet G X X Y X := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 U le o X Y r ra ry tm rk xy xp sg
  have au : ∀ {T}, ForAllGroupsAndSublayers T → T p Q κ.range U₀ U := fun h => h p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le o
  obtain ⟨f1, f2, _, _, n1, -, -, pb⟩ := au (general_point_and_pq_zc_eq_bc bf kp)
  obtain ⟨k1, k2⟩ := au eventually_commutator_of_eventually
  have := f1.1
  have pq' := ((ks p Q g a b G₀ p2 hQ h3 h4 h5 U (uc p U) X o (fun _ _ => rfl) fun ψ _ => le_sup_left.trans (congrFun ra.1 _).le).2.2.2 X ra.1 ra.1).2.1
  refine ev_mono₃ (ev_and₂ (k2 U le o _ ra.2) (ev_and₂ ra.2 (ev_and₂ ry.2 (ev_and₂ sg (au (splitting_unique_mod_part bf kp un yk' ul) X r ra tm rk))))) ?_
  rintro _ ⟨⟨K, l, rfl, -⟩, s, t, q, u⟩
  replace l := commutator_self_le.trans (l.trans inf_le_left)
  have H := k1 _ l
  have W := au sw (rs ⁅K, K⁆ U) fun k ⟨j, m, e⟩ => ⟨j, l m, e⟩
  replace q : hbT fun ψ χ => HasInvariantPrimitives (rs ⁅K, K⁆ U) ψ χ (ContinuousTwistedCocycles ψ) (TwistedCoboundaries χ) (X χ) (X (ψ * χ)) := holdsOffThinSubset_mono q fun Ψ _ _ h => h _ _ rfl rfl
  refine holdsOffThinSubset_mono (Th_and_of_isDomain (Th_and_of_isDomain (hbT_swap f2 q) (cocycleOrthogonal_to f2 q)) (Th_and_of_isDomain u (Th_and_of_isDomain (hbT_of_th_left f2 n1) (Th_and_of_isDomain (hbT_swap f2 (hbT_of_th_left f2 (Th_and_of_isDomain n1 pq'))) (hbT_of_th_mul f2 n1))))) ?_
  rintro Ψ - c ⟨⟨q1, q2⟩, u, m1, ⟨m2, -, -, m⟩, m3⟩ ψ χ e1 e2
  obtain ⟨c1, c2⟩ := continuous_character_comp_inl_inr c
  simp only [← e1, ← e2] at q1 q2 u m1 m2 m m3 c1 c2
  have c3 := continuous_hbI (ψ := ψ * χ) (c1.mul c2)
  have i := mul_hbI_eq_one (ψ * χ)
  generalize hbI (ψ * χ) = α at *
  have a1 : α ≠ 1 := fun e => m3 (by simpa [e] using i)
  have S1 := (W χ ψ α _ _ _ c2 c1 m1 a1 (mul_comm χ ψ ▸ i) (stable_cocycles_of_characterPreserving H c2) (s ψ c1) (s _ (c2.mul c1)) q1).1 m2
  have i' : α * ψ * χ = 1 := by rw [mul_assoc, mul_comm, i]
  have S2 := (W α ψ χ _ _ _ c3 c1 m1 m2 i' (stable_cocycles_of_characterPreserving H c3) (s ψ c1) (s _ (c3.mul c1)) q2).1 a1
  have S3 := (W ψ α χ _ _ _ c1 c3 a1 m2 (mul_comm α ψ ▸ i') (s ψ c1) (stable_cocycles_of_characterPreserving H c3) (mul_comm α ψ ▸ s _ (c3.mul c1)) S2).2
  rw [← m _ i', pb α (ψ * χ) c3 (c1.mul c2) ((mul_comm _ _).trans i)] at S3
  rw [mul_comm χ] at S1
  exact splitting_glue_of_hasUniqueSplitting H c1 c2 m1 m2 (s ψ c1) (s χ c2) (s _ (c1.mul c2)) (sq_splitting_mono S1 le_rfl (t χ c2).2.1) (xy χ) (sq_splitting_mono S3 le_rfl (xp χ)) u
theorem noIsotropicMovingPart_of_hypotheses_aux (kp : PrimitivesFromValuesAndPairing) (ks : SaturatedFamilies₂) (bf : BoundedFunctionRingProperties) (un : SpansStabiliseUniformly) (_ : RisingFamiliesPersist) (sw : SplittingSymmetries) (yk' : YK') (ul : CommonConstituentsAreRare) (p1 : P1) (p2' : P2) (kt : TracesOfConstantDeformations) (ka : MovingPartHasNonzeroTrace) : NoIsotropicMovingPart := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 Y m py ym ty X n px hx
  have au : ∀ {T}, ForAllGroupsAndSublayers T → ∀ U ≤ U₀, IsOpen (U : Set Q) → T p Q κ.range U₀ U := fun h => h p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U₀ h8 h9
  have tm : ∀ U ≤ U₀, IsOpen (U : Set Q) → Tm κ.range (X U) := fun U le o => by
    obtain ⟨-, -, _, -⟩ := au (general_point_and_pq_zc_eq_bc bf kp) U le o
    refine ev_mono₃ (ev_and₂ (au trivialStepCharacterConstant_holds U le o) (ev_and₂ (hx U le o).1 (px.1.2 U le o).1.2)) fun N ⟨v, t, s⟩ => holdsOffThinSubset_mono (Th_and_of_isDomain v (Th_and_of_isDomain t (px.2 U le o))) fun ψ _ c ⟨v, t, r⟩ => ?_
    have : FiniteDimensional ℂ_[p] (X U ψ) := .of_finrank_pos (by omega)
    exact yk_eq_self_of_not_le (s ψ c) fun S q y => not_r2_of_kw U₀ (v S _ q y) (t S q)
  obtain ⟨-, -, _, -, n1, -⟩ := au (general_point_and_pq_zc_eq_bc bf kp) U₀ le_rfl h9.1
  obtain ⟨S, s1, s2⟩ := au p2' U₀ le_rfl h9.1 X n px
  suffices kk : HoldsOffThinSet fun ψ => X U₀ ψ = TwistedCoboundaries ψ by
    obtain ⟨ψ, -, -, e, r, o⟩ := exists_point_of_holdsOffThinSubset (Th_and_of_isDomain kk (Th_and_of_isDomain (px.2 U₀ le_rfl h9.1) n1))
    rw [e, finrank_coboundaries_eq_one₃ o, Subgroup.relIndex_self] at r
    omega
  refine au ka U₀ le_rfl h9.1 (X U₀) (px.1.2 U₀ le_rfl h9.1).1 (tm U₀ le_rfl h9.1) ⟨S, s1, fun ψ z u v O le k c w => ?_⟩
  have k' : O = ψ.ker.map U₀.subtype := by rw [← k, Subgroup.map_subgroupOf_eq_of_le le]
  have o : IsOpen (O : Set Q) := k' ▸ h9.1.isOpenMap_subtype_val _ (z {1})
  have z1 : ∀ y, ψ (Subgroup.inclusion le y) = 1 := fun y => k.le y.2
  have ab : IsOpenAbelianQuotient O U₀ := ⟨o, le, Subgroup.commutator_le.2 fun s i t j => k.ge (show (⟨s, i⟩ * ⟨t, j⟩ * ⟨s, i⟩⁻¹ * ⟨t, j⟩⁻¹ : U₀) ∈ ψ.ker by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, mul_right_comm (ψ _), mul_inv_cancel₀ (hb_ne ψ _), one_mul, mul_inv_cancel₀ (hb_ne ψ _)])⟩
  obtain ⟨-, -, _, -, -, -, ⟨γ, gp⟩, -⟩ := au (general_point_and_pq_zc_eq_bc bf kp) O le o
  have rx := (px.1.2 O le o).1
  have ry := (py.1.2 O le o).1
  have mo : ∀ N (χ : Pt p O) C, C ≤ ContinuousTwistedCocycles χ → yk N χ C ≤ yk N χ (ContinuousTwistedCocycles χ) := fun N χ C l => sup_le le_sup_left (span_le.2 (by rintro _ ⟨k, a, c, b, rfl⟩; exact comp_sub_mem_yk a (l b)))
  have xy : X O ≤ Y O := by
    obtain ⟨N, t, y, s⟩ := exists_of_eventually_deep (ev_and₂ (tm O le o) (ev_and₂ (ym O le o).2 rx.2))
    exact ((ks p Q g a b G₀ p2 hQ h3 h4 h5 O (uc p O) (X O) o (fun _ _ => rfl) fun ψ _ => le_sup_left.trans (congrFun rx.1 _).le).2.2.2 (Y O) rx.1 ry.1).1 γ gp
      ((gp.2.2 _ t).ge.trans ((mo N γ _ (s γ gp.2.1).2.1).trans (gp.2.2 _ y).le))
  obtain ⟨N, s⟩ := exists_of_eventually_deep (px.1.2 U₀ le_rfl h9.1).1.2
  obtain ⟨l, l1, l2⟩ := exists_ho_eq_restrict_cocycle o le z1 ((s ψ z.continuous).2.1 w)
  rw [← show l ∘ (↑) = c ∘ Subgroup.inclusion le from funext l2]
  refine au kt O le o (X O) (Y O) l rx ry xy (ev_mono₃ (ty O le o) fun N h => holdsOffThinSubset_mono h fun _ _ _ h S q => stepClass_of_open_le le o (h S q))
    (ev_mono₃ (ev_and₂ (au trivialStepCharacterConstant_holds O le o) (ym O le o).2) fun N ⟨v, y⟩ => holdsOffThinSubset_mono (Th_and_of_isDomain v y) fun χ _ _ ⟨v, y⟩ S' T i q => not_r2_of_kw O (v S' T q ((mo N χ T q.2.1.2.1).trans (y.le.trans i)))) l1
    (ev_mono₃ (s2 ψ z u v O ab _ _ _ (MonoidHom.ext z1) rx ry rx xy (hx O le o).1 (ty O le o) (au (sg_of_sg_zc_bc bf kp ks un sw yk' ul) O le o _ _ _ rx ry (tm O le o) (px.2 O le o) xy (hx O le o).2
      (au p1 O le o X n px (tm O le o)))) fun N h => holdsOffThinSubset_mono h fun χ _ _ h => sq_splitting_mono h ((span_singleton_le_iff_mem _ _).2 ⟨c, w, (funext l2).symm⟩) le_rfl)
    (.inl (ev_mono₃ (ym O le o).2 fun N h => holdsOffThinSubset_mono h fun _ _ _ h => h.le))
theorem noIsotropicMovingPart_of_hypotheses : BoundedFunctionRingProperties → SpansStabiliseUniformly → RisingFamiliesPersist → SplittingSymmetries → YK' → CommonConstituentsAreRare → P1 → P2 → TracesOfConstantDeformations → MovingPartHasNonzeroTrace → NoIsotropicMovingPart := noIsotropicMovingPart_of_hypotheses_aux primitivesFromValuesAndPairing_holds (saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds)
end ProPGrothendieck.VirtuallySolubleAction
