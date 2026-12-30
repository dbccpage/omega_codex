import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Multiplier.BottomWeights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Multiplier.FormsOnRoots

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Filter Topology Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.C ProPGrothendieck.SO.F MulAut Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open Subgroup (zpowers)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U O : Subgroup Y.Q} {s : MulAut Y.Q} {τ : Multiplicative ℤ_[p] →* MulAut Y.Q} {q u : ℤ_[p]ˣ}
theorem b0_mu (tp : IsInfiniteTwistedPairMultiplier τ s q u) (hs : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (ht : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (τ (ofAdd 1))) (nq : ‖(q : ℤ_[p]) - 1‖ < 1)
    (F : ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → ∀ y, IsRootDifference (zpowers (τ (ofAdd 1))) U y → lg (τ (ofAdd 1)) l = 0 → lg s l y = lm p (zC p q) * l y)
    {k : ℕ} (nil : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (lg (τ (ofAdd 1)))^[k + 1] l = 0) {y y' : Y.Q} {l : Y.Q → ℂ_[p]} (ry : IsRootDifference (zpowers (τ (ofAdd 1))) U y) (ry' : IsRootDifference (zpowers (τ (ofAdd 1))) U y') (dy : IsPairingWith U y l)
    (ne : (lg (τ (ofAdd 1)))^[k] l y' ≠ 0) : lm p (zC p u) = (k + 2) * lm p (zC p q) := by
  obtain ⟨hl, m, ⟨g, x, χ, l', c, uv, du, e⟩, em⟩ := dy
  have o := uv.1
  obtain ⟨N, S, n1, s1, -, hN, hS, cm⟩ := b0_fr tp hs ht nq o uv.2.1
  have nd := basisBilinForm_nondegenerate (p := p) o uv.2.1
  have el : l' = zC p c • l := funext fun z => by
    by_cases h : z ∈ U
    · rw [e ⟨z, h⟩, map_mul, Pi.smul_apply, smul_eq_mul, em ⟨z, h⟩]
    · rw [du.1.2.1 z h, Pi.smul_apply, hl.2.1 z h, smul_zero]
  have c0 : zC p c ≠ 0 := fun h => c.ne_zero (zC_injective (h.trans (map_zero _).symm))
  generalize lm p (zC p u) = M at *
  generalize lm p (zC p q) = L at *
  let lv : formSubmodule (p := p) U := ⟨l, hl⟩
  have ev : ∀ a : formSubmodule (p := p) U, a.1 y = zC p c * basisBilinForm x lv a := fun a => by
    have : basisBilinForm x (zC p c • lv) a = zC p c * basisBilinForm x lv a := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← this, ← du.2 a.1 a.2, el]; rfl
  have hz : ∀ a, N a = 0 → basisBilinForm x (S lv - (M - L) • lv) a = 0 := fun a h => by
    have f := F U o a.1 a.2 y ry (by rw [← n1, h]; rfl)
    rw [← s1, ev, ev, mul_left_comm] at f
    have f' := mul_left_cancel₀ c0 f
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination hS lv a - f'
  have nN : N ^ (k + 1) = 0 := LinearMap.ext fun a => Subtype.ext (by rw [bottomWeights_aux n1]; exact nil a.1 a.2)
  have kN : ∀ v, N ((N ^ k) v) = 0 := fun v => by rw [← End.mul_apply, ← pow_succ', nN]; rfl
  have NZ : (N ^ k) (S lv - (M - L) • lv) = 0 := nd.1 _ fun v => by rw [b0_sk hN, hz _ (kN v), mul_zero]
  have SX : S ((N ^ k) lv) = (M - (k + 1) * L) • (N ^ k) lv := by
    have h := LinearMap.congr_fun (sub_smul_pow_mul_pow_of_commutator₂ cm (k * L) k 1) lv
    simp only [pow_one, sub_self, zero_smul, sub_zero, End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, map_sub, map_smul] at h NZ
    rw [h, sub_eq_zero.1 NZ, ← sub_smul]; congr 1; ring
  have f := F U o _ ((N ^ k) lv).2 y' ry' (by rw [← n1, kN]; rfl)
  rw [← s1, SX, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, bottomWeights_aux n1] at f
  linear_combination mul_right_cancel₀ ne f
theorem foldr_replicate_eq_iterate {A : Type} (f : A → (Y.Q → ℂ_[p]) → Y.Q → ℂ_[p]) (a : A) (l) (n : ℕ) : (List.replicate n a).foldr f l = (f a)^[n] l := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldr_cons, ih, Function.iterate_succ_apply']
theorem b0_of (fr : AffineActionFrame) (km : LogNilpotencyIndexExists) (jb : JordanBlockBottomWeights) (ro : RootsMapOntoRoots) (cp : NoPositiveBottomWithOneRoot) : B0 := by
  intro p _ Y τ s q u tp hs ht nq k mx nz
  obtain ⟨L0, -, -, F'⟩ := fr p Y τ s q u tp hs ht nq
  have F := fun U o l h => (F' U o l h).2
  have J := jb p Y τ s q u tp hs ht nq
  have C := cp p Y τ s q u tp hs ht nq
  obtain ⟨k', k0, mx'⟩ := km p Y τ s q u tp hs ht nq
  obtain rfl : k = k' := le_antisymm ((mx' k).2 ((mx k).1 le_rfl)) ((mx k').2 ((mx' k').1 le_rfl))
  have nil : ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (lg (τ (ofAdd 1)))^[k + 1] l = 0 := fun U o l hl => by
    obtain ⟨O, le, cO⟩ := exists_cr_le_of_isOpen o
    refine (Ho_indicator_and_eq_zero_of_restrict (b0_hi ht o hl _) cO.1 le).2 fun y hy => ?_
    by_contra h
    refine absurd ((mx (k + 1)).2 ⟨O, cO, List.replicate (k + 1) ⟨_, Subgroup.mem_zpowers _⟩, _, List.length_replicate, (Ho_indicator_and_eq_zero_of_restrict hl cO.1 le).1, fun e => h ?_⟩) (by omega)
    rw [foldr_replicate_eq_iterate, log_iterate_indicator ht cO.1] at e
    simpa [Set.indicator_of_mem hy] using congrFun e y
  have hM : lm p (zC p u) = (k + 2) * lm p (zC p q) := by
    simp only [LogWordsPairRootsToZero, not_forall] at nz
    obtain ⟨U, o, w, l, y, y', wl, ry, ry', dy, ne⟩ := nz
    obtain ⟨e, he⟩ := b0_wd tp hs ht nq o dy.1 w
    rw [he, wl, Pi.smul_apply, smul_eq_mul] at ne
    exact b0_mu tp hs ht nq F (nil U o) ry ry' dy (right_ne_zero_of_mul ne)
  refine ⟨k0, hM, ?_, fun U o l hl => ?_⟩
  · obtain ⟨U, cU, w, l, wl, hl, ne⟩ := (mx 1).1 (Nat.one_le_iff_ne_zero.2 k0)
    obtain ⟨e, he⟩ := b0_wd tp hs ht nq cU.1 hl w
    rw [he, wl] at ne
    exact ⟨U, cU, l, hl, fun z => ne (by rw [Function.iterate_one, z, smul_zero])⟩
  obtain ⟨g, x, -, sf, -⟩ := exists_surface_generators_dual_basis Y o
  obtain ⟨N, S, n1, s1, s2, hN, hS, cm⟩ := b0_fr tp hs ht nq o sf
  have := finiteDimensional_formSubmodule (p := p) o
  obtain ⟨la1, la2⟩ := blocks_long_or_trivial (basisBilinForm_nondegenerate (p := p) o sf) hN hS cm L0 hM (fun x β a b c => exists_bottom_weight_eq_int_mul tp hs ht nq F J C L0 o x.2 (fun e => a (Subtype.ext ((n1 x).trans e))) (by rw [← n1, ← n1, b]; rfl) (by rw [← n1]; exact (s2 _ _).1 c)) k0
    (LinearMap.ext fun a => Subtype.ext (by rw [bottomWeights_aux n1]; exact nil U o a.1 a.2))
  have gw : HasGeneralizedWeight s (lm p (zC p q)) ((lg (τ (ofAdd 1)))^[k] l) := by
    have := (s2 _ _).1 (la1 ⟨l, hl⟩)
    rwa [bottomWeights_aux n1] at this
  refine ⟨nil U o l hl, gw, fun z => ?_, fun z => ?_⟩
  · obtain ⟨O, le, cO⟩ := exists_cr_le_of_isOpen o
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero k0
    have hx := b0_hi ht o hl (j + 1)
    have nx : lg (τ (ofAdd 1)) ((lg (τ (ofAdd 1)))^[j + 1] l) = 0 := (Function.iterate_succ_apply' _ _ _).symm.trans (nil U o l hl)
    have zO := vanish_on_root_differences_of_log_eq_zero ro tp hs ht nq o cO le hx nx z
    have r1 : lg (τ (ofAdd 1)) (Set.indicator O ((lg (τ (ofAdd 1)))^[j] l)) = Set.indicator O ((lg (τ (ofAdd 1)))^[j + 1] l) := by rw [lg_indicator₂ ht cO.1, Function.iterate_succ_apply']
    have := C O cO _ 1 (Ho_indicator_and_eq_zero_of_restrict (b0_hi ht o hl j) cO.1 le).1 one_pos (by rw [r1, lg_indicator₂ ht cO.1, nx]; simp) (by rw [r1, Rat.cast_one, one_mul]; exact (hasGeneralizedWeight_indicator_iff hs o cO.1 le hx).2 gw) (fun y r => by
      rw [r1]; exact Set.indicator_apply_eq_zero.2 fun _ => zO y r)
    rw [r1] at this
    exact (Ho_indicator_and_eq_zero_of_restrict hx cO.1 le).2 fun y hy => by simpa [Set.indicator_of_mem hy] using congrFun this y
  · obtain ⟨x', e⟩ := la2 ⟨l, hl⟩ (Subtype.ext (by rw [bottomWeights_aux n1]; exact z))
    exact ⟨x'.1, x'.2, by simpa [n1] using congrArg Subtype.val e⟩
end ProPGrothendieck.SO.A.B
