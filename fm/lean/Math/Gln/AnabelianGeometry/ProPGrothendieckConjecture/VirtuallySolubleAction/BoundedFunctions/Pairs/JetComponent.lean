import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.DeeperSubgroup
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.CharacteristicSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Walls
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Regularity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Lemmas.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Blocks.GramDeterminant

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Submodule Module LinearMap
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {V O : Type} [Group V] [TopologicalSpace V] [Group O] [TopologicalSpace O] {ψ χ φ : Pt p V} {t : Pt p O} {v z : V → ℂ_[p]}
theorem cocycle_conj₂ (m : z ∈ ContinuousTwistedCocycles φ) (u y : V) : z (u * y * u⁻¹) = φ u * z y - z u * (φ y - 1) := by
  have := (mem_continuousTwistedCocycles_iff₂.1 m).2 (u * y * u⁻¹) u
  rw [inv_mul_cancel_right, (mem_continuousTwistedCocycles_iff₂.1 m).2 u, map_mul, map_mul, mul_right_comm (φ u), ← map_mul, mul_inv_cancel, map_one, one_mul] at this
  linear_combination -this
theorem coboundaries_le_cocycles_of_continuous₂ (c : Continuous φ) : TwistedCoboundaries φ ≤ ContinuousTwistedCocycles φ := span_le.2 (by rintro _ rfl; exact mem_continuousTwistedCocycles_iff₂.2 ⟨c.sub continuous_const, fun u w => by simp; ring⟩)
variable (ψ χ v) in
def prPairSubmodule : Submodule ℂ_[p] ((V → ℂ_[p]) × (V → ℂ_[p])) where
  carrier := {z | IsCupProductPrimitive₂ ψ χ v z.1 z.2}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, fun x y => by simp [a.2, b.2]; ring⟩
  smul_mem' s _ a := ⟨a.1.const_smul s, fun x y => by simp [a.2]; ring⟩
theorem p1_u (Ψ : ContinuousCharacterPoint p V) (y) : vl Ψ (uc p V y) = Ψ.1 y := rfl
theorem p1_u1 (Ψ : ContinuousCharacterPoint p V) : vl Ψ ∘ (⇑(uc p V) - 1) = ⇑Ψ.1 - 1 := funext fun y => by simp [p1_u]
variable [IsTopologicalGroup V]
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem p1_W (fv : HasFreeFiniteRankHomology p V) {M : Fa p V} (s : sat M = M) (mz : ∀ ψ : Pt p V, Continuous ψ → M ψ ≤ ContinuousTwistedCocycles ψ) {n} (th : HoldsOffThinSet fun ψ => finrank ℂ_[p] (M ψ) = n) : ∃ W : Submodule (Br p V) (V → Br p V),
    (∀ w, w ∈ W ↔ ∀ Ψ, vl Ψ ∘ w ∈ M Ψ.1) ∧ Module.Finite (Br p V) W ∧ ⇑(uc p V) - 1 ∈ W ∧ (∀ Ψ : ContinuousCharacterPoint p V, vs (vl Ψ) W = M Ψ.1) ∧ finrank (Br p V) W = n := by
  obtain ⟨_, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p V fv
  obtain ⟨a1, a2, a3, d, x, κ, a4⟩ := fv
  obtain ⟨W, hW⟩ : ∃ W : Submodule (Br p V) (V → Br p V), ∀ w, w ∈ W ↔ ∀ Ψ, vl Ψ ∘ w ∈ M Ψ.1 := ⟨
    { carrier := {w | ∀ Ψ, vl Ψ ∘ w ∈ M Ψ.1}
      zero_mem' := fun Ψ => by convert zero_mem (M Ψ.1) using 1; ext; simp
      add_mem' := fun a b Ψ => by convert add_mem (a Ψ) (b Ψ) using 1; ext; simp
      smul_mem' := fun a _ b Ψ => by convert smul_mem _ (vl Ψ a) (b Ψ) using 1; ext; simp }, fun _ => .rfl⟩
  have w1 : ⇑(uc p V) - 1 ∈ W := (hW _).2 fun Ψ => by rw [p1_u1]; exact s.le _ (mem_sup_left (sub_one_mem_coboundaries _))
  have : Module.Finite (Br p V) W := .of_injective (funLeft _ _ x ∘ₗ W.subtype) ((injective_iff_map_eq_zero _).2 fun w o => Subtype.ext (funext fun y => boundedFunctionRing_ext fun Ψ =>
    (congrFun (cocycle_eq_zero_of_comp_eq_zero (x := x) (χ := κ) ⟨a1, a2, a3, a4⟩ _ (mz _ Ψ.2 ((hW _).1 w.2 Ψ)) (funext fun i => (congrArg (vl Ψ) (show w.1 (x i) = 0 from congrFun o i)).trans (map_zero _))) y).trans (map_zero _).symm))
  have ev : ∀ Ψ : ContinuousCharacterPoint p V, vs (vl Ψ) W = M Ψ.1 := fun Ψ => le_antisymm (span_le.2 (by rintro _ ⟨w, m, rfl⟩; exact (hW _).1 m Ψ)) ((s.ge _).trans (sup_le (span_le.2 (by
    rintro _ rfl; exact (p1_u1 Ψ ▸ comp_mem_valueSpan (vl Ψ) w1 :))) (span_le.2 (by
    rintro _ ⟨σ, b1, b2, b3, rfl⟩
    exact comp_mem_valueSpan _ (W := W) (s := fun y => bq (b1 y)) ((hW _).2 fun Φ => s.le _ (mem_sup_right (subset_span ⟨σ, b1, b2, b3, rfl⟩)))))))
  obtain ⟨δ, d0, d1⟩ := finrank_valueSpan_eq_off_hypersurface (C := ℂ_[p]) (f := 0) (by simpa using Ideal.isPrime_bot) W (.inl rfl)
  obtain ⟨ω, -, -, o1, o2⟩ := exists_point_of_holdsOffThinSubset (Th_and_of_isDomain th ((Th_iff_exists_ne_zero_function (R := fun ψ => finrank ℂ_[p] (M ψ) = finrank (Br p V) W)).2 ⟨δ, fun o => d0 (zero_dvd_iff.2 o), fun Ψ o => by rw [← ev]; exact d1 _ o⟩))
  exact ⟨W, hW, this, w1, ev, o2.symm.trans o1⟩
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
theorem p1_R (ld : ExpansionsAndFreeLinesDense) (fv : HasFreeFiniteRankHomology p V) {M : Fa p V} (s : sat M = M) (mz : ∀ ψ : Pt p V, Continuous ψ → M ψ ≤ ContinuousTwistedCocycles ψ) {n} (th : HoldsOffThinSet fun ψ => finrank ℂ_[p] (M ψ) = n) (ch : χ ∈ FiniteOrderCharacters₂ p V) (r : n ≤ finrank ℂ_[p] (M χ))
    (l : v ∈ ContinuousTwistedCocycles (1 : Pt p V)) : ∃ R ≤ prPairSubmodule 1 χ v, (∀ c ∈ M χ, ∃ b, (c, b) ∈ R) ∧ (∀ z ∈ R, z.1 = 0 → z.2 ∈ M χ) ∧ (⇑χ - 1, v * χ) ∈ R ∧
      ∀ k : V → V, (∀ ψ : Pt p V, Continuous ψ → ∀ c ∈ M ψ, c ∘ k ∈ M ψ) → ∀ z ∈ R, (z.1 ∘ k, z.2 ∘ k) ∈ R := by
  obtain ⟨_, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p V fv
  obtain ⟨_, e, -, e1, e2⟩ := ld p V fv ⟨χ, ch.continuous⟩ (uc p V) ch p1_u
  obtain ⟨g, g1, g2, -, g3⟩ := e2 v (mem_continuousTwistedCocycles_iff₂.1 l).1 (by simpa using (mem_continuousTwistedCocycles_iff₂.1 l).2)
  obtain ⟨W, hW, _, w1, ev, o⟩ := p1_W fv s mz th
  obtain ⟨a1, a2, a3, d, x, κ, a4⟩ := fv
  have wz := fun w (m : w ∈ W) Ψ => mz _ Ψ.2 ((hW w).1 m Ψ)
  obtain ⟨D, eD⟩ : ∃ D : Br p V →+ ℂ_[p], ∀ a, D a = PowerSeries.coeff 1 (g (e a)) := ⟨(PowerSeries.coeff 1).toAddMonoidHom.comp (g.toRingHom.comp e).toAddMonoidHom, fun _ => rfl⟩
  have hD : ∀ a b, D (a * b) = vl ⟨χ, ch.continuous⟩ a * D b + D a * vl ⟨χ, ch.continuous⟩ b := fun a b => by
    rw [← e1, ← e1, ← g1, ← g1, eD, eD, eD, map_mul, map_mul, powerSeries_coeff_one_mul₃]
  have D1 : ∀ y, D (uc p V y) = v y * χ y := fun y => by rw [eD, g2]; simp [mul_comm]
  have D0 : D 1 = 0 := by simpa using hD 1 1
  have jt := p1_jet _ D hD W (by rwa [ev, o])
  rw [ev] at jt
  generalize hR : span ℂ_[p] ((fun w => (vl ⟨χ, ch.continuous⟩ ∘ w, D ∘ w)) '' (W : Set (V → Br p V))) = R at jt
  have mR : ∀ w ∈ W, (vl ⟨χ, ch.continuous⟩ ∘ w, D ∘ w) ∈ R := fun w m => hR.le (subset_span ⟨w, m, rfl⟩)
  have lR : ∀ T : Submodule ℂ_[p] _, (∀ w ∈ W, (vl ⟨χ, ch.continuous⟩ ∘ w, D ∘ w) ∈ T) → R ≤ T := fun T h => hR.ge.trans (span_le.2 (by rintro _ ⟨w, m, rfl⟩; exact h w m))
  refine ⟨R, lR _ fun w m => ⟨?_, fun a b => ?_⟩, fun c m => ?_, jt, ?_, fun k h => lR (R.comap ((funLeft _ _ k).prodMap (funLeft _ _ k))) fun w m => mR (w ∘ k) ((hW _).2 fun Ψ => h _ Ψ.2 _ ((hW w).1 m Ψ))⟩
  · exact (g3 V (uc p V) (Finset.univ.image x) (by simpa using a4.2.2) ⟨_root_.id, 1, .const 1, continuous_id, fun _ _ => (mul_one _).symm⟩ w (subset_span (wz w m)) 1).congr fun y => (eD _).symm
  · change D (w _) = D _ + _ * D _ + _
    rw [show w (a * b) = w a + uc p V a * w b from boundedFunctionRing_ext fun Ψ => by simpa [p1_u] using (mem_continuousTwistedCocycles_iff₂.1 (wz w m Ψ)).2 a b, map_add, hD, D1, add_assoc, MonoidHom.one_apply, one_mul]
    rfl
  · obtain ⟨⟨_, b⟩, o, rfl⟩ := (span_le (p := R.map (fst _ _ _))).2 (by rintro _ ⟨w, m, rfl⟩; exact ⟨_, mR w m, rfl⟩) ((ev ⟨χ, ch.continuous⟩).ge m)
    exact ⟨b, o⟩
  · rw [show v * ⇑χ = D ∘ (⇑(uc p V) - 1) from funext fun y => by simp [D1, D0]]
    exact (p1_u1 ⟨χ, ch.continuous⟩ ▸ mR _ w1 :)
def otherBlocksSpan (j : O →* V) (t : Pt p O) (φ : Pt p V) : Submodule ℂ_[p] (O → ℂ_[p]) := TwistedCoboundaries t ⊔ ⨆ ω : Pt p V, ⨆ _ : Continuous ω ∧ ω.comp j = t ∧ ω ≠ φ, (ContinuousTwistedCocycles ω).map (funLeft _ _ j)
variable {j : O →* V} {H : Subgroup V} [H.Normal] [H.FiniteIndex] (hj : ∀ y, j y ∈ H) (i : H →* O) (ji : ∀ y, j (i y) = y)
omit [IsTopologicalGroup V] [TopologicalSpace O] in
theorem p1_y {ω : Pt p V} (c : Continuous ω) (e : ω.comp j = t) (n : ω ≠ φ) (m : z ∈ ContinuousTwistedCocycles ω) : z ∘ j ∈ otherBlocksSpan j t φ := mem_sup_right (mem_iSup_of_mem ω (mem_iSup_of_mem ⟨c, e, n⟩ ⟨z, m, rfl⟩))
include hj ji
omit [IsTopologicalGroup V] in
theorem p1_ind (c : Continuous φ) (e : φ.comp j = t) (n : t ≠ 1) (m : z ∈ ContinuousTwistedCocycles φ) (h : z ∘ j ∈ otherBlocksSpan j t φ) : z ∈ TwistedCoboundaries φ := by
  have := Fintype.ofFinite (V ⧸ H)
  let γ : V → O → O := fun u y => i ⟨_, ‹H.Normal›.conj_mem _ (hj y) u⟩
  let P : End ℂ_[p] (O → ℂ_[p]) := ∑ q : V ⧸ H, (φ q.out)⁻¹ • funLeft _ _ (γ q.out)
  have f0 : ∀ u, φ u ≠ 0 := fun u => ((Group.isUnit u).map φ).ne_zero
  have k : ∀ ω : Pt p V, ω.comp j = t → ∀ z ∈ ContinuousTwistedCocycles ω, P (z ∘ j) - (∑ q : V ⧸ H, (φ q.out)⁻¹ * ω q.out) • z ∘ j ∈ TwistedCoboundaries t := fun ω e z m => by
    rw [LinearMap.sum_apply, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine sum_mem fun q _ => ?_
    convert smul_mem _ (-(φ q.out)⁻¹ * z q.out) (sub_one_mem_coboundaries t) using 1
    ext y
    simp [funLeft, γ, ji, cocycle_conj₂ m, ← e]
    ring
  have bt : (⇑φ - 1) ∘ j = ⇑t - 1 := e ▸ rfl
  have : otherBlocksSpan j t φ ≤ (TwistedCoboundaries t).comap P := sup_le (span_le.2 (by
    rintro _ rfl
    exact (sub_mem_iff_left _ (smul_mem _ _ (sub_one_mem_coboundaries t))).1 (bt ▸ k φ e _ (coboundaries_le_cocycles_of_continuous₂ c (sub_one_mem_coboundaries φ))))) (iSup₂_le fun ω o => by
    rintro _ ⟨z, m, rfl⟩
    let f : V →* ℂ_[p] := ⟨⟨fun u => (φ u)⁻¹ * ω u, by simp⟩, fun a b => by simp; ring⟩
    have := sum_hom_units_eq_zero (QuotientGroup.lift H f fun y m => (inv_mul_eq_one₀ (f0 y)).2 (by simpa [ji] using DFunLike.congr_fun (e.trans o.2.1.symm) (i ⟨y, m⟩))) fun u =>
      o.2.2 (MonoidHom.ext fun y => ((inv_mul_eq_one₀ (f0 y)).1 (DFunLike.congr_fun u (y : V ⧸ H))).symm)
    have w := k ω o.2.1 z m
    rwa [show ∑ q : V ⧸ H, (φ q.out)⁻¹ * ω q.out = 0 from (Finset.sum_congr rfl fun q _ => congrArg (QuotientGroup.lift H f _) q.out_eq).trans this, zero_smul, sub_zero] at w)
  have w := (sub_mem_iff_right (TwistedCoboundaries t) (this h)).1 (k φ e z m)
  rw [smul_mem_iff _ (by simp [f0])] at w
  obtain ⟨a, w⟩ := mem_span_singleton.1 w
  obtain ⟨y, o⟩ := DFunLike.ne_iff.1 n
  have m' := sub_mem m (smul_mem _ a (coboundaries_le_cocycles_of_continuous₂ c (sub_one_mem_coboundaries φ)))
  have z0 : ∀ y, (z - a • (⇑φ - 1)) (j y) = 0 := fun y => sub_eq_zero.2 ((congrFun w y).symm.trans (e ▸ rfl))
  refine mem_span_singleton.2 ⟨a, funext fun u => (sub_eq_zero.1 ?_).symm⟩
  have := (z0 (γ u y)).symm.trans ((congrArg _ (ji _)).trans (cocycle_conj₂ m' u (j y)))
  rw [z0, mul_zero, zero_sub, zero_eq_neg, mul_eq_zero] at this
  exact this.resolve_right (sub_ne_zero.2 ((DFunLike.congr_fun e y).trans_ne o))
variable (o : IsOpen (H : Set V)) (ab : ∀ a b, a * b * a⁻¹ * b⁻¹ ∈ H) (c : Continuous χ) (e : χ.comp j = t) (n : t ≠ 1) {M : Fa p V} (mz : ∀ ψ : Pt p V, Continuous ψ → TwistedCoboundaries ψ ≤ M ψ ∧ M ψ ≤ ContinuousTwistedCocycles ψ)
include o c e
omit [TopologicalSpace O] [H.Normal] [H.FiniteIndex] hj in
theorem p1_tw {ζ : Pt p V} (h : ζ.comp j = 1) : Continuous (χ * ζ) ∧ (χ * ζ).comp j = t :=
  ⟨c.mul (mem_finiteOrderCharacters_of_isOpen_le_ker o fun y m => by simpa [ji] using DFunLike.congr_fun h (i ⟨y, m⟩)).continuous, by rw [MonoidHom.mul_comp, h, mul_one, e]⟩
include ab n mz
theorem p1_dn (cj : Continuous j) (ci : Continuous i) (ij : ∀ y, i ⟨j y, hj y⟩ = y) (q : ψ.comp j = 1) (m : v ∈ ContinuousTwistedCocycles ψ) (pr : ∀ c ∈ ContinuousTwistedCocycles χ, ∃ b, IsCupProductPrimitive₂ ψ χ v c b) {X : Submodule ℂ_[p] (O → ℂ_[p])}
    (hX : TwistedCoboundaries t ⊔ (⨆ ζ : Pt p V, ⨆ _ : ζ.comp j = 1, (M (χ * ζ)).map (funLeft _ _ j)) = X) {R} (r1 : R ≤ prPairSubmodule 1 t (v ∘ j)) (r2 : ∀ c ∈ X, ∃ b, (c, b) ∈ R) (r3 : ∀ z ∈ R, z.1 = 0 → z.2 ∈ X) (r4 : (⇑t - 1, v ∘ j * t) ∈ R)
    {N : Set (V → V)} (g : ∀ k ∈ N, (∃ k₀ : V →* V, k = k₀) ∧ Continuous k ∧ (∀ ω : Pt p V, Continuous ω → ∀ y, ω (k y) = ω y) ∧ v ∘ k = v ∧ (∀ c ∈ M χ, c ∘ k ∈ M χ) ∧
      ∃ k' : O → O, j ∘ k' = k ∘ j ∧ ∀ z ∈ R, (z.1 ∘ k', z.2 ∘ k') ∈ R) : ∃ S, (v, S) ∈ oneDirectionSplittings N ψ χ (M χ) (M (ψ * χ)) := by
  obtain ⟨c', e'⟩ := p1_tw i ji o c e q
  have cψ := (p1_tw i ji o (χ := 1) continuous_const rfl q).1
  rw [one_mul] at cψ
  rw [mul_comm] at c' e'
  have bl : ∀ L : Fa p V, (∀ ω : Pt p V, Continuous ω → L ω ≤ ContinuousTwistedCocycles ω) → ∀ ζ : Pt p V, ζ.comp j = 1 → (L (χ * ζ)).map (funLeft _ _ j) ≤ (L (ψ * χ)).map (funLeft _ _ j) ⊔ otherBlocksSpan j t (ψ * χ) := fun L h ζ w => by
    obtain ⟨a, b⟩ := p1_tw i ji o c e w
    by_cases u : χ * ζ = ψ * χ
    · exact u ▸ le_sup_left
    · rintro _ ⟨z, m, rfl⟩
      exact mem_sup_right (p1_y a b u (h _ a m))
  let T := ((M χ).comap (fst _ _ _) ⊓ prPairSubmodule ψ χ v) ⊓ (R ⊔ (⊥ : Submodule ℂ_[p] _).prod (otherBlocksSpan j t (ψ * χ))).comap ((funLeft _ _ j).prodMap (funLeft _ _ j))
  obtain ⟨S, s1, s2⟩ := p1_sec T (e := ⇑χ - 1) (f := v * χ) ⟨⟨(mz χ c).1 (sub_one_mem_coboundaries χ), (mem_continuousTwistedCocycles_iff₂.1 m).1.mul c, fun x y => by simp [(mem_continuousTwistedCocycles_iff₂.1 m).2]; ring⟩, mem_sup_left (by subst e; exact r4)⟩
    fun u => n (by rw [← e, show χ = 1 from DFunLike.ext' (sub_eq_zero.1 u)]; rfl)
  replace s2 : ∀ c ∈ M χ, (c, S c) ∈ T := fun d u => by
    obtain ⟨β, b1⟩ := r2 (d ∘ j) (hX.le (mem_sup_right (mem_iSup_of_mem 1 (mem_iSup_of_mem rfl ⟨d, by rwa [mul_one], rfl⟩))))
    obtain ⟨b, b2⟩ := pr d ((mz χ c).2 u)
    have b3 := pr_sub₂ (r1 b1) (isCupProductPrimitive_comp j cj (fun y => ⟨DFunLike.congr_fun q y, DFunLike.congr_fun e y⟩) b2)
    rw [sub_self, pr_zero_iff_mem_cocycles, one_mul] at b3
    obtain ⟨I, _, _, ζ, -, z2, z3⟩ := exists_characters_of_finite_abelian_quotient (F := ℂ_[p]) H ab
    obtain ⟨f, f1, a, f2⟩ := sh_holds V ℂ_[p] H I χ ζ (.mk0 _ (Nat.cast_ne_zero.2 H.index_ne_zero_of_finite)) o c rfl H.index_ne_zero_of_finite (fun s => (z2 _).1 ⟨s, rfl⟩) z3 _
      (comp_mem_cocycles_of_eq i ci (fun y => by rw [← e]; exact congrArg χ (ji y)) b3)
    obtain ⟨_, ⟨b', b4, rfl⟩, y, y1, y2⟩ := mem_sup.1 (show β - b ∘ j ∈ _ by
      convert add_mem (sum_mem fun s (_ : s ∈ Finset.univ) => bl (fun ω => ContinuousTwistedCocycles ω) (fun _ _ => le_rfl) (ζ s) (MonoidHom.ext fun y => (z2 _).1 ⟨s, rfl⟩ (hj y)) ⟨_, f1 s, rfl⟩)
        (mem_sup_right (mem_sup_left (smul_mem _ a (sub_one_mem_coboundaries t)))) using 1
      ext y
      simpa [ij, funLeft, ← e] using f2 ⟨j y, hj y⟩)
    refine s2 d (b - -b') ⟨⟨u, sub_zero v ▸ pr_sub₂ b2 (pr_zero_iff_mem_cocycles.2 (neg_mem b4))⟩, ?_⟩
    refine mem_comap.2 ?_
    convert sub_mem (mem_sup_left b1) (mem_sup_right (show (0, y) ∈ (⊥ : Submodule ℂ_[p] _).prod (otherBlocksSpan j t (ψ * χ)) from ⟨rfl, y1⟩)) using 1
    refine Prod.ext (sub_zero _).symm (funext fun w => ?_)
    have := congrFun y2 w
    simp [funLeft] at this ⊢
    linear_combination this
  refine ⟨S, by simp [s1], fun d u => ⟨(s2 d u).1.2, fun k w => ?_⟩⟩
  obtain ⟨⟨k, rfl⟩, g1, g2, g3, g4, k', g5, g6⟩ := g k w
  have jk : ∀ f : V → ℂ_[p], (f ∘ j) ∘ k' = (f ∘ k) ∘ j := fun f => congrArg (f ∘ ·) g5
  have : (d ∘ k, S d ∘ k) ∈ T := by
    refine ⟨⟨g4 d u, g3 ▸ isCupProductPrimitive_comp k g1 (fun y => ⟨g2 ψ cψ y, g2 χ c y⟩) (s2 d u).1.2⟩, ?_⟩
    change ((d ∘ k) ∘ j, (S d ∘ k) ∘ j) ∈ R ⊔ _
    rw [← jk, ← jk]
    refine (sup_le (fun z m => mem_sup_left (g6 z m)) ?_ : R ⊔ (⊥ : Submodule ℂ_[p] _).prod (otherBlocksSpan j t (ψ * χ)) ≤ comap ((funLeft _ _ k').prodMap (funLeft _ _ k')) (R ⊔ (⊥ : Submodule ℂ_[p] _).prod (otherBlocksSpan j t (ψ * χ)))) (mem_comap.1 (s2 d u).2)
    rintro ⟨_, y⟩ ⟨rfl, m⟩
    refine mem_sup_right ⟨rfl, (sup_le (fun b m => ?_) (iSup₂_le fun ω a => ?_) : otherBlocksSpan j t (ψ * χ) ≤ comap (funLeft _ _ k') (otherBlocksSpan j t (ψ * χ))) m⟩
    · exact mem_sup_left ((p1_b (k := k') (fun y => by rw [← e]; exact (congrArg χ (congrFun g5 y)).trans (g2 χ c _)) m).symm ▸ m :)
    · rintro _ ⟨z, m, rfl⟩
      exact ((jk z).symm ▸ p1_y a.1 a.2.1 a.2.2 (comp_mem_cocycles_of_eq k g1 (g2 ω a.1) m) :)
  obtain ⟨⟨-, a1⟩, a2⟩ := sub_mem (s2 _ (g4 d u)) this
  rw [Prod.mk_sub_mk, sub_self] at a1 a2
  generalize S (d ∘ k) - S d ∘ k = b at a1 a2
  have a3 : b ∈ ContinuousTwistedCocycles (ψ * χ) := mem_continuousTwistedCocycles_iff₂.2 ⟨a1.1, fun x y => by simpa using a1.2 x y⟩
  obtain ⟨z, z1, ⟨_, y⟩, ⟨rfl, y1⟩, y2⟩ := mem_sup.1 a2
  obtain ⟨_, ⟨b', b1, rfl⟩, y', y3, y4⟩ := mem_sup.1 ((hX.ge.trans (sup_le (le_sup_left.trans le_sup_right) (iSup₂_le (bl M fun ω a => (mz ω a).2)))) (r3 z z1 (by simpa using congrArg Prod.fst y2)))
  refine (sub_mem_iff_left _ b1).1 ((mz _ c').1 (p1_ind hj i ji c' e' n (sub_mem a3 ((mz _ c').2 b1)) ?_))
  exact Set.mem_of_eq_of_mem (sub_eq_iff_eq_add'.2 ((congrArg Prod.snd y2).symm.trans (by rw [← add_assoc]; exact congrArg (· + y) y4.symm))) (add_mem y3 y1)
end ProPGrothendieck.VirtuallySolubleAction
