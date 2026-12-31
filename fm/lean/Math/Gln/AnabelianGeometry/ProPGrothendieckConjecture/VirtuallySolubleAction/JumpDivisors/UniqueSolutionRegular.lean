import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.UniquenessCombination
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.BoundedSections

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Submodule LinearMap Module Matrix
open scoped Classical
section
variable {X C : Type} [Field C] {R : Subring (X → C)} {d : R}
theorem unique_solution_mem_rd {I M : Type} [Fintype I] [AddCommGroup M] [Module C M] (b : Basis I C M) (T : Set (X → M → C → C)) (m : ∀ E ∈ T, (∀ x, IsLinearMap C fun w : M × C => E x w.1 w.2) ∧ (E · 0 1) ∈ RegularAwayFromZeros R d ∧ ∀ i, (E · (b i) 0) ∈ RegularAwayFromZeros R d) {y} (o : d.1 y ≠ 0)
    (u : ∀ σ, (∀ E ∈ T, E y σ 0 = 0) → σ = 0) : ∃ (e : R) (σ : X → I → C), d ∣ e ∧ e.1 y ≠ 0 ∧ (∀ i, (σ · i) ∈ RegularAwayFromZeros R e) ∧ ∀ x, e.1 x ≠ 0 → ∀ τ ε, (∀ E ∈ T, E x τ ε = 0) → τ = ε • ∑ i, σ x i • b i := by
  have k : ∀ (E : T) x c ε, E.1 x (b.equivFun.symm c) ε = (fun i => E.1 x (b i) 0) ⬝ᵥ c + ε * E.1 x 0 1 := fun E x c ε => by
    have := congrArg (((m E E.2).1 x).mk' _) (show (b.equivFun.symm c, ε) = ∑ i, c i • (b i, 0) + ε • (0, 1) by ext <;> simp [Prod.fst_sum, Prod.snd_sum])
    simpa only [map_add, map_sum, map_smul, IsLinearMap.mk'_apply, smul_eq_mul, dotProduct, mul_comm] using this
  obtain ⟨τ, h⟩ := exists_det_ne_zero_of_dotProduct_injective (fun (E : T) i => E.1 y (b i) 0) fun c q => (map_eq_zero_iff _ b.equivFun.symm.injective).1 (u _ fun E w => (k ⟨E, w⟩ y c 0).trans (by rw [q, zero_mul, add_zero]))
  let A : Matrix I I (RegularAwayFromZeros R d) := of fun i j => ⟨_, (m _ (τ i).2).2.2 j⟩
  let ev := fun x => (Pi.evalRingHom _ x).comp (RegularAwayFromZeros R d).subtype
  obtain ⟨e, e1, e2, e3⟩ := exists_dvd_inv_mem_localisedSubring A.det.2
  have dt : ∀ x, A.det.1 x = (A.map (ev x)).det := fun x => (ev x).map_det A
  refine ⟨e, fun x => (A.map (ev x))⁻¹ *ᵥ fun i => -(τ i).1 x 0 1, e1, (e2 y).2 ⟨o, (dt y).trans_ne h⟩, mulVec_apply_mem_functionSubring (fun n k => ?_) fun i => rd_le_rd_of_dvd e1 (neg_mem (m _ (τ i).2).2.1), fun x q => b.equivFun.symm.surjective.forall.2 fun c ε w => ?_⟩
  · convert mul_mem e3 (rd_le_rd_of_dvd e1 (A.adjugate n k).2) using 1
    exact funext fun x => by rw [inv_def, Ring.inverse_eq_inv, ← dt, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; rfl
  rw [← b.equivFun_symm_apply, ← map_smul, ← mulVec_smul, show (ε • fun i => -(τ i).1 x 0 1) = A.map (ev x) *ᵥ c from funext fun i => (mul_neg _ _).trans (eq_neg_of_add_eq_zero_left ((k (τ i) x c ε).symm.trans (w _ (τ i).2))).symm,
    mulVec_mulVec, nonsing_inv_mul _ ((dt x).symm.trans_ne ((e2 x).1 q).2).isUnit, one_mulVec]
theorem one_sub_mulVecLin_apply_mem {K : Type} [Fintype K] {A : X → Matrix K K C} {v : X → K → C} (u : ∀ i j, (A · i j) ∈ R) (w : ∀ y, (v · y) ∈ R) (i) : (fun Ψ => (1 - (A Ψ).mulVecLin) (v Ψ) i) ∈ R := sub_mem (w i) (mulVec_apply_mem_functionSubring u w i)
theorem exists_common_denominator_pow {I : Type} [Fintype I] {f : I → X → C} (m : ∀ i, f i ∈ RegularAwayFromZeros R d) : ∃ (n : ℕ) (g : I → R), ∀ i x, (g i).1 x = d.1 x ^ (n + 1) * f i x := by
  choose n g a using m
  refine ⟨∑ j, n j, fun i => g i * d ^ (∑ j ∈ Finset.univ.erase i, n j + 1), fun i x => (em (d.1 x = 0)).elim (fun q => by simp [q]) fun q => ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp [← a i x q]; ring
theorem exists_fin_subfamily_generating_of_isNoetherian {A M T : Type} [Ring A] [AddCommGroup M] [Module A M] [IsNoetherian A M] (G : T → M) : ∃ (n : ℕ) (t : Fin n → T), ∀ g, ∃ c : Fin n → A, ∑ j, c j • G (t j) = G g := by
  obtain ⟨s, e⟩ := (fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (span A (Set.range G)))
  choose t h using fun i : s => e.1 i.2
  exact ⟨_, t ∘ s.equivFin.symm, fun g => (mem_span_range_iff_exists_fun A).1 (span_mono (by exact fun v m => ⟨s.equivFin ⟨v, m⟩, by simp [h]⟩) (e.2.le (subset_span ⟨g, rfl⟩)))⟩
end
theorem sb_comp_of_st {p : ℕ} [Fact p.Prime] {O V : Type} [Group O] [TopologicalSpace O] [Group V] [TopologicalSpace V] {N} {Y : Fa p O} (h : sat Y = Y) (χ : Pt p V → Pt p O) (u : ∀ φ ∈ BoundedCharacterFunctions p O, (fun Ψ => φ (χ Ψ)) ∈ BoundedCharacterFunctions p V)
    (s : ∀ Ψ : Pt p V, Continuous Ψ → IsStableCocycleSubmodule N (χ Ψ) (Y (χ Ψ))) : IsBoundedStableFamily N χ fun Ψ => Y (χ Ψ) := by
  refine ⟨(fun (t : Pt p O → O → ℂ_[p]) Ψ => t (χ Ψ)) '' {s | (∀ y, (s · y) ∈ BoundedCharacterFunctions p O) ∧ (∀ χ : Pt p O, Continuous χ → s χ ∈ ContinuousTwistedCocycles χ) ∧ HoldsOffThinSet fun χ => s χ ∈ Y χ}, by rintro _ ⟨s, m, rfl⟩ y; exact u _ (m.1 y), fun Ψ c => ⟨(congrFun h _).symm.trans ?_, s Ψ c⟩⟩
  rw [sat, Set.image_image]
  congr 2
  exact Set.ext fun c => ⟨fun ⟨s, a, b, c, e⟩ => ⟨s, ⟨a, b, c⟩, e.symm⟩, fun ⟨s, m, e⟩ => ⟨s, m.1, m.2.1, m.2.2, e.symm⟩⟩
set_option maxHeartbeats 1000000 in
theorem uniqueSolutionRegular_of_deepGroupProperties (kr : BoundedRingNoetherianFactorial) (kz : SectionsFoxVectorsFibres) (kp : PrimitivesFromValuesAndPairing) (ke : DeepGroupProperties) : SplittingsReadOnFiniteRegularForms := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ₀ h6 h7 U₀ h8 h9 O le op g₁ x ξ K Y ψ χ Ψ₀ ux hK sY st hΨ c0 o1 o2 o3 ⟨φ₀, f1, ⟨z₀, _, f2, f3⟩, f4⟩ ft
  let _ : DecidableEq (Fin g₁ ⊕ Fin g₁) := fun a b => Classical.propDecidable (a = b)
  have fv := (kf_holds p Q g a b G₀ h1 h2 h3 h4 h5 O O op op).2.1
  obtain ⟨no, ⟨dm, -⟩, -, bf, -, mb⟩ := kr p _ fv
  obtain ⟨N, nO, cN⟩ : ∃ N ≤ O, MarkedSurfaceGroups.IsOpenCharacteristicSubgroup N := let ⟨_, _, _, w⟩ := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5 ⊤ isOpen_univ; exists_le_cr_of_ub (ub_of_uv h2 w) op
  obtain ⟨r, r1, r2⟩ := ((ke p Q g a b G₀ h1 h2 h3 h4 h5 E κ₀ h6 h7 U₀ h8 h9 O le op).2 N nO cN).2.2 K hK
  obtain rfl := funext fun Ψ => (hΨ Ψ).1
  obtain rfl := funext fun Ψ => (hΨ Ψ).2
  have := (ub_of_uv h2 ux).1
  obtain ⟨θ, t⟩ := exists_monoidHom_vl_eq_apply (p := p) (MonoidHom.inl O O)
  obtain ⟨θ', t'⟩ := exists_monoidHom_vl_eq_apply (p := p) (MonoidHom.inr O O)
  let ψ : ContinuousCharacterPoint p (O × O) → Pt p O := fun Ψ => Ψ.1.comp (.inl _ _)
  let χ : ContinuousCharacterPoint p (O × O) → Pt p O := fun Ψ => Ψ.1.comp (.inr _ _)
  have eψ : ∀ Ψ, ψ Ψ = (vl Ψ).toMonoidHom.comp θ := fun Ψ => MonoidHom.ext fun y => (t Ψ _).symm
  have eχ : ∀ Ψ, χ Ψ = (vl Ψ).toMonoidHom.comp θ' := fun Ψ => MonoidHom.ext fun y => (t' Ψ _).symm
  have m1 : ∀ y, (ψ · y) ∈ Br p _ := fun y => Set.mem_of_eq_of_mem (funext fun Ψ => (t Ψ y).symm) (θ y).2
  have m2 : ∀ y, (χ · y) ∈ Br p _ := fun y => Set.mem_of_eq_of_mem (funext fun Ψ => (t' Ψ y).symm) (θ' y).2
  have m3 : ∀ y, (fun Ψ => (ψ Ψ * χ Ψ) y) ∈ Br p _ := fun y => mul_mem (m1 y) (m2 y)
  have c1 : ∀ Ψ, Continuous (ψ Ψ) := fun Ψ => Ψ.2.comp (Continuous.prodMk_left 1)
  have c2 : ∀ Ψ, Continuous (χ Ψ) := fun Ψ => Ψ.2.comp (Continuous.prodMk_right 1)
  have c3 : ∀ Ψ, Continuous (ψ Ψ * χ Ψ :) := fun Ψ => (c1 Ψ).mul (c2 Ψ)
  have F1 : ∃ (j : O → O × O) (ζ : Pt p O), Continuous j ∧ ζ ∈ FiniteOrderCharacters₂ p O ∧ ∀ Ψ y, vl Ψ (θ y) = Ψ.1 (j y) * ζ y := ⟨_, 1, Continuous.prodMk_left 1, IsLocallyConstant.const 1, fun Ψ y => (t Ψ _).trans (mul_one _).symm⟩
  have F2 : ∃ (j : O → O × O) (ζ : Pt p O), Continuous j ∧ ζ ∈ FiniteOrderCharacters₂ p O ∧ ∀ Ψ y, vl Ψ (θ' y) = Ψ.1 (j y) * ζ y := ⟨_, 1, Continuous.prodMk_right 1, IsLocallyConstant.const 1, fun Ψ y => (t' Ψ _).trans (mul_one _).symm⟩
  obtain ⟨κ, k1, k2⟩ := kp p Q g a b G₀ h1 h2 h3 h4 h5 O g₁ x ξ _ ux fv θ θ' F1 F2
  choose α β k1 using k1
  obtain ⟨-, z1, z2⟩ := kz p Q g a b G₀ h1 h2 h3 h4 h5 O g₁ x ξ _ ux fv θ F1
  choose α1 _ z1 using z1
  choose α2 _ z3 using (kz p Q g a b G₀ h1 h2 h3 h4 h5 O g₁ x ξ _ ux fv θ' F2).2.1
  have up : ∀ φ ∈ BoundedCharacterFunctions p O, (fun Ψ : Pt p (O × O) => φ (Ψ.comp (.inr _ _))) ∈ BoundedCharacterFunctions p (O × O) := fun φ m => by
    simpa only [Function.comp_def] using mb O (fun y => (1, y)) (fun Ψ => Ψ.comp (.inr _ _)) 1 (IsLocallyConstant.const 1) (Continuous.prodMk_right 1) (by simp) φ m
  obtain ⟨T, d1, d2, d3⟩ := exists_bounded_sections_span_eq (sb_comp_of_st sY (fun Ψ : Pt p (O × O) => Ψ.comp (.inr _ _)) up fun Ψ c => st _ (c2 ⟨Ψ, c⟩)) m2
  let a1 := fun (s : CocycleSectionsAlongFamily θ) (Ψ : ContinuousCharacterPoint p _) => vl Ψ ∘ s.1
  have a3 : ∀ Ψ, ψ Ψ ≠ 1 → ContinuousTwistedCocycles (ψ Ψ) = span _ (Set.range (a1 · Ψ)) := fun Ψ o => ((z2 Ψ _ (eψ Ψ)).2.1 o).1.trans (congrArg _ (Set.image_eq_range _ _))
  let R := (Br p (O × O)).toSubring
  have : IsDomain R := dm
  let y : ContinuousCharacterPoint p (O × O) := ⟨Ψ₀, c0⟩
  replace o1 : ψ y ≠ 1 := o1
  replace o2 : χ y ≠ 1 := o2
  replace o3 : ψ y * χ y ≠ 1 := o3
  have ix := fun {ψ : Pt p O} => cocycle_eq_zero_of_comp_eq_zero (ψ := ψ) (ub_of_uv h2 ux)
  have bz : ∀ {ψ : Pt p O}, Continuous ψ → TwistedCoboundaries ψ ≤ ContinuousTwistedCocycles ψ := fun c => (st _ c).1.trans (st _ c).2.1
  obtain ⟨w1, u1⟩ := DFunLike.ne_iff.1 o1
  obtain ⟨w2, u2⟩ := DFunLike.ne_iff.1 o2
  obtain ⟨w3, u3⟩ := DFunLike.ne_iff.1 o3
  let d₀ : R := (⟨_, m1 w1⟩ - 1) * ((⟨_, m2 w2⟩ - 1) * (⟨_, m3 w3⟩ - 1))
  have n0 : d₀.1 y ≠ 0 := mul_ne_zero (sub_ne_zero.2 u1) (mul_ne_zero (sub_ne_zero.2 u2) (sub_ne_zero.2 u3))
  have n1 : ∀ Ψ, d₀.1 Ψ ≠ 0 → ψ Ψ ≠ 1 ∧ χ Ψ ≠ 1 ∧ ψ Ψ * χ Ψ ≠ 1 := fun Ψ o => (mul_ne_zero_iff.1 o).imp (DFunLike.ne_iff.2 ⟨w1, sub_ne_zero.1 ·⟩) fun o => (mul_ne_zero_iff.1 o).imp (DFunLike.ne_iff.2 ⟨w2, sub_ne_zero.1 ·⟩) (DFunLike.ne_iff.2 ⟨w3, sub_ne_zero.1 ·⟩)
  obtain ⟨e0, P0, v0, y0, p0⟩ := exists_matrix_pj_mem_rd (R := R) (y := y) x (s := fun (_ : Unit) Ψ => ⇑(ψ Ψ) - 1) (fun _ y => sub_mem (m1 y) (one_mem _)) (A := fun Ψ => TwistedCoboundaries (ψ Ψ)) (fun Ψ => congrArg _ Set.range_const.symm) (fun Ψ c m => ix c (bz (c1 Ψ) m)) n0
    (fun Ψ o => (finrank_coboundaries_of_ne_one (n1 Ψ o).1).trans (finrank_coboundaries_of_ne_one o1).symm) n0
  obtain ⟨e1, P1, v1, y1, p1⟩ := exists_matrix_pj_mem_rd (R := R) (y := y) x (s := a1) (fun s y => (s.1 y).2) (A := fun Ψ => span _ (Set.range (a1 · Ψ))) (fun _ => rfl) (fun Ψ c m => ix c (span_le.2 (Set.range_subset_iff.2 fun s => (z2 Ψ _ (eψ Ψ)).1 _ s.2) m)) n0
    (fun Ψ o => by rw [← a3 _ (n1 Ψ o).1, ← a3 y o1, ((z2 Ψ _ (eψ Ψ)).2.1 (n1 Ψ o).1).2, ((z2 y _ (eψ y)).2.1 o1).2]) y0
  obtain ⟨e2, P2, v2, y2, p2⟩ := exists_matrix_pj_mem_rd (R := R) (y := y) x d2 d3 (fun Ψ c m => ix c ((st _ (c2 Ψ)).2.1 m)) (φ := ⟨_, (bf _).1 (up _ f1)⟩) (z := ⟨z₀.comp (.snd _ _), f2.comp continuous_snd⟩) ((congrArg φ₀ (MonoidHom.ext fun _ => rfl)).trans_ne f3) (fun Ψ o => f4 _ trivial (c2 Ψ) o) y1
  obtain ⟨d, P4, v4, y4, p4⟩ := exists_matrix_pj_mem_rd (R := R) (y := y) x (s := fun (_ : Unit) Ψ => ⇑(ψ Ψ * χ Ψ) - 1) (fun _ y => sub_mem (m3 y) (one_mem _)) (A := fun Ψ => TwistedCoboundaries (ψ Ψ * χ Ψ)) (fun Ψ => congrArg _ Set.range_const.symm)
    (fun Ψ c m => ix c (bz (c3 Ψ) m)) n0 (fun Ψ o => (finrank_coboundaries_of_ne_one (n1 Ψ o).2.2).trans (finrank_coboundaries_of_ne_one o3).symm) y2
  replace v2 := v2.trans v4
  replace v1 := v1.trans v2
  have dv : ∀ {c e : R} {Ψ}, c ∣ e → e.1 Ψ ≠ 0 → c.1 Ψ ≠ 0 := fun ⟨_, h⟩ o => left_ne_zero_of_mul ((congrFun (congrArg Subtype.val h) _).symm.trans_ne o)
  replace n1 := fun Ψ (o : d.1 Ψ ≠ 0) => n1 Ψ (dv (v0.trans v1) o)
  let μ := fun i Ψ => Sum.elim (fun i => -((ψ Ψ * χ Ψ) (x (.inr i)) - 1)) (fun i => (ψ Ψ * χ Ψ) (x (.inl i)) - 1) i
  let Z := functionCoordinates x x (fun y i => (α y i).1) (fun y i j => (β y i j).1) μ (fun i j => (κ i j).1) ![P0, P1] ![P2, P2, P4, P4]
  have f := fun (e : R) {σ ε} g1 g2 {v c} => functionCoordinates_Phi_mem_subring x x _ _ μ (fun i j => (κ i j).1) ![P0, P1] ![P2, P2, P4, P4] (S := RegularAwayFromZeros R e) (σ := σ) (ε := ε) (v := v) (c := c) (MonoidHom.id O) (fun y i => le_localisedSubring (α y i).2) (fun y i j => le_localisedSubring (β y i j).2) g1 g2
  have fx := fun (k : K) => (r2 k).2.2
  let W : ∀ Ψ, d.1 Ψ ≠ 0 → SplittingPointData p O O K := fun Ψ o => ⟨.id O, fun k => (r k).toMonoidHom, fun k => (r k).toMonoidHom, ψ Ψ, ψ Ψ, χ Ψ, ContinuousTwistedCocycles (ψ Ψ), Y (χ Ψ), Y (χ Ψ), TwistedCoboundaries (ψ Ψ * χ Ψ), continuous_id, fun k => (r2 k).1, fun _ => rfl, rfl,
    fun k y => ⟨fx k _ (c1 Ψ) y, fx k _ (c2 Ψ) y⟩, (n1 Ψ o).1, (n1 Ψ o).2.1, ⟨bz (c1 Ψ), le_rfl, by rintro _ ⟨k, rfl⟩ c m; exact mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 m).1.comp (r2 k).1, fun a b => by simp [(mem_continuousTwistedCocycles_iff₂.1 m).2, fx k _ (c1 Ψ)]⟩⟩,
    (r1 ▸ st _ (c2 Ψ) :), (r1 ▸ st _ (c2 Ψ) :), ⟨le_rfl, bz (c3 Ψ), by
      rintro _ ⟨k, rfl⟩ c m; obtain ⟨s, rfl⟩ := mem_span_singleton.1 m; exact Set.mem_of_eq_of_mem (funext fun y => congrArg (fun t => s • (t - 1)) (fx k (ψ Ψ * χ Ψ) (c3 Ψ) y)) m⟩, le_rfl, fun _ _ e => Set.mem_of_eq_of_mem e (zero_mem _), (absurd · (n1 Ψ o).1)⟩
  have ok : ∀ Ψ o, (Z Ψ).CoordinatesDeterminePrimitives (W Ψ o) := fun Ψ o => ⟨fun v m c n => (functionCoordinates_spec (ω := ψ Ψ * χ Ψ) (fun _ => ⟨rfl, rfl⟩) v c).imp (fun t b o => t b fun y => k1 y Ψ _ _ v c b (eψ Ψ) (eχ Ψ) m n o) fun t w => ((k2 Ψ _ _ (eψ Ψ) (eχ Ψ)).1 v m c n w).trans (t w), ix, ix,
    (p0 d v1).2 Ψ o, (congrArg (ProjectsOntoValues x · _) (a3 Ψ (n1 Ψ o).1)).mpr ((p1 d v2).2 Ψ o), (p2 d v4).2 Ψ o, (p2 d v4).2 Ψ o, (p4 d dvd_rfl).2 Ψ o, (p4 d dvd_rfl).2 Ψ o⟩
  obtain ⟨_, γ, c, u⟩ := exists_in_of_ft (Y := W y y4) rfl (r1 ▸ ft :) rfl
  obtain ⟨c, u⟩ := exists_algebraic_uniqueness_combination (ok y y4) rfl γ u
  obtain ⟨E, s1, s2⟩ := functionCoordinates_iff_linear_system x x _ _ μ _ ![P0, P1] ![P2, P2, P4, P4] (Γ := Empty) (.id O) nofun nofun ψ χ a1 d1 d1 (fun y i => le_localisedSubring (d := d) (α y i).2) (fun y i j => le_localisedSubring (β y i j).2)
    (fun i => le_localisedSubring (by cases i; exacts [neg_mem (sub_mem (m3 _) (one_mem _)), sub_mem (m3 _) (one_mem _)])) (fun i j => le_localisedSubring (κ i j).2) (Fin.forall_fin_two.2 ⟨(p0 d v1).1, (p1 d v2).1⟩)
    (fun n => by fin_cases n; exacts [(p2 d v4).1, (p2 d v4).1, (p4 d dvd_rfl).1, (p4 d dvd_rfl).1]) (fun y => le_localisedSubring (m1 y)) (fun y => le_localisedSubring (m2 y)) (fun s y => le_localisedSubring (s.1 y).2) (fun b y => le_localisedSubring (d2 b y)) fun b y => le_localisedSubring (d2 b y)
  let E' := E ∪ Set.range fun b : CocycleSectionsAlongFamily θ × T × _ => fun Ψ σ ε => (1 - (Z Ψ).PB) ((∑ i, algebraMap _ ℂ_[p] (c i) • ((Z Ψ).Φ σ ε (MonoidHom.id O) (a1 b.1 Ψ ∘ r (γ i)) (d1 b.2.1 Ψ ∘ r (γ i)) - (Z Ψ).Φ σ ε (MonoidHom.id O) (a1 b.1 Ψ) (d1 b.2.1 Ψ) ∘ r (γ i))) ∘ x) b.2.2
  have ph : ∀ Ψ o σ ε S, (W Ψ o).e0.IsPrimitiveSection ε S → (∀ v ∈ ContinuousTwistedCocycles (ψ Ψ), ∀ c ∈ Y (χ Ψ), S v c ∘ x = σ (v ∘ x) (c ∘ x)) → ∀ k, ∀ v ∈ ContinuousTwistedCocycles (ψ Ψ), ∀ c ∈ Y (χ Ψ),
      (Z Ψ).Φ σ ε (MonoidHom.id O) (v ∘ r k) (c ∘ r k) - (Z Ψ).Φ σ ε (MonoidHom.id O) v c ∘ r k = (W Ψ o).df k S v c := fun Ψ o σ ε S s e k v m c n => by
    have : ∀ v ∈ ContinuousTwistedCocycles (ψ Ψ), ∀ c ∈ Y (χ Ψ), (Z Ψ).Φ σ ε (MonoidHom.id O) v c = S v c := fun v m c n => by
      rw [((ok Ψ o).1 _ ((W Ψ o).zj ε m) c ((W Ψ o).sC.2.1 n)).1 _ (s v m c n).1, show S v c ∘ (Z Ψ).x = _ from e v m c n, map_smul]; rfl
    exact congrArg₂ (· - · ∘ r k) (this _ ((W Ψ o).sA.2.2 _ ⟨k, rfl⟩ v m) _ ((W Ψ o).sC.2.2 _ ⟨k, rfl⟩ c n)) (this v m c n)
  have s3 : ∀ Ψ o σ ε, (∀ e ∈ E', e Ψ σ ε = 0) ↔ (Z Ψ).ProjectedBilinearMap σ = 0 ∧ ∃ S, (W Ψ o).e0.IsPrimitiveSection ε S ∧ (∀ v ∈ ContinuousTwistedCocycles (ψ Ψ), ∀ c ∈ Y (χ Ψ), S v c ∘ x = σ (v ∘ x) (c ∘ x)) ∧
      ∑ i, (algebraMap _ ℂ_[p] ∘ c) i • (W Ψ o).df (γ i) S ∈ mp (ContinuousTwistedCocycles (ψ Ψ)) (Y (χ Ψ)) (TwistedCoboundaries (ψ Ψ * χ Ψ)) := fun Ψ o σ ε => by
    rw [forall_mem_union_iff_and, ← s2 Ψ (W Ψ o).e0 (ok Ψ o) rfl (funext nofun) (funext nofun) rfl rfl (c2 Ψ) (a3 Ψ (n1 Ψ o).1) (d3 Ψ) (d3 Ψ), and_comm (a := PointCoordinates.Gd _ _ _ _), and_assoc, PointCoordinates.Gd, ← exists_and_right]
    refine and_congr_right' (exists_congr fun S => and_assoc.trans (and_congr_right fun s => and_congr_right fun e => ?_))
    have ma := fun s => (a3 Ψ (n1 Ψ o).1).ge (subset_span ⟨s, rfl⟩)
    have md := fun s => (d3 Ψ).ge (subset_span ⟨s, rfl⟩)
    have k := fun a b => PointCoordinates.mm (ok Ψ o) (ok Ψ o).2.2.2.2.2.2.2.2 (W Ψ o).sD.2.1 ((sum_mem (t := Finset.univ) fun i _ => smul_mem _ ((algebraMap _ ℂ_[p] ∘ c) i) ((W Ψ o).dH (character_action_apply_eq rfl) s (γ i))).1 (ma a) (md b))
    simp only [Set.forall_mem_range, Prod.forall, ph Ψ o σ ε S s e _ _ (ma _) _ (md _)]
    exact ⟨fun h v m c n => bilinear_mem_of_mem_span_range _ (fun a b => (k a b).1 (funext fun i => by simp only [LinearMap.sum_apply]; exact h a b i)) v ((a3 Ψ (n1 Ψ o).1).le m) c ((d3 Ψ).le n),
      fun h a b i => by have := congrFun ((k a b).2 (h (ma a) (md b))) i; simp only [LinearMap.sum_apply] at this; exact this⟩
  have s4 : ∀ Ψ o ε S, (W Ψ o).e0.IsPrimitiveSection ε S → ∑ i, (algebraMap _ ℂ_[p] ∘ c) i • (W Ψ o).df (γ i) S ∈ mp (ContinuousTwistedCocycles (ψ Ψ)) (Y (χ Ψ)) (TwistedCoboundaries (ψ Ψ * χ Ψ)) → ∃ σ, ∃ S' ∈ mp (ContinuousTwistedCocycles (ψ Ψ)) (Y (χ Ψ)) (TwistedCoboundaries (ψ Ψ * χ Ψ)), (∀ e ∈ E', e Ψ σ ε = 0) ∧
      ∀ v ∈ ContinuousTwistedCocycles (ψ Ψ), ∀ c ∈ Y (χ Ψ), (S v c - S' v c) ∘ x = σ (v ∘ x) (c ∘ x) := fun Ψ o ε S s q => by
    obtain ⟨σ, e⟩ := PointCoordinates.ex (ok Ψ o) S
    obtain ⟨S', s', e'⟩ := PointCoordinates.p1 (ok Ψ o) σ
    have m : S' ∈ mp (ContinuousTwistedCocycles (ψ Ψ)) (Y (χ Ψ)) (TwistedCoboundaries (ψ Ψ * χ Ψ)) := fun v m c n => (s' v m c n).1
    have e'' := fun v m c n => congrArg₂ (· - ·) (e v m c n) (e' v m c n)
    refine ⟨σ - (Z Ψ).ProjectedBilinearMap σ, S', m, (s3 Ψ o _ ε).2 ⟨(PointCoordinates.p3 (Y := (W Ψ o).e0) (ok Ψ o) ⟨S, s, e⟩).2, S - S', fun v m' c n => ?_, e'', ?_⟩, e''⟩
    · obtain ⟨a1, a2, a3, -⟩ := s v m' c n
      exact ⟨sub_zero (ε • v ∘ _) ▸ pr_sub₂ a1 (pr_zero_iff_mem_cocycles.2 ((W Ψ o).sD.2.1 (m m' n))), Set.mem_of_eq_of_mem (sub_add_eq_add_sub _ _ _) (sub_mem a2 (m ((W Ψ o).sA.1 (sub_one_mem_coboundaries _)) n)),
        Set.mem_of_eq_of_mem (sub_right_comm _ _ _) (sub_mem a3 (m m' ((W Ψ o).sC.1 (sub_one_mem_coboundaries _)))), nofun⟩
    simp only [map_sub, smul_sub, Finset.sum_sub_distrib]
    exact sub_mem q (sum_mem fun i _ => smul_mem _ _ ((W Ψ o).dm _ ((W Ψ o).sA.2.2 _ ⟨_, rfl⟩) ((W Ψ o).sC.2.2 _ ⟨_, rfl⟩) ((W Ψ o).sD.2.2 _ ⟨_, rfl⟩) _ m))
  obtain ⟨e, σ, v5, y5, q1, q2⟩ := unique_solution_mem_rd (bilinearMapBasis p _ _) E' (by
    have rg : ∀ (b : CocycleSectionsAlongFamily θ × T × _) (σ : CoordinateBilinearMap₂ p _ _) ε, (∀ a b i, (fun _ => σ (Pi.single a 1) (Pi.single b 1) i) ∈ RegularAwayFromZeros R d) → (fun _ => ε) ∈ RegularAwayFromZeros R d → (fun Ψ => (1 - (Z Ψ).PB) ((∑ i, algebraMap _ ℂ_[p] (c i) •
        ((Z Ψ).Φ σ ε (MonoidHom.id O) (a1 b.1 Ψ ∘ r (γ i)) (d1 b.2.1 Ψ ∘ r (γ i)) - (Z Ψ).Φ σ ε (MonoidHom.id O) (a1 b.1 Ψ) (d1 b.2.1 Ψ) ∘ r (γ i))) ∘ x) b.2.2) ∈ RegularAwayFromZeros R d := fun b σ ε g1 g2 => by
      refine one_sub_mulVecLin_apply_mem (A := P4) (p4 d dvd_rfl).1 (fun l => ?_) _
      simp only [Function.comp_apply, Finset.sum_apply]
      exact sum_fun_mem_subring fun i => mul_mem (le_localisedSubring (d := d) ((Br p (O × O)).algebraMap_mem (c i))) (sub_mem (f d (σ := fun _ => σ) g1 g2 (fun y => le_localisedSubring (b.1.1 (r (γ i) y)).2) (fun y => le_localisedSubring (d2 b.2.1 (r (γ i) y))) (x l))
        (f d (σ := fun _ => σ) g1 g2 (fun y => le_localisedSubring (b.1.1 y).2) (fun y => le_localisedSubring (d2 b.2.1 y)) (r (γ i) (x l))))
    rintro _ (m | ⟨b, rfl⟩)
    · exact s1 _ m
    refine ⟨fun Ψ => isLinearMap_end_apply_comp _ _ _ _ fun y => ⟨fun u v => ?_, fun c u => ?_⟩, rg b 0 1 (fun _ _ _ => zero_mem _) (one_mem _), fun i => rg b _ 0 (const_bilinearMapBasis_mem_subring i) (zero_mem _)⟩ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, PointCoordinates.f1, PointCoordinates.f2, Finset.sum_apply, ← Finset.sum_add_distrib, Finset.smul_sum] <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul] <;> ring) y4 fun σ o => by
    obtain ⟨z, S, s, e, q⟩ := (s3 y y4 σ 0).1 o
    exact (PointCoordinates.p2 (ok y y4) ⟨S, fun v m c n => have := u S ((W y y4).mH.2 s) q m n; ⟨this, fun _ => this⟩, e⟩).symm.trans z
  let τ := fun Ψ => ∑ i, σ Ψ i • bilinearMapBasis p _ _ i
  let l1 := fun a Ψ => of (fun y i => (α1 y i).1 Ψ) *ᵥ P1 Ψ *ᵥ Pi.single a 1
  let l2 := fun a Ψ => of (fun y i => (α2 y i).1 Ψ) *ᵥ P2 Ψ *ᵥ Pi.single a 1
  have g1 : ∀ a b i, (fun Ψ => τ Ψ (Pi.single a 1) (Pi.single b 1) i) ∈ RegularAwayFromZeros R e := fun a b i => by simp only [τ, LinearMap.sum_apply, Finset.sum_apply]; exact sum_fun_mem_subring fun l => mul_mem (q1 l) (const_bilinearMapBasis_mem_subring l a b i)
  have j1 : ∀ a y, (l1 a · y) ∈ RegularAwayFromZeros R e := fun a => mulVec_apply_mem_functionSubring (fun y i => le_localisedSubring (α1 y i).2) (mulVec_apply_mem_functionSubring (p1 e (v2.trans v5)).1 (const_single_mem_subring a))
  have j2 : ∀ a y, (l2 a · y) ∈ RegularAwayFromZeros R e := fun a => mulVec_apply_mem_functionSubring (fun y i => le_localisedSubring (α2 y i).2) (mulVec_apply_mem_functionSubring (p2 e (v4.trans v5)).1 (const_single_mem_subring a))
  choose n G hG using fun k : K => exists_common_denominator_pow fun i : _ × _ × _ => sub_mem (f e (ε := 1) g1 (one_mem _) (fun y => j1 i.1 (r k y)) (fun y => j2 i.2.1 (r k y)) (x i.2.2)) (f e (ε := 1) g1 (one_mem _) (j1 i.1) (j2 i.2.1) (r k (x i.2.2)))
  have : IsNoetherianRing R := no
  obtain ⟨m, ι, hι⟩ := exists_fin_subfamily_generating_of_isNoetherian (A := R) G
  have ex : ∀ f : R, ∃ φ ∈ BoundedCharacterFunctions p (O × O), ∀ Ψ : ContinuousCharacterPoint p _, φ Ψ.1 = f.1 Ψ := fun f => have e := Subtype.val_injective.extend_apply f.1 0; ⟨Function.extend Subtype.val f.1 0, (bf _).2 (Set.mem_of_eq_of_mem (funext e) f.2), e⟩
  choose ef e1' e2' using ex
  refine ⟨m, fun j a b Ψ y => ef (∑ i, ⟨_, (α y i).2⟩ * G (ι j) (a, b, i)) Ψ, ef e, e1' _, (e2' e y).trans_ne y5, fun _ _ _ _ => e1' _, fun Ψ' c' => ?_⟩
  obtain ⟨Ψ, rfl⟩ : ∃ Ψ : ContinuousCharacterPoint p _, Ψ.1 = Ψ' := ⟨⟨_, c'⟩, rfl⟩
  have gl : ∀ k a b, (fun y => ef (∑ i, ⟨_, (α y i).2⟩ * G k (a, b, i)) Ψ.1) = (Z Ψ).L fun i => (G k (a, b, i)).1 Ψ := fun k a b => funext fun y => (e2' _ Ψ).trans (by rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]; rfl)
  simp only [gl, e2' e]
  by_cases o' : e.1 Ψ = 0
  · exact ⟨fun j a b => Set.mem_of_eq_of_mem ((congrArg _ (funext fun i => by rw [hG, o']; simp)).trans (map_zero _)) (zero_mem _), (absurd o' ·)⟩
  have o := dv v5 o'
  have u : (W Ψ o).CombinationGivesUniqueness γ (algebraMap _ _ ∘ c) := fun S s q v m c n => by
    obtain ⟨σ, S', m', q, w⟩ := s4 Ψ o 0 S ((W Ψ o).mH.1 s) q
    rw [q2 Ψ o' _ _ q, zero_smul] at w
    exact Set.mem_of_eq_of_mem (s := (TwistedCoboundaries (ψ Ψ * χ Ψ) : Set _)) (sub_eq_zero.1 (ix _ (sub_mem (s.1 m n) ((W Ψ o).sD.2.1 (m' m n))) (w v m c n))) (m' m n)
  obtain ⟨w, hw⟩ : ∃ w, (Z Ψ).μ w = 1 := surjective_iff_ne_zero.2 (fun q => (n1 Ψ o).2.2 (DFunLike.ext' (sub_eq_zero.1 (ix _ ((W Ψ o).sD.2.1 (sub_one_mem_coboundaries _)) (funext fun i => by
    have t : ∀ i, μ i Ψ = 0 := fun i => by simpa [Z, functionCoordinates] using LinearMap.congr_fun q (Pi.single i 1)
    cases i
    exacts [t (.inr _), neg_eq_zero.1 (t (.inl _))]))))) 1
  obtain ⟨S, s, q⟩ := exists_solution_combination_mem_coboundaries (ok Ψ o) rfl γ (c2 Ψ) hw u
  obtain ⟨_, -, -, q, -⟩ := s4 Ψ o 1 S s q
  rw [q2 Ψ o' _ _ q, one_smul] at q
  obtain ⟨-, S, s, w, q⟩ := (s3 Ψ o _ 1).1 q
  have lf : ∀ {ω : Pt p O} {M : Submodule ℂ_[p] (O → ℂ_[p])} {P : Matrix _ _ ℂ_[p]} {A : Matrix O _ ℂ_[p]}, ProjectsOntoValues x M P.mulVecLin → M ≤ ContinuousTwistedCocycles ω → (∀ c ∈ ContinuousTwistedCocycles ω, c = A *ᵥ (c ∘ x)) →
      (∀ a, A *ᵥ P *ᵥ Pi.single a 1 ∈ M) ∧ ∀ c ∈ M, c = ∑ a, c (x a) • A *ᵥ P *ᵥ Pi.single a 1 := fun {_ M P A} h l k => ⟨fun a => let ⟨c, m, e⟩ := h.1 (Pi.single a 1); Set.mem_of_eq_of_mem ((congrArg (A *ᵥ ·) e).trans (k c (l m)).symm) m,
    fun c m => (k c (l m)).trans ((congrArg (A *ᵥ ·) (h.2 c m).symm).trans (by conv_lhs => rw [pi_eq_sum_univ' (c ∘ x)]
                                                                               simp only [mulVecLin_apply, mulVec_sum, mulVec_smul, Function.comp_apply]))⟩
  obtain ⟨i1, i2⟩ := lf (P := P1 Ψ) (A := of fun y i => (α1 y i).1 Ψ) (ok Ψ o).2.2.2.2.1 le_rfl fun c m => funext fun y => z1 y Ψ c (eψ Ψ ▸ m)
  obtain ⟨i3, i4⟩ := lf (P := P2 Ψ) (A := of fun y i => (α2 y i).1 Ψ) ((p2 d v4).2 Ψ o) (W Ψ o).sC.2.1 fun c m => funext fun y => z3 y Ψ c (eχ Ψ ▸ m)
  have dz := fun k a b => ((W Ψ o).dH (character_action_apply_eq rfl) s k).1 (i1 a) (i3 b)
  have g2 : ∀ k a b, ((Z Ψ).L fun i => (G k (a, b, i)).1 Ψ) = e.1 Ψ ^ (n k + 1) • (W Ψ o).df k S (l1 a Ψ) (l2 b Ψ) := fun k a b => by
    rw [← PointCoordinates.lx (ok Ψ o) (dz k a b), ← map_smul]
    exact congrArg _ (funext fun i => (hG k _ Ψ).trans (congrArg (_ * ·) (congrFun (ph Ψ o _ 1 S s w k _ (i1 a) _ (i3 b)) (x i))))
  refine ⟨fun j a b => (g2 _ a b).symm ▸ smul_mem _ _ (dz _ a b), fun _ A C D sA sC l sD => (r1 ▸ splitting_iff_forall_difference_mem (ok Ψ o) rfl γ u s q (r1 ▸ sA :) (r1 ▸ sC :) (r1 ▸ sD :) sA.2.1 l :).trans ?_⟩
  have g3 : ∀ k, ∀ v ∈ A, ∀ c ∈ C, ∑ a, ∑ b, (v (x a) * c (x b)) • ((Z Ψ).L fun i => (G k (a, b, i)).1 Ψ) = e.1 Ψ ^ (n k + 1) • (W Ψ o).df k S v c := fun k v m c n => by
    conv_rhs => rw [i2 v (sA.2.1 m), i4 c (l n)]
    simp only [g2, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => congrArg₂ (· • ·) (by ring) rfl
  refine ⟨fun h j v m c n => (g3 _ v m c n).symm ▸ smul_mem _ _ (h _ m n), fun h k v m c n => (D.smul_mem_iff (pow_ne_zero _ o')).1 (Set.mem_of_eq_of_mem (g3 k v m c n).symm ?_)⟩
  obtain ⟨t, ht⟩ := hι k
  refine Set.mem_of_eq_of_mem ?_ (D.sum_mem (t := Finset.univ) fun j _ => D.smul_mem ((t j).1 Ψ) (h j v m c n))
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm (γ := Fin _)]
  refine Finset.sum_congr rfl fun a _ => (Finset.sum_congr rfl fun b _ => ?_).trans Finset.sum_comm
  simp only [smul_comm ((t _).1 Ψ), ← Finset.smul_sum, ← map_smul, ← map_sum, ← ht]
  exact congrArg _ (congrArg _ (funext fun i => by simp))
end ProPGrothendieck.VirtuallySolubleAction
