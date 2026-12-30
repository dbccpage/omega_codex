import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Rigidity.Statement

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Classical
theorem conj_action_intertwines_and_adjoin_eq_top {R Γ G H H' : Type} [Field R] [Group Γ] [Group G] [AddCommGroup H] [Module R H] [AddCommGroup H'] [Module R H'] (φ : H ≃ₗ[R] H') (η : Γ →* Module.End R H) (f : G →* Γ) :
    ∃ η' : Γ →* Module.End R H', (∀ a l, φ.symm (η' a l) = η a (φ.symm l)) ∧ (∀ a l, η' a (φ l) = φ (η a l)) ∧ (Algebra.adjoin R (Set.range (η'.comp f)) = ⊤ → Algebra.adjoin R (Set.range η) = ⊤) := by
  let A := φ.conjAlgEquiv R
  refine ⟨(A : Module.End R H →* Module.End R H').comp η, fun _ _ => φ.symm_apply_apply _, fun a l => congrArg (fun t => φ (η a t)) (φ.symm_apply_apply l), fun a => eq_top_iff.2 fun t _ => ?_⟩
  have : Algebra.adjoin R (Set.range (((A : Module.End R H →* Module.End R H').comp η).comp f)) ≤ (Algebra.adjoin R (Set.range η)).map (A : Module.End R H →ₐ[R] Module.End R H') :=
    Algebra.adjoin_le (by rintro _ ⟨γ, rfl⟩; exact ⟨η (f γ), Algebra.subset_adjoin ⟨_, rfl⟩, rfl⟩)
  obtain ⟨t', i, j⟩ := this (a ▸ Algebra.mem_top : A t ∈ _)
  exact A.injective j ▸ i
theorem exists_linearEquiv_of_injective_range_eq {R H V : Type} [Field R] [AddCommGroup H] [Module R H] [AddCommGroup V] [Module R V] {Φ : H →ₗ[R] V} (inj : Function.Injective Φ) {W : Submodule R V} (rg : Φ.range = W) :
    ∃ φ : H ≃ₗ[R] W, ∀ l, (φ l).1 = Φ l := ⟨(LinearEquiv.ofInjective Φ inj).trans (LinearEquiv.ofEq _ _ rg), fun _ => rfl⟩
theorem exists_smul_of_commute (bm : MotiveConstantFieldExtension) {p : ℕ} [Fact p.Prime] (p2 : p ≠ 2) {K Ω Γ H F : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Group Γ] [TopologicalSpace Γ] [AddCommGroup H] [Module ℂ_[p] H]
    [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F] {k : IntermediateField ℚ_[p] (PadicAlgCl p)} {ζ : k} {θ : ℂ_[p]} {m D e} (T : RgT k ζ θ m D e)
    (π : Γ →* (Ω ≃ₐ[K] Ω)) (η : Γ →* Module.End ℂ_[p] H) (ι : Ω →+* PadicAlgCl p) (mot : Algebra.adjoin ℂ_[p] (Set.range η) = ⊤ → IsCutOutOfCurves (fun x => π x) η (Subfield.closure {θ}))
    {u y : F} {Y : Fin 1 → IntermediateField (PadicAlgCl p) F} {d : F ≃ₐ[k⟮u⟯] F} (f : (F ≃ₐ[k⟮u⟯] F) →* Γ) (π' : (F ≃ₐ[k⟮u⟯] F) →* RingAut (PadicAlgCl p))
    (τ : (F ≃ₐ[k⟮u⟯] F) → Module.End ℂ_[p] (CurveHomProduct p Y)) (Φ : H →ₗ[ℂ_[p]] CurveHomProduct p Y) (hY : Y 0 = (PadicAlgCl p)⟮u, y⟯) (cv : Cv (Y 0) ∅)
    (hy : y ^ p ^ m = ∏ v ∈ D, (u - algebraMap _ F v) ^ e v) (pd : ⇑(π' d) = id) (dy : d y = algebraMap k F ζ * y) (sy : ∀ γ, IsCurvePermutingAction Y (π' γ) 1 (fun _ => γ.toRingEquiv) (τ γ))
    (cf : Continuous f) (op : ∀ z, IsOpen {γ | π' γ z = z}) (pa : ∀ γ z, ι (π (f γ) z) = π' γ (ι z)) (inj : Function.Injective Φ) (rg : Φ.range = (τ d).eigenspace θ)
    (eq : ∀ γ l, Φ (η (f γ) l) = τ γ (Φ l)) (x : Γ) (g : RingAut (PadicAlgCl p)) (px : ∀ z, ι (π x z) = g (ι z)) {s ρ} (sr : IsCurvePermutingAction Y g 1 s ρ) (cm : Commute ρ (τ d)) :
    ∃ c : ℂ_[p], ∀ l, ρ (Φ l) = c • Φ (η x l) := by
  obtain ⟨φ, hφ⟩ := exists_linearEquiv_of_injective_range_eq inj rg
  obtain ⟨η', h', h₂, a'⟩ := conj_action_intertwines_and_adjoin_eq_top φ η f
  obtain ⟨a, b⟩ := T F u y Y d (fun γ => π' γ) τ (η'.comp f) hY cv hy pd dy fun γ => ⟨sy γ, φ.surjective.forall.2 fun l =>
    (congrArg Subtype.val (h₂ (f γ) l)).trans ((hφ _).trans ((eq γ l).trans (congrArg (τ γ) (hφ l).symm)))⟩
  obtain ⟨Ω', _, _, _, r, C, ε, B, W⟩ := bm p Ω Γ H _ (fun x => π x) η _ ι φ.symm p2 (mot (a' a))
  let J : Subgroup (Γ × RingAut (PadicAlgCl p)) :=
    { carrier := {t | ∀ z, ι (π t.1 z) = t.2 (ι z)}
      one_mem' := fun z => by simp
      mul_mem' := fun {s t} i j z => by simp [i _, j z]
      inv_mem' := fun {s} i z => s.2.injective (by rw [← i]; simp) }
  let _ : TopologicalSpace J := ⊥
  have : DiscreteTopology J := ⟨rfl⟩
  let f' : J →* Γ := (MonoidHom.fst _ _).comp J.subtype
  obtain ⟨σ, a₁, ρ', -, w, -⟩ := W J f' ((MonoidHom.snd _ _).comp J.subtype) (η'.comp f') continuous_of_discreteTopology (fun _ => isOpen_discrete _) (fun t => t.2)
    fun t l => h' (f' t) l
  obtain ⟨w₁, w₂, w₃⟩ := w ⟨(x, g), px⟩
  obtain ⟨c, hc⟩ := b Ω' r C ε B (W _ f π' (η'.comp f) cf op pa fun t l => h' (f t) l) g s ρ _ _ _ _ sr cm w₁ w₂ w₃
  exact ⟨c, fun l => (congrArg ρ (hφ l).symm).trans ((hc (φ l)).trans (congrArg (c • ·) ((congrArg Subtype.val (h₂ x l)).trans (hφ _))))⟩
theorem primitiveRoot_pow_eq_pow_iff_zmod_eq {R : Type} [CommMonoid R] {θ : R} {n : ℕ} (h : IsPrimitiveRoot θ n) (n0 : n ≠ 0) {a b : ℕ} : θ ^ a = θ ^ b ↔ (a : ZMod n) = b := by
  rw [(h.isOfFinOrder n0).pow_eq_pow_iff_modEq, ← h.eq_orderOf, ZMod.natCast_eq_natCast_iff]
theorem cast_appr_eq_toZModPow {p : ℕ} [Fact p.Prime] (t : ℤ_[p]) (m : ℕ) : (t.appr m : ZMod (p ^ m)) = PadicInt.toZModPow m t := rfl
theorem exists_locallyConstant_character_pow_appr {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] (O : OpenSubgroup P) {ψ : P → ℤ_[p]} (c : ContinuousOn ψ O) (a : ∀ x ∈ O, ∀ y ∈ O, ψ (x * y) = ψ x + ψ y)
    {m : ℕ} {θ : ℂ_[p]} (h : IsPrimitiveRoot θ (p ^ m)) : ∃ χ : O →* ℂ_[p], IsLocallyConstant χ ∧ (∀ y, χ y = θ ^ (ψ y).appr m) ∧ ∀ y, y ∈ χ.ker ↔ (p : ℤ_[p]) ^ m ∣ ψ y := by
  have n0 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have o : ψ 1 = 0 := by simpa using a 1 O.one_mem 1 O.one_mem
  have k : ∀ t : ℤ_[p], θ ^ t.appr m = 1 ↔ (p : ℤ_[p]) ^ m ∣ t := fun t => by
    rw [← pow_zero θ, primitiveRoot_pow_eq_pow_iff_zmod_eq h n0, cast_appr_eq_toZModPow, Nat.cast_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  refine ⟨⟨⟨fun y => θ ^ (ψ y).appr m, (k _).2 (by simp [o])⟩, fun x y => ?_⟩, ?_, fun _ => rfl, fun y => k _⟩
  · rw [← pow_add, primitiveRoot_pow_eq_pow_iff_zmod_eq h n0, Nat.cast_add, cast_appr_eq_toZModPow, cast_appr_eq_toZModPow, cast_appr_eq_toZModPow, ← map_add, ← a _ x.2 _ y.2]; rfl
  · have : IsLocallyConstant fun t : ℤ_[p] => θ ^ t.appr m := (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
      filter_upwards [Metric.closedBall_mem_nhds t (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-m : ℤ))] with s w
      rw [primitiveRoot_pow_eq_pow_iff_zmod_eq h n0, cast_appr_eq_toZModPow, cast_appr_eq_toZModPow, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
      exact mem_closedBall_iff_norm.1 w
    exact this.comp_continuous (continuousOn_iff_continuous_domRestrict.1 c)
end ProPGrothendieck.AbsoluteGenusZero
