import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.FormalCocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.InnerElements

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A : Cu X Y.Q} {h : ℕ} {x : Ix h → Y.Q}
theorem exists_characterSpace_inv (ζ : CharacterSpace₂ p (⊤ : Subgroup Y.Q)) : ∃ ξ : CharacterSpace₂ p (⊤ : Subgroup Y.Q), ξ.1 = ζ.1⁻¹ := by
  have z := ζ.2.1
  have n : ∀ u, ζ.1 u ≠ 0 := fun u => right_ne_zero_of_mul_eq_one (cocycle_inv₂ z (u := u) trivial).1
  exact ⟨⟨ζ.1⁻¹, ⟨z.1.inv₀ fun u _ => n u, continuousOn_const, by simp [z.2.2.1], fun a ha b hb => ⟨by simp [(z.2.2.2 a ha b hb).1, mul_comm], by simp⟩⟩,
    fun u m => (m trivial).elim⟩, rfl⟩
variable (S : NodalCurveWithGroup p Y.Q Y.g) (y : Y.IsSurfaceSystemOf ⊤ x) (ch : SubgroupLayerCondition (⊤ : Subgroup Y.Q))
include S y ch
theorem exists_weight_one_ne_zero_of_no_cusp (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) : ∃ l u, A.HasWeight₂ ⊤ 1 l ∧ l u ≠ 0 := by
  obtain ⟨m, n, e, l, G, -, -, he, hl, un⟩ := weightsZeroAndOne_holds p X Y.odd Y.Q A tg ⟨⊤, normal_of_ch ch⟩
  obtain ⟨c, z, b⟩ := exists_cocycle_form_ne_zero (O := ⊤) j_B kernelIsotropy_holds S tg nc y ch
  by_contra! o
  obtain ⟨a, ha, -⟩ := un c z
  have k : ∀ s : Finset (Fin m), NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (∑ i ∈ s, a.1 i • e i) ∧ A.bz 1 (∑ i ∈ s, a.1 i • e i) = 0 := fun s => by
    induction s using Finset.cons_induction with
    | empty =>
      have := bz_smul_add_of_cocycle (A := A) (O := ⊤) (d1_zero _) (d1_zero _) (-1)
      exact ⟨d1_zero _, by simpa using this⟩
    | cons i s _ ih =>
      rw [Finset.sum_cons]
      exact ⟨d1_lin _ (he i).1.1 ih.1, by rw [bz_smul_add_of_cocycle (O := ⊤) (he i).1.1 ih.1, ih.2, (he i).2, smul_zero, add_zero]⟩
  refine b (.trans (congrArg _ (funext fun u => ?_)) (k .univ).2)
  simpa [o _ u (hl _).1] using ha u trivial
theorem exists_form_ratio_eventually (h6 : 6 ≤ h) {κ : MulAut Y.Q} (k : Continuous κ) {ζ ξ : CharacterSpace₂ p (⊤ : Subgroup Y.Q)} (e : ξ.1 = ζ.1 ∘ κ) (t : Tr ξ)
    (ek : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ζ.1 c → A.bz ξ.1 (c ∘ κ) = 0 → A.bz ζ.1 c = 0)
    (f : ∀ c c' V, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ζ.1 c → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ζ.1 c' → A.bz ζ.1 c V * A.bz ξ.1 (c' ∘ κ) V = A.bz ζ.1 c' V * A.bz ξ.1 (c ∘ κ) V) :
    ∃ f : A.P → ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ζ.1 c → ∃ c', NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ξ.1 c' ∧ ∀ᶠ V in A.𝓩, A.bz ζ.1 c V = f V * A.bz ξ.1 c' V := by
  have zc : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ζ.1 c → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ξ.1 (c ∘ κ) := fun c z => e ▸ dp_comp ch k z
  by_cases o : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ζ.1 c → A.bz ξ.1 (c ∘ κ) = 0
  · exact ⟨0, fun c z => ⟨_, zc c z, .of_forall fun V => by simp [ek c z (o c z)]⟩⟩
  push Not at o
  obtain ⟨d, zd, n⟩ := o
  have cf := (koszulCocycleRows_holds p Y S ⊤ h x y ch X A (.inl ⟨0, by omega⟩) (.inl ⟨0, by omega⟩)).2.2.1 ξ _ t (zc d zd)
  have fi := Set.not_infinite.1 (mt ((zeros_lemma_holds p X Y.odd _ _ A.mp.rc.1 A.mp.rc.2.1).1 _ cf) n)
  refine ⟨fun V => A.bz ζ.1 d V / A.bz ξ.1 (d ∘ κ) V, fun c z => ⟨_, zc c z, eventually_comap.2 (fi.eventually_cofinite_notMem.mono fun a m V q => ?_)⟩⟩
  have : A.bz ξ.1 (d ∘ κ) V ≠ 0 := fun o => m ⟨V, o, q⟩
  rw [div_mul_eq_mul_div, eq_div_iff this]
  exact f c d V z zd
omit S y ch in
theorem subdiscScalars_of_twistedCanonicalSystems (cd : ProPGrothendieck.HyperbolicCurves.SubdiscAnalyticVanishing) (d4 : ProPGrothendieck.HyperbolicCurves.D4) (f9 : ProPGrothendieck.HyperbolicCurves.F9) (rz : ProPGrothendieck.HyperbolicCurves.TwistedCanonicalSystemsSameRatios) : ProPGrothendieck.HyperbolicCurves.NS' := by
  intro p _ Y S O h x y ch X A tg nc e Y₀ S₀ A₀ u tg₀ nc₀ nh h6 uq sf bd
  subst e
  replace cd := cd p Y S _ h x y ch X A tg nc rfl
  replace d4 := d4 p Y S _ h x y ch X A tg nc rfl Y₀ S₀ A₀ u tg₀ nc₀ nh h6 uq bd
  replace f9 := f9 p Y S _ h x y ch X A tg nc rfl nh h6
  replace rz := rz p Y S _ h x y ch X A tg nc rfl nh h6
  obtain ⟨m, a, w, n⟩ := exists_weight_one_ne_zero_of_no_cusp S y ch tg nc
  obtain ⟨l, hb, fo⟩ := (cd 0 (zero_mem _)).2.2
  have p1 := rw_p1 (p := p)
  have nz : ‖((p : ℂ_[p]) ^ 2)‖ < (p : ℝ)⁻¹ := by
    have : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
      rw [← map_natCast (zC p)]
      exact (padicComplex_norm_algebraMap _).trans PadicInt.norm_p
    rw [norm_pow, this, sq]
    exact mul_lt_of_lt_one_left (by positivity) (inv_lt_one_of_one_lt₀ p1)
  obtain ⟨ψ, hψ⟩ := exists_character_eq_exp_mul_boundedHom hb nz
  refine n (eq_zero_of_smul_eq_char_zpow_mul Y.odd A.mp.rc.1 tt_holds (i := -1) (by decide) (nearOne_mono (nearOne_and (nearOne_and ((galoisActionAndLayers_holds p X Y.odd Y.Q A tg).2.2.1 ⊤).1 w.2) (nearOne_and sf d4))
    fun s ⟨⟨⟨κ, g, _⟩, w'⟩, sf, d4⟩ _ => ?_))
  obtain ⟨μ, sf⟩ := sf κ g
  obtain ⟨A₁, cm⟩ := exists_curve_cm_of_continuous A g.1
  have ek := d4 κ g A₁ cm
  have f := f9 κ A₁ μ g.1 cm sf ek
  obtain ⟨t, B, J, π, mp⟩ := A₁
  obtain ⟨c1, c2, c3, c4⟩ := cm
  dsimp only at c1 c2 c3 c4
  subst c1 c2 c3 c4
  have R : ∀ ζ ξ : CharacterSpace₂ p (⊤ : Subgroup Y.Q), ξ.1 = ζ.1 ∘ κ → IsNontrivialFiniteOrder ζ → A.KillsWeightOneKernel ζ → IsNontrivialFiniteOrder ξ ∧ ∃ f : A.P → ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ζ.1 c → ∃ c', NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ξ.1 c' ∧
      ∀ᶠ V in A.𝓩, A.bz ζ.1 c V = f V * A.bz ξ.1 c' V := fun ζ ξ e t d => by
    have t' : IsNontrivialFiniteOrder ξ := ⟨t.1.imp fun _ o u _ => e ▸ o _ trivial, let ⟨u, _, o⟩ := t.2; ⟨κ.symm u, trivial, by simpa [e] using o⟩⟩
    exact ⟨t', exists_form_ratio_eventually S y ch h6 g.1 e t'.1 (fun c z o => (ek ζ t d c z).2 (by rw [e] at o; exact o)) fun c c' V z z' => by rw [e]; exact f ζ c c' V V t d z z' rfl⟩
  have la := (properRingLawsAndGerms_holds p Y S _ h x y ch).1
  have k := (cd _ (sub_mem (la (κ a)) (la a))).2.1 (fun ζ t d => by
    refine sub_eq_zero.2 ?_
    by_cases o : ∃ u ∈ (⊤ : Subgroup Y.Q), ζ.1 u ≠ 1
    · let ξ : CharacterSpace₂ p (⊤ : Subgroup Y.Q) := ⟨ζ.1 ∘ κ, dp_comp ch g.1 ζ.2.1, fun u m => (m trivial).elim⟩
      obtain ⟨ζ', e⟩ := exists_characterSpace_inv ζ
      obtain ⟨ξ', e'⟩ := exists_characterSpace_inv ξ
      have r := R ζ ξ rfl ⟨t, o⟩ d
      have r' := (R ζ' ξ' (by rw [e, e']; rfl) ⟨t.imp fun _ q u m => by simp [e, q u m], o.imp fun u q => ⟨q.1, by simpa [e] using q.2⟩⟩ fun u q => by simp [e, d u q]).2
      rw [e, e'] at r'
      exact (congrArg (·.1 a) (rz ζ ξ _ ⟨t, o⟩ r.1 (fun _ _ => Iff.rfl) r.2 r')).symm
    · push Not at o
      exact (o _ trivial).trans (o _ trivial).symm) ψ fun u q => by rw [hψ u trivial, (fo u).2 q, mul_zero, NormedSpace.exp_zero]
  have b : ∀ u, ‖(p : ℂ_[p]) ^ 2 * l u‖ ≤ (p : ℝ)⁻¹ := fun u => (norm_mul _ _).trans_le ((mul_le_of_le_one_right (norm_nonneg _) (hb.2 u trivial)).trans nz.le)
  have k1 : padicLogNearOne (ψ.1 (κ a)) = padicLogNearOne (ψ.1 a) := congrArg padicLogNearOne (sub_eq_zero.1 k)
  rw [hψ _ trivial, hψ _ trivial, padicLogNearOne_exp Y.odd (b _), padicLogNearOne_exp Y.odd (b _)] at k1
  have k2 := mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) k1
  have q := fun l (z : NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l) => trivial_cocycle_map_mul z (a := a) (b := a⁻¹ * κ a) trivial trivial
  simp only [mul_inv_cancel_left] at q
  have k3 := ((fo _).1 (left_eq_add.1 (k2.symm.trans (q l hb.1)))).2 m w w.1
  have z : zC p (X.χ s) ≠ 0 := ((X.χ s).isUnit.map (zC p)).ne_zero
  rw [zpow_neg_one, eq_inv_mul_iff_mul_eq₀ z, ← pow_one (zC p _), ← w' κ g a trivial, q m w.1, k3, add_zero]
end ProPGrothendieck.HyperbolicCurves
