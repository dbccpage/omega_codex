import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Lemmas.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Assembly.Part05

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Multiplicative Module
variable {p : ℕ} [Fact p.Prime] {Y : InertiaTripod p} {δ : (Y.H → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {ψ ψ' : Y.T →* ℂ_[p]} {F : Y.T → ℂ_[p]}
theorem mem_continuousTwistedCocycles_iff : F ∈ ContinuousTwistedCocycles ψ ↔ Continuous F ∧ ∀ u v, F (u * v) = F u + ψ u * F v := ⟨fun h => by
  induction h using Submodule.span_induction with
  | mem _ m => exact m
  | zero => exact ⟨continuous_zero, by simp⟩
  | add a b _ _ i j => exact ⟨i.1.add j.1, fun u v => by simp only [Pi.add_apply, i.2, j.2]; ring⟩
  | smul a b _ i => exact ⟨i.1.const_smul a, fun u v => by simp only [Pi.smul_apply, i.2, smul_eq_mul]; ring⟩, fun h => Submodule.subset_span h⟩
theorem wt_one (h : F ∈ ContinuousTwistedCocycles ψ) : F 1 = 0 := by simpa using (mem_continuousTwistedCocycles_iff.1 h).2 1 1
theorem subgroupCharacterCocycles_top : SubgroupCharacterCocycles ⊤ ψ = ContinuousTwistedCocycles ψ := by
  unfold SubgroupCharacterCocycles ContinuousTwistedCocycles
  congr 1
  exact Set.ext fun _ => ⟨fun h => ⟨h.1, fun u => h.2.2 u trivial⟩, fun h => ⟨h.1, wt_one (mem_continuousTwistedCocycles_iff.2 h), fun u _ => h.2 u⟩⟩
theorem wt_hom (h : F ∈ ContinuousTwistedCocycles (1 : Y.T →* ℂ_[p])) (e y) : F (Y.τ e y) = Y.e e * F y := by
  obtain ⟨c, a⟩ := mem_continuousTwistedCocycles_iff.1 h
  simp only [MonoidHom.one_apply, one_mul] at a
  let l : Y.T →* Multiplicative ℂ_[p] := ⟨⟨fun y => ofAdd (F y), wt_one h⟩, a⟩
  refine tr_eq Y (F := fun y => F (Y.τ e y)) (G := fun y => Y.e e * F y) (f := fun i _ => Y.e e * F (Y.x i.castSucc)) (isClosed_eq (c.comp (Y.ct.1.comp (Continuous.prodMk_right e))) (c.const_mul _))
    (by simp [wt_one h]) (fun i y => ?_) (fun i y => by rw [a, mul_add]) y
  rw [map_mul, a, add_right_inj]
  refine (isConj_iff_eq.1 (l.map_isConj (Y.ex e i.castSucc))).symm.trans (DFunLike.congr_fun (MeasureValuedCocycles.continuous_hom_padicInt_ext_one (l.comp (Y.S.c _).toMonoidHom)
    ⟨⟨fun s => ofAdd (algebraMap ℚ_[p] ℂ_[p] (s.toAdd : ℤ_[p]) * F (Y.x i.castSucc)), by simp⟩, fun s t => by simp [add_mul]⟩ (c.comp (Y.S.c _).continuous)
    (((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).mul_const _) ?_) _)
  exact congrArg ofAdd (show F (Y.x _) = _ by simp)
theorem wt_inv (lc : IsLocallyConstant ψ) : ∀ᶠ e in 𝓝 (1 : Y.H), ∀ y, ψ (Y.τ e⁻¹ y) = ψ y :=
  (isCompact_univ.eventually_forall_of_forall_eventually (P := fun e y => ψ (y⁻¹ * Y.τ e⁻¹ y) = 1) fun y _ =>
    ((continuous_snd.inv.mul (Y.ct.1.comp (continuous_inv.prodMap continuous_id))).tendsto' _ 1 (by simp)).eventually_mem ((lc.isOpen_fiber 1).mem_nhds (map_one ψ))).mono fun e h y => by
      rw [← mul_inv_cancel_left y (Y.τ _ _), map_mul, h y trivial, mul_one]
theorem sub_div_smul_mem_twistedCoboundaries {y} (o : ψ y = 1) (n : F y ≠ 0) {G} (h : ∃! a : ℂ_[p], G - a • F ∈ TwistedCoboundaries ψ) : G - (G y / F y) • F ∈ TwistedCoboundaries ψ := by
  obtain ⟨a, m⟩ := h.exists
  obtain ⟨b, e⟩ := Submodule.mem_span_singleton.1 m
  have := congrFun e y
  simp only [Pi.smul_apply, Pi.sub_apply, o, sub_self, smul_eq_mul] at this
  rwa [show G y / F y = a by rw [div_eq_iff n]; linear_combination -this]
theorem wt_of (k1 : K1) (tr : TripodTreeStatement) (dk : DK) (du : TripodCohomologyDuality) : MomentsOnCharacters := by
  intro p _ Y δ dz
  have : CompactSpace Y.H := isCompact_iff_compactSpace.1 (Y.H.isClosed_of_isOpen Y.op).isCompact
  have : MeasureValuedCocycles.Pf Y.H := {}
  have ev : ∀ {f h}, f =ᶠ[𝓝 1] h → δ f = δ h := fun {f h} e => sub_eq_zero.1 ((map_sub δ f h).symm.trans (dz.1 _ e.sub_eq))
  have d1 : δ 1 = 0 := by simpa using dz.2.1 1 (k1 p Y.H).1.1 1 (k1 p Y.H).1.1
  have ee : ∀ e, Y.e e⁻¹ * Y.e e = 1 := fun e => by rw [← map_mul, ← PadicInt.coe_mul, ← Units.val_mul, ← map_mul]; simp
  have e1 : Y.e 1 = 1 := by simp
  have de : (δ fun e => Y.e e⁻¹) = -δ Y.e := by
    have c : Y.e ∈ MatrixCoefficientGerms p Y.H := character_mem_matrixCoefficients Y.η Y.ct.2
    have := dz.2.1 _ ((k1 p Y.H).1.2 _ c).1 _ c
    rw [show (fun e => Y.e e⁻¹) * Y.e = 1 from funext ee, d1] at this
    simp only [inv_one, e1] at this
    linear_combination -this
  have iv : ∀ ψ : Y.T →* ℂ_[p], ∃ ψ', ψ * ψ' = 1 := fun ψ => ⟨⟨⟨fun y => ψ y⁻¹, by simp⟩, fun x y => by simp [mul_comm]⟩, MonoidHom.ext fun y => (map_mul ψ y y⁻¹).symm.trans (by simp)⟩
  have ex : ∀ f : Y.T → ℂ_[p], ∃ w, ∀ ψ : Y.T →* ℂ_[p], ψ = f → IsLocallyConstant ψ → ψ ≠ 1 → ∃ F y, SpansTwistedCohomology ψ F ∧ ψ y = 1 ∧ F y ≠ 0 ∧ w = δ fun e => F (Y.τ e⁻¹ y) / F y := fun f => by
    by_cases h : ∃ ψ : Y.T →* ℂ_[p], ψ = f ∧ IsLocallyConstant ψ ∧ ψ ≠ 1
    · obtain ⟨ψ, rfl, a, b⟩ := h
      obtain ⟨⟨F, l⟩, h⟩ := du p Y ψ _ a b (iv ψ).choose_spec
      obtain ⟨y, u, v⟩ := (h F l).2.1
      exact ⟨δ fun e => F (Y.τ e⁻¹ y) / F y, fun ψ' e _ _ => by rw [DFunLike.coe_injective e]; exact ⟨F, y, l, u, v, rfl⟩⟩
    · exact ⟨0, fun ψ a b c => (h ⟨ψ, a, b, c⟩).elim⟩
  choose w hw using ex
  have sm : ∀ (F : Y.T → ℂ_[p]) y, (fun e => F (Y.τ e⁻¹ y) / F y) = (F y)⁻¹ • fun e => F (Y.τ e⁻¹ y) := fun F y => funext fun e => div_eq_inv_mul _ _
  have al : ∀ ψ : Y.T →* ℂ_[p], IsLocallyConstant ψ → ψ ≠ 1 → ∃ F α, SpansTwistedCohomology ψ F ∧ α ∈ MatrixCoefficientGerms p Y.H ∧ Continuous α ∧ α 1 = 1 ∧ w ψ = δ α ∧ ∀ᶠ e in 𝓝 1, F ∘ Y.τ e⁻¹ - α e • F ∈ TwistedCoboundaries ψ := fun ψ a b => by
    obtain ⟨F, y, l, u, v, e⟩ := hw ψ ψ rfl a b
    obtain ⟨c, z⟩ := mem_continuousTwistedCocycles_iff.1 l.2.2.1
    refine ⟨F, _, l, sm F y ▸ Submodule.smul_mem _ _ ((dk p Y δ dz ⟨⟨ψ.ker, a.isOpen_fiber 1⟩, ψ.normal_ker⟩ F ⟨c, wt_one l.2.2.1, fun n m y => by rw [z, show ψ n = 1 from m, one_mul]⟩).1 y),
      (c.comp (Y.ct.1.comp (continuous_inv.prodMk continuous_const))).div_const _, by simpa using v, e, (wt_inv a).mono fun e h => sub_div_smul_mem_twistedCoboundaries u v
        (((du p Y ψ _ a b (iv ψ).choose_spec).2 F l).1 _ (mem_continuousTwistedCocycles_iff.2 ⟨c.comp (Y.ct.1.comp (Continuous.prodMk_right _)), fun x y => by simp only [Function.comp, map_mul, z, h]⟩))⟩
  refine ⟨w, fun j Q mo => ⟨?_, fun χ c n j0 => ?_⟩, fun ψ ψ' a b m => ?_⟩
  · obtain ⟨A, f, h, t⟩ := mo.2.1 ⊤ 1 isOpen_univ ⟨fun _ o => (o trivial).elim, rfl, fun _ _ _ _ => (mul_one _).symm⟩
    have z : ∀ F : SubgroupCharacterCocycles (Y := Y) ⊤ (1 : LocallyConstant Y.T ℂ_[p]), F.1 ∈ ContinuousTwistedCocycles (1 : Y.T →* ℂ_[p]) := fun F => (subgroupCharacterCocycles_top (ψ := 1)).le F.2
    obtain rfl : A = (-δ Y.e) • 1 := LinearMap.ext fun F => Subtype.ext ((h F).trans (funext fun y => by
      change (δ fun e => F.1 (Y.τ e⁻¹ y)) = -δ Y.e * F.1 y
      rw [← de, mul_comm, ← smul_eq_mul, ← map_smul]
      exact congrArg δ (funext fun e => (wt_hom (z F) _ y).trans (mul_comm _ _))))
    have r := (LinearEquiv.ofBijective (LinearMap.funLeft ℂ_[p] ℂ_[p] (fun i : Fin 2 => Y.x i.castSucc) ∘ₗ (SubgroupCharacterCocycles (Y := Y) ⊤ (1 : LocallyConstant Y.T ℂ_[p])).subtype) ⟨fun F G e => Subtype.ext (funext
      (tr_eq Y (f := fun i _ => G.1 (Y.x i.castSucc)) (isClosed_eq (mem_continuousTwistedCocycles_iff.1 (z F)).1 (mem_continuousTwistedCocycles_iff.1 (z G)).1) ((wt_one (z F)).trans (wt_one (z G)).symm)
        (fun i y => ((mem_continuousTwistedCocycles_iff.1 (z F)).2 _ _).trans (congrArg _ ((one_mul _).trans (congrFun e i)))) fun i y => ((mem_continuousTwistedCocycles_iff.1 (z G)).2 _ _).trans (congrArg _ (one_mul _)))), fun v => by
      obtain ⟨F, a, b⟩ := (tr p Y ⟨⊤, inferInstanceAs (⊤ : Subgroup _).Normal⟩ (fun i _ => v i) fun _ _ _ _ => rfl).1.exists
      exact ⟨⟨F, Submodule.subset_span ⟨a.1, a.2.1, fun u o y => (a.2.2 u o y).trans (congrArg _ (one_mul _).symm)⟩⟩, funext fun i => show F (Y.x i.castSucc) = v i by simpa [a.2.1] using b i 1⟩⟩).finrank_eq
    rw [smul_pow, one_pow, map_smul, LinearMap.trace_one, r] at t
    simpa [mul_comm] using t
  · let ψ : Y.T →* ℂ_[p] := ⟨⟨χ, c.2.1⟩, fun x y => c.2.2 x trivial y trivial⟩
    have b : ψ ≠ 1 := fun e => n (LocallyConstant.ext fun y => (DFunLike.congr_fun e y :))
    obtain ⟨A, f, h, t⟩ := mo.2.1 ⊤ χ isOpen_univ c
    obtain ⟨F, y, l, u, v, e⟩ := hw χ ψ rfl χ.2 b
    let L : Dual ℂ_[p] (SubgroupCharacterCocycles (Y := Y) ⊤ χ) := (F y)⁻¹ • LinearMap.proj y ∘ₗ (SubgroupCharacterCocycles (Y := Y) ⊤ χ).subtype
    let G := A ⟨F, (subgroupCharacterCocycles_top (ψ := ψ)).ge l.2.2.1⟩
    have g : L G = w χ := by rw [e, sm, map_smul]; exact congrArg ((F y)⁻¹ • ·) (congrFun (h _) y)
    have a : A = L.smulRight G := LinearMap.ext fun K => Subtype.ext (by
      obtain ⟨s, o⟩ := Submodule.mem_span_singleton.1 (sub_div_smul_mem_twistedCoboundaries u v (((du p Y ψ _ χ.2 b (iv ψ).choose_spec).2 F l).1 _ ((subgroupCharacterCocycles_top (ψ := ψ)).le K.2)))
      have z : TripodInducedOperator δ (fun u => ψ u - 1) = 0 := funext fun y => (ev (h := (ψ y - 1) • 1) ((wt_inv (ψ := ψ) χ.2).mono fun e o => (congrArg (· - 1) (o y)).trans (mul_one _).symm)).trans (by rw [map_smul, d1, smul_zero]; rfl)
      have := congrArg (TripodInducedOperator δ) o
      rw [map_smul, z, smul_zero, map_sub, map_smul, eq_comm, sub_eq_zero, div_eq_inv_mul] at this
      rw [h, this]
      exact congrArg (_ • ·) (h ⟨F, _⟩).symm)
    clear_value G L
    have k : ∀ j : ℕ, A ^ (j + 1) = w χ ^ j • A := fun j => by
      induction j with
      | zero => simp
      | succ j i => rw [pow_succ, i, smul_mul_assoc, pow_succ, mul_smul, a]; exact congrArg _ (LinearMap.ext fun K => by simp [g, smul_smul, mul_comm])
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero j0
    rw [k, map_smul, a, LinearMap.trace_smulRight, g] at t
    simpa [pow_succ] using t
  obtain ⟨F, α, l, c, c', a1, e, h⟩ := al ψ a b
  have D := ((du p Y ψ ψ' a b m).2 F l).2.2
  refine ⟨fun o => e.trans ((ev ?_).trans de), fun o => ?_⟩
  · filter_upwards [h, wt_inv a, ((c'.mul ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp (continuous_subtype_val.comp (Units.continuous_val (M := ℤ_[p]) |>.comp Y.ct.2)))).tendsto' 1 1 (show α 1 * Y.e 1 = 1 by rw [a1, e1, mul_one])).eventually_mem
      ((a.range_finite.sdiff (t := {1})).isClosed.isOpen_compl.mem_nhds fun o => o.2 rfl)] with x u v s
    obtain ⟨q, r⟩ := (D _ _ v u).1 o
    have k : α x * Y.e x = ψ q := by rw [r, mul_assoc, ee, mul_one]
    rw [r, show ψ q = 1 from by_contra fun n => s ⟨⟨q, k.symm⟩, fun o => n (k.symm.trans o)⟩, one_mul]
  · have i : ∀ y, ψ' y = (ψ y)⁻¹ := fun y => eq_inv_of_mul_eq_one_right (DFunLike.congr_fun m y)
    obtain ⟨F', α', l', d, -, a2, e', h'⟩ := al ψ' (by rw [funext i]; exact a.comp (·⁻¹)) fun o => b (by rw [← m, o, mul_one])
    have := dz.2.1 _ c _ d
    rw [a1, a2, mul_one, one_mul] at this
    rw [e, e', ← this, ← de]
    exact ev (((wt_inv a).and (h.and h')).mono fun x u => (D _ _ u.1 u.2.1).2 F' _ o l' u.2.2)
end ProPGrothendieck.IR.J2
