import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.SimpleModuleClasses.Determinant

namespace AbsoluteGrothendieck.HolonomyTower.SimpleObjectsUpToShift
open AbsoluteGrothendieck.HolonomyTower
noncomputable section
variable {k : Type} [Field k] {E : k → k}

theorem twist_intCast_eq_self {tn : k → SimpleObjectsUpToShift E → SimpleObjectsUpToShift E} {ac : (k ≃+* k) → SimpleObjectsUpToShift E → SimpleObjectsUpToShift E} (hA : Acts E tn ac) (j : ℤ) (y : SimpleObjectsUpToShift E) :
    tn (j : k) y = y := by
  obtain ⟨S⟩ := y
  have h1 : (simpleModuleTwist (j : k) S).cl = tn j S.cl := hA.twist_spec₂ S (simpleModuleTwist (j : k) S) j (LinearEquiv.refl _ _) fun v =>
    connection_add_smul_one _ _ _
  change tn j S.cl = S.cl
  rw [← h1]
  exact Quot.sound ⟨j, LinearEquiv.refl _ _, fun v => connection_add_smul_one _ _ _⟩

theorem connection_apply_zero (h : Der E) {t : ℕ} (B : Matrix (Fin t) (Fin t) k) : nb E B 0 = 0 := by
  funext i; simp [nb, der_map_zero h]

theorem isSubquotientOf_twist_conjugate {tn : k → SimpleObjectsUpToShift E → SimpleObjectsUpToShift E} {ac : (k ≃+* k) → SimpleObjectsUpToShift E → SimpleObjectsUpToShift E} {V V1 : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup V1] [Module k V1] {Θ : V → V} {Θ1 : V1 → V1} (hA : Acts E tn ac) (h1 : Leib E Θ1)
    (f : V →+ V1) (τ : k ≃+* k) (c : k) (j : ℤ) (y : SimpleObjectsUpToShift E) (U' U : Submodule k V) (U1' U1 : Submodule k V1)
    (hτ : Comm E τ) (hs : ∀ (a : k), ∀ v ∈ U, f (a • v) = τ a • f v) (hst : IsStableSubmodule₈ Θ1 U1') (hle : U1' ≤ U1)
    (hm : ∀ v ∈ U, f v ∈ U1) (hk : ∀ v ∈ U, f v ∈ U1' → v ∈ U')
    (hc : ∀ v ∈ U, Θ1 (f v) - f (Θ v) - (c + (j : k)) • f v ∈ U1') (h : IsSubquotientOf E Θ y U' U) :
    IsSubquotientOf E Θ1 (tn c (ac τ y)) U1' U1 := by
  obtain ⟨S, A, π, rfl, hAU, hAs, hAt, hπ, hπ0⟩ := h
  let A1 : Submodule k V1 :=
    { carrier := {w | ∃ a ∈ A, w - f a ∈ U1'}
      add_mem' := by
        rintro w w' ⟨a, ha, hw⟩ ⟨a', ha', hw'⟩
        refine ⟨a + a', A.add_mem ha ha', ?_⟩
        convert U1'.add_mem hw hw' using 1
        rw [map_add]; abel
      zero_mem' := ⟨0, A.zero_mem, by simp⟩
      smul_mem' := by
        rintro x w ⟨a, ha, hw⟩
        refine ⟨τ.symm x • a, A.smul_mem _ ha, ?_⟩
        rw [hs _ _ (hAU ha), τ.apply_symm_apply, ← smul_sub]
        exact U1'.smul_mem _ hw }
  have hm1 : ∀ w, w ∈ A1 ↔ ∃ a ∈ A, w - f a ∈ U1' := fun w => Iff.rfl
  have key : ∀ w, ∀ a ∈ A, ∀ a' ∈ A, w - f a ∈ U1' → w - f a' ∈ U1' → π a = π a' := by
    intro w a ha a' ha' hw hw'
    have h2 : f (a - a') ∈ U1' := by
      convert U1'.sub_mem hw' hw using 1
      rw [map_sub]; abel
    have := hπ0 _ (A.sub_mem ha ha') (hk _ (hAU (A.sub_mem ha ha')) h2)
    rwa [map_sub, sub_eq_zero] at this
  choose g hg hg' using fun w : A1 => (hm1 w).mp w.2
  let π0 : A1 →ₗ[k] (Fin S.t → k) :=
    { toFun := fun w => omV τ S.t (π (g w))
      map_add' := fun w w' => by
        rw [← map_add, ← map_add]
        congr 1
        refine key (w + w' : A1) _ (hg _) _ (A.add_mem (hg _) (hg _)) (hg' _) ?_
        convert U1'.add_mem (hg' w) (hg' w') using 1
        rw [map_add, Submodule.coe_add]; abel
      map_smul' := fun x w => by
        have : π (g (x • w)) = π (τ.symm x • g w) := by
          refine key (x • w : A1) _ (hg _) _ (A.smul_mem _ (hg _)) (hg' _) ?_
          rw [hs _ _ (hAU (hg w)), τ.apply_symm_apply, Submodule.coe_smul, ← smul_sub]
          exact U1'.smul_mem _ (hg' w)
        rw [this, map_smul, omV_smul]; simp }
  obtain ⟨π1, hπ1⟩ := π0.exists_extend
  have hv : ∀ w, ∀ a ∈ A, w - f a ∈ U1' → π1 w = omV τ S.t (π a) := by
    intro w a ha hw
    have h3 : π1 w = π0 ⟨w, a, ha, hw⟩ := by rw [← hπ1]; rfl
    rw [h3]
    change omV τ S.t (π (g _)) = _
    rw [key w _ (hg _) a ha (hg' ⟨w, a, ha, hw⟩) hw]
  have hth : ∀ w, ∀ a ∈ A, w - f a ∈ U1' → Θ1 w - f (Θ a + τ.symm (c + j) • a) ∈ U1' := by
    intro w a ha hw
    have h4 : Θ1 w = Θ1 (f a) + Θ1 (w - f a) := by rw [← h1.1]; congr 1; abel
    rw [map_add, hs _ _ (hAU ha), τ.apply_symm_apply, h4]
    convert U1'.add_mem (hc a (hAU ha)) (hst _ hw) using 1
    abel
  refine ⟨simpleModuleTwist (c + j) (simpleModuleConjugate τ hτ S), A1, π1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 : (simpleModuleConjugate τ hτ S).cl = ac τ S.cl :=
      hA.ac_spec S (simpleModuleConjugate τ hτ S) τ (omV τ S.t) hτ (omV_smul τ) (connection_map_omV hτ _)
    rw [hA.twist_spec₂ (simpleModuleConjugate τ hτ S) (simpleModuleTwist (c + j) (simpleModuleConjugate τ hτ S)) (c + j) (LinearEquiv.refl _ _)
      (fun v => connection_add_smul_one _ _ _), hA.additiveActionAdd, twist_intCast_eq_self hA, e1]
  · rintro w ⟨a, ha, hw⟩
    simpa using U1.add_mem (hle hw) (hm a (hAU ha))
  · rintro w ⟨a, ha, hw⟩
    exact ⟨_, A.add_mem (hAs a ha) (A.smul_mem _ ha), hth w a ha hw⟩
  · rw [eq_top_iff]
    intro v _
    have : (omV τ S.t).symm v ∈ A.map π := by rw [hAt]; trivial
    obtain ⟨a, ha, hav⟩ := this
    refine ⟨f a, ⟨a, ha, by simp⟩, ?_⟩
    rw [hv (f a) a ha (by simp), hav]; simp
  · rintro w ⟨a, ha, hw⟩
    rw [hv _ _ (A.add_mem (hAs a ha) (A.smul_mem _ ha)) (hth w a ha hw), hv w a ha hw, map_add, map_smul,
      hπ a ha, map_add, omV_smul, τ.apply_symm_apply]
    change _ = nb E (S.B.map τ + (c + j) • 1) _
    rw [connection_add_smul_one, connection_map_omV hτ]
  · rintro w - hw
    rw [hv w 0 A.zero_mem (by simpa using hw)]; simp

theorem subquotientTransport_holds₂ : SubquotientTransport := by
  intro k _ _ E tn ac V V1 _ _ _ _ Θ Θ1 _ hA _ h1
  refine ⟨isSubquotientOf_twist_conjugate hA h1, ?_⟩
  rintro f y U U1' U1 hU hle hc ⟨S, A, π, hy, hAU, hAs, hAt, hπ, hπ0⟩
  refine ⟨S, U ⊓ A.comap f, π.comp f, hy, inf_le_left, ?_, ?_, ?_, ?_⟩
  · rintro v ⟨h2, h3⟩
    refine ⟨hU v h2, ?_⟩
    change f (Θ v) ∈ A
    rw [← hc v h2]; exact hAs _ h3
  · rw [eq_top_iff]
    intro v _
    have : v ∈ A.map π := by rw [hAt]; trivial
    obtain ⟨a, ha, rfl⟩ := this
    obtain ⟨u, hu, rfl⟩ := hle (hAU ha)
    exact ⟨u, ⟨hu, ha⟩, rfl⟩
  · rintro v ⟨h2, h3⟩
    change π (f (Θ v)) = nb E S.B (π (f v))
    rw [← hc v h2]; exact hπ _ h3
  · rintro v ⟨-, h3⟩ h4
    exact hπ0 _ h3 h4

end
end AbsoluteGrothendieck.HolonomyTower.SimpleObjectsUpToShift
