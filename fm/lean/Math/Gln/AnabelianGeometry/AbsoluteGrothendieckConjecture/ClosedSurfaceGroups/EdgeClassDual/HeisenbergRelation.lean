import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.EdgeClassDual.IndicatorPrimitive

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.EdgeClassDual
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} (c : Fin k → F)
  {V : Type} [TopologicalSpace V] [MulAction F V] [ContinuousSMul F V] (o t : procyclicCosetSpace c → V)

def edgePartExtendByZero (n : ℕ) (s : Fin k) (h : F → ZMod n) (hh : ∀ x, ∀ y ∈ Cyc (c s), h (x * y) = h x) :
    procyclicCosetSpace c → ZMod n :=
  fun e => Quotient.liftOn' e.2 (fun x => if e.1 = s then h x else 0) (fun x y hxy => by
    have hxy' : x⁻¹ * y ∈ Cyc (c e.1) := QuotientGroup.leftRel_apply.mp hxy
    split_ifs with hs
    · rw [hs] at hxy'
      have := hh x _ hxy'
      rw [mul_inv_cancel_left] at this
      exact this.symm
    · rfl)

theorem edgeFunction_mk (n : ℕ) (s : Fin k) (h : F → ZMod n) (hh : ∀ x, ∀ y ∈ Cyc (c s), h (x * y) = h x)
    (i : Fin k) (x : F) :
    edgePartExtendByZero c n s h hh ⟨i, (x : F ⧸ Cyc (c i))⟩ = if i = s then h x else 0 := rfl

theorem edgeFunction_smul (n : ℕ) (s : Fin k) (h : F → ZMod n) (hh : ∀ x, ∀ y ∈ Cyc (c s), h (x * y) = h x)
    (hadd : ∀ x y, h (x * y) = h x + h y) (w : F) (e : procyclicCosetSpace c) :
    edgePartExtendByZero c n s h hh (w • e) = edgePartExtendByZero c n s h hh e + h w * edgePartIndicator c n s e := by
  obtain ⟨i, q⟩ := e
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [smul_edge_sigma_mk, edgeFunction_mk, edgeFunction_mk]
  show _ = _ + h w * (if i = s then 1 else 0)
  split_ifs
  · rw [hadd]; ring
  · ring

theorem edgeFunction_isLocallyConstant (n : ℕ) (s : Fin k) (h : F → ZMod n) (hh : ∀ x, ∀ y ∈ Cyc (c s), h (x * y) = h x)
    (hlc : IsLocallyConstant h) : IsLocallyConstant (edgePartExtendByZero c n s h hh) := by
  refine isLocallyConstant_edge_of_forall c _ fun i => ?_
  show IsLocallyConstant fun x : F => if i = s then h x else 0
  by_cases hi : i = s
  · simp only [if_pos hi]; exact hlc
  · simp only [if_neg hi]; exact IsLocallyConstant.const 0

theorem heisenberg_symplectic_sum_orbitDifference_eq_zero {m : ℕ} (hE1 : edgeDifferenceKernelConstant o t (p ^ m)) (hE2 : edgeDifferenceSurjective o t (p ^ m))
    (heo : ∀ (g : F) e, o (g • e) = g • o e) (het : ∀ (g : F) e, t (g • e) = g • t e)
    {g : ℕ} (a b : Fin g → (⊤ : Subgroup F))
    (hrel : (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = 1) (s : Fin k)
    (A : LocallyConstant V (ZMod (p ^ m))) (hA : ∀ e, A (t e) - A (o e) = edgePartIndicator c (p ^ m) s e)
    (v0 : V) (h : F → ZMod (p ^ m)) (hlc : IsLocallyConstant h) (hadd : ∀ x y, h (x * y) = h x + h y)
    (hc : h (c s) = 0) :
    ∑ i, (h (a i) * orbitDifference A v0 (b i : F) - h (b i) * orbitDifference A v0 (a i : F)) = 0 := by
  have h1 : h 1 = 0 := by
    have := hadd 1 1; rw [mul_one] at this; exact left_eq_add.mp this
  have hcyc : ∀ z ∈ Cyc (c s), h z = 0 :=
    additive_eqOn_cyc_of_apply_eq (c s) h (fun _ => 0) (hlc.comp_continuous continuous_subtype_val)
      (IsLocallyConstant.const 0) (fun x _ y _ => hadd x y) (fun _ _ _ _ => (add_zero 0).symm) hc
  have hh : ∀ x, ∀ y ∈ Cyc (c s), h (x * y) = h x := fun x y hy => by
    rw [hadd, hcyc y hy, add_zero]
  obtain ⟨Af, hAf⟩ := hE2 ⟨edgePartExtendByZero c (p ^ m) s h hh, edgeFunction_isLocallyConstant c (p ^ m) s h hh hlc⟩
  have hAf' : ∀ e, Af (t e) - Af (o e) = edgePartExtendByZero c (p ^ m) s h hh e := hAf
  have hk : ∀ w, ∃ κ, ∀ v, Af (w • v) = Af v + h w * A v + κ := fun w =>
    exists_const_translate_eq_of_edgeDifference_eq c o t hE1 heo het Af Af A w (h w) (fun e => by
      rw [hAf' (w • e), hAf' e, hA e]
      exact edgeFunction_smul c (p ^ m) s h hh hadd w e)
  choose κ hκ using hk
  let T : F → ZMod (p ^ m) := fun w => Af (w • v0) - Af v0
  let Θ : F →* heisenbergZModPow₂ p m :=
    { toFun := fun w => ⟨h w, orbitDifference A v0 w, T w⟩
      map_one' := by ext <;> simp [h1, orbitDifference, T]
      map_mul' := fun w w' => by
        ext
        · exact hadd w w'
        · exact indicatorPrimitive_lambda_mul c o t hE1 heo het s A hA v0 w w'
        · show T (w * w') = T w + T w' + h w * orbitDifference A v0 w'
          simp only [T, orbitDifference, mul_smul]
          rw [hκ w (w' • v0), hκ w v0]
          ring }
  let Θ' : (⊤ : Subgroup F) →* heisenbergZModPow₂ p m := Θ.comp (⊤ : Subgroup F).subtype
  have e := congrArg Θ' hrel
  rw [map_list_prod, List.map_ofFn, map_one] at e
  have e2 : (⇑Θ' ∘ fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹) = fun i =>
      (⟨0, 0, h (a i) * orbitDifference A v0 (b i : F) - h (b i) * orbitDifference A v0 (a i : F)⟩ : heisenbergZModPow₂ p m) := by
    funext i
    show Θ' (a i * b i * (a i)⁻¹ * (b i)⁻¹) = _
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, heisenbergZModPow_commutator]
    rfl
  rw [e2, heisenbergZModPow_prod_central] at e
  have := congrArg heisenbergZModPow₂.c e
  exact this
end
end
end AbsoluteGrothendieck.ClosedSurfaceGroups.EdgeClassDual
