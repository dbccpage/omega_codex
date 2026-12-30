import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Pairing.SurfaceWithAddedCusp

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {g n k : ℕ} {P F V : Type} [Group P] [TopologicalSpace P] [Group F] [TopologicalSpace F] [AddCommGroup V] [Module (ZMod (p ^ k)) V]
theorem cocycle_cusp_eq_coboundary_add_smul (s : P →* Module.End (ZMod (p ^ k)) V) (e : P → V) (el : IsLocallyConstant e) (he : ∀ x y, e (x * y) = e x + s x (e y))
    (c : Multiplicative ℤ_[p] →ₜ* P) (y r : V) (sl : IsLocallyConstant fun x => s x y) (hr : ∀ x, s x r = r)
    (h : e (c (ofAdd 1)) = s (c (ofAdd 1)) y - y + r) (t : ℤ_[p]) : e (c (ofAdd t)) = s (c (ofAdd t)) y - y + PadicInt.toZModPow k t • r := by
  have e1 : e 1 = 0 := by simpa using he 1 1
  have hc : Continuous fun t : ℤ_[p] => c (ofAdd t) := c.continuous_toFun.comp continuous_ofAdd
  have hl : IsLocallyConstant fun t : ℤ_[p] => e (c (ofAdd t)) - (s (c (ofAdd t)) y - y + PadicInt.toZModPow k t • r) :=
    (el.comp_continuous hc).sub (((sl.comp_continuous hc).comp (· - y)).add ((isLocallyConstant_toZModPow₉ k).comp (· • r)))
  refine sub_eq_zero.1 ((PadicInt.denseRange_natCast (p := p)).induction_on t (hl.isClosed_fiber 0) fun m => sub_eq_zero.2 ?_)
  induction m with
  | zero => simp [e1]
  | succ m ih =>
    rw [Nat.cast_succ, ofAdd_add, map_mul, he, ih, h, rep_mul_apply, map_add, map_add, map_sub, hr, RingHom.map_one, add_smul, one_smul]
    abel
omit [Fact p.Prime] [TopologicalSpace P] in
theorem cocycle_coboundary_of_isConj (s : P →* Module.End (ZMod (p ^ k)) V) (e : P → V) (he : ∀ x y, e (x * y) = e x + s x (e y)) (c d : P) (y : V)
    (h : e c = s c y - y) (hd : IsConj c d) : ∃ y', e d = s d y' - y' := by
  obtain ⟨q, rfl⟩ := isConj_iff.1 hd
  refine ⟨s q y - e q, ?_⟩
  have := he (q * c * q⁻¹) q
  rw [inv_mul_cancel_right, he, h] at this
  rw [eq_sub_of_add_eq this.symm]
  simp only [map_sub, rep_mul_apply, rep_inv_apply_rep_apply]
  abel
variable [Pf P] [Pf F]
theorem pairing_value_intrinsic (A : FilledCuspSurfaceGroup p g n P F) (S : ProPSurfaceGroup p g n F) (ha : ∀ i, A.φ (A.T.a i) = S.a i) (hb : ∀ i, A.φ (A.T.b i) = S.b i)
    (hc : ∀ i t, A.φ (A.T.c i.castSucc t) = S.c i t) (ci : ∀ i, Function.Injective (S.c i)) (β : MulAut P) (σ : MulAut F) (u : ℤ_[p]ˣ) (hβ : A.IsLastCuspAutomorphism (β, σ, u))
    (ρ : F →* Module.End (ZMod (p ^ k)) V) (rl : ∀ v, IsLocallyConstant fun x => ρ x v) (O O' : F → V →ₗ[ZMod (p ^ k)] ZMod (p ^ k))
    (hO : ∀ x y v, O (x * y) v = O y v + O x (ρ y v)) (hO' : ∀ x y v, O' (x * y) v = O' y v + O' x (ρ y v)) (ol : ∀ v, IsLocallyConstant fun x => O' x v)
    (T : V →+ V) (hT : ∀ x v, T (ρ (σ x) v) = ρ x (T v)) (hTO : ∀ x v, O' (σ x) v = O x (T v))
    (Z : F → V) (zl : IsLocallyConstant Z) (hZ : ∀ x y, Z (x * y) = Z x + ρ x (Z y)) (ψ' : (Fin g ⊕ Fin g) ⊕ Fin n → V)
    (h : isDualChain ρ S.a S.b (fun i => S.c i (ofAdd 1)) Z ψ') :
    ∃ ψ, isDualChain ρ S.a S.b (fun i => S.c i (ofAdd 1)) (fun x => T (Z (σ x))) ψ ∧
      PadicInt.toZModPow k (u : ℤ_[p]) * ∑ s, O' (DualGenerators S.a S.b (fun i => S.c i (ofAdd 1)) s) (ψ' s) = ∑ s, O (DualGenerators S.a S.b (fun i => S.c i (ofAdd 1)) s) (ψ s) := by
  obtain ⟨-, b1, b2, τ, b3⟩ := hβ
  dsimp only at b1 b2 b3
  have c1 : A.φ (A.T.c (Fin.last n) (ofAdd 1)) = 1 := A.ker.ge (subset_closure (Subgroup.subset_normalClosure rfl))
  set c : Fin n → F := fun i => S.c i (ofAdd 1) with hcc
  set ν := ∑ s, O' (DualGenerators S.a S.b c s) (ψ' s) with hν
  let φ := A.φ.toMonoidHom
  let s' := (extensionByTrivialRep hO').comp φ
  have sl : ∀ y, IsLocallyConstant fun x => s' x y := fun y =>
    (((rl y.1).prodMk ((ol y.1).comp (y.2 + ·))).comp_continuous A.φ.continuous_toFun :)
  let y : Fin n → V × ZMod (p ^ k) := fun i => (ρ (CuspPrefixWord S.a S.b c i)⁻¹ (ψ' (.inr i)), 0)
  obtain ⟨e, el, he, ea, eb, ec⟩ := zx_holds₂ p g (n + 1) P A.T k _ s' (fun i => (Z (S.a i), 0)) (fun i => (Z (S.b i), 0))
    (Fin.snoc (α := fun _ => V × ZMod (p ^ k)) (fun i => extensionByTrivialRep hO' (c i) (y i) - y i) (0, -ν)) (fun v => (sl v).isOpen_fiber v) (by
      intro D _ π e a b d he h1 h2 h3
      rw [relator_succ_cusps, he, cocycle_relator_eq_sum_dual hO' (a := S.a) (b := S.b) (c := c) (ψ := ψ') (φ.comp π) e he a b (fun i => d i.castSucc) (fun i => (congrArg φ (h1 i).1).trans (ha i))
        (fun i => (congrArg φ (h2 i).1).trans (hb i)) (fun i => (congrArg φ (h3 i.castSucc).1).trans (hc i _)) y (fun i => by rw [(h1 i).2]; exact h.1 i)
        (fun i => by rw [(h2 i).2]; exact h.2.1 i) (fun i => by rw [(h3 _).2, Fin.snoc_castSucc]) (fun i => rep_apply_inv_apply _ _ _), isDualChain_sum_sub_eq_zero hZ S.one h, (h3 _).2, Fin.snoc_last]
      simp [s', extensionByTrivialRep_apply, hν])
  have Z1 : Z 1 = 0 := by simpa using hZ 1 1
  have e1 : e 1 = 0 := by simpa using he 1 1
  have he1 : ∀ x y, (e (x * y)).1 = (e x).1 + ρ (φ x) (e y).1 := fun x y => by rw [he]; rfl
  have ef : ∀ x, (e x).1 = Z (φ x) := by
    let H : Subgroup P :=
      { carrier := {x | (e x).1 = Z (φ x)}
        one_mem' := by simp [e1, Z1]
        mul_mem' := fun {x y} hx hy => by
          simp only [Set.mem_ofPred_eq] at hx hy ⊢
          rw [he1, map_mul, hZ, hx, hy]
        inv_mem' := fun {x} hx => by
          simp only [Set.mem_ofPred_eq] at hx ⊢
          have h1 := he1 x⁻¹ x
          have h2 := hZ (φ x⁻¹) (φ x)
          rw [← map_mul, inv_mul_cancel, map_one, Z1] at h2
          rw [inv_mul_cancel, e1, hx, Prod.fst_zero, h2] at h1
          exact (add_right_cancel h1).symm }
    refine mem_closed_subgroup_of_generators_mem₅ A.T H ?_ (fun i => ?_) (fun i => ?_) fun i => ?_
    · have := ((el.comp Prod.fst).sub (zl.comp_continuous A.φ.continuous_toFun)).isClosed_fiber 0
      convert this using 1
      ext x
      exact sub_eq_zero.symm
    · exact (congrArg Prod.fst (ea i)).trans (congrArg Z (ha i)).symm
    · exact (congrArg Prod.fst (eb i)).trans (congrArg Z (hb i)).symm
    · change (e _).1 = Z (A.φ _)
      rw [ec]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last, c1, Z1]
      · rw [Fin.snoc_castSucc, hc]
        exact (cocycle_cusp_eq_of_dualChain h i).symm
  have tl : τ (Fin.last n) = Fin.last n := by
    by_contra hn
    obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.2 hn
    have := φ.map_isConj (b3 (Fin.last n))
    change IsConj (A.φ _) (A.φ _) at this
    rw [b1, c1, map_one σ, ← hi, hc, isConj_one_left, ← map_one (S.c i)] at this
    exact u.ne_zero (ci i this)
  have cu : ∀ i : Fin n, ∃ y', e (β (A.T.c i.castSucc (ofAdd 1))) = s' (β (A.T.c i.castSucc (ofAdd 1))) y' - y' := fun i => by
    obtain ⟨i', hi⟩ := Fin.exists_castSucc_eq.2 (fun h => Fin.castSucc_ne_last i (τ.injective (h.trans tl.symm)) : τ i.castSucc ≠ Fin.last n)
    refine cocycle_coboundary_of_isConj s' e he _ _ (y i') ?_ (b3 _)
    have := cocycle_cusp_eq_coboundary_add_smul s' e el he (A.T.c i'.castSucc) (y i') 0 (sl _) (by simp) (by
      rw [ec, Fin.snoc_castSucc, add_zero]
      change _ = extensionByTrivialRep hO' (A.φ _) _ - _
      rw [hc]) u
    rwa [smul_zero, add_zero, hi] at this
  choose y' hy' using cu
  have la := cocycle_cusp_eq_coboundary_add_smul s' e el he (A.T.c (Fin.last n)) 0 (0, -ν) (sl _) (by simp [s', extensionByTrivialRep_apply]) (by rw [ec, Fin.snoc_last]; simp) u
  let L : V × ZMod (p ^ k) →+ V × ZMod (p ^ k) := T.prodMap (AddMonoidHom.id _)
  have hL : ∀ x w, L (s' (β x) w) = extensionByTrivialRep hO (φ x) (L w) := fun x w => by
    change (T (ρ (A.φ (β x)) _), _ + O' (A.φ (β x)) _) = _
    rw [b1, hT, hTO]; rfl
  have fe : ∀ x, (L (e (β x))).1 = T (Z (σ (A.φ x))) := fun x => by rw [← b1]; exact congrArg T (ef _)
  have hE : ∀ x z, L (e (β (x * z))) = L (e (β x)) + extensionByTrivialRep hO (φ x) (L (e (β z))) := fun x z => by rw [map_mul, he, map_add, hL]
  have hy : ∀ i : Fin n, L (e (β (A.T.c i.castSucc (ofAdd 1)))) = extensionByTrivialRep hO (c i) (L (y' i)) - L (y' i) := fun i => by
    rw [hy', map_sub, hL]; exact congrArg (fun z => extensionByTrivialRep hO z _ - _) (hc i _)
  let ψ : (Fin g ⊕ Fin g) ⊕ Fin n → V := Sum.elim (Sum.elim (fun i => -ρ (HandlePrefixWord S.a S.b i) (T (Z (σ (S.a i))))) fun i => -ρ (HandlePrefixWord S.a S.b i * S.a i) (T (Z (σ (S.b i)))))
    fun k => ρ (CuspPrefixWord S.a S.b c k) (L (y' k)).1
  refine ⟨ψ, ⟨fun i => by simp [ψ], fun i => by simp [ψ], fun i => ?_⟩, ?_⟩
  · have := congrArg Prod.fst (hy i)
    rw [fe, hc] at this
    exact (congrArg _ this).trans (rep_cusp_sub_eq_conj i _)
  · have h1 := cocycle_relator_eq_sum_dual hO (a := S.a) (b := S.b) (c := c) (ψ := ψ) φ (fun x => L (e (β x))) hE A.T.a A.T.b (fun i => A.T.c i.castSucc (ofAdd 1)) ha hb (fun i => hc i _)
      (fun i => L (y' i)) (fun i => by rw [fe, ha]; simp [ψ]) (fun i => by rw [fe, hb]; simp [ψ]) hy fun _ => rfl
    have h2 := hE (rel A.T.a A.T.b fun i => A.T.c i.castSucc (ofAdd 1)) (A.T.c (Fin.last n) (ofAdd 1))
    have h3 : β (A.T.c (Fin.last n) (ofAdd 1)) = A.T.c (Fin.last n) (ofAdd (u : ℤ_[p])) := by simpa [FilledCuspSurfaceGroup.c] using b2 1
    rw [← relator_succ_cusps A.T.a A.T.b fun i => A.T.c i (ofAdd 1), A.T.one, map_one β, e1, map_zero, h1, h3, la] at h2
    have := congrArg Prod.snd h2
    simp only [L, extensionByTrivialRep_apply] at this
    simp [-Fintype.sum_sum_type] at this
    linear_combination this
end
end ProPGrothendieck.CuspidalExtension
