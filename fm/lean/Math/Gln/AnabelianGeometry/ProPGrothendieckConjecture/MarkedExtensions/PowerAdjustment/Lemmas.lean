import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.ClopenClassStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F]
theorem n0_int (A : FilledCuspSurfaceGroup p g n P F) : ∃ J : P → C(F, ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p], (∀ x y, A.φ x = 1 → A.φ y = 1 → ∀ f, J (x * y) f = J x f + J y f) ∧
    (∀ (u : P → P) f, Continuous u → (∀ q, A.φ (u q) = 1) → Continuous fun q => J (u q) f) ∧
    (∀ σ τ, A.MovesKernelCusps σ 1 τ → ∀ x, A.φ x = 1 → ∀ f f' : C(F, ℤ_[p]), (∀ t, f' t = f (τ t)) → J (σ x) f = J x f') ∧ ∀ f, J (A.c 1) f = f 1 := by
  obtain ⟨Λ⟩ := degreeFiltration_FI_holds p g n P F A
  have hN : ∀ x, A.φ x = 1 → x ∈ Λ.H 1 := fun x h => Λ.one ▸ h
  let R (f : C(F, ℤ_[p])) (k : ℕ) := l2f (fun t : Fin 1 → F => f (t 0)) (f.continuous.comp (continuous_apply 0)) k
  have : ∀ x, ∃ L : C(F, ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p], A.φ x = 1 → ∀ f k, PadicInt.toZModPow k (L f) = Λ.pr 1 x k (R f k) := by
    intro x
    by_cases h : A.φ x = 1
    · have m := Λ.ms 1 x (hN x h)
      choose L hL using fun f : C(F, ℤ_[p]) => l2_lift _ m (fun t : Fin 1 → F => f (t 0)) (f.continuous.comp (continuous_apply 0))
      refine ⟨⟨⟨L, fun a b => PadicInt.ext_of_toZModPow.1 fun k => ?_⟩, fun r a => PadicInt.ext_of_toZModPow.1 fun k => ?_⟩, fun _ => hL⟩
      · rw [map_add, hL, hL, hL, ← m.1]
        congr 1; ext t; simp [residueOfContinuousFunction_apply]
      · change _ = PadicInt.toZModPow k (r * L a)
        rw [map_mul, hL, hL]
        exact Mz_map_const_mul m _ _ _ fun t => by simp [residueOfContinuousFunction_apply]
    · exact ⟨0, fun o => absurd o h⟩
  choose J hJ using this
  have c1 : A.φ (A.c 1) = 1 := A.ker.ge (subset_closure (Subgroup.subset_normalClosure rfl))
  refine ⟨J, fun x y hx hy f => PadicInt.ext_of_toZModPow.1 fun k => ?_, fun u f hu h => continuous_of_isLocallyConstant_toZModPow₂ _ fun k => ?_,
    fun σ τ e x hx f f' h => PadicInt.ext_of_toZModPow.1 fun k => ?_, fun f => PadicInt.ext_of_toZModPow.1 fun k => ?_⟩
  · rw [map_add, hJ x hx, hJ y hy, hJ _ (by rw [map_mul, hx, hy, mul_one]), Λ.mul 1 k _ x (hN x hx) y (hN y hy)]
  · simp only [hJ _ (h _)]
    exact (Λ.lc 1 k _).comp_continuous hu
  · obtain ⟨h1, h2⟩ := Λ.en σ 1 τ e 1 x (hN x hx)
    rw [Λ.one] at h1
    rw [hJ x hx, hJ _ h1]
    exact h2 k _ _ fun t => by simp [R, residueOfContinuousFunction_apply, h]
  · rw [hJ _ c1, Λ.pt, map_one, one_mul]; rfl
theorem n0_heis {D R : Type} [Group D] [CommRing R] (l m z : D → R) (hl : ∀ x y, l (x * y) = l x + l y) (hm : ∀ x y, m (x * y) = m x + m y)
    (hz : ∀ x y, z (x * y) = z x + z y + l x * m y) (a b : Fin g → D) : z (CuspidalExtension.rel a b Fin.elim0) = ∑ i, (l (a i) * m (b i) - l (b i) * m (a i)) := by
  let t : D →* mu_H R := MonoidHom.mk' (fun x => ⟨l x, 0, m x, 0, z x⟩) fun x y => by ext <;> simp [mu_m, hl, hm, hz]
  have h (i) : t (a i * b i * (a i)⁻¹ * (b i)⁻¹) = mu_c (ofAdd (l (a i) * m (b i) - l (b i) * m (a i))) := by
    simp only [map_mul, map_inv]
    change _ = mu_H.mk _ _ _ _ _
    ext <;> simp only [mu_m, mu_i, toAdd_ofAdd, t, MonoidHom.mk'_apply] <;> ring
  have : t (CuspidalExtension.rel a b Fin.elim0) = mu_c (ofAdd (∑ i, (l (a i) * m (b i) - l (b i) * m (a i)))) := by
    rw [CuspidalExtension.rel, ofAdd_sum, ← List.prod_ofFn, map_list_prod, List.map_ofFn, List.ofFn_zero, List.prod_nil, mul_one, map_list_prod, List.map_ofFn]
    congr 2
    exact funext h
  exact congrArg mu_H.z this
theorem n0_ext (O : OpenSubgroup F) (u : O → ℤ_[p]) (hu : Continuous u) : ∃ L : C(F, ℤ_[p]), (∀ y h, L y = u ⟨y, h⟩) ∧ ∀ y ∉ O, L y = 0 := by
  classical
  refine ⟨⟨fun y => if h : y ∈ O then u ⟨y, h⟩ else 0, ?_⟩, fun y h => dif_pos h, fun y h => dif_neg h⟩
  refine continuousOn_univ.1 ((Set.union_compl_self (O : Set F)) ▸ ContinuousOn.union_of_isClosed ?_ ?_ O.isClosed O.isOpen.isClosed_compl)
  · exact continuousOn_iff_continuous_domRestrict.2 (hu.congr fun y => Eq.symm (dif_pos (show y.1 ∈ O from y.2)))
  · exact continuousOn_const.congr fun y hy => dif_neg hy
theorem n0_core (A : FilledCuspSurfaceGroup p g n P F) (J : P → C(F, ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p]) (j1 : ∀ x y, A.φ x = 1 → A.φ y = 1 → ∀ f, J (x * y) f = J x f + J y f)
    (j2 : ∀ (u : P → P) f, Continuous u → (∀ q, A.φ (u q) = 1) → Continuous fun q => J (u q) f)
    (j3 : ∀ σ τ, A.MovesKernelCusps σ 1 τ → ∀ x, A.φ x = 1 → ∀ f f' : C(F, ℤ_[p]), (∀ t, f' t = f (τ t)) → J (σ x) f = J x f')
    (β : P →* P) (y : F) (b1 : A.MovesKernelCusps β 1 (· * y)) (b2 : ∀ q, A.φ (β q) = A.φ q) (O : Subgroup F) (θ ψ : C(F, ℤ_[p])) (l : F → ℤ_[p]) (r : ℤ_[p])
    (t1 : ∀ s ∈ O, ∀ t, θ (s * t) = θ t) (t2 : ∀ t, θ (t * y) = θ t) (hl : ∀ s ∈ O, ∀ t ∈ O, l (s * t) = l s + l t)
    (s1 : ∀ s ∈ O, ∀ t, ψ (s * t) = ψ t + l s * θ t) (s2 : ∀ t, ψ (t * y) = ψ t + r * θ t) :
    ∃ m : F → ℤ_[p], Continuous m ∧ (∀ s ∈ O, ∀ t, m (s * t) = m s + m t) ∧ (∀ q, β q = q → m (A.φ q) = 0) ∧
      ∀ (h : ℕ) (a b : Fin h → P), (∀ i, A.φ (a i) ∈ O) → (∀ i, A.φ (b i) ∈ O) → A.φ (CuspidalExtension.rel a b Fin.elim0) = 1 →
        ∑ i, (l (A.φ (a i)) * m (A.φ (b i)) - l (A.φ (b i)) * m (A.φ (a i))) = r * J (CuspidalExtension.rel a b Fin.elim0) θ := by
  have k1 : ∀ q, A.φ (β q * q⁻¹) = 1 := fun q => by rw [map_mul, map_inv, b2, mul_inv_cancel]
  have j0 : ∀ f, J 1 f = 0 := fun f => by simpa using j1 1 1 (map_one _) (map_one _) f
  have o1 : ∀ q q' (f f' : C(F, ℤ_[p])), (∀ t, f' t = f (A.φ q * t)) → J (β (q * q') * (q * q')⁻¹) f = J (β q * q⁻¹) f + J (β q' * q'⁻¹) f' := by
    intro q q' f f' h
    rw [← j3 _ _ (En_conj₂ A q) _ (k1 q') f f' h, ← j1 _ _ (k1 q) (by simp [b2])]
    congr 2
    simp [mul_assoc]
  have o2 : ∀ x, A.φ x = 1 → ∀ f f' : C(F, ℤ_[p]), (∀ t, f' t = f (t * y)) → J (β x * x⁻¹) f = J x f' - J x f := by
    intro x hx f f' h
    rw [← j3 _ _ b1 x hx f f' h, eq_sub_iff_add_eq, ← j1 _ _ (k1 x) hx, inv_mul_cancel_right]
  obtain ⟨m, hm⟩ : ∃ m : F → ℤ_[p], ∀ q, m (A.φ q) = J (β q * q⁻¹) θ := by
    refine ⟨fun s => J (β (Function.surjInv A.onto s) * (Function.surjInv A.onto s)⁻¹) θ, fun q => ?_⟩
    have h := Function.surjInv_eq A.onto (A.φ q)
    dsimp only
    generalize Function.surjInv A.onto (A.φ q) = q' at h ⊢
    have h' : A.φ (q' * q⁻¹) = 1 := by simp [h]
    have := o1 (q' * q⁻¹) q θ θ fun t => by rw [h', one_mul]
    rwa [o2 _ h' θ θ fun t => (t2 t).symm, sub_self, zero_add, inv_mul_cancel_right] at this
  have hq : Topology.IsQuotientMap A.φ := (A.φ.continuous_toFun.isClosedMap).isQuotientMap A.φ.continuous_toFun A.onto
  have m2 : ∀ s ∈ O, ∀ t, m (s * t) = m s + m t := by
    intro s hs t
    obtain ⟨s, rfl⟩ := A.onto s
    obtain ⟨t, rfl⟩ := A.onto t
    rw [← map_mul, hm, hm, hm]
    exact o1 _ _ _ _ fun t => (t1 _ hs t).symm
  refine ⟨m, hq.continuous_iff.2 ((j2 _ θ (b1.1.mul continuous_inv) k1).congr fun q => (hm q).symm), m2, fun q h => by rw [hm, h, mul_inv_cancel, j0],
    fun h a b ha hb hr => ?_⟩
  have := n0_heis (D := O.comap A.φ.toMonoidHom) (fun x => l (A.φ x)) (fun x => m (A.φ x)) (fun x => J (β x * (x : P)⁻¹) ψ)
    (fun x x' => by rw [Subgroup.coe_mul, map_mul]; exact hl _ x.2 _ x'.2) (fun x x' => by rw [Subgroup.coe_mul, map_mul]; exact m2 _ x.2 _)
    (fun x x' => by
      rw [Subgroup.coe_mul, o1 _ _ ψ (ψ + l (A.φ x) • θ) fun t => (s1 _ x.2 t).symm, map_add, map_smul, hm, add_assoc]; rfl)
    (fun i => ⟨a i, ha i⟩) fun i => ⟨b i, hb i⟩
  have e : ((CuspidalExtension.rel (fun i => (⟨a i, ha i⟩ : O.comap A.φ.toMonoidHom)) (fun i => ⟨b i, hb i⟩) Fin.elim0 : O.comap A.φ.toMonoidHom) : P) = CuspidalExtension.rel a b Fin.elim0 :=
    (map_surface_rel (O.comap A.φ.toMonoidHom).subtype ..).trans (by congr 1; exact Subsingleton.elim _ _)
  refine this.symm.trans ?_
  rw [e, o2 _ hr ψ (ψ + r • θ) fun t => (s2 t).symm, map_add, map_smul, add_sub_cancel_left]; rfl
end ProPGrothendieck.MarkedExtensions₂
