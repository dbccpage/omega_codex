import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.CuspCommutator

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
theorem n1_of (iz : IZ) (vp : SurfaceGroupAffineActions) (cc : SurfaceGroupCuspidalElements) (uf : MovingCuspBasicProperties) : N1 := by
  intro p _ g n X U x i s bg hs hx
  obtain ⟨Λ, j1, -⟩ := leadingTerms_FJ_holds p g n U.P X.F (FilledGroupOfAddedCusp U.A X.hy)
  obtain ⟨γ, η, g1, g2, g3⟩ := nn_ex U
  obtain ⟨-, c2, -, c4⟩ := cc p g n X.F X.M.S X.hy
  have := (surfaceGroupBasicProperties_holds.2.2.1 p).1
  let c := U.A.N.S.c i.castSucc
  let C : Multiplicative ℤ_[p] →ₜ* U.P := c.comp ⟨AddMonoidHom.toMultiplicative (AddMonoidHom.mulRight s.toAdd), continuous_mul_const s.toAdd⟩
  have C1 : C (ofAdd 1) = c s := congrArg c (one_mul s.toAdd)
  obtain ⟨y, hy⟩ := isConj_iff.1 (U.A.old i)
  have hy : ∀ t, U.A.φ (c t) = y * X.M.S.c i t * y⁻¹ := fun t => by simpa using map_apply_ofAdd_eq_conj_of_one _ _ U.A.φ.toMonoidHom U.A.φ.continuous 1 y hy.symm t.toAdd
  have ci : Function.Injective fun t => U.A.φ (c t) := fun a b e => ((unitriangular_CU_holds p g n X.F X.M.S X.hy).2.2 i).1 (by simpa [hy] using e)
  have Ci : Function.Injective ((FilledGroupOfAddedCusp U.A X.hy).φ.comp C) := fun a b e => mul_left_injective₀ (show s.toAdd ≠ 0 from hs) (ci e)
  have cm : ∀ a b, Commute (c a) (c b) := fun a b => (Commute.all a b).map c
  have fx : ∀ e z, KernelConj U.A.N e z = z → Commute (U.A.f e) (X.M.j (U.A.φ z)) := fun e z h => mul_inv_eq_iff_eq_mul.1 (by rw [← j_kernelConj, ← phi_kernelConj_eq_kernelConj_phi, h])
  refine nn_lim U Λ _ 1 (fun j x ⟨H, h1, h2⟩ h => ?_) x bg (Λ.one.ge (show U.A.φ _ = 1 by rw [map_mul, map_inv, hx, mul_inv_cancel]))
  have hx : U.A.φ x = U.A.φ (c s) := by simpa [mul_inv_eq_one] using show U.A.φ _ = 1 from k2_N Λ _ h
  have hG : ((nG U x c).map γ).index ≠ 0 := fun z => h1 (Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_dvd_of_le fun v a => by
    obtain ⟨e, b, d⟩ := h2 v a
    obtain ⟨e', b', d'⟩ := (uf p g n X U).2.1 i.castSucc v
    obtain ⟨q, hq⟩ := (U.A.N.ex (e * e'⁻¹)).1 (by rw [map_mul, map_inv, b, b', mul_inv_cancel])
    have := (hx ▸ fx _ _ (kernelConj_eq_of_commute U d)).mul_left (fx _ _ (kernelConj_eq_of_commute U (d' s))).inv_left
    rw [← map_inv, ← map_mul, ← hq, U.A.fj, hy] at this
    obtain ⟨t, ht⟩ := c2 i s (y⁻¹ * U.A.φ q * y⁻¹⁻¹) hs (by simpa [mul_assoc] using (this.of_map X.M.inj).conj y⁻¹)
    have b2 : U.A.N.π (U.A.N.j (c t) * e') = X.M.j v := by simp [Mx_proj_comp_j, b']
    refine ⟨⟨_, (congrArg X.M.π b2).trans (Mx_proj_comp_j _ v)⟩, ⟨fun u => kernelConj_eq_of_commute U (((cm t u).map _).mul_left (d' u)), c t * q⁻¹, by rw [map_mul, map_inv, hy, ← ht]; group, U.A.N.inj ?_⟩, X.M.inj ((g1 _).trans b2)⟩
    rw [j_kernelConj, ← kernelConj_eq_of_commute U d.inv_left, j_kernelConj, kernelConj_eq_of_commute U d.inv_left]
    simp only [map_mul, map_inv, hq]; group))
  have ec : ∀ (e : nG U x c) t, Commute (η e) (U.A.φ (c t)) := fun e t => (g2 e ▸ fx _ _ (e.2.1 t)).of_map X.M.inj
  refine C1 ▸ k2_fix Λ j1 C Ci j x (C1 ▸ h) fun k φ hφ => C1 ▸ nn_core iz vp (γ.comp (nG U x c).subtype) (η.comp (nG U x c).subtype)
    ⟨fun s t => ∃ z, U.A.φ (C z) • s = t, fun s => ⟨1, by simp⟩, by rintro s _ ⟨z, rfl⟩; exact ⟨z⁻¹, by simp⟩, by rintro s _ _ ⟨z, rfl⟩ ⟨u, rfl⟩; exact ⟨u * z, by simp [mul_smul]⟩⟩ Set.univ
    ⟨⟨⟨{φ | ∀ z t, φ (U.A.φ (C z) • t) = φ t}, fun a b z t => congrArg₂ (· + ·) (a z t) (b z t)⟩, fun _ _ => rfl⟩, fun a z t => congrArg (-·) (a z t)⟩ (Λ.ms _ _ h) ?_
    (fun z => U.A.φ (C z.1) • z.2) (by fun_prop) (fun _ _ => Iff.rfl) ⟨isClopen_univ, fun _ _ _ _ => trivial⟩ (fun t _ L b => by_contra fun a => ?_) (fun φ a D d z t => ?_)
    (fun φ a ψ e b => nn_inv U Λ e s h (g3 e.1) φ ψ b fun κ k0 k1 => ?_) φ (fun z => k2_inv (U.A.φ.comp C) φ hφ z.toAdd) fun t a => (a trivial).elim
  · rintro e t _ ⟨z, rfl⟩
    exact ⟨z, funext fun a => show U.A.φ (c _) * (η e * _ * _) = η e * (U.A.φ (c _) * _) * _ by simp only [← mul_assoc, (ec e _).eq]⟩
  · refine hs (ci ((conj_eq_one_iff.1 (c4 _ ((t 0)⁻¹ * U.A.φ (c s) * (t 0)⁻¹⁻¹) (index_map_comp_subtype_ne_zero γ _ hG L a) ?_)).trans (by simp)))
    rintro _ ⟨e, d, rfl⟩
    obtain ⟨z, hz⟩ := b e d
    obtain ⟨z, hz⟩ : ∃ z, U.A.φ (c z) * (η e * t 0 * (γ e)⁻¹) = t 0 := ⟨_, congrFun hz 0⟩
    convert (((cm z s).map U.A.φ).mul_left (ec e s)).conj (t 0)⁻¹ using 1
    change γ e = _
    nth_rw 1 [← hz]; group
  · by_cases u : t ∈ D
    · rw [φ.indicator_of_mem _ u]; exact (φ.indicator_of_mem _ (d.2 _ _ ⟨z, rfl⟩ u)).trans (a z t)
    · rw [φ.indicator_of_notMem _ u]; exact φ.indicator_of_notMem _ fun v => u (d.2 _ _ ⟨z⁻¹, by simp⟩ v)
  rw [show κ * c s * κ⁻¹ * (c s)⁻¹ = κ * (c s * κ⁻¹ * (c s)⁻¹) by group] at k1 ⊢
  have key : ∀ l, κ ∈ Λ.H l → ∀ k φ ψ, IsScaledPullback 1 (U.A.φ (c s) • ·) φ ψ → Λ.pr l (κ * (c s * κ⁻¹ * (c s)⁻¹)) k φ = Λ.pr l κ k φ - Λ.pr l κ k ψ := fun l hl k φ ψ h => by
    rw [Λ.mul _ _ _ _ hl _ ((Λ.no _).conj_mem _ (inv_mem hl) _), filtration_pr_conj₂ Λ _ _ _ _ _ _ (inv_mem hl) h, filtration_pr_inv₂ Λ _ _ _ _ hl]
    ring
  have hl : ∀ l, l ≤ j → κ ∈ Λ.H (l + 1) := fun l => by
    induction l with
    | zero => exact fun _ => Λ.one.ge k0
    | succ l ih =>
      intro h
      have h1 := ih (by omega)
      refine (Λ.ker _ _ h1).2 (counting_TL_holds p X.F _ l _ Ci (Λ.ms _ _ h1) fun k φ ψ h2 => ?_)
      have := key _ h1 k φ ψ (C1 ▸ h2)
      rw [(Λ.ker _ _ (filtration_antitone₂ Λ (by omega) k1)).1 (filtration_antitone₂ Λ (by omega) k1)] at this
      exact sub_eq_zero.1 this.symm
  rw [key _ (hl j le_rfl) k φ φ fun t => by rw [map_one, one_mul, ← C1]; exact (a _ t).symm, sub_self]
theorem n3_of (iz : IZ) (vp : SurfaceGroupAffineActions) (cc : SurfaceGroupCuspidalElements) (uf : MovingCuspBasicProperties) : N3 := by
  intro p _ g n X U
  obtain ⟨Λ, j1, j2, -⟩ := leadingTerms_FJ_holds p g n U.P X.F (FilledGroupOfAddedCusp U.A X.hy)
  obtain ⟨γ, η, g1, g2, g3⟩ := nn_ex U
  let c := U.A.N.S.c (Fin.last n)
  refine ⟨Λ, fun x s bg hs => nn_lim U Λ _ 2 (fun j x ⟨H, h1, h2⟩ h => exists_conj_mul_cusp_inv_mem_filtration Λ (a := s.toAdd) hs j1 j2 j x h fun k φ hφ => functional_eq_zero_of_sub_const (nn_mass Λ j _ h) φ ?_) x bg⟩
  have hG : ((nG U x c).map γ).index ≠ 0 := fun z => h1 (Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_dvd_of_le fun v a => by
    obtain ⟨e, b, d⟩ := h2 v a
    have m : e ∈ nK U := (congrArg X.M.π b).trans (Mx_proj_comp_j _ v)
    obtain ⟨q, e', rfl : e = _, e1, -, e2⟩ := nn_d U ⟨e, m⟩
    have x2 := filtration_antitone₂ Λ (Nat.le_add_left 2 j) h
    have d := kernelConj_eq_of_commute U d
    have := mul_mem (inv_mem (Λ.en _ _ _ (g3 ⟨_, m⟩) _ _ x2).1) x2
    change (KernelConj U.A.N _ _)⁻¹ * _ ∈ _ at this
    rw [map_mul (KernelConj U.A.N _), d, map_inv, map_mul, kernelConj_j_eq_conj, MulAut.mul_apply, e2] at this
    rw [map_mul, kernelConj_j_eq_conj] at d
    exact ⟨⟨e', (congrArg X.M.π e1).trans m⟩, ⟨fun t => e2 t.toAdd, q⁻¹, by rw [map_inv, inv_eq_one]; exact map_eq_one_of_commutator_cusp_mem_filtration Λ (a := s.toAdd) hs q (by simpa [mul_assoc] using this),
      by conv_rhs => rw [← d]
         simp [mul_assoc]⟩, X.M.inj ((g1 _).trans (e1.trans b))⟩))
  have ec : ∀ e : nG U x c, η e = γ e := fun e => X.M.inj (by rw [g1, g2, (uf p g n X U).2.2.2.1 _ _ _ hs (e.2.1 s)])
  let _ : TopologicalSpace (Equiv.Perm (Fin (j + 2))) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin (j + 2))) := ⟨rfl⟩
  let R : Setoid (Fin (j + 2) → X.F) := ⟨fun s t => ∃ z : Equiv.Perm _, s ∘ z = t, fun s => ⟨1, rfl⟩, by rintro s _ ⟨z, rfl⟩; exact ⟨z⁻¹, by funext; simp⟩,
    by rintro s _ _ ⟨z, rfl⟩ ⟨u, rfl⟩; exact ⟨z * u, rfl⟩⟩
  have ct : Continuous fun z : Equiv.Perm (Fin (j + 2)) × (Fin (j + 2) → X.F) => z.2 ∘ z.1 := continuous_prod_of_discrete_left.2 fun z => continuous_pi fun i => continuous_apply (z i)
  obtain ⟨W, w1, w2, w3⟩ := SE_holds _ _ R _ {t | φ t ≠ φ 1} {1} ct (fun _ _ => Iff.rfl) (φ.2.isClopen_fiber _).compl.1 isClosed_singleton (by
    rintro t a _ rfl r; obtain ⟨z, rfl⟩ := R.symm r; exact a rfl)
  have D : ∀ (φ : LocallyConstant (Fin (j + 2) → X.F) (ZMod (p ^ k))) t, k2_D φ t = φ (Fin.snoc t 1) - φ (Fin.cons 1 t) := fun _ _ => rfl
  refine nn_core iz vp (γ.comp (nG U x c).subtype) (η.comp (nG U x c).subtype) R W ⟨⟨⟨{φ | ∀ t, PadicInt.toZModPow k s.toAdd * k2_D φ t = 0}, fun {u v} a b t => by
      have := a t; have := b t; simp only [D, LocallyConstant.add_apply] at *; grind⟩, fun _ => by simp [D]⟩, fun {u} a t => by
      have := a t; simp only [D, LocallyConstant.neg_apply] at *; grind⟩ (Λ.ms _ _ h) (by rintro e t _ ⟨z, rfl⟩; exact ⟨z, rfl⟩) _ ct (fun _ _ => Iff.rfl) w1
    (fun t u L b => by_contra fun a => Set.disjoint_singleton_left.1 w3 ((show t = 1 from funext fun i => ?_) ▸ u)) (fun φ a E d t => ?_)
    (fun φ a ψ e b => nn_inv U Λ e s h (g3 e.1) φ ψ b fun κ k0 k1 => pr_commutator_cusp_eq_zero Λ (a := s.toAdd) hs j2 j κ k0 k1 k φ a) _
    (fun t => (congrArg _ (sub_sub_sub_cancel_right _ _ (φ 1))).trans (hφ t)) fun t a => sub_eq_zero.2 (not_not.1 fun b => a (w2 b))
  · let M := L.map (γ.comp (nG U x c).subtype)
    let _ : MulAction M X.F := MulAction.compHom _ (MulAut.conj.comp M.subtype)
    refine (cc p g n X.F X.M.S X.hy).2.2.2 _ _ (index_map_comp_subtype_ne_zero (.id _) M (by simpa using index_map_comp_subtype_ne_zero γ _ hG L a) (MulAction.stabilizer M (t i)) ?_) (by
      rintro _ ⟨e, d, rfl⟩; exact mul_inv_eq_iff_eq_mul.1 d)
    rw [MulAction.index_stabilizer]
    refine Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self _) ((Set.finite_range t).subset ?_)
    rintro _ ⟨⟨_, e, d, rfl⟩, rfl⟩
    obtain ⟨z, hz⟩ := R.symm (b e d)
    exact ⟨z i, (congrFun hz i).trans (show η e * _ * _ = γ e * _ * _ by rw [ec]; rfl)⟩
  · have r : R (Fin.cons 1 t) (Fin.snoc t 1) := ⟨finRotate _, (Fin.snoc_eq_cons_rotate t 1).symm⟩
    rw [D]
    by_cases u : Fin.cons 1 t ∈ E
    · rw [φ.indicator_of_mem _ u, φ.indicator_of_mem _ (d.2 _ _ r u)]; exact a t
    · rw [φ.indicator_of_notMem _ u, φ.indicator_of_notMem _ fun v => u (d.2 _ _ (R.symm r) v)]; simp
end ProPGrothendieck.MarkedExtensions₂
