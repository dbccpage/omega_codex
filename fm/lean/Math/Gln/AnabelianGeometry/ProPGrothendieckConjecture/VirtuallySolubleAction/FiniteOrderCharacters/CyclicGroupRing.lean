import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.FiniteOrderCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part05

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Topology Polynomial PadicInt
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime]
theorem exists_cyclic_group_ring_augmentation_dvd (n c : ℕ) : ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℤ_[p] R) (d : ℕ) (_ : Module.Basis (Fin d) ℤ_[p] R) (γ : R) (ε : R →ₐ[ℤ_[p]] ℤ_[p]),
    γ ^ p ^ (n + c) = 1 ∧ ε γ = 1 ∧ ∀ r, γ ^ p ^ c * r = r → (p : ℤ_[p]) ^ n ∣ ε r := by
  have m : (X ^ p ^ (n + c) - C 1 : ℤ_[p][X]).Monic := monic_X_pow_sub_C _ (NeZero.ne _)
  have h : (X ^ p ^ (n + c) - C 1 : ℤ_[p][X]).eval₂ (RingHom.id _) 1 = 0 := by simp
  refine ⟨AdjoinRoot (X ^ p ^ (n + c) - C 1 : ℤ_[p][X]), inferInstance, inferInstance, _, (AdjoinRoot.powerBasis' m).basis, AdjoinRoot.root _,
    { AdjoinRoot.lift _ _ h with commutes' := fun r => AdjoinRoot.lift_of h }, ?_, AdjoinRoot.lift_root h, fun r e => ?_⟩
  · have := AdjoinRoot.mk_self (f := (X ^ p ^ (n + c) - C 1 : ℤ_[p][X]))
    rwa [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_one, sub_eq_zero] at this
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective r
  rw [← AdjoinRoot.mk_X, ← map_pow, ← map_mul, AdjoinRoot.mk_eq_mk, ← sub_one_mul, map_one, add_comm, pow_add, pow_mul, ← mul_geom_sum,
    mul_dvd_mul_iff_left (by simpa using (monic_X_pow_sub_C (1 : ℤ_[p]) (NeZero.ne (p ^ c))).ne_zero)] at e
  have := map_dvd (evalRingHom 1) e
  show _ ∣ AdjoinRoot.lift _ _ h _
  rw [AdjoinRoot.lift_mk]
  simpa [eval_finsetSum] using this
theorem exists_mu_eq_coordinate {h : ℕ} (i : Fin h ⊕ Fin h) : ∃ δ : Fin h ⊕ Fin h → ℤ, ∀ (A : Type) [CommRing A] (Y : _ → A), SurfaceGroupOuterActions.mu Y (fun k => δ k) = Y i := by
  rcases i with i | i
  · exact ⟨Pi.single (.inr i) 1, fun A _ Y => by simp [SurfaceGroupOuterActions.mu, Pi.single_apply]⟩
  · exact ⟨Pi.single (.inl i) (-1), fun A _ Y => by simp [SurfaceGroupOuterActions.mu, Pi.single_apply, apply_ite]⟩
theorem mu_mul_linear_combination {A : Type} [CommRing A] {h : ℕ} (a b e : A) (Y L D : Fin h ⊕ Fin h → A) : SurfaceGroupOuterActions.mu (fun k => e * Y k) (fun k => a * L k - b * D k) = e * (a * SurfaceGroupOuterActions.mu Y L - b * SurfaceGroupOuterActions.mu Y D) := by
  simp only [SurfaceGroupOuterActions.mu, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem cyclicCoveringFixedClasses_holds : CyclicCoveringFixedClasses := by
  intro p _ Q _ _ _ _ _ _ g a b G _ hQ _ _ _ U O h x χ f n c t ⟨o, sf, _⟩ hf ⟨y, uy⟩ hO ht fix
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  have hU : ProP p U := fun N n _ => by
    obtain ⟨e, he⟩ := MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ hQ ⟨N.map U.subtype, o.isOpenMap_subtype_val _ n⟩
    exact ((Nat.dvd_prime_pow Fact.out).1 (show N.index ∣ p ^ e by rw [← he]; exact Dvd.intro _ (Subgroup.index_map_subtype _).symm)).imp fun _ => And.right
  have dn {M : Type} [AddGroup M] [TopologicalSpace M] [T2Space M] (u v : U → M) (cu : Continuous u) (cv : Continuous v) (a : ∀ y z, u (y * z) = u y + u z) (b : ∀ y z, v (y * z) = v y + v z)
      (e : ∀ i, u (x i) = v (x i)) (y : U) : u y = v y :=
    SurfaceGroupOuterActions.M.mk_dense hU sf ((MonoidHom.mk' (M := U) (G := Multiplicative M) u a).eqLocus (MonoidHom.mk' (G := Multiplicative M) v b)) (isClosed_eq (f := u) (g := v) cu cv :) (by rintro (i | i) <;> exact e _) y
  have dv m (z : ℤ_[p]) : toZModPow m z = 0 ↔ (p : ℤ_[p]) ^ m ∣ z := by rw [← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton]
  have lc := (FinitelyGeneratedFields.et_cont_iff _).1 (hf.1.comp (continuous_subtype_val (p := (· ∈ U))))
  have ad (y z : U) : f (y * z).1 = f y + f z := hf.2.2 _ y.2 _ z.2
  lift y to U using by_contra fun m => uy.ne_zero (hf.2.1 y m)
  obtain ⟨i, ui⟩ : ∃ i, IsUnit (f (x i)) := by
    by_contra! k
    have d z : toZModPow 1 z = 0 ↔ ¬ IsUnit (z : ℤ_[p]) := by rw [dv, pow_one, ← norm_lt_one_iff_dvd, not_isUnit_iff]
    exact (d _).1 (dn (fun y : U => toZModPow 1 (f y)) 0 (lc 1).continuous continuous_const (fun y z => by rw [ad, map_add]) (by simp) (fun i => (d _).2 (k i)) y) uy
  obtain ⟨δ, hδ⟩ := exists_mu_eq_coordinate i
  obtain ⟨l₀, c₀, a₀, b₀⟩ := FinitelyGeneratedFields.et_ex sf (fun k => δ (.inl k)) fun k => δ (.inr k)
  obtain ⟨R, _, _, d, B, γ, ε, r1, r2, r3⟩ := exists_cyclic_group_ring_augmentation_dvd (p := p) n c
  let := moduleTopology ℤ_[p] R
  have : IsModuleTopology ℤ_[p] R := ⟨rfl⟩
  have := Module.Finite.of_basis B
  have := IsModuleTopology.isTopologicalRing ℤ_[p] R
  let H : R ≃ₜ (Fin d → ℤ_[p]) := ⟨B.equivFun.toEquiv, IsModuleTopology.continuous_of_linearMap B.equivFun.toLinearMap, IsModuleTopology.continuous_of_linearMap B.equivFun.symm.toLinearMap⟩
  have := H.symm.compactSpace
  have := H.symm.totallyDisconnectedSpace
  have : CompactSpace (⊤ : AddSubgroup R) := isCompact_iff_compactSpace.1 isCompact_univ
  let v (y : U) := (toZModPow (n + c) (f y)).val
  let ψ : U →* R := ⟨⟨fun y => γ ^ v y, by simp [v, show f 1 = 0 by simpa using ad 1 1]⟩, fun y z => by
    simp only [v]; rw [ad, map_add, ZMod.val_add, ← pow_eq_pow_mod _ r1, pow_add]⟩
  have hv y : ψ y = γ ^ (toZModPow (n + c) (f y)).val := rfl
  let u k := ∑ j ∈ Finset.range (v (x k)), γ ^ j
  lift t to U using ((hO t).1 ht).1
  refine ⟨ui.unit⁻¹.1 * (l₀ t).toAdd, fun l hl => ?_⟩
  let L k := algebraMap ℤ_[p] R (l (x k))
  obtain ⟨z, zc, zx⟩ := exists_cocycle_with_values₂ (ψ := ψ) (A := ⊤) (fun _ _ _ => trivial) ((lc _).comp fun s => γ ^ s.val).continuous (by
      simpa [Function.comp_def] using ((continuous_algebraMap ℤ_[p] R).tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (by simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))))
    hU sf (fun k => ⟨u i * L k - SurfaceGroupOuterActions.mu u L * δ k, trivial⟩) (by
      rw [show (fun k => ψ (x k) - 1) = fun k => (γ - 1) * u k from funext fun k => (mul_geom_sum γ _).symm, mu_mul_linear_combination, hδ]; ring)
  obtain ⟨cz, co⟩ := continuous_and_cocycle_of_mem_Zc₂ zc
  have le : O ≤ U := fun y m => ((hO y).1 m).1
  have p1 (y : U) (m : y.1 ∈ O) : ψ y = 1 := by rw [hv, (dv _ _).2 ((hO _).1 m).2]; simp
  have oO : IsOpen (O : Set Q) := by
    convert o.inter (((FinitelyGeneratedFields.et_cont_iff _).1 hf.1 (n + c)).isOpen_fiber 0) using 1
    ext y; simp [hO, dv]
  have pw (m : ℕ) : f (y ^ m).1 = m * f y := by
    induction m with
    | zero => simpa using ad 1 1
    | succ m ih => rw [pow_succ, ad, ih]; push_cast; ring
  let q := y ^ (p ^ c * (toZModPow (n + c) uy.unit⁻¹.1).val)
  have q1 : ψ q = γ ^ p ^ c := by
    rw [hv, pw, Nat.cast_mul, map_mul, map_mul, map_natCast, map_natCast, ZMod.natCast_zmod_val, mul_assoc, ← map_mul, IsUnit.val_inv_mul, map_one, mul_one, ZMod.val_natCast, ← pow_eq_pow_mod _ r1]
  have fq : f (q * t * q⁻¹).1 = f t := by
    have := ad (q * t * q⁻¹) q
    rw [inv_mul_cancel_right, ad, add_comm] at this
    exact (add_right_cancel this).symm
  have m : (q * t * q⁻¹).1 ∈ O := (hO _).2 ⟨Subtype.prop _, fq ▸ ((hO _).1 ht).2⟩
  have e1 : z (q * t * q⁻¹) = z t := H.injective (funext fun j => by
    obtain ⟨F, F1, F2⟩ := exists_extension_of_additive_on_open oO (fun y => H (z (Subgroup.inclusion le y)) j) ((continuous_apply j).comp (H.continuous.comp (cz.comp (continuous_inclusion le)))) fun y w => by
      rw [map_mul, co, p1 _ y.2, one_mul]; exact congrFun (map_add B.equivFun _ _) j
    exact (F2 ⟨_, m⟩).symm.trans ((fix q q.2 (by rw [pw, Nat.cast_mul, Nat.cast_pow, mul_assoc]; exact dvd_mul_right _ _) F F1).trans (F2 ⟨_, ht⟩)))
  have e2 := co (q * t * q⁻¹) q
  rw [inv_mul_cancel_right, co, e1, p1 _ m, one_mul, add_comm, add_left_inj, q1] at e2
  have e3 := r3 _ e2
  have eu k : ε (u k) = v (x k) := by simp [u, r2]
  rw [dn (fun y => ε (z y)) (fun y => v (x i) * l y - SurfaceGroupOuterActions.mu (fun k => (v (x k) : ℤ_[p])) (fun k => l (x k)) * (l₀ y).toAdd) ((IsModuleTopology.continuous_of_linearMap ε.toLinearMap).comp cz)
    ((continuous_const.mul (hl.1.comp continuous_subtype_val)).sub (continuous_const.mul (continuous_toAdd.comp c₀))) (fun y w => by simp [co, hv, r2])
    (fun y w => by rw [Subgroup.coe_mul, hl.2.2 _ y.2 _ w.2, map_mul, toAdd_mul]; ring) (fun k => by
      have : (l₀ (x k)).toAdd = δ k := by
        cases k
        exacts [a₀ _, b₀ _]
      simp [show z (x k) = _ from congrFun zx k, this, eu, L, SurfaceGroupOuterActions.mu]) t] at e3
  have ev k : toZModPow n (v (x k) : ℤ_[p]) = toZModPow n (f (x k)) := by
    rw [map_natCast, ZMod.natCast_val, cast_toZModPow _ _ (Nat.le_add_right n c)]
  rw [← ui.dvd_mul_left, mul_sub, ← mul_assoc, ← mul_assoc, IsUnit.mul_val_inv, one_mul, mul_comm (l₀ t).toAdd]
  rw [← dv] at e3 ⊢
  simpa only [SurfaceGroupOuterActions.mu, map_sub, map_mul, map_sum, ev] using e3
end ProPGrothendieck.VirtuallySolubleAction
