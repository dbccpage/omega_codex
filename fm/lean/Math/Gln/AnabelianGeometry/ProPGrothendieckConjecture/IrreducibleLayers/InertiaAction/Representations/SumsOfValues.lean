import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Cocycles.Unipotent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.AdmissibleFunctions.FiniteModule

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Module Matrix
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.CuspidalExtension (KernelConj kernelConj_j_eq_conj j_kernelConj)
variable {p : ℕ} [Fact p.Prime]
section
variable {W Y Γ : Type} [AddCommGroup W] [Module ℂ_[p] W]
variable (p W Y) in
def valueFunctionalSpan : Submodule ℂ_[p] (Dual ℂ_[p] (Y → W)) := .span _ (Set.range fun i : Dual ℂ_[p] W × Y => i.1 ∘ₗ LinearMap.proj i.2)
theorem x2_sep [Module.Finite ℂ_[p] W] (b : W →ₗ[ℂ_[p]] Y → W) (g : Y → W) (h : ∀ l ∈ valueFunctionalSpan p W Y, (∀ w, l (b w) = 0) → l g = 0) : ∃ w, g = b w := by
  by_contra n
  let T := b.coprod (LinearMap.toSpanSingleton ℂ_[p] _ g)
  have := FiniteDimensional.mem_span_of_iInf_ker_le_ker (L := T.dualMap ∘ fun i : Dual ℂ_[p] W × Y => i.1 ∘ₗ LinearMap.proj i.2) (K := .snd _ _ _) fun v m => by_contra fun o => n ⟨-v.2⁻¹ • v.1, by
    have e : b v.1 + v.2 • g = 0 := funext fun y => (forall_dual_apply_eq_zero_iff ℂ_[p] _).1 fun l => (Submodule.mem_iInf _).1 m (l, y)
    rw [map_smul, eq_neg_of_add_eq_zero_left e, neg_smul_neg, inv_smul_smul₀ (show v.2 ≠ 0 from o)]⟩
  rw [Set.range_comp, ← Submodule.map_span] at this
  obtain ⟨l, m, e⟩ := this
  simpa [T, h l m fun w => by simpa [T] using LinearMap.congr_fun e (w, 0)] using LinearMap.congr_fun e (0, 1)
theorem x2_ind {T : Submodule ℂ_[p] (Γ → ℂ_[p])} {ζ : (Γ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {F : Γ → Y → W} {G : Y → W} (h : ∀ (l : Dual ℂ_[p] W) y, (fun e => l (F e y)) ∈ T ∧ (ζ fun e => l (F e y)) = l (G y))
    {l} (m : l ∈ valueFunctionalSpan p W Y) : (fun e => l (F e)) ∈ T ∧ (ζ fun e => l (F e)) = l G := by
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨i, rfl⟩ := m; exact h _ _
  | zero => exact ⟨zero_mem T, map_zero ζ⟩
  | add _ _ _ _ a b => exact ⟨add_mem a.1 b.1, (map_add ζ _ _).trans (congrArg₂ _ a.2 b.2)⟩
  | smul c _ _ a => exact ⟨T.smul_mem c a.1, (map_smul ζ c _).trans (congrArg _ a.2)⟩
variable {m : ℕ} (s : Γ → Matrix (Fin m) (Fin m) ℚ_[p])
def endEntryFunctional (i k : Fin m) : Dual ℂ_[p] (End ℂ_[p] (Fin m → ℂ_[p])) := LinearMap.proj i ∘ₗ LinearMap.applyₗ (Pi.single k 1)
theorem x2_e (A : Matrix (Fin m) (Fin m) ℚ_[p]) (i k) : endEntryFunctional i k (li A) = algebraMap _ ℂ_[p] (A i k) := by simp [endEntryFunctional, li]
theorem x2_x {a b : End ℂ_[p] (Fin m → ℂ_[p])} (h : ∀ i k, endEntryFunctional i k a = endEntryFunctional i k b) : a = b := (Pi.basisFun ℂ_[p] _).ext fun k => funext fun i => by simpa [endEntryFunctional] using h i k
theorem x2_Z (ζ : (Γ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) : functionalOnModuleMaps ζ (fun e => li (s e)) = toLin' (mz ζ s) := x2_x fun i k => by
  rw [dual_apply_functionalOnModuleMaps]; simp only [x2_e]; simp [endEntryFunctional, mz]
end
theorem x2_of (k1 : K1) (k2 : K2) (k3 : K3) (k4 : K4) (_ : AdmissibleSpaceThickening) (fa : CocycleFaithfulRestrictionLifting) (pk : ConjugatingPairFirstFacts) : X2 := by
  intro p _ g n X _ p2 ζ _ _ _ pz ζ' D ⟨pz', lk⟩ iv f hf bs d hd
  obtain ⟨⟨-, c0⟩, c1, -⟩ := k1 p X.E
  refine (Submodule.span_le (p := LinearMap.eqLocus (ζ' ∘ₗ LinearMap.funLeft _ _ fun x => d * x * d⁻¹) ζ')).2 ?_ (c1 ⊥ inferInstance f hf bs)
  rintro f ⟨m, r, i, k, rc, -, e⟩
  have gm : IsOpenSubgroupRepresentation r := ⟨⊤, rc.continuousOn, map_one r, fun _ _ _ _ => map_mul r _ _⟩
  obtain ⟨O, z, pi, hz⟩ := lk m r gm
  obtain ⟨a1, a2, -⟩ := k2 p X.E ζ _ r pz gm
  obtain ⟨L, hL⟩ : ∃ L : X.E →* End ℂ_[p] (Fin m → ℂ_[p]), ∀ e, li (r e) = L e := ⟨li.toMonoidHom.comp r, fun _ => rfl⟩
  have C : coeffsMemCo p L := dual_comp_mem_of_separating_family (fun i : Fin m × Fin m => endEntryFunctional i.1 i.2) (fun _ h => x2_x fun i k => h (i, k)) fun i => by simpa only [← hL, x2_e] using a1 _ _
  have C' : coeffsMemCo p fun e => L e⁻¹ := fun l => (c0 _ (C l)).1
  replace a2 := congrArg toLin' a2
  rw [toLin'_mul, toLin'_one, ← End.mul_eq_comp, ← End.one_eq_id] at a2
  rw [show rj r = fun y => L (X.M.j y) from funext fun y => hL _] at pi
  simp only [← x2_Z, hL] at hz a2
  suffices L d * functionalOnModuleMaps ζ' L * L d⁻¹ = functionalOnModuleMaps ζ' L by
    refine (point_apply_eq_of_eventuallyEq pz' ((Continuous.tendsto' (f := fun x => d * x * d⁻¹) (by fun_prop) 1 1 (by simp)).eventually e)).trans (Eq.trans ?_ (point_apply_eq_of_eventuallyEq pz' e).symm)
    simp only [← x2_e, hL, ← dual_apply_functionalOnModuleMaps L]
    rw [← this]
    simp only [map_mul]
    exact (dual_apply_functionalOnModuleMaps L (endEntryFunctional i k ∘ₗ LinearMap.mulLeftRight ℂ_[p] (L d, L d⁻¹))).symm
  generalize functionalOnModuleMaps ζ' L = Z' at hz ⊢
  obtain ⟨Y, hY⟩ : ∃ Y, functionalOnModuleMaps ζ (fun e => L e⁻¹) = Y := ⟨_, rfl⟩
  have rh := pi.1.1
  have cm : ∀ y ∈ O, Y * z * L (X.M.j y) = L (X.M.j y) * (Y * z) := fun y o => by
    have : z * L (X.M.j y) * z⁻¹.1 = 1 * functionalOnModuleMaps ζ L * L (X.M.j y) * Y * 1 := eq_of_forall_dual_apply_eq (p := p) fun l => (pi.1.2.2 l y o).trans (by
      rw [← hY, ← (functionalOnModuleMaps_mul pz (fun f m => (c0 f m).2.2) C C' ..).2, dual_apply_functionalOnModuleMaps]
      exact congrArg ζ (funext fun e => by simp [j_kernelConj]))
    rw [Units.mul_inv_eq_iff_eq_mul, one_mul, mul_one] at this
    rw [mul_assoc, this, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← hY, mul_eq_one_comm.1 a2, one_mul, mul_assoc]
  have b1 : Z' * (Y * z) = 1 := by
    have : Y * z * z = z * (Y * z) := (((pk p g n X O p2 ζ _ pz _ _ _ rh rh).2 z z pi.1).2.2.2 _ cm pi).1 pi
    rw [← mul_assoc, Units.mul_left_inj] at this
    rwa [this, ← mul_assoc, ← hz, ← hY]
  have dd : ∀ e, L e⁻¹ * L e = 1 := fun e => by rw [← map_mul, inv_mul_cancel, map_one]
  suffices L d * (Y * z) * L d⁻¹ - Y * z = 0 from left_inv_eq_right_inv (a := Y * z) (by
    rw [← sub_eq_zero.1 this, mul_assoc _ (L d⁻¹), ← mul_assoc (L d⁻¹), ← mul_assoc (L d⁻¹), dd, one_mul, mul_assoc, ← mul_assoc Z', b1, one_mul, ← map_mul, mul_inv_cancel, map_one]) (mul_eq_one_comm.1 b1)
  refine (fa p g n X O p2 ζ _ pz _ _ _ rh rh).1 _ fun V => ?_
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (((O ⊓ V).isOpen.isClosed_compl.isCompact.image X.M.j.continuous).isClosed.isOpen_compl)
    fun ⟨y, o, e⟩ => o (X.M.inj (e.trans (map_one _).symm) ▸ one_mem (O ⊓ V))
  let Q := N.toOpenSubgroup.comap X.M.j.toMonoidHom X.M.j.continuous
  have le : Q ≤ O ⊓ V := fun y o => by_contra fun u => hN o ⟨y, u, rfl⟩
  have q1 : ∀ e, ∀ y ∈ Q, KernelConj X.M e y ∈ Q := fun e y o => show X.M.j _ ∈ N.toSubgroup from j_kernelConj X.M e y ▸ N.isNormal'.conj_mem _ o e
  have cy : ∀ e c, IsAdmissibleCocycle Q (fun y => L (X.M.j y)) c → IsAdmissibleCocycle Q (fun y => L (X.M.j y)) fun y => L e⁻¹ (c (KernelConj X.M e y)) := fun e c h => by
    obtain ⟨u, S, s, i⟩ := ((k3 p g n X Q p2 _ _ ℂ_[p] c c).2 h.1).2.2.1 e fun y => ⟨fun o => by simpa using q1 e⁻¹ _ o, q1 e y⟩
    refine ⟨⟨u, S, s, fun l => i (l ∘ₗ L e⁻¹)⟩, fun x o y o' => ?_⟩
    simp only [map_mul, h.2 _ (q1 e x o) _ (q1 e y o'), map_add, j_kernelConj, ← End.mul_apply, ← mul_assoc, dd, one_mul]
  have A : ∀ c, IsAdmissibleCocycle Q (fun y => L (X.M.j y)) c → ∃ w, ∀ (l : Dual ℂ_[p] _), ∀ y ∈ Q, (fun e => l (L e⁻¹ (c (KernelConj X.M e y)))) ∈ MatrixCoefficientGerms p X.E ∧
      (ζ fun e => l (L e⁻¹ (c (KernelConj X.M e y)))) = l ((Y * z) (c y) + (L (X.M.j y) w - w)) := fun c h => by
    obtain ⟨u, ⟨c', t⟩, -⟩ := k4 p g n X Q p2 ζ _ pz c h.1
    obtain ⟨w, hw⟩ := pi.2 Q (le.trans inf_le_left) c c' h t
    refine ⟨(Y * z) w, fun l y o => ?_⟩
    have s : ∀ (a : End ℂ_[p] _) v, l (a v) = ∑ i, LinearMap.proj (R := ℂ_[p]) i v * (l ∘ₗ LinearMap.applyₗ (Pi.single i 1)) a := fun a v => by
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp
    rw [show (fun e => l (L e⁻¹ (c (KernelConj X.M e y)))) = ∑ i, (fun e => LinearMap.proj (R := ℂ_[p]) i (c (KernelConj X.M e y))) * fun e => (l ∘ₗ LinearMap.applyₗ (Pi.single i 1)) (L e⁻¹) from
      funext fun e => by rw [s, Finset.sum_apply]; rfl]
    refine ⟨sum_mem fun i _ => (c0 _ (u _ y o)).2.2 _ (C' _), ?_⟩
    rw [← End.mul_apply (L _), ← cm y (le o).1, End.mul_apply _ (L _), ← map_sub, ← map_add, ← hw y o, add_sub_cancel, ← End.mul_apply, mul_assoc, z.val_inv, mul_one, s, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [pz.2.2.1 _ (u _ y o) _ (C' _), t _ y o, ← hY, dual_apply_functionalOnModuleMaps]; rfl
  refine ⟨Q, le, fun c h => (x2_sep (LinearMap.pi fun y : Q => L (X.M.j y) - 1) (fun y => (L d * (Y * z) * L d⁻¹ - Y * z) (c y)) fun l m l0 => ?_).imp fun w e y o => congrFun e ⟨y, o⟩⟩
  obtain ⟨w, a⟩ := A c h
  obtain ⟨w', a'⟩ := A _ (cy d c h)
  obtain ⟨u, v⟩ := x2_ind (fun l (y : Q) => a l y y.2) m
  have d1 : ∀ v, L d (L d⁻¹ v) = v := LinearMap.congr_fun (mul_eq_one_comm.1 (dd d))
  have d2 : ∀ y, X.M.j ((KernelConj X.M d)⁻¹ y) = d⁻¹ * X.M.j y * d := fun y => by rw [← map_inv, j_kernelConj, inv_inv]
  have v' := (x2_ind (T := MatrixCoefficientGerms p X.E) (ζ := ζ) (F := fun e (y : Q) => L (d * e * d⁻¹)⁻¹ (c (KernelConj X.M (d * e * d⁻¹) y))) (G := fun y => (L d * (Y * z) * L d⁻¹) (c y) + (L (X.M.j y) (L d w') - L d w'))
    (fun l y => by simpa only [LinearMap.comp_apply, map_add, map_sub, j_kernelConj, inv_inv, map_mul, map_inv, _root_.mul_inv_rev, End.mul_apply, MulAut.mul_apply, MulAut.apply_inv_self, d1, d2] using a' (l ∘ₗ L d) _ (q1 d⁻¹ y y.2)) m).2
  rw [iv _ u ?_ d hd, v] at v'
  · have := (map_add l _ _).symm.trans (v'.trans (map_add l _ _))
    erw [l0, l0, add_left_inj] at this
    exact (map_sub l _ _).trans (sub_eq_zero.2 this.symm)
  filter_upwards [(continuous_snd.tendsto _).eventually_mem N.toOpenSubgroup.mem_nhds_one]
  rintro ⟨e, _⟩ o ⟨x, rfl⟩
  have k := (cy e c h).2
  beta_reduce at k
  have d3 : ∀ v, L (X.M.j x)⁻¹ (L (X.M.j x) v) = v := LinearMap.congr_fun (dd _)
  rw [← add_zero (l fun y : Q => L e⁻¹ _), ← l0 (L e⁻¹ (c (KernelConj X.M e x⁻¹))), ← map_add]
  refine congrArg l (funext fun y => ?_)
  have k1 := k 1 (one_mem Q) 1 (one_mem Q)
  have k2 := k _ (inv_mem (show x ∈ Q from o)) x o
  have k3 := k _ (mul_mem (show x ∈ Q from o) y.2) _ (inv_mem (show x ∈ Q from o))
  rw [mul_one, map_one X.M.j, map_one L, End.one_apply, left_eq_add] at k1
  rw [inv_mul_cancel, k1, map_inv X.M.j] at k2
  change L (e * X.M.j x)⁻¹ (c (KernelConj X.M (e * X.M.j x) y)) = L e⁻¹ (c (KernelConj X.M e y)) + (L (X.M.j y) (L e⁻¹ (c (KernelConj X.M e x⁻¹))) - L e⁻¹ (c (KernelConj X.M e x⁻¹)))
  rw [_root_.mul_inv_rev, map_mul, map_mul, End.mul_apply, MulAut.mul_apply, kernelConj_j_eq_conj, MulAut.conj_apply, k3, k x o y y.2, map_add, map_add, eq_neg_of_add_eq_zero_right k2.symm, map_mul, map_mul]
  simp only [End.mul_apply, d3]
  abel
end ProPGrothendieck.IR.J2
