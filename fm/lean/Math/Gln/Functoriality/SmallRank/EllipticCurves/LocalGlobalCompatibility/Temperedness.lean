import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.LocalParameter
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.SphericalCriterion
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.RankTwoParameters
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.EigenvalueStatements
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.TraceInvarianceTemperedness
open WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open AutomorphicTensorProduct (cf)

theorem temp (S : SupercuspidalCorrespondenceExists) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (x : Pt) [IsCMField x.k] (π : Cusp x.k (Fin 2)) (hu : π.Unitary) :
    ∀ e ∈ Cusp.par x π, e.2 = 0 := by
  intro e he
  have W := LocalCoefficients.wlf.weil
  obtain ⟨F₀, L, _, _, a, b, ss⟩ := SolubleTowers.Tw.adm_cm x.k inferInstance
  have T : TotallyRealAndCMFunctoriality.Tempered (⟨⟨2, π⟩, two_pos, hu⟩ : UC x.k) := C.c3b F₀ x.k L a b ss _ (show 2 ≤ 5 by omega)
  set y := ptV x.k x.v with hy
  have m := W.mv y x le_rfl x.ov
  have ePar : Cusp.par x π = resP y x (WeilDeligneTheory.mv y x) (Cusp.par y π) :=
    (LocalCoefficients.Det.parOps S 2 y π).2.2.2.2.2.2 x _ (RingEquiv.refl _) π m.2 (fun a => (mem_Gal.1 m.1 a a.2).symm)
      (isConj_refl π)
  rw [ePar] at he
  obtain ⟨b', hb', c', -, rfl⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.res_mem he
  exact T.1 x.v b' hb'

end ModularityOverCMFields.TraceInvarianceTemperedness
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.TraceInvarianceTemperedness
open WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc

theorem unip_one {M : Mat 2 ℂ} (t1 : M.trace = 2) (t2 : (M * M).trace = 2) (C : ℝ)
    (hb : ∀ k : ℕ, ∀ i j, ‖(M ^ k) i j‖ ≤ C) : M = 1 := by
  set N := M - 1 with hN
  have N2 : N * N = 0 := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at t1 t2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hN, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      first
      | linear_combination (1 / 2 : ℂ) * t2 + ((M 0 0 - M 1 1) / 2 - 1) * t1
      | linear_combination (1 / 2 : ℂ) * t2 + ((M 1 1 - M 0 0) / 2 - 1) * t1
      | linear_combination M 0 1 * t1
      | linear_combination M 1 0 * t1
  have pw : ∀ k : ℕ, M ^ k = 1 + (k : ℂ) • N := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have eM : M = 1 + N := by rw [hN]; abel
      rw [pow_succ, ih]
      conv_lhs => rw [eM]
      rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, N2, smul_zero, add_zero]
      push_cast; rw [add_smul, one_smul]; abel
  have z : N = 0 := by
    ext i j
    by_contra hne
    have p : 0 < ‖N i j‖ := norm_pos_iff.2 hne
    obtain ⟨k, hk⟩ := exists_nat_gt ((C + 1) / ‖N i j‖)
    have b := hb k i j
    rw [pw k] at b
    have e : ((1 : Mat 2 ℂ) + (k : ℂ) • N) i j = (1 : Mat 2 ℂ) i j + (k : ℂ) * N i j := by simp
    rw [e] at b
    have n1 : ‖(1 : Mat 2 ℂ) i j‖ ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    have t : ‖(k : ℂ) * N i j‖ ≤ ‖(1 : Mat 2 ℂ) i j + (k : ℂ) * N i j‖ + ‖(1 : Mat 2 ℂ) i j‖ := by
      calc ‖(k : ℂ) * N i j‖ = ‖((1 : Mat 2 ℂ) i j + (k : ℂ) * N i j) + (-(1 : Mat 2 ℂ) i j)‖ := by congr 1; ring
        _ ≤ _ := by rw [← norm_neg ((1 : Mat 2 ℂ) i j)]; exact norm_add_le _ _
    rw [norm_mul, Complex.norm_natCast] at t
    have := (div_lt_iff₀ p).1 hk
    linarith
  have : M = 1 + N := by rw [hN]; abel
  rw [this, z, add_zero]

theorem inv_mul_mem_inertia_of_isFrob {x : Pt} {φ g : G} (hφ : IsFrob x.k x.P φ) (hg : IsFrob x.k x.P g) : φ⁻¹ * g ∈ LocalInertiaGroup x.k x.P := by
  have W := LocalCoefficients.wlf.weil
  have φW : φ ∈ x.W := Subgroup.subset_closure hφ
  have gW : g ∈ x.W := Subgroup.subset_closure hg
  have d1 := (W.ker x φ φW).2.2 hφ
  have d2 := (W.ker x g gW).2.2 hg
  have d0 : deg x.k x.P (1 : G) = 0 := (W.ker x 1 (one_mem _)).1.2 (one_mem _)
  have di : deg x.k x.P φ⁻¹ = -1 := by
    have := W.mul x φ⁻¹ (inv_mem φW) φ φW
    rw [inv_mul_cancel, d0, d1] at this
    linarith
  refine (W.ker x _ (mul_mem (inv_mem φW) gW)).1.1 ?_
  rw [W.mul x _ (inv_mem φW) _ gW, di, d2]; norm_num

theorem not_inertia_trivial_of_irreducible_dim_two {x : Pt} (a : BoundedIrreducibleWeilCharacter x.k x.P) (h2 : ⌊(a.1 1).re⌋₊ = 2) (hI : ∀ τ ∈ LocalInertiaGroup x.k x.P, a.1 τ = a.1 1) :
    False := by
  have W := LocalCoefficients.wlf.weil
  obtain ⟨n, ρ, -, ir, ⟨C, hC⟩, e⟩ := a.2
  have v1 : a.1 1 = n := by
    rw [e]; simp only [ch, subgroupExtendByZero_of_mem₂ _ (one_mem _)]; show (ρ 1).trace = n; simp
  have n2 : n = 2 := by rw [v1] at h2; simpa using h2
  subst n2
  have tr2 : ∀ g (hg : g ∈ LocalInertiaGroup x.k x.P), (ρ ⟨g, (W.le x).1 hg⟩).trace = 2 := fun g hg => by
    have := hI g hg
    rw [v1, e] at this
    simp only [ch, subgroupExtendByZero_of_mem₂ _ ((W.le x).1 hg)] at this
    exact_mod_cast this
  have triv : ∀ τ (hτ : τ ∈ LocalInertiaGroup x.k x.P), ρ ⟨τ, (W.le x).1 hτ⟩ = 1 := fun τ hτ => by
    refine unip_one (tr2 τ hτ) ?_ C fun m i j => ?_
    · have := tr2 (τ * τ) (mul_mem hτ hτ)
      rwa [show (⟨τ * τ, (W.le x).1 (mul_mem hτ hτ)⟩ : x.W) = ⟨τ, (W.le x).1 hτ⟩ * ⟨τ, (W.le x).1 hτ⟩ from rfl,
        map_mul] at this
    · rw [← map_pow]; exact hC _ i j
  obtain ⟨φ, hφ⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.exists_frob x
  have φW : φ ∈ x.W := Subgroup.subset_closure hφ
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.mulVecLin (ρ ⟨φ, φW⟩))
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have ev : ρ ⟨φ, φW⟩ *ᵥ v = μ • v := by
    have := hv.apply_eq_smul
    rwa [Matrix.mulVecLin_apply] at this
  have v0 : v ≠ 0 := hv.2
  have key : ∀ w (hw : w ∈ x.W), ∃ c : ℂ, ρ ⟨w, hw⟩ *ᵥ v = c • v := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem g hg =>
      have i := inv_mul_mem_inertia_of_isFrob hφ hg
      have eq : (⟨g, Subgroup.subset_closure hg⟩ : x.W) = ⟨φ, φW⟩ * ⟨φ⁻¹ * g, (W.le x).1 i⟩ :=
        Subtype.ext (by simp)
      exact ⟨μ, by rw [eq, map_mul, triv _ i, mul_one, ev]⟩
    | one => exact ⟨1, by rw [show (⟨1, one_mem _⟩ : x.W) = 1 from rfl, map_one, Matrix.one_mulVec, one_smul]⟩
    | mul g h hg hh ihg ihh =>
      obtain ⟨c, hc⟩ := ihg
      obtain ⟨d, hd⟩ := ihh
      refine ⟨c * d, ?_⟩
      rw [show (⟨g * h, mul_mem hg hh⟩ : x.W) = ⟨g, hg⟩ * ⟨h, hh⟩ from rfl, map_mul, ← Matrix.mulVec_mulVec, hd,
        Matrix.mulVec_smul, hc, smul_smul, mul_comm]
    | inv g hg ih =>
      obtain ⟨c, hc⟩ := ih
      have one : ρ ⟨g⁻¹, inv_mem hg⟩ * ρ ⟨g, hg⟩ = 1 := by
        rw [← map_mul, show (⟨g⁻¹, inv_mem hg⟩ : x.W) * ⟨g, hg⟩ = 1 from Subtype.ext (inv_mul_cancel g), map_one]
      have h1 : ρ ⟨g⁻¹, inv_mem hg⟩ *ᵥ (ρ ⟨g, hg⟩ *ᵥ v) = v := by
        rw [Matrix.mulVec_mulVec, one, Matrix.one_mulVec]
      rw [hc, Matrix.mulVec_smul] at h1
      have c0 : c ≠ 0 := fun c0 => v0 (by rw [← h1, c0, zero_smul])
      refine ⟨c⁻¹, ?_⟩
      rw [← h1, smul_smul, inv_mul_cancel₀ c0, one_smul, h1]
  have st : ∀ g : x.W, ∀ u ∈ Submodule.span ℂ {v}, ρ g *ᵥ u ∈ Submodule.span ℂ {v} := by
    intro g u hu
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hu
    obtain ⟨c, hc⟩ := key g.1 g.2
    rw [Matrix.mulVec_smul, hc, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  rcases ir.2 _ st with h | h
  · exact v0 ((Submodule.mem_bot ℂ).1 (h ▸ Submodule.mem_span_singleton_self v))
  · have l := finrank_span_le_card (R := ℂ) ({v} : Set (Fin 2 → ℂ))
    rw [h, finrank_top] at l
    simp at l

end ModularityOverCMFields.TraceInvarianceTemperedness
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.TraceInvarianceTemperedness
open WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc

theorem val1 {x : Pt} (a : BoundedIrreducibleWeilCharacter x.k x.P) (h : ⌊(a.1 1).re⌋₊ = 1) : a.1 1 = 1 := by
  obtain ⟨n, -, b⟩ := a.isB (b := False)
  have v := TotallyRealModularity.FrobeniusRootsBaseChange.val_one b
  rw [v] at h ⊢
  simp at h
  simp [h]

theorem dim_j0 {x : Pt} (e : IrrF x × ℝ) (h : e.1.2 = 0) : (locOf x).dim e.1 = ⌊(e.1.1.1 1).re⌋₊ := by
  show ⌊(e.1.1.1 1).re⌋₊ * (e.1.2 + 1) = _
  rw [h]; simp

theorem shape2 {x : Pt} {φ : Par x} (d : parameterDim φ = 2) (t0 : ∀ e ∈ φ, e.2 = 0)
    (h2 : ∀ τ ∈ LocalInertiaGroup x.k x.P, chP x φ τ = 2) :
    (∃ b : BoundedIrreducibleWeilCharacter x.k x.P, IsUnramifiedIrreducible b ∧ b.1 1 = 1 ∧ φ = {((b, 1), 0)}) ∨
    (Unr φ ∧ ∃ e f : BoundedIrreducibleWeilCharacter x.k x.P, e.1 1 = 1 ∧ f.1 1 = 1 ∧ φ = ((e, 0), 0) ::ₘ {((f, 0), 0)}) := by
  have W := LocalCoefficients.wlf.weil
  by_cases hj : ∃ e ∈ φ, e.1.2 ≠ 0
  · obtain ⟨⟨⟨b, j⟩, t⟩, he, hj⟩ := hj
    obtain ⟨e1, e2, e3⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.shape d he hj
    have t' : t = 0 := t0 _ he
    change j = 1 at e2
    subst e2 t'
    refine .inl ⟨b, fun g hg => ?_, e3, e1⟩
    have := h2 g hg
    rw [e1, ModularityOverCMFields.LocalParameterDetOne.chP_of_mem_inertia _ hg] at this
    erw [Multiset.map_singleton, Multiset.sum_singleton] at this
    change b.1 g * (((1 : ℕ) : ℂ) + 1) = 2 at this
    push_cast at this
    linear_combination this / 2
  push Not at hj
  obtain ⟨e, he⟩ : ∃ e, e ∈ φ := Multiset.exists_mem_of_ne_zero (by rintro rfl; simp [parameterDim] at d)
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem he
  have D : (locOf x).dim e.1 + (t.map fun c => (locOf x).dim c.1).sum = 2 := by
    have h' : ((e ::ₘ t).map fun c => (locOf x).dim c.1).sum = 2 := d
    rwa [Multiset.map_cons, Multiset.sum_cons] at h'
  have pe := TotallyRealModularity.FrobeniusRootsBaseChange.dim_pos e.1
  rw [dim_j0 e (hj e he)] at D pe
  have ine : ∀ τ ∈ LocalInertiaGroup x.k x.P, ((e ::ₘ t).map fun c : IrrF x × ℝ => c.1.1.1 τ).sum = 2 := fun τ hτ => by
    rw [← h2 τ hτ, ModularityOverCMFields.LocalParameterDetOne.chP_of_mem_inertia _ hτ]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun c hc => by rw [hj c hc]; simp)
  have e0 : e = ((e.1.1, 0), 0) := Prod.ext (Prod.ext rfl (hj e he)) (t0 e he)
  by_cases d2 : ⌊(e.1.1.1 1).re⌋₊ = 2
  · exfalso
    have tz : t = 0 := by
      by_contra c
      obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero c
      have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem (fun c => (locOf x).dim c.1) hu)
      have p := TotallyRealModularity.FrobeniusRootsBaseChange.dim_pos u.1
      omega
    subst tz
    have v : ∀ τ ∈ LocalInertiaGroup x.k x.P, e.1.1.1 τ = 2 := fun τ hτ => by
      have := ine τ hτ; erw [Multiset.map_singleton, Multiset.sum_singleton] at this; exact this
    exact not_inertia_trivial_of_irreducible_dim_two e.1.1 d2 fun τ hτ => by rw [v τ hτ, v 1 (one_mem _)]
  have d1 : ⌊(e.1.1.1 1).re⌋₊ = 1 := by omega
  have ts : (t.map fun c => (locOf x).dim c.1).sum = 1 := by omega
  obtain ⟨f, hf⟩ : ∃ f, f ∈ t := Multiset.exists_mem_of_ne_zero (by rintro rfl; simp at ts)
  obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem hf
  have hf' : f ∈ e ::ₘ f ::ₘ t' := Multiset.mem_cons_of_mem hf
  rw [Multiset.map_cons, Multiset.sum_cons] at ts
  have pf := TotallyRealModularity.FrobeniusRootsBaseChange.dim_pos f.1
  have t0' : t' = 0 := by
    by_contra c
    obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero c
    have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem (fun c => (locOf x).dim c.1) hu)
    have p := TotallyRealModularity.FrobeniusRootsBaseChange.dim_pos u.1
    omega
  subst t0'
  have df : ⌊(f.1.1.1 1).re⌋₊ = 1 := by
    rw [Multiset.map_zero, Multiset.sum_zero, add_zero, dim_j0 f (hj f hf')] at ts; exact ts
  have f0 : f = ((f.1.1, 0), 0) := Prod.ext (Prod.ext rfl (hj f hf')) (t0 f hf')
  have ve := val1 e.1.1 d1
  have vf := val1 f.1.1 df
  have me := TotallyRealModularity.FrobeniusRootsBaseChange.hom1 e.1.1 ve
  have mf := TotallyRealModularity.FrobeniusRootsBaseChange.hom1 f.1.1 vf
  have un : ∀ τ ∈ LocalInertiaGroup x.k x.P, e.1.1.1 τ = 1 ∧ f.1.1.1 τ = 1 := fun τ hτ => by
    have s1 : e.1.1.1 τ + f.1.1.1 τ = 2 := by
      have := ine τ hτ; erw [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton] at this; exact this
    have s2 : e.1.1.1 (τ * τ) + f.1.1.1 (τ * τ) = 2 := by
      have := ine _ (mul_mem hτ hτ); erw [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton] at this; exact this
    have hW := (W.le x).1 hτ
    rw [me _ hW _ hW, mf _ hW _ hW] at s2
    have q : (e.1.1.1 τ - 1) ^ 2 = 0 := by linear_combination (1 / 2 : ℂ) * s2 - (1 / 2 : ℂ) * (f.1.1.1 τ + 2 - e.1.1.1 τ) * s1
    have q' := pow_eq_zero_iff two_ne_zero |>.1 q
    exact ⟨by linear_combination q', by linear_combination s1 - q'⟩
  refine .inr ⟨fun c hc => ?_, e.1.1, f.1.1, ve, vf, by rw [← e0, ← f0]; rfl⟩
  show c.1.2 = 0 ∧ IsUnramifiedIrreducible c.1.1
  refine ⟨hj c hc, fun g hg => ?_⟩
  rcases Multiset.mem_cons.1 hc with rfl | hc'
  · exact (un g hg).1
  · rw [Multiset.mem_singleton.1 hc']; exact (un g hg).2

end ModularityOverCMFields.TraceInvarianceTemperedness
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.TraceInvarianceTemperedness
open WeilDeligneTheory AutomorphicRepresentationsGL AutomorphicRepresentationsGL.SteinbergAndConvergenceLemmas SymmetricPowerDeduction.Loc
open PolarisedDeformation (pt)

theorem iwahori_fixed_of_steinberg_or_spherical (S : SupercuspidalCorrespondenceExists) {x : Pt} (π : Cusp x.k (Fin 2))
    (h : AutomorphicRepresentationsGL.IsSt (π.loc x.v) ∨ (π.loc x.v).Sph) : Fixes (π.loc x.v) (AutomorphicRepresentationsGL.Iw x.v 2) := by
  have g : (π.loc x.v).Good := (LocalCoefficients.locF_holds _ 2 π x.v).1.1
  have R := recX LocalCoefficients.wlf (LocalCoefficients.Det.locP S) x
  exact (R.2.1 2 _ two_pos g).2 h

theorem isSt_of (S : SupercuspidalCorrespondenceExists) {x : Pt} (π : Cusp x.k (Fin 2)) (b : BoundedIrreducibleWeilCharacter x.k x.P) (hb : IsUnramifiedIrreducible b)
    (h : Cusp.par x π = {((b, 1), 0)}) : AutomorphicRepresentationsGL.IsSt (π.loc x.v) := by
  have g : (π.loc x.v).Good := (LocalCoefficients.locF_holds _ 2 π x.v).1.1
  have R := recX LocalCoefficients.wlf (LocalCoefficients.Det.locP S) x
  exact ((R.2.1 2 _ two_pos g).1).2 ⟨b, 0, hb, h⟩

theorem seg_frob {x : Pt} {g : G} (hg : IsFrob x.k x.P g) :
    seg x 1 ((0 : ℝ) : ℂ) g = ((√(x.q : ℝ) : ℝ) : ℂ) + (((√(x.q : ℝ) : ℝ) : ℂ))⁻¹ := by
  have W := LocalCoefficients.wlf.weil
  have hW : g ∈ x.W := Subgroup.subset_closure hg
  have d1 : deg x.k x.P g = 1 := ((W.ker x g hW).2).2 hg
  have q0 : (0 : ℝ) ≤ (x.q : ℝ) := Nat.cast_nonneg _
  have e : ((√(x.q : ℝ) : ℝ) : ℂ) = ((x.q : ℕ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow q0]; push_cast; rfl
  simp only [seg, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Pi.add_apply]
  unfold nrm
  rw [d1, e, ← Complex.cpow_neg]
  congr 1 <;> congr 1 <;> push_cast <;> ring

theorem st_case (S : SupercuspidalCorrespondenceExists) {x : Pt} (π : Cusp x.k (Fin 2)) (cc : π.IsCC (Hecke.one x.k)) (b : BoundedIrreducibleWeilCharacter x.k x.P)
    (hb : IsUnramifiedIrreducible b) (h : Cusp.par x π = {((b, 1), 0)}) {g : G} (hg : IsFrob x.k x.P g) {a : ℂ} (ha : a ≠ 0)
    (hE : chP x (Cusp.par x π) g = a + a⁻¹) :
    ∃ c : ℂ, (∃ (ϖ : (TameTaylorWilesSystems.Fv x.v)ˣ) (u : (π.loc x.v).Y), TameTaylorWilesSystems.Unif ϖ ∧ u ≠ 0 ∧
      u ∈ TameTaylorWilesSystems.Iso (π.loc x.v).π (TameTaylorWilesSystems.IwahoriSubgroup₃ x.v 2) 1 ∧
      TameTaylorWilesSystems.hkR (π.loc x.v).π (TameTaylorWilesSystems.IwahoriSubgroup₃ x.v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ x.v 2) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1)) u = c • u) ∧
      ((c = ((√(x.q : ℝ) : ℝ) : ℂ) * a⁻¹ ∧ a ^ 2 = (x.q : ℂ)) ∨
        (c = ((√(x.q : ℝ) : ℝ) : ℂ) * a ∧ a⁻¹ ^ 2 = (x.q : ℂ))) := by
  obtain ⟨c, ϖ, u, u1, u2, u3, u4, c2, hbc⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.st_c S π cc b hb h
  refine ⟨c, ⟨ϖ, u, u1, u2, u3, u4⟩, ?_⟩
  have bc := hbc g hg
  have bg : b.1 g = c := by linear_combination (-(b.1 g)) * c2 + c * bc
  rw [h, TotallyRealModularity.FrobeniusRootsBaseChange.chP_singleton_eq_mul_seg, Pi.mul_apply, seg_frob hg, bg] at hE
  set s : ℂ := ((√(x.q : ℝ) : ℝ) : ℂ) with hs
  have q1 := (LocalCoefficients.wlf.weil.phi x).2.2.1
  have qp : (0 : ℝ) < x.q := by exact_mod_cast (by omega : 0 < x.q)
  have s0 : s ≠ 0 := by rw [hs]; exact_mod_cast (Real.sqrt_pos.2 qp).ne'
  have ss : s ^ 2 = (x.q : ℂ) := by
    rw [hs, ← Complex.ofReal_pow, Real.sq_sqrt qp.le]; push_cast; rfl
  have ha1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have hs1 : s * s⁻¹ = 1 := mul_inv_cancel₀ s0
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right (by linear_combination c2)
  have quad : (a - c * s) * (a - c * s⁻¹) = 0 := by
    linear_combination (-a) * hE + c ^ 2 * hs1 + c2 - ha1
  rcases mul_eq_zero.1 quad with h1 | h1
  · have ea : a = c * s := by linear_combination h1
    refine .inl ⟨?_, ?_⟩
    · rw [ea, mul_inv, ci, mul_left_comm, hs1, mul_one]
    · rw [ea, mul_pow, c2, one_mul, ss]
  · have ea : a = c * s⁻¹ := by linear_combination h1
    refine .inr ⟨?_, ?_⟩
    · rw [ea, mul_left_comm, hs1, mul_one]
    · rw [ea, mul_inv, inv_inv, ci, mul_pow, c2, one_mul, ss]

end ModularityOverCMFields.TraceInvarianceTemperedness
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.TraceInvarianceTemperedness
open WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open AutomorphicTensorProduct (cf)

theorem weilCharacter_eq_parameter_character (x : Pt) (π : Cusp x.k (Fin 2)) : LocalLanglandsCorrespondence.wI x {cf π two_pos} = chP x (Cusp.par x π) := by
  show chP _ (LocalLanglandsCorrespondence.parI _ _) = _
  rw [show LocalLanglandsCorrespondence.parI x {cf π two_pos} = Cusp.par x π from Multiset.singleton_bind _ _]

theorem deg_zpow {x : Pt} {g : G} (hg : IsFrob x.k x.P g) (k : ℤ) : deg x.k x.P (g ^ k) = k := by
  have W := LocalCoefficients.wlf.weil
  have gW : g ∈ x.W := Subgroup.subset_closure hg
  have d1 : deg x.k x.P g = 1 := ((W.ker x g gW).2).2 hg
  have d0 : deg x.k x.P (1 : G) = 0 := (W.ker x 1 (one_mem _)).1.2 (one_mem _)
  have di : deg x.k x.P g⁻¹ = -1 := by
    have := W.mul x g⁻¹ (inv_mem gW) g gW
    rw [inv_mul_cancel, d0, d1] at this
    linarith
  induction k using Int.induction_on with
  | zero => simpa using d0
  | succ i ih => rw [zpow_add_one, W.mul x _ (zpow_mem gW _) _ gW, ih, d1]
  | pred i ih => rw [zpow_sub_one, W.mul x _ (zpow_mem gW _) _ (inv_mem gW), ih, di]; ring

theorem chr_deg {x : Pt} (e : BoundedIrreducibleWeilCharacter x.k x.P) (e1 : e.1 1 = 1) (hu : IsUnramifiedIrreducible e) {g : G} (hg : IsFrob x.k x.P g) :
    ∀ w ∈ x.W, e.1 w = e.1 g ^ deg x.k x.P w := by
  have W := LocalCoefficients.wlf.weil
  have m := TotallyRealModularity.FrobeniusRootsBaseChange.hom1 e e1
  have gW : g ∈ x.W := Subgroup.subset_closure hg
  have eg : e.1 g ≠ 0 := fun h0 => by
    have := m g gW g⁻¹ (inv_mem gW)
    rw [mul_inv_cancel, e1, h0, zero_mul] at this
    exact one_ne_zero this
  have d0 : deg x.k x.P (1 : G) = 0 := (W.ker x 1 (one_mem _)).1.2 (one_mem _)
  intro w hw
  induction hw using Subgroup.closure_induction with
  | mem h hh =>
    have i := inv_mul_mem_inertia_of_isFrob hg hh
    have dh : deg x.k x.P h = 1 := (W.ker x h (Subgroup.subset_closure hh)).2.2 hh
    calc e.1 h = e.1 (g * (g⁻¹ * h)) := by rw [mul_inv_cancel_left]
      _ = e.1 g := by rw [m _ gW _ ((W.le x).1 i), hu _ i, mul_one]
      _ = _ := by rw [dh, zpow_one]
  | one => rw [d0, zpow_zero, e1]
  | mul h k hh hk ih1 ih2 => rw [m _ hh _ hk, W.mul x _ hh _ hk, zpow_add₀ eg, ih1, ih2]
  | inv h hh ih =>
    have := m _ hh _ (inv_mem hh)
    rw [mul_inv_cancel, e1, ih] at this
    have dd := W.mul x _ hh _ (inv_mem hh)
    rw [mul_inv_cancel, d0] at dd
    rw [show deg x.k x.P h⁻¹ = -deg x.k x.P h by linarith, zpow_neg]
    exact eq_inv_of_mul_eq_one_right this.symm

theorem norm_one {E : ℂ} (E0 : E ≠ 0) {C : ℝ} (h : ∀ k : ℤ, ‖E ^ k‖ ≤ C) : ‖E‖ = 1 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · have g1 : 1 < ‖E⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 E0)).2 hl
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C g1
    have := h (-(n : ℤ))
    rw [zpow_neg, zpow_natCast, ← inv_pow, norm_pow] at this
    linarith
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hl
    have := h n
    rw [zpow_natCast, norm_pow] at this
    linarith

theorem bounded_of_dim_one {x : Pt} (e : BoundedIrreducibleWeilCharacter x.k x.P) (e1 : e.1 1 = 1) : ∃ C : ℝ, ∀ w ∈ x.W, ‖e.1 w‖ ≤ C := by
  obtain ⟨n, ρ, -, -, ⟨C, hC⟩, he⟩ := e.2
  have v1 : e.1 1 = n := by
    rw [he]; simp only [ch, subgroupExtendByZero_of_mem₂ _ (one_mem _)]; show (ρ 1).trace = n; simp
  have n1 : n = 1 := by rw [e1] at v1; exact_mod_cast v1.symm
  subst n1
  refine ⟨C, fun w hw => ?_⟩
  rw [he]; simp only [ch, subgroupExtendByZero_of_mem₂ _ hw]
  show ‖(ρ ⟨w, hw⟩).trace‖ ≤ C
  rw [Matrix.trace_fin_one]; exact hC _ 0 0

theorem frob_unit {x : Pt} (e : BoundedIrreducibleWeilCharacter x.k x.P) (e1 : e.1 1 = 1) (hu : IsUnramifiedIrreducible e) {g : G} (hg : IsFrob x.k x.P g) :
    e.1 g ≠ 0 ∧ ‖e.1 g‖ = 1 := by
  have gW : g ∈ x.W := Subgroup.subset_closure hg
  have m := TotallyRealModularity.FrobeniusRootsBaseChange.hom1 e e1
  have eg : e.1 g ≠ 0 := fun h0 => by
    have := m g gW g⁻¹ (inv_mem gW)
    rw [mul_inv_cancel, e1, h0, zero_mul] at this
    exact one_ne_zero this
  obtain ⟨C, hC⟩ := bounded_of_dim_one e e1
  refine ⟨eg, norm_one eg (C := C) fun k => ?_⟩
  have := hC _ (zpow_mem gW k)
  rwa [chr_deg e e1 hu hg _ (zpow_mem gW k), deg_zpow hg] at this

end ModularityOverCMFields.TraceInvarianceTemperedness
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.TraceInvarianceTemperedness
open WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open AutomorphicTensorProduct (cf)

theorem ps_case (S : SupercuspidalCorrespondenceExists) {x : Pt} (π : Cusp x.k (Fin 2)) (e f : BoundedIrreducibleWeilCharacter x.k x.P) (e1 : e.1 1 = 1) (f1 : f.1 1 = 1)
    (hU : Unr (Cusp.par x π)) (h : Cusp.par x π = ((e, 0), 0) ::ₘ {((f, 0), 0)}) {g : G} (hg : IsFrob x.k x.P g)
    {a : ℂ} (ha : a ≠ 0) (hE : ∀ n : ℤ, chP x (Cusp.par x π) (g ^ n) = a ^ n + a⁻¹ ^ n) :
    ‖a‖ = 1 ∧ (π.loc x.v).Sph ∧ AutomorphicTensorProduct.sat (π.loc x.v) = {a, a⁻¹} := by
  have gW : g ∈ x.W := Subgroup.subset_closure hg
  have ue : IsUnramifiedIrreducible e := (hU _ (by rw [h]; exact Multiset.mem_cons_self _ _)).2
  have uf : IsUnramifiedIrreducible f := (hU _ (by rw [h]; exact Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _))).2
  have sph : (π.loc x.v).Sph := (LocalCoefficients.Det.parOps S 2 x π).2.2.2.2.2.1.2 hU
  have s0 : ∀ w, seg x 0 ((0 : ℝ) : ℂ) w = 1 := fun w => by simp [seg, nrm]
  have cw : ∀ w ∈ x.W, chP x (Cusp.par x π) w = e.1 g ^ deg x.k x.P w + f.1 g ^ deg x.k x.P w := fun w hw => by
    rw [h, ← chr_deg e e1 ue hg w hw, ← chr_deg f f1 uf hg w hw]
    unfold chP
    erw [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
    simp only [Pi.add_apply, Pi.mul_apply, s0, mul_one]
  have h1 := hE 1
  have h2 := hE 2
  rw [cw _ (zpow_mem gW _), deg_zpow hg] at h1 h2
  simp only [zpow_one] at h1
  simp only [zpow_two] at h2
  have ha1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have EF : e.1 g * f.1 g = 1 := by
    linear_combination (1 / 2 : ℂ) * (e.1 g + f.1 g + a + a⁻¹) * h1 - (1 / 2 : ℂ) * h2 + ha1
  have quad : (a - e.1 g) * (a - f.1 g) = 0 := by linear_combination (-a) * h1 + EF - ha1
  obtain ⟨-, ne⟩ := frob_unit e e1 ue hg
  obtain ⟨-, nf⟩ := frob_unit f f1 uf hg
  have key : (‖a‖ = 1) ∧ ∀ d : ℤ, e.1 g ^ d + f.1 g ^ d = a ^ d + a⁻¹ ^ d := by
    rcases mul_eq_zero.1 quad with q | q
    · have ea : e.1 g = a := by linear_combination -q
      have fa : f.1 g = a⁻¹ := by rw [← ea]; exact eq_inv_of_mul_eq_one_right EF
      exact ⟨ea ▸ ne, fun d => by rw [ea, fa]⟩
    · have fa : f.1 g = a := by linear_combination -q
      have ea : e.1 g = a⁻¹ := by rw [← fa]; exact eq_inv_of_mul_eq_one_left EF
      exact ⟨fa ▸ nf, fun d => by rw [ea, fa, add_comm]⟩
  have na : ∀ α ∈ ({a, a⁻¹} : Multiset ℂ), ‖α‖ = 1 := by
    intro α hα
    rcases Multiset.mem_cons.1 hα with rfl | hα
    · exact key.1
    · rw [Multiset.mem_singleton.1 hα, norm_inv, key.1, inv_one]
  have r := ModularityOverCMFields.SphericalOfUnramifiedCharacter₂.sph_of_unit S x {cf π two_pos} {a, a⁻¹} na fun w hw => by
    rw [weilCharacter_eq_parameter_character, cw w hw, key.2]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton, inv_zpow', neg_neg]
    ring
  exact ⟨key.1, sph, (TotallyRealModularity.FrobeniusRootsBaseChange.satI_singleton_cf₂ π two_pos x.v).symm.trans r.2⟩

end ModularityOverCMFields.TraceInvarianceTemperedness
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.Z
open WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc ModularityOverCMFields.TraceInvarianceTemperedness
open PolarisedDeformation (pt)

theorem inertiaTrivialSphericalOrSteinberg_of (S : SupercuspidalCorrespondenceExists) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (hU : PsU) : InertiaTrivialSphericalOrSteinberg := by
  intro K _ _ π hW P hP hI
  have cc := hW.2.2
  have tr_eq : tr π P hP = chP (pt K P hP) (Cusp.par (pt K P hP) π) := weilCharacter_eq_parameter_character (pt K P hP) π
  have d := (LocalCoefficients.Det.parOps S 2 (pt K P hP) π).2.2.2.2.1
  have t0 := @temp S C (pt K P hP) ‹IsCMField K› π hW.1
  have h2 : ∀ τ ∈ LocalInertiaGroup (pt K P hP).k (pt K P hP).P, chP (pt K P hP) (Cusp.par (pt K P hP) π) τ = 2 :=
    fun τ hτ => by rw [← tr_eq]; exact hI τ hτ
  rcases shape2 d t0 h2 with ⟨b, hb, -, hb'⟩ | ⟨hUn, e, f, e1, f1, he⟩
  · refine ⟨⟨hP, iwahori_fixed_of_steinberg_or_spherical (x := pt K P hP) S π (.inl (isSt_of S π b hb hb'))⟩, fun g a hg hE => ?_⟩
    have E1 := hE.2 1
    rw [zpow_one, zpow_one, zpow_one, tr_eq] at E1
    obtain ⟨c, U, h | h⟩ := st_case S π cc b hb hb' hg hE.1 E1
    · have U' : UEig π P hP c := U
      exact ⟨.inr (by convert U' using 1; exact h.1.symm), .inr (.inl h.2)⟩
    · have U' : UEig π P hP c := U
      exact ⟨.inl (by convert U' using 1; exact h.1.symm), .inr (.inr h.2)⟩
  · have sph := (LocalCoefficients.Det.parOps S 2 (pt K P hP) π).2.2.2.2.2.1.2 hUn
    refine ⟨⟨hP, iwahori_fixed_of_steinberg_or_spherical (x := pt K P hP) S π (.inr sph)⟩, fun g a hg hE => ?_⟩
    obtain ⟨an, -, sat⟩ := ps_case S π e f e1 f1 hUn he hg hE.1 fun n => by rw [← tr_eq]; exact hE.2 n
    exact ⟨hU K π P hP a cc ⟨hP, sph⟩ sat, .inl ⟨an, ⟨hP, sph⟩, sat⟩⟩

end ModularityOverCMFields.Z

end
end
