import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.ReductionAtLargePrimes
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.CohomologyRepresentation

open NumberField Filter GaussianFoundations GaussianFoundations.Integers GaussianVarieties GaussianVarieties.Statement GaussianVarieties.Weil Matrix Setting Ground

noncomputable section
namespace GeneralLinearForms.Link.VarietiesAutomorphy

theorem exists_matrices [Ground] {P : Factor} {j : ℕ} {V : Submodule ℂ (Coh P)} (le : V ≤ dg P j) (H : Subgroup Z) (h : ∀ z ∈ H, ∀ y ∈ V, ac P z y ∈ V) :
    ∃ (m : ℕ) (ρ : H →ₜ* unitaryGroup (Fin m) ℂ), ∀ z, (ρ z).val.charpoly.roots = (rootsOn z.1 V).map (· / Complex.exp (z.1.1.toAdd * (j / 2))) := by
  obtain ⟨W, _, _, U, i, c1, c2, c3⟩ := EquivariantWeilCohomology.exists_unitary acts.theorem1 P j
  have := i.symm.finiteDimensional
  let f : W →ₗ[ℂ] Coh P := (dg P j).subtype ∘ₗ i.toLinearMap
  have c4 (z v) : ac P z (f v) = Complex.exp (z.1.toAdd * (j / 2)) • f (U z v) := congrArg Subtype.val (c3 z v)
  have k (z : H) (v) (m : v ∈ V.comap f) : U z v ∈ V.comap f := (V.smul_mem_iff (Complex.exp_ne_zero _)).1 (c4 z v ▸ h z z.2 _ m)
  let U' : Representation ℂ H (V.comap f) := ⟨⟨fun z => (U z).restrict (k z), by ext; simp⟩, fun _ _ => by ext; simp⟩
  obtain ⟨m, ρ, hρ⟩ := Link.V.matrices U' (fun v => ((c1 v).comp continuous_subtype_val).subtype_mk _) fun z v => c2 z v
  let e : V.comap f ≃ₗ[ℂ] V := .ofBijective (f.restrict fun _ => id) ⟨fun a b q => Subtype.ext (i.injective (Subtype.ext (Subtype.ext_iff.1 q :))),
    fun y => have q : f (i.symm ⟨y.1, le y.2⟩) = y := congrArg Subtype.val (i.apply_symm_apply ⟨y.1, le y.2⟩); ⟨⟨i.symm ⟨y.1, le y.2⟩, (congrArg (· ∈ V) q).mpr y.2⟩, Subtype.ext q⟩⟩
  refine ⟨m, ρ, fun z => ?_⟩
  rw [hρ, rootsOn, dite_eq_left (h z z.2)]
  exact Link.V.roots_smul e (Complex.exp_ne_zero _) fun v => Subtype.ext (c4 z v)

theorem s_rep : St_rep := by
  rintro ⟨_, Z, N, e, hE, fx, cf⟩ count comp
  refine ⟨_, _, inferInstance, Θ, hE, fun K _ _ d c S hS => ?_⟩
  let i : K →+* Qbar := (IsAlgClosed.lift (R := ℚ) (S := K) (M := Qbar)).toRingHom
  obtain ⟨P, V, hV, ev⟩ := comp K i d c S hS
  let ψ (u : Z) : Setting.Z := (.ofAdd (Z.pos u), (e u)⁻¹)
  have ψm (u v) : ψ (u * v) = ψ v * ψ u := Prod.ext (by simp [ψ, Z.pos_mul, mul_comm]) (by simp [ψ])
  have ψp (u) (n : ℕ) : ψ (u ^ n) = ψ u ^ n := Prod.ext (by simp [ψ, Z.pos_pow, ← ofAdd_nsmul]) (by simp [ψ])
  have ψc : Continuous ψ := (continuous_ofAdd.comp Z.continuous_pos).prodMk e.continuous.inv
  have key : ∀ᶠ x in likely Θ.primes, ∀ w, Over i x w → ∃ u ∈ N.act.periods x.2, Z.pos u = Real.log (Ideles.pnorm w) ∧ mv (ψ u) i = i ∧ CountsAt K d S w fun j => rootsOn (ψ u) (V j) := by
    filter_upwards [likely_of ev, (LanglandsGroupTheory.Main.frobenius N).likely] with x h ⟨⟨θ, m, l⟩, _⟩ w o
    have pw (n : ℕ) : θ ^ n ∈ N.act.periods x.2 := fun ι _ B b => by
      induction n with
      | zero => rw [pow_zero, N.act.one_apply b]
      | succ n ih => rw [pow_succ, N.act.mul_apply _ _ b, m _ _ (N.act.mem _ b), ih]
    refine ⟨θ ^ LanglandsGroupTheory.primeDegree w, pw _, by rw [Z.pos_pow, l, LanglandsGroupTheory.pnorm_eq_pow o.mem]; simp, ?_⟩
    rw [ψp]
    exact h (ψ θ) ((congrArg Real.exp l).trans (Real.exp_log (by exact_mod_cast x.1.2.pos))) (fx _ θ m) w o
  have : (cofinite : Filter (Ideles.Place K)).NeBot := neBot_of_le (f := Automorphic.degOne K) inf_le_left
  refine ⟨Filter.Eventually.choice ((exists_over i key).mono fun w ⟨x, o, h⟩ => let ⟨_, _, _, _, k⟩ := h w o; ⟨_, k⟩), fun α hα j l => ?_⟩
  let H : Subgroup Setting.Z := ⟨⟨⟨{z | ∀ a, gal z (i a) = i a}, fun a b x => by rw [map_mul]; exact (congrArg _ (b x)).trans (a x)⟩, fun x => by rw [map_one]; rfl⟩,
    fun {z} a x => by rw [map_inv]; exact (gal z).symm_apply_eq.2 (a x).symm⟩
  have op : IsOpen (H : Set Setting.Z) := by
    convert isOpen_iInter_of_finite fun k => (isLocallyConstant_gal (i (integralBasis K k))).isOpen_fiber (i (integralBasis K k))
    refine Set.ext fun z => Iff.trans ⟨fun h k => h _, fun h => ?_⟩ Set.mem_iInter.symm
    exact LinearMap.congr_fun (f := (mv z i).toRatAlgHom.toLinearMap) (g := i.toRatAlgHom.toLinearMap) ((integralBasis K).ext h)
  obtain ⟨m, ρ, hρ⟩ := exists_matrices (hV j).1 H fun z h => (hV j).2 z (RingHom.ext h)
  have ψ1 : ψ 1 = 1 := by simpa using ψp 1 0
  let T : Subgroup Z := ⟨⟨⟨ψ ⁻¹' H, fun a b => by rw [Set.mem_preimage, ψm]; exact mul_mem b a⟩, by rw [Set.mem_preimage, ψ1]; exact one_mem H⟩,
    fun {u} a => by rw [Set.mem_preimage, eq_inv_of_mul_eq_one_left (show ψ u⁻¹ * ψ u = 1 by rw [← ψm, mul_inv_cancel, ψ1])]; exact inv_mem a⟩
  let π : T →ₜ* unitaryGroup (Fin m) ℂ := ⟨MonoidHom.mk' (fun u => ⟨(ρ ⟨ψ u, u.2⟩).valᵀ, transpose_mem_unitaryGroup_iff.2 (ρ _).2⟩) fun u v => Subtype.ext (by
      rw [show (⟨ψ (u * v).1, (u * v).2⟩ : H) = ⟨ψ v, v.2⟩ * ⟨ψ u, u.2⟩ from Subtype.ext (ψm u v)]; simp [-MulMemClass.mk_mul_mk]),
    .subtype_mk (continuous_subtype_val.comp (ρ.continuous.comp ((ψc.comp continuous_subtype_val).subtype_mk _))).matrix_transpose _⟩
  refine (cf K i).represents (N := N) (S := T) (op.preimage ψc) π ?_
  filter_upwards [key, tendsto_fst_likely.eventually (Maass.Legs.eventually_primesAbove.2 hα)] with x h a w o
  obtain ⟨u, per, pos, fix, k⟩ := h w o
  refine ⟨⟨u, RingHom.congr_fun fix⟩, per, pos, ?_⟩
  change (ρ _).valᵀ.charpoly.roots = _
  rw [charpoly_transpose, hρ, (count K _ S).2 d w _ _ (a w o.mem) k j l]
  congr 2 with y
  congr 1
  change Complex.exp (Z.pos u * _) = _
  rw [pos, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.rpow_def_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot))]
  push_cast
  congr 1
  rw [Ideles.pnorm]
  ring

end GeneralLinearForms.Link.VarietiesAutomorphy
