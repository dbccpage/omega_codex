import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.TraceZeroSurjectivity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.FreeGeneratorsBelowMarks
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.DerivationCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.InnerDerivations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.DerivationBound

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open Matrix
theorem nodalCurveReduction_holds₈ : ScalarCommutantFamilyDerivation := by
  intro p _ X σ n _ _ _ _ ρ f M ρ' D ⟨f', z, _⟩ sc d h
  let κ : PS p (σ ⊕ X.I × n × n) →+* PS p σ := (MvPowerSeries.killCompl .inl).toRingHom
  have co (x I) : κ x I = x (I.mapDomain .inl) := congrArg x (Finsupp.embDomain_eq_mapDomain _ _)
  have zr (q) : (ρ' q).map κ = ρ q := Matrix.ext fun k l => funext fun I => (co _ I).trans (z q k l I).symm
  have ks : Function.Surjective κ := fun x => ⟨_, MvPowerSeries.killCompl_rename_app x⟩
  let K := FractionRing (PS p σ)
  have ij := IsFractionRing.injective (PS p σ) K
  have cl {ι : Type} [Finite ι] (ξ : ι → Matrix n n K) : ∃ u : K, u ≠ 0 ∧ ∃ η : ι → Matrix n n (PS p σ), (fun i => (η i).map (algebraMap _ K)) = u • ξ := by
    obtain ⟨u, hu⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (PS p σ)) fun j : ι × n × n => ξ j.1 j.2.1 j.2.2
    choose η e using hu
    exact ⟨_, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors u.2, fun i => of fun k l => η (i, k, l), funext fun i => Matrix.ext fun k l => (e (i, k, l)).trans (Algebra.smul_def _ _)⟩
  have iv {R : Type} [Monoid R] (Φ : X.Q →* R) (q) : Φ q * Φ q⁻¹ = 1 ∧ Φ q⁻¹ * Φ q = 1 := by simp [← map_mul]
  obtain ⟨u, v, k1, k2⟩ := cocycle_first_loop_eq_zero_iff_sum_key M.a (M.x 0) (fun c => M.x c.succ) (fun c => M.ζ c.succ) M.freeGeneratorBelowMark (commutator_prod_mul_freeGeneratorBelowMark_eq_one M) (zeta_succ_mul_mark_eq M)
  set w := Sum.elim M.a fun c : Fin M.N.n => M.ζ c.succ
  have l0 : conjDifferenceSum ρ u v (fun i => D (w i) * ρ (w i)⁻¹) = 0 := (k2 _ (conjAddAction ρ) (fun q => D q * ρ q⁻¹) (derivation_mul_inv_cocycle ρ d.2) fun c => by rw [h, zero_mul]).1 (by rw [h, zero_mul])
  let φ := (algebraMap _ K).comp κ
  let ρ₀ : X.Q →* Matrix n n K := (algebraMap _ K).mapMatrix.toMonoidHom.comp ρ
  have mp (q) : (ρ' q).map φ = ρ₀ q := show _ = (ρ q).map (algebraMap _ K) by rw [← zr]; rfl
  obtain ⟨r, r0, η, e1, e2⟩ := B.id_lift (Classical.arbitrary n) φ _ _ (isLinearMap_conjDifferenceSum ρ' u v) (isLinearMap_conjDifferenceSum ρ₀ u v) (trace_conjDifferenceSum ρ' u v) (conjDifferenceSum_map ρ' u v φ ρ₀ mp)
    (exists_conjDifferenceSum_eq_of_trace_eq_zero u v ρ₀ fun Z hz => by
      obtain ⟨r, r0, η, e⟩ := cl fun _ : Unit => Z
      have e : (η ()).map (algebraMap _ K) = r • Z := congrFun e ()
      have a : duD ρ fun q => η () * ρ q - ρ q * η () := (kf_in f (η ())).1.2
      have k := k1 (derivationKernel a) fun i => sub_eq_zero.2 (Matrix.map_injective ij (by
        simp only [Matrix.map_mul, e, smul_mul_assoc, mul_smul_comm]
        exact congrArg _ (hz i)))
      obtain ⟨s, c⟩ := sc (η ()) fun q => sub_eq_zero.1 (mem_closed_subgroup_of_generators M.B.pro M.B.fr ((derivationKernel a).comap M.f)
        (IsClosed.preimage M.con.2.1 (ProPGrothendieck.SurfaceGroupOuterActions.A.r1_cl (kf_in f (η ())).1.1 fun _ _ _ => continuous_const)) (fun i => by
          obtain ⟨j, rfl⟩ := M.N.e.surjective i
          rw [Subgroup.mem_comap, frame_map_generator_eq]
          rcases j with j | j
          exacts [k (.inl j), k (.inr j)]) q)
      refine ⟨r⁻¹ * algebraMap _ K s, ?_⟩
      rw [← inv_smul_smul₀ r0 Z, ← e, c, scalar_apply, scalar_apply, diagonal_map (map_zero _), ← diagonal_smul]; rfl)
    (fun ξ => let ⟨u, u0, η, e⟩ := cl ξ; ⟨u, u0, fun i => (η i).map (Function.surjInv ks), e ▸ funext fun i => Matrix.ext fun k l => congrArg (algebraMap _ K) (Function.surjInv_eq ks _)⟩)
    (fun i => (D (w i) * ρ (w i)⁻¹).map (algebraMap _ K)) ((conjDifferenceSum_map ρ u v _ ρ₀ (fun _ => rfl) _).trans (by rw [l0]; exact map_zero (algebraMap _ K).mapMatrix))
  obtain ⟨s, t, t0, rfl⟩ := IsFractionRing.div_surjective (A := PS p σ) r
  obtain ⟨t, rfl⟩ := ks t
  have e3 (c) : (t • η c).map κ = s • (D (w c) * ρ (w c)⁻¹) := Matrix.ext fun k l => ij (by
    have : φ (η c k l) = algebraMap _ K s / algebraMap _ K (κ t) * algebraMap _ K ((D (w c) * ρ (w c)⁻¹) k l) := congrFun (congrFun (congrFun e2 c) k) l
    show φ (t * η c k l) = algebraMap _ K (s * _)
    rw [map_mul, map_mul, this, ← mul_assoc]
    exact congrArg (· * _) (mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors t0)))
  obtain ⟨E, g, v1, v2⟩ := exists_derivation_killing_later_loops M f' (fun j => t • η (.inl j) * ρ' (w (.inl j))) fun c => t • η (.inr c) * ρ' (w (.inr c))
  have v3 : ∀ i, E (w i) = t • η i * ρ' (w i) := Sum.forall.2 ⟨v1, fun c => (v2 c).1⟩
  refine ⟨s, E, fun a => r0 (by rw [a, map_zero, zero_div]), g, Fin.forall_fin_succ.2 ⟨?_, fun c => (v2 c).2⟩, fun q k l I => ?_⟩
  · refine ((Group.isUnit _).map ρ').mul_left_eq_zero.1 ((k2 _ (conjAddAction ρ') (fun q => E q * ρ' q⁻¹) (derivation_mul_inv_cocycle ρ' g.2) fun c => by rw [(v2 c).2, zero_mul]).2 ?_)
    simp only [v3, mul_assoc, (iv ρ' _).1, mul_one]
    exact ((isLinearMap_conjDifferenceSum ρ' u v).2 t η).trans (by rw [e1, smul_zero])
  have d1 : IsFamilyDerivation ρ (s • D) := ⟨(evM X σ n (continuousFunctionSubmodule X)).smul_mem s d.1, fun x y => by simp [d.2]⟩
  have d2 : IsFamilyDerivation ρ fun q => (E q).map κ := ⟨fun k l I => g.1 k l _, fun x y => by beta_reduce; rw [g.2, Matrix.map_add _ (map_add κ), Matrix.map_mul, Matrix.map_mul, zr, zr]⟩
  have e4 (i) : (s • D) (w i) = (E (w i)).map κ := by rw [v3, Matrix.map_mul, e3, zr, smul_mul_assoc, mul_assoc, (iv ρ _).2, mul_one]; rfl
  have dy {T} (a : IsFamilyDerivation ρ T) (c : Fin M.N.n) (b : T (M.x c.succ) = 0) : T (M.freeGeneratorBelowMark c) * ρ (w (.inr c)) = T (w (.inr c)) * ρ (M.x c.succ) - ρ (M.freeGeneratorBelowMark c) * T (w (.inr c)) := by
    have := congrArg T (zeta_succ_mul_mark_eq M c)
    rw [a.2, a.2, b, mul_zero, add_zero] at this
    exact eq_sub_of_add_eq this.symm
  rw [De_ext_of_eq_on_free_generators M f d1 d2 (fun j => e4 (.inl j)) (fun c => ((Group.isUnit (w (.inr c))).map ρ).mul_left_inj.1 (by
    rw [dy d1 c (by simp [h]), dy d2 c (by simp [(v2 c).2]), e4])) fun c => e4 (.inr c)]
  exact co _ I
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
