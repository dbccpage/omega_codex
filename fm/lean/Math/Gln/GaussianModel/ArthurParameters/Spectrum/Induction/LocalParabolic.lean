import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.InducedSpectrum
import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.Parabolic
import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.PlaneWave

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace ArthurParameters
open NumberField IsDedekindDomain MeasureTheory Matrix Chevalley Cartan
open scoped AdeleRing ENNReal
variable {ι ι' n E : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] [Field E] [NumberField E]
  {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n) (σ : C'.Embedding C) (v : HeightOneSpectrum (𝓞 E)) {g : ι → ℂˣ} {z : ι → ℤ}

local notation "K" => HeightOneSpectrum.adicCompletion E v

namespace Spectrum.Induce

theorem card_residues : Nat.card (_ ⧸ Ideal.span {(disc v).t}) = v.asIdeal.absNorm := by
  have mem (c : v.adicCompletionIntegers E) : c ∈ Ideal.span {(disc v).t} ↔ ‖c.1‖ < 1 := by
    rw [Ideal.mem_span_singleton, ← not_iff_not, ← (disc v).isUnit_iff, HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one,
      Valued.toNormedField.norm_lt_one_iff]
    exact (LE.le.not_lt_iff_eq c.2).symm
  let f := (disc v).res.comp (algebraMap (𝓞 E) _)
  have onto : Function.Surjective f := Ideal.Quotient.mk_surjective.forall.2 fun y =>
    (GaussianFoundations.Ideles.exists_int_near v (GaussianFoundations.Ideles.mem_integers.1 y.2) one_pos).imp fun a lt => (Ideal.Quotient.eq.2 ((mem _).2 lt)).symm
  have ker : RingHom.ker f = v.asIdeal := Ideal.ext fun a => Ideal.Quotient.eq_zero_iff_mem.trans ((mem _).trans (GaussianFoundations.Ideles.norm_int_lt_iff v a))
  exact ker ▸ (Nat.card_congr (f.quotientKerEquivOfSurjective onto).toEquiv).symm

theorem isWave : IsIwasawaMultiplicative (G.integral v) (horo K G σ) (G.transl v) (G.busemann v) (G.planeWave v g) where
  add := G.transl_add v
  right := G.planeWave_mul_integral v g
  normal μ ρ m := by
    obtain ⟨u, p, e⟩ := exists_radical ⟨ρ, m⟩
    generalize toLevi K G σ _ = h at e
    obtain ⟨z, t⟩ : ∃ z, (G.transl v μ).1 = G.torus z := ⟨_, G.cochar_eq ..⟩
    have a := G.conj_mem_U _ (G.torus_mem_P _ z) (U_face_le G σ p)
    have b := points_le _ (H := ((G.levi σ).points K).comap (MulAut.conj (G.torus z)).toMonoidHom) (fun j c => by
      simp only [levi_x, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, torus_mul_x, mul_inv_cancel_right]
      rw [← (levi_x G σ _ _).1, ← (levi_x G σ _ _).2]
      simp only [x_mem, and_self]) h.2
    convert mul_mem (mem_horo_of_U (u := ⟨_, G.U_le_points _ a⟩) a) (ofLevi G σ ⟨_, b⟩).2 using 1
    exact Subtype.ext (by simp [t, show ρ.1 = _ from e, ofLevi, mul_assoc])
  decomp x := let ⟨u, p, k, q, e⟩ := G.busemann_spec v x
    ⟨u, mem_horo_of_U p, k, q, e.symm, fun y => ⟨by simpa using busemann_mul _ p (one_mem _) y, G.planeWave_mul v g _ p y⟩⟩

theorem ofLevi_mem {k} (m : k ∈ (G.levi σ).integral v) : (ofLevi G σ k).1 ∈ G.integral v :=
  (G.mem_integral_iff v).2 (((G.levi σ).mem_integral_iff v).1 m)

theorem toLevi_mem {ρ} (m : Subtype.val ρ ∈ G.integral v) : toLevi K G σ ρ ∈ (G.levi σ).integral v := (mem_integral_iff _ v).2 fun a b => by
  rw [coe_toLevi, block_apply]
  split_ifs
  exacts [(G.mem_integral_iff v).1 m a b, zero_mem _]

theorem planeWave_levi (h) : G.planeWave v g (ofLevi G σ h) = (G.levi σ).planeWave v (g ∘ σ) h := by
  obtain ⟨u, p, k, q, e⟩ := (G.levi σ).busemann_spec v h
  rw [G.isPlaneWave v g _ u (Function.extend σ ((G.levi σ).busemann v h) 0) _ _ (ofLevi_mem G σ v q) (G.isUnipotent_iff.2 (levi_U G σ p)) (valued_disc v)
    (by rw [← levi_cochar]; exact congr($e.1))]
  exact (Fintype.prod_of_injective σ σ.injective _ _ (fun i h => by simp [Function.extend_apply' _ _ _ h]) (by simp [σ.injective.extend_apply])).symm

theorem exists_central (μ : ι → ℤ) : ∃ (κ z : ι → ℤ) (N : ℕ), N ≠ 0 ∧ (C.IsDominant κ ∧ ∀ j, C.A (σ j) ⬝ᵥ κ = 0) ∧ (C.IsDominant z ∧ ∀ j, C.A (σ j) ⬝ᵥ z = 0) ∧
    cell (G.integral v) (horo K G σ) (G.transl v (κ + N • μ)) = cell _ _ (G.transl v z) := by
  obtain ⟨N, det⟩ := Int.eq_ofNat_of_zero_le C'.finite.det_pos.le
  let ν := C'.A.adjugate *ᵥ fun j => C.A (σ j) ⬝ᵥ μ
  obtain ⟨y, zero, e⟩ : ∃ y, (∀ j, C.A (σ j) ⬝ᵥ y = 0) ∧ N • μ = Function.extend σ ν 0 + y := ⟨N • μ - Function.extend σ ν 0, fun j => by
    rw [dotProduct_sub, dotProduct_smul, ← dot_extend, show C.A (σ j) ∘ σ = C'.A j from funext (σ.map_A j), dot_adjugate, det]; simp, by abel⟩
  obtain ⟨M, big⟩ := exists_pos_add σ y
  have dot (i) : C.A i ⬝ᵥ (M : ℤ) • face σ = M * (C.A i ⬝ᵥ face σ) := dotProduct_smul ..
  generalize (M : ℤ) • face σ = κ at dot
  refine ⟨κ, y + κ, N, by simpa [det] using C'.finite.det_pos.ne', ⟨fun i => dot i ▸ mul_nonneg (by simp) (face_dominant σ i), by simp [dot]⟩,
    ⟨fun i => (big i).elim (fun ⟨j, e⟩ => by simp [← e, dot, zero]) fun p => by simpa [dot] using p.le, by simp [dot, zero]⟩, ?_⟩
  rw [add_comm κ, e, add_assoc, transl_add, show G.transl v (Function.extend σ ν 0) = ofLevi G σ ((G.levi σ).transl v ν) from
    Subtype.ext (levi_cochar ..).symm, cls_left (Subtype.prop _)]

variable (dom : C.IsDominant z) (zero : ∀ j, C.A (σ j) ⬝ᵥ z = 0)
include zero

theorem exists_mul_transl (ρ) : ∃ u : G.points K, u.1 ∈ G.U K C.reg ∧ Subtype.val ρ = u * ofLevi G σ (toLevi K G σ ρ) ∧
    ρ * G.transl v z = u * G.transl v z * ofLevi G σ (toLevi K G σ ρ) := by
  obtain ⟨u, p, e⟩ := exists_radical ρ
  exact ⟨⟨u, G.U_le_points _ p⟩, U_face_le G σ p, Subtype.ext e,
    Subtype.ext ((congrArg (· * _) e).trans ((levi_commute zero (toLevi K G σ ρ).2 _).symm.right_comm u))⟩

include dom

theorem mem_of_conj (ρ) (m : ρ ∈ horo K G σ) (h : (G.transl v z)⁻¹ * ρ * G.transl v z ∈ G.integral v) : ρ ∈ G.integral v := by
  obtain ⟨u, p, e : ρ.1 = _⟩ := exists_radical ⟨ρ, m⟩
  have above : G.Above z 0 ρ.1.1 := e ▸ ((G.mem_P_iff z).1 (G.U_le _ (fun α (q : α.Pos) => G.x_mem_P α z (dom.nonneg q.mem_cone)) (U_face_le G σ p))).2.mul
    (k := 0) fun a b lt => levi_apply zero (Subtype.prop _) a b lt.ne
  rw [mem_integral_hyper] at h ⊢
  obtain ⟨s, fits⟩ := (G.mem_group (by simpa [Disc.gauge] using (disc v).one_mem)).1 ((G.conj_cochar_mem z (disc v) (g := ρ.1)).1 h)
  refine (G.mem_group (disc v).one_mem).2 ⟨s, fun a b => ?_⟩
  obtain lt | le := lt_or_ge ((G.wt a - G.wt b) ⬝ᵥ z) 0
  exacts [above a b lt ▸ zero_mem _, (disc v).pow_anti le (fits a b)]

theorem card_horo : ((fun k => (↑(k * G.transl v z) : _ ⧸ G.integral v)) '' (horo K G σ ⊓ G.integral v : Subgroup _)).ncard =
    v.asIdeal.absNorm ^ (2 * ∑ i, z i).toNat := by
  have := Nat.finite_of_card_ne_zero ((card_residues v).trans_ne (absNorm_ne_zero v))
  have rel (x y : G.points K) : QuotientGroup.leftRel (G.integral v) x y ↔ QuotientGroup.leftRel (G.hyper (disc v)) x.1 y.1 := by
    simp [QuotientGroup.leftRel_apply, mem_integral_hyper]
  rw [← card_residues, ← G.card_orbit z (disc v) dom, ← Set.ncard_image_of_injective (f := Quotient.map' Subtype.val fun x y => (rel x y).1) _
    (Quotient.ind₂ fun x y e => Quotient.sound ((rel x y).2 (Quotient.exact e))), Set.image_image]
  refine congrArg _ (subset_antisymm (Set.forall_mem_image.2 fun ρ m => ?_) (Set.forall_mem_image.2 fun u m =>
    ⟨⟨u, G.U_le_points _ m.1⟩, ⟨mem_horo_of_U m.1, (G.mem_integral_hyper v).2 m.2⟩, rfl⟩))
  obtain ⟨u, p, e : ρ = _, f⟩ := exists_mul_transl G σ v zero ⟨ρ, m.1⟩
  have k := ofLevi_mem G σ v (toLevi_mem G σ v (ρ := ⟨ρ, m.1⟩) m.2)
  exact ⟨u, ⟨p, (G.mem_integral_hyper v).1 ((mul_mem_cancel_right k).1 (e ▸ m.2))⟩,
    ((congrArg (QuotientGroup.mk ·.1) f).trans (QuotientGroup.mk_mul_of_mem _ ((G.mem_integral_hyper v).1 k))).symm⟩

theorem norm_planeWave (c : ι' → ℝ) (e : ∀ i, Real.log ‖(g i : ℂ)‖ = ∑ j, c j * C.A (σ j) i) :
    ‖G.planeWave v g (G.transl v z)‖ₑ ^ 2 * (v.asIdeal.absNorm ^ (2 * ∑ i, z i).toNat : ℕ) = 1 := by
  obtain ⟨N, sum⟩ : ∃ N : ℕ, 2 * ∑ i, z i = N := Int.eq_ofNat_of_zero_le <| by
    rw [Finset.mul_sum]
    change 0 ≤ (2 : ι → ℤ) ⬝ᵥ z
    rw [← C.sum_pos_roots, sum_dotProduct]
    exact Finset.sum_nonneg fun α m => dom.nonneg (Finset.mem_filter.1 m).2.mem_cone
  have flat : ∑ i, z i * Real.log ‖(g i : ℂ)‖ = 0 := by
    simp only [e, mul_comm (z _ : ℝ), Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm.trans (Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum]; exact mul_eq_zero_of_right _ (mod_cast zero j))
  have q := absNorm_ne_zero v
  have ne := G.planeWave_ne_zero v g (G.transl v z)
  suffices ‖G.planeWave v g (G.transl v z)‖ ^ 2 * v.asIdeal.absNorm ^ N = 1 by simpa [sum, ENNReal.ofReal_mul] using congrArg ENNReal.ofReal this
  refine Real.eq_one_of_pos_of_log_eq_zero (by positivity) ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, planeWave, norm_prod,
    Real.log_prod fun i _ => by simp [zpow_ne_zero, q], ← Int.cast_natCast N, ← sum]
  simp [Real.log_div, q, mul_sub, flat, ← Finset.sum_mul, mul_assoc]

end Spectrum.Induce
end ArthurParameters
