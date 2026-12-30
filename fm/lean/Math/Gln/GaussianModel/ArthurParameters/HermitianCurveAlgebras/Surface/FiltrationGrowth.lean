import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Surface.FrobeniusSplitting
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.IwahoriOrder.FilteredRing

namespace ArthurParameters.Spectator.Surface.Cover

open PowerSeries Lines Module
open scoped Polynomial

noncomputable section

variable {k : Type} [Field k] {L : Lines k} (Y : Cover L) {j m n : ℕ}

abbrev filt : Filt k Y.O := ⟨Y.F, fun _ => one_F, mul_F⟩

theorem a_F : Y.a ∈ Y.F 1 := const_F _
theorem b_F : Y.b ∈ Y.F 1 := const_F _
theorem w_F : Y.w ∈ Y.F 1 := const_F _

theorem b_pow : ∃ c : k, c ≠ 0 ∧ Y.a ∣ Y.b ^ (L.κ + 1) - c • Y.w := by
  have n : ∏ c ∈ L.Z, -c ≠ 0 := Finset.prod_ne_zero_iff.2 fun c h => neg_ne_zero.2 (ne_of_mem_of_not_mem h L.zero)
  refine ⟨_, inv_ne_zero n, (Ideal.Quotient.eq_zero_iff_dvd ..).1 ?_⟩
  rw [← Ideal.Quotient.mkₐ_eq_mk k, map_sub, map_smul, sub_eq_zero, eq_inv_smul_iff₀ n, w_eq, ← L.card]
  simp [Algebra.smul_def, Finset.prod_mul_pow_card]

theorem a_regular : Function.Injective (Y.a * ·) := fun f f' e => ext fun g => by
  have e := congr(Y.ev g $e)
  simp only [map_mul, ev_a] at e
  obtain ⟨u, hu, one⟩ := L.exists_b
  refine Prod.ext (mul_left_cancel₀ (a := L.a.1) ?_ congr(($e).1)) (funext fun z => mul_left_cancel₀ (a := L.a.2 z) ?_ congr(($e).2 z))
  · exact mul_ne_zero (hu ▸ mul_ne_zero X_ne_zero fun z => by simp [z] at one) ((map_ne_zero_iff _ C_injective).2 Polynomial.X_ne_zero)
  · exact mul_ne_zero ((map_ne_zero_iff _ C_injective).2 L.poly_ne) fun e => by simpa [t, PowerSeries.algebraMap_apply] using congr(coeff 1 $e)

theorem finrank_map_add {V V' : Type} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'] (W : Submodule k V) [Module.Finite k W]
    (f : V →ₗ[k] V') : finrank k (W.map f) + finrank k ↥(W ⊓ f.ker) = finrank k W := by
  rw [← LinearMap.range_domRestrict, ← (f.domRestrict W).finrank_range_add_finrank_ker, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  rfl

namespace Dual

variable {Y} (D : Y.Dual)

theorem F_le : Y.F j ≤ .span k {1, Y.a, Y.b, Y.w} ^ (j + D.c) * .span k (.range D.v) := fun f h => by
  obtain ⟨p, rfl⟩ := D.exists_eq (Q := 0) h (by simp)
  rw [pow_zero, one_mul]
  refine sum_mem fun i _ => Submodule.mul_mem_mul (const_induction (S := (_ ^ ·)) (Submodule.one_le.1 le_rfl) (fun j f h => ?_) _) (Submodule.subset_span ⟨i, rfl⟩)
  have {x} (m : x ∈ ({1, Y.a, Y.b, Y.w} : Set _)) := Submodule.mul_mem_mul h (Submodule.subset_span m)
  exact ⟨mul_one f ▸ this (by simp), this (by simp), this (by simp), this (by simp)⟩

include D

theorem finite (j : ℕ) : Module.Finite k (Y.F j) :=
  .of_fg ((((Submodule.fg_span (Set.toFinite _)).pow _).mul (Submodule.fg_span (Set.toFinite _))).of_le D.F_le)

theorem finiteType : Algebra.FiniteType k Y.O := by
  refine ⟨Subalgebra.fg_def.2 ⟨{1, Y.a, Y.b, Y.w} ∪ .range D.v, Set.toFinite _, eq_top_iff.2 fun f _ => ?_⟩⟩
  obtain ⟨j, h⟩ := Y.exists_F f
  obtain ⟨p, rfl⟩ := D.exists_eq (Q := 0) h (by simp)
  rw [pow_zero, one_mul]
  refine sum_mem fun i _ => mul_mem (const_induction (S := fun _ => (Algebra.adjoin k ({1, Y.a, Y.b, Y.w} ∪ .range D.v)).toSubmodule) (Subalgebra.one_mem _) (fun j f h => ⟨h, ?_, ?_, ?_⟩) _)
    (Algebra.subset_adjoin (by simp)) <;> exact Subalgebra.mul_mem _ h (Algebra.subset_adjoin (by simp))

theorem steady : ∃ c, Steady (Y.filt.modulo Y.a) Y.w c := by
  have := D.finite
  let G := Y.filt.modulo Y.a
  let W := Y.F (L.κ + 3 * D.c + 1)
  refine G.exists_steady (c := L.κ + D.c) (Y.filt.mem_modulo Y.w_F) W fun n f ⟨h, hf⟩ => ?_
  let T := W.map (LinearMap.mulLeft k (Y.w ^ n)) ⊔ G (L.κ + D.c + n)
  have A {f} (h : Y.a ∣ f) : f ∈ T := Submodule.mem_sup_right (h.imp fun _ e => by simp [e])
  have B (i β) : ∀ γ, γ + β ≤ L.κ + D.c + n + 1 + D.c → Y.w ^ γ * Y.b ^ β * D.v i ∈ T := by
    induction β using Nat.strong_induction_on with | _ β ih => ?_
    intro γ l
    have m (γ) := mul_F (mul_F (pow_F Y.w_F γ) (pow_F Y.b_F β)) (D.mem i).2
    obtain a | a := le_or_gt n γ
    · obtain ⟨γ, rfl⟩ := Nat.exists_eq_add_of_le a
      exact Submodule.mem_sup_left ⟨_, F_mono (m γ) (by omega), by rw [LinearMap.mulLeft_apply]; ring⟩
    obtain b | b := le_or_gt (L.κ + 1) β
    · obtain ⟨β, rfl⟩ := Nat.exists_eq_add_of_le b
      obtain ⟨c, -, d⟩ := Y.b_pow
      convert add_mem (A (d.mul_right (Y.w ^ γ * Y.b ^ β * D.v i))) (T.smul_mem c (ih β (by omega) (γ + 1) (by omega))) using 1
      simp only [Algebra.smul_def]; ring
    exact Submodule.mem_sup_right (Y.filt.mem_modulo (F_mono (m γ) (by omega)))
  obtain ⟨p, e⟩ := D.exists_eq (Q := 0) hf (by simp)
  have : f ∈ T := by
    rw [eq_add_of_sub_eq e, pow_zero, one_mul]
    refine add_mem (sum_mem fun i _ => ?_) (A (by simp))
    have := Y.const_induction (S := fun j => ⨅ (γ) (β) (_ : γ + β + j ≤ L.κ + D.c + n + 1 + D.c), T.comap (LinearMap.mulRight k (Y.w ^ γ * Y.b ^ β * D.v i)))
      (by simpa using fun γ β => B i β γ) ?_ (p i).2 <;> simp only [Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mulRight_apply] at *
    · simpa using this 0 0 (by omega)
    exact fun j f h => ⟨fun γ β _ => h γ β (by omega), fun _ _ _ => A ((dvd_mul_left ..).mul_right _),
      fun γ β _ => by convert h γ (β + 1) (by omega) using 1; ring, fun γ β _ => by convert h (γ + 1) β (by omega) using 1; ring⟩
  obtain ⟨_, ⟨v, hv, rfl⟩, g, hg, rfl⟩ := Submodule.mem_sup.1 this
  exact ⟨v, hv, by rwa [LinearMap.mulLeft_apply, add_sub_cancel_left]⟩

theorem exists_jets (m : ℕ) (x : Y.G → k⟦X⟧) : ∃ f ∈ Y.F (D.c + m), ∀ g, X ^ m ∣ x g - Y.cur g f := by
  induction m generalizing x with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨f, hf, e⟩ : ∃ f ∈ Y.F D.c, ∀ g, X ∣ x g - Y.cur g f := by
      refine ⟨∑ g, ∑ i, (constantCoeff (x g) * constantCoeff (Y.cur g (D.u i))) • D.v i,
        sum_mem fun _ _ => sum_mem fun i _ => Submodule.smul_mem _ _ (D.mem i).2, fun h => X_dvd_iff.2 ?_⟩
      let c : L.LineSeriesProduct →ₐ[k] k⟦X⟧ := (mapAlgHom (Polynomial.aeval 0)).comp (AlgHom.fst ..)
      have e (g f) : c (Y.ev g f) = Y.cur g f := rfl
      have s (g) := congr(constantCoeff (c $(D.sum g h)))
      simp only [map_sum, map_mul, e, apply_ite c, apply_ite constantCoeff, map_one, map_zero] at s
      simp [mul_assoc, ← Finset.mul_sum, s]
    obtain ⟨u, hu⟩ : X ∣ (L.poly : k⟦X⟧) := X_dvd_iff.2 L.coeff_zero
    have unit : IsUnit u := isUnit_iff_constantCoeff.2 (by have := congr(coeff 1 $hu); simp [L.coeff_one] at this; simp [← this])
    choose y hy using fun g => unit.mul_right_dvd.2 (e g)
    obtain ⟨f', hf', d⟩ := ih y
    refine ⟨f + Y.b * f', add_mem (F_mono hf (by omega)) (Y.filt.mul' Y.b_F hf'), fun g => ?_⟩
    rw [map_add, ← sub_sub, hy, map_mul, curveRestriction_b_eq_poly, hu, ← mul_sub, pow_succ']
    exact mul_dvd_mul (by simp) (d g)

theorem finrank_succ (l : D.c + m ≤ n) : finrank k (Y.F n) + Fintype.card Y.G * m ≤ finrank k (Y.F (n + 1)) := by
  have := D.finite
  let J : Y.O →ₗ[k] (Y.G × Fin m → k) := .pi fun i => coeff i.2 ∘ₗ (Y.cur i.1).toLinearMap
  have top : (Y.F (n + 1)).map J = ⊤ := eq_top_iff.2 fun x _ => by
    obtain ⟨f, h, d⟩ := D.exists_jets m fun g => PowerSeries.mk fun i => if h : i < m then x (g, ⟨i, h⟩) else 0
    exact ⟨f, F_mono h (by omega), funext fun i => .symm (by simpa [sub_eq_zero, J] using X_pow_dvd_iff.1 (d i.1) _ i.2.2)⟩
  rw [← finrank_map_add (Y.F (n + 1)) J, top, add_comm, (Submodule.equivMapOfInjective (LinearMap.mulLeft k Y.a) Y.a_regular _).finrank_eq]
  refine add_le_add (by simp) (Submodule.finrank_mono ?_)
  rintro _ ⟨f, h, rfl⟩
  exact ⟨Y.filt.mul' Y.a_F h, funext (by simp [J])⟩

theorem le_finrank (l : D.c + m ≤ n) (Q : ℕ) :
    Fintype.card Y.G * m * Q ≤ finrank k (Y.filt.map (Ideal.Quotient.mkₐ k (.span {Y.a ^ Q})) (n + Q)) := by
  have := D.finite
  have a : finrank k (Y.F n) + Fintype.card Y.G * m * Q ≤ finrank k (Y.F (n + Q)) := by
    induction Q with
    | zero => rfl
    | succ Q ih => exact le_trans (by linarith) (D.finrank_succ (m := m) (n := n + Q) (by omega))
  rw [← finrank_map_add (Y.F (n + Q)) (Ideal.Quotient.mkₐ k (.span {Y.a ^ Q})).toLinearMap, add_comm] at a
  refine le_of_add_le_add_right (a.trans (add_le_add le_rfl ((Submodule.finrank_mono fun f h => ?_).trans
    (Submodule.finrank_map_le (LinearMap.mulLeft k (Y.a ^ Q)) _))))
  obtain ⟨f, rfl⟩ := (Ideal.Quotient.eq_zero_iff_dvd ..).1 h.2
  exact ⟨f, of_a_pow_mul h.1, rfl⟩

end Dual

end

end ArthurParameters.Spectator.Surface.Cover
