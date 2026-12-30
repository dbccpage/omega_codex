import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.NearIdentityAutomorphisms.GaussFieldPerturbation

noncomputable section

namespace AbsoluteGrothendieck.W80.NearIdentityAutomorphisms

open MvPolynomial AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.W71.GaussFieldEmbeddings

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC]

theorem exists_perturbed_gaussField_embedding (S : gaussFieldSetting p CC) (t : Fin S.g → CC) {la : ℝ} (h0 : 0 ≤ la) (hl : la < 1)
    (ht : ∀ j, ‖t j - S.y j‖ ≤ la) (htF : ∀ j, t j ∈ S.FF) :
    ∃ φ : gaussRationalFunctionField S →+* CC, (∀ a, ‖φ a - a‖ ≤ la * ‖(a : CC)‖ ∧ φ a ∈ S.FF) ∧
      ∀ P, φ ⟨_, eval_mem_gaussRationalFunctionField S P⟩ = eval₂ S.C'.subtype t P := by
  have hE : Function.Injective (eval₂Hom S.C'.subtype S.y) := by
    rw [injective_iff_map_eq_zero]; intro P hP
    ext e
    by_cases he : e ∈ P.support
    · have := norm_coeff_le_mvPolynomialGaussNorm₂ P e he
      rw [← S.gauss, ← coe_eval₂Hom, hP, norm_zero] at this
      simpa using this
    · simpa using he
  have hE' : Function.Injective (eval₂Hom S.C'.subtype t) := by
    rw [injective_iff_map_eq_zero]; intro P hP
    have := norm_eq_of_relative_dist_lt_one hl (norm_mvPolynomial_perturbed_eval_sub_le S t h0 hl.le ht P)
    rw [← coe_eval₂Hom, hP, norm_zero, eq_comm, norm_eq_zero] at this
    exact (injective_iff_map_eq_zero _).1 hE P this
  let R := FractionRing (MvPolynomial (Fin S.g) S.C')
  let iR : R →+* CC := IsFractionRing.lift hE
  let jR : R →+* CC := IsFractionRing.lift hE'
  have hi : ∀ P, iR (algebraMap _ R P) = eval₂ S.C'.subtype S.y P := fun P =>
    IsFractionRing.lift_algebraMap hE P
  have hj : ∀ P, jR (algebraMap _ R P) = eval₂ S.C'.subtype t P := fun P =>
    IsFractionRing.lift_algebraMap hE' P
  have hm : ∀ P, eval₂ S.C'.subtype t P ∈ S.FF := fun P => by
    rw [eval₂_eq']
    exact sum_mem fun e _ => mul_mem (mem_FF_of_mem_FF0 S _ (C'_le_FF0 S (P.coeff e).2))
      (prod_mem fun j _ => pow_mem (htF j) _)
  have hn : ∀ r : R, (‖jR r - iR r‖ ≤ la * ‖iR r‖ ∧ jR r ∈ S.FF) ∧ iR r ∈ gaussRationalFunctionField S := fun r => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin S.g) S.C') r
    rw [map_div₀, map_div₀, hi, hi, hj, hj]
    exact ⟨⟨norm_div_sub_div_le_of_relative h0 hl (norm_mvPolynomial_perturbed_eval_sub_le S t h0 hl.le ht a) (norm_mvPolynomial_perturbed_eval_sub_le S t h0 hl.le ht b),
      div_mem (hm a) (hm b)⟩, div_mem (eval_mem_gaussRationalFunctionField S a) (eval_mem_gaussRationalFunctionField S b)⟩
  let π : R →+* gaussRationalFunctionField S := iR.codRestrict _ fun r => (hn r).2
  have hπ : Function.Surjective π := by
    rintro ⟨a, ha⟩
    obtain ⟨P, Q, -, rfl⟩ := gaussRationalFunctionField_exists_eq_eval_div S ha
    refine ⟨algebraMap _ R P / algebraMap _ R Q, Subtype.ext ?_⟩
    change iR _ = _
    rw [map_div₀, hi, hi]
  have hk : RingHom.ker π ≤ RingHom.ker jR := by
    rw [(RingHom.injective_iff_ker_eq_bot π).1 π.injective]; exact bot_le
  have hc : ∀ r, π.liftOfSurjective hπ ⟨jR, hk⟩ (π r) = jR r := fun r =>
    RingHom.liftOfSurjective_comp_apply π hπ ⟨jR, hk⟩ r
  refine ⟨π.liftOfSurjective hπ ⟨jR, hk⟩, fun a => ?_, fun P => ?_⟩
  · obtain ⟨r, rfl⟩ := hπ a
    rw [hc]; exact (hn r).1
  · have he : (⟨_, eval_mem_gaussRationalFunctionField S P⟩ : gaussRationalFunctionField S) = π (algebraMap _ R P) :=
      Subtype.ext (hi P).symm
    rw [he, hc, hj]

theorem exists_moved_gaussField_embedding (S : gaussFieldSetting p CC) (t : Fin S.g → CC) {la : ℝ} (h0 : 0 ≤ la) (hl : la < 1)
    (ht : ∀ j, ‖t j - S.y j‖ ≤ la) (htF : ∀ j, t j ∈ S.FF) :
    ∃ ψ : S.FF0 →+* CC, (∀ a, ‖ψ a - a‖ ≤ la * ‖(a : CC)‖ ∧ ψ a ∈ S.FF) ∧
      (∀ a : S.FF0, (a : CC) ∈ S.C' → ψ a = a) ∧ ∀ (j : Fin S.g) (a : S.FF0), (a : CC) = S.y j → ψ a = t j := by
  obtain ⟨φ, hφ, hP⟩ := exists_perturbed_gaussField_embedding S t h0 hl ht htF
  obtain ⟨ψ, hψ, hψT⟩ := exists_isometric_extension_closure (gaussRationalFunctionField S) S.FF0 S.FF0_eq φ fun a => norm_eq_of_relative_dist_lt_one hl (hφ a).1
  have hc : Continuous ψ := (AddMonoidHomClass.isometry_of_norm ψ hψ).continuous
  have hev : ∀ (P : MvPolynomial (Fin S.g) S.C') (a : S.FF0), (a : CC) = eval₂ S.C'.subtype S.y P →
      ψ a = eval₂ S.C'.subtype t P := by
    rintro P ⟨a, ha⟩ rfl
    rw [← hP]; exact hψT ⟨_, eval_mem_gaussRationalFunctionField S P⟩ ha
  refine ⟨ψ, fun a => ?_, fun a ha => ?_, fun j a ha => ?_⟩
  · have dr : DenseRange (Subfield.inclusion (fun x hx => mem_FF0_of_mem_gaussRationalFunctionField S x hx :
        gaussRationalFunctionField S ≤ S.FF0)) := by
      refine Metric.denseRange_iff.2 fun x r hr => ?_
      have hx : (x : CC) ∈ closure (gaussRationalFunctionField S : Set CC) := by
        have h2 : (x : CC) ∈ (S.FF0 : Set CC) := x.2
        rw [S.FF0_eq] at h2; exact h2
      obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hx r hr
      exact ⟨⟨y, hy⟩, by rw [Subtype.dist_eq]; exact hd⟩
    refine DenseRange.induction_on dr a (IsClosed.inter
      (isClosed_le (hc.sub continuous_subtype_val).norm
        (continuous_const.mul continuous_subtype_val.norm))
      ((isClosed_FF S).preimage hc)) fun b => ?_
    have e := hψT b (mem_FF0_of_mem_gaussRationalFunctionField S _ b.2)
    have h := hφ b
    rw [← e] at h
    exact h
  · rw [hev (C ⟨a, ha⟩) a (by rw [eval₂_C]; rfl), eval₂_C]; rfl
  · rw [hev (X j) a (by rw [eval₂_X]; exact ha), eval₂_X]

end AbsoluteGrothendieck.W80.NearIdentityAutomorphisms
