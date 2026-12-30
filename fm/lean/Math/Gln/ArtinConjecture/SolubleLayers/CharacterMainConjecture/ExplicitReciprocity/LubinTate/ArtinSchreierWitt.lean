import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.Defs
import Gln.ForMathlib.Compatibility.ShortNames
open PadicHodge
open scoped TensorProduct
namespace ArtinSoluble.C.Rec.Leg.ArtinSchreierWitt
variable {p : ℕ} [hp : Fact p.Prime] {g : Γ p}

theorem solve_witt {R : Type} [CommRing R] [CharP R p] [PerfectRing R p] (h : ∀ a : R, ∃ x, x ^ p - x = a) (a : WittVector p R) :
    ∃ w, a = WittVector.map (frobenius R p) w - w :=
  solve_iter (p : WittVector p R) ((WittVector.map (frobenius R p)).toAddMonoidHom - .id _) (fun x => by simp [mul_sub]) (fun _ => True)
    (fun a _ => by
      obtain ⟨x, e⟩ := h (a.coeff 0)
      obtain ⟨c, e⟩ : (p : WittVector p R) ∣ a - (WittVector.map (frobenius R p) (WittVector.teichmuller p x) - WittVector.teichmuller p x) := by
        rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, map_sub, sub_eq_zero]; exact e.symm
      exact ⟨_, c, trivial, sub_eq_iff_eq_add'.1 e⟩) a trivial

open Polynomial in
theorem exists_pow_sub_mul_eq_tilt (a b : Fl p) : ∃ x, x ^ p - b * x = a := by
  have d : (Polynomial.C b * X + Polynomial.C a).degree < (p : WithBot ℕ) := degree_linear_le.trans_lt (mod_cast hp.out.one_lt)
  obtain ⟨x, h⟩ := tilt_exists_isRoot_of_monic _ (monic_X_pow_sub d) (by
    rw [natDegree_pos_iff_degree_pos, degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]; exact_mod_cast hp.out.pos)
  exact ⟨x, by simp at h; linear_combination h⟩

theorem root_Cfl (a : Cfl p) (c : ℕ) : ∃ x, x ^ p - c * x = a := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Fl p) a
  obtain ⟨x, h⟩ := exists_pow_sub_mul_eq_tilt (a * b ^ (p - 1)) (c * b ^ (p - 1))
  have b0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := Cfl p) hb
  have h := congrArg (algebraMap (Fl p) (Cfl p)) h
  simp only [RingHom.map_sub, RingHom.map_mul, RingHom.map_pow, map_natCast] at h
  refine ⟨algebraMap _ _ x / algebraMap _ _ b, ?_⟩
  rw [div_pow, ← pow_sub_one_mul hp.out.ne_zero (algebraMap _ _ b)]
  field_simp
  linear_combination h

theorem perfect : PerfectRing (Cfl p) p := .ofSurjective _ _ fun a => by simpa [frobenius_def] using root_Cfl a 0

theorem solve_Ainf (a : Ainf p) : ∃ w, a = φA w - w := solve_witt (fun a => by simpa using exists_pow_sub_mul_eq_tilt a 1) a
theorem exists_frobenius_sub_eq_witt (a : WittVectorsOfTilt p) : ∃ w, a = φW w - w :=
  have := perfect (p := p)
  solve_witt (fun a => by simpa using root_Cfl a 1) a

theorem exists_retr {A : Type} [CommRing A] [Algebra ℤ_[p] A] (h : Coef p A) (n : ¬ IsUnit (p : A)) : ∃ r : A →ₗ[ℤ_[p]] ℤ_[p], r 1 = 1 := by
  classical
  obtain ⟨I, e, l, d, s⟩ := ex_coord h
  obtain ⟨f, c, hc⟩ := s 1 1
  rw [pow_one, sub_eq_iff_eq_add] at hc
  by_contra! H
  refine n (isUnit_of_dvd_one ?_)
  rw [hc]
  refine (dvd_mul_right _ _).add (Finset.dvd_sum fun i hi => ?_)
  obtain ⟨z, hz⟩ := (PadicInt.norm_lt_one_iff_dvd (l i 1)).1 (PadicInt.not_isUnit_iff.1 fun u => H (u.unit⁻¹.1 • l i) (by simp))
  have : l i (Finsupp.linearCombination ℤ_[p] e f) = f i := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_eq_single_of_mem i hi] <;> simp +contextual [d]
  rw [hc, map_add, this, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul] at hz
  refine ⟨(z - l i c) • e i, show f i • e i = _ from ?_⟩
  rw [← nsmul_eq_mul, ← smul_assoc, nsmul_eq_mul]; congr 1; linear_combination hz

theorem exists_form {A : Type} [CommRing A] [Algebra ℤ_[p] A] (h : Coef p A) (n : ¬ IsUnit (p : A)) (φ σ : A →ₐ[ℤ_[p]] A)
    (s : ∀ a, ∃ w, a = φ w - w) (k : ∀ a, φ a = a → ∃ z : ℤ_[p], a = algebraMap _ _ z) :
    ∃ κ : A →ₗ[ℤ_[p]] ℤ_[p], ∀ w c, σ w - w = algebraMap ℤ_[p] _ c → κ (φ w - w) = c := by
  obtain ⟨r, hr⟩ := exists_retr h n
  choose s hs using s
  have e : ∀ {a} w, a = φ w - w → σ (s a) - s a = σ w - w := fun {a} w h => by
    obtain ⟨z, e⟩ := k (s a - w) (by rw [map_sub]; linear_combination h - hs a)
    simp [sub_eq_iff_eq_add.1 e]
  refine ⟨r ∘ₗ ⟨⟨fun a => σ (s a) - s a, fun a b => ?_⟩, fun c a => ?_⟩, fun w c h => ?_⟩
  · rw [e (s a + s b) (by rw [map_add]; linear_combination hs a + hs b), map_add]; ring
  · exact (e (c • s a) (by rw [map_smul, ← smul_sub, ← hs])).trans (by simp [smul_sub])
  · change r (σ _ - _) = c
    rw [e w rfl, h, Algebra.algebraMap_eq_smul_one, map_smul, hr, smul_eq_mul, mul_one]

theorem spec {w : WittVectorsOfTilt p} {c : ℤ_[p]} (h : σW g w - w = algebraMap ℤ_[p] _ c) : kappa g (φW w - w) = c :=
  have := perfect (p := p)
  have i := WittVector.irreducible p (k := Cfl p)
  Classical.epsilon_spec (exists_form (A := WittVectorsOfTilt p) ⟨fun _ h => (mul_eq_zero.1 h).resolve_left i.ne_zero, inferInstance⟩ i.not_isUnit φW (σW g)
    exists_frobenius_sub_eq_witt ai.fixW) w c h

theorem φ_map (f : Cfl p →+* Cfl p) (w : WittVectorsOfTilt p) : φW (WittVector.map f w) = WittVector.map f (φW w) :=
  WittVector.ext fun _ => (f.map_frobenius p _).symm

theorem spec' {w : WittVectorsOfTilt p} (h : σW g (φW w - w) = φW w - w) : σW g w - w = algebraMap ℤ_[p] _ (kappa g (φW w - w)) := by
  obtain ⟨c, e⟩ := ai.fixW (σW g w - w) (by
    rw [map_sub] at h ⊢; rw [show φW (σW g w) = σW g (φW w) from φ_map _ w]; linear_combination h)
  rwa [spec e]

theorem isUnit_iff {k : Type} [Field k] [CharP k p] (w : WittVector p k) : IsUnit w ↔ w.coeff 0 ≠ 0 :=
  ⟨fun h => (h.map WittVector.constantCoeff).ne_zero, w.isUnit_of_coeff_zero_ne_zero⟩

theorem isUnit_ainfToWittTilt {d : Ainf p} (h : d.coeff 0 ≠ 0) : IsUnit (ainfToWittTilt d) :=
  (isUnit_iff _).2 ((map_ne_zero_iff _ (IsFractionRing.injective (Fl p) (Cfl p))).2 h)

theorem map_inverse {k : Type} [Field k] [CharP k p] (f : k →+* k) (w : WittVector p k) :
    WittVector.map f (Ring.inverse w) = Ring.inverse (WittVector.map f w) := by
  by_cases h : IsUnit w
  · refine (h.map (WittVector.map f)).mul_left_cancel ?_
    rw [← map_mul, Ring.mul_inverse_cancel _ h, Ring.mul_inverse_cancel _ (h.map _), map_one]
  · rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit, map_zero]
    simpa [isUnit_iff] using h

theorem frac_alg {β : Fl p →+* Fl p} (i : Function.Injective β) (x : Fl p) :
    (IsFractionRing.map i : Cfl p →+* Cfl p) (algebraMap _ _ x) = algebraMap _ _ (β x) := IsLocalization.map_eq _ _

theorem map_ainfToWittTilt {β : Fl p →+* Fl p} (i : Function.Injective β) (a : Ainf p) :
    WittVector.map (IsFractionRing.map i : Cfl p →+* Cfl p) (ainfToWittTilt a) = ainfToWittTilt (WittVector.map β a) := WittVector.ext fun _ => frac_alg i _

theorem σ_ainfToWittTilt (a : Ainf p) : σW g (ainfToWittTilt a) = ainfToWittTilt (σA g a) := map_ainfToWittTilt _ a
theorem φ_ainfToWittTilt (a : Ainf p) : φW (ainfToWittTilt a) = ainfToWittTilt (φA a) := WittVector.ext fun _ => ((algebraMap (Fl p) (Cfl p)).map_frobenius p _).symm

theorem kap_tmul (d b : Ainf p) (a : Qp p) : kap g d (a ⊗ₜ b) = a * algebraMap ℤ_[p] _ (kappa g (Ring.inverse (ainfToWittTilt d) * ainfToWittTilt b)) := rfl
theorem tiltEndomorphismMap_tmul (β : Fl p →+* Fl p) (b : Ainf p) (a : Qp p) : tiltEndomorphismMap β (a ⊗ₜ b) = a ⊗ₜ WittVector.map β b := rfl

theorem flat : Module.Flat ℤ_[p] (Qp p) :=
  have := IsLocalization.flat ℚ_[p] (nonZeroDivisors ℤ_[p])
  .trans ℤ_[p] ℚ_[p] _

theorem fixed_ind {P : TensorAinf p → Prop} (h : ∀ a b, σA g b = b → P (a ⊗ₜ b)) (add : ∀ x y, P x → P y → P (x + y)) :
    ∀ y, tiltEndomorphismMap (σF g) y = y → P y := fun y hy => by
  have := flat (p := p)
  obtain ⟨z, rfl⟩ := (Module.Flat.lTensor_exact (Qp p) ((σA g).toLinearMap - LinearMap.id).exact_subtype_ker_map y).1 (by
    rw [LinearMap.lTensor_sub, LinearMap.lTensor_id]; exact sub_eq_zero.2 hy)
  clear hy
  induction z with
  | zero => simpa using h 0 0 (map_zero _)
  | tmul a b => exact h a b (sub_eq_zero.1 b.2)
  | add x y a b => rw [map_add]; exact add _ _ a b

theorem transport {β : Fl p →+* Fl p} (i : Function.Injective β) {g' : Γ p} (c : ∀ x, σF g' (β x) = β (σF g x)) {d : Ainf p} (hd : σA g d = d) :
    ∀ y, tiltEndomorphismMap (σF g) y = y → kap g' (WittVector.map β d) (tiltEndomorphismMap β y) = kap g d y := by
  refine fixed_ind (fun a b hb => ?_) fun x y a b => by rw [map_add, map_add, map_add, a, b]
  obtain ⟨w, e⟩ := exists_frobenius_sub_eq_witt (Ring.inverse (ainfToWittTilt d) * ainfToWittTilt b)
  have h := spec' (g := g) (w := w) (by
    rw [← e, map_mul, show σW g (Ring.inverse (ainfToWittTilt d)) = Ring.inverse (σW g (ainfToWittTilt d)) from map_inverse _ _, σ_ainfToWittTilt, σ_ainfToWittTilt, hd, hb])
  rw [tiltEndomorphismMap_tmul, kap_tmul, kap_tmul, ← map_ainfToWittTilt i, ← map_ainfToWittTilt i, ← map_inverse, ← map_mul, e, RingHom.map_sub, ← φ_map]
  refine congrArg _ (congrArg _ (spec (Eq.trans ?_ ((congrArg (WittVector.map (IsFractionRing.map i : Cfl p →+* Cfl p)) h).trans (wittVector_map_padicInt _ _)))))
  have : (IsFractionRing.map (σF_injective g') : Cfl p →+* Cfl p).comp (IsFractionRing.map i : Cfl p →+* Cfl p) =
      (IsFractionRing.map i : Cfl p →+* Cfl p).comp (IsFractionRing.map (σF_injective g)) :=
    IsFractionRing.ringHom_ext (A := Fl p) fun x => by simp only [RingHom.comp_apply, frac_alg, c]
  rw [map_sub, sub_left_inj]
  exact WittVector.ext fun _ => RingHom.congr_fun this _

theorem comm_fix (hg : g ∈ commutator (Γ p)) {y : Fl p} {N : ℕ} (N0 : N ≠ 0) (h : (y ^ N).untilt = 1) : σF g y = y := tilt_ext_untilt_rt fun n => by
  have e : ((rt n y).untilt : ℂ_[p]) ^ (p ^ n * N) = 1 := by
    rw [← SubmonoidClass.coe_pow, pow_mul, untilt_rt_pow_pow_eq_untilt, ← map_pow, h]; rfl
  have : NeZero N := ⟨N0⟩
  obtain ⟨b, hb⟩ := exists_padicAlgClosure_coe_eq_of_isIntegral (IsIntegral.of_pow (NeZero.pos (p ^ n * N)) (e ▸ isIntegral_one (R := Qp p)))
  have b1 : b ^ (p ^ n * N) = 1 := (algebraMap (Qp p) ℂ_[p]).injective (by rw [map_pow, map_one, ← PadicComplex.coe_eq, hb, e])
  have : NeZero (orderOf b) := ⟨(isOfFinOrder_iff_pow_eq_one.2 ⟨_, NeZero.pos _, b1⟩).orderOf_pos.ne'⟩
  have s := (IsPrimitiveRoot.orderOf b).autToPow_spec ℚ_[p] g
  rw [Abelianization.commutator_subset_ker _ hg, Units.val_one, ZMod.val_one_eq_one_mod, pow_mod_orderOf, pow_one] at s
  rw [rt_galois_comm, untilt_σF]
  exact Subtype.ext (show σC g ((rt n y).untilt : ℂ_[p]) = _ by rw [← hb, σC_coe, ← s])

theorem commutator_fix_Fb (hg : g ∈ commutator (Γ p)) {y : Fl p} (h : PadicHodge.IsFrobeniusPeriodic y) : σF g y = y := by
  obtain rfl | y0 := eq_or_ne y 0
  · exact map_zero _
  obtain ⟨n, n0, h⟩ := h
  rw [← pow_sub_one_mul (NeZero.ne (p ^ n)), mul_eq_right₀ y0] at h
  exact comm_fix hg (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow n0.ne' hp.out.one_lt)) (by rw [h, map_one])

end ArtinSoluble.C.Rec.Leg.ArtinSchreierWitt
