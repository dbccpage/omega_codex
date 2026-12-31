import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.JetDeformations.DeformationCocycle
import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.ContinuousModelVanishing
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.IntegralModel
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.JetCocycleConstruction

section dual
variable {R S : Type} [CommRing R] [CommRing S]

def dmap (φ : R →+* S) : DualNumber R →+* DualNumber S where
  toFun x := TrivSqZeroExt.inl (φ x.fst) + TrivSqZeroExt.inr (φ x.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [TrivSqZeroExt.snd_mul, mul_comm]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

@[simp] theorem dualNumberMap_fst₄ (φ : R →+* S) (x : DualNumber R) : (dmap φ x).fst = φ x.fst := by simp [dmap]
@[simp] theorem dualNumberMap_snd₄ (φ : R →+* S) (x : DualNumber R) : (dmap φ x).snd = φ x.snd := by simp [dmap]

theorem dualNumberMap_injective (φ : R →+* S) (h : Function.Injective φ) : Function.Injective (dmap φ) := fun x y e => by
  ext
  · exact h (by simpa using congrArg TrivSqZeroExt.fst e)
  · exact h (by simpa using congrArg TrivSqZeroExt.snd e)

def scale₃ (a : R) : DualNumber R →+* DualNumber R where
  toFun x := TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (a * x.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [TrivSqZeroExt.snd_mul] <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp [mul_add]

@[simp] theorem dualNumberScale_fst (a : R) (x : DualNumber R) : (scale₃ a x).fst = x.fst := by simp [scale₃]
@[simp] theorem dualNumberScale_snd (a : R) (x : DualNumber R) : (scale₃ a x).snd = a * x.snd := by simp [scale₃]


end dual

variable {p : ℕ} [Fact p.Prime] {E : Cf p}

theorem finite_integers_quotient_prime_pow₂ (hE : FiniteDimensional ℚ_[p] E) (m : ℕ) : Finite (OE E ⧸ Ideal.span {(p : OE E) ^ m}) := by
  obtain ⟨hfin, ⟨ϖ, h1, h2⟩, hnoeth, -, -⟩ := LocalLiftingRing.oEx p E hE
  have hker : RingHom.ker (rs E) = IsLocalRing.maximalIdeal (OE E) := by
    ext o; rw [RingHom.mem_ker, LocalLiftingRing.residue_eq_zero_iff_norm_lt_one₃, LocalLiftingRing.mem_lam]
  have : Finite (OE E ⧸ IsLocalRing.maximalIdeal (OE E)) := by
    rw [← hker]; exact Finite.of_equiv _ (RingHom.quotientKerEquivRange (rs E)).symm.toEquiv
  have hfg : (IsLocalRing.maximalIdeal (OE E)).FG := (isNoetherianRing_iff.1 hnoeth).noetherian _
  have hp0 : (0 : ℝ) < ‖((p : OE E) : Ql p)‖ ^ m := by
    refine pow_pos (norm_pos_iff.2 ?_) _
    simpa using (LocalLiftingRing.l_ne (l := p))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hp0 h1
  have hle : IsLocalRing.maximalIdeal (OE E) ^ n ≤ Ideal.span {(p : OE E) ^ m} := by
    have h3 : IsLocalRing.maximalIdeal (OE E) ≤ Ideal.span {ϖ} := fun o ho =>
      Ideal.mem_span_singleton.2 (h2 o (LocalLiftingRing.mem_lam.1 ho))
    refine (Ideal.pow_right_mono h3 n).trans ?_
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]
    refine LocalLiftingRing.dvd_of_norm ?_ ?_
    · simpa using pow_ne_zero m (LocalLiftingRing.l_ne (l := p))
    · simpa [norm_pow] using hn.le
  have := Ideal.finite_quotient_pow hfg n
  exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective hle)

theorem max_pow_le {A : Type} [CommRing A] [IsLocalRing A] (I : Ideal A) (hI : Finite (A ⧸ I)) :
    ∃ L : ℕ, 1 ≤ L ∧ maximalIdeal A ^ L ≤ I := by
  by_cases htop : I = ⊤
  · exact ⟨1, le_rfl, by rw [htop]; exact le_top⟩
  have : IsArtinianRing (A ⧸ I) := inferInstance
  obtain ⟨L, hL⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A ⧸ I)
  refine ⟨L + 1, Nat.le_add_left 1 L, ?_⟩
  have hmap : (maximalIdeal A).map (Ideal.Quotient.mk I) ≤ (⊥ : Ideal (A ⧸ I)).jacobson := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_jacobson_bot]
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hu : IsUnit (a * y + 1) := by
      have : a * y ∈ maximalIdeal A := Ideal.mul_mem_right y _ ha
      simpa [sub_neg_eq_add, add_comm] using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (neg_mem this)
    simpa using hu.map (Ideal.Quotient.mk I)
  have h2 : (maximalIdeal A ^ (L + 1)).map (Ideal.Quotient.mk I) = ⊥ := by
    rw [Ideal.map_pow]
    refine le_bot_iff.1 ((Ideal.pow_right_mono hmap _).trans ?_)
    rw [pow_succ, hL]; exact Ideal.mul_le_left.trans le_rfl |>.trans (by simp)
  rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at h2
  exact h2

def IntegralSubring (E : Cf p) : Subring E := (OE E).comap E.val.toRingHom

theorem mem_integralSubring_iff {x : E} : x ∈ IntegralSubring E ↔ (x : Ql p) ∈ OE E := Iff.rfl

theorem integersToField_injective₃ : Function.Injective (toE E) := fun a b h => Subtype.ext (congrArg (fun x : E => (x : Ql p)) h)

theorem integersToField_mem_integralSubring (o : OE E) : toE E o ∈ IntegralSubring E := o.2

theorem scale_int (x : E) : ∃ c : ℕ, (p : E) ^ c * x ∈ IntegralSubring E := by
  by_cases hx : x = 0
  · exact ⟨0, by rw [hx, mul_zero]; exact zero_mem _⟩
  have hx0 : (x : Ql p) ≠ 0 := fun h => hx (Subtype.ext h)
  have hx' : (0 : ℝ) < ‖(x : Ql p)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx0)
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one hx' (LocalLiftingRing.norm_l (l := p))
  refine ⟨c, mem_coefficientRing_iff.2 ⟨((p : E) ^ c * x).2, ?_⟩⟩
  have e : ((((p : E) ^ c * x : E)) : Ql p) = (p : Ql p) ^ c * (x : Ql p) := by push_cast; rfl
  show ‖((((p : E) ^ c * x : E)) : Ql p)‖ ≤ 1
  rw [e, norm_mul, norm_pow]
  calc ‖(p : Ql p)‖ ^ c * ‖(x : Ql p)‖ ≤ ‖(x : Ql p)‖⁻¹ * ‖(x : Ql p)‖ :=
        mul_le_mul_of_nonneg_right hc.le (norm_nonneg _)
    _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)

theorem integ (A₀ : CompleteNoetherianLocalAlgebra E) (f : A₀.R →+* DualNumber E)
    (hf : ∀ o : OE E, f (algebraMap _ A₀.R o) = algebraMap E _ (toE E o)) :
    (∀ a, (f a).fst ∈ IntegralSubring E) ∧ ∃ c : ℕ, ∀ a, (p : E) ^ c * (f a).snd ∈ IntegralSubring E := by
  classical
  have := A₀.lr
  have := A₀.noeth
  let π : DualNumber E →ₐ[E] E := TrivSqZeroExt.fstHom E E E
  haveI : FiniteDimensional E (DualNumber E) := inferInstanceAs (FiniteDimensional E (E × E))
  have hfst : ∀ a, ∃ o : OE E, (f a).fst = toE E o := fun a => ArtinGaloisProofs.PolarizedExtensionReduction.pt_int π A₀ f hf a
  refine ⟨fun a => by obtain ⟨o, ho⟩ := hfst a; rw [ho]; exact integersToField_mem_integralSubring o, ?_⟩
  let φ0 : A₀.R →+* E := (TrivSqZeroExt.fstHom E E E).toRingHom.comp f
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian (RingHom.ker φ0) : (RingHom.ker φ0).FG)
  choose cy hcy using fun y : A₀.R => scale_int ((f y).snd)
  refine ⟨T.sup cy, fun a => ?_⟩
  obtain ⟨o, ho⟩ := hfst a
  have hmem : a - algebraMap _ A₀.R o ∈ RingHom.ker φ0 := by
    rw [RingHom.mem_ker]
    simp [φ0, ho, hf, TrivSqZeroExt.algebraMap_eq_inl]
  rw [← hT] at hmem
  obtain ⟨k, hk⟩ := Submodule.mem_span_finset'.1 hmem
  have ha := eq_add_of_sub_eq' hk.symm
  simp only [smul_eq_mul] at ha
  have hy0 : ∀ y ∈ T, (f y).fst = 0 := fun y hy => by
    have := hT ▸ Submodule.subset_span hy
    simpa [φ0] using this
  rw [ha, map_add, map_sum, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sum, hf]
  simp only [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl, zero_add, map_mul, TrivSqZeroExt.snd_mul,
    smul_eq_mul, hy0 _ (Subtype.prop _), MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_zero, add_zero,
    Finset.mul_sum]
  refine Subring.sum_mem _ fun y _ => ?_
  have h1 : (f (k y)).fst ∈ IntegralSubring E := by obtain ⟨o', ho'⟩ := hfst (k y); rw [ho']; exact integersToField_mem_integralSubring o'
  have hle : cy y ≤ T.sup cy := Finset.le_sup (f := cy) y.2
  have h2 : (p : E) ^ T.sup cy * (f y).snd = (p : E) ^ (T.sup cy - cy y) * ((p : E) ^ cy y * (f y).snd) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  have h3 : ((p : E) ^ (T.sup cy - cy y)) ∈ IntegralSubring E := pow_mem (natCast_mem _ p) _
  rw [mul_left_comm, h2]
  exact mul_mem h1 (mul_mem h3 (hcy y))

set_option maxHeartbeats 800000 in
theorem psi_ex (A₀ : CompleteNoetherianLocalAlgebra E) (f : A₀.R →+* DualNumber E)
    (hf : ∀ o : OE E, f (algebraMap _ A₀.R o) = algebraMap E _ (toE E o)) :
    ∃ (c : ℕ) (ψ : A₀.R →+* DualNumber (OE E)), ∀ a, dmap (toE E) (ψ a) = scale₃ ((p : E) ^ c) (f a) := by
  obtain ⟨h0, c, h1⟩ := integ A₀ f hf
  let F0 : A₀.R → OE E := fun a => ⟨((f a).fst : Ql p), h0 a⟩
  let F1 : A₀.R → OE E := fun a => ⟨(((p : E) ^ c * (f a).snd : E) : Ql p), h1 a⟩
  obtain ⟨ψ0, key⟩ : ∃ ψ0 : A₀.R → DualNumber (OE E), ∀ a, dmap (toE E) (ψ0 a) = scale₃ ((p : E) ^ c) (f a) :=
    ⟨fun a => TrivSqZeroExt.inl (F0 a) + TrivSqZeroExt.inr (F1 a), fun a => by
      ext
      · simp [F0]; rfl
      · simp [F1]; rfl⟩
  have inj := dualNumberMap_injective (toE E) integersToField_injective₃
  have hone : ψ0 1 = 1 := inj (by rw [key 1, map_one f, map_one (scale₃ _), map_one (dmap (toE E))])
  have hmul : ∀ a b, ψ0 (a * b) = ψ0 a * ψ0 b := fun a b => inj (by
    rw [key (a * b), map_mul (dmap (toE E)) (ψ0 a) (ψ0 b), key a, key b, map_mul f, map_mul (scale₃ _)])
  have hzero : ψ0 0 = 0 := inj (by rw [key 0, map_zero f, map_zero (scale₃ _), map_zero (dmap (toE E))])
  have hadd : ∀ a b, ψ0 (a + b) = ψ0 a + ψ0 b := fun a b => inj (by
    rw [key (a + b), map_add (dmap (toE E)) (ψ0 a) (ψ0 b), key a, key b, map_add f, map_add (scale₃ _)])
  exact ⟨c, { toFun := ψ0, map_one' := hone, map_mul' := hmul, map_zero' := hzero, map_add' := hadd }, key⟩

end ArtinGaloisProofs.JetCocycleConstruction
