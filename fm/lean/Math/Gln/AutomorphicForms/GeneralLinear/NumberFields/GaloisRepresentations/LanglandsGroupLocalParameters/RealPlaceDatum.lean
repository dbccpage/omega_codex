import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.WeilGroup
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.DecompositionGroups

open NumberField Filter Complex RamanujanSelberg Matrix Topology
open QuaternionForms (WeilGroup)
open QuaternionForms.Weil.Numbers (place res mem_place res_apply)
open GaussianFoundations.Lie (S3)
open GaussianFoundations.Motives (Qbar GalQ)
open Automorphic (IsChar)
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Langlands
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted
open LocalLanglandsTheory (Mat)

def quaternionJ₃ : RealWeilGroup := ⟨⟨⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩, by ext <;> simp, by ext <;> simp⟩, .inr ⟨rfl, rfl⟩⟩
def bar : ℂˣ →* RealWeilGroup := FiniteCoverTheory.toWeil.toMonoidHom.comp (Units.map (starRingEnd ℂ).toMonoidHom)
theorem bar_val (u : ℂˣ) : (bar u).1.1 = (conj (u : ℂ) : ℂ) := rfl
theorem bar_exp {u : ℂˣ} {ζ : ℂ} (h : (u : ℂ) = exp ζ) : bar u = eW (conj ζ) := Subtype.ext (Units.ext (by rw [bar_val, Weil.val_e, h, exp_conj]))
theorem outer_j : Outer quaternionJ₃ := (Weil.outer_iff _).2 ⟨rfl, rfl⟩
theorem inner_bar (u : ℂˣ) : ¬ Outer (bar u) := (Weil.inner _).2 ⟨_, bar_exp (exp_log u.ne_zero).symm⟩
theorem outer_j_bar (u : ℂˣ) : Outer (quaternionJ₃ * bar u) := by
  rw [bar_exp (exp_log u.ne_zero).symm]; exact (Weil.outer _ _ outer_j).1
theorem pos_j_bar {u : ℂˣ} {t : ℝ} (h : ‖(u : ℂ)‖ = Real.exp t) : QuaternionForms.WeilReal.pos (quaternionJ₃ * bar u) = 2 * t := by
  have : ‖(quaternionJ₃ * bar u).1.1‖ ^ 2 = ‖(u : ℂ)‖ ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Complex.sq_norm, normSq_apply]
    change ((⟨0, 0, 1, 0⟩ : Quaternion ℝ) * (conj (u : ℂ) : ℂ)).re ^ 2 + ((⟨0, 0, 1, 0⟩ : Quaternion ℝ) * (conj (u : ℂ) : ℂ)).imI ^ 2 +
      ((⟨0, 0, 1, 0⟩ : Quaternion ℝ) * (conj (u : ℂ) : ℂ)).imJ ^ 2 + ((⟨0, 0, 1, 0⟩ : Quaternion ℝ) * (conj (u : ℂ) : ℂ)).imK ^ 2 = _
    simp; ring
  rw [QuaternionForms.WeilReal.pos, this, h, Real.log_pow, Real.log_exp]; norm_num

variable (M : Model)
abbrev io (p : Nat.Primes) (x : M.Z) : Qbar →ₐ[ℚ] PadicAlgCl p := (M.e p).toRatAlgHom.comp (M.gal x : Qbar →ₐ[ℚ] Qbar)
def wOf (p : Nat.Primes) (σ : GalQ) : M.Z := M.j p (Function.invFun (res (M.e p).toRatAlgHom) σ, 1)
theorem wOf_res (dg : St_deg) (p : Nat.Primes) (w) : wOf M p (res (M.e p).toRatAlgHom w) = M.j p (w, 1) := by
  rw [wOf, Function.leftInverse_invFun (dg p _).1]
theorem gal_j (p : Nat.Primes) (g : LG p) : M.gal (M.j p g) = res (M.e p).toRatAlgHom g.1 :=
  AlgEquiv.ext fun a => (M.e p).injective ((M.usual p g a).trans (res_apply (M.e p).toRatAlgHom g.1 a).symm)
theorem of_deg (dg : St_deg) {p : Nat.Primes} {ι : Qbar →ₐ[ℚ] PadicAlgCl p} {σ m} (h : LocalLanglandsTheory.Deg (place ι) p σ m) : ∃ w, WeilGroup.deg w = m ∧ res ι w = σ := by
  simpa using ((dg p ι).2.1 1 σ m one_pos).1 (by rwa [pow_one])

variable {M} in
abbrev datum (dg : St_deg) (P : RealPlace M) (e : Qbar →+* ℂ) (he : ∀ w a, e (M.gal (P.ι w) a) = ac w (e a)) : LocalLanglandsTheory.Datum where
  Z := M.Z
  gal := M.gal.toMonoidHom
  onto := M.onto
  isOpen a := (stabilizer_isOpen_of_isIntegral a).preimage M.gal.continuous
  P p := place (M.e p).toRatAlgHom
  max p := ⟨inferInstance, QuaternionForms.Weil.Numbers.prime_mem _⟩
  w := wOf M
  w_mul p σ τ m n h k := by
    obtain ⟨a, -, rfl⟩ := of_deg dg h
    obtain ⟨b, -, rfl⟩ := of_deg dg k
    rw [← map_mul, wOf_res M dg, wOf_res M dg, wOf_res M dg, ← map_mul, Prod.mk_mul_mk, mul_one]
  w_gal p σ n h := by
    obtain ⟨a, -, rfl⟩ := of_deg dg h
    rw [wOf_res M dg]; exact gal_j M p _
  w_cont p U hU := by
    have c : Continuous fun w : WeilGroup p => M.j p (w, 1) := by fun_prop
    obtain ⟨A, hA⟩ := (dg p (M.e p).toRatAlgHom).2.2 _ (c.continuousAt.preimage_mem_nhds (by rwa [Prod.mk_one_one, map_one]))
    refine ⟨A, fun σ h k => ?_⟩
    obtain ⟨a, d, rfl⟩ := of_deg dg h
    rw [wOf_res M dg]; exact hA a d k
  s p := ((M.j p).toMonoidHom.comp (MonoidHom.inr _ _)).comp S3.equivSU2.symm.toMonoidHom
  s_cont p := (M.j p).continuous.comp (continuous_const.prodMk S3.equivSU2.symm.continuous)
  s_gal p c := (gal_j M p _).trans (map_one _)
  comm p σ n c _ := by
    change M.j p _ * M.j p (1, _) = M.j p (1, _) * M.j p _
    simp [← map_mul]
  e := e
  ι := P.ι.toMonoidHom.comp bar
  ι_cont := P.ι.continuous.comp (FiniteCoverTheory.toWeil.continuous.comp (Continuous.units_map _ continuous_conj))
  ι_gal u := AlgEquiv.ext fun a => e.injective ((he (bar u) a).trans (by rw [ac, ite_eq_right (inner_bar u)]; rfl))
  j := P.ι quaternionJ₃
  j_sq := (map_mul P.ι _ _).symm.trans (congrArg P.ι (Subtype.ext (Units.ext (by
    change (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * ⟨0, 0, 1, 0⟩ = (conj ((-1 : ℂˣ) : ℂ) : ℂ)
    ext <;> simp))))
  j_conj u u' h := (map_mul P.ι _ _).symm.trans ((congrArg P.ι (Subtype.ext (Units.ext (by
    change (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * (conj (u : ℂ) : ℂ) = (conj (u' : ℂ) : ℂ) * ⟨0, 0, 1, 0⟩
    rw [h]; ext <;> simp)))).trans (map_mul P.ι (bar u') quaternionJ₃))
  j_gal a := (he quaternionJ₃ a).trans (by rw [ac, ite_eq_left outer_j])

variable {M} {dg : St_deg} {P : RealPlace M} {e : Qbar →+* ℂ} {he : ∀ w a, e (M.gal (P.ι w) a) = ac w (e a)}
  {K : Type} [Field K] [NumberField K] {ε : K →+* Qbar} {p : Nat.Primes}

theorem prime_eq (x : M.Z) : (datum dg P e he).prime p x = place (io M p x) := Ideal.ext fun _ => Iff.rfl

theorem loc_eq (x : M.Z) (g : LG p) : (datum dg P e he).loc p x (res (io M p x) g.1) (S3.equivSU2 g.2) = x⁻¹ * M.j p g * x := by
  have : M.gal x * res (io M p x) g.1 * (M.gal x)⁻¹ = res (M.e p).toRatAlgHom g.1 := by
    rw [show res (io M p x) g.1 = (M.gal x)⁻¹ * res (M.e p).toRatAlgHom g.1 * M.gal x from QuaternionForms.Weil.Numbers.restrict_comp _ _ _]; group
  change x⁻¹ * (wOf M p (M.gal x * _ * (M.gal x)⁻¹) * M.j p (1, S3.equivSU2.symm (S3.equivSU2 g.2))) * x = _
  rw [this, wOf_res M dg, ← map_mul]; simp

theorem mem_fixer_iff_restriction_fixes (ι : Qbar →ₐ[ℚ] PadicAlgCl p) (g : LG p) : g ∈ CompletionLanglandsSubgroup (ι.toRingHom.comp ε) ↔ ∀ a, res ι g.1 (ε a) = ε a := by
  simp only [CompletionLanglandsSubgroup, Subgroup.mem_comap, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff]
  exact forall_congr' fun a => by rw [← ι.injective.eq_iff]; exact Iff.of_eq (congrArg (· = _) (res_apply ι g.1 (ε a)).symm)

theorem weil_iff (v : Pl K) (x : M.Z) (σ : GalQ) (m : ℤ) : (datum dg P e he).Weil ε v p x σ m ↔ PlaceOf ((io M p x).toRingHom.comp ε) v ∧
    ∃ w, (w, 1) ∈ CompletionLanglandsSubgroup ((io M p x).toRingHom.comp ε) ∧ WeilGroup.deg w = primeDegreeK v * m ∧ res (io M p x) w = σ := by
  unfold LocalLanglandsTheory.Datum.Weil
  rw [prime_eq]
  generalize io M p x = ι
  have k (a : 𝓞 K) : RingOfIntegers.mapRingHom ε a ∈ place ι ↔ ‖ι.toRingHom.comp ε a‖ < 1 := by
    have : ι.toRingHom.comp ε a = ι (RingOfIntegers.mapRingHom ε a : 𝓞 Qbar) := congrArg ι (show ε a = _ from rfl)
    rw [mem_place, this]
  refine (and_congr_left' (forall_congr' fun a => iff_congr .rfl (k a))).trans (and_congr_right fun h : PlaceOf (ι.toRingHom.comp ε) v => ?_)
  have n := DecompositionGroups₂.norm_eq h
  have f : 0 < primeDegreeK v := Nat.pos_of_ne_zero fun z => by
    rw [z, pow_zero] at n
    exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 n)
  rw [show Ideal.absNorm v.asIdeal = _ from n, (dg p _).2.1 _ σ m f]
  constructor
  · rintro ⟨a, w, d, rfl⟩
    exact ⟨w, (mem_fixer_iff_restriction_fixes ι (w, 1)).2 a, d, rfl⟩
  · rintro ⟨w, a, d, rfl⟩
    exact ⟨(mem_fixer_iff_restriction_fixes ι (w, 1)).1 a, w, d, rfl⟩

end GeneralLinearForms.Langlands
