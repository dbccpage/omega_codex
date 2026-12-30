import Gln.ArtinConjecture.AllFields.Lifts.TameLevel.OrdinaryHomologyDefs
import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.Duality.OverField
noncomputable section
open CategoryTheory MonoidalCategory NumberField IsLocalRing
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.Top.InductionDescent₂
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {S : Finset (Pl K)} {A : ∀ v : Pl K, Subgroup (Fv K v)ˣ}
  {R Λ Λ' : Type} [CommRing R] [CommRing Λ] [CommRing Λ'] {M M' : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ' M']


def torAt (x : Pl K × Fin N) : StageAnnihilator.Tor K N := fun v i => if (v, i) = x then heckeUniformizer v else 1

theorem torusT_eq {x : Pl K × Fin N} (m : x.1 ∈ S) (f : GLa K N → M) : torusT x.1 x.2 f = fun g => f (g * StageAnnihilator.torusDiagonalEmbedding S (torAt x)⁻¹) := by
  suffices StageAnnihilator.torusDiagonalEmbedding S (torAt x) = localToAdelicGL x.1 (Loc.diag (Pi.mulSingle x.2 (heckeUniformizer x.1))) by ext; rw [torusT, map_inv, map_inv, this]
  refine gl_ext fun v => ?_
  obtain rfl | ne := eq_or_ne v x.1
  · rw [StageAnnihilator.cmpGL_dia_of_mem m, cmp_loc]; exact congrArg _ (funext fun i => by simp [torAt, Pi.mulSingle_apply, Prod.ext_iff])
  rw [cmp_loc_ne ne]
  by_cases h : v ∈ S
  · rw [StageAnnihilator.cmpGL_dia_of_mem h, show torAt x v = 1 from funext fun _ => if_neg fun e => ne (congrArg Prod.fst e), map_one]
  · exact StageAnnihilator.cmpGL_dia_of_notMem h _

theorem shift_mem {c : Chr K N Λ} {f} (hf : f ∈ c.ind M) (s) : (fun g => f (g * StageAnnihilator.torusDiagonalEmbedding c.S s)) ∈ c.ind M := by
  have cj {d s h t} (D : StageAnnihilator.IsBorelWithTorusPart c.S d s) (H : c.IsBorelAt h t) : c.IsBorelAt (d * h * d⁻¹) t := by
    have := isBorelAt_mul (isBorelAt_mul D (show StageAnnihilator.IsBorelWithTorusPart c.S h t from ⟨H.1, H.2, fun v m i => ⟨(H.3 v m i).1, trivial⟩⟩)) (isBorelAt_inv D)
    rw [mul_inv_cancel_comm s t] at this
    exact ⟨this.1, this.2, fun v m i => ⟨(this.3 v m i).1, (H.3 v m i).2⟩⟩
  obtain ⟨a, b, C, hC, d⟩ := hf
  refine ⟨a.comp_continuous (continuous_mul_const _), fun h t H g => by simpa [mul_assoc] using b _ t (cj (isBorelAt_inv (StageAnnihilator.borel_dia s)) H) (g * StageAnnihilator.torusDiagonalEmbedding c.S s), _,
    hC.image (continuous_mul_const (StageAnnihilator.torusDiagonalEmbedding c.S s)⁻¹), fun g ne => ?_⟩
  obtain ⟨h, t, H, m⟩ := d _ ne
  exact ⟨_, t, cj (StageAnnihilator.borel_dia s) H, _, m, by simp only [mul_assoc]⟩

def shiftEnd (c : Chr K N Λ) (s : StageAnnihilator.Tor K N) : End (c.rep M) :=
  Rep.ofHom ⟨(LinearMap.funLeft Λ M (· * StageAnnihilator.torusDiagonalEmbedding c.S s)).restrict (p := c.ind M) (q := c.ind M) fun _ h => shift_mem h s,
    fun _ => LinearMap.ext fun f => Subtype.ext (funext fun _ => congrArg f.1 (mul_assoc _ _ _).symm)⟩

theorem exists_torusHecke_algHom (c : Chr K N Λ) (M : Type) [AddCommGroup M] [Module Λ M] : ∃ a : MvPolynomial (Pl K × Fin N) Λ →ₐ[Λ] End (c.rep M), ∀ v i (f : c.ind M),
    (show c.ind M from (a (.X (v, i))).hom f).1 = if v ∈ c.S then torusT v i f.1 else hecke v i f.1 := by
  have mix (s) {v} (h : v ∉ c.S) (i) : shiftEnd c s * heckeEnd c M h i = heckeEnd c M h i * shiftEnd c s :=
    Rep.hom_ext (DFunLike.ext _ _ fun f : c.ind M => Subtype.ext (funext fun g =>
      show hecke v i f.1 (g * StageAnnihilator.torusDiagonalEmbedding c.S s) = hecke v i (fun g => f.1 (g * StageAnnihilator.torusDiagonalEmbedding c.S s)) g by simp only [hecke_eq_sum, mul_assoc, comm_loc (StageAnnihilator.cmpGL_dia_of_notMem h s)]))
  obtain ⟨a, ha⟩ := exists_algHom (Λ := Λ) (fun x : Pl K × Fin N => if h : x.1 ∈ c.S then shiftEnd c (torAt x)⁻¹ else heckeEnd c M h x.2) fun x y => by
    split_ifs with hx hy hy
    · exact Rep.hom_ext (DFunLike.ext _ _ fun f : c.ind M => Subtype.ext (funext fun g => congrArg f.1 (((Commute.all _ _).map (StageAnnihilator.torusDiagonalEmbedding c.S)).right_comm g)))
    · exact mix ..
    · exact (mix ..).symm
    · exact Rep.hom_ext (DFunLike.ext _ _ fun f : c.ind M => Subtype.ext (hecke_comm f.2 hx y.1 x.2 y.2))
  refine ⟨a, fun v i f => ?_⟩
  rw [ha]
  split_ifs with h
  exacts [(torusT_eq (x := (v, i)) h _).symm, rfl]

theorem exists_isForm_sum_ne_zero {O Ω ι : Type} [CommRing O] [IsDomain O] [Field Ω] {r : R →+* O} (fin : r.Finite) {e : O →+* Ω} (inj : Function.Injective e) {s : Finset ι}
    {c : ι → O} {m : ι → Ω} (ne : ∑ d ∈ s, e (c d) * m d ≠ 0) : ∃ ℓ, IsForm r ℓ ∧ ∑ d ∈ s, e (r (ℓ (c d))) * m d ≠ 0 := by
  have : Module.Finite r.range O := RingHom.finite_algebraMap.1 (RingHom.Finite.of_comp_finite (f := r.rangeRestrict) fin)
  obtain ⟨a, a0, n, l, b, sp⟩ := GaloisLifts.LiftingRing.DegreeTwoDuality.exists_split r.range O
  replace sp (x) : e a * e x = ∑ j, e (b j) * e (l j x) := by simpa [Subring.smul_def, mul_comm] using congrArg e (sp x)
  have := mul_ne_zero ((map_ne_zero_iff e inj).2 (Subtype.coe_ne_coe.2 a0)) ne
  simp only [Finset.mul_sum, ← mul_assoc, sp, Finset.sum_mul] at this
  obtain ⟨j, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Finset.sum_comm.trans_ne this)
  choose ℓ hℓ using fun y => RingHom.mem_range.1 (l j y).2
  refine ⟨ℓ, ⟨by simp [hℓ], fun a b => ?_⟩, fun z => h (by simp only [mul_assoc, ← Finset.mul_sum, ← hℓ, z, mul_zero])⟩
  rw [map_mul, hℓ, hℓ]
  exact congrArg Subtype.val ((l j).map_smul (r.rangeRestrict a) b)

section
variable {c : Chr K N Λ} {c' : Chr K N Λ'} (T T' : MvPolynomial (Pl K × Fin N) Λ) (f : c.ind M)
def torusHeckeAction : c.ind M := (c.opT M T).hom f

theorem torusHeckeAction_eq : torusHeckeAction T f = ((exists_torusHecke_algHom c M).choose T).hom f := by rw [torusHeckeAction, Chr.opT, dif_pos (exists_torusHecke_algHom c M)]
theorem torusHeckeAction_add : torusHeckeAction (T + T') f = torusHeckeAction T f + torusHeckeAction T' f := by simp only [torusHeckeAction_eq, map_add]; rfl
theorem torusHeckeAction_mul : torusHeckeAction (T * T') f = torusHeckeAction T (torusHeckeAction T' f) := by simp only [torusHeckeAction_eq, map_mul]; rfl
theorem torusHeckeAction_C (a : Λ) : torusHeckeAction (.C a) f = a • f := by rw [torusHeckeAction_eq, MvPolynomial.algHom_C]; rfl
theorem torusHeckeAction_X (x : Pl K × Fin N) : (torusHeckeAction (.X x) f).1 = if x.1 ∈ c.S then torusT x.1 x.2 f.1 else hecke x.1 x.2 f.1 := by
  rw [torusHeckeAction_eq]; exact (exists_torusHecke_algHom c M).choose_spec x.1 x.2 f

theorem torusHeckeAction_sum (s : Finset (Pl K × Fin N →₀ ℕ)) (a : _ → Λ) (g) :
    (torusHeckeAction (∑ d ∈ s, MvPolynomial.monomial d (a d)) f).1 g = ∑ d ∈ s, a d • (torusHeckeAction (MvPolynomial.monomial d 1) f).1 g := by
  rw [show torusHeckeAction (∑ d ∈ s, MvPolynomial.monomial d (a d)) f = ∑ d ∈ s, torusHeckeAction (MvPolynomial.monomial d (a d)) f from
    map_sum (AddMonoidHom.mk' (torusHeckeAction · f) fun a b => torusHeckeAction_add a b f) _ _, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← mul_one (a d), ← MvPolynomial.C_mul_monomial, torusHeckeAction_mul, torusHeckeAction_C, mul_one]; rfl

theorem torusHeckeAction_map (hS : c'.S = c.S) (π : R →+* Λ) (π' : R →+* Λ') (μ : M →+ M') (hμ : ∀ a m, μ (π a • m) = π' a • μ m)
    (T : MvPolynomial (Pl K × Fin N) R) (f : c.ind M) (f' : c'.ind M') (h : ∀ g, f'.1 g = μ (f.1 g)) (g) :
    (torusHeckeAction (MvPolynomial.map π' T) f').1 g = μ ((torusHeckeAction (MvPolynomial.map π T) f).1 g) := by
  induction T using MvPolynomial.induction_on generalizing g with
  | C a => simp [torusHeckeAction_C, hμ, h]
  | add a b ha hb => simp [torusHeckeAction_add, ha, hb]
  | mul_X T x ih =>
    rw [mul_comm]
    simp only [map_mul, MvPolynomial.map_X, torusHeckeAction_mul, torusHeckeAction_X, hS]
    split_ifs
    · exact ih _
    · simp only [hecke_eq_sum, map_sum, ih]

theorem killsT_of_dvd {T T' : MvPolynomial (Pl K × Fin N) Λ} {k : ℕ} (h : c.KillsT M T k) (d : T ∣ T') : c.KillsT M T' k := by
  obtain ⟨U, rfl⟩ := d
  have : c.opT M (T * U) = c.opT M U ≫ c.opT M T := Rep.hom_ext (DFunLike.ext _ _ (torusHeckeAction_mul T U))
  rw [Chr.KillsT, this, Functor.map_comp, h, Limits.comp_zero]
end

variable (M S A) in
theorem exists_tensor_iso_comm_opT [Finite Λ] (χ : Chars K N Λ) :
    ∃ e : (χ.on S A).rep Λ ⊗ Rep.trivial Λ (GLq K N) M ≅ (χ.on S A).rep M,
      (∀ (f : (χ.on S A).ind Λ) (m : M) g, (show (χ.on S A).ind M from e.hom.hom (f ⊗ₜ[Λ] m)).1 g = f.1 g • m) ∧
      ∀ T, ((χ.on S A).opT Λ T ▷ Rep.trivial Λ (GLq K N) M) ≫ e.hom = e.hom ≫ (χ.on S A).opT M T := by
  obtain ⟨e, he, nat⟩ := exists_iso ((χ.on S A).rep Λ) ((χ.on S A).rep M) (tens M (χ.on S A)) tens_bijective fun _ _ _ => rfl
  refine ⟨e, fun f m g => congrFun (congrArg Subtype.val (he (f ⊗ₜ m))) g, fun T => nat _ _ fun f m => Subtype.ext (funext fun g => ?_)⟩
  have := torusHeckeAction_map rfl (.id Λ) (.id Λ) ((smulAddHom Λ M).flip m) (fun a b => mul_smul a b m) T f (tens M (χ.on S A) (f ⊗ₜ m))
    (fun _ => rfl) g
  rw [MvPolynomial.map_id] at this
  exact this.symm

theorem small_opT_of_killsT [Finite Λ] [IsLocalRing Λ] (χ : Chars K N Λ) {I : Ideal Λ} {T} {k g : ℕ}
    (card : ENat.card (groupHomology ((χ.on S A).rep (ResidueField Λ)) k) ≤ g)
    (kills : ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M], (∀ a ∈ I, ∀ m : M, a • m = 0) → (χ.on S A).KillsT M T k) :
    Small I _ ((χ.on S A).opT Λ T) k g := by
  refine ⟨?_, fun M _ _ _ hM => ?_⟩
  · obtain ⟨e, -⟩ := exists_tensor_iso_comm_opT S A (ResidueField Λ) χ
    exact (ENat.card_congr ((groupHomology.functor Λ (GLq K N) k).mapIso e).toLinearEquiv.toEquiv).trans_le card
  · obtain ⟨e, -, h⟩ := exists_tensor_iso_comm_opT S A M χ
    rw [(Iso.eq_comp_inv e).2 (h T), Functor.map_comp, Functor.map_comp, kills M hM, Limits.comp_zero, Limits.zero_comp]

section
variable {O : Type} [CommRing O] {r : R →+* O} {c : Chr K N O} {χ : Chars K N R}
  (hχ : ∀ v ∈ c.S, ∀ i, ∀ u ∈ c.A v, c.χ v i u = r (χ v i u))
include hχ

theorem descendT [IsDomain O] [IsLocalRing O] [Finite (ResidueField O)] (fin : r.Finite)
    {p : ℕ} {Ω : Type} [Field Ω] {e : O →+* Ω} (inj : Function.Injective e) {θ} {D : Finset ℕ} (h : ∀ k ∈ D, c.AbsentT p e θ k) :
    ∃ (g : ℕ) (T : MvPolynomial (Pl K × Fin N) R), (∀ x ∈ T.vars, (p : 𝓞 K) ∉ x.1.asIdeal) ∧ MvPolynomial.eval₂Hom (e.comp r) θ T ≠ 0 ∧
      ∀ (Λ : Type) [CommRing Λ] [Finite Λ] [IsLocalRing Λ] (π : R →+* Λ), Function.Surjective π → (RingHom.ker r).map π ≠ ⊤ →
        ∀ k ∈ D, Small ((RingHom.ker r).map π) _
          ((Chars.on (fun v i => π.toMonoidHom.comp (χ v i)) c.S c.A).opT Λ (MvPolynomial.map π T)) k g := by
  obtain ⟨T, var, ne, kill⟩ : ∃ T : MvPolynomial (Pl K × Fin N) O, (∀ x ∈ T.vars, (p : 𝓞 K) ∉ x.1.asIdeal) ∧ MvPolynomial.eval₂Hom e θ T ≠ 0 ∧
      ∀ k ∈ D, ∀ (M : Type) [AddCommGroup M] [Module O M] [Finite M], c.KillsT M T k := by
    choose T var ne kill using fun k : D => (h k k.2).kills
    refine ⟨∏ k, T k, fun x hx => ?_, by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun k _ => ne k,
      fun k hk M _ _ _ => killsT_of_dvd (kill ⟨k, hk⟩ M) (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))⟩
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (MvPolynomial.vars_prod _ hx)
    exact var k x hk
  obtain ⟨ℓ, hℓ, ne⟩ := exists_isForm_sum_ne_zero fin inj ((MvPolynomial.eval₂_eq e θ T).symm.trans_ne ne)
  have var' (d) (hd : d ∈ T.support) (x) (hx : x ∈ d.support) : (p : 𝓞 K) ∉ x.1.asIdeal := var x ((MvPolynomial.mem_vars_iff_mem_support x).2 ⟨d, hd, hx⟩)
  refine ⟨D.sup fun k => Nat.card (groupHomology (c.rep (ResidueField O)) k), ∑ d ∈ T.support, MvPolynomial.monomial d (ℓ (T.coeff d)),
    fun x hx => ?_, ne_of_eq_of_ne ?_ ne, fun Λ _ _ _ π surj top k hk => small_opT_of_killsT _ ?_ fun M _ _ _ hM => ?_⟩
  · obtain ⟨d, hd, hx⟩ := Finset.mem_biUnion.1 (MvPolynomial.vars_sum_subset _ _ hx)
    obtain ⟨d', hd', hx⟩ := (MvPolynomial.mem_vars_iff_mem_support x).1 hx
    exact var' d hd x (Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hd') ▸ hx)
  · rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => MvPolynomial.eval₂Hom_monomial ..
  · obtain ⟨α, β, hα, hβ, inv⟩ := exists_residue fin surj top
    obtain ⟨a, b, ha, hb⟩ := exists_pair hχ π α β hα hβ
    refine (card_le a b (fun f => Subtype.ext (funext fun g => by rw [hb, ha, inv])) k).trans ?_
    have := (h k hk).finite (ResidueField O)
    rw [ENat.card_eq_coe_natCard, Nat.cast_le]
    exact Finset.le_sup (f := fun k => Nat.card (groupHomology (c.rep (ResidueField O)) k)) hk
  · obtain ⟨M', _, _, _, α, β, hα, hβ, inv⟩ := hℓ.exists_module fin π M hM
    obtain ⟨a, b, ha, hb⟩ := exists_pair hχ π α β hα hβ
    refine map_eq_zero_of a b (fun f => Subtype.ext (funext fun g => ?_)) (kill k hk M')
    rw [hb]
    show (torusHeckeAction _ f).1 g = β ((torusHeckeAction T (a.f f)).1 g)
    conv_rhs => rw [T.as_sum]
    simp only [map_sum, MvPolynomial.map_monomial, torusHeckeAction_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have := torusHeckeAction_map (c' := c) (by rfl) π r α hα (MvPolynomial.monomial d 1) f (a.f f) (ha f) g
    simp only [MvPolynomial.map_monomial, map_one] at this
    rw [this, inv]
end


end ArtinAllFields.Top.InductionDescent₂
