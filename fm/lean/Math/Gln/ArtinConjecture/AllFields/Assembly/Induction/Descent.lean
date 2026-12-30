import Gln.ArtinConjecture.AllFields.Assembly.Induction.HeckeOperators
import Gln.ArtinConjecture.AllFields.Assembly.Induction.Flatness
import Gln.ArtinConjecture.AllFields.Assembly.Induction.Retracts
noncomputable section
open CategoryTheory MonoidalCategory NumberField IsLocalRing Topology
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.Top.InductionDescent₂
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {S : Finset (Pl K)} {A : ∀ v : Pl K, Subgroup (Fv K v)ˣ}
  {R Λ Λ' : Type} [CommRing R] [CommRing Λ] [CommRing Λ'] {M M' : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ' M']

section
variable {c : Chr K N Λ} {c' : Chr K N Λ'} (T T' : MvPolynomial (Pl K × Fin N) Λ) (f : c.ind M)
def act : c.ind M := (c.op M T).hom f

theorem act_eq : act T f = ((exists_op c M).choose T).hom f := by rw [act, Chr.op, dif_pos (exists_op c M)]
theorem act_add : act (T + T') f = act T f + act T' f := by simp only [act_eq, map_add]; rfl
theorem act_mul : act (T * T') f = act T (act T' f) := by simp only [act_eq, map_mul]; rfl
theorem act_C (a : Λ) : act (.C a) f = a • f := by rw [act_eq, MvPolynomial.algHom_C]; rfl
theorem act_X (x : Pl K × Fin N) : (act (.X x) f).1 = if x.1 ∈ c.S then 0 else hecke x.1 x.2 f.1 := by
  rw [act_eq]; exact (exists_op c M).choose_spec x.1 x.2 f

theorem act_sum (s : Finset (Pl K × Fin N →₀ ℕ)) (a : _ → Λ) (g) :
    (act (∑ d ∈ s, MvPolynomial.monomial d (a d)) f).1 g = ∑ d ∈ s, a d • (act (MvPolynomial.monomial d 1) f).1 g := by
  rw [show act (∑ d ∈ s, MvPolynomial.monomial d (a d)) f = ∑ d ∈ s, act (MvPolynomial.monomial d (a d)) f from
    map_sum (AddMonoidHom.mk' (act · f) fun a b => act_add a b f) _ _, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← mul_one (a d), ← MvPolynomial.C_mul_monomial, act_mul, act_C, mul_one]; rfl

theorem act_map (hS : c'.S = c.S) (π : R →+* Λ) (π' : R →+* Λ') (μ : M →+ M') (hμ : ∀ a m, μ (π a • m) = π' a • μ m)
    (T : MvPolynomial (Pl K × Fin N) R) (f : c.ind M) (f' : c'.ind M') (h : ∀ g, f'.1 g = μ (f.1 g)) (g) :
    (act (MvPolynomial.map π' T) f').1 g = μ ((act (MvPolynomial.map π T) f).1 g) := by
  induction T using MvPolynomial.induction_on generalizing g with
  | C a => simp [act_C, hμ, h]
  | add a b ha hb => simp [act_add, ha, hb]
  | mul_X T x ih =>
    rw [mul_comm]
    simp only [map_mul, MvPolynomial.map_X, act_mul, act_X, hS]
    split_ifs
    · simp
    · simp only [hecke_eq_sum, map_sum, ih]

theorem kills_of_dvd {T T' : MvPolynomial (Pl K × Fin N) Λ} {k : ℕ} (h : c.Kills M T k) (d : T ∣ T') : c.Kills M T' k := by
  obtain ⟨U, rfl⟩ := d
  have : c.op M (T * U) = c.op M U ≫ c.op M T := Rep.hom_ext (DFunLike.ext _ _ (act_mul T U))
  rw [Chr.Kills, this, Functor.map_comp, h, Limits.comp_zero]
end

def push {χ : ∀ v : Pl K, Fin N → (Fv K v)ˣ → Λ} {χ' : ∀ v : Pl K, Fin N → (Fv K v)ˣ → Λ'} (μ : M →+ M')
    (hμ : ∀ t : ∀ v : Pl K, Fin N → (Fv K v)ˣ, (∀ v ∈ S, ∀ i, t v i ∈ A v) → ∀ m,
      μ ((∏ v ∈ S, ∏ i, χ v i (t v i)) • m) = (∏ v ∈ S, ∏ i, χ' v i (t v i)) • μ m) :
    AddMap ((Chr.mk S A χ).rep M) ((Chr.mk S A χ').rep M') where
  f := AddMonoidHom.mk' (M := (Chr.mk S A χ).ind M) (G := (Chr.mk S A χ').ind M') (fun f => ⟨fun g => μ (f.1 g), by
    obtain ⟨a, b, C, hC, d⟩ := f.2
    refine ⟨a.comp μ, fun h t H g => (hμ t (fun v hv i => (H.diag v hv i).2) _).symm.trans (congrArg μ (b h t ⟨H.1, H.2, H.3⟩ g)),
      C, hC, fun g hg => ?_⟩
    obtain ⟨h, t, H, m⟩ := d g fun e => hg (by simp [e])
    exact ⟨h, t, ⟨H.1, H.2, H.3⟩, m⟩⟩) fun _ _ => Subtype.ext (funext fun _ => map_add μ _ _)
  eqv _ _ := rfl

variable (M S A) in
theorem tensor_iso [Finite Λ] (χ : Chars K N Λ) :
    ∃ e : (χ.on S A).rep Λ ⊗ Rep.trivial Λ (GLq K N) M ≅ (χ.on S A).rep M,
      (∀ (f : (χ.on S A).ind Λ) (m : M) g, (show (χ.on S A).ind M from e.hom.hom (f ⊗ₜ[Λ] m)).1 g = f.1 g • m) ∧
      ∀ T, ((χ.on S A).op Λ T ▷ Rep.trivial Λ (GLq K N) M) ≫ e.hom = e.hom ≫ (χ.on S A).op M T := by
  obtain ⟨e, he, nat⟩ := exists_iso ((χ.on S A).rep Λ) ((χ.on S A).rep M) (tens M (χ.on S A)) tens_bijective fun _ _ _ => rfl
  refine ⟨e, fun f m g => congrFun (congrArg Subtype.val (he (f ⊗ₜ m))) g, fun T => nat _ _ fun f m => Subtype.ext (funext fun g => ?_)⟩
  have := act_map rfl (.id Λ) (.id Λ) ((smulAddHom Λ M).flip m) (fun a b => mul_smul a b m) T f (tens M (χ.on S A) (f ⊗ₜ m))
    (fun _ => rfl) g
  rw [MvPolynomial.map_id] at this
  exact this.symm

theorem small_of [Finite Λ] [IsLocalRing Λ] (χ : Chars K N Λ) {I : Ideal Λ} {T} {k g : ℕ}
    (card : ENat.card (groupHomology ((χ.on S A).rep (ResidueField Λ)) k) ≤ g)
    (kills : ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M], (∀ a ∈ I, ∀ m : M, a • m = 0) → (χ.on S A).Kills M T k) :
    Small I _ ((χ.on S A).op Λ T) k g := by
  refine ⟨?_, fun M _ _ _ hM => ?_⟩
  · obtain ⟨e, -⟩ := tensor_iso S A (ResidueField Λ) χ
    exact (ENat.card_congr ((groupHomology.functor Λ (GLq K N) k).mapIso e).toLinearEquiv.toEquiv).trans_le card
  · obtain ⟨e, -, h⟩ := tensor_iso S A M χ
    rw [(Iso.eq_comp_inv e).2 (h T), Functor.map_comp, Functor.map_comp, kills M hM, Limits.comp_zero, Limits.zero_comp]

section
variable {O : Type} [CommRing O] {r : R →+* O} {c : Chr K N O} {χ : Chars K N R}
  (hχ : ∀ v ∈ c.S, ∀ i, ∀ u ∈ c.A v, c.χ v i u = r (χ v i u))
include hχ

theorem exists_pair (π : R →+* Λ) [Module O M'] (α : M →+ M') (β : M' →+ M) (hα : ∀ a m, α (π a • m) = r a • α m)
    (hβ : ∀ a m, β (r a • m) = π a • β m) :
    ∃ (a : AddMap ((Chars.on (fun v i => π.toMonoidHom.comp (χ v i)) c.S c.A).rep M) (c.rep M'))
      (b : AddMap (c.rep M') ((Chars.on (fun v i => π.toMonoidHom.comp (χ v i)) c.S c.A).rep M)),
      (∀ f g, (a.f f).1 g = α (f.1 g)) ∧ ∀ f g, (b.f f).1 g = β (f.1 g) := by
  have e1 (t : ∀ v : Pl K, Fin N → (Fv K v)ˣ) (ht : ∀ v ∈ c.S, ∀ i, t v i ∈ c.A v) :
      ∏ v ∈ c.S, ∏ i, c.χ v i (t v i) = r (∏ v ∈ c.S, ∏ i, χ v i (t v i)) := by
    simp only [map_prod]
    exact Finset.prod_congr rfl fun v hv => Finset.prod_congr rfl fun i _ => hχ v hv i _ (ht v hv i)
  have e2 (t : ∀ v : Pl K, Fin N → (Fv K v)ˣ) :
      ∏ v ∈ c.S, ∏ i, π.toMonoidHom.comp (χ v i) (t v i) = π (∏ v ∈ c.S, ∏ i, χ v i (t v i)) := by simp
  exact ⟨push (χ' := c.χ) α fun t ht m => by rw [e1 t ht, e2, hα], push (χ := c.χ) β fun t ht m => by rw [e1 t ht, e2, hβ],
    fun _ _ => rfl, fun _ _ => rfl⟩

theorem descend [IsDomain O] [IsLocalRing O] [Finite (ResidueField O)] (fin : r.Finite)
    {θ : Pl K × Fin N → O} {θ₀ : Pl K × Fin N → R} (hθ : ∀ x, x.1 ∉ c.S → θ x = r (θ₀ x)) {D : Finset ℕ} (h : ∀ k ∈ D, c.Absent θ k) :
    ∃ (g : ℕ) (T : MvPolynomial (Pl K × Fin N) R), (∀ x ∈ T.vars, x.1 ∉ c.S) ∧ r (MvPolynomial.eval θ₀ T) ≠ 0 ∧
      ∀ (Λ : Type) [CommRing Λ] [Finite Λ] [IsLocalRing Λ] (π : R →+* Λ), Function.Surjective π → (RingHom.ker r).map π ≠ ⊤ →
        ∀ k ∈ D, Small ((RingHom.ker r).map π) _
          ((Chars.on (fun v i => π.toMonoidHom.comp (χ v i)) c.S c.A).op Λ (MvPolynomial.map π T)) k g := by
  obtain ⟨T, var, ne, kill⟩ : ∃ T : MvPolynomial (Pl K × Fin N) O, (∀ x ∈ T.vars, x.1 ∉ c.S) ∧ MvPolynomial.eval θ T ≠ 0 ∧
      ∀ k ∈ D, ∀ (M : Type) [AddCommGroup M] [Module O M] [Finite M], c.Kills M T k := by
    choose T var ne kill using fun k : D => (h k k.2).kills
    refine ⟨∏ k, T k, fun x hx => ?_, by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun k _ => ne k,
      fun k hk M _ _ _ => kills_of_dvd (kill ⟨k, hk⟩ M) (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))⟩
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (MvPolynomial.vars_prod _ hx)
    exact var k x hk
  obtain ⟨ℓ, hℓ, ne⟩ := exists_form fin ne
  have var' (d) (hd : d ∈ T.support) (x) (hx : x ∈ d.support) : x.1 ∉ c.S := var x ((MvPolynomial.mem_vars_iff_mem_support x).2 ⟨d, hd, hx⟩)
  refine ⟨D.sup fun k => Nat.card (groupHomology (c.rep (ResidueField O)) k), ∑ d ∈ T.support, MvPolynomial.monomial d (ℓ (T.coeff d)),
    fun x hx => ?_, ne_of_eq_of_ne ?_ ne, fun Λ _ _ _ π surj top k hk => small_of _ ?_ fun M _ _ _ hM => ?_⟩
  · obtain ⟨d, hd, hx⟩ := Finset.mem_biUnion.1 (MvPolynomial.vars_sum_subset _ _ hx)
    obtain ⟨d', hd', hx⟩ := (MvPolynomial.mem_vars_iff_mem_support x).1 hx
    exact var' d hd x (Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hd') ▸ hx)
  · rw [MvPolynomial.eval_eq θ, map_sum, map_sum]
    refine (Finset.sum_congr rfl fun d hd => ?_).trans
      (map_sum (AddMonoidHom.mk' (fun x => r (ℓ x)) fun a b => (hℓ.add a b).trans (map_add _ _ _)) _ _).symm
    have : ∏ i ∈ d.support, θ i ^ d i = r (d.prod fun i n => θ₀ i ^ n) := by
      rw [Finsupp.prod, map_prod]
      exact Finset.prod_congr rfl fun x hx => by rw [map_pow, hθ x (var' d hd x hx)]
    rw [AddMonoidHom.mk'_apply, this, mul_comm, hℓ.mul, MvPolynomial.eval_monomial, mul_comm]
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
    show (act _ f).1 g = β ((act T (a.f f)).1 g)
    conv_rhs => rw [T.as_sum]
    simp only [map_sum, MvPolynomial.map_monomial, act_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have := act_map (c' := c) (by rfl) π r α hα (MvPolynomial.monomial d 1) f (a.f f) (ha f) g
    simp only [MvPolynomial.map_monomial, map_one] at this
    rw [this, inv]
end
end ArtinAllFields.Top.InductionDescent₂
