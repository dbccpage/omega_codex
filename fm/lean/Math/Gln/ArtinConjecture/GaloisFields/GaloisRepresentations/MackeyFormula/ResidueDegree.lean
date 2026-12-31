import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.MackeyFormula.CompositumDenominator
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.NumberTheoreticLemmas
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_mackey
section basic
variable (F : Type) [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]

def fd (w : RamanujanSelberg.Pl K) : ℕ := w.asIdeal.inertiaDeg (𝓞 F)

theorem fd_pos (w : RamanujanSelberg.Pl K) : 0 < fd F w := Ideal.inertiaDeg_pos _ _

theorem norm_fd (w : RamanujanSelberg.Pl K) : Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 F)).asIdeal ^ fd F w := by
  haveI : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  exact (Ideal.absNorm_pow_inertiaDeg (R := 𝓞 F) (w.under (𝓞 F)).asIdeal w.asIdeal).symm

theorem card_fd (w : RamanujanSelberg.Pl K) :
    Nat.card (𝓞 K ⧸ w.asIdeal) = Nat.card (𝓞 F ⧸ (w.under (𝓞 F)).asIdeal) ^ fd F w := by
  have := norm_fd F w
  simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply] using this

theorem span_res (w : RamanujanSelberg.Pl K) : ∃ b : Fin (fd F w) → 𝓞 K, ∀ a : 𝓞 K, ∃ c : Fin (fd F w) → 𝓞 F,
    a - ∑ j, algebraMap (𝓞 F) (𝓞 K) (c j) * b j ∈ w.asIdeal := by
  let p := (w.under (𝓞 F)).asIdeal
  haveI : p.IsMaximal := (w.under (𝓞 F)).isMaximal
  haveI : w.asIdeal.LiesOver p := ⟨rfl⟩
  letI := Ideal.Quotient.field p
  have hd : Module.finrank (𝓞 F ⧸ p) (𝓞 K ⧸ w.asIdeal) = fd F w := (Ideal.inertiaDeg_eq_of_isMaximal p w.asIdeal).symm
  let B := Module.finBasisOfFinrankEq (𝓞 F ⧸ p) (𝓞 K ⧸ w.asIdeal) hd
  choose b hb using fun j => Ideal.Quotient.mk_surjective (B j)
  refine ⟨b, fun a => ?_⟩
  choose c hc using fun j => Ideal.Quotient.mk_surjective (B.repr (Ideal.Quotient.mk _ a) j)
  refine ⟨c, Ideal.Quotient.eq.1 ?_⟩
  conv_lhs => rw [← B.sum_repr (Ideal.Quotient.mk _ a)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hc, map_mul, hb, Algebra.smul_def]
  rfl

end basic

variable {F K₁ K₂ : Type} [Field F] [NumberField F] [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂]
  [Algebra F K₁] [Algebra F K₂] {r : ℕ} {L : Fin r → Type} [∀ i, Field (L i)] [∀ i, NumberField (L i)]
  [∀ i, Algebra K₁ (L i)] [∀ i, Algebra K₂ (L i)]

theorem comm_int (hc : AlgebraMapsAgreeOnBase F K₁ K₂ L) (i : Fin r) (c : 𝓞 F) :
    algebraMap (𝓞 K₁) (𝓞 (L i)) (algebraMap (𝓞 F) (𝓞 K₁) c) =
      algebraMap (𝓞 K₂) (𝓞 (L i)) (algebraMap (𝓞 F) (𝓞 K₂) c) := RingOfIntegers.ext (hc i c)

theorem under_comm (hc : AlgebraMapsAgreeOnBase F K₁ K₂ L) (i : Fin r) (x : RamanujanSelberg.Pl (L i)) :
    (x.under (𝓞 K₁)).under (𝓞 F) = (x.under (𝓞 K₂)).under (𝓞 F) := by
  refine HeightOneSpectrum.ext (Ideal.ext fun c => ?_)
  show algebraMap (𝓞 K₁) (𝓞 (L i)) _ ∈ x.asIdeal ↔ algebraMap (𝓞 K₂) (𝓞 (L i)) _ ∈ x.asIdeal
  rw [comm_int hc]

abbrev Res (S : Finset (Σ i, RamanujanSelberg.Pl (L i))) : Type := ∀ s : S, 𝓞 (L s.1.1) ⧸ s.1.2.asIdeal

theorem res_surj {D : ℤ} (S : Finset (Σ i, RamanujanSelberg.Pl (L i))) (hD : ∀ s ∈ S, (D : 𝓞 (L s.1)) ∉ s.2.asIdeal)
    (t : Res S) : ∃ y : ∀ i, 𝓞 (L i), ∀ s : S, Ideal.Quotient.mk s.1.2.asIdeal ((D • y) s.1.1) = t s := by
  have h : ∀ i, ∃ z : 𝓞 (L i), ∀ s : {s : S // s.1.1 = i}, Ideal.Quotient.mk _ ((D : 𝓞 (L s.1.1.1)) * (s.2.symm ▸ z)) = t s.1 := by
    intro i
    have h1 : ∀ s : {s : S // s.1.1 = i}, ∃ a : 𝓞 (L s.1.1.1), Ideal.Quotient.mk s.1.1.2.asIdeal ((D : 𝓞 _) * a) = t s.1 := by
      intro s
      haveI := s.1.1.2.isMaximal
      letI := Ideal.Quotient.field s.1.1.2.asIdeal
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((Ideal.Quotient.mk s.1.1.2.asIdeal D)⁻¹ * t s.1)
      refine ⟨a, ?_⟩
      rw [map_mul, ha, ← mul_assoc, mul_inv_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.1 (hD _ s.1.2)), one_mul]
    choose a ha using h1
    let I : {s : S // s.1.1 = i} → Ideal (𝓞 (L i)) := fun s => (s.2 ▸ s.1.1.2 : RamanujanSelberg.Pl (L i)).asIdeal
    have hI : Pairwise fun s s' => IsCoprime (I s) (I s') := by
      intro s s' hne
      refine Ideal.isCoprime_iff_sup_eq.2 ((HeightOneSpectrum.isMaximal _).coprime_of_ne (HeightOneSpectrum.isMaximal _) ?_)
      obtain ⟨⟨⟨j, x⟩, hs⟩, rfl⟩ := s
      obtain ⟨⟨⟨j', x'⟩, hs'⟩, e⟩ := s'
      dsimp only at e
      subst e
      intro h
      have : x = x' := HeightOneSpectrum.ext h
      subst this
      exact hne rfl
    obtain ⟨z, hz⟩ := Ideal.pi_quotient_surjective hI fun s => Ideal.Quotient.mk _ (s.2 ▸ a s : 𝓞 (L i))
    refine ⟨z, fun s => ?_⟩
    have h2 := hz s
    rw [← ha s]
    obtain ⟨⟨⟨j, x⟩, hs⟩, rfl⟩ := s
    rw [map_mul, map_mul]
    exact congrArg _ h2
  choose z hz using h
  refine ⟨z, fun s => ?_⟩
  rw [← hz s.1.1 ⟨s, rfl⟩, Pi.smul_apply, zsmul_eq_mul]

theorem res_gen {D : ℤ} (hD : ∀ y, D • y ∈ AddSubgroup.closure (prods K₁ K₂ L))
    (S : Finset (Σ i, RamanujanSelberg.Pl (L i))) (hS : ∀ s ∈ S, (D : 𝓞 (L s.1)) ∉ s.2.asIdeal) (G : AddSubgroup (Res S))
    (hG : ∀ a c, (fun s : S => Ideal.Quotient.mk s.1.2.asIdeal
      (algebraMap (𝓞 K₁) (𝓞 (L s.1.1)) a * algebraMap (𝓞 K₂) (𝓞 (L s.1.1)) c)) ∈ G) : G = ⊤ := by
  let φ : (∀ i, 𝓞 (L i)) →+ Res S :=
    { toFun := fun y s => Ideal.Quotient.mk s.1.2.asIdeal (y s.1.1)
      map_zero' := funext fun s => map_zero _
      map_add' := fun y y' => funext fun s => map_add _ _ _ }
  refine eq_top_iff.2 fun t _ => ?_
  obtain ⟨y, hy⟩ := res_surj S hS t
  have : φ (D • y) = t := funext hy
  rw [← this]
  have h : AddSubgroup.closure (prods K₁ K₂ L) ≤ G.comap φ :=
    (AddSubgroup.closure_le _).2 (by rintro _ ⟨⟨a, c⟩, rfl⟩; exact hG a c)
  exact h (hD y)

theorem res_le (hc : AlgebraMapsAgreeOnBase F K₁ K₂ L) {D : ℤ} (hD : ∀ y, D • y ∈ AddSubgroup.closure (prods K₁ K₂ L))
    (u : RamanujanSelberg.Pl K₁) (w : RamanujanSelberg.Pl K₂) (S : Finset (Σ i, RamanujanSelberg.Pl (L i)))
    (hS : ∀ s ∈ S, (D : 𝓞 (L s.1)) ∉ s.2.asIdeal ∧ s.2.under (𝓞 K₁) = u ∧ s.2.under (𝓞 K₂) = w) :
    ∑ s ∈ S, fd K₂ s.2 ≤ fd F u := by
  obtain ⟨b, hb⟩ := span_res F u
  let β : ∀ s : S, (𝓞 K₂ ⧸ w.asIdeal) →+* 𝓞 (L s.1.1) ⧸ s.1.2.asIdeal := fun s =>
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (algebraMap (𝓞 K₂) (𝓞 (L s.1.1)))) fun c hc' => by
      rw [← (hS s.1 s.2).2.2] at hc'
      exact Ideal.Quotient.eq_zero_iff_mem.2 hc'
  let Ψ : (Fin (fd F u) → 𝓞 K₂ ⧸ w.asIdeal) →+ Res S :=
    { toFun := fun c s => ∑ j, β s (c j) * Ideal.Quotient.mk _ (algebraMap (𝓞 K₁) (𝓞 (L s.1.1)) (b j))
      map_zero' := funext fun s => by simp
      map_add' := fun c c' => funext fun s => by simp [add_mul, Finset.sum_add_distrib] }
  have htop : Ψ.range = ⊤ := by
    refine res_gen hD S (fun s hs => (hS s hs).1) _ fun a c => ?_
    obtain ⟨e, he⟩ := hb a
    refine ⟨fun j => Ideal.Quotient.mk _ (algebraMap (𝓞 F) (𝓞 K₂) (e j) * c), funext fun s => ?_⟩
    have h1 : Ideal.Quotient.mk s.1.2.asIdeal (algebraMap (𝓞 K₁) (𝓞 (L s.1.1)) a) =
        ∑ j, Ideal.Quotient.mk s.1.2.asIdeal (algebraMap (𝓞 K₂) (𝓞 (L s.1.1)) (algebraMap (𝓞 F) (𝓞 K₂) (e j)) *
          algebraMap (𝓞 K₁) (𝓞 (L s.1.1)) (b j)) := by
      rw [← map_sum, Ideal.Quotient.eq]
      have he2 : a - ∑ j, algebraMap (𝓞 F) (𝓞 K₁) (e j) * b j ∈ (s.1.2.under (𝓞 K₁)).asIdeal := by
        rw [(hS s.1 s.2).2.1]; exact he
      have he' : algebraMap (𝓞 K₁) (𝓞 (L s.1.1)) (a - ∑ j, algebraMap (𝓞 F) (𝓞 K₁) (e j) * b j) ∈ s.1.2.asIdeal := he2
      rw [map_sub, map_sum] at he'
      simp only [map_mul, comm_int hc] at he'
      exact he'
    simp only [Ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [map_mul, h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [β, Ideal.Quotient.lift_mk, RingHom.comp_apply, map_mul]
    ring
  haveI : Finite (𝓞 K₂ ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  haveI : Finite (Res S) := @Pi.finite _ _ _ fun s => Ideal.finiteQuotientOfFreeOfNeBot _ s.1.2.ne_bot
  have h := Nat.card_le_card_of_surjective Ψ (AddMonoidHom.range_eq_top.1 htop)
  rw [Nat.card_pi, Nat.card_fun, Nat.card_fin] at h
  have h1 : ∀ s : S, Nat.card (𝓞 (L s.1.1) ⧸ s.1.2.asIdeal) = Nat.card (𝓞 K₂ ⧸ w.asIdeal) ^ fd K₂ s.1.2 := fun s => by
    rw [card_fd K₂, (hS s.1 s.2).2.2]
  rw [Finset.prod_congr rfl fun s _ => h1 s, Finset.prod_pow_eq_pow_sum, Finset.sum_coe_sort S fun s => fd K₂ s.2] at h
  haveI := w.isMaximal
  exact (Nat.pow_le_pow_iff_right Finite.one_lt_card).1 h

theorem res_deg (hc : AlgebraMapsAgreeOnBase F K₁ K₂ L) {D : ℤ} (hD : ∀ y, D • y ∈ AddSubgroup.closure (prods K₁ K₂ L))
    (i : Fin r) (x : RamanujanSelberg.Pl (L i)) (hx : (D : 𝓞 (L i)) ∉ x.asIdeal) :
    fd K₂ x * fd F (x.under (𝓞 K₂)) = fd K₁ x * fd F (x.under (𝓞 K₁)) ∧
      fd K₂ x * fd F (x.under (𝓞 K₂)) = Nat.lcm (fd F (x.under (𝓞 K₁))) (fd F (x.under (𝓞 K₂))) := by
  let v := (x.under (𝓞 K₂)).under (𝓞 F)
  let Q := Nat.card (𝓞 F ⧸ v.asIdeal)
  haveI : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  haveI := v.isMaximal
  have hQ : 1 < Q := Finite.one_lt_card
  set f₁ := fd F (x.under (𝓞 K₁)) with hf₁
  set f₂ := fd F (x.under (𝓞 K₂)) with hf₂
  have c₁ : Nat.card (𝓞 K₁ ⧸ (x.under (𝓞 K₁)).asIdeal) = Q ^ f₁ := by
    rw [card_fd F, under_comm hc]
  have c₂ : Nat.card (𝓞 K₂ ⧸ (x.under (𝓞 K₂)).asIdeal) = Q ^ f₂ := card_fd F _
  have e₁ : Nat.card (𝓞 (L i) ⧸ x.asIdeal) = Q ^ (fd K₁ x * f₁) := by rw [card_fd K₁, c₁, ← pow_mul, mul_comm]
  have e₂ : Nat.card (𝓞 (L i) ⧸ x.asIdeal) = Q ^ (fd K₂ x * f₂) := by rw [card_fd K₂, c₂, ← pow_mul, mul_comm]
  have heq : fd K₂ x * f₂ = fd K₁ x * f₁ := Nat.pow_right_injective hQ (e₂.symm.trans e₁)
  refine ⟨heq, Nat.dvd_antisymm ?_ (Nat.lcm_dvd (by rw [heq]; exact dvd_mul_left _ _) (dvd_mul_left _ _))⟩
  set l := Nat.lcm f₁ f₂
  haveI := x.isMaximal
  letI := Ideal.Quotient.field x.asIdeal
  haveI : Finite (𝓞 (L i) ⧸ x.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ x.ne_bot
  letI : Fintype (𝓞 (L i) ⧸ x.asIdeal) := Fintype.ofFinite _
  obtain ⟨p, hp⟩ := CharP.exists (𝓞 (L i) ⧸ x.asIdeal)
  obtain ⟨n, hpp, hn⟩ := FiniteField.card (𝓞 (L i) ⧸ x.asIdeal) p
  haveI := Fact.mk hpp
  obtain ⟨t, -, ht⟩ := (Nat.dvd_prime_pow hpp).1 (show Q ∣ p ^ (n : ℕ) by
    rw [← hn, ← Nat.card_eq_fintype_card, e₂]; exact dvd_pow_self _ (Nat.mul_pos (fd_pos _ _) (fd_pos _ _)).ne')
  have hfix : ∀ (E : Type) [Field E] [Finite E] (φ : E →+* 𝓞 (L i) ⧸ x.asIdeal) (f : ℕ), Nat.card E = Q ^ f → f ∣ l →
      ∀ z : E, φ z ^ Q ^ l = φ z := by
    intro E _ _ φ f hE hfl z
    letI : Fintype E := Fintype.ofFinite _
    obtain ⟨k, hk⟩ := hfl
    rw [← map_pow, hk, pow_mul, ← hE, Nat.card_eq_fintype_card, FiniteField.pow_card_pow]
  let σ : (𝓞 (L i) ⧸ x.asIdeal) →+* 𝓞 (L i) ⧸ x.asIdeal := iterateFrobenius _ p (t * l)
  have hσ : ∀ z, σ z = z ^ Q ^ l := fun z => by simp [σ, iterateFrobenius_def, ht, pow_mul]
  let G : AddSubgroup (Res ({⟨i, x⟩} : Finset (Σ i, RamanujanSelberg.Pl (L i)))) :=
    { carrier := {t | σ (t ⟨⟨i, x⟩, Finset.mem_singleton_self _⟩) = t ⟨⟨i, x⟩, Finset.mem_singleton_self _⟩}
      zero_mem' := map_zero σ
      add_mem' := fun {a b} ha hb => (map_add σ _ _).trans (congrArg₂ (· + ·) ha hb)
      neg_mem' := fun {a} ha => (map_neg σ _).trans (congrArg Neg.neg ha) }
  have hG : G = ⊤ := by
    refine res_gen hD _ (fun s hs => by obtain rfl := Finset.mem_singleton.1 hs; exact hx) G fun a c => ?_
    show σ (Ideal.Quotient.mk x.asIdeal _) = Ideal.Quotient.mk x.asIdeal _
    rw [map_mul, map_mul σ, hσ, hσ]
    haveI := (x.under (𝓞 K₁)).isMaximal
    haveI := (x.under (𝓞 K₂)).isMaximal
    letI := Ideal.Quotient.field (x.under (𝓞 K₁)).asIdeal
    letI := Ideal.Quotient.field (x.under (𝓞 K₂)).asIdeal
    haveI : Finite (𝓞 K₁ ⧸ (x.under (𝓞 K₁)).asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ (x.under (𝓞 K₁)).ne_bot
    haveI : Finite (𝓞 K₂ ⧸ (x.under (𝓞 K₂)).asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ (x.under (𝓞 K₂)).ne_bot
    congr 1
    · exact hfix _ (Ideal.quotientMap x.asIdeal (algebraMap (𝓞 K₁) (𝓞 (L i))) le_rfl) f₁ c₁ (Nat.dvd_lcm_left _ _)
        (Ideal.Quotient.mk _ a)
    · exact hfix _ (Ideal.quotientMap x.asIdeal (algebraMap (𝓞 K₂) (𝓞 (L i))) le_rfl) f₂ c₂ (Nat.dvd_lcm_right _ _)
        (Ideal.Quotient.mk _ c)
  have hall : ∀ z : (𝓞 (L i) ⧸ x.asIdeal)ˣ, z ^ (Q ^ l - 1) = 1 := by
    intro z
    have : Function.update (0 : Res ({⟨i, x⟩} : Finset (Σ i, RamanujanSelberg.Pl (L i))))
        ⟨⟨i, x⟩, Finset.mem_singleton_self _⟩ (z : 𝓞 (L i) ⧸ x.asIdeal) ∈ G := by rw [hG]; trivial
    have h2 : (z : 𝓞 (L i) ⧸ x.asIdeal) ^ Q ^ l = z := by
      rw [← hσ]
      simpa [G, Function.update_self] using this
    have h3 : z ^ Q ^ l = z := Units.ext (by simpa using h2)
    refine mul_left_cancel (a := z) ?_
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega)), h3, mul_one]
  have hd := (FiniteField.forall_pow_eq_one_iff _ _).1 hall
  rw [← Nat.card_eq_fintype_card, e₂] at hd
  have h := Nat.gcd_eq_left hd
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at h
  exact Nat.gcd_eq_left_iff_dvd.1 (Nat.pow_right_injective hQ
    (Nat.pred_inj (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)) h))

end ArtinGaloisProofs.e_mackey
