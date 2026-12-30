import Gln.ArtinConjecture.AllFieldsProofs.EveryField.KoszulRegularity.Projectivity
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.KoszulRegularity.LaurentRegular
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.KoszulCohomologyAnnihilator
open ArtinAllFields ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFieldsProofs.DiamondOperatorTwists Finset Function
variable {p N : ℕ} [Fact p.Prime] {K R ι : Type} [Fintype ι] [Field K] [NumberField K] [CommRing R]
variable {g : ι → Gen K} {η : ι → Polynomial R} {I : Ideal R}
variable (η) in
def laurentOneAddEta (q : ι × Fin N) : TorusLaurentRing N R (ι := ι) := 1 + Polynomial.aeval (AddMonoidAlgebra.single (Pi.single q 1) 1 - 1) (η q.1)

variable (p g η) in
def cA (a : DiamondGroup₂ p N g) : Tor (K := K) N R := ∏ q : ι × Fin N, cc p N g η q ^ (a.toAdd q).val

theorem eq_of_modEq {M : Type} [Monoid M] {b : M} {o : ℕ} (hb : b ^ o = 1) {m n : ℕ} (e : m % o = n % o) : b ^ m = b ^ n := by
  rw [pow_eq_pow_mod m hb, e, ← pow_eq_pow_mod n hb]

variable (h : IsChart p g η I)
include h

theorem laurentAction_single (q : ι × Fin N) :
    laurentAction h (AddMonoidAlgebra.single (Pi.single q 1) 1 : TorusLaurentRing N R (ι := ι)) = alg h (MonoidAlgebra.of R _ (xx g q)) := by
  rw [laurentAction, AlgHom.comp_apply, AddMonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply, xpow_single_eq_xx]

def diamondRelations : Submodule R (ChartLevelModule p N R g) := ⨆ q : ι × Fin N, LinearMap.range (alg h (DD N R g q - TwistedDiamondValue N g η q))

theorem alg_mem_diamondRelations {b : Tor (K := K) N R} (hb : b ∈ Ideal.span (Set.range fun q => DD N R g q - TwistedDiamondValue N g η q)) (x : ChartLevelModule p N R g) :
    alg h b x ∈ diamondRelations h := by
  induction hb using Submodule.span_induction generalizing x with
  | mem b hb =>
    obtain ⟨q, rfl⟩ := hb
    exact Submodule.mem_iSup_of_mem q ⟨x, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem (ha x) (hb x)
  | smul c b _ hb => rw [smul_eq_mul, mul_comm, map_mul, Module.End.mul_apply]; exact hb _

theorem alg_twistedDiamond_eq_laurentAction (q : ι × Fin N) : alg h (TwistedDiamondValue N g η q) = laurentAction h (laurentOneAddEta η q) := by
  rw [laurentOneAddEta, TwistedDiamondValue, map_add, map_one, map_add, map_one, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,
    map_sub, map_sub, map_one, map_one, laurentAction_single]

theorem exists_avg : ∃ a0 : Module.End R (ChartLevelModule p N R g), (∀ c v, a0 (laurentAction h c v) = laurentAction h c (a0 v)) ∧
    (∀ v ∈ diamondRelations h, a0 v = 0) ∧ ∀ v, a0 v - v ∈ diamondRelations h := by
  obtain ⟨-, ψ, ψc, ψs⟩ := exists_proj (N := N) h
  refine ⟨∑ a : DiamondGroup₂ p N g, ψ * alg h (cA p g η a), fun c v => ?_, fun v hv => ?_, fun v => ?_⟩
  · simp only [LinearMap.sum_apply, Module.End.mul_apply, map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← ψc]
    congr 1
    rw [laurentAction, AlgHom.comp_apply, ← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
  · suffices key : ∀ q, (∑ a : DiamondGroup₂ p N g, ψ * alg h (cA p g η a)) * alg h (DD N R g q - TwistedDiamondValue N g η q) = 0 by
      have le : diamondRelations h ≤ LinearMap.ker (∑ a : DiamondGroup₂ p N g, ψ * alg h (cA p g η a)) :=
        iSup_le fun q => LinearMap.range_le_ker_iff.2 (key q)
      exact LinearMap.mem_ker.1 (le hv)
    intro q
    let Kr : Ideal (Tor (K := K) N R) := RingHom.ker (alg (N := N) h).toRingHom
    have toQ : ∀ {a b : Tor (K := K) N R}, Ideal.Quotient.mk Kr a = Ideal.Quotient.mk Kr b → alg h a = alg h b := fun {a b} e =>
      sub_eq_zero.1 (by rw [← map_sub]; exact Ideal.Quotient.eq.1 e)
    have pos : 0 < ord p g q.1 := pow_pos (Fact.out (p := p.Prime)).pos _
    have ee : DD N R g q - TwistedDiamondValue N g η q = TwistedDiamondValue N g η q * (cc p N g η q - 1) := by
      rw [cc, mul_sub, mul_left_comm, ← pow_succ', Nat.sub_add_cancel pos, twistedDiamondValue_pow_ord h, mul_one, mul_one]
    have c1 : ∀ r : ι × Fin N, Ideal.Quotient.mk Kr (cc p N g η r) ^ ord p g r.1 = 1 := fun r => by
      rw [← map_pow, ← map_one (Ideal.Quotient.mk Kr), Ideal.Quotient.eq]
      show alg h _ = 0
      rw [cc, mul_pow, ← pow_mul, mul_comm (_ - 1), pow_mul, twistedDiamondValue_pow_ord h, one_pow, mul_one, map_sub, alg_diamond_pow_ord h, map_one, sub_self]
    let e0 : DiamondGroup₂ p N g := Multiplicative.ofAdd (Pi.single q 1)
    have step : ∀ a : DiamondGroup₂ p N g, alg h (cA p g η (a * e0)) = alg h (cA p g η a * cc p N g η q) := fun a => toQ <| by
      simp only [cA, map_mul, map_prod]
      rw [← mul_prod_erase _ _ (mem_univ q), ← mul_prod_erase _ _ (mem_univ q), mul_assoc]
      rw [map_pow, map_pow, toAdd_mul, Pi.add_apply, toAdd_ofAdd, Pi.single_eq_same, sum_pow_ext (c1 q), ZMod.val_one_eq_one_mod,
        ← pow_eq_pow_mod 1 (c1 q), pow_one, mul_assoc]
      congr 1
      rw [mul_comm]
      congr 1
      refine prod_congr rfl fun r hr => ?_
      rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase hr), add_zero]
    rw [sum_mul]
    have : ∀ a, ψ * alg h (cA p g η a) * alg h (DD N R g q - TwistedDiamondValue N g η q) =
        (ψ * alg h (TwistedDiamondValue N g η q * cA p g η (a * e0))) - ψ * alg h (TwistedDiamondValue N g η q * cA p g η a) := fun a => by
      rw [← mul_sub, mul_assoc, map_mul, map_mul, step, ← map_mul, ← map_mul, ← map_mul, ← map_sub, ee]
      congr 2
      ring
    simp only [this, sum_sub_distrib]
    rw [sub_eq_zero]
    exact Equiv.sum_comp (Equiv.mulRight e0) (fun a => ψ * alg h (TwistedDiamondValue N g η q * cA p g η a))
  · rw [LinearMap.sum_apply, ← Equiv.sum_comp (Equiv.inv (DiamondGroup₂ p N g)) (fun a => (ψ * alg h (cA p g η a)) v)]
    nth_rewrite 2 [← ψs v]
    rw [← sum_sub_distrib]
    refine sum_mem fun a _ => ?_
    let e : Tor (K := K) N R := ∏ q : ι × Fin N, (TwistedDiamondValue N g η q ^ (ord p g q.1 - 1)) ^ (a⁻¹.toAdd q).val
    let eL : TorusLaurentRing N R (ι := ι) := ∏ q : ι × Fin N, (laurentOneAddEta η q ^ (ord p g q.1 - 1)) ^ (a⁻¹.toAdd q).val
    have ec : cA p g η a⁻¹ = e * MonoidAlgebra.of R _ (ta g fun q => (a⁻¹.toAdd q).val) := by
      rw [cA, ta, map_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun q _ => ?_
      rw [cc, mul_pow, map_pow, mul_comm]; rfl
    have eC : ∀ x, ψ (alg h e x) = alg h e (ψ x) := fun x => by
      have : ∀ y, alg h e y = laurentAction h eL y := by
        suffices alg h e = laurentAction h eL by intro y; rw [this]
        simp only [e, eL, laurentAction, AlgHom.comp_apply, map_prod, map_pow]
        refine congrArg _ (prod_congr rfl fun q _ => ?_)
        congr 2
        simp only [laurentOneAddEta, TwistedDiamondValue, map_add, map_one, ← Polynomial.aeval_algHom_apply, map_sub, AddMonoidAlgebra.lift_single, one_smul,
          MonoidHom.comp_apply, xpow_single_eq_xx]
      rw [this, ψc, this]
    rw [Equiv.inv_apply, Module.End.mul_apply, ec, map_mul, Module.End.mul_apply, eC, ← LinearMap.sub_apply, ← map_sub]
    refine alg_mem_diamondRelations h ?_ _
    rw [← Ideal.Quotient.eq, ta, map_prod, map_prod, map_prod]
    refine prod_congr rfl fun q _ => ?_
    rw [map_pow, show (MonoidAlgebra.of R _ (tt g q ^ (a.toAdd q).val) : Tor (K := K) N R) = DD N R g q ^ (a.toAdd q).val from map_pow _ _ _,
      map_pow, map_pow, show Ideal.Quotient.mk _ (DD N R g q) = Ideal.Quotient.mk (Ideal.span (Set.range fun q => DD N R g q - TwistedDiamondValue N g η q))
        (TwistedDiamondValue N g η q) from Ideal.Quotient.eq.2 (Ideal.subset_span ⟨q, rfl⟩), ← pow_mul, ← map_pow, ← map_pow]
    congr 1
    refine eq_of_modEq (twistedDiamondValue_pow_ord h q) ?_
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Nat.cast_sub (pow_pos (Fact.out (p := p.Prime)).pos _), ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ZMod.natCast_self, Nat.cast_one, toAdd_inv, Pi.neg_apply]
    ring

def span' (v : ι × Fin N → R) (t : Finset (ι × Fin N)) : Submodule R (ChartLevelModule p N R g) :=
  diamondRelations h ⊔ ⨆ b ∈ t, LinearMap.range (laurentAction h (lu v b))

theorem exists_order_regular_chartLevelModule (v : ι × Fin N → R) : ∃ l : List (ι × Fin N), l.Nodup ∧ (∀ a, a ∈ l) ∧
    ∀ pre a post, l = pre ++ a :: post → ∀ x, laurentAction h (lu v a) x ∈ span' h v pre.toFinset → x ∈ span' h v pre.toFinset := by
  obtain ⟨l, l1, l2, l3⟩ := exists_order v
  refine ⟨l, l1, l2, fun pre a post e x hx => ?_⟩
  have nz := l3 pre a post e
  obtain ⟨⟨Z, s, π, πs, sc, πc⟩, -⟩ := exists_proj (N := N) h
  obtain ⟨a0, a0c, a0r, a0d⟩ := exists_avg (N := N) h
  let J : Ideal (TorusLaurentRing N R (ι := ι)) := Ideal.span (lu v '' (pre.toFinset : Set (ι × Fin N)))
  let S : Submodule R (ChartLevelModule p N R g) := ⨆ b ∈ pre.toFinset, LinearMap.range (laurentAction h (lu v b))
  have inS : ∀ c ∈ J, ∀ y, laurentAction h c y ∈ S := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨b, hb, rfl⟩ := hc
      exact fun y => Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem (by simpa using hb) ⟨y, rfl⟩)
    | zero => simp
    | add c d _ _ hc hd => intro y; rw [map_add, LinearMap.add_apply]; exact add_mem (hc y) (hd y)
    | smul d c _ hc => intro y; rw [smul_eq_mul, mul_comm, map_mul, Module.End.mul_apply]; exact hc _
  have coordJ : ∀ y ∈ S, ∀ z, s y z ∈ J := by
    intro y hy
    have : S ≤ Submodule.comap s ⟨⟨⟨{f | ∀ z, f z ∈ J}, fun hf hg z => by simpa using add_mem (hf z) (hg z)⟩, fun z => by simp⟩,
        fun r f hf z => by simpa [Algebra.smul_def] using J.mul_mem_left (algebraMap R _ r) (hf z)⟩ := by
      refine iSup_le fun b => iSup_le fun hb => ?_
      rintro _ ⟨w, rfl⟩ z
      rw [sc, Finsupp.smul_apply, smul_eq_mul]
      exact J.mul_mem_right _ (Ideal.subset_span ⟨b, by simpa using hb, rfl⟩)
    exact this hy
  have ofCoord : ∀ f : Z →₀ TorusLaurentRing N R (ι := ι), (∀ z, f z ∈ J) → π f ∈ S := fun f hf => by
    rw [← f.sum_single, map_finsuppSum]
    refine sum_mem fun z _ => ?_
    show π (Finsupp.single z (f z)) ∈ S
    rw [← Finsupp.smul_single_one, πc]
    exact inS _ (hf z) _
  obtain ⟨r0, hr0, y, hy, ey⟩ := Submodule.mem_sup.1 hx
  have mapS : ∀ y ∈ S, a0 y ∈ S := by
    intro y hy
    have : S ≤ S.comap a0 := iSup_le fun b => iSup_le fun hb => by
      rintro _ ⟨w, rfl⟩
      show a0 _ ∈ S
      rw [a0c]
      exact Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem hb ⟨_, rfl⟩)
    exact this hy
  have h1 : laurentAction h (lu v a) (a0 x) ∈ S := by
    rw [← a0c, ← ey, map_add, a0r _ hr0, zero_add]
    exact mapS y hy
  have h2 : a0 x ∈ S := by
    rw [← πs (a0 x)]
    refine ofCoord _ fun z => nz _ ?_
    have := coordJ _ h1 z
    rwa [sc, Finsupp.smul_apply, smul_eq_mul] at this
  have : x = a0 x - (a0 x - x) := (sub_sub_cancel _ _).symm
  rw [this]
  exact sub_mem (Submodule.mem_sup_right h2) (Submodule.mem_sup_left (a0d x))

end ArtinAllFieldsProofs.KoszulCohomologyAnnihilator
