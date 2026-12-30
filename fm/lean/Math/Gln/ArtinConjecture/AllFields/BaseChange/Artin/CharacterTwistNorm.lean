import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
import Gln.ArtinConjecture.AllFields.CharacterSpaces.AdicCompletion
noncomputable section
namespace ArtinAllFields.BaseChange₃.CharacterTwistNorm
open ArtinSoluble Iwasawa IsLocalRing
open Polynomial hiding eval
variable {p : ℕ} [hp : Fact p.Prime] {O R R' A Γ Δ : Type} [CommRing O] [CommRing R] [CommRing R'] [CommRing A] {z : R}

theorem pow_eq_one (h : ∑ i ∈ .range p, z ^ i = 0) : z ^ p = 1 := by rw [← sub_eq_zero, ← geom_sum_mul, h, zero_mul]

theorem pow_pow (h : z ^ p = 1) (i : ℕ) : (z ^ i) ^ p = 1 := by rw [pow_right_comm, h, one_pow]

theorem prod_sub_pow (h : ∑ i ∈ .range p, z ^ i = 0) {k : ℕ} (hk : k.Coprime p) (x a : R) : ∏ i ∈ .range p, (x - (z ^ i) ^ k * a) = x ^ p - a ^ p := by
  have : IsDomain (AdjoinRoot (cyclotomic p ℤ)) := AdjoinRoot.isDomain_of_prime (cyclotomic.irreducible hp.out.pos).prime
  have : CharZero (AdjoinRoot (cyclotomic p ℤ)) :=
    charZero_of_injective_ringHom (AdjoinRoot.of.injective_of_degree_ne_zero (degree_cyclotomic_pos p ℤ hp.out.pos).ne')
  have r : IsPrimitiveRoot (AdjoinRoot.root (cyclotomic p ℤ)) p :=
    (isRoot_cyclotomic_iff_charZero hp.out.pos).1 (map_cyclotomic p (AdjoinRoot.of (cyclotomic p ℤ)) ▸ AdjoinRoot.isRoot_root _)
  have e := congrArg (eval₂RingHom (eval₂RingHom (AdjoinRoot.lift (f := cyclotomic p ℤ) (Int.castRingHom R) z
    (by simpa [cyclotomic_prime, eval₂_finsetSum] using h)) a) x)
    (X_pow_sub_C_eq_prod (α := X) ((r.pow_of_coprime k hk).map_of_injective C_injective) hp.out.pos rfl)
  simp only [map_prod, map_sub, map_pow, map_mul] at e
  simpa [pow_right_comm z k] using e.symm

variable (p) in
theorem exists_norm (f : R[X]) (c : R) : ∃ r, ∀ (R' : Type) [CommRing R'] (g : R →+* R') (z a : R'), ∑ i ∈ .range p, z ^ i = 0 → a ^ p = g c →
    g r = ∏ i ∈ .range p, f.eval₂ g (z ^ i * a) := by
  refine ⟨resultant (X ^ p - Polynomial.C c) f p f.natDegree, fun B _ g z a h e => ?_⟩
  rcases subsingleton_or_nontrivial B with _ | _
  · exact Subsingleton.elim _ _
  have k : ∏ i ∈ .range p, (X - Polynomial.C (z ^ i * a)) = X ^ p - Polynomial.C (g c) := by
    simpa [← e] using prod_sub_pow (p := p) (z := Polynomial.C z) (by simpa using congrArg Polynomial.C h) (Nat.coprime_one_left p) X (Polynomial.C a)
  have l := resultant_prod_left (.range p) (fun i => X - Polynomial.C (z ^ i * a)) (f.map g) f.natDegree
    (by simp only [leadingCoeff_X_sub_C]; simp) natDegree_map_le
  simp only [k, natDegree_X_pow_sub_C, natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ natDegree_map_le, eval_map] at l
  rw [← l, k, ← resultant_map_map]; congr 1; simp

theorem pComplete_of_finite [IsNoetherianRing R] [h : PComplete p R] {g : R →+* R'} (hg : g.Finite) : PComplete p R' :=
  ⟨by simpa [Ideal.map_span] using complete_of_finite h.out hg⟩

variable (p R) in
theorem exists_root [IsNoetherianRing R] [PComplete p R] : ∃ (R' : Type) (_ : CommRing R') (_ : PComplete p R') (g : R →+* R') (z : R'),
    ∑ i ∈ .range p, z ^ i = 0 ∧ Function.Injective g ∧ ∀ a b, g a ∣ g b → a ∣ b := by
  let B := AdjoinRoot.powerBasis' (cyclotomic.monic p R)
  have k (a b : R) : algebraMap R (AdjoinRoot (cyclotomic p R)) a ∣ algebraMap R _ b → a ∣ b := fun ⟨c, e⟩ => by
    nontriviality R
    let i : Fin B.dim := ⟨0, by simpa [B, natDegree_cyclotomic] using hp.out.pos⟩
    have o : B.basis i = 1 := (B.basis_eq_pow i).trans (pow_zero _)
    rw [← Algebra.smul_def, Algebra.algebraMap_eq_smul_one, ← o] at e
    exact ⟨B.basis.repr c i, by simpa [-PowerBasis.coe_basis] using congrArg (B.basis.repr · i) e⟩
  refine ⟨_, _, pComplete_of_finite (RingHom.finite_algebraMap.2 B.finite), _, AdjoinRoot.root (cyclotomic p R), ?_,
    (injective_iff_map_eq_zero _).2 fun a h => zero_dvd_iff.1 (k _ _ (h ▸ dvd_zero _)), k⟩
  simpa using congrArg (AdjoinRoot.mk (cyclotomic p R)) (cyclotomic_prime R p).symm

theorem complete_root [h : PComplete p R] (hz : z ^ p = 1) : ∃ J : Ideal R, IsAdicComplete J R ∧ (p : R) ∈ J ∧ ∀ k : ℕ, z ^ k - 1 ∈ J := by
  refine ⟨.span {(p : R), z - 1}, complete_of_le h.out (Submodule.fg_span (Set.toFinite _)) (Ideal.span_le.2 ?_), Ideal.subset_span (.inl rfl),
    fun k => Ideal.mem_of_dvd _ (sub_one_dvd_pow_sub_one z k) (Ideal.subset_span (.inr rfl))⟩
  obtain ⟨r, e⟩ := exists_add_pow_prime_eq hp.out (z - 1) 1
  rw [sub_add_cancel, hz, one_pow] at e
  rintro _ (rfl | rfl)
  exacts [Ideal.le_radical (Ideal.mem_span_singleton_self _), ⟨p, Ideal.mem_span_singleton.2 ⟨(1 - z) * r, by linear_combination -e⟩⟩]

variable [CommGroup Γ] [CommGroup Δ] {c : Γ →* Multiplicative (ZMod p)}

open Classical in
variable (c z) in
def chrOf : Γ →* Rˣ := if h : z ^ p = 1 then ((AddChar.zmodChar p h).toMonoidHom.comp c).toHomUnits else 1

theorem coe_chrOf (h : z ^ p = 1) (a) : (chrOf z c a : R) = z ^ (c a).toAdd.val := by rw [chrOf, dif_pos h]; rfl

theorem small [PComplete p R] (h : z ^ p = 1) : Pt.Small p (chrOf z c) :=
  (complete_root h).imp fun _ k => ⟨k.1, k.2.1, fun a => coe_chrOf (c := c) h a ▸ k.2.2 _⟩

variable [TopologicalSpace Γ] [TopologicalSpace Δ] [IsFiniteZpModule p Γ] [IsFiniteZpModule p Δ]

section
variable [PComplete p O]

variable (c z) in
def tw (x : Pt O Γ R) : Pt O Γ R := x.twist (chrOf z c)

variable {x : Pt O Γ R}

theorem twist_eq (h : z ^ p = 1) {η : Γ →* Rˣ} (e : ∀ a, (η a : R) = z ^ (c a).toAdd.val) : x.twist η = tw z c x :=
  congrArg _ (MonoidHom.ext fun a => Units.ext ((e a).trans (coe_chrOf h a).symm))

theorem tw_one : tw 1 c x = x := (twist_eq (η := 1) (one_pow _) (by simp)).symm.trans x.twist_one

variable [PComplete p R] [PComplete p R'] (h : z ^ p = 1)
include h

theorem tw_map (g : R →+* R') : (tw z c x).map g = tw (g z) c (x.map g) := by
  have k : g z ^ p = 1 := by rw [← map_pow, h, map_one]
  have e : (Units.map g.toMonoidHom).comp (chrOf z c) = chrOf (g z) c := by ext; simp [coe_chrOf h, coe_chrOf k]
  rw [tw, Pt.twist_map _ _ (small h) (e ▸ small k), e, tw]

theorem tw_pull {φ : Δ →ₜ* Γ} {c' : Δ →* _} (e : ∀ a, c (φ a) = c' a) : (tw z c x).pull φ = tw z c' (x.pull φ) :=
  (Pt.twist_pull _ _ (small h)).trans (twist_eq h fun a => e a ▸ coe_chrOf h _)

theorem tw_pull_one {φ : Δ →ₜ* Γ} (e : ∀ a, c (φ a) = 1) : (tw z c x).pull φ = x.pull φ :=
  (tw_pull h (c' := 1) e).trans ((twist_eq (η := 1) h (by simp)).symm.trans (Pt.twist_one _))

theorem tw_of (a) : tw z c x (of O a) = z ^ (c a).toAdd.val * x (of O a) := by
  rw [← Pt.coe_chr, tw, Pt.chr_twist _ (small h), MonoidHom.mul_apply, Units.val_mul, coe_chrOf h, mul_comm]; rfl

omit h [PComplete p R] in
theorem tw_algebraMap (a) : tw z c x (algebraMap O _ a) = x (algebraMap O _ a) := Pt.twist_algebraMap _ _
end

variable [PComplete p A]

theorem tw_comp [IsCoef p O] [PComplete p R] (h : z ^ p = 1) {y : Pt O Δ (Iwasawa A Γ)} {π : Δ →* Γ}
    (e : ∀ a, ∃ r, y (of O a) = algebraMap A _ r * of A (π a)) (g : Pt A Γ R) : tw z (c.comp π) (y.map g) = y.map (tw z c g) := by
  obtain ⟨J, _, m, k⟩ := complete_root h
  refine Pt.ext_of_sub_mem J m (fun μ => ?_) (MonoidHom.ext fun a => Units.ext ?_)
  · rw [← sub_sub_sub_cancel_right _ _ (g (y μ))]
    exact sub_mem ((y.map g).twist_sub_mem (fun a => by rw [coe_chrOf h]; exact k _) μ) (g.twist_sub_mem (fun a => by rw [coe_chrOf h]; exact k _) _)
  · obtain ⟨r, e⟩ := e a
    simp only [Pt.coe_chr, Pt.map_apply, tw_of h, e, map_mul, tw_algebraMap, MonoidHom.comp_apply]; ring

variable (c) in
def IsTwistNorm (f f₀ : Iwasawa A Γ) : Prop :=
  ∀ (R : Type) [CommRing R] [PComplete p R] (g : Pt A Γ R) (z : R), ∑ i ∈ .range p, z ^ i = 0 → g f₀ = ∏ i ∈ .range p, tw (z ^ i) c g f

variable {f f₀ f' f₀' : Iwasawa A Γ}

theorem IsTwistNorm.mul (h : IsTwistNorm c f f₀) (h' : IsTwistNorm c f' f₀') : IsTwistNorm c (f * f') (f₀ * f₀') := fun R _ _ g z hz => by
  simp only [map_mul, h R g z hz, h' R g z hz, Finset.prod_mul_distrib]

theorem IsTwistNorm.push (h : IsTwistNorm c f f₀) {φ : Γ →ₜ* Δ} {c' : Δ →* _} (e : ∀ a, c' (φ a) = c a) : IsTwistNorm c' (push A φ f) (push A φ f₀) := fun R _ _ g z hz =>
  (h R (g.pull φ) z hz).trans (Finset.prod_congr rfl fun i _ => by rw [← tw_pull (pow_pow (pow_eq_one hz) i) e]; rfl)

theorem isNm_euler_factor (α : A) (a : Γ) : IsTwistNorm c (1 - algebraMap A _ α * of A a)
    (if (c a).toAdd = 0 then (1 - algebraMap A _ α * of A a) ^ p else 1 - (algebraMap A _ α * of A a) ^ p) := fun R _ _ g z hz => by
  simp only [map_sub, map_one, map_mul, tw_algebraMap, tw_of (pow_pow (pow_eq_one hz) _), mul_left_comm (g _)]
  split_ifs with e
  · simp [e]
  · rw [prod_sub_pow hz (ZMod.val_coe_unit_coprime (.mk0 _ e) : (c a).toAdd.val.Coprime p) (k := (c a).toAdd.val)]; simp

variable [CA.IsCNL A]

theorem IsTwistNorm.dvd (h : IsTwistNorm c f f₀) : f ∣ f₀ := by
  obtain ⟨R, _, _, g, z, hz, -, k⟩ := exists_root p (Iwasawa A Γ)
  refine k _ _ ?_
  rw [h R g z hz]
  exact (dvd_of_eq (by rw [pow_zero, tw_one])).trans (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hp.out.pos))

theorem IsTwistNorm.dvd_of_dvd (h : IsTwistNorm c f f₀) (h' : IsTwistNorm c f' f₀') (d : f ∣ f') : f₀ ∣ f₀' := by
  obtain ⟨R, _, _, g, z, hz, -, k⟩ := exists_root p (Iwasawa A Γ)
  refine k _ _ ?_
  rw [h R g z hz, h' R g z hz]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => _root_.map_dvd _ d

theorem IsTwistNorm.associated (h : IsTwistNorm c f f₀) (h' : IsTwistNorm c f' f₀') (d : Associated f f') : Associated f₀ f₀' :=
  AdicCompletionLimits.associated_iff.2 (le_antisymm (Ideal.span_singleton_le_span_singleton.2 (h'.dvd_of_dvd h d.symm.dvd))
    (Ideal.span_singleton_le_span_singleton.2 (h.dvd_of_dvd h' d.dvd)))

include p in
theorem mem_subring {ν : Δ →ₜ* Γ} (U : OpenSubgroup Γ) (hν : ∀ a ∈ U, ∃ b, ν b = a) (B : Subring (Iwasawa A Γ)) (h : ∀ μ, push A ν μ ∈ B)
    (h' : ∀ a, of A a ∈ B) (f) : f ∈ B := by
  classical
  have := IsFiniteZpModule.isTopologicalGroup (p := p) (G := Γ)
  have := IsFiniteZpModule.compactSpace (p := p) (G := Γ)
  have := Fintype.ofFinite (Γ ⧸ U.toSubgroup)
  have le : (maximalIdeal _).map (push A ν).toRingHom ≤ maximalIdeal _ :=
    Ideal.map_le_iff_le_comap.2 fun a m u => m (IsUnit.of_map (push A ν) a u)
  obtain ⟨k, rfl⟩ := PointAux.nakayama (push A ν).toRingHom (maximalIdeal _)
    (complete_of_le (J := maximalIdeal _) inferInstance (IsNoetherian.noetherian _) (le.trans Ideal.le_radical)).toIsHausdorff
    (fun i : Γ ⧸ U.toSubgroup => of A i.out) (fun b => ⟨fun i => algebraMap A _ ((proj U b).coeff i), by
      refine ((ker_proj (A := A) U).trans_le (Ideal.span_le.2 ?_)) ?_
      · rintro _ ⟨_, m, rfl⟩
        obtain ⟨b, rfl⟩ := hν _ m
        simpa using Ideal.mem_map_of_mem (push A ν).toRingHom (I := maximalIdeal _) (x := of A b - 1) fun u => by simpa using u.map (aug A Δ)
      · rw [RingHom.mem_ker, map_sub, sub_eq_zero]
        ext i
        simp [Finsupp.single_apply]⟩) f
  exact sum_mem fun i _ => mul_mem (h _) (h' _)

theorem IsTwistNorm.mem_range (h : IsTwistNorm c f f₀) {ν : Δ →ₜ* Γ} (hν : ∀ a, c a = 1 ↔ ∃ b, ν b = a) (hc : ∃ γ, c γ ≠ 1) : f₀ ∈ (Iwasawa.push A ν).range := by
  have card : Nat.card (Multiplicative (ZMod p)) = p := Nat.card_zmod p
  have : IsFiniteZpModule p (Multiplicative (ZMod p)) := .of_isPGroup (.of_card (n := 1) (by rw [card, pow_one]))
  obtain ⟨γ, one⟩ : ∃ γ, c γ = .ofAdd 1 := hc.elim fun γ h => (mem_powers_of_prime_card card h (g' := .ofAdd 1)).elim fun k e => ⟨γ ^ k, (map_pow _ _ _).trans e⟩
  have hγ : c γ ≠ 1 := by simp [one]
  obtain ⟨f, rfl⟩ := mem_subring ⟨c.ker, (isOpen_discrete {1}).preimage (IsFiniteZpModule.continuous c)⟩ (fun a => (hν a).1)
    (eval₂RingHom (Iwasawa.push A ν).toRingHom (of A γ)).range (fun μ => ⟨Polynomial.C μ, by simp⟩) (fun a => by
      obtain ⟨k, e⟩ := mem_powers_of_prime_card card hγ (g' := c a)
      obtain ⟨b, e⟩ := (hν (a / γ ^ k)).1 (by simp [← e])
      exact ⟨Polynomial.C (of A b) * X ^ k, by simp [← eq_div_iff_mul_eq'.1 e]⟩) f
  obtain ⟨b, e⟩ := (hν (γ ^ p)).1 (by simpa only [card, map_pow] using pow_card_eq_one' (x := c γ))
  obtain ⟨r, hr⟩ := exists_norm p f (of A b)
  obtain ⟨R, _, _, g, z, hz, inj, -⟩ := exists_root p (Iwasawa A Γ)
  refine ⟨r, inj ((hr R (Pt.pull g ν) z (g (of A γ)) hz (by simp [Pt.pull_apply, e])).trans ((h R g z hz).trans (Finset.prod_congr rfl fun i _ => ?_)).symm)⟩
  have k := pow_pow (pow_eq_one hz) i
  rw [coe_eval₂RingHom, hom_eval₂, tw_of k, one, toAdd_ofAdd, ZMod.val_one, pow_one, ← tw_pull_one k fun a => (hν _).2 ⟨a, rfl⟩]; rfl

end ArtinAllFields.BaseChange₃.CharacterTwistNorm
