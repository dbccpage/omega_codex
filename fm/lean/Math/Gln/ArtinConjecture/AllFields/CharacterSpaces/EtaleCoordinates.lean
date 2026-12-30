import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk.Basic
noncomputable section
namespace ArtinAllFields.Sheet
open ArtinSoluble IsLocalRing Function
variable {p : ℕ} {A B R S ι κ : Type} [CommRing A] [CommRing B] [CommRing R] [CommRing S]

structure IsDer (z : A →+* R) (D : A → R) : Prop where
  add : ∀ a b, D (a + b) = D a + D b
  mul : ∀ a b, D (a * b) = z a * D b + z b * D a

namespace IsDer
variable {z : A →+* R} {D : A → R}
theorem zero (h : IsDer z D) : D 0 = 0 := by simpa using h.add 0 0
theorem one (h : IsDer z D) : D 1 = 0 := by simpa using h.mul 1 1
theorem sub (h : IsDer z D) (a b) : D (a - b) = D a - D b := map_sub (AddMonoidHom.mk' D h.add) a b
theorem natCast (h : IsDer z D) (n : ℕ) : D n = 0 := by induction n <;> simp [h.zero, h.add, h.one, *]
theorem map (h : IsDer z D) (g : R →+* S) : IsDer (g.comp z) (g ∘ D) := ⟨by simp [h.add], by simp [h.mul]⟩
theorem iff [Algebra A R] : IsDer (algebraMap A R) D ↔ ∃ d : Derivation ℤ A R, ⇑d = D := by
  refine ⟨fun h => ⟨.mk' (AddMonoidHom.mk' D h.add).toIntLinearMap fun a b => by simpa [Algebra.smul_def] using h.mul a b, rfl⟩, ?_⟩
  rintro ⟨d, rfl⟩
  exact ⟨by simp, by simp [Algebra.smul_def]⟩

theorem extend [PComplete p R] {f : B →+* A} (hf : PEtale p f) {D : B → R} (h : IsDer (z.comp f) D) :
    ∃! D', IsDer z D' ∧ ∀ b, D' (f b) = D b := by
  algebraize [f, z, z.comp f]
  have : IsAdicComplete (Ideal.span {(p : A)}) R := (IsAdicComplete.map_algebraMap_iff (S := R) _ _).1 <| by
    simpa [Ideal.map_span] using (‹PComplete p R›).out
  obtain ⟨d, rfl⟩ := iff.1 h
  obtain ⟨d', e, u⟩ := PEtale.derivation (B := A) hf d
  refine ⟨d', ⟨iff.2 ⟨_, rfl⟩, e⟩, fun D' k => ?_⟩
  obtain ⟨c, rfl⟩ := iff.1 k.1
  rw [u c k.2]
end IsDer

theorem pEtale_of_sq {f : A →+* B} (h : ∀ (R S : Type) [CommRing R] [CommRing S] (π : R →+* S), Surjective π →
    (∀ a b, π a = 0 → π b = 0 → a * b = 0) → IsNilpotent (p : R) →
    ∀ (a : A →+* R) (b : B →+* S), b.comp f = π.comp a → ∃! g : B →+* R, g.comp f = a ∧ π.comp g = b) : PEtale p f := by
  rintro R S _ _ π su ⟨n, hn⟩
  replace hn : RingHom.ker π ^ (n + 1) = ⊥ := by rw [pow_succ, hn, zero_mul]; rfl
  induction n generalizing R with
  | zero => exact h R S π su fun a b ha _ => by rw [Ideal.mem_bot.1 (hn.le (by simpa using ha : a ∈ _)), zero_mul]
  | succ n ih =>
    intro pn a b e
    have le : RingHom.ker π ^ (n + 1) ≤ RingHom.ker π := Ideal.pow_le_self n.succ_ne_zero
    let q := Ideal.Quotient.mk (RingHom.ker π ^ (n + 1))
    obtain ⟨c, ⟨h₁, rfl⟩, u⟩ := ih _ (Ideal.Quotient.lift _ π le) (Ideal.Quotient.lift_surjective_of_surjective _ le su)
      (by rw [Ideal.ker_quotient_lift, ← Ideal.map_pow, Ideal.map_quotient_self]) (by simpa using pn.map q) (q.comp a) b e
    obtain ⟨g, ⟨h₂, rfl⟩, v⟩ := h _ _ q Ideal.Quotient.mk_surjective (fun a b ha hb => hn.le (x := a * b) <| by
      rw [pow_succ]; exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.1 ha) (le (Ideal.Quotient.eq_zero_iff_mem.1 hb))) pn a c h₁
    exact ⟨g, ⟨h₂, rfl⟩, fun g' k => v g' ⟨k.1, u _ ⟨congrArg q.comp k.1, k.2⟩⟩⟩

abbrev ev (u : ι → A) : MvPolynomial ι ℤ →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A) u
theorem ev_eq (a : MvPolynomial ι ℤ →+* A) : ev (fun i => a (.X i)) = a := MvPolynomial.ringHom_ext (by simp) (by simp)
theorem comp_ev (g : A →+* B) (u : ι → A) : g.comp (ev u) = ev fun i => g (u i) := MvPolynomial.ringHom_ext (by simp) (by simp)
theorem ev_inj {u v : ι → A} : ev u = ev v ↔ ∀ i, u i = v i :=
  ⟨fun h i => by simpa using congr($h (.X i)), fun h => congrArg ev (funext h)⟩

variable (p) in
structure IsCoord (u : ι → A) : Prop where
  out : PEtale p (ev u)

namespace IsCoord
variable {u : ι → A}

theorem of_sq (h : ∀ (R S : Type) [CommRing R] [CommRing S] (π : R →+* S), Surjective π →
    (∀ a b, π a = 0 → π b = 0 → a * b = 0) → IsNilpotent (p : R) →
    ∀ (v : ι → R) (b : A →+* S), (∀ i, b (u i) = π (v i)) → ∃! g : A →+* R, (∀ i, g (u i) = v i) ∧ π.comp g = b) : IsCoord p u := by
  refine ⟨pEtale_of_sq fun R S _ _ π su sq pn a b => ?_⟩
  rw [← ev_eq a]
  simp only [comp_ev, ev_inj]
  exact h R S π su sq pn _ b

theorem sq (h : IsCoord p u) {π : R →+* S} (su : Surjective π) (sq : ∀ a b, π a = 0 → π b = 0 → a * b = 0) (pn : IsNilpotent (p : R))
    (v : ι → R) (b : A →+* S) : (∀ i, b (u i) = π (v i)) → ∃! g : A →+* R, (∀ i, g (u i) = v i) ∧ π.comp g = b := by
  simpa only [comp_ev, ev_inj] using h.out R S π su ⟨2, by rw [pow_two]; exact le_bot_iff.1 (Ideal.mul_le.2 fun a ha b hb => sq a b ha hb)⟩ pn (ev v) b

theorem lift (h : IsCoord p u) {K : Type} [Field K] [CharP K p] [CA.IsCNL R] {π : R →+* K} (su : Surjective π)
    (v : ι → R) (b : A →+* K) : (∀ i, b (u i) = π (v i)) → ∃! g : A →+* R, (∀ i, g (u i) = v i) ∧ π.comp g = b := by
  simpa only [comp_ev, ev_inj] using Stalk.lift h.out su (ev v) b

theorem comp (h : IsCoord p u) {f : A →+* B} (hf : PEtale p f) : IsCoord p fun i => f (u i) := ⟨comp_ev f u ▸ hf.comp h.out⟩

theorem reindex (h : IsCoord p u) (e : κ ≃ ι) {v : κ → A} (hv : ∀ i, u (e i) = v i) : IsCoord p v := .of_sq fun R S _ _ π su sq pn w b => by
  simpa only [e.surjective.forall, hv, comp_apply, e.symm_apply_apply] using h.sq su sq pn (w ∘ e.symm) b

theorem quotient {f : κ → A} (h : IsCoord p (Sum.elim f u)) {q : A →+* B} (hq : Surjective q) (hk : RingHom.ker q = .span (.range f)) :
    IsCoord p fun i => q (u i) := .of_sq fun R S _ _ π su sq pn v b e => by
  have z (i) : q (f i) = 0 := hk.ge (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨g, ⟨h₁, h₂⟩, k⟩ := h.sq su sq pn (Sum.elim 0 v) (b.comp q) (by simp [z, e])
  obtain ⟨g, rfl⟩ : ∃ g' : B →+* R, g'.comp q = g := ⟨_, q.liftOfRightInverse_comp _ (rightInverse_surjInv hq)
    ⟨g, hk.trans_le (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => h₁ (.inl i)))⟩⟩
  exact ⟨g, ⟨fun i => h₁ (.inr i), (RingHom.cancel_right hq).1 h₂⟩, fun g' m =>
    (RingHom.cancel_right hq).1 (k _ ⟨by simp [z, m.1], by rw [← m.2]; rfl⟩)⟩

theorem der (h : IsCoord p u) [PComplete p R] (z : A →+* R) (v : ι → R) : ∃! D, IsDer z D ∧ ∀ i, D (u i) = v i := by
  let := (z.comp (ev u)).toAlgebra
  obtain ⟨d, hd, e⟩ : ∃ d, IsDer (z.comp (ev u)) d ∧ ∀ i, d (.X i) = v i :=
    ⟨MvPolynomial.mkDerivation ℤ v, ⟨by simp, fun a b => Derivation.leibniz _ a b⟩, MvPolynomial.mkDerivation_X _ _⟩
  obtain ⟨D, ⟨h₁, h₂⟩, k⟩ := hd.extend h.out
  refine ⟨D, ⟨h₁, fun i => by simpa [e] using h₂ (.X i)⟩, fun D' m => k D' ⟨m.1, fun P => ?_⟩⟩
  induction P using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨a, b, rfl⟩ : ∃ b c : ℕ, a = b - c := ⟨a.toNat, (-a).toNat, by omega⟩
    simp only [map_sub, map_natCast, m.1.sub, hd.sub, m.1.natCast, hd.natCast]
  | add a b ha hb => rw [map_add, m.1.add, hd.add, ha, hb]
  | mul_X a i ha => rw [map_mul, m.1.mul, hd.mul, ha]; simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', e, m.2]

theorem of_der (h : IsCoord p u) {v : κ → A}
    (k : ∀ (R : Type) [CommRing R] [PComplete p R] (z : A →+* R) (w : κ → R), ∃! D, IsDer z D ∧ ∀ i, D (v i) = w i) : IsCoord p v :=
  .of_sq fun R S _ _ π su sq pn w b e => by
    have := PComplete.of_isNilpotent pn
    have : PComplete p S := .of_isNilpotent (by simpa using pn.map π)
    obtain ⟨g, ⟨-, rfl⟩, -⟩ := h.sq su sq pn (fun i => surjInv su (b (u i))) b fun i => (surjInv_eq su _).symm
    obtain ⟨D, ⟨hD, hv⟩, uq⟩ := k R g fun i => w i - g (v i)
    have z : ∀ a, π (D a) = 0 := congrFun ((k S (π.comp g) 0).unique (y₂ := 0) ⟨hD.map π, by simp [hv, ← e]⟩ ⟨⟨by simp, by simp⟩, fun _ => rfl⟩)
    refine ⟨⟨⟨⟨fun a => g a + D a, by simp [hD.one]⟩, fun a b => ?_⟩, by simp [hD.zero], fun a b => ?_⟩, ⟨by simp [hv], RingHom.ext (by simp [z])⟩,
      fun g' m => ?_⟩
    · simp only [map_mul, hD.mul]; linear_combination -sq _ _ (z a) (z b)
    · simp only [map_add, hD.add]; ring
    · have z' (a) : π (g' a - g a) = 0 := by rw [map_sub, sub_eq_zero]; exact congr($(m.2) a)
      obtain rfl := uq (fun a => g' a - g a) ⟨⟨fun a b => by simp only [map_add]; ring,
        fun a b => by simp only [map_mul]; linear_combination sq _ _ (z' a) (z' b)⟩, by simp [m.1]⟩
      ext; simp

theorem exists_extend [IsLocalRing A] [PComplete p A] [Fintype ι] [Fintype κ] {κ' : Type} [Fintype κ'] (h : IsCoord p u) {f : κ → A} {e : κ' → A}
    (hf : ∀ i, f i ∈ maximalIdeal A) (he : ∀ i, e i ∈ Ideal.span (.range f)) (card : Fintype.card κ = Fintype.card κ')
    (ind : ∀ c : κ' → ResidueField A, (∀ D, IsDer (residue A) D → ∑ i, c i * D (e i) = 0) → ∀ i, c i = 0) :
    ∃ (m : ℕ) (y : Fin m → A), m + Fintype.card κ = Fintype.card ι ∧ IsCoord p (Sum.elim f y) := by
  classical
  have : PComplete p (ResidueField A) := .of_isNilpotent ⟨1, by simpa using (residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p A)⟩
  choose d hd du using fun j => (h.der (.id A) (Pi.single j 1)).exists
  have sum {R : Type} [CommRing R] (z : A →+* R) (w : ι → R) : IsDer z fun a => ∑ j, z (d j a) * w j :=
    ⟨by simp [(hd _).add, add_mul, Finset.sum_add_distrib], by simp [(hd _).mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]⟩
  have chain {R : Type} [CommRing R] [PComplete p R] {z : A →+* R} {D} (hD : IsDer z D) : ∀ a, D a = ∑ j, z (d j a) * D (u j) :=
    congrFun ((h.der z (D ∘ u)).unique ⟨hD, fun _ => rfl⟩ ⟨sum z _, by simp [du, Pi.single_apply]⟩)
  let gr (a : A) (j : ι) : ResidueField A := residue A (d j a)
  let V := Submodule.span (ResidueField A) (.range (gr ∘ f))
  have li : LinearIndependent (ResidueField A) (gr ∘ e) := Fintype.linearIndependent_iff.2 fun c hc => ind c fun D hD => by
    simp only [chain hD (e _), Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_mul]
    exact mul_eq_zero_of_left (by simpa using congrFun hc j) _
  have mem : ∀ a ∈ Ideal.span (.range f), gr a ∈ V := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact Submodule.subset_span ⟨i, rfl⟩
    | zero => convert V.zero_mem; ext j; simp [gr, (hd j).zero]
    | add a b _ _ ha hb => convert V.add_mem ha hb using 1; ext j; simp [gr, (hd j).add]
    | smul c a m ha =>
      convert V.smul_mem (residue A c) ha using 1; ext j
      simp [gr, (hd j).mul, (residue_eq_zero_iff a).2 (Ideal.span_le.2 (Set.range_subset_iff.2 hf) m)]
  have rk : Module.finrank (ResidueField A) V = Fintype.card κ := (finrank_range_le_card _).antisymm <| by
    rw [card, ← finrank_span_eq_card li]
    exact Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => mem _ (he i)))
  have top : Submodule.span (ResidueField A) (.range (V.mkQ ∘ gr ∘ u)) = ⊤ := by
    have : gr ∘ u = Pi.basisFun (ResidueField A) ι := by ext i j; simp [gr, du, Pi.single_apply, eq_comm]
    rw [Set.range_comp, ← Submodule.map_span, this, Module.Basis.span_eq, Submodule.map_top, Submodule.range_mkQ]
  obtain ⟨m, hm, b, hb, sp, -⟩ : ∃ m, m + Fintype.card κ = Fintype.card ι ∧ ∃ b : Fin m → _ ⧸ V, (∀ i, b i ∈ Set.range (V.mkQ ∘ gr ∘ u)) ∧
      Submodule.span (ResidueField A) (.range b) = .span _ (.range (V.mkQ ∘ gr ∘ u)) ∧ LinearIndependent (ResidueField A) b := by
    refine ⟨_, ?_, Submodule.exists_fun_fin_finrank_span_eq _ _⟩
    rw [top, finrank_top, ← rk, V.finrank_quotient_add_finrank]; simp
  choose k hk using hb
  let s : ι ≃ κ ⊕ Fin m := Fintype.equivOfCardEq (by simp; omega)
  let v := Sum.elim f (u ∘ k) ∘ s
  let J : Matrix ι ι A := .of fun i j => d j (v i)
  have hJ : IsUnit J := by
    rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff (residue A), RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.vecMul_surjective_iff_isUnit, ← Matrix.coe_vecMulLinear, ← LinearMap.range_eq_top, range_vecMulLinear]
    change Submodule.span _ (.range ((gr ∘ Sum.elim f (u ∘ k)) ∘ s)) = ⊤
    rw [s.surjective.range_comp, Sum.comp_elim, Set.Sum.elim_range, Submodule.span_union, ← Submodule.map_mkQ_eq_top, Submodule.map_span,
      ← Set.range_comp]
    rw [top, ← funext hk] at sp
    exact sp
  refine ⟨m, u ∘ k, hm, (h.of_der (v := v) fun R _ _ z w => ?_).reindex s.symm (by simp only [v, comp_apply, s.apply_symm_apply, implies_true])⟩
  have hz := hJ.map z.mapMatrix
  obtain ⟨c, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hz w
  refine ⟨_, ⟨sum z c, fun i => rfl⟩, fun D hD => ?_⟩
  obtain rfl : D ∘ u = c := Matrix.mulVec_injective_of_isUnit hz (funext fun i => (chain hD.1 _).symm.trans (hD.2 i))
  exact funext (chain hD.1)

theorem tanDim_eq [Fintype ι] (h : IsCoord p u) {K : Type} [Field K] [CharP K p] (z : A →+* K) : tanDim z = Fintype.card ι := by
  let := z.toAlgebra
  let L : Derivation ℤ A K →ₗ[K] ι → K := ⟨⟨fun D i => D (u i), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine (LinearEquiv.ofBijective L ⟨fun D D' e => ?_, fun v => ?_⟩).finrank_eq.trans (by simp)
  · exact DFunLike.coe_injective ((h.der z (L D')).unique ⟨IsDer.iff.2 ⟨D, rfl⟩, congrFun e⟩ ⟨IsDer.iff.2 ⟨D', rfl⟩, fun _ => rfl⟩)
  · obtain ⟨D, hD, e⟩ := (h.der z v).exists
    obtain ⟨D, rfl⟩ := IsDer.iff.1 hD
    exact ⟨D, funext e⟩

variable [Fact p.Prime] [IsLocalRing A]

theorem regular [Finite ι] [IsNoetherianRing A] [FFinite p A] (h : IsCoord p u) (hp : (p : A) ∈ maximalIdeal A) : IsRegularLocalRing A := by
  have key {B : Type} [CommRing B] [IsRegularRing B] [FFinite p B] {f : B →+* A} (h : PEtale p f) : IsRegularLocalRing A := by
    let P := (maximalIdeal A).comap f
    obtain ⟨g, e⟩ : ∃ g : Localization.AtPrime P →+* A, g.comp (algebraMap B _) = f :=
      ⟨_, IsLocalization.lift_comp (M := P.primeCompl) fun a => not_not.1 a.2⟩
    have : IsLocalHom g := ((local_hom_TFAE g).out 3 1).1 <| by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, e]; exact Ideal.map_comap_le
    exact ((PEtale.of_comp (e.symm ▸ h : PEtale p (g.comp (algebraMap B _))) .of_formallyEtale).regular_iff hp).2 inferInstance
  have : FFinite p ℤ := ⟨∅, eq_top_iff.2 fun n _ => intCast_mem _ n⟩
  exact key h.out

theorem charP_residue (hp : (p : A) ∈ maximalIdeal A) : CharP (ResidueField A) p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using (residue_eq_zero_iff _).2 hp)

theorem indep {n : ℕ} {t : Fin n → A} (h : IsCoord p (Sum.elim t u)) (hp : (p : A) ∈ maximalIdeal A) (ht : ∀ i, t i ∈ maximalIdeal A) :
    RegularLocalRings.Indep (Fin.cons (p : A) t : Fin (n + 1) → A) := by
  have := charP_residue hp
  refine ⟨Fin.cases hp ht, fun c hc => ?_⟩
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hc
  refine Fin.cases (fun hu => ?_) fun j => ?_
  · obtain ⟨K, _, _, _, ⟨e⟩⟩ : ∃ (K : Type) (_ : Field K) (_ : CharP K p) (_ : PerfectRing K p), Nonempty (ResidueField A →+* K) :=
      ⟨AlgebraicClosure (ResidueField A), inferInstance, inferInstance, inferInstance, ⟨algebraMap _ _⟩⟩
    have := Stalk.wittVector_isCompleteNoetherianLocal p K
    have su := WittVector.constantCoeff_surjective (p := p) (R := K)
    obtain ⟨g, ⟨h₁, h₂⟩, -⟩ := h.lift su (Sum.elim 0 fun i => surjInv su (e (residue A (u i)))) (e.comp (residue A))
      (Sum.rec (fun i => by simp [(residue_eq_zero_iff _).2 (ht i)]) fun i => (surjInv_eq su _).symm)
    have le : (maximalIdeal A).map g ≤ Ideal.span {(p : WittVector p K)} := by
      rw [← WittVector.ker_constantCoeff, Ideal.map_le_iff_le_comap, RingHom.comap_ker, h₂]
      exact fun a ha => by simp [(residue_eq_zero_iff _).2 ha]
    have z (i) : g (t i) = 0 := h₁ (.inl i)
    have := Ideal.pow_right_mono le 2 ((Ideal.map_pow ..).le (Ideal.mem_map_of_mem g hc))
    simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton, map_add, map_sum, map_mul, z, mul_zero, Finset.sum_const_zero, add_zero, map_natCast] at this
    have irr := WittVector.irreducible (k := K) p
    rw [pow_two, mul_dvd_mul_iff_right irr.ne_zero] at this
    exact irr.not_isUnit (isUnit_of_dvd_unit this (hu.map g))
  · obtain ⟨D, hD, e⟩ := (h.der (residue A) (Sum.elim (Pi.single j 1) 0)).exists
    have e' (i) : D (t i) = _ := e (.inl i)
    rw [pow_two] at hc
    have : AddMonoidHom.mk' D hD.add (c 0 * p + ∑ i, c i.succ * t i) = 0 := Submodule.mul_induction_on (C := fun a => D a = 0) hc
      (fun a ha b hb => by simp [hD.mul, (residue_eq_zero_iff _).2 ha, (residue_eq_zero_iff _).2 hb]) fun a b ha hb => by simp [hD.add, ha, hb]
    rw [map_add, map_sum] at this
    simpa [hD.mul, hD.natCast, e', (residue_eq_zero_iff _).2 (ht _), Pi.single_apply] using this

end IsCoord
end ArtinAllFields.Sheet
