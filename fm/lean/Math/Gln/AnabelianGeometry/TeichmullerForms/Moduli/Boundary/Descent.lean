import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Boundary.Divisors

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Zariski
open Transfer Filter

variable {F : Type} [Field F] [Algebra Qbar F] {X : IntermediateField Qbar F} {t : Set F} {s f : F} {z : Point F}
  {τ : F ≃ₐ[Qbar] F} {Q : Point F → Prop}

theorem valuation_esymm_le {S : Multiset F} {c} (h : ∀ r ∈ S, z.ring.valuation r ≤ c) (k : ℕ) :
    z.ring.valuation (S.esymm k) ≤ c ^ k := by
  refine Multiset.sum_induction (z.ring.valuation · ≤ c ^ k) _ (fun _ _ => Valuation.map_add_le _) (by simp)
    (Multiset.forall_mem_map_iff.2 fun T hT => ?_)
  obtain ⟨le, rfl⟩ := Multiset.mem_powersetCard.1 hT
  rw [map_multiset_prod, ← T.card_map z.ring.valuation]
  exact Multiset.prod_le_pow_card _ _ (Multiset.forall_mem_map_iff.2 fun r hr => h r (Multiset.mem_of_le le hr))

variable (X) in
open Polynomial in
theorem exists_symmetric [Normal X F] (f : F) : ∃ d : ℕ, ∀ n, d.factorial ∣ n → ∃ a : Fin d → F, (∀ i, a i ∈ X) ∧
    ∀ z : Point F, (∃ τ ∈ X.fixingSubgroup, ∀ i, z.ring.valuation (a i) ≤ z.ring.valuation (τ f) ^ n) ∧
      ∃ i, z.ring.valuation f ^ n ≤ z.ring.valuation (a i) := by
  have hf : IsIntegral X f := Algebra.IsIntegral.isIntegral f
  set P := (minpoly X f).map (algebraMap X F) with hP
  have monic : P.Monic := (minpoly.monic hf).map _
  have splits : P.Splits := Normal.splits ‹_› f
  have pos : 0 < P.natDegree := by simpa [P] using minpoly.natDegree_pos hf
  refine ⟨P.natDegree, fun n hn => ?_⟩
  choose m hm using fun i : Fin P.natDegree => (Nat.dvd_factorial (Nat.sub_pos_of_lt i.2) (Nat.sub_le _ _)).trans hn
  refine ⟨fun i => P.coeff i ^ m i, fun i => pow_mem (by simp [P]) _, fun z => ⟨?_, ?_⟩⟩
  · obtain ⟨r, hr, max⟩ := Multiset.exists_max_image z.ring.valuation (splits.roots_ne_zero pos.ne')
    obtain ⟨σ, rfl⟩ := minpoly.exists_algEquiv_of_root' hf.isAlgebraic (mem_aroots.1 hr).2
    refine ⟨σ.restrictScalars Qbar, σ.commutes, fun i => ?_⟩
    rw [hm i, pow_mul, map_pow, coeff_eq_esymm_roots_of_splits splits i.2.le]
    exact pow_le_pow_left' (by simpa [monic.leadingCoeff] using valuation_esymm_le max _) _
  · suffices ∃ i : Fin P.natDegree, z.ring.valuation f ^ (P.natDegree - i) ≤ z.ring.valuation (P.coeff i) from
      this.imp fun i h => by rw [hm i, pow_mul, map_pow]; exact pow_le_pow_left' h _
    by_contra! h
    have h0 : z.ring.valuation f ≠ 0 := fun h0 => by simpa [h0, pos.ne'] using h ⟨0, pos⟩
    have root : P.eval f = 0 := by simp [P]
    rw [eval_eq_sum_range, Finset.sum_range_succ, monic.coeff_natDegree, add_eq_zero_iff_eq_neg] at root
    refine (Valuation.map_sum_lt z.ring.valuation (pow_ne_zero P.natDegree h0) fun i hi => ?_).ne
      (congr(z.ring.valuation $root).trans (by simp))
    rw [Finset.mem_range] at hi
    rw [map_mul, map_pow, ← pow_sub_mul_pow _ hi.le]
    exact mul_lt_mul_of_pos_right (h ⟨i, hi⟩) (zero_lt_iff.2 (pow_ne_zero _ h0))

theorem apply_eq_of_mem (hτ : τ ∈ X.fixingSubgroup) (hf : f ∈ X) : τ f = f := hτ ⟨f, hf⟩

theorem inChart_conj (ht : IsLinearSystem X t) (hτ : τ ∈ X.fixingSubgroup) (hs : z.InChart t s) :
    (z.comap τ.toAlgHom).InChart t s :=
  ⟨hs.1, fun s' hs' => by
    simpa [apply_eq_of_mem hτ (ht.subset hs.1), apply_eq_of_mem hτ (ht.subset hs')] using hs.2 s' hs'⟩

theorem eventually_exists_conj [Normal X F] (ht : IsLinearSystem X t) (h : ∀ᶠ z' in near ⊤ t z, Q z') :
    ∀ᶠ z' in near X t z, ∃ τ ∈ X.fixingSubgroup, Q (z'.comap τ.toAlgHom) := by
  obtain ⟨s, hs⟩ := ht.exists_inChart z
  obtain ⟨b, hb, hz, h⟩ := exists_chart_of_eventually (ht.mono le_top) hs h
  obtain ⟨d, hd⟩ := exists_symmetric X b
  obtain ⟨a, hX, ha⟩ := hd _ dvd_rfl
  obtain ⟨i, hi⟩ := (ha z).2
  have le {z' : Point F} (hs : z'.InChart t s) {τ} (hτ : τ ∈ X.fixingSubgroup) : z'.ring.valuation (τ b) ≤ 1 :=
    (z'.ring.valuation_le_one_iff _).2 ((inChart_conj ht hτ hs).chart_le hb)
  have le' {z' : Point F} (hs : z'.InChart t s) : z'.ring.valuation (a i) ≤ 1 :=
    (ha z').1.elim fun τ h => (h.2 i).trans (pow_le_one' (le hs h.1) _)
  rw [value_ne_zero_iff.1 hz, one_pow] at hi
  filter_upwards [eventually_inChart ht hs, eventually_value_ne_zero (hs.mem_stalk ((mem_chart_iff ht.finite hs.1).2
    ⟨hX i, fun z' hs => z'.ring.mem_of_valuation_le_one _ (le' hs)⟩)) (value_ne_zero_iff.2 ((le' hs).antisymm hi))]
    with z' hs h0
  obtain ⟨τ, hτ, ge⟩ := (ha z').1
  refine ⟨τ, hτ, h _ (inChart_conj ht hτ hs) ?_⟩
  rw [Point.value_comap, value_ne_zero_iff]
  exact (le hs hτ).antisymm ((one_le_pow_iff d.factorial_ne_zero).1 ((value_ne_zero_iff.1 h0).ge.trans (ge i)))

theorem exists_finite_dvd {A : Type} [CommRing A] [IsNoetherianRing A] (b : A) : ∃ S : Set (Ideal A), S.Finite ∧
    (∀ q ∈ S, q ≠ ⊤) ∧ ∀ a, (∀ q ∈ S, ∃ c ∉ q, b ∣ c * a) → b ∣ a := by
  refine ⟨_, associatedPrimes.finite A (A ⧸ Ideal.span {b}), fun _ h => h.isPrime.ne_top, fun a H => ?_⟩
  by_contra h
  obtain ⟨q, hq, le⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing A _ (mt (Ideal.Quotient.eq_zero_iff_dvd b a).1 h)
  obtain ⟨c, hc, h⟩ := H q hq
  exact hc (le (Submodule.mem_colon_singleton.2 ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 h)))

theorem exists_finite_mem_chart (ht : IsLinearSystem X t) (hX : X.FG) (hs : s ∈ t) {b : F} (hb : b ∈ chart X t s)
    (h0 : b ≠ 0) : ∃ T : Set (Point F), T.Finite ∧ ∀ f n, b ^ n * f ∈ chart X t s →
      (∀ z ∈ T, z.InChart t s → f ∈ z.stalk X t) → f ∈ chart X t s := by
  have := isNoetherianRing_of_fg (chart_fg ht hs hX)
  obtain ⟨S, fin, ne, hS⟩ := exists_finite_dvd (⟨b, hb⟩ : chart X t s)
  have := fin.to_subtype
  choose z hz hq using fun q : S => exists_point_of_ne_top ht hs (ne q q.2)
  refine ⟨_, Set.finite_range z, fun f n hn hf => ?_⟩
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    obtain ⟨c, hc⟩ := hS ⟨_, hn⟩ fun q hq' => by
      obtain ⟨c, hc, h0, hcf⟩ := ((hz ⟨q, hq'⟩).mem_stalk_iff ht).1 (hf _ ⟨_, rfl⟩ (hz _))
      refine ⟨⟨c, hc⟩, mt (hq ⟨q, hq'⟩ _) h0, ⟨_, mul_mem (pow_mem hb n) hcf⟩, Subtype.ext ?_⟩
      change c * (b ^ (n + 1) * f) = b * (b ^ n * (c * f))
      ring
    have : b ^ n * f = c := by simpa [pow_succ', mul_assoc, h0] using congrArg Subtype.val hc
    exact ih (this ▸ c.2)

namespace BDivisor
variable {D : BDivisor F}

variable (X) in
def invariant : AddSubgroup (BDivisor F) where
  carrier := {D | ∀ τ ∈ X.fixingSubgroup, ∀ z : Point F,
    ∃ ℓ, D (z.comap τ.toAlgHom) = (z.comap τ.toAlgHom).ring.valuation ℓ ∧ D z = z.ring.valuation (τ ℓ)}
  zero_mem' _ _ _ := ⟨1, by simp⟩
  add_mem' h h' τ hτ z := by
    obtain ⟨ℓ, h⟩ := h τ hτ z
    obtain ⟨ℓ', h'⟩ := h' τ hτ z
    exact ⟨ℓ * ℓ', by simp only [add_apply, map_mul, h, h', and_self]⟩
  neg_mem' h τ hτ z := by
    obtain ⟨ℓ, h⟩ := h τ hτ z
    exact ⟨ℓ⁻¹, by simp only [neg_apply, map_inv₀, h, and_self]⟩

theorem of_mem_invariant (ht : IsLinearSystem X t) : of ht ∈ invariant X := fun _ hτ z =>
  (ht.exists_inChart z).imp fun _ hs =>
    ⟨of_apply ht (inChart_conj ht hτ hs), by rw [apply_eq_of_mem hτ (ht.subset hs.1), of_apply ht hs]⟩

variable [Normal X F]

theorem eventually_eq_of_invariant (ht : IsLinearSystem X t) (hD : D ∈ invariant X) (hf : f ∈ X)
    (h : ∀ᶠ z' in near ⊤ t z, D z' = z'.ring.valuation f) : ∀ᶠ z' in near X t z, D z' = z'.ring.valuation f := by
  filter_upwards [eventually_exists_conj ht h] with z' ⟨τ, hτ, h⟩
  obtain ⟨ℓ, h₁, h₂⟩ := hD τ hτ z'
  rw [h₂, ← apply_eq_of_mem hτ hf]
  exact (valuation_comap_eq τ.toAlgHom).1 (h₁.symm.trans h)

theorem exists_nsmul_mem_generated (hD : D ∈ invariant X) (h : D ∈ generated ⊤) :
    ∃ n : ℕ, n ≠ 0 ∧ n • D ∈ generated X := by
  obtain ⟨e, he, rfl⟩ := h
  have := he.finite.fintype
  choose d hd using fun f : e => exists_symmetric X f.1
  choose a hX ha using fun f => hd f (∏ f, (d f).factorial) (Finset.dvd_prod_of_mem _ (Finset.mem_univ f))
  refine ⟨∏ f, (d f).factorial, by positivity, mem_generated (fun i : Σ f, Fin (d f) => a i.1 i.2) (fun _ => hX _ _)
    (fun z ⟨f, i⟩ => ?_) fun z => ?_⟩
  · obtain ⟨τ, hτ, h⟩ := (ha f z).1
    obtain ⟨ℓ, h₁, h₂⟩ := hD τ hτ z
    exact (h i).trans (pow_le_pow_left' (((valuation_comap_le τ.toAlgHom).1 ((le_of he f.2).trans h₁.le)).trans h₂.ge) _)
  · obtain ⟨f, hf, h⟩ := exists_eq_of he z
    obtain ⟨i, hi⟩ := (ha ⟨f, hf⟩ z).2
    exact ⟨⟨_, i⟩, by rwa [nsmul_apply, ← h]⟩

theorem exists_finite_eq_zero (ht : IsLinearSystem X t) (hX : X.FG) (hQ : ∀ᶠ z' in near X t z, Q z') :
    ∃ T : Set (Point F), T.Finite ∧ ∀ D ∈ cartier ⊤ t ⊓ invariant X, (∀ z, Q z → D z = 1) →
      (∀ z ∈ T, ∀ᶠ z' in near ⊤ t z, D z' = 1) → D = 0 := by
  obtain ⟨n, β, hβ, hz, hQ⟩ := exists_section_of_eventually ht hQ
  rw [mem_sections_pow ht] at hβ
  have := ht.finite.to_subtype
  choose T fin hT using fun s : t => exists_finite_mem_chart ht hX s.2 (hβ s s.2)
    (div_ne_zero (ne_zero_of_le (D := n • of ht) (of_eventually hz).le) (pow_ne_zero _ (ht.ne_zero s.2)))
  suffices ∀ D ∈ cartier ⊤ t ⊓ invariant X, (∀ z, Q z → D z = 1) →
      (∀ z ∈ ⋃ s, T s, ∀ᶠ z' in near ⊤ t z, D z' = 1) → ∀ z, D z ≤ 1 from
    ⟨_, Set.finite_iUnion fin, fun D hD h h' => ext fun z => (this D hD h h' z).antisymm
      (by simpa [inv_le_one₀] using this _ (neg_mem hD) (by simpa) (by simpa using h') z)⟩
  intro D hD h h' z
  obtain ⟨m, hm⟩ := (eventually_mem_generated (ht.mono le_top) hD.1).exists
  obtain ⟨k, hk, e, he, eq⟩ := exists_nsmul_mem_generated (add_mem hD.2 (nsmul_mem (of_mem_invariant ht) m)) hm
  obtain ⟨s, hs⟩ := ht.exists_inChart z
  obtain ⟨f, hf, hfz⟩ := exists_eq_of he z
  have h0 := pow_ne_zero k (pow_ne_zero m (ht.ne_zero hs.1))
  have mem : f / (s ^ m) ^ k ∈ X := div_mem (he.subset hf) (pow_mem (pow_mem (ht.subset hs.1) _) _)
  have key {z' : Point F} (hs : z'.InChart t s) (h : D z' = 1) : f / (s ^ m) ^ k ∈ z'.ring :=
    (div_mem_iff h0).2 (by simpa [eq, h, of_apply ht hs] using le_of (z := z') he hf)
  obtain ⟨j, hj⟩ := (eventually_pow_mul_mem_chart ht.finite hs.1 (hβ s hs.1) mem fun z' hs h0 =>
    key hs (h _ (hQ _ _ hs h0))).exists
  have := (div_mem_iff h0).1 <| hs.chart_le <| hT ⟨s, hs.1⟩ _ j hj fun z' hz' hs => mem_stalk_of_eventually ht mem
    ((h' z' (Set.mem_iUnion_of_mem _ hz')).mp ((eventually_inChart (ht.mono le_top) hs).mono fun _ => key))
  rw [hfz, eq, map_pow, map_pow, ← of_apply ht hs] at this
  exact (mul_le_iff_le_one_left (pow_pos apply_pos m)).1 (le_of_pow_le_pow_left₀ hk zero_le this)

variable [IsAlgClosed F]

theorem exists_addMonoidHom (ht : IsLinearSystem X t) (hX : X.FG) (hQ : ∀ᶠ z' in near X t z, Q z') :
    ∃ T : Set (Point F), T.Finite ∧ ∃ ρ : (T → Additive Fˣ) →+ cartier ⊤ t, ∀ D ∈ cartier ⊤ t ⊓ invariant X,
      (∀ z, Q z → D z = 1) → ∀ ℓ : T → Additive Fˣ,
        (∀ z : T, ∀ᶠ z' in near ⊤ t z.1, D z' = z'.ring.valuation (ℓ z).toMul.1) → ρ ℓ = D := by
  obtain ⟨T, fin, hT⟩ := exists_finite_eq_zero ht hX hQ
  let Γ : AddSubgroup (cartier ⊤ t × (T → Additive Fˣ)) :=
    { carrier := {x | x.1.1 ∈ invariant X ∧ (∀ z, Q z → x.1.1 z = 1) ∧
        ∀ z : T, ∀ᶠ z' in near ⊤ t z.1, x.1.1 z' = z'.ring.valuation (x.2 z).toMul.1}
      zero_mem' := by simp
      add_mem' := fun h h' => ⟨add_mem h.1 h'.1, fun z hz => by simp [h.2.1 z hz, h'.2.1 z hz], fun z =>
        ((h.2.2 z).and (h'.2.2 z)).mono fun _ h => by simp [h]⟩
      neg_mem' := fun h => ⟨neg_mem h.1, by simpa using h.2.1, by simpa using h.2.2⟩ }
  have : DivisibleBy (cartier ⊤ t) ℕ := divisibleByOfSMulRightSurj _ _ fun hn D =>
    (exists_nsmul_eq hn D.2).elim fun E h => ⟨⟨E, h.1⟩, Subtype.ext h.2⟩
  have := AddGroup.divisibleByIntOfDivisibleByNat (cartier ⊤ t)
  obtain ⟨ρ, hρ⟩ := (Module.Baer.of_divisible (cartier ⊤ t)).extension_property_addMonoidHom
    ((AddMonoidHom.snd _ _).comp Γ.subtype) ((injective_iff_map_eq_zero _).2 fun x (h : x.1.2 = 0) =>
      Subtype.ext (Prod.ext (Subtype.ext (hT _ ⟨x.1.1.2, x.2.1⟩ x.2.2.1 (by simpa [h] using x.2.2.2))) h))
    ((AddMonoidHom.fst _ _).comp Γ.subtype)
  exact ⟨T, fin, ρ, fun D hD h ℓ hℓ => congr(($hρ ⟨(⟨D, hD.1⟩, ℓ), hD.2, h, hℓ⟩).1)⟩

theorem exists_sub_mem_generated (ht : IsLinearSystem X t) (hX : X.FG) (hQ : ∀ᶠ z' in near X t z, Q z')
    {ν : Point F → ℕ} (x : ∀ z, Fin (ν z) → F) (hx : ∀ z i, x z i ≠ 0) (c : ℕ) :
    ∃ T : Set (Point F), T.Finite ∧ ∃ r₀ : ℕ, ∀ D ∈ cartier ⊤ t ⊓ invariant X, (∀ z, Q z → D z = 1) →
      (∀ z ∈ T, ∃ y : Fin (ν z) → F, (∀ i, ∃ r ≥ r₀, y i ^ r = x z i) ∧
        ∀ᶠ z' in near ⊤ t z, D z' = z'.ring.valuation (∏ i, y i)) → of ht - c • D ∈ generated ⊤ := by
  classical
  obtain ⟨T, fin, ρ, hρ⟩ := exists_addMonoidHom ht hX hQ
  have := fin.fintype
  let I := Σ z : T, Fin (ν z)
  let E (z : T) (y : Fˣ) : BDivisor F := ρ (Pi.single z (.ofMul y))
  let q := Fintype.card I + 1
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 <| (eventually_ne_atTop 0).and <| eventually_all.2 fun i : I =>
    eventually_mem_generated (D := -((q * c) • E i.1 (.mk0 _ (hx i.1 i.2)))) (ht.mono le_top)
      (neg_mem (nsmul_mem (ρ _).2 _))
  refine ⟨T, fin, r₀, fun D hD h hy => ?_⟩
  choose y hr hy using fun z : T => hy z z.2
  choose r le hr using hr
  have h0 z i : y z i ≠ 0 := ne_zero_pow (hr₀ _ (le z i)).1 (hr z i ▸ hx z i)
  have sum : D = ∑ i : I, E i.1 (.mk0 _ (h0 i.1 i.2)) := by
    rw [← AddSubgroup.val_finsetSum, ← map_sum, hρ D hD h]
    simpa [I, Fintype.sum_sigma, Pi.single_apply] using fun z hz => hy ⟨z, hz⟩
  have key (i : I) : of ht - (q * c) • E i.1 (.mk0 _ (h0 i.1 i.2)) ∈ generated ⊤ := by
    obtain ⟨hr0, h⟩ := hr₀ _ (le i.1 i.2)
    refine mem_generated_of_nsmul (X := ⊤) hr0 ?_
    convert h i using 1
    rw [show Units.mk0 _ (hx i.1 i.2) = .mk0 _ (h0 i.1 i.2) ^ r i.1 i.2 from Units.ext (hr _ _).symm,
      show of (ht.mono le_top) = of ht from rfl]
    simp only [E, ofMul_pow, Pi.single_smul, map_nsmul, AddSubgroup.coe_nsmul]
    module
  refine mem_generated_of_nsmul (X := ⊤) (n := q) (Nat.succ_ne_zero _) ?_
  convert add_mem (sum_mem fun i (_ : i ∈ Finset.univ) => key i) (of_mem_generated (ht.mono le_top)) using 1
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← sum, Finset.sum_const, Finset.card_univ,
    show of (ht.mono le_top) = of ht from rfl]
  unfold q
  module

end BDivisor
end MainClauses.AnabelianReciprocity.Forms.Moduli.Zariski
