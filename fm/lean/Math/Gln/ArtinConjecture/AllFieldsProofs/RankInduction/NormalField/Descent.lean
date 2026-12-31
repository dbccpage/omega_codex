import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LocalError
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace ArtinAllFieldsProofs.DualNumberNormalField
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}
  {R : Type} [CommRing R] [IsDomain R] (j : 𝔹 O D →+* R) (dd : 𝔹 O D → FractionRing R) (κ : FractionRing R)

def Good (c x : 𝔹 O D) : Prop := ∃ e : 𝔹 O D, algebraMap R (FractionRing R) (j c) * dd x = κ * algebraMap R (FractionRing R) (j e)

variable {j dd κ}
variable (hj : RingHom.ker j = ordinaryBlockComponent O D) (hadd : ∀ x y, dd (x + y) = dd x + dd y)
  (hmul : ∀ x y, dd (x * y) = algebraMap R _ (j x) * dd y + algebraMap R _ (j y) * dd x)
include hj in
theorem j_eq_zero {x : 𝔹 O D} (h : x ∈ ordinaryBlockComponent O D) : j x = 0 := by rw [← RingHom.mem_ker, hj]; exact h

include hadd in
theorem Good.add {c x y : 𝔹 O D} (a : Good j dd κ c x) (b : Good j dd κ c y) : Good j dd κ c (x + y) := by
  obtain ⟨e, he⟩ := a; obtain ⟨e', he'⟩ := b
  exact ⟨e + e', by rw [hadd, mul_add, he, he', map_add, map_add, mul_add]⟩

theorem Good.mono {c x : 𝔹 O D} (a : Good j dd κ c x) (c' : 𝔹 O D) : Good j dd κ (c * c') x := by
  obtain ⟨e, he⟩ := a
  exact ⟨e * c', by rw [map_mul, map_mul, map_mul, map_mul, mul_right_comm, he]; ring⟩

include hj hmul in
theorem Good.smul {c x : 𝔹 O D} (hx : x ∈ ordinaryBlockComponent O D) (a : Good j dd κ c x) (r : 𝔹 O D) : Good j dd κ c (r * x) := by
  obtain ⟨e, he⟩ := a
  refine ⟨r * e, ?_⟩
  rw [hmul, j_eq_zero hj hx, map_zero, zero_mul, add_zero, map_mul, map_mul, mul_left_comm, he]; ring

theorem good_of_zero {c x : 𝔹 O D} (h : dd x = 0) : Good j dd κ c x := ⟨0, by simp [h]⟩

include hj hmul in
theorem Good.of_mul {c u r : 𝔹 O D} (hr : r ∈ ordinaryBlockComponent O D) (a : Good j dd κ c (u * r)) : Good j dd κ (u * c) r := by
  obtain ⟨e, he⟩ := a
  refine ⟨e, ?_⟩
  rw [hmul, j_eq_zero hj hr, map_zero, zero_mul, add_zero] at he
  rw [map_mul, map_mul, mul_assoc, ← he]; ring

include hj in
theorem good_unique (hκ : κ ≠ 0) {c x e e' : 𝔹 O D}
    (he : algebraMap R (FractionRing R) (j c) * dd x = κ * algebraMap R (FractionRing R) (j e))
    (he' : algebraMap R (FractionRing R) (j c) * dd x = κ * algebraMap R (FractionRing R) (j e')) : e - e' ∈ ordinaryBlockComponent O D := by
  rw [he] at he'
  have := (IsFractionRing.injective R (FractionRing R)) (mul_left_cancel₀ hκ he')
  rw [← hj, RingHom.mem_ker, map_sub, this, sub_self]


include hadd in
theorem descentAuxMap_zero : dd 0 = 0 := by
  simpa using hadd 0 0

variable {𝔩 : Ideal (𝔹 O D)}

def gens (γ : ∀ v : DistinguishedWildPrimes D, Dec v.1.1) : Set (𝔹 O D) :=
  insert (uB O D).w {r | ∃ v, (∃ g, r = (uB O D).f v g) ∨ ∃ i k, Out (up v.1.1) i k ∧ r = (uB O D).c v (γ v) i k}

include hj hadd hmul in
theorem exists_good (U : Uniserial 𝔩) (γ : ∀ v : DistinguishedWildPrimes D, Dec v.1.1)
    (hγ : ∀ v, (γ v).1.1 ∈ v.1.1.place.I ∧ D.K.ε (γ v).1 ≠ 1)
    {α β : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → 𝔹 O D} (hβ : ∀ v g, β v g ∉ ordinaryBlockComponent O D)
    (reg : ∀ v g, DefAt (fun x y => y * α v g - x * β v g ∈ ordinaryBlockComponent O D) 𝔩)
    (hblks : ∀ x ∈ blks O D, dd x = 0) (hw : dd (uB O D).w = 0)
    (hgauge : ∀ v i k, Out (up v.1.1) i k → dd ((uB O D).c v (γ v) i k) = 0)
    (hf : ∀ v g, dd ((uB O D).f v g) * algebraMap R (FractionRing R) (j (β v g)) = κ * algebraMap R (FractionRing R) (j (α v g))) :
    ∃ c ∉ 𝔩, ∀ x ∈ ordinaryBlockComponent O D, Good j dd κ c x := by
  have pr : 𝔩.IsPrime := U.prime
  have hN : ordinaryBlockComponent O D = sat (blks O D ⊔ Ideal.span (gens γ)) 𝔩 := U.ordinaryBlockComponent_eq γ hγ
  have Nle : blks O D ⊔ Ideal.span (gens γ) ≤ ordinaryBlockComponent O D := hN ▸ le_sat pr
  have Gle : Ideal.span (gens γ) ≤ ordinaryBlockComponent O D := le_trans le_sup_right Nle
  have one : (1 : 𝔹 O D) ∉ 𝔩 := pr.ne_top ∘ (Ideal.eq_top_of_isUnit_mem _ · isUnit_one)
  have mulc : ∀ {c c' : 𝔹 O D}, c ∉ 𝔩 → c' ∉ 𝔩 → c * c' ∉ 𝔩 := fun a b m => (pr.mem_or_mem m).elim a b
  have A : ∀ x ∈ Ideal.span (gens γ), ∃ c ∉ 𝔩, Good j dd κ c x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨v, ⟨g, rfl⟩ | ⟨i, k, o, rfl⟩⟩
      · exact ⟨1, one, good_of_zero hw⟩
      · obtain ⟨a, b, hb, m⟩ := reg v g
        refine ⟨b, hb, a, ?_⟩
        have jβ : algebraMap R (FractionRing R) (j (β v g)) ≠ 0 := by
          rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective R (FractionRing R)), ← RingHom.mem_ker, hj]; exact hβ v g
        have e1 := congrArg (algebraMap R (FractionRing R)) (j_eq_zero hj m)
        rw [map_sub, map_mul, map_mul, map_sub, map_mul, map_mul, map_zero, sub_eq_zero] at e1
        refine mul_right_cancel₀ jβ ?_
        rw [mul_assoc, hf, mul_left_comm, e1]; ring
      · exact ⟨1, one, good_of_zero (hgauge v i k o)⟩
    | zero => exact ⟨1, one, good_of_zero (descentAuxMap_zero hadd)⟩
    | add x y _ _ a b =>
      obtain ⟨c, hc, a⟩ := a; obtain ⟨c', hc', b⟩ := b
      exact ⟨c * c', mulc hc hc', (a.mono c').add hadd (by rw [mul_comm]; exact b.mono c)⟩
    | smul r x hx a =>
      obtain ⟨c, hc, a⟩ := a
      exact ⟨c, hc, a.smul hj hmul (Gle hx) r⟩
  have A' : ∀ x ∈ blks O D ⊔ Ideal.span (gens γ), ∃ c ∉ 𝔩, Good j dd κ c x := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨c, hc, a⟩ := A z hz
    exact ⟨c, hc, (good_of_zero (hblks y hy)).add hadd a⟩
  have B : ∀ x ∈ ordinaryBlockComponent O D, ∃ c ∉ 𝔩, Good j dd κ c x := by
    intro x hx
    have hx' := hx
    rw [hN] at hx'
    induction hx' using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨u, hu, m⟩ := hr
      obtain ⟨c, hc, a⟩ := A' _ m
      exact ⟨u * c, mulc hu hc, a.of_mul hj hmul hx⟩
    | zero => exact ⟨1, one, good_of_zero (descentAuxMap_zero hadd)⟩
    | add x y hx' hy' a b =>
      obtain ⟨c, hc, a⟩ := a (by rw [hN]; exact hx'); obtain ⟨c', hc', b⟩ := b (by rw [hN]; exact hy')
      exact ⟨c * c', mulc hc hc', (a.mono c').add hadd (by rw [mul_comm]; exact b.mono c)⟩
    | smul r x hx' a =>
      obtain ⟨c, hc, a⟩ := a (by rw [hN]; exact hx')
      exact ⟨c, hc, a.smul hj hmul (by rw [hN]; exact hx') r⟩
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian ((ordinaryBlockComponent O D).map (Ideal.Quotient.mk (blks O D)))
  have key : ∀ y ∈ s, ∃ x ∈ ordinaryBlockComponent O D, Ideal.Quotient.mk (blks O D) x = y := fun y hy =>
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (hs ▸ Ideal.subset_span hy)
  have C : ∀ t : Finset (𝔹 O D ⧸ blks O D), t ⊆ s → ∃ c ∉ 𝔩, ∀ y ∈ t, ∃ x ∈ ordinaryBlockComponent O D,
      Ideal.Quotient.mk (blks O D) x = y ∧ Good j dd κ c x := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ => ⟨1, one, fun y hy => absurd hy (Finset.notMem_empty y)⟩
    | insert y t _ ih =>
      intro ht
      obtain ⟨c, hc, h⟩ := ih ((Finset.subset_insert _ _).trans ht)
      obtain ⟨x, hx, e⟩ := key y (ht (Finset.mem_insert_self _ _))
      obtain ⟨c', hc', a⟩ := B x hx
      refine ⟨c * c', mulc hc hc', fun z hz => ?_⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact ⟨x, hx, e, by rw [mul_comm]; exact a.mono c⟩
      · obtain ⟨x', hx', e', a'⟩ := h z hz
        exact ⟨x', hx', e', a'.mono c'⟩
  obtain ⟨c, hc, h⟩ := C s subset_rfl
  let I' : Ideal (𝔹 O D) :=
    { carrier := {x | x ∈ ordinaryBlockComponent O D ∧ Good j dd κ c x}
      add_mem' := fun a b => ⟨add_mem a.1 b.1, a.2.add hadd b.2⟩
      zero_mem' := ⟨zero_mem _, good_of_zero (descentAuxMap_zero hadd)⟩
      smul_mem' := fun r x a => ⟨Ideal.mul_mem_left _ r a.1, a.2.smul hj hmul a.1 r⟩ }
  have le : (ordinaryBlockComponent O D).map (Ideal.Quotient.mk (blks O D)) ≤ I'.map (Ideal.Quotient.mk (blks O D)) := by
    rw [← hs, Ideal.span_le]
    intro y hy
    obtain ⟨x, hx, e, a⟩ := h y hy
    exact e ▸ Ideal.mem_map_of_mem _ ⟨hx, a⟩
  refine ⟨c, hc, fun x hx => ?_⟩
  obtain ⟨x', hx', e⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (le (Ideal.mem_map_of_mem _ hx))
  have d : x - x' ∈ blks O D := Ideal.Quotient.eq.1 e.symm
  have := hx'.2.add hadd (good_of_zero (c := c) (hblks _ d))
  rwa [add_sub_cancel] at this

include hj hadd hmul in
theorem descent (U : Uniserial 𝔩) (γ : ∀ v : DistinguishedWildPrimes D, Dec v.1.1)
    (hγ : ∀ v, (γ v).1.1 ∈ v.1.1.place.I ∧ D.K.ε (γ v).1 ≠ 1)
    {α β : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → 𝔹 O D} (hβ : ∀ v g, β v g ∉ ordinaryBlockComponent O D)
    (reg : ∀ v g, DefAt (fun x y => y * α v g - x * β v g ∈ ordinaryBlockComponent O D) 𝔩) (hκ : κ ≠ 0)
    (hblks : ∀ x ∈ blks O D, dd x = 0) (hw : dd (uB O D).w = 0)
    (hgauge : ∀ v i k, Out (up v.1.1) i k → dd ((uB O D).c v (γ v) i k) = 0)
    (hf : ∀ v g, dd ((uB O D).f v g) * algebraMap R (FractionRing R) (j (β v g)) = κ * algebraMap R (FractionRing R) (j (α v g))) :
    ∃ (ν : ordinaryBlockComponent O D →ₗ[𝔹 O D] 𝔹 O D ⧸ ordinaryBlockComponent O D) (c : 𝔹 O D), c ∉ 𝔩 ∧
      (∀ x : ordinaryBlockComponent O D, x.1 ∈ blks O D ∨ x.1 = (uB O D).w → ν x = 0) ∧
      (∀ (x : ordinaryBlockComponent O D) (v : DistinguishedWildPrimes D) i k, Out (up v.1.1) i k → x.1 = (uB O D).c v (γ v) i k → ν x = 0) ∧
      ∀ v g (x : ordinaryBlockComponent O D), x.1 = (uB O D).f v g → ∀ a, ν x = Ideal.Quotient.mk _ a → a * β v g + c * α v g ∈ ordinaryBlockComponent O D := by
  obtain ⟨c, hc, good⟩ := exists_good hj hadd hmul U γ hγ hβ reg hblks hw hgauge hf
  choose e he using fun x : ordinaryBlockComponent O D => good x.1 x.2
  have hsmul : ∀ (r : 𝔹 O D) (x : ordinaryBlockComponent O D), (r • x).1 = r * x.1 := fun _ _ => rfl
  let ν : ordinaryBlockComponent O D →ₗ[𝔹 O D] 𝔹 O D ⧸ ordinaryBlockComponent O D :=
    { toFun := fun x => -Ideal.Quotient.mk _ (e x)
      map_add' := fun x y => by
        rw [← neg_add, ← map_add, neg_inj, Ideal.Quotient.eq]
        refine good_unique hj hκ (he (x + y)) ?_
        rw [Submodule.coe_add, hadd, mul_add, he x, he y, map_add, map_add, mul_add]
      map_smul' := fun r x => by
        rw [RingHom.id_apply, smul_neg, neg_inj, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq]
        refine good_unique hj hκ (he (r • x)) ?_
        rw [hsmul, hmul, j_eq_zero hj x.2, map_zero, zero_mul, add_zero, map_mul, map_mul, mul_left_comm, he x]
        ring }
  have zero_of : ∀ x : ordinaryBlockComponent O D, dd x.1 = 0 → ν x = 0 := fun x h => by
    show -Ideal.Quotient.mk _ (e x) = 0
    rw [neg_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
    have := good_unique hj hκ (e' := 0) (he x) (by rw [h, map_zero, map_zero, mul_zero, mul_zero])
    rwa [sub_zero] at this
  refine ⟨ν, c, hc, fun x h => zero_of x ?_, fun x v i k o e => zero_of x (e ▸ hgauge v i k o), fun v g x ex a ea => ?_⟩
  · rcases h with h | h
    · exact hblks _ h
    · rw [h]; exact hw
  · have ea' : -Ideal.Quotient.mk (ordinaryBlockComponent O D) (e x) = Ideal.Quotient.mk _ a := ea
    rw [neg_eq_iff_eq_neg, ← map_neg, Ideal.Quotient.eq, sub_neg_eq_add] at ea'
    have jβ : algebraMap R (FractionRing R) (j (β v g)) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective R (FractionRing R)), ← RingHom.mem_ker, hj]; exact hβ v g
    have h1 := he x
    rw [ex] at h1
    have h2 : κ * algebraMap R (FractionRing R) (j (e x * β v g)) = κ * algebraMap R (FractionRing R) (j (c * α v g)) := by
      rw [map_mul, map_mul, ← mul_assoc, ← h1, map_mul, map_mul, mul_assoc, hf]; ring
    have h3 := (IsFractionRing.injective R (FractionRing R)) (mul_left_cancel₀ hκ h2)
    have h4 : e x * β v g - c * α v g ∈ ordinaryBlockComponent O D := by rw [← hj, RingHom.mem_ker, map_sub, h3, sub_self]
    have h5 := Ideal.mul_mem_right (β v g) _ ea'
    have := sub_mem h5 h4
    convert this using 1; ring

end ArtinAllFieldsProofs.DualNumberNormalField
