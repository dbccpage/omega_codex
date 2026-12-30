import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.DeformationType
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.DualComplex

set_option autoImplicit false

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open scoped Pointwise

noncomputable section

namespace ArtinGaloisProofs.PolarizedExtensionReduction

variable {p : ℕ} [Fact p.Prime] {E : Cf p}

def iE (E : Cf p) : OE E →+* E where
  toFun o := ⟨o, o.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem isAdicComplete_of_pow_le_of_le {S : Type} [CommRing S] {I J : Ideal S} (h : IsAdicComplete I S) {L : ℕ} (hL : 0 < L)
    (h1 : J ^ L ≤ I) (h2 : I ≤ J) : IsAdicComplete J S := by
  have hh : IsHausdorff J S := haus_of fun x hx => haus_eq (I := I) (x := x) (y := 0) fun m => by
    rw [sub_zero]
    exact Ideal.pow_right_mono h1 m (by rw [← pow_mul]; exact hx _)
  have hp : IsPrecomplete J S := prec_of fun f hf => by
    obtain ⟨L', hL'⟩ := prec_ex (I := I) (fun n => f (L * n)) fun m n hmn =>
      Ideal.pow_right_mono h1 m (by rw [← pow_mul]; exact hf _ _ (Nat.mul_le_mul_left L hmn))
    exact ⟨L', fun n => ⟨L * n, Nat.le_mul_of_pos_left n hL, Ideal.pow_right_mono h2 n (hL' n)⟩⟩
  exact ⟨⟩

variable {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A] [FiniteDimensional E A]

theorem nilp (π : A →ₐ[E] E) {a : A} (ha : π a = 0) : IsNilpotent a := by
  have : IsArtinianRing A := IsArtinianRing.of_finite E A
  obtain ⟨L, hL⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
  refine ⟨L, ?_⟩
  have hm : a ∈ (⊥ : Ideal A).jacobson := by
    rw [jacobson_eq_maximalIdeal _ bot_ne_top]
    exact (mem_maximalIdeal a).2 fun hu => by simpa [ha] using hu.map π
  have := Ideal.pow_mem_pow hm L
  rw [hL] at this
  simpa using this

theorem pt_int (π : A →ₐ[E] E) (A₀ : CompleteNoetherianLocalAlgebra E) (f : A₀.R →+* A)
    (hf : ∀ o : OE E, f (algebraMap _ A₀.R o) = algebraMap E A (iE E o)) (x : A₀.R) :
    ∃ o : OE E, π (f x) = iE E o := by
  set y : E := π (f x) with hy
  by_cases hn : ‖(y : Ql p)‖ ≤ 1
  · exact ⟨⟨y, mem_coefficientRing_iff.2 ⟨y.2, hn⟩⟩, rfl⟩
  exfalso
  rw [not_le] at hn
  have hz : ‖((y⁻¹ : E) : Ql p)‖ < 1 := by
    rw [show ((y⁻¹ : E) : Ql p) = (y : Ql p)⁻¹ from rfl, norm_inv]
    exact inv_lt_one_of_one_lt₀ hn
  let o : OE E := ⟨((y⁻¹ : E) : Ql p), mem_coefficientRing_iff.2 ⟨(y⁻¹).2, hz.le⟩⟩
  have := A₀.lr
  have hu : IsUnit (1 - algebraMap _ A₀.R o * x) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (Ideal.mul_mem_right x _ (A₀.lam o hz))
  have h2 := (hu.map f).map π
  rw [map_sub, map_mul, map_one, hf, map_sub, map_mul, map_one, AlgHom.commutes] at h2
  have hy0 : y ≠ 0 := fun h => by rw [h] at hn; norm_num at hn
  have hio : iE E o = y⁻¹ := Subtype.ext rfl
  simp [← hy, hio, hy0] at h2

theorem model (fd : FiniteDimensional ℚ_[p] E) (π : A →ₐ[E] E) (A₀ : CompleteNoetherianLocalAlgebra E) (f : A₀.R →+* A)
    (hf : ∀ o : OE E, f (algebraMap _ A₀.R o) = algebraMap E A (iE E o))
    (T : Finset A) (hT : ∀ t ∈ T, ∃ o : OE E, π t = iE E o) :
    ∃ (B : CompleteNoetherianLocalAlgebra E) (ι : B.R →+* A) (g : A₀.R →+* B.R), Function.Injective ι ∧
      (∀ o : OE E, ι (algebraMap _ B.R o) = algebraMap E A (iE E o)) ∧ ι.comp g = f ∧
      (∀ x ∈ maximalIdeal A₀.R, g x ∈ maximalIdeal B.R) ∧ ∀ t ∈ T, t ∈ Set.range ι := by
  classical
  letI : Algebra (OE E) A := ((algebraMap E A).comp (iE E)).toAlgebra
  have halg : ∀ o : OE E, algebraMap (OE E) A o = algebraMap E A (iE E o) := fun o => rfl
  have hπo : ∀ o : OE E, π (algebraMap (OE E) A o) = iE E o := fun o => by rw [halg, AlgHom.commutes]; rfl
  have hinj : Function.Injective (iE E) := fun a b h => Subtype.ext (congrArg (fun z : E => (z : Ql p)) h)
  have := A₀.lr
  have := A₀.noeth
  obtain ⟨hOf, -, hOn, -, _, hOc, hOm⟩ := LocalLiftingRing.oEx p E fd
  let N : Ideal A₀.R := RingHom.ker ((π : A →+* E).comp f)
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian N : N.FG)
  let U : Set A := f '' (G : Set A₀.R) ∪ (T : Set A)
  have hU : U.Finite := (G.finite_toSet.image f).union T.finite_toSet
  have hUo : ∀ a ∈ U, ∃ o : OE E, π a = iE E o := by
    rintro a (⟨x, -, rfl⟩ | ha)
    · exact pt_int π A₀ f hf x
    · exact hT a ha
  have hUint : ∀ a ∈ U, IsIntegral (OE E) a := by
    intro a ha
    obtain ⟨o, ho⟩ := hUo a ha
    obtain ⟨L, hL⟩ := nilp π (a := a - algebraMap (OE E) A o) (by rw [map_sub, hπo, ho, sub_self])
    exact ⟨(Polynomial.X - Polynomial.C o) ^ L, (Polynomial.monic_X_sub_C o).pow L, by simpa using hL⟩
  let S : Subalgebra (OE E) A := Algebra.adjoin (OE E) U
  have hfin : Module.Finite (OE E) S := Module.Finite.iff_fg.2 (fg_adjoin_of_finite hU hUint)
  have hS : ∀ b ∈ S, ∃ o : OE E, π b = iE E o := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem a ha => exact hUo a ha
    | algebraMap o => exact ⟨o, hπo o⟩
    | add a b _ _ ha hb =>
      obtain ⟨o, ho⟩ := ha
      obtain ⟨o', ho'⟩ := hb
      exact ⟨o + o', by rw [map_add, ho, ho', map_add]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨o, ho⟩ := ha
      obtain ⟨o', ho'⟩ := hb
      exact ⟨o * o', by rw [map_mul, ho, ho', map_mul]⟩
  choose v hv using hS
  let πS : S →+* OE E :=
    { toFun := fun b => v b.1 b.2
      map_one' := hinj (by rw [← hv, map_one]; simp)
      map_mul' := fun a b => hinj (by rw [← hv, map_mul, ← hv, ← hv]; simp)
      map_zero' := hinj (by rw [← hv, map_zero]; simp)
      map_add' := fun a b => hinj (by rw [← hv, map_add, ← hv, ← hv]; simp) }
  have hπS : ∀ b : S, π b.1 = iE E (πS b) := fun b => hv b.1 b.2
  have hπSo : ∀ o : OE E, πS (algebraMap _ S o) = o := fun o => hinj (by rw [← hπS]; exact hπo o)
  have hker : ∀ b : S, πS b = 0 → IsNilpotent b := fun b hb => by
    obtain ⟨L, hL⟩ := nilp π (a := b.1) (by rw [hπS, hb, map_zero])
    exact ⟨L, Subtype.ext (by simpa using hL)⟩
  have hloc : IsLocalHom πS := ⟨fun b hb => by
    have hn := hker (b - algebraMap _ S (πS b)) (by rw [map_sub, hπSo, sub_self])
    have := hn.isUnit_add_left_of_commute (hb.map (algebraMap (OE E) S)) (Commute.all _ _)
    rwa [add_sub_cancel] at this⟩
  have hSloc : IsLocalRing S := πS.domain_isLocalRing
  have hSn : IsNoetherianRing S := IsNoetherianRing.of_finite (OE E) S
  have hmem : ∀ b : S, b ∈ maximalIdeal S ↔ πS b ∈ maximalIdeal (OE E) := fun b => by
    simp only [mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
  let I : Ideal S := (maximalIdeal (OE E)).map (algebraMap (OE E) S)
  have hcI : IsAdicComplete I S := (IsAdicComplete.map_algebraMap_iff _ _).2 (ArithmeticGroupCohomology.CompleteFiltrationCohomologyTorsion.finite_adic _)
  have hI : I ≤ maximalIdeal S := Ideal.map_le_iff_le_comap.2 fun o ho => by
    rw [Ideal.mem_comap, hmem, hπSo]; exact ho
  obtain ⟨L, hL⟩ := IsNoetherianRing.isNilpotent_nilradical S
  have hmI : maximalIdeal S ^ (L + 1) ≤ I := by
    have h1 : maximalIdeal S ≤ nilradical S ⊔ I := fun b hb => by
      have : b = (b - algebraMap _ S (πS b)) + algebraMap _ S (πS b) := by simp
      rw [this]
      exact Submodule.add_mem_sup (hker _ (by rw [map_sub, hπSo, sub_self]))
        (Ideal.mem_map_of_mem _ ((hmem b).1 hb))
    refine (Ideal.pow_right_mono h1 _).trans ?_
    refine (Ideal.sup_pow_add_le_pow_sup_pow (n := L) (m := 1)).trans ?_
    rw [hL, pow_one]
    exact sup_le bot_le le_rfl
  have hc : IsAdicComplete (maximalIdeal S) S := isAdicComplete_of_pow_le_of_le hcI L.succ_pos hmI hI
  let B : CompleteNoetherianLocalAlgebra E :=
    { R := S
      complete := hc
      lam := fun o ho => by rw [hmem, hπSo]; exact mem_lam.2 ho
      res := fun b => ⟨πS b, by rw [hmem, map_sub, hπSo, sub_self]; exact Ideal.zero_mem _⟩ }
  have hfS : ∀ x, f x ∈ S := by
    have hgen : ∀ d, ∀ x ∈ (G : Set A₀.R) ^ d, f x ∈ S := by
      intro d
      induction d with
      | zero => intro x hx; rw [pow_zero, Set.mem_one] at hx; rw [hx, map_one]; exact one_mem S
      | succ d ih =>
        intro x hx
        rw [pow_succ, Set.mem_mul] at hx
        obtain ⟨y, hy, z, hz, rfl⟩ := hx
        rw [map_mul]
        exact mul_mem (ih y hy) (Algebra.subset_adjoin (Or.inl ⟨z, hz, rfl⟩))
    have hN : ∀ x, ∃ o : OE E, x - algebraMap _ A₀.R o ∈ N := fun x => by
      obtain ⟨o, ho⟩ := pt_int π A₀ f hf x
      refine ⟨o, ?_⟩
      simp [N, RingHom.mem_ker, map_sub, hf, ho]
    have step : ∀ d, ∀ x, ∃ b ∈ S, ∃ e ∈ N ^ d, f x = b + f e := by
      intro d
      induction d with
      | zero => exact fun x => ⟨0, zero_mem _, x, by simp, by simp⟩
      | succ d ih =>
        intro x
        obtain ⟨b, hb, e, he, hx⟩ := ih x
        suffices h : ∀ e ∈ N ^ d, ∃ b ∈ S, ∃ e' ∈ N ^ (d + 1), f e = b + f e' by
          obtain ⟨b', hb', e', he', h'⟩ := h e he
          exact ⟨b + b', add_mem hb hb', e', he', by rw [hx, h', add_assoc]⟩
        intro e he
        rw [← hG, Submodule.span_pow] at he
        induction he using Submodule.span_induction with
        | mem y hy => exact ⟨f y, hgen d y hy, 0, zero_mem _, by simp⟩
        | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
        | add y z _ _ hy hz =>
          obtain ⟨b1, hb1, e1, he1, h1⟩ := hy
          obtain ⟨b2, hb2, e2, he2, h2⟩ := hz
          exact ⟨b1 + b2, add_mem hb1 hb2, e1 + e2, add_mem he1 he2, by simp [h1, h2]; ring⟩
        | smul r y hy ihy =>
          obtain ⟨b1, hb1, e1, he1, h1⟩ := ihy
          obtain ⟨o, ho⟩ := hN r
          have hyd : y ∈ N ^ d := by rw [← hG, Submodule.span_pow]; exact hy
          refine ⟨algebraMap _ A o * b1, mul_mem (S.algebraMap_mem o) hb1,
            algebraMap _ A₀.R o * e1 + (r - algebraMap _ A₀.R o) * y, add_mem (Ideal.mul_mem_left _ _ he1)
              (by rw [pow_succ']; exact Ideal.mul_mem_mul ho hyd), ?_⟩
          simp only [smul_eq_mul, map_add, map_mul, map_sub, h1, hf, halg]
          ring
    have : IsArtinianRing A := IsArtinianRing.of_finite E A
    obtain ⟨L, hL⟩ := IsArtinianRing.isNilpotent_nilradical (R := A)
    intro x
    obtain ⟨b, hb, e, he, hx⟩ := step L x
    have h1 : N.map f ≤ nilradical A := Ideal.map_le_iff_le_comap.2 fun y hy => nilp π (by simpa [N] using hy)
    have h2 := Ideal.pow_right_mono h1 L (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem f he)
    rw [hL] at h2
    rwa [hx, (Submodule.mem_bot A).1 h2, add_zero]
  refine ⟨B, S.val.toRingHom, f.codRestrict S hfS, Subtype.val_injective, halg, RingHom.ext fun x => rfl,
    fun x hx => ?_, fun t ht => ⟨⟨t, Algebra.subset_adjoin (Or.inr ht)⟩, rfl⟩⟩
  show f.codRestrict S hfS x ∈ maximalIdeal S
  rw [hmem]
  by_contra hu
  rw [mem_maximalIdeal, mem_nonunits_iff, not_not] at hu
  set o := πS (f.codRestrict S hfS x) with ho
  have h1 : IsUnit (x - algebraMap _ A₀.R o) := by
    by_contra hn
    have : algebraMap _ A₀.R o ∈ maximalIdeal A₀.R := by
      simpa using sub_mem hx ((mem_maximalIdeal _).2 hn)
    exact (mem_maximalIdeal _).1 this (hu.map _)
  have h2 : π (f x) = iE E o := hπS (f.codRestrict S hfS x)
  have h3 := (h1.map f).map π
  rw [map_sub, hf, map_sub, AlgHom.commutes, h2] at h3
  simp at h3

end ArtinGaloisProofs.PolarizedExtensionReduction
