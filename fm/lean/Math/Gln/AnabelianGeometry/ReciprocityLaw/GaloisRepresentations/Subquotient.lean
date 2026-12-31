import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
open Matrix Polynomial

namespace Subquotient
variable {G k : Type} [Monoid G] [Field k] {m n : ℕ}

theorem isNilpotent_of_trace_eq_zero [CharZero k] {M : Matrix (Fin n) (Fin n) k}
    (h : ∀ p : k[X], (aeval M (p * X)).trace = 0) : IsNilpotent M := by
  obtain ⟨q, hq, hX⟩ := M.charpoly.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    M.charpoly_monic.ne_zero 0
  rw [C_0, sub_zero] at hq hX
  generalize M.charpoly.rootMultiplicity 0 = d at hq
  obtain ⟨a, b, hab⟩ : IsCoprime (X ^ (d + 1)) q :=
    (irreducible_X.coprime_iff_not_dvd.2 hX).pow_left
  have hfix : aeval M (X ^ d : k[X]) * aeval M (a * X ^ d * X) = aeval M (X ^ d : k[X]) := by
    rw [← map_mul, show X ^ d * (a * X ^ d * X) = X ^ d - b * M.charpoly by
      linear_combination X ^ d * hab + b * hq]
    simp [aeval_self_charpoly]
  have hidem : IsIdempotentElem (aeval M (a * X ^ d * X)) := by
    unfold IsIdempotentElem
    nth_rw 1 3 [mul_right_comm a]
    rw [map_mul, mul_assoc, hfix]
  have hzero : toLin' (aeval M (a * X ^ d * X)) = 0 :=
    LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero (hidem.map toLinAlgEquiv')
      (by rw [trace_toLin'_eq, h])
  rw [toLin'.map_eq_zero_iff.1 hzero] at hfix
  exact ⟨d, by simpa using hfix.symm⟩

def action (r : G →* GL (Fin n) k) : MonoidAlgebra k G →ₐ[k] Matrix (Fin n) (Fin n) k :=
  MonoidAlgebra.lift k _ G ((Units.coeHom _).comp r)

@[simp] theorem action_single (r : G →* GL (Fin n) k) (g : G) (c : k) :
    action r (.single g c) = c • (r g).val := by
  simp [action]

def orbitMap (r : G →* GL (Fin n) k) (x : Fin n → k) :
    MonoidAlgebra k G →ₗ[k] (Fin n → k) where
  toFun a := action r a *ᵥ x
  map_add' a b := by simp [add_mulVec]
  map_smul' c a := by simp [smul_mulVec]

@[simp] theorem orbitMap_apply (r : G →* GL (Fin n) k) (x : Fin n → k) (a : MonoidAlgebra k G) :
    orbitMap r x a = action r a *ᵥ x := rfl

theorem orbitMap_surjective {r : G →* GL (Fin n) k} (hr : AbelianCuspForms.Irreducible r) {x : Fin n → k}
    (hx : x ≠ 0) : Function.Surjective (orbitMap r x) := by
  refine LinearMap.range_eq_top.1 ((hr.2 _ ?_).resolve_left fun h => hx ?_)
  · rintro g _ ⟨a, rfl⟩
    exact ⟨.single g 1 * a, by simp⟩
  · simpa using LinearMap.congr_fun (LinearMap.range_eq_bot.1 h) 1

theorem charpoly_eq_of_annihilator_le {s : G →* GL (Fin n) k} {u : G →* GL (Fin m) k}
    (hs : AbelianCuspForms.Irreducible s) (hu : AbelianCuspForms.Irreducible u) {y : Fin n → k} {x : Fin m → k}
    (hx : x ≠ 0) (h : ∀ a, action s a *ᵥ y = 0 → action u a *ᵥ x = 0) (g : G) :
    (u g).val.charpoly = (s g).val.charpoly := by
  have hy := orbitMap_surjective hs (x := y) fun hy => hx (by simpa [hy] using h 1)
  have hle : LinearMap.ker (orbitMap s y) ≤ LinearMap.ker (orbitMap u x) := h
  obtain ⟨T, hT⟩ : ∃ T : (Fin n → k) →ₗ[k] (Fin m → k),
      ∀ a, T (orbitMap s y a) = orbitMap u x a :=
    ⟨(LinearMap.ker (orbitMap s y)).liftQ (orbitMap u x) hle ∘ₗ
      ((orbitMap s y).quotKerEquivOfSurjective hy).symm.toLinearMap,
      fun a => by simp [-orbitMap_apply]⟩
  have hcomm (g z) : T ((s g).val *ᵥ z) = (u g).val *ᵥ T z := by
    obtain ⟨a, rfl⟩ := hy z
    rw [hT]
    simpa using hT (.single g 1 * a)
  have hinj : LinearMap.ker T = ⊥ :=
    (hs.2 _ fun g z hz => by simp [hcomm, LinearMap.mem_ker.1 hz]).resolve_right fun h =>
      hx (by simpa [LinearMap.ker_eq_top.1 h] using (hT 1).symm)
  let e := LinearEquiv.ofBijective T ⟨LinearMap.ker_eq_bot.1 hinj, fun z =>
    (orbitMap_surjective hu hx z).elim fun a ha => ⟨_, (hT a).trans ha⟩⟩
  rw [← charpoly_toLin', ← charpoly_toLin', ← e.charpoly_conj]
  refine congrArg _ (LinearMap.ext fun z => ?_)
  obtain ⟨z, rfl⟩ := e.surjective z
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
  exact (hcomm g z).symm

variable {ι : Type} [Fintype ι] {d : ι → ℕ} {s : ∀ i, G →* GL (Fin (d i)) k}
  {u : G →* GL (Fin m) k}

theorem exists_action_eq_zero (hs : ∀ i, AbelianCuspForms.Irreducible (s i)) (hu : AbelianCuspForms.Irreducible u)
    (hne : ¬∃ i, ∀ g, (u g).val.charpoly = (s i g).val.charpoly) {x : Fin m → k} (hx : x ≠ 0) :
    ∃ a, action u a *ᵥ x = x ∧ ∀ i, action (s i) a = 0 := by
  classical
  have key (S : Finset (Σ i, Fin (d i))) :
      ∃ a, action u a *ᵥ x ≠ 0 ∧ ∀ p ∈ S, action (s p.1) a *ᵥ Pi.single p.2 1 = 0 := by
    induction S using Finset.induction with
    | empty => exact ⟨1, by simpa⟩
    | insert p S _ ih =>
      obtain ⟨a, ha, haS⟩ := ih
      by_contra hcon
      refine hne ⟨p.1, charpoly_eq_of_annihilator_le (hs _) hu ha
        (y := action (s p.1) a *ᵥ Pi.single p.2 1) fun b hb => ?_⟩
      by_contra hb'
      refine hcon ⟨b * a, ?_⟩
      simp only [map_mul, ← mulVec_mulVec, Finset.forall_mem_insert]
      exact ⟨hb', hb, fun q hq => by rw [haS q hq, mulVec_zero]⟩
  obtain ⟨a, ha, haS⟩ := key .univ
  obtain ⟨b, hb⟩ := orbitMap_surjective hu ha x
  refine ⟨b * a, by simpa using hb, fun i => ext_of_mulVec_single fun j => ?_⟩
  rw [map_mul, ← mulVec_mulVec, haS ⟨i, j⟩ (Finset.mem_univ _), mulVec_zero, zero_mulVec]

theorem trace_action_eq_sum {t : G →* GL (Fin n) k}
    (ht : ∀ g, (t g).val.charpoly = ∏ i, (s i g).val.charpoly) (a : MonoidAlgebra k G) :
    (action t a).trace = ∑ i, (action (s i) a).trace := by
  have h (g) : (t g).val.trace = ∑ i, (s i g).val.trace := by
    simp [trace_eq_neg_charpoly_nextCoeff, ht,
      Monic.nextCoeff_prod _ _ fun i _ => (s i g).val.charpoly_monic]
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, Finset.sum_add_distrib]
  | single g c => simp [h, Finset.mul_sum]

theorem exists_charpoly_eq [CharZero k] {t : G →* GL (Fin n) k}
    (hs : ∀ i, AbelianCuspForms.Irreducible (s i)) (hu : AbelianCuspForms.Irreducible u)
    (ht : ∀ g, (t g).val.charpoly = ∏ i, (s i g).val.charpoly)
    (hut : ∀ a, action t a = 0 → action u a = 0) :
    ∃ i, ∀ g, (u g).val.charpoly = (s i g).val.charpoly := by
  by_contra hne
  have : Nonempty (Fin m) := ⟨⟨0, hu.1⟩⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : Fin m → k)
  obtain ⟨a, hax, ha⟩ := exists_action_eq_zero hs hu hne hx
  obtain ⟨j, hj⟩ : IsNilpotent (action t a) := isNilpotent_of_trace_eq_zero fun p => by
    rw [aeval_algHom_apply, trace_action_eq_sum ht]
    simp [ha]
  have hpow (j : ℕ) : action u (a ^ j) *ᵥ x = x := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, map_mul, ← mulVec_mulVec, hax, ih]
  exact hx (by rw [← hpow j, hut _ (by rwa [map_pow]), zero_mulVec])

theorem action_eq_zero {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]
    {s : AbelianCuspForms.Rep K ℓ m} {t : AbelianCuspForms.Rep K ℓ n} (h : IsSubquotient s t)
    {a : MonoidAlgebra (PadicAlgCl ℓ) (GaloisGroup K)} (ha : action t.toMonoidHom a = 0) :
    action s.toMonoidHom a = 0 := by
  obtain ⟨V, π, -, hV, hπ⟩ := h
  refine ext_iff_mulVec.2 fun y => ?_
  obtain ⟨x, hx, rfl⟩ : y ∈ V.map π := hV ▸ Submodule.mem_top
  have key (b) : action s.toMonoidHom b *ᵥ π x = π (action t.toMonoidHom b *ᵥ x) := by
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b c hb hc => simp only [map_add, add_mulVec, hb, hc]
    | single g c => simp [smul_mulVec, hπ g x hx]
  rw [key, ha, zero_mulVec, zero_mulVec, map_zero]

end Subquotient

theorem abelianSubquotient (h : JordanHolder) : AbelianSubquotient := by
  rintro K _ _ ℓ n N _ s t hst ⟨r, P, m, d, c, hc, ht⟩
  obtain ⟨r', m', u, hu, hs⟩ := h K ℓ n s
  choose f hf using fun j => Subquotient.exists_charpoly_eq (s := fun i => (c i).toMonoidHom)
    (u := (u j).toMonoidHom) (t := t.toMonoidHom) (fun i => (hc i).2.1) (hu j).1 ht
    fun _ ha => Subquotient.action_eq_zero (hu j).2 (Subquotient.action_eq_zero hst ha)
  exact ⟨r', P ∘ f, m ∘ f, d ∘ f, fun j => c (f j), fun j => hc (f j),
    fun σ => (hs σ).trans (Finset.prod_congr rfl fun j _ => hf j σ)⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
