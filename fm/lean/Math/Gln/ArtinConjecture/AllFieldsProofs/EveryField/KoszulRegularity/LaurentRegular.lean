import Gln.ArtinConjecture.AllFieldsProofs.EveryField.KoszulRegularity.ElementarySymmetricRegular
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.KoszulCohomologyAnnihilator
open MvPolynomial ArtinAllFields.EF.Sh

variable {R ι : Type} [CommRing R] {N : ℕ} (s : ι × Fin N → R)

theorem esym_eq_elementarySymm_succ {B : Type} [CommRing B] (x : Fin N → B) (i : Fin N) : esym x i = es x (i + 1) := rfl

theorem map_esym {B C : Type} [CommRing B] [CommRing C] (f : B →+* C) (x : Fin N → B) (i : Fin N) : f (esym x i) = esym (fun k => f (x k)) i :=
  map_elementarySymm f x _

def pu (q : ι × Fin N) : MvPolynomial (ι × Fin N) R := esym (fun i => X (q.1, i)) q.2 - C (s q)

def lu (q : ι × Fin N) : AddMonoidAlgebra R (ι × Fin N → ℤ) :=
  esym (fun i => AddMonoidAlgebra.single (Pi.single (q.1, i) 1) 1) q.2 - algebraMap R _ (s q)

theorem exists_split (R : Type) [CommRing R] {ι : Type} {N : ℕ} (j : ι) :
    ∃ e : MvPolynomial (ι × Fin N) R ≃+* MvPolynomial (Fin N) (MvPolynomial {q : ι × Fin N // q.1 ≠ j} R),
      (∀ i, e (X (j, i)) = X i) ∧ (∀ q : {q : ι × Fin N // q.1 ≠ j}, e (X q.1) = C (X q)) ∧ ∀ a, e (C a) = C (C a) := by
  let τ := {q : ι × Fin N // q.1 ≠ j}
  let fw : MvPolynomial (ι × Fin N) R →ₐ[R] MvPolynomial (Fin N) (MvPolynomial τ R) :=
    aeval fun q => if h : q.1 = j then X q.2 else C (X ⟨q, h⟩)
  let bw : MvPolynomial (Fin N) (MvPolynomial τ R) →+* MvPolynomial (ι × Fin N) R :=
    eval₂Hom (rename (R := R) (Subtype.val : τ → ι × Fin N)).toRingHom fun i => X (j, i)
  have bf : bw.comp fw.toRingHom = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun a => by simp [bw, fw]) fun q => ?_
    by_cases h : q.1 = j
    · simp [bw, fw, h, Prod.ext_iff]
      rw [← h]
    · simp [bw, fw, h]
  have fb : fw.toRingHom.comp bw = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => by simp [bw, fw]
    have : (fw.toRingHom.comp bw).comp C = (C : MvPolynomial τ R →+* MvPolynomial (Fin N) (MvPolynomial τ R)) := by
      refine MvPolynomial.ringHom_ext (fun a => by simp [bw, fw]) fun q => by simp [bw, fw, q.2]
    exact RingHom.congr_fun this a
  let e : MvPolynomial (ι × Fin N) R ≃+* MvPolynomial (Fin N) (MvPolynomial τ R) := RingEquiv.ofRingHom fw.toRingHom bw fb bf
  refine ⟨e, fun i => ?_, fun q => ?_, fun a => ?_⟩
  · simp [e, fw]
  · simp [e, fw, q.2]
  · simp [e, fw]

theorem pu_nonZeroDivisor_mod_span {S : Finset (ι × Fin N)} (j : ι) (k : Fin N) (hS : ∀ i, (j, i) ∈ S ↔ i < k) :
    Nzd (Ideal.span (pu s '' (S : Set (ι × Fin N)))) (pu s (j, k)) := by
  let τ := {q : ι × Fin N // q.1 ≠ j}
  obtain ⟨e, e1, e2, e3⟩ := exists_split R (N := N) j
  let eR : MvPolynomial (ι × Fin N) R →+* MvPolynomial (Fin N) (MvPolynomial τ R) := e.toRingHom
  have eRa : ∀ x, eR x = e x := fun _ => rfl
  let uA : τ → MvPolynomial τ R := fun q => esym (fun i => X ⟨(q.1.1, i), q.2⟩) q.1.2 - C (s q.1)
  have eu : ∀ q : τ, e (pu s q.1) = C (uA q) := fun q => by
    show eR (pu s q.1) = _
    simp only [pu, uA, map_sub, map_esym]
    refine congrArg₂ _ (congrArg (fun f => esym f q.1.2) (funext fun i => e2 ⟨(q.1.1, i), q.2⟩)) (e3 _)
  let I0 : Ideal (MvPolynomial τ R) := Ideal.span (uA '' {q | q.1 ∈ S})
  let φ : MvPolynomial (Fin N) (MvPolynomial τ R) →+* MvPolynomial (Fin N) (MvPolynomial τ R ⧸ I0) := MvPolynomial.map (Ideal.Quotient.mk I0)
  let ψ : MvPolynomial (ι × Fin N) R →+* MvPolynomial (Fin N) (MvPolynomial τ R ⧸ I0) := φ.comp eR
  have sψ : Function.Surjective ψ := (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective).comp e.surjective
  let s' : ℕ → MvPolynomial τ R ⧸ I0 := fun m =>
    if hm : 1 ≤ m ∧ m ≤ N then Ideal.Quotient.mk I0 (C (s (j, ⟨m - 1, by omega⟩))) else 0
  have hb : ∀ i : Fin N, ψ (pu s (j, i)) = uu N s' (i + 1) := fun i => by
    simp only [pu, uu, map_sub, map_esym, esym_eq_elementarySymm_succ, ψ, RingHom.comp_apply, map_elementarySymm]
    refine congrArg₂ _ (congrArg (fun f => es f ((i : ℕ) + 1)) (funext fun a => ?_)) ?_
    · show φ (e (X (j, a))) = _
      rw [e1]; simp [φ]
    · show φ (e (C (s (j, i)))) = _
      rw [e3]
      simp only [φ, MvPolynomial.map_C, s']
      rw [dif_pos ⟨by omega, by have := i.2; omega⟩]
      simp
  have ho : ∀ q : τ, q.1 ∈ S → ψ (pu s q.1) = 0 := fun q hq => by
    show φ (e (pu s q.1)) = 0
    rw [eu]
    simp only [φ, MvPolynomial.map_C]
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_image_of_mem uA (show q ∈ {q : τ | q.1 ∈ S} from hq))), map_zero]
  set J := Ideal.span (pu s '' (S : Set (ι × Fin N)))
  have mJ : J.map ψ = ShiftedEsymmIdeal N s' k := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨⟨a, i⟩, hq, rfl⟩, rfl⟩
      by_cases ha : a = j
      · subst ha
        rw [hb]
        have : (i : ℕ) < k := (hS i).1 hq
        exact Ideal.subset_span ⟨i + 1, ⟨by omega, by omega⟩, rfl⟩
      · rw [ho ⟨(a, i), ha⟩ hq]; exact zero_mem _
    · rw [ShiftedEsymmIdeal, Ideal.span_le]
      rintro _ ⟨m, ⟨m1, m2⟩, rfl⟩
      have hm : m - 1 < N := by have := k.2; omega
      rw [show uu N s' m = ψ (pu s (j, ⟨m - 1, hm⟩)) by rw [hb]; congr 1; simp; omega]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, (hS _).2 (show m - 1 < (k : ℕ) by omega), rfl⟩)
  have kJ : RingHom.ker ψ ≤ J := by
    intro b hb0
    have m : e b ∈ RingHom.ker φ := hb0
    rw [MvPolynomial.ker_map, Ideal.mk_ker] at m
    have le : I0.map (C : MvPolynomial τ R →+* _) ≤ J.map eR := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      rw [← eu, ← eRa]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨q.1, hq, rfl⟩)
    obtain ⟨c, hc, ec⟩ := (Ideal.mem_map_iff_of_surjective eR e.surjective).1 (le m)
    exact e.injective ec ▸ hc
  intro b m
  have m' : ψ b ∈ J.map ψ := by
    rw [mJ]
    refine (regular N _ s').1 k k.2 _ ?_
    rw [← hb k, ← map_mul, ← mJ]
    exact Ideal.mem_map_of_mem _ m
  have := (Ideal.comap_map_of_surjective ψ sψ J).le m'
  exact (sup_le le_rfl kJ : J ⊔ Ideal.comap ψ ⊥ ≤ J) this

variable [Fintype ι]

theorem lu_nonZeroDivisor_mod_span {S : Finset (ι × Fin N)} (j : ι) (k : Fin N) (hS : ∀ i, (j, i) ∈ S ↔ i < k) :
    Nzd (Ideal.span (lu s '' (S : Set (ι × Fin N)))) (lu s (j, k)) := by
  let f : MvPolynomial (ι × Fin N) R →ₐ[R] AddMonoidAlgebra R (ι × Fin N → ℤ) :=
    aeval fun q => AddMonoidAlgebra.single (Pi.single q 1) 1
  have fu : ∀ q, f (pu s q) = lu s q := fun q => by
    show f.toRingHom (pu s q) = _
    rw [pu, lu, map_sub, map_esym]
    simp [f]
  have fm : ∀ m : (ι × Fin N) →₀ ℕ, f (monomial m 1) = AddMonoidAlgebra.single (fun q => (m q : ℤ)) 1 := fun m => by
    induction m using Finsupp.induction with
    | zero => rw [show monomial (0 : (ι × Fin N) →₀ ℕ) (1 : R) = 1 from rfl, map_one]; rfl
    | single_add a b m _ _ ih =>
      rw [show monomial (Finsupp.single a b + m) (1 : R) = X a ^ b * monomial m 1 by simp [X_pow_eq_monomial, monomial_mul],
        map_mul, ih, map_pow, show f (X a) = _ from aeval_X _ a, AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1
      funext q
      by_cases hq : q = a <;> simp [hq, Finsupp.single_apply, Ne.symm]
  have inj : Function.Injective f := by
    have : ∀ P, f P = AddMonoidAlgebra.mapDomain (fun (m : (ι × Fin N) →₀ ℕ) q => (m q : ℤ)) P := fun P => by
      induction P using MvPolynomial.induction_on' with
      | monomial m a =>
        rw [show monomial m a = a • monomial m (1 : R) by simp [smul_monomial], map_smul, fm]
        simp [AddMonoidAlgebra.smul_single', MvPolynomial.monomial, smul_monomial]
      | add P Q hP hQ => rw [map_add, hP, hQ]; exact (AddMonoidAlgebra.mapDomain_add _ P Q).symm
    intro P Q e
    rw [this, this] at e
    exact AddMonoidAlgebra.mapDomain_injective (fun m m' h => Finsupp.ext fun q => by simpa using congrFun h q) e
  let W : AddMonoidAlgebra R (ι × Fin N → ℤ) := AddMonoidAlgebra.single (fun _ => 1) 1
  have uW : IsUnit W := IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (fun _ => -1) 1)
    (by rw [AddMonoidAlgebra.single_mul_single, one_mul]; congr 1)
  obtain ⟨M, hM⟩ : ∃ M : MvPolynomial (ι × Fin N) R, f M = W :=
    ⟨monomial (Finsupp.equivFunOnFinite.symm fun _ => 1) 1, by rw [fm]; simp [W]⟩
  have clear : ∀ c, ∃ n, ∀ m ≥ n, ∃ c', f c' = W ^ m * c := by
    intro c
    induction c using AddMonoidAlgebra.induction_on with
    | of v =>
      refine ⟨∑ q, (-(Multiplicative.toAdd v q)).toNat, fun m hm =>
        ⟨monomial (Finsupp.equivFunOnFinite.symm fun q => (m + Multiplicative.toAdd v q).toNat) 1, ?_⟩⟩
      rw [fm, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.of_apply, AddMonoidAlgebra.single_mul_single, one_pow, one_mul]
      congr 1
      funext q
      have : (-(Multiplicative.toAdd v q)).toNat ≤ m :=
        (Finset.single_le_sum (f := fun q => (-(Multiplicative.toAdd v q)).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)).trans hm
      have hv : Multiplicative.toAdd v q = v q := rfl
      simp
      omega
    | add a b ha hb =>
      obtain ⟨n, ha⟩ := ha
      obtain ⟨n', hb⟩ := hb
      refine ⟨max n n', fun m hm => ?_⟩
      obtain ⟨a', ea⟩ := ha m (le_of_max_le_left hm)
      obtain ⟨b', eb⟩ := hb m (le_of_max_le_right hm)
      exact ⟨a' + b', by rw [map_add, ea, eb, mul_add]⟩
    | smul r a ha =>
      obtain ⟨n, ha⟩ := ha
      refine ⟨n, fun m hm => ?_⟩
      obtain ⟨a', ea⟩ := ha m hm
      exact ⟨r • a', by rw [map_smul, ea, mul_smul_comm]⟩
  set J := Ideal.span (pu s '' (S : Set (ι × Fin N)))
  have mapJ : Ideal.span (lu s '' (S : Set (ι × Fin N))) = J.map f.toRingHom := by
    rw [Ideal.map_span, ← Set.image_comp]
    exact congrArg Ideal.span (Set.image_congr fun q _ => (fu q).symm)
  have back : ∀ x ∈ J.map f.toRingHom, ∃ n, ∀ m ≥ n, ∃ b ∈ J, f b = W ^ m * x := by
    intro x hx
    rw [Ideal.map_span] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      exact ⟨0, fun m _ => ⟨M ^ m * b, Ideal.mul_mem_left _ _ (Ideal.subset_span hb), by rw [map_mul, map_pow, hM]; rfl⟩⟩
    | zero => exact ⟨0, fun m _ => ⟨0, zero_mem _, by simp⟩⟩
    | add x y _ _ hx hy =>
      obtain ⟨n, hx⟩ := hx
      obtain ⟨n', hy⟩ := hy
      refine ⟨max n n', fun m hm => ?_⟩
      obtain ⟨a, ha, ea⟩ := hx m (le_of_max_le_left hm)
      obtain ⟨b, hb, eb⟩ := hy m (le_of_max_le_right hm)
      exact ⟨a + b, add_mem ha hb, by rw [map_add, ea, eb, mul_add]⟩
    | smul r x _ hx =>
      obtain ⟨n, hx⟩ := hx
      obtain ⟨n', hr⟩ := clear r
      refine ⟨n + n', fun m hm => ?_⟩
      obtain ⟨a, ha, ea⟩ := hx (m - n') (by omega)
      obtain ⟨r', er⟩ := hr n' le_rfl
      refine ⟨r' * a, Ideal.mul_mem_left _ _ ha, ?_⟩
      rw [map_mul, ea, er, smul_eq_mul, show m = n' + (m - n') by omega, pow_add, Nat.add_sub_cancel_left]
      ring
  intro b hb
  rw [mapJ] at hb ⊢
  obtain ⟨n, hn⟩ := back _ hb
  obtain ⟨n', hn'⟩ := clear b
  obtain ⟨a, ha, ea⟩ := hn (max n n') (le_max_left _ _)
  obtain ⟨b', eb⟩ := hn' (max n n') (le_max_right _ _)
  have : pu s (j, k) * b' = a := inj (by rw [map_mul, fu, eb, ea]; ring)
  have mb : b' ∈ J := pu_nonZeroDivisor_mod_span s j k hS _ (this ▸ ha)

  have m2 : W ^ max n n' * b ∈ J.map f.toRingHom := eb ▸ Ideal.mem_map_of_mem _ mb
  exact (Ideal.unit_mul_mem_iff_mem _ (uW.pow _)).1 m2

theorem exists_order : ∃ l : List (ι × Fin N), l.Nodup ∧ (∀ a, a ∈ l) ∧
    ∀ pre a post, l = pre ++ a :: post → Nzd (Ideal.span (lu s '' (pre.toFinset : Set (ι × Fin N)))) (lu s a) := by
  let l : List (ι × Fin N) := (Finset.univ : Finset ι).toList.flatMap fun j => (List.finRange N).map fun i => (j, i)
  have all : ∀ a, a ∈ l := fun a => by simp [l, Prod.ext_iff]
  have pw : l.Pairwise fun x y => x ≠ y ∧ (x.1 = y.1 → x.2 < y.2) := by
    refine List.pairwise_flatMap.2 ⟨fun j _ => ?_, (Finset.nodup_toList _).imp fun {a b} ne => ?_⟩
    · rw [List.pairwise_map]
      exact (List.pairwise_lt_finRange N).imp fun {a b} lt => ⟨by simp [lt.ne], fun _ => lt⟩
    · intro x hx y hy
      simp only [List.mem_map] at hx hy
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, rfl⟩ := hy
      exact ⟨by simp [ne], fun e => absurd e ne⟩
  refine ⟨l, pw.imp And.left, all, fun pre a post e => lu_nonZeroDivisor_mod_span s a.1 a.2 fun i => ?_⟩
  rw [e, List.pairwise_append, List.pairwise_cons] at pw
  obtain ⟨_, ⟨h2, _⟩, h3⟩ := pw
  refine ⟨fun m => (h3 (a.1, i) (by simpa using m) a List.mem_cons_self).2 rfl, fun lt => ?_⟩
  have := all (a.1, i)
  rw [e, List.mem_append, List.mem_cons] at this
  rcases this with m | m | m
  · simpa using m
  · exact absurd (congrArg Prod.snd m) lt.ne
  · exact absurd ((h2 _ m).2 rfl) lt.asymm

end ArtinAllFieldsProofs.KoszulCohomologyAnnihilator
