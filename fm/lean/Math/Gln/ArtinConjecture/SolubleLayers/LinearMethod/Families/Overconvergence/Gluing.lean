import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.Limits
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.Laurent
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
namespace ArtinSoluble.L.Fam
open IsLocalRing Filter Ultra LaurentCoefficients
variable {p : ℕ} [Fact p.Prime] {G A R I : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [PComplete p R] [IsAdicComplete (maximalIdeal R) R]

namespace LaurentCoefficients
variable (E) in
def Sol (a : Idx G → A) (J : Ideal A) : Prop := ∃ F, ∀ i, a i - cf A E i F ∈ J

variable {a : Idx G → A} {J : Ideal A}

theorem Sol.inf (h : Sol E a J) (f : A →+* R) [IsLocalHom f] (sur : ∀ r, ∃ b, ¬ IsUnit (f b - r)) {Θ} (e : ∀ i, f (a i) = cf R E i Θ) (n : ℕ) :
    Sol E a ((maximalIdeal R ^ n).comap f ⊓ J) := by
  induction n with
  | zero => simpa using h
  | succ n h =>
  obtain ⟨F, h⟩ := h
  by_cases! k : ∀ d ∈ (maximalIdeal R ^ n).comap f ⊓ J, f d ∈ maximalIdeal R ^ (n + 1)
  · exact ⟨F, fun i => ⟨k _ (h i), (h i).2⟩⟩
  obtain ⟨d, ⟨(m : f d ∈ maximalIdeal R ^ n), mJ⟩, k⟩ := k
  have le : maximalIdeal R ^ n ≤ .span {f d} := by
    obtain ⟨c, e⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd _).1 m
    rw [e, Ideal.span_singleton_mul_right_unit, Ideal.span_singleton_generator]
    by_contra u
    exact k (by rw [e, pow_succ]; exact Ideal.mul_mem_mul (Submodule.IsPrincipal.generator_mem _) u)
  have e (i) : f (a i - cf A E i F) = cf R E i (Θ - E.spec f F) := by simp only [map_sub, e, laurentCoeff_specialisation]
  have := (mem_iff E).2 fun i => e i ▸ le (h i).1
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at this
  obtain ⟨X, eX⟩ := this
  have : PComplete p (ResidueField R) := have := Iwasawa.charP_residueField R (Fact.out : p.Prime); .of_charP
  obtain ⟨Y, eY⟩ := E.spec_surjective ((residue R).comp f) (residue_surjective.forall.2 fun r => (sur r).imp fun _ => Ideal.Quotient.eq.2)
    (E.spec (residue R) X)
  refine ⟨F + d • Y, fun i => ?_⟩
  rw [map_add, map_smul, ← sub_sub, smul_eq_mul]
  refine ⟨Ideal.mem_comap.2 ?_, J.sub_mem (h i).2 (J.mul_mem_right _ mJ)⟩
  rw [map_sub, e, eX, ← Algebra.smul_def, map_smul, map_mul, smul_eq_mul, ← mul_sub, pow_succ]
  have := congrArg (cf _ E i) eY
  rw [laurentCoeff_specialisation, laurentCoeff_specialisation] at this
  exact Ideal.mul_mem_mul m (Ideal.Quotient.eq.1 this.symm)

theorem exists_of_sol (h : ∀ n : ℕ, Sol E a (maximalIdeal A ^ n)) : ∃ F, ∀ i, a i = cf A E i F := by
  choose F h using h
  obtain ⟨X, k⟩ := IsPrecomplete.prec' (I := E.𝕀 A) F fun {m n} le => by
    have := (mem_iff E (x := F m - F n) (J := maximalIdeal A ^ m)).2 fun i => by simpa using sub_mem (Ideal.pow_le_pow_right le (h n i)) (h m i)
    rw [Ideal.map_pow] at this
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun a m => ?_) m this
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply A (Iwasawa A G)]
    exact Ideal.mem_map_of_mem _ (E.algebraMap_mem_I m)
  refine ⟨X, fun i => eq_of_pow fun n => ?_⟩
  obtain ⟨N, s, le⟩ := ((eventually_cf_mem_maximalIdeal_pow A E i n).and (eventually_ge_atTop n)).exists
  simpa using add_mem (Ideal.pow_le_pow_right le (h N i)) (s (F N - X) (by simpa [SModEq.sub_mem] using k N))

theorem hasLim_laurentCoeff {ι : R →+* ℂ_[p]} {ι' : A →+* Ultra ℂ_[p]} (inj : Function.Injective ι') (l : (ℕ → R) →+* A) [IsLocalHom (l.comp (Pi.constRingHom ℕ R))]
    (hl : ∀ a, HasLim (fun j => ι (a j)) (ι' (l a))) {c m : ℕ} {x : ℕ → E.𝔸 R} {y : E.𝔸 A} {a : ℕ → ℕ → Iwasawa R G} {b}
    (hx : ∀ᶠ j in hyperfilter ℕ, Bdry.HasExp c m (x j) (a j)) (hy : Bdry.HasExp c m y b)
    (h : ∀ k U g, HasLim (fun j => ι ((Iwasawa.proj U (a j k)).coeff g)) (ι' ((Iwasawa.proj U (b k)).coeff g))) (i) :
    HasLim (fun j => ι (cf R E i (x j))) (ι' (cf A E i y)) := by
  classical
  obtain ⟨r, k, e⟩ : ∃ r : ℕ → ℕ, (∀ j, Bdry.HasExp c m (x (r j)) (a (r j))) ∧ ∀ᶠ j in hyperfilter ℕ, r j = j := by
    obtain ⟨j₀, h⟩ := hx.exists
    exact ⟨fun j => if Bdry.HasExp c m (x j) (a j) then j else j₀, fun j => by dsimp only; split_ifs <;> assumption, hx.mono fun _ h => if_pos h⟩
  rw [laurentCoeff_limit₂ E i l k hy fun k U g => inj ((h k U g).unique ((hl _).congr (e.mono fun _ e => by rw [e])))]
  exact (hl _).congr (e.mono fun _ e => by rw [e])

theorem glue {R : I → Type} [∀ x, CommRing (R x)] [∀ x, IsDomain (R x)] [∀ x, IsDiscreteValuationRing (R x)] [∀ x, PComplete p (R x)]
    [∀ x, IsAdicComplete (maximalIdeal (R x)) (R x)] (f : ∀ x, A →+* R x) [∀ x, IsLocalHom (f x)] (sur : ∀ x r, ∃ b, ¬ IsUnit (f x b - r))
    (hf : ∀ a, (∀ x, f x a = 0) → a = 0) (Θ : ∀ x, E.𝔸 (R x)) (h : ∀ i, ∃ a, ∀ x, f x a = cf _ E i (Θ x)) : ∃ F, ∀ x, E.spec (f x) F = Θ x := by
  choose a h using h
  let J (s : Finset (I × ℕ)) := s.inf fun x => (maximalIdeal _ ^ x.2).comap (f x.1)
  have sol (s) : Sol E a (J s) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, by simp [J]⟩
    | cons x s _ k => simpa only [J, Finset.inf_cons] using k.inf (f x.1) (sur _) (h · x.1) x.2
  obtain ⟨F, k⟩ := exists_of_sol (E := E) (a := a) fun n => by
    obtain ⟨s, le⟩ := CA.chevalley J (Antitone.directed_ge fun _ _ => Finset.inf_mono)
      (bot_unique fun a m => hf a fun x => eq_of_pow fun k => by simpa [J] using Ideal.mem_iInf.1 m {(x, k)}) n
    exact (sol s).imp fun _ h i => le (h i)
  exact ⟨F, fun x => ext_of_laurentCoeff E fun i => by rw [laurentCoeff_specialisation, ← k, h]⟩

end LaurentCoefficients

theorem glue (y : I → Pt p A) (hy : ∀ a, (∀ i, (y i).x a = 0) → a = 0) (sur : ∀ i r, ∃ b, ¬ IsUnit ((y i).f b - r))
    (Θs : ∀ i, ℕ → E.𝔸 (y i).C.Br) (Θ : ∀ i, E.𝔸 (y i).C.WW) (h : ∀ i, IsLimit E (Θs i) (Θ i))
    (k : ∀ κ : Coord E, ∃ a : A, ∀ i, HasLim (fun m => (κ.fn _ (Θs i m)).1) ((y i).x a)) : ∃ F : E.𝔸 A, ∀ i, E.spec (y i).f F = Θ i := by
  refine LaurentCoefficients.glue (fun i => (y i).f) sur (fun a z => hy a fun i => by rw [Pt.x, RingHom.comp_apply, z, map_zero]) Θ fun i => ?_
  refine (k ⟨i.U, fun C => cf _ E i, fun _ _ _ => laurentCoeff_specialisation E i _, fun _ x _ => laurentCoeff_univ_mul E i x⟩).imp fun a k x => Subtype.ext ((k x).unique ?_)
  obtain ⟨c, m, bs, b, h1, h2, h3⟩ := h x
  obtain ⟨l, _, hl⟩ := OverconvergentLimits.exists_lim (y x).C
  exact hasLim_laurentCoeff (ι := Subring.subtype _) (ι' := Subring.subtype _) Subtype.val_injective l hl h2 h1 h3 i

end ArtinSoluble.L.Fam
