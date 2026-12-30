import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.ZetaQuotientStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Reciprocity

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂.H
open NumberField ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise nonZeroDivisors
variable {l : ℕ} [Fact l.Prime] {K : Type} [Field K] [NumberField K]
theorem exists_coprime_mul_eq_span_singleton (b : Ideal (𝓞 K)) (h : b ≠ ⊥) : ∃ a β, IsNonzeroCoprimeIdeal l a ∧ a * b = Ideal.span {β} := by
  have l0 : Ideal.span {(l : 𝓞 K)} ≠ ⊥ := by simpa using (Fact.out : l.Prime).ne_zero
  obtain ⟨β, e⟩ := IsDedekindDomain.exists_sup_span_eq (Ideal.mul_le_left (I := b) (J := Ideal.span {(l : 𝓞 K)})) (mul_ne_zero h l0)
  obtain ⟨a, f⟩ := Ideal.dvd_iff_le.2 (le_sup_right.trans e.le)
  have t : a ⊔ Ideal.span {(l : 𝓞 K)} = ⊤ := mul_left_cancel₀ h (by rw [Ideal.mul_sup, ← f, sup_comm, e, Ideal.mul_top])
  refine ⟨a, β, ⟨fun z => ?_, t⟩, (mul_comm _ _).trans f.symm⟩
  obtain ⟨v, m, o⟩ := gal_place K l
  rw [z, bot_sup_eq] at t
  exact m.ne_top (top_le_iff.1 (t ▸ (Ideal.span_singleton_le_iff_mem _).2 o))
omit [Fact l.Prime] in
theorem idealCharacter_c0 {d : Ideal (𝓞 K) → Multiplicative (ZMod l)} (h : C1 l d) : C0 l d := fun ν c => h ν _ ⊤ 0 (Ideal.mul_top _).symm c trivial
theorem finite_trivialOffCoprimeMaximal : {d : Ideal (𝓞 K) → Multiplicative (ZMod l) | TrivialOffCoprimeMaximal l d ∧ C0 l d}.Finite := by
  classical
  have : ∀ c : ClassGroup (𝓞 K), ∃ a : (Ideal (𝓞 K))⁰, IsNonzeroCoprimeIdeal l a.1 ∧ ClassGroup.mk0 a * c = 1 := fun c => by
    obtain ⟨b, rfl⟩ := ClassGroup.mk0_surjective c
    obtain ⟨a, β, x, e⟩ := exists_coprime_mul_eq_span_singleton (l := l) b.1 (nonZeroDivisors.coe_ne_zero b)
    exact ⟨⟨a, mem_nonZeroDivisors_of_ne_zero x.1⟩, x, (map_mul _ _ _).symm.trans ((ClassGroup.mk0_eq_one_iff _).2 ⟨β, e⟩)⟩
  choose a a1 a2 using this
  refine Set.Finite.of_injOn (f := fun d c => om d (a c).1) (Set.mapsTo_univ _ _) (fun d x d' y e => funext fun q => ?_) Set.finite_univ
  by_cases o : q.IsMaximal ∧ IsNonzeroCoprimeIdeal l q
  · let q' : (Ideal (𝓞 K))⁰ := ⟨q, mem_nonZeroDivisors_of_ne_zero o.2.1⟩
    obtain ⟨β, f⟩ := (ClassGroup.mk0_eq_one_iff _).1 ((map_mul _ _ _).trans (a2 (ClassGroup.mk0 q')))
    have f : (a (ClassGroup.mk0 q')).1 * q = Ideal.span {β} := f
    have k : ∀ d, C0 l d → om d (a (ClassGroup.mk0 q')).1 * d q = 1 := fun d x => by
      rw [← om_of_isMaximal d o.1, ← idealExtension_mul₂ d (a1 _).1 o.2.1, f]; exact x β (f ▸ idealCoprime_mul_iff.2 ⟨a1 _, o.2⟩)
    exact mul_left_cancel ((k d x.2).trans ((k d' y.2).symm.trans (congrArg (· * d' q) (congrFun e _).symm)))
  · rw [x.1 q o, y.1 q o]
theorem rayCharacterExistence_of_fewRayCharacters (xl : ManyKummerCharacters) (yu : FewRayCharacters) (rs : SplitCharactersKillPrimesOverL) : RayCharacterExistence := by
  classical
  intro l _ K _ _ _ z Ω _ _ _ d c0
  have l0 := (Fact.out : l.Prime).ne_zero
  let n : (Ideal (𝓞 K) → Multiplicative (ZMod l)) → Ideal (𝓞 K) → Multiplicative (ZMod l) := fun d I => if I.IsMaximal ∧ IsNonzeroCoprimeIdeal l I then d I else 1
  have n1 : ∀ d, TrivialOffCoprimeMaximal l (n d) := fun d I o => if_neg o
  have n2 : ∀ d I, IsNonzeroCoprimeIdeal l I → om (n d) I = om d I := fun d I c => om_congr_of_isMaximal fun q m o => if_pos ⟨m, (idealCoprime_iff_notMem_of_isMaximal m).2 ((idealCoprime_iff.1 c).2 q m o)⟩
  have n3 : ∀ (ψ : (Ω ≃ₐ[K] Ω) →* _) d, Fd l ψ (n d) ↔ Fd l ψ d := fun ψ d => forall₅_congr fun g q m o _ => by
    have := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := 𝓞 K) q
    rw [show n d _ = d _ from if_pos ⟨this, (idealCoprime_iff_notMem_of_isMaximal this).2 (by rwa [Ideal.mem_comap, map_natCast])⟩]
  have u : ∀ ψ ∈ X0 l K Ω, ∀ ψ' ∈ X0 l K Ω, ∀ d, Fd l ψ d → Fd l ψ' d → ψ = ψ' := fun ψ a ψ' b d e f => MonoidHom.ext fun g => (frobenius_generation_holds K Ω (ψ.eqLocus ψ') l l0
    (Subgroup.isOpen_mono (H₁ := ψ.ker ⊓ ψ'.ker) (fun _ o => o.1.trans (Eq.symm o.2)) (a.1.inter b.1)) fun g q m o t => (e g q m o t).symm.trans (f g q m o t)).ge (Subgroup.mem_top g)
  choose! D hD using fun ψ (a : ψ ∈ X0 l K Ω) => a.2
  have i : Set.InjOn (n ∘ D) (X0 l K Ω) := fun ψ a ψ' b e => u ψ a ψ' b _ ((n3 _ _).2 (hD ψ a)) ((show n (D ψ) = n (D ψ') from e).symm ▸ (n3 _ _).2 (hD ψ' b))
  have rc := holdsRC l K Ω 1
  rw [pow_one] at rc
  have cp : ∀ M (ν : 𝓞 K), ν ≠ 0 → ((l ^ (M + 1) : ℕ) : 𝓞 K) ∣ ν - 1 → IsNonzeroCoprimeIdeal l (Ideal.span {ν}) := fun M ν a b => idealCoprime_span_of_dvd_sub_one a ((Nat.cast_dvd_cast (dvd_pow_self l M.succ_ne_zero)).trans b)
  have s0 : n ∘ D '' X0 l K Ω ⊆ {d | TrivialOffCoprimeMaximal l d ∧ ∃ M, IsTrivialOnRay (l ^ (M + 1)) d} := by
    rintro _ ⟨ψ, a, rfl⟩
    obtain ⟨M, h⟩ := rc ψ _ a.1 ((n3 _ _).2 (hD ψ a))
    refine ⟨n1 _, M, fun ν b c => h ν (cp M ν b c) fun w _ o => .inr (Ideal.mem_of_dvd _ c ?_)⟩
    rw [Nat.cast_pow, pow_succ]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (by rwa [Ideal.mem_comap, map_natCast]) M)
  have s1 : n ∘ D '' X1 l K Ω ⊆ {d | TrivialOffCoprimeMaximal l d ∧ C1 l d} := by
    rintro _ ⟨ψ, a, rfl⟩
    exact ⟨n1 _, rs l K z Ω ψ a _ ((n3 _ _).2 (hD ψ a.1))⟩
  have f1 : {d : Ideal (𝓞 K) → Multiplicative (ZMod l) | TrivialOffCoprimeMaximal l d ∧ C1 l d}.Finite := finite_trivialOffCoprimeMaximal.subset fun d o => ⟨o.1, idealCharacter_c0 o.2⟩
  have e0 := i.encard_image
  have e1 := (i.mono (fun _ o => o.1 : X1 l K Ω ⊆ _)).encard_image
  have a := xl l K z Ω
  have b := yu l K z Ω
  have b1 := b.trans (mul_le_mul_right (e1.ge.trans (Set.encard_le_encard s1)) _)
  have t : (l : ℕ∞) ^ sz l K ≠ ⊤ := by rw [← Nat.cast_pow]; exact ENat.natCast_ne_top _
  have q0 := (Set.encard_ne_top_iff.1 (ne_top_of_le_ne_top (WithTop.mul_ne_top t f1.encard_lt_top.ne) b1)).eq_of_subset_of_encard_le' s0 (b1.trans (a.trans e0.ge))
  have q1 := f1.eq_of_subset_of_encard_le' s1 (((ENat.mul_le_mul_left_iff (pow_ne_zero _ (Nat.cast_ne_zero.2 l0)) t).1 (a.trans (e0.ge.trans ((Set.encard_le_encard s0).trans b)))).trans e1.ge)
  obtain ⟨ψ, x, e⟩ := q0.ge (show n d ∈ _ from ⟨n1 d, 0, fun ν a b => (n2 d _ (cp 0 ν a b)).trans (c0 ν (cp 0 ν a b))⟩)
  refine ⟨ψ, x, (n3 _ _).1 (e ▸ (n3 _ _).2 (hD ψ x)), fun c1 => ?_⟩
  obtain ⟨ψ', y, e'⟩ := q1.ge (show n d ∈ _ from ⟨n1 d, fun ν I J k a b c => (n2 d I b).trans (c1 ν I J k a b c)⟩)
  exact i y.1 x (e'.trans e.symm) ▸ y
end ProPGrothendieck.NumberFieldCase₂.H
