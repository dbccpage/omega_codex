import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.ArtinConductor
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.JointEigenspaces

open NumberField Filter RamanujanSelberg Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.MainTheorems₃ GeneralLinearForms.Main.Top GeneralLinearForms.ClassicalForms
open GeneralLinearForms.Newforms (CuspEigenformOfRank Full)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry)
namespace Conj

theorem roots_ae {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] [IsGalois K E] {d : ℕ} {r : Gal(E/K) →* GL (Fin d) ℂ} {𝔠 β} (h : IsArtin r 𝔠 β) :
    ∀ᶠ v in cofinite, ∀ Q : Pl E, Q.under (𝓞 K) = v → ∀ g, (IsFr Q 1 g → g = 1) ∧ (IsFr Q (Ideal.absNorm v.asIdeal) g → (r g).val.charpoly.roots = β v) :=
  (s_fr K E).unr.mono fun v un Q hQ g => ⟨un Q hQ g, fun k => by
    subst hQ
    obtain ⟨x, y⟩ := (h Q).2 g k
    have top : fixed r Q 0 = ⊤ := by simp [fixed, show lower K Q 0 = ⊥ from eq_bot_iff.2 fun σ s => un Q rfl σ (Artin.mem_lower.1 s)]
    rw [← y, ← LinearEquiv.charpoly_conj (.ofTop _ top), ← charpoly_toLin']
    rfl⟩

variable {E : Type} [Field E] [NumberField E] {d : ℕ} {r : Gal(E/ℚ) →* GL (Fin d) ℂ}
theorem under_iff (P : Pl E) (p : Nat.Primes) : P.under (𝓞 ℚ) = pl p ↔ ((p : ℕ) : 𝓞 E) ∈ P.asIdeal := by
  have k {p : Nat.Primes} (h : P.under (𝓞 ℚ) = pl p) : ((p : ℕ) : 𝓞 E) ∈ P.asIdeal := by
    have := Ideal.absNorm_mem (P.under (𝓞 ℚ)).asIdeal
    rw [h, absNorm_placeOfPrime, ← h] at this
    simpa using Ideal.mem_comap.1 this
  refine ⟨k, fun h => ?_⟩
  obtain ⟨l, e⟩ := pl.surjective (P.under (𝓞 ℚ))
  rw [← e]
  refine congrArg _ (Subtype.ext (by_contra fun n => P.isPrime.ne_top ?_))
  obtain ⟨a, b, c⟩ := ((Nat.coprime_primes l.2 p.2).2 n).cast (R := 𝓞 E)
  exact (Ideal.eq_top_iff_one _).2 (c ▸ add_mem (Ideal.mul_mem_left _ _ (k e.symm)) (Ideal.mul_mem_left _ _ h))

theorem isArtin_iff {𝔠 b β} {a : ℕ → ℚ} (h : ∀ p : Nat.Primes, a p = 𝔠 (pl p) ∧ β p = b (pl p)) : IsArtin r 𝔠 b ↔ ClassicalNewforms.IsArtin r β a := by
  refine ⟨fun x p P hp _ m => ?_, fun x P => ?_⟩
  · let Q : Pl E := ⟨P, ‹_›, fun z => hp.ne_zero (by simpa [z] using m)⟩
    have := x Q
    rwa [(under_iff Q ⟨p, hp⟩).2 m, absNorm_placeOfPrime ⟨p, hp⟩, ← (h ⟨p, hp⟩).1, ← (h ⟨p, hp⟩).2] at this
  · obtain ⟨p, e⟩ := pl.surjective (P.under (𝓞 ℚ))
    rw [← e, absNorm_placeOfPrime, ← (h _).1, ← (h _).2]
    exact x p _ p.2 P.isPrime ((under_iff P p).1 e.symm)

variable [IsGalois ℚ E]
theorem isArtin_eq {β β' a a'} (h : ClassicalNewforms.IsArtin r β a) (h' : ClassicalNewforms.IsArtin r β' a') (p : Nat.Primes) : a p = a' p ∧ β p = β' p := by
  obtain ⟨P, e⟩ := (s_fr ℚ E).onto (pl p)
  obtain ⟨g, k⟩ := (s_fr ℚ E).ex P
  rw [e, absNorm_placeOfPrime] at k
  have x := h p _ p.2 P.isPrime ((under_iff P p).1 e)
  have y := h' p _ p.2 P.isPrime ((under_iff P p).1 e)
  exact ⟨x.1.symm.trans y.1, (x.2 g k).2.symm.trans (y.2 g k).2⟩

theorem atInfinity_eq {x y} (h : ClassicalNewforms.AtInfinity r x) (h' : ClassicalNewforms.AtInfinity r y) : x = y := by
  obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
  obtain ⟨σ, e⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) τ (ComplexEmbedding.conjugate τ) (Subsingleton.elim ..)
  exact (h τ σ.symm fun z => congr($e z)).symm.trans (h' τ σ.symm fun z => congr($e z))

theorem sign (i : ℤ) : i % 2 = 0 ∧ (-1 : ℂ) ^ i = 1 ∨ i % 2 = 1 ∧ (-1 : ℂ) ^ i = -1 :=
  i.even_or_odd.imp (fun h => ⟨Int.even_iff.1 h, h.neg_one_zpow⟩) fun h => ⟨Int.odd_iff.1 h, h.neg_one_zpow⟩

theorem hasShifts (L : List CharacterEntry) : FiniteCoverTheory.HasShifts (fun w => (L.map fun x => if Outer w then (-1 : ℂ) ^ x.1 else 1).sum) ((L : Multiset CharacterEntry).map fun x => ((x.1 % 2 : ℤ) : ℂ)) := by
  induction L with
  | nil => simpa [Pi.zero_def] using FiniteCoverTheory.HasShifts.zero
  | cons x L h =>
    rcases sign x.1 with ⟨a, b⟩ | ⟨a, b⟩
    · convert (FiniteCoverTheory.HasShifts.one 0).add h using 1
      · ext w; simp [b]
      · simp [a]
    · convert (FiniteCoverTheory.HasShifts.sign 0).add h using 1
      · ext w; simp [b, Outer]
      · simp [a]

theorem sum_iff {e : ℕ} (he : e ≤ 1) (L : List CharacterEntry) : (L.map fun x => (-1 : ℂ) ^ x.1).sum = (-1) ^ e * L.length ↔ ∀ x ∈ L, x.1 % 2 = e := by
  have : (L.map fun x => (-1 : ℂ) ^ x.1).sum = (-1) ^ e * (L.length - 2 * L.countP fun x => x.1 % 2 ≠ (e : ℤ)) := by
    induction L with
    | nil => simp
    | cons x L h => rw [List.map_cons, List.sum_cons, h, List.countP_cons]; interval_cases e <;> rcases sign x.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b] <;> ring
  rw [this, mul_right_inj' (by simp), sub_eq_self, mul_eq_zero, or_iff_right two_ne_zero, Nat.cast_eq_zero, List.countP_eq_zero]
  simp only [decide_eq_true_eq, not_not]

variable [AdeleTopologyProperties ℚ] {m : ℕ} {F : CuspEigenformOfRank ℚ m} (X : Setup F) {r : Gal(E/ℚ) →* GL (Fin (m + 1)) ℂ}
omit [IsGalois ℚ E] in
theorem classical {𝔠 β w} (h : Full F 𝔠 β w) (a : IsArtin r 𝔠 β) : IsArtin r X.𝔠 X.b ∧ ClassicalNewforms.IsArtin r X.β fun p => X.f.factorization p := by
  obtain ⟨rfl, rfl⟩ := X.of_full h
  exact ⟨a, (isArtin_iff fun p => ⟨by rw [X.fac p], X.beta_eq_at_placeOfPrime p⟩).1 a⟩

theorem trace_conj (h7 : St_shift) (t : AdelicTransferComparison.Transfers) (hm : 0 < m) (l0 : X.l = Multiset.replicate (m + 1) 0) (a : IsArtin r X.𝔠 X.b) :
    ClassicalNewforms.AtInfinity r (X.L.map fun x => (-1 : ℂ) ^ x.1).sum := fun τ σ hσ => by
  obtain ⟨⟨-, -, an, R, A, pa⟩, -⟩ := all_number_fields_of_transfers t
  obtain ⟨u, P, hu⟩ := Artin.exists_unitary r
  obtain ⟨Y, γ, T, hY, -, s, -, c, -, ⟨b, -⟩, -⟩ := pa.strongArtin ℚ E _ u
  obtain ⟨wa, x⟩ := (an.systems ℚ).sat Y γ hY
  obtain ⟨-, e⟩ := Artin.has t X.full.choose_spec (γ := γ) ((hY.2.and (roots_ae a)).mono fun v k => (x v _ ((s v _).2 fun Q hQ g =>
    ⟨fun y => by rw [(k.2 Q hQ g).1 y, map_one], fun y => by
      rw [hu, Units.val_mul, charpoly_mul_comm, ← Units.val_mul, inv_mul_cancel_left, (k.2 Q hQ g).2 y]⟩)).symm.trans (x v _ k.1))
  obtain ⟨μ, sh, h2, T, N, ε, Λ, h3, h4, h5, h6, -, h8⟩ := (pa.parameters.2.2 ℚ).1.gamma γ wa
  rw [e] at b h8
  have ro := full_roots X.full.choose_spec
  have z : ∀ z ∈ X.l, z = 0 := fun z hz => Multiset.eq_of_mem_replicate (l0 ▸ hz)
  rw [h7 t m F X hm (fun y hy => by simp [z y hy]) μ N ε
    ⟨⟨m + 1, fun v => ⟨(ro v).2.1, fun z hz => ⟨fun x => (ro v).1 (x ▸ hz), b v z hz⟩⟩⟩, h2, h3, h4, T, Λ, h5, h6, fun s hs => h8 s (by linarith)⟩,
    Multiset.map_congr rfl fun y hy => by rw [z _ (Multiset.mem_map_of_mem _ hy), add_zero],
    Finset.sum_eq_single (τ.comp (algebraMap ℚ E)) (fun _ _ x => (x (tau_eq _ _)).elim) (by simp)] at sh
  let j : RealWeilGroup := ⟨⟨⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩, by ext <;> simp, by ext <;> simp⟩, .inr ⟨rfl, rfl⟩⟩
  have o : Outer j := (Weil.outer_iff _).2 ⟨rfl, rfl⟩
  have : A _ γ j = (u σ).val.trace := c.2 τ j σ fun y => by rw [ac, ite_eq_left o, hσ]
  rw [sh.unique (hasShifts _), hu, Units.val_mul, Units.val_mul, trace_units_conj] at this
  simpa only [ite_eq_left o] using this.symm
end Conj
open Conj

theorem s_conj (h6 : St_one) (h7 : St_shift) (h11 : St_sum) (h12 : St_lap) (h14 : St_artin) : St_conj := fun t => by
  refine ⟨fun m hm => ?_, fun m F X hm l0 E _ _ _ r => trace_conj X h7 t hm l0⟩
  have := s_Ra_adelesLocallyCompact ℚ
  have Z := (h14 t ℚ m).1
  refine ⟨fun N χ => Set.ext fun φ => or_congr_right ?_, fun x => ⟨fun h => ?_, fun ⟨E, _, _, _, r, irr, a, c⟩ => ?_⟩, fun E _ _ _ r e irr c => ?_⟩
  · rw [(h12 t).2 m hm, IsMaassCuspFormGammaZero, and_iff_right hm]
  · obtain ⟨F, X, ⟨-, l0, -, f, β, p⟩, i⟩ := (h11.2 m hm _ x).1 h
    obtain ⟨E, _, _, al, _, r, irr, _, _, _, fu, a⟩ := Z.toArtin F i
    obtain rfl : al = DivisionRing.toRatAlgebra := Subsingleton.elim ..
    have c := trace_conj X h7 t hm l0 (classical X fu a).1
    rw [(sum_iff x.le _).2 (X.parity.1 p), X.length] at c
    exact ⟨E, _, ‹_›, ‹_›, r, irr, f ▸ β ▸ (classical X fu a).2, c⟩
  all_goals
    obtain ⟨F, i, _, _, _, fu, a'⟩ := Z.ofArtin E r irr
    obtain ⟨X⟩ := setup F
    obtain ⟨a₁, a₂⟩ := classical X fu a'
  · have l0 := (X.inf_eq (same_refl F) (i X.τ)).symm
    have p := X.parity.2 ((sum_iff x.le _).1 (X.length ▸ atInfinity_eq (trace_conj X h7 t hm l0 a₁) c))
    have e (p : ℕ) (hp : p.Prime) := isArtin_eq a₂ a ⟨p, hp⟩
    refine (h11.2 m hm _ x).2 F X ⟨((h6.2 m F X hm).2 _ p).1 fun z hz => by simp [Multiset.eq_of_mem_replicate (l0 ▸ hz)], l0, by simp,
      Nat.eq_of_factorization_eq X.names.1.ne' x.pos.ne' fun p => ?_, funext fun p => ?_, p⟩ <;> by_cases hp : p.Prime
    exacts [Nat.cast_injective (e p hp).1, by simp [Nat.factorization_eq_zero_of_not_prime _ hp], (e p hp).2, by rw [X.names.2.1 p hp, x.off p hp]]
  · exact ⟨⟨X.f, e % 2, X.β, X.names.1, by omega, X.names.2.1⟩, a₂, by rwa [← neg_one_pow_eq_pow_mod_two, Nat.cast_succ]⟩

end GeneralLinearForms.Least
