import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.ClassesModPrimePower

namespace PadicSections
namespace B
namespace NormalFormDeepening

def Mab {p w₁ r : ℕ} {Λ : WeightedWordData p w₁} (δ : WordDerivationPair Λ r) (c d : ℤ) (e e' : Λ.E) : ℤ :=
  c * δ.A 0 e e' + d * δ.A 1 e e'

section G
variable {p w₁ r v j : ℕ} {Λ : WeightedWordData p w₁} {F : Type} [Group F] {Φ : WordSymbolFiltration Λ r F}
  {δ : WordDerivationPair Λ r} {G : Type} [Group G] {α : G →* MulAut F}
  (s : PencilAction Φ δ v j G α) (TT : G → Λ.E → ℤ)

theorem wedge [Fact p.Prime] {i : ℕ} (hir : i ≤ r)
    (hcore : ∀ g, s.Test g → ∃ κ : ℤ, ∀ e,
      (p : ℤ) ^ r ∣ (p : ℤ) ^ i * TT g e - κ * MulVecOnLetters Λ (MatG s g) (s.u g) e)
    {g : G} {U M T} (hg : s.Test g) (ht : Trk s TT g U M T) :
    ∀ e e', (p : ℤ) ^ (r - i) ∣ T e * MulVecOnLetters Λ M U e' - T e' * MulVecOnLetters Λ M U e := by
  obtain ⟨κ, hκ⟩ := hcore g hg
  have hV := pow_dvd_Vf_sub_Vf s ht.1 ht.2.1
  have h1 : ∀ e, (p : ℤ) ^ r ∣ (p : ℤ) ^ i * T e - κ * MulVecOnLetters Λ M U e := by
    intro e
    have := dvd_add (dvd_sub (hκ e) (dvd_mul_of_dvd_right (ht.2.2 e) ((p : ℤ) ^ i)))
      (dvd_mul_of_dvd_right (hV e) κ)
    have e1 : (p : ℤ) ^ i * TT g e - κ * MulVecOnLetters Λ (MatG s g) (s.u g) e -
        (p : ℤ) ^ i * (TT g e - T e) + κ * (MulVecOnLetters Λ (MatG s g) (s.u g) e - MulVecOnLetters Λ M U e) =
        (p : ℤ) ^ i * T e - κ * MulVecOnLetters Λ M U e := by ring
    rwa [e1] at this
  intro e e'
  have hp0 : (p : ℤ) ^ i ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  refine (mul_dvd_mul_iff_left hp0).1 ?_
  rw [← pow_add, show i + (r - i) = r by omega]
  have := dvd_sub (dvd_mul_of_dvd_left (h1 e) (MulVecOnLetters Λ M U e'))
    (dvd_mul_of_dvd_left (h1 e') (MulVecOnLetters Λ M U e))
  have e1 : ((p : ℤ) ^ i * T e - κ * MulVecOnLetters Λ M U e) * MulVecOnLetters Λ M U e' -
      ((p : ℤ) ^ i * T e' - κ * MulVecOnLetters Λ M U e') * MulVecOnLetters Λ M U e =
      (p : ℤ) ^ i * (T e * MulVecOnLetters Λ M U e' - T e' * MulVecOnLetters Λ M U e) := by ring
  rwa [e1] at this

theorem test_of [Fact p.Prime] {i i₁ : ℕ} (hδ : CConst δ i i₁) (hir : i + 1 ≤ r) {g : G}
    {U : Fin 3 → ℤ} {c d : ℤ} {T} (ht : Trk s TT g U (Mab δ c d) T) (k : Fin 3)
    (hk : ¬ (p : ℤ) ∣ U k) (hc : ¬ (p : ℤ) ∣ c) : s.Test g := by
  refine ⟨prim_of s (by omega) ht.1 k hk, fun ha => hc ?_⟩
  have h2 := read_a0 s hδ hir ht.2.1
  have := dvd_sub ha h2
  simpa using this

theorem Vf_Mab_eq_add_Au (c d : ℤ) (u : Fin 3 → ℤ) (e : Λ.E) :
    MulVecOnLetters Λ (Mab δ c d) u e = c * LetterImage Λ.x (δ.A 0) u e + d * LetterImage Λ.x (δ.A 1) u e := by
  simp only [MulVecOnLetters, Mab, LetterImage, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_; ring

end G

end NormalFormDeepening
end B
end PadicSections

namespace PadicSections
namespace B
namespace NormalFormDeepening

section G
variable {p w₁ r v j : ℕ} {Λ : WeightedWordData p w₁} {F : Type} [Group F] {Φ : WordSymbolFiltration Λ r F}
  {δ : WordDerivationPair Λ r} {G : Type} [Group G] {α : G →* MulAut F}
  (s : PencilAction Φ δ v j G α) (TT : G → Λ.E → ℤ)

theorem kern [Fact p.Prime] {i i₁ : ℕ} (hp : 3 ≤ p) (hδ : CConst δ i i₁)
    (h1 : i + 1 ≤ r - i) (hir : i + 1 ≤ r)
    (hadd : ∀ g h e, (p : ℤ) ^ r ∣ TT (g * h) e - TT g e - TT h e)
    (hcore : ∀ g, s.Test g → ∃ κ : ℤ, ∀ e,
      (p : ℤ) ^ r ∣ (p : ℤ) ^ i * TT g e - κ * MulVecOnLetters Λ (MatG s g) (s.u g) e)
    (g : G) (hu : ∀ l, (p : ℤ) ^ r ∣ s.u g l) (ha : ¬ (p : ℤ) ∣ s.a g 0) :
    ∀ e, (p : ℤ) ∣ TT g e := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out)
  have hp1 : ¬ (p : ℤ) ∣ 1 := fun h => hpz.not_isUnit (isUnit_of_dvd_one h)
  have tg : Trk s TT g 0 (Mab δ (s.a g 0) (s.a g 1)) (TT g) :=
    ⟨fun l => by simpa using hu l, fun e e' => by rw [letterMatrix_eq_add s g]; simp [Mab],
      fun _ => by simp⟩
  have W : ∀ k e e', (p : ℤ) ^ (r - i) ∣
      TT g e * MulVecOnLetters Λ (Mab δ (s.a g 0) (s.a g 1)) (Pi.single k 1) e' -
      TT g e' * MulVecOnLetters Λ (Mab δ (s.a g 0) (s.a g 1)) (Pi.single k 1) e := by
    intro k
    obtain ⟨h, th⟩ := exists_trk_pencil_combination s TT (Pi.single k 1) 0 0
    have t1 : Trk s TT (g * h) (Pi.single k 1) (Mab δ (s.a g 0) (s.a g 1)) (TT g + TT h) :=
      hasClass_congr s TT (hasClass_mul s TT hadd tg th) (zero_add _) (by funext e e'; simp [Mab]) rfl
    have t2 : Trk s TT (g * h * h) (Pi.single k 1 + Pi.single k 1)
        (Mab δ (s.a g 0) (s.a g 1)) (TT g + TT h + TT h) :=
      hasClass_congr s TT (hasClass_mul s TT hadd t1 th) rfl (by funext e e'; simp [Mab]) rfl
    have ts1 := test_of s TT hδ hir t1 k (by simpa using hp1) ha
    have ts2 := test_of s TT hδ hir t2 k (by simpa using not_dvd_two_of_three_le p hp) ha
    have w1 := wedge s TT (by omega) hcore ts1 t1
    have w2 := wedge s TT (by omega) hcore ts2 t2
    simp only [Pi.add_apply, Vf_add_vector] at w1 w2
    exact (pair_p p hp (r - i) (TT g) (TT h) _ w1 w2).1
  refine rank_p p i (r - i) h1 (TT g) (fun u => MulVecOnLetters Λ (Mab δ (s.a g 0) (s.a g 1)) u)
    (fun u e => Vf_eq_sum_single Λ _ u e) ?_ ?_
  · intro u e e'
    rw [Vf_eq_sum_single Λ _ u e', Vf_eq_sum_single Λ _ u e, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun l _ => ?_
    have e1 : TT g e * (u l * MulVecOnLetters Λ (Mab δ (s.a g 0) (s.a g 1)) (Pi.single l 1) e') -
        TT g e' * (u l * MulVecOnLetters Λ (Mab δ (s.a g 0) (s.a g 1)) (Pi.single l 1) e) =
        u l * (TT g e * MulVecOnLetters Λ (Mab δ (s.a g 0) (s.a g 1)) (Pi.single l 1) e' -
          TT g e' * MulVecOnLetters Λ (Mab δ (s.a g 0) (s.a g 1)) (Pi.single l 1) e) := by ring
    rw [e1]; exact dvd_mul_of_dvd_right (W l e e') _
  · intro u hu'
    obtain ⟨e, he⟩ := hδ.A0 u hu'
    refine ⟨e, fun hd => he ?_⟩
    rw [Vf_Mab_eq_add_Au] at hd
    have hA1 : (p : ℤ) ^ (i + 1) ∣ LetterImage Λ.x (δ.A 1) u e :=
      Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hδ.A1 e (Λ.x l)) _
    have := dvd_sub hd (dvd_mul_of_dvd_right hA1 (s.a g 1))
    rw [add_sub_cancel_right] at this
    exact hpz.pow_dvd_of_dvd_mul_left (i + 1) ha this

end G

end NormalFormDeepening
end B
end PadicSections

namespace PadicSections
namespace B
namespace NormalFormDeepening

section G
variable {p w₁ r v j : ℕ} {Λ : WeightedWordData p w₁} {F : Type} [Group F] {Φ : WordSymbolFiltration Λ r F}
  {δ : WordDerivationPair Λ r} {G : Type} [Group G] {α : G →* MulAut F}
  (s : PencilAction Φ δ v j G α) (TT : G → Λ.E → ℤ)

theorem all_div [Fact p.Prime] {i i₁ : ℕ} (hp : 3 ≤ p) (hδ : CConst δ i i₁)
    (h1 : i + 1 ≤ r - i) (h2 : i₁ + 1 ≤ r - i) (hir : i + 1 ≤ r)
    (hadd : ∀ g h e, (p : ℤ) ^ r ∣ TT (g * h) e - TT g e - TT h e)
    (hcore : ∀ g, s.Test g → ∃ κ : ℤ, ∀ e,
      (p : ℤ) ^ r ∣ (p : ℤ) ^ i * TT g e - κ * MulVecOnLetters Λ (MatG s g) (s.u g) e) :
    ∀ g e, (p : ℤ) ∣ TT g e := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out)
  have hp1 : ¬ (p : ℤ) ∣ 1 := fun h => hpz.not_isUnit (isUnit_of_dvd_one h)
  have K := kern s TT hp hδ h1 hir hadd hcore
  have unit_of : ∀ {g : G} {c : ℤ}, (p : ℤ) ∣ s.a g 0 - c → ¬ (p : ℤ) ∣ c → ¬ (p : ℤ) ∣ s.a g 0 :=
    fun hd hc ha => hc (by have := dvd_sub ha hd; simpa using this)
  obtain ⟨g0, t0⟩ := exists_trk_pencil_combination s TT 0 1 0
  obtain ⟨g1, t1⟩ := exists_trk_pencil_combination s TT 0 1 1
  have ht0 := K g0 (fun l => by simpa using t0.1 l) (unit_of (read_a0 s hδ hir t0.2.1) hp1)
  have ht1 := K g1 (fun l => by simpa using t1.1 l) (unit_of (read_a0 s hδ hir t1.2.1) hp1)
  have pairw : ∀ (g' h : G) (k : Fin 3) (c d : ℤ), ¬ (p : ℤ) ∣ c →
      Trk s TT g' 0 (Mab δ c d) (TT g') → Trk s TT h (Pi.single k 1) (Mab δ 0 0) (TT h) →
      ∀ e e', (p : ℤ) ^ (r - i) ∣ TT h e * MulVecOnLetters Λ (Mab δ c d) (Pi.single k 1) e' -
        TT h e' * MulVecOnLetters Λ (Mab δ c d) (Pi.single k 1) e := by
    intro g' h k c d hc tg th
    have ta : Trk s TT (g' * h) (Pi.single k 1) (Mab δ c d) (TT g' + TT h) :=
      hasClass_congr s TT (hasClass_mul s TT hadd tg th) (zero_add _) (by funext e e'; simp [Mab]) rfl
    have tb : Trk s TT (g' * h * h) (Pi.single k 1 + Pi.single k 1) (Mab δ c d)
        (TT g' + TT h + TT h) :=
      hasClass_congr s TT (hasClass_mul s TT hadd ta th) rfl (by funext e e'; simp [Mab]) rfl
    have w1 := wedge s TT (by omega) hcore (test_of s TT hδ hir ta k (by simpa using hp1) hc) ta
    have w2 := wedge s TT (by omega) hcore
      (test_of s TT hδ hir tb k (by simpa using not_dvd_two_of_three_le p hp) hc) tb
    simp only [Pi.add_apply, Vf_add_vector] at w1 w2
    exact (pair_p p hp (r - i) (TT g') (TT h) _ w1 w2).2
  have hkey : ∀ k : Fin 3, ∃ h, Trk s TT h (Pi.single k 1) (Mab δ 0 0) (TT h) ∧
      ∀ e, (p : ℤ) ∣ TT h e := by
    intro k
    obtain ⟨h, th⟩ := exists_trk_pencil_combination s TT (Pi.single k 1) 0 0
    refine ⟨h, th, fun e₀ => ?_⟩
    have hA := pairw g0 h k 1 0 hp1 t0 th
    have hB := pairw g1 h k 1 1 hp1 t1 th
    simp only [Vf_Mab_eq_add_Au, one_mul, zero_mul, add_zero] at hA hB
    have hb : ∀ e e', (p : ℤ) ^ (r - i) ∣ TT h e * LetterImage Λ.x (δ.A 1) (Pi.single k 1) e' -
        TT h e' * LetterImage Λ.x (δ.A 1) (Pi.single k 1) e := by
      intro e e'
      have := dvd_sub (hB e e') (hA e e')
      have e1 : TT h e * (LetterImage Λ.x (δ.A 0) (Pi.single k 1) e' + LetterImage Λ.x (δ.A 1) (Pi.single k 1) e') -
          TT h e' * (LetterImage Λ.x (δ.A 0) (Pi.single k 1) e + LetterImage Λ.x (δ.A 1) (Pi.single k 1) e) -
          (TT h e * LetterImage Λ.x (δ.A 0) (Pi.single k 1) e' -
            TT h e' * LetterImage Λ.x (δ.A 0) (Pi.single k 1) e) =
          TT h e * LetterImage Λ.x (δ.A 1) (Pi.single k 1) e' -
            TT h e' * LetterImage Λ.x (δ.A 1) (Pi.single k 1) e := by ring
      rwa [e1] at this
    by_contra hne
    obtain ⟨e, e', hee⟩ := hδ.wedge k
    have hm := cl3_minor _ (TT h) _ _ hA hb e e' e₀
    have := hpz.pow_dvd_of_dvd_mul_right (r - i) hne hm
    exact hee ((pow_dvd_pow _ h2).trans this)
  choose hk hkT hkD using hkey
  intro g e
  have hpr0 : (p : ℤ) ^ r ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have gen : ∃ (g' : G) (U' : Fin 3 → ℤ) (T' : Λ.E → ℤ),
      Trk s TT g' U' (Mab δ (s.a g 0) (s.a g 1)) T' ∧ (∀ l, (p : ℤ) ^ r ∣ U' l) ∧
      ((p : ℤ) ∣ T' e → (p : ℤ) ∣ TT g e) := by
    let n : Fin 3 → ℕ := fun l => ((-(s.u g l)) % (p : ℤ) ^ r).toNat
    have hn : ∀ l, (p : ℤ) ^ r ∣ (n l : ℤ) + s.u g l := by
      intro l
      show (p : ℤ) ^ r ∣ (((-(s.u g l)) % (p : ℤ) ^ r).toNat : ℤ) + s.u g l
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpr0)]
      exact ⟨-((-(s.u g l)) / (p : ℤ) ^ r), by rw [Int.emod_def]; ring⟩
    have tp : ∀ l, Trk s TT (hk l ^ n l) ((n l : ℤ) • Pi.single l 1) ((n l : ℤ) • Mab δ 0 0)
        ((n l : ℤ) • TT (hk l)) := fun l => hasClass_pow₂ s TT hadd (hkT l) (n l)
    have tg' := hasClass_mul s TT hadd (hasClass_mul s TT hadd (hasClass_mul s TT hadd (hasClass_self s TT g) (tp 0))
      (tp 1)) (tp 2)
    refine ⟨_, _, _, hasClass_congr s TT tg' rfl (by rw [letterMatrix_eq_add s g]; funext e e'; simp [Mab]) rfl,
      fun l => ?_, fun h => ?_⟩
    · have h3 : ((s.u g + (n 0 : ℤ) • Pi.single 0 1 + (n 1 : ℤ) • Pi.single 1 1 +
          (n 2 : ℤ) • Pi.single 2 1 : Fin 3 → ℤ)) l = (n l : ℤ) + s.u g l := by
        fin_cases l <;> simp <;> ring
      rw [h3]; exact hn l
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
      have := dvd_sub (dvd_sub (dvd_sub h (dvd_mul_of_dvd_right (hkD 0 e) (n 0 : ℤ)))
        (dvd_mul_of_dvd_right (hkD 1 e) (n 1 : ℤ))) (dvd_mul_of_dvd_right (hkD 2 e) (n 2 : ℤ))
      have e1 : TT g e + (n 0 : ℤ) * TT (hk 0) e + (n 1 : ℤ) * TT (hk 1) e +
          (n 2 : ℤ) * TT (hk 2) e - (n 0 : ℤ) * TT (hk 0) e - (n 1 : ℤ) * TT (hk 1) e -
          (n 2 : ℤ) * TT (hk 2) e = TT g e := by ring
      rwa [e1] at this
  obtain ⟨g', U', T', tg, hU, hT⟩ := gen
  have hu' : ∀ l, (p : ℤ) ^ r ∣ s.u g' l := fun l => by
    have := dvd_add (tg.1 l) (hU l); simpa using this
  have hpr : (p : ℤ) ∣ (p : ℤ) ^ r := dvd_pow_self _ (by omega)
  by_cases ha : (p : ℤ) ∣ s.a g 0
  · have t3 : Trk s TT (g' * g0) (U' + 0) (Mab δ (s.a g 0 + 1) (s.a g 1)) (T' + TT g0) :=
      hasClass_congr s TT (hasClass_mul s TT hadd tg t0) rfl (by funext e e'; simp [Mab]; ring) rfl
    have hna : ¬ (p : ℤ) ∣ s.a (g' * g0) 0 := by
      refine unit_of (read_a0 s hδ hir t3.2.1) fun h => hp1 ?_
      have := dvd_sub h ha; simpa using this
    have hk3 := K (g' * g0) (fun l => by have := dvd_add (t3.1 l) (hU l); simpa using this) hna e
    have := dvd_sub (dvd_sub hk3 (hpr.trans (t3.2.2 e))) (ht0 e)
    refine hT ?_
    have e1 : TT (g' * g0) e - (TT (g' * g0) e - (T' + TT g0) e) - TT g0 e = T' e := by
      simp only [Pi.add_apply]; ring
    rwa [e1] at this
  · have hna : ¬ (p : ℤ) ∣ s.a g' 0 := unit_of (read_a0 s hδ hir tg.2.1) ha
    have hk3 := K g' hu' hna e
    have := dvd_sub hk3 (hpr.trans (tg.2.2 e))
    refine hT ?_
    simpa using this

end G

end NormalFormDeepening
end B
end PadicSections
