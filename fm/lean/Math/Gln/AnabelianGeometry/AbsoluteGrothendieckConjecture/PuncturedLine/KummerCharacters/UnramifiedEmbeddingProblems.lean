import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.KummerCharacters.Basic

namespace AbsoluteGrothendieck.PuncturedLineInertia.LineKummerCharacters
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem line_inertia_conj {O O' : ValuationSubring (RatFuncAlgClosure p)} {g δ : RatFuncAbsGaloisGroup p} (hg : ∀ z, z ∈ O ↔ g z ∈ O') (hδ : Ine p O δ) :
    Ine p O' (g * δ * g⁻¹) := fun z => by
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hg, ← hδ, hg, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem exists_root_uniformizer_apply_eq (ε : ℕ → Qb p) (hε : Eps p ε) (k : ℕ) (d : Option (Qb p)) (δ : RatFuncAbsGaloisGroup p) :
    ∃ (r : RatFuncAlgClosure p) (m : ℕ), r ^ p ^ k = un p d ∧ δ r = cst p (ε k) ^ m * r := by
  have hN : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (un p d) hN
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne'] at hr
    exact un_ne_zero₂ p d hr.symm
  obtain ⟨m, hm⟩ := exists_apply_eq_root_pow_mul p hN (hε k).1 hr0 δ (by rw [hr, galois_apply_un])
  exact ⟨r, m, hr, hm⟩

theorem exists_zmod_hom_eq_zpow {P : Type} [Group P] (z : P) (N : ℕ) (hz : z ^ N = 1) :
    ∃ j : Multiplicative (ZMod N) →* P, ∀ n : ℤ, j (Multiplicative.ofAdd (n : ZMod N)) = z ^ n := by
  let f : ℤ →+ Additive P := zmultiplesHom (Additive P) (Additive.ofMul z)
  have hf : f N = 0 := by
    show (N : ℤ) • Additive.ofMul z = 0
    rw [← ofMul_zpow, zpow_natCast, hz]; rfl
  refine ⟨AddMonoidHom.toMultiplicativeLeft (ZMod.lift N ⟨f, hf⟩), fun n => ?_⟩
  show Additive.toMul (ZMod.lift N ⟨f, hf⟩ (n : ZMod N)) = _
  rw [ZMod.lift_coe]
  rfl

theorem unramifiedEmbeddingSolution_of_hypotheses (hL : LiftingStatement p) (hNu : Nu_Cut p) (hPow : Pow_Cut p) (hFin : Fin_Cut p) : UnramifiedEmbeddingSolutions p := by
  classical
  rintro D P Q _ _ q t ⟨d0, hd0⟩ hq ht hU
  obtain ⟨s0, hs0, hqs⟩ : ∃ s : RatFuncAbsGaloisGroup p →* P, IsLocallyConstant s ∧ ∀ y, q (s y) = t y :=
    hL (Qb p) (RatFunc (Qb p)) P Q q hq t ht
  obtain ⟨hfin, hP, -, descentField1, hcard⟩ := hq
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hP
  obtain ⟨⟨ε, hε⟩, hNu⟩ := hNu
  choose O hO using fun d => (hNu d).1
  choose ν hν using fun d => (hNu d).2.2 ε (O d) hε (hO d)
  haveI : IsCyclic q.ker := isCyclic_of_prime_card hcard
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := q.ker)
  obtain ⟨j, hj⟩ := exists_zmod_hom_eq_zpow (z : P) (p ^ k) (by rw [← hk]; exact pow_card_eq_one')
  have hjk : ∀ y, j y ∈ q.ker := fun y => by
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (Multiplicative.toAdd y)
    rw [← ofAdd_toAdd y, ← hn, hj]
    exact q.ker.zpow_mem z.2 n
  have hα : ∀ d, ∃ n : ℤ, (d ∉ D → s0 (ν d) = (z : P) ^ n) ∧ (s0 (ν d) = 1 → n = 0) := fun d => by
    by_cases h1 : s0 (ν d) = 1
    · exact ⟨0, fun _ => by rw [h1, zpow_zero], fun _ => rfl⟩
    by_cases hd : d ∈ D
    · exact ⟨0, fun h => absurd hd h, fun _ => rfl⟩
    have h2 : s0 (ν d) ∈ q.ker := by
      rw [MonoidHom.mem_ker, hqs]
      exact hU d hd _ (hO d) _ (hν d).2.1
    obtain ⟨n, hn⟩ := hz ⟨_, h2⟩
    exact ⟨n, fun _ => (congrArg Subtype.val hn).symm, fun h => absurd h h1⟩
  choose α hα1 hα2 using hα
  have hsup : (Function.support α).Finite :=
    (hFin s0.ker inferInstance (hs0 {1})).subset fun d hd => ⟨O d, ν d, hO d, (hν d).2.1, fun h => hd (hα2 d h)⟩
  let a0 : Option (Qb p) →₀ ℤ := Finsupp.ofSupportFinite α hsup
  obtain ⟨χ, hχ1, hχ2⟩ := kummer_characters_holds p ε k (a0 - Finsupp.single d0 (a0.sum fun _ n => n)) hε (by
    rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, sub_self])
  let s : RatFuncAbsGaloisGroup p →* P :=
    { toFun := fun γ => s0 γ * (j (χ γ))⁻¹
      map_one' := by simp
      map_mul' := fun γ γ' => by
        have h1 := Subgroup.mem_center_iff.1 (descentField1 (q.ker.inv_mem (hjk (χ γ))))
        rw [map_mul, map_mul, map_mul, mul_inv_rev, mul_assoc (s0 γ) (j (χ γ))⁻¹, ← h1]
        simp only [mul_assoc] }
  have hs : ∀ γ, s γ = s0 γ * (j (χ γ))⁻¹ := fun _ => rfl
  refine ⟨s, isLocallyConstant_of_eq_one_on_open₂ s (s0 ⁻¹' {1} ∩ χ ⁻¹' {1}) ((hs0 _).inter (hχ1 _)) (by simp) fun u hu => ?_,
    fun d hd O' hO' δ hδ => ?_, fun γ => ?_⟩
  · rw [hs, show s0 u = 1 from hu.1, show χ u = 1 from hu.2]; simp
  · obtain ⟨g, hg⟩ := (hNu d).2.1 O' (O d) hO' (hO d)
    have hδ' := line_inertia_conj p hg hδ
    obtain ⟨r, m, hr, hm⟩ := exists_root_uniformizer_apply_eq p ε hε k d (g * δ * g⁻¹)
    have h1 := hPow ε (O d) d (ν d) _ k m r P s0 hε (hν d) hδ' (hk ▸ dvd_rfl) hs0 hr hm
    have h2 := hχ2 d (O d) _ m r (hO d) hδ' hr hm
    have h3 : (a0 - Finsupp.single d0 (a0.sum fun _ n => n)) d = α d := by
      rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne (fun h => hd (by rw [h]; exact hd0)), sub_zero]; rfl
    have h4 : s (g * δ * g⁻¹) = 1 := by
      rw [hs, h1, h2, hj, h3, hα1 d hd, zpow_mul, zpow_natCast, mul_inv_cancel]
    rw [map_mul, map_mul, map_inv, mul_inv_eq_one, mul_eq_left] at h4
    exact h4
  · rw [hs, map_mul, map_inv, hqs, show q (j (χ γ)) = 1 from hjk _]; simp

end
end AbsoluteGrothendieck.PuncturedLineInertia.LineKummerCharacters
