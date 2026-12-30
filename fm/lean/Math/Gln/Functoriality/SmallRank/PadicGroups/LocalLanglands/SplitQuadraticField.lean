import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrescribedQuadraticCharacter
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.B PolarisedDeformation PolarisedDeformation.ke
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
namespace fg

theorem ex_q {K : Fld} (hK : Fd K) (n : ℕ) : ∃ K₂, Step 2 K K₂ ∧ ∀ P : Ideal Zb, P.IsMaximal → ∀ p : ℕ, p.Prime →
    p ≤ n → (p : Zb) ∈ P → Spl K₂ P ∧ loc K P ≤ Gal K₂ := by
  have := hK.1.fd
  have := CharactersWithLocalConditions.nf K
  obtain ⟨cmK, uK⟩ := fd_cm K hK
  obtain ⟨B, hB₁⟩ := CharactersWithLocalConditions.exists_places K ((Finset.range (n + 1)).filter Nat.Prime)
    (fun p hp => (Finset.mem_filter.1 hp).2)
  obtain ⟨K₂, _, _, s, σ, ξ, C, ok, -, hB, -⟩ := AutomorphicTensorProduct.quad' K K B ∅ uK inferInstance (sol_refl K).2.1
  have st : Step 2 K K₂ := step_of_cyc C Nat.prime_two ok hK
  refine ⟨K₂, st, fun P hP p hp hn h => ?_⟩
  obtain ⟨h1, h2⟩ := hB _ ((hB₁ (pt K P hP).v).2
    ⟨p, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩, (nat_mem_under K P p).2 h⟩)
  refine ⟨(spl_iff K₂ P hP).2 (h2 _ (under_place_point_of_le K K₂ P hP st.2.2.2.1)), ?_⟩
  have := (splitIn_iff K K₂ P hP st.2.2.2.1).1 h1 1 (one_mem _)
  rwa [one_smul] at this

theorem prime_uniq {P : Ideal Zb} (hP : P.IsMaximal) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : (p : Zb) ∈ P)
    (h' : (q : Zb) ∈ P) : p = q := by
  by_contra c
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := Zb) ((Nat.coprime_primes hp hq).2 c)
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ add_mem (P.mul_mem_left a h) (P.mul_mem_left b h')))

theorem odd_idx {A B : Subgroup G} {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hn : ∀ g ∈ B, ∀ a ∈ A, g * a * g⁻¹ ∈ A) (hw : ∀ g ∈ B, g ^ p ∈ A) (h0 : A.relIndex B ≠ 0) :
    Odd (A.relIndex B) := by
  have : Fact p.Prime := ⟨hp⟩
  have : (A.subgroupOf B).Normal := ⟨fun a ha g => hn g g.2 a ha⟩
  have : Finite (B ⧸ A.subgroupOf B) := Nat.finite_of_card_ne_zero h0
  have P : IsPGroup p (B ⧸ A.subgroupOf B) := fun x => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨1, by rw [pow_one, ← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 (hw g g.2)⟩
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 P
  change Odd (Nat.card _)
  rw [hm]; exact (hp.odd_of_ne_two h2).pow
end fg
open fg

theorem fldG_holds : GlobalFieldsForExtension := by
  intro k _ P hP y hk hs hy
  obtain ⟨p₀, hp₀, h₀⟩ := exists_prime_under P
  obtain ⟨p, hlt, hp⟩ := Nat.exists_infinite_primes (p₀ + 3)
  obtain ⟨P₁, hP₁, h₁⟩ := AutomorphyLiftingStatement.exists_over hp
  have far : Far P P₁ := fun q hq a b => by
    have := prime_uniq hP hq hp₀ a h₀
    have := prime_uniq hP₁ hq hp b h₁
    omega
  have := y.fd
  have := hk.1.fd
  obtain ⟨F₁, E₁, E, K₀, R⟩ := exists_realFieldData (k := k) hk.1.tr (hk.1.le.trans hy.1) P P₁ hp hp₀ h₁
    (fun c => far p hp c h₁) h₀ (far p₀ hp₀ h₀)
  obtain ⟨n, hn⟩ := ram_bound R.s2.1
  obtain ⟨K₂, st, hq⟩ := ex_q hk (n + p)
  have f2 : Fd K₂ := st.2.1
  have l1 : Gal E ≤ Gal E₁ := Gal_anti R.l1
  have l2 : Gal E₁ ≤ Gal F₁ := Gal_anti R.s1.2.1.1
  have ram : ∀ {L X}, Fd L → K₂ ≤ L → Gal E ≤ Gal X → ∀ Q : Ideal Zb, Q.IsMaximal → Spl L Q ∨ Ine Q ≤ Gal X :=
    fun hL l l' Q hQ => by
      obtain ⟨q, hq', hqQ⟩ := exists_prime_under Q
      by_cases c : q ≤ n
      · exact .inl (spl_mono f2 hL l (hq Q hQ q hq' (by omega) hqQ).1)
      · exact .inr (le_trans (hn q hq' (by omega) Q hQ hqQ) l')
  have tw : ∀ {L F X}, Fd L → K₂ ≤ L → Gal E ≤ Gal X → Sol F X → F ≤ L → FieldTower₃ L (L ⊔ X) :=
    fun hL l l' s l'' => fieldTower_sup_of_solvableStep hL (fun c hc => l' (R.cj c hc)) (ram hL l l') _ _ _ rfl s.step l''
      Relation.ReflTransGen.refl
  have t1 := tw f2 le_rfl (l1.trans l2) R.s0 (hk.1.le.trans st.2.2.2.1)
  have g1 := (fieldTower_isUnramifiedCMField_and_le t1 f2).1
  have t2 := tw g1 le_sup_left l1 R.s1 le_sup_right
  have g2 := (fieldTower_isUnramifiedCMField_and_le t2 g1).1
  have t3 := tw g2 (le_sup_left.trans le_sup_left) le_rfl R.s2 (le_sup_right.trans le_sup_left)
  have g3 := (fieldTower_isUnramifiedCMField_and_le t3 g2).1
  have := g3.1.fd
  have d2 : loc F₁ P₁ ≤ Gal K₂ := fun g hg => (hq P₁ hP₁ p hp (by omega) h₁).2 ⟨hg.1, R.d2 hg⟩
  have d3 : loc F₁ P₁ ≤ Gal (K₂ ⊔ F₁ ⊔ E₁) := fun g hg =>
    mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨d2 hg, hg.2⟩, R.d1 hg⟩
  have sur : ∀ g ∈ Gal (K₂ ⊔ F₁), ∃ h ∈ loc F₁ P₁, h⁻¹ * g ∈ Gal (K₂ ⊔ F₁ ⊔ K₀) := fun g hg => by
    obtain ⟨h, a, b⟩ := R.sur g (mem_Gal_sup.1 hg).2
    exact ⟨h, a, mem_Gal_sup.2 ⟨mul_mem (inv_mem (mem_Gal_sup.1 (d3 a)).1) hg, b⟩⟩
  have inf : Gal (K₂ ⊔ F₁ ⊔ K₀) ⊓ Gal (K₂ ⊔ F₁ ⊔ E₁) ≤ Gal (K₂ ⊔ F₁ ⊔ E₁ ⊔ E) := fun g hg =>
    mem_Gal_sup.2 ⟨hg.2, R.inf ⟨(mem_Gal_sup.1 hg.1).2, (mem_Gal_sup.1 hg.2).2⟩⟩
  have nor : PolarisedDeformation.da.Nor (K₂ ⊔ F₁ ⊔ E₁) (K₂ ⊔ F₁ ⊔ E₁ ⊔ E) := fun g hg a ha => mem_Gal_sup.2
    ⟨mul_mem (mul_mem hg (mem_Gal_sup.1 ha).1) (inv_mem hg),
      R.s2.2.1.2 g (l2 (mem_Gal_sup.1 hg).2) a (mem_Gal_sup.1 ha).2⟩
  obtain ⟨r1, r0⟩ := relfinrank_eq (le_sup_left : K₂ ⊔ F₁ ⊔ E₁ ≤ K₂ ⊔ F₁ ⊔ E₁ ⊔ E)
  refine ⟨K₂ ⊔ F₁, K₂ ⊔ F₁ ⊔ E₁, K₂ ⊔ F₁ ⊔ E₁ ⊔ E, K₂ ⊔ F₁ ⊔ K₀, P₁, ⟨hk, .head ⟨2, st⟩ t1, t2, t3, nor,
    le_sup_left, sup_le (le_sup_left.trans le_sup_left) (le_trans (fun a ha => mem_of_fixed fun g hg =>
      mem_Gal.1 (R.l3 hg) a ha) le_sup_right), fd_sup_real g1 R.fd fun c hc => R.l3 (R.cj c hc),
    fun g hg => (sur g hg).imp fun h a => ⟨d3 a.1, a.2⟩, inf, ?_, ?_, hP₁, fun c => ?_,
    spl_mono f2 g1 le_sup_left (hq P₁ hP₁ p hp (by omega) h₁).1,
    fun g hg => d3 ⟨hg.1, (mem_Gal_sup.1 hg.2).2⟩, fun g hg => ?_, fun Q hQ => ?_⟩, far, ?_⟩
  · rw [r1] at r0 ⊢
    have := hp₀.two_le
    exact odd_idx hp (by omega) nor (fun g hg => mem_Gal_sup.2 ⟨pow_mem hg p, R.pw g (mem_Gal_sup.1 hg).2⟩) r0
  · refine Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨r0, fun c => ?_⟩
    obtain ⟨h, a, b⟩ := R.ne
    rw [r1] at c
    exact b (mem_Gal_sup.1 (Subgroup.relIndex_eq_one.1 c (d3 a))).2
  · have := prime_uniq hP₁ Nat.prime_two hp (by simpa using c) h₁
    omega
  · obtain ⟨h, a, b⟩ := sur g (mem_Gal_sup.1 hg).1
    exact ⟨h, ⟨a.1, d3 a⟩, by simpa using inv_mem (inf ⟨b, (Gal _).mul_mem (inv_mem (d3 a)) hg⟩)⟩
  · refine (ram g1 le_sup_left le_rfl Q hQ).imp_right fun c g hg => ?_
    exact mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨hg.2, l1 (c hg.1)⟩, c hg.1⟩
  · have e : y.D = loc K₀ P := by rw [R.lc]; exact congrArg (AutomorphyLiftingStatement.loc y.k) hy.2.symm
    rw [e]
    refine le_antisymm (fun g hg => ⟨hg.1, (mem_Gal_sup.1 hg.2).2⟩) fun g hg => ⟨hg.1, mem_Gal_sup.2
      ⟨mem_Gal_sup.2 ⟨(hq P hP p₀ hp₀ (by omega) h₀).2 ⟨hg.1, Gal_anti hy.1 (R.lc.le hg).2⟩, R.l2 hg.2⟩, hg.2⟩⟩
end LocalLanglandsCorrespondence
