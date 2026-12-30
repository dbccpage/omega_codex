import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.SymPowerCuspidalityCriterion
section
variable {F : Type} [Field F] [NumberField F]

theorem two_rank (α β : Pl F → ℂ) : Rank (two α β) 2 :=
  Eventually.of_forall fun v => by simp [two]

theorem of_dihedral (hu : ∀ (f : Form F) v a a', Sat v f.φ a → Sat v f.φ a' → a = a')
    {f : Form F} {α β : Pl F → ℂ} (hp : Par f (two α β)) (h : Dihedral f) : IsDihedral₂ α β := by
  obtain ⟨η, -, hn, hae⟩ := h
  let c : Pl F → ℂ := fun v => if h : ∃ c, Sat v η.φ {c} then h.choose else 1
  have hc : ∀ v c', Sat v η.φ {c'} → c v = c' := by
    intro v c' h'
    have hex : ∃ c, Sat v η.φ {c} := ⟨c', h'⟩
    have e : c v = hex.choose := dif_pos hex
    rw [e]
    have := hu η v _ _ hex.choose_spec h'
    simpa using this
  refine ⟨c, ⟨⟨η, ?_⟩, ?_⟩, ?_⟩
  · refine hae.mono fun v hv => ?_
    obtain ⟨a, c', -, h2, -⟩ := hv
    show Sat v η.φ {c v}
    rw [hc v c' h2]; exact h2
  · intro h1
    apply hn
    filter_upwards [h1, hae] with v h1 hv
    obtain ⟨a, c', -, h2, -⟩ := hv
    rw [hc v c' h2] at h1
    rwa [h1] at h2
  · filter_upwards [hp, hae] with v hv hw
    obtain ⟨a, c', h1, h2, h3⟩ := hw
    have e := hu f v _ _ hv h1
    show (two α β v).map (c v * ·) = two α β v
    rw [hc v c' h2, e, h3]

theorem hasChr_of_bounded (D : DecompositionFacts F) (L3 : RankTwoSatakeIdentities F)
    (hu : ∀ (f : Form F) v a a', Sat v f.φ a → Sat v f.φ a' → a = a')
    (hdet : ∀ b : Fam F, IsCuspidalFamily b → IsUnitaryHeckeCharacter₂ fun v => (b v).prod)
    {f : Form F} {α β : Pl F → ℂ} (hp : Par f (two α β)) (hall : ∀ k, IsCuspidalFamily (sym α β k))
    (h : Bounded f) : ∃ j, 0 < j ∧ HasChr α β j := by
  obtain ⟨N, hN, hae⟩ := h
  have hpow : ∀ᶠ v in cofinite, α v ^ N = β v ^ N := by
    filter_upwards [hp, hae] with v hv hw
    obtain ⟨x, y, h1, h2⟩ := hw
    have e : ({α v, β v} : Multiset ℂ) = {x, y} := hu f v _ _ hv h1
    have key : ∀ z ∈ ({x, y} : Multiset ℂ), z ^ N = y ^ N := by
      intro z hz
      rcases Multiset.mem_cons.1 hz with rfl | hz
      · exact h2
      · rw [Multiset.mem_singleton.1 hz]
    exact (key _ (e ▸ by simp)).trans (key _ (e ▸ by simp)).symm
  have hw : IsUnitaryHeckeCharacter₂ (α * β) := by
    have := hdet (two α β) ⟨f, hp⟩
    have e : (fun v => (two α β v).prod) = fun v => (α * β) v := by
      funext v; simp [two]
    rw [e] at this
    exact this
  have hc : IsUnitaryHeckeCharacter₂ ((α * β) ^ N) := (D.chr _ hw).2.2.2 N
  refine ⟨2 * N, by omega, (α * β) ^ N, hc,
    sing ((α * β) ^ N) + tw (α * β) (sym α β (2 * N - 2)), ?_, L3.bdd α β N hN hpow⟩
  exact D.add _ _ (D.ofCusp _ hc) (D.twA _ _ hw (D.ofCusp _ (hall _)))

end

theorem top_of_all {m : ℕ∞} (h : ∀ k : ℕ, (k : ℕ∞) < m) : m = ⊤ := by
  by_contra hm
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.1 hm
  exact lt_irrefl _ (h n)

set_option linter.unusedSimpArgs false in
theorem clause {A B C E : Prop} {m : ℕ∞} (hc : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 ∨ m = ⊤)
    (hA : A ↔ m = 2) (hB : B ↔ m = 3) (hC : C ↔ m = 4) (hE : E ↔ m = 6) (k : ℕ) :
    (k : ℕ∞) < m ↔ (A → k < 2) ∧ (B → k < 3) ∧ (C → k < 4) ∧ (E → k < 6) := by
  have c2 : ((k : ℕ∞) < 2) ↔ k < 2 := by exact_mod_cast Iff.rfl
  have c3 : ((k : ℕ∞) < 3) ↔ k < 3 := by exact_mod_cast Iff.rfl
  have c4 : ((k : ℕ∞) < 4) ↔ k < 4 := by exact_mod_cast Iff.rfl
  have c6 : ((k : ℕ∞) < 6) ↔ k < 6 := by exact_mod_cast Iff.rfl
  have e32 : (3 : ℕ∞) ≠ 2 := by norm_num
  have e42 : (4 : ℕ∞) ≠ 2 := by norm_num
  have e62 : (6 : ℕ∞) ≠ 2 := by norm_num
  have e43 : (4 : ℕ∞) ≠ 3 := by norm_num
  have e63 : (6 : ℕ∞) ≠ 3 := by norm_num
  have e64 : (6 : ℕ∞) ≠ 4 := by norm_num
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · simp [hA, hB, hC, hE, c2, e32.symm, e42.symm, e62.symm]
  · simp [hA, hB, hC, hE, c3, e32, e43.symm, e63.symm]
  · simp [hA, hB, hC, hE, c4, e42, e43, e64.symm]
  · simp [hA, hB, hC, hE, c6, e62, e63, e64]
  · simp [hA, hB, hC, hE]

theorem six_lt {m : ℕ∞} (hc : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 ∨ m = ⊤) (h : ((6 : ℕ) : ℕ∞) < m) :
    m = ⊤ := by
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact absurd h (by norm_num)
  · exact absurd h (by norm_num)
  · exact absurd h (by norm_num)
  · exact absurd h (by norm_num)
  · rfl

end TransferCuspidality.SymPowerCuspidalityCriterion
namespace TransferCuspidality
open TransferCuspidality.SymPowerCuspidalityCriterion

theorem symCrit : CuspidalityInputs → AdmissibleTransfers → TrichotomyWithInfinityType → SymM → SymCrit ∧ SymChr := by
  intro kit trf tri sm
  refine ⟨?_, ?_⟩
  · intro F _ _ adm f α β hp
    have ro : TransfersOverField F := trf.1 F adm
    have D : DecompositionFacts F := kit.dec F
    have L3 : RankTwoSatakeIdentities F := kit.l3 F
    have hops := kit.ops F
    have hu := hops.2.1
    have hdet : ∀ b : Fam F, IsCuspidalFamily b → IsUnitaryHeckeCharacter₂ fun v => (b v).prod := fun b hb => (hops.2.2 b hb).2.1
    have hn : f.n = 2 := D.rankU _ _ _ (D.rankP f _ hp) (two_rank α β)
    obtain ⟨m, hm, hpole, hcase, hD, hT, hO, hI, l2, l3, l4, l6, ltop⟩ := sm F adm f α β hp
    have hX : ∀ k, HasCuspidalSymmetricPower f k ↔ IsCuspidalFamily (sym α β k) := by
      intro k
      constructor
      · rintro ⟨g, -, hg, -⟩
        refine ⟨g, hp.mono fun v hv => ?_⟩
        exact hg v _ _ hv
      · intro hc
        obtain ⟨S, hr, hU, hS, hI'⟩ := ro.2.1 f hn k
        have hae : ∀ᶠ v in cofinite, S.HasIsobaricSatakeParameters v (sym α β k v) := hp.mono fun v hv => hS v _ _ hv
        obtain ⟨g, hgn, hg, hgi⟩ := kit.exa F S _ hae hc
        exact ⟨g, hgn.trans hr, fun v x y h => hg v _ (hS v x y h),
          fun τ s t h => hgi τ _ (hI' τ s t h)⟩
    have hAll : (∀ k, IsCuspidalFamily (sym α β k)) ↔ m = ⊤ := by
      constructor
      · intro h; exact top_of_all fun k => (hm k).1 (h k)
      · rintro rfl k; exact (hm k).2 (ENat.natCast_lt_top k)
    have hDd : Dihedral f → IsDihedral₂ α β := of_dihedral hu hp
    refine ⟨fun k => ⟨hX k, ?_, hpole k⟩, ?_, ?_, ?_, ?_⟩
    · exact (hm k).trans (clause hcase hD hT hO hI k)
    · refine ⟨fun h => h 6, fun h => hAll.2 (six_lt hcase ((hm 6).1 h))⟩
    · constructor
      · intro h j hj _
        exact ltop (hAll.1 h) j hj
      · intro h
        apply hAll.2
        rcases hcase with e | e | e | e | e
        · exact absurd (l2 e).1.2 (h 2 (by norm_num) (by norm_num))
        · exact absurd (l3 e).1.2 (h 4 (by norm_num) (by norm_num))
        · exact absurd (l4 e).1.2 (h 6 (by norm_num) (by norm_num))
        · exact absurd (l6 e).1.2 (h 12 (by norm_num) (by norm_num))
        · exact e
    · constructor
      · intro h
        have ht := hAll.1 h
        refine ⟨fun hd => ?_, fun hb => ?_⟩
        · have := hD.1 (hDd hd)
          rw [ht] at this
          exact absurd this (by simp)
        · obtain ⟨j, hj, hc⟩ := hasChr_of_bounded D L3 hu hdet hp h hb
          exact ltop ht j hj hc
      · rintro ⟨h1, h2⟩
        rcases tri F ro f α β hp with h | h | h
        · exact absurd h h1
        · exact absurd h.1 h2
        · exact h
    · intro hnd ⟨τ, s, t, hi, hst⟩ k
      rcases tri F ro f α β hp with h | h | h
      · exact absurd (hDd h) hnd
      · exact absurd (h.2 τ s t hi) hst
      · exact (hX k).2 (h k)
  · intro F _ _ adm f α β hp
    obtain ⟨m, -, -, -, hD, hT, hO, hI, l2, l3, l4, l6, -⟩ := sm F adm f α β hp
    exact ⟨fun h => l2 (hD.1 h), fun h => l3 (hT.1 h), fun h => l4 (hO.1 h), fun h => l6 (hI.1 h)⟩

end TransferCuspidality
