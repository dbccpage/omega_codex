import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
import Gln.Functoriality.SmallRank.GaloisRepresentations.ImprimitiveImage.PoitouTateCriterion
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.TameCharacter
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions

namespace AutomorphyLiftingStatement
lemma off_of_lt {B : Finset ℕ} {P : Ideal Zb} (hP : P.IsMaximal) {p : ℕ} (hp : p.Prime)
    (h : (p : Zb) ∈ P) (hB : B.sup id < p) : Off B P := fun q hq hq' hqP =>
  absurd (Finset.le_sup (f := id) hq) (by
    rw [prime_unique hP.ne_top hq' hp hqP h]; exact not_le.2 hB)
def upTo (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter Nat.Prime
lemma mem_upTo {n p : ℕ} : p ∈ upTo n ↔ p ≤ n ∧ p.Prime := by simp [upTo]

namespace World
variable {m : ℕ} {W : World m} {J : ℕ} {Q : ℕ → ℕ} {π π' : W.Cusp} {F F' K E₀ : Fld}

def ZOk (W : World m) (Z : Finset ℕ) (K F E₀ N₀ : Fld) (π : W.Cusp) : Prop :=
  ∀ p ∈ Z, p.Prime ∧ m ^ 2 + 1 < p ∧ Spl p (K ⊔ F ⊔ E₀) ∧ UnramIn p N₀ ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → W.unr π P

lemma unram_ker {l : ℕ} [Fact l.Prime] {ι} (C : W.GaloisRepCompatibility) (h : W.RC F E₀ π) {Z N₀ Nk}
    (hZ : W.ZOk Z K F E₀ N₀ π) (hk : ∀ g, g ∈ Gal Nk ↔ g ∈ Gal (F ⊔ E₀) ∧ red (W.r π l ι) g = 1)
    {p : ℕ} (hp : p ∈ Z) (hl : p ≠ l) : UnramIn p Nk := fun P a b g hg => by
  obtain ⟨z1, -, z3, -, z5⟩ := hZ p hp
  have : g ∈ Gal (F ⊔ E₀) := Gal_anti (sup_le_sup_right le_sup_right _) (z3.unram P a b hg)
  exact (hk g).2 ⟨this, ((C.unramified_iff_galoisRep_unramified h ι a fun c => hl (prime_unique a.ne_top z1 Fact.out b c)).1
    (z5 P a b)).red g ⟨hg, this⟩⟩

lemma spl_up {p : ℕ} (h : Spl p (K ⊔ F ⊔ E₀))
    (h' : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → SplitAt P F F') : Spl p (K ⊔ F' ⊔ E₀) :=
  fun P a b _ hg => mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨Gal_sup_le_left (Gal_sup_le_left (h P a b hg)),
    h' P a b ⟨hg, Gal_sup_le_right (Gal_sup_le_left (h P a b hg))⟩⟩, Gal_sup_le_right (h P a b hg)⟩

theorem step1 (H : W.Inputs J Q) (hm : 0 < m) (hK : TR K) (h : W.RC F E₀ π) {N₀ : Fld}
    (hN₀ : FiniteDimensional ℚ N₀) {p₀ p₁ : ℕ} (hZ : W.ZOk {p₀, p₁} K F E₀ N₀ π)
    (hirr : ∃ B : Finset ℕ, ∀ (l : ℕ) [Fact l.Prime] ι, l ∉ B → ∀ N : Fld, FiniteDimensional ℚ N →
      F ⊔ E₀ ≤ N → Irr (Gal N) (gen (W.r π l ι))) :
    ∃ F₁ π₁ u, Relation.ReflTransGen SolStep F F₁ ∧ LinearlyDisjointFromGalois F F₁ N₀ ∧ W.RC F₁ E₀ π₁ ∧ W.w0 π₁ ∧
      u.IsMaximal ∧ W.st π₁ u ∧ (W.Good K F₁ E₀ π₁ → W.Good K F E₀ π) ∧
      W.ZOk {p₀, p₁} K F₁ E₀ N₀ π₁ := by
  classical
  have C := H.compat; have Lc := H.loc; have Pr := H.printed
  obtain ⟨B, hB⟩ := hirr
  have l0 : F ⊔ E₀ ≤ K ⊔ F ⊔ E₀ := sup_le_sup_right le_sup_right _
  have f0 : FiniteDimensional ℚ ↥(K ⊔ F ⊔ E₀) := fd_sup (fd_sup hK.1 h.1.1) h.2.1.fd
  obtain ⟨𝓛, d𝓛, h𝓛⟩ := Pr.den F E₀ π _ h f0 l0 ⟨B, fun l _ ι a => hB l ι a _ f0 l0⟩
  obtain ⟨B', hB'⟩ := C.unr_ae π h.pol
  obtain ⟨l, lp, l𝓛, -, ll, -, ls⟩ := pick_split H.chebDen f0 d𝓛 d𝓛
    (2 * (m + 1) + W.wt π + 2 + Module.finrank ℚ ↥(K ⊔ F ⊔ E₀) + B.sup id + B'.sup id + p₀ + p₁)
  have := Fact.mk lp
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨Nk, fk, hk⟩ := exists_ker' h.fd (C.isRep h ι)
  obtain ⟨L, fL, hL, nL, uL⟩ := exists_normal' (N := K ⊔ F ⊔ E₀ ⊔ N₀ ⊔ cyc l ⊔ Nk)
    (fd_sup (fd_sup (fd_sup f0 hN₀) (fd_cyc lp.pos)) fk)
  have zl : ∀ p ∈ ({p₀, p₁} : Finset ℕ), p < l := by simp; omega
  replace uL : ∀ p ∈ ({p₀, p₁} : Finset ℕ), UnramIn p L := fun p a => uL p (unram_sup (unram_sup
    (unram_sup (hZ p a).2.2.1.unram (hZ p a).2.2.2.1) (unram_cyc (hZ p a).1 lp (zl p a).ne))
    (unram_ker C h hZ hk a (zl p a).ne))
  simp only [sup_le_iff] at hL
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := hL
  obtain ⟨n, hn⟩ := ram_bound fL
  set n₁ := n + l + B'.sup id with hn₁
  obtain ⟨l', hl', l'p⟩ := Nat.exists_infinite_primes (n₁ + 1)
  set S := upTo n₁ \ {p₀, p₁} with hS
  have mS : ∀ p, p ∈ S ↔ (p ≤ n₁ ∧ p.Prime) ∧ p ∉ ({p₀, p₁} : Finset ℕ) := fun p => by
    rw [hS, Finset.mem_sdiff, mem_upTo]
  have s2 : ∀ p : ℕ, p.Prime → ¬ UnramIn p L → p ∈ S := fun p a b =>
    (mS p).2 ⟨⟨by_contra fun c => b (hn p a (by omega)), a⟩, fun c => b (uL p c)⟩
  obtain ⟨F₁, t, tr, dj, sD, sp⟩ := lemma91 H.cheb H.a21 H.pt F L fL (IsGaloisOverRat₂.over nL a2) h.1.2 S
    l' p₀ p₁ (fun p a => ((mS p).1 a).1.2) l'p (hZ _ (by simp)).1 (hZ _ (by simp)).1
    (fun p a _ b => s2 p a b) (fun c => by have := ((mS _).1 c).1.1; omega) fun P a b => (hn l' l'p (by omega) P a b).trans (Gal_anti a2)
  have hF₁ : TR F₁ := ⟨tower_fd h.1.1 t, tr⟩
  have lB : l ∉ B := fun a => absurd (Finset.le_sup (f := id) a) (by simp only [id]; omega)
  obtain ⟨π', h', g', k', i', z', -, p'⟩ := baseChange_with_local_properties C Lc Pr hm hK h t hF₁ dj
    (sup_le (sup_le a1 a2) a3) a5 (fun g hg => ((hk g).1 (Gal_anti a6 hg)).2) (h𝓛 l ι l𝓛)
    (noZeta_large f0 lp (by omega)) (hB l ι lB _ (fd_sup (fd_sup hK.1 hF₁.1) h.2.1.fd)
      (sup_le_sup_right ((tower_le t).trans le_sup_right) _))
  obtain ⟨p, pp, -, -, pl, ⟨u, um, pu⟩, ps⟩ := pick_split H.chebDen fL d𝓛 d𝓛 n₁
  let A : Ideal Zb → Prop := fun P => P.IsMaximal ∧ ∃ p ∈ S, (p : Zb) ∈ P
  have hAu : ∀ P', Same F₁ u P' → ¬ A P' := fun P' a ⟨b, q, c, d⟩ => by
    have := prime_unique b.ne_top pp ((mS _).1 c).1.2 (a.nat pu) d
    have := ((mS _).1 c).1.1; omega
  have hl₁ : l ∈ S := (mS l).2 ⟨⟨by omega, lp⟩, fun c => (zl l c).false⟩
  have spA : ∀ P, A P → loc (F₁ ⊔ E₀) P ≤ Gal L := fun P a g hg =>
    sp P a.1 (.inl a.2) ⟨hg.1, Gal_sup_le_left hg.2⟩
  have lu : (l : Zb) ∉ u := fun a => hAu u (.refl _ _) ⟨um, l, hl₁, a⟩
  obtain ⟨π₁, h₁, w₁, g₁, u₁, -, s₁⟩ := move (ι := ι) C Lc Pr hm h'
    (fun P hP g hg => by
      obtain ⟨q, qp, qP⟩ := exists_prime_under P
      by_cases c : UnramIn q L
      · exact Gal_anti a3 (c P hP qP hg.1)
      · exact Gal_anti a3 (sp P hP (.inl ⟨q, s2 q qp c, qP⟩) ⟨Ine_le_Dec P hg.1, hg.2⟩))
    (by omega) (fun P a b => (ls P a b).trans Gal_sup_le_right) z'
    (fun P a b => by
      have u0 := hB' P a (off_of_lt a lp b (by omega))
      exact ⟨(p' P a).1 u0, (p' P a).2 (h.fld ▸ Lc.fontaineLaffaille_potDiagonalisable π h.pol l ι P a b
        (h.fld ▸ ((Ine_le_Dec P).trans (ls P a b)).trans (Gal_anti l0)) u0 (by omega))⟩)
    i' A S {u} (fun P ρ => P = u → W.sp l (F₁ ⊔ E₀) P ρ)
    (fun P ⟨a, q, b, c⟩ => ⟨a, fun o => o q b ((mS q).1 b).1.2 c⟩) (fun P a b => ⟨a, l, hl₁, b⟩)
    (by simpa using ⟨um, hAu⟩) (by simp)
    (fun P a b => .inl ⟨a, by_contra fun c => b ((p' P a).1 (hB' P a fun q d e f =>
      c ⟨q, (mS q).2 ⟨⟨(Finset.le_sup (f := id) d).trans (by omega), e⟩,
        fun z => b ((p' P a).1 ((hZ q z).2.2.2.2 P a f))⟩, f⟩))⟩)
    (fun P hP => by
      rcases hP with a | a
      · refine ⟨fun g hg => Gal_anti a3 (sp P a.1 (.inl a.2) hg), ?_⟩
        have hne : P ≠ u := fun e => hAu P (e ▸ .refl _ _) a
        by_cases b : (l : Zb) ∈ P
        · obtain ⟨ρ, c, d, e⟩ := Lc.ord_lift l _ P h'.fd a.1 b ((spA P a).trans (Gal_anti a5))
          exact ⟨ρ, fun x => (hne x).elim, c, .of_triv d fun g hg => k' g ⟨hg.2, spA P a hg⟩,
            fun _ => e⟩
        · exact ⟨_, fun x => (hne x).elim, (C.isRep h' ι).mono loc_le, .refl _ _,
            fun x => (b x).elim⟩
      · obtain rfl := Finset.mem_singleton.1 a
        have hd := ps P um pu
        obtain ⟨ρ, c, d, e⟩ := Lc.st_lift l _ P h'.fd um lu
          (inf_le_left.trans (hd.trans (Gal_anti a5)))
        exact ⟨inf_le_left.trans (hd.trans (Gal_anti a3)), ρ, fun _ => e, c,
          .of_triv d fun g hg => k' g ⟨hg.2, hd hg.1⟩, fun x => (lu x).elim⟩)
  obtain ⟨ρ, r1, r2⟩ := s₁ u (by simp)
  refine ⟨F₁, π₁, u, t, fun g hg => (dj g hg).imp fun _ a => ⟨a.1, Gal_anti a4 a.2⟩, h₁, w₁, um,
    Lc.st_of_simB _ _ _ h₁ l ι u ρ um lu (r1 rfl) r2, fun a => g'.2 (g₁.2 a), fun z hz => ?_⟩
  obtain ⟨z1, z2, z3, z4, -⟩ := hZ z hz
  have zS : z ∉ S := fun c => ((mS z).1 c).2 hz
  refine ⟨z1, z2, spl_up z3 (sD z (Finset.mem_sdiff.2 ⟨Finset.mem_union_left _
    (Finset.mem_insert_of_mem hz), zS⟩)), z4, fun P a b => u₁ P a (.inr fun P' c d => ?_)⟩
  rcases c with ⟨-, q, x, y⟩ | c
  · exact zS (prime_unique a.ne_top ((mS q).1 x).1.2 z1 (d.nat y) b ▸ x)
  · obtain rfl := Finset.mem_singleton.1 c
    have := prime_unique a.ne_top pp z1 (d.nat pu) b
    have := zl z hz; omega

def Mid (W : World m) (F E₀ : Fld) (S : Finset ℕ) (O : Finset (Ideal Zb)) (π : W.Cusp) : Prop :=
  W.RC F E₀ π ∧ W.w0 π ∧ (∀ P : Ideal Zb, P.IsMaximal → IsOverSetOrRamified F S P → W.st π P) ∧
    ∀ P : Ideal Zb, P.IsMaximal → ¬ IsOverSetOrRamified F S P → (∀ P' ∈ O, ¬ Same F P' P) → W.unr π P

lemma sig_fin (hF : FiniteDimensional ℚ F) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∃ n : ℕ, ∀ P : Ideal Zb, P.IsMaximal → IsOverSetOrRamified F S P → ∃ p ∈ upTo n, (p : Zb) ∈ P := by
  obtain ⟨n, hn⟩ := ram_bound hF
  refine ⟨n + S.sup id, fun P hP h => ?_⟩
  rcases h with ⟨p, a, b⟩ | h
  · exact ⟨p, mem_upTo.2 ⟨(Finset.le_sup (f := id) a).trans (by omega), hS p a⟩, b⟩
  · obtain ⟨q, qp, qP⟩ := exists_prime_under P
    exact ⟨q, mem_upTo.2 ⟨by_contra fun c => h (hn q qp (by omega) P hP qP), qp⟩, qP⟩

theorem step2 (H : W.Inputs J Q) (hm : 3 ≤ m) (hK : TR K) (π : Fin 2 → W.Cusp)
    (h : ∀ i, W.RC F E₀ (π i)) (hw : ∀ i, W.w0 (π i)) {N₀ : Fld} (hN₀ : FiniteDimensional ℚ N₀)
    {p₀ p₁ : ℕ} (hZ : ∀ i, W.ZOk {p₀, p₁} K F E₀ N₀ (π i))
    (hirr : ∃ B : Finset ℕ, ∀ i (l : ℕ) [Fact l.Prime] ι, l ∉ B → ∀ F', TR F' → F ≤ F' →
      LinearlyDisjointFromGalois F F' N₀ → Irr (Gal (K ⊔ F' ⊔ E₀)) (gen (W.r (π i) l ι))) :
    ∃ F' S, F ≤ F' ∧ Base m F' E₀ S ∧ (∀ p ∈ ({p₀, p₁} : Finset ℕ), Spl p (K ⊔ F' ⊔ E₀)) ∧ ∀ i, ∃ π', W.Mid F' E₀ S ∅ π' ∧
      (W.Good K F E₀ (π i) ↔ W.Good K F' E₀ π') := by
  classical
  have C := H.compat; have Lc := H.loc; have Pr := H.printed
  obtain ⟨B, hB⟩ := hirr
  have hF := (h 0).1; have hE := (h 0).2.1
  have l0 : F ⊔ E₀ ≤ K ⊔ F ⊔ E₀ := sup_le_sup_right le_sup_right _
  have f0 : FiniteDimensional ℚ ↥(K ⊔ F ⊔ E₀) := fd_sup (fd_sup hK.1 hF.1) hE.fd
  choose 𝓛 d𝓛 h𝓛 using fun i => Pr.den F E₀ (π i) _ (h i) f0 l0
    ⟨B, fun l _ ι a => hB i l ι a F hF le_rfl fun g hg => ⟨g, hg, by simp⟩⟩
  choose B' hB' using fun i => C.unr_ae (π i) (h i).pol
  set b := (B' 0).sup id + (B' 1).sup id with hb
  have bb : ∀ i, (B' i).sup id ≤ b := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  obtain ⟨l, lp, l0', l1', ll, -, ls⟩ := pick_split H.chebDen f0 (d𝓛 0) (d𝓛 1)
    (m ^ 2 + 1 + Module.finrank ℚ ↥(K ⊔ F ⊔ E₀) + B.sup id + b + p₀ + p₁)
  have := Fact.mk lp
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  choose Nk fk hk using fun i => exists_ker' (h i).fd (C.isRep (h i) ι)
  obtain ⟨L, fL, hL, nL, uL⟩ := exists_normal' (N := K ⊔ F ⊔ E₀ ⊔ N₀ ⊔ cyc l ⊔ Nk 0 ⊔ Nk 1)
    (fd_sup (fd_sup (fd_sup (fd_sup f0 hN₀) (fd_cyc lp.pos)) (fk 0)) (fk 1))
  have zl : ∀ p ∈ ({p₀, p₁} : Finset ℕ), p < l := by simp; omega
  replace uL : ∀ p ∈ ({p₀, p₁} : Finset ℕ), UnramIn p L := fun p a => uL p (unram_sup (unram_sup
    (unram_sup (unram_sup (hZ 0 p a).2.2.1.unram (hZ 0 p a).2.2.2.1)
    (unram_cyc (hZ 0 p a).1 lp (zl p a).ne)) (unram_ker C (h 0) (hZ 0) (hk 0) a (zl p a).ne))
    (unram_ker C (h 1) (hZ 1) (hk 1) a (zl p a).ne))
  simp only [sup_le_iff] at hL
  obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := hL
  have a8 : ∀ i, Nk i ≤ L := Fin.forall_fin_two.2 ⟨a6, a7⟩
  obtain ⟨n, hn⟩ := ram_bound fL
  set S := (upTo (n + m ^ 2 + 1 + b) \ {p₀, p₁}).erase l with hS
  have mS : ∀ p, p ∈ S ↔ p ≠ l ∧ (p ≤ n + m ^ 2 + 1 + b ∧ p.Prime) ∧ p ∉ ({p₀, p₁} : Finset ℕ) :=
    fun p => by rw [hS, Finset.mem_erase, Finset.mem_sdiff, mem_upTo]
  have s1 : ∀ p ∈ S, p.Prime := fun p a => ((mS p).1 a).2.1.2
  have s2 : ∀ p : ℕ, p.Prime → p ≠ l → ¬ UnramIn p L → p ∈ S := fun p a c b =>
    (mS p).2 ⟨c, ⟨by_contra fun c => b (hn p a (by omega)), a⟩, fun c => b (uL p c)⟩
  have s3 : l ∉ S := by simp [mS]
  have s4 : UnramIn l (K ⊔ F ⊔ E₀) := fun P a b => (Ine_le_Dec P).trans (ls P a b)
  obtain ⟨F', t, tr, dj, sD, sp⟩ := lemma91 H.cheb H.a21 H.pt F L fL (IsGaloisOverRat₂.over nL a2) hF.2 S
    l p₀ p₁ s1 lp (hZ 0 _ (by simp)).1 (hZ 0 _ (by simp)).1 s2 s3 fun P a b => (s4 P a b).trans (Gal_anti (le_sup_left.trans l0))
  have hF' : TR F' := ⟨tower_fd hF.1 t, tr⟩
  obtain ⟨-, af⟩ := after91 F F' L E₀ (K ⊔ F ⊔ E₀) S l hF'.1 lp s1 (le_sup_left.trans l0)
    le_sup_right (sup_le (sup_le a1 a2) a3)
    (fun z hz => a5 (IntermediateField.subset_adjoin _ _ hz)) s2 s3 s4 (sD l (by simp [s3])) sp
  obtain ⟨nS, hnS⟩ := sig_fin hF'.1 s1
  refine ⟨F', S, tower_le t, ⟨hF', hE, s1, fun p a b => (mS p).2 ⟨by omega, ⟨by omega, a⟩,
      fun c => by have := (hZ 0 p c).2.1; omega⟩,
    fun P a => (af P a).1, fun P a b => ((af P a).2.1 b).1⟩,
    fun z hz => spl_up (hZ 0 z hz).2.2.1 (sD z (Finset.mem_sdiff.2 ⟨Finset.mem_union_left _
      (Finset.mem_insert_of_mem hz), fun c => ((mS z).1 c).2.2 hz⟩)), fun i => ?_⟩
  have lB : l ∉ B := fun a => absurd (Finset.le_sup (f := id) a) (by simp only [id]; omega)
  obtain ⟨π', h', g', k', i', z', w', p'⟩ := baseChange_with_local_properties C Lc Pr (by omega) hK (h i) t hF' dj
    (sup_le (sup_le a1 a2) a3) a5 (fun g hg => ((hk i g).1 (Gal_anti (a8 i) hg)).2)
    (h𝓛 i l ι (Fin.forall_fin_two (p := fun i => l ∈ 𝓛 i) |>.2 ⟨l0', l1'⟩ i))
    (noZeta_large f0 lp (by omega)) (hB i l ι lB F' hF' (tower_le t)
      fun g hg => (dj g hg).imp fun _ a => ⟨a.1, Gal_anti a4 a.2⟩)
  have atl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      W.unr π' P ∧ W.pd l (F' ⊔ E₀) P (W.r π' l ι) := fun P a b => by
    have u0 := hB' i P a (off_of_lt a lp b (by have := bb i; omega))
    exact ⟨(p' P a).1 u0, (p' P a).2 ((h i).fld ▸ Lc.fontaineLaffaille_potDiagonalisable _ (h i).pol l ι P a b
      ((h i).fld ▸ (s4 P a b).trans (Gal_anti l0)) u0 (by rw [C.w0_wt _ (hw i)]; nlinarith [Nat.sub_le m 1]))⟩
  obtain ⟨π₁, h₁, w₁, g₁, u₁, s₁, -⟩ := move (ι := ι) C Lc Pr (by omega) h' (fun P a => (af P a).1)
    (by nlinarith) (fun P a b => (ls P a b).trans Gal_sup_le_right) z' atl i'
    (fun P => P.IsMaximal ∧ (IsOverSetOrRamified F' S P ∨ (l : Zb) ∈ P)) (insert l (upTo nS)) ∅
    (fun P ρ => IsOverSetOrRamified F' S P → W.sp l (F' ⊔ E₀) P ρ)
    (fun P ⟨a, b⟩ => ⟨a, fun o => b.elim (fun c => by
      obtain ⟨q, d, e⟩ := hnS P a c; exact o q (by simp [d]) (mem_upTo.1 d).2 e)
      (o l (by simp) lp)⟩) (fun P a b => ⟨a, .inr b⟩) (by simp) (by simp)
    (fun P a b => .inl ⟨a, by_contra fun c => b ((p' P a).1 (hB' i P a fun q d e f => c (by
      by_cases x : q = l
      · exact .inr (x ▸ f)
      · exact .inl (.inl ⟨q, (mS q).2 ⟨x, ⟨((Finset.le_sup (f := id) d).trans (bb i)).trans
          (by omega), e⟩, fun z => b ((p' P a).1 ((hZ i q z).2.2.2.2 P a f))⟩, f⟩))))⟩)
    (fun P hP => by
      obtain ⟨a, b⟩ := hP.resolve_right (by simp)
      by_cases c : IsOverSetOrRamified F' S P
      · have hd : loc (F' ⊔ E₀) P ≤ Gal L := fun g hg => sp P a c ⟨hg.1, Gal_sup_le_left hg.2⟩
        have lP := ((af P a).2.1 c).2.1
        obtain ⟨ρ, x, y, z⟩ := Lc.st_lift l _ P h'.fd a lP (hd.trans (Gal_anti a5))
        exact ⟨((af P a).2.1 c).1, ρ, fun _ => z, x, .of_triv y fun g hg => k' g ⟨hg.2, hd hg⟩,
          fun x => (lP x).elim⟩
      · have lP := b.resolve_left c
        exact ⟨inf_le_left.trans ((ls P a lP).trans Gal_sup_le_right), _, fun x => (c x).elim,
          (C.isRep h' ι).mono loc_le, .refl _ _, fun _ => ⟨(atl P a lP).2,
            (C.ueq h' ι a lP).1 (atl P a lP).1, (C.w0 h' ι).1 (w' (hw i)) P a lP⟩⟩)
  refine ⟨π₁, ⟨h₁, w₁, fun P a b => ?_, fun P a b _ => u₁ P a ?_⟩, g'.trans g₁⟩
  · obtain ⟨P', ρ, c, d, e, f⟩ := s₁ P ⟨a, .inl b⟩
    have b' := d.symm.sig b
    exact C.st_same _ _ _ _ _ h₁ d
      (Lc.st_of_simB _ _ _ h₁ l ι P' ρ c.1 ((af P' c.1).2.1 b').2.1 (e b') f)
  · by_cases c : (l : Zb) ∈ P
    · exact .inl c
    · exact .inr fun P' d e => ((d.resolve_right (by simp)).2).elim (fun x => b (e.sig x))
        fun x => c (e.nat x)

end World
end AutomorphyLiftingStatement
end
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions

namespace AutomorphyLiftingStatement
namespace World
variable {m : ℕ} {W : World m} {J : ℕ} {Q : ℕ → ℕ} {F K E₀ : Fld}

theorem step3 (H : W.Inputs J Q) (hm : m.Prime) (h2 : m ≠ 2) (hK : TR K) {S : Finset ℕ}
    (b : Base m F E₀ S) (O : Finset (Ideal Zb))
    (hO : ∀ P ∈ O, P.IsMaximal ∧ ¬ IsOverSetOrRamified F S P ∧ Dec P ≤ Gal (F ⊔ E₀))
    (hOO : ∀ P ∈ O, ∀ P' ∈ O, Same F P P' → P = P') (π : Fin 2 → W.Cusp)
    (h : ∀ i, W.Mid F E₀ S O (π i)) {N₀ : Fld} (hN₀ : FiniteDimensional ℚ N₀) (n : ℕ) :
    ∃ (t q : ℕ) (w : Ideal Zb) (θ : G → ℂˣ), t.Prime ∧ q.Prime ∧ n < t ∧ Q t < q ∧ t * m ^ 2 < q ∧
      w.IsMaximal ∧ (q : Zb) ∈ w ∧ ¬ IsOverSetOrRamified F S w ∧ Dec w ≤ Gal (F ⊔ E₀) ∧ Dec w ≤ Gal N₀ ∧
      orderOf (q : ZMod t) = m ∧ Tame w t θ ∧ ∀ i, ∃ π', W.Mid F E₀ S (O ∪ {w}) π' ∧
        W.typ π' w q θ ∧ (W.Good K F E₀ (π i) ↔ W.Good K F E₀ π') ∧
        ∀ P ∈ O, ∀ q' t' θ', t'.Prime → orderOf (q' : ZMod t') = m → Tame P t' θ' →
          W.typ (π i) P q' θ' → W.typ π' P q' θ' := by
  classical
  have C := H.compat; have Lc := H.loc; have Pr := H.printed
  have m3 : 3 ≤ m := by have := hm.two_le; omega
  have fE := (h 0).1.fd
  have l0 : F ⊔ E₀ ≤ K ⊔ F ⊔ E₀ := sup_le_sup_right le_sup_right _
  have f0 : FiniteDimensional ℚ ↥(K ⊔ F ⊔ E₀) := fd_sup (fd_sup hK.1 b.tr.1) b.imaginaryQuadratic₂.fd
  obtain ⟨u, um, u2⟩ := exists_over Nat.prime_two
  have uS : IsOverSetOrRamified F S u := .inl ⟨2, b.small 2 Nat.prime_two (by nlinarith), u2⟩
  choose 𝓛 d𝓛 h𝓛 using fun i => Pr.den F E₀ (π i) _ (h i).1 f0 l0
    ⟨{2}, fun l _ ι a => Lc.st_irr _ _ _ (h i).1 l ι u _ um (fun c => a (by
      simpa using prime_unique um.ne_top Fact.out Nat.prime_two c u2)) ((h i).2.2.1 u um uS) f0 l0⟩
  obtain ⟨N, fN, hN, nN⟩ := @exists_normal (F ⊔ E₀ ⊔ N₀) (fd_sup fE hN₀)
  have : (Gal N).Normal := ⟨fun x hx g => nN g x hx⟩
  have : Finite (G ⧸ Gal N) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal N)
  obtain ⟨f, f1, hf⟩ := card_pow fE um Nat.prime_two u2
  have := nf (F ⊔ E₀)
  obtain ⟨g₀, hg₀⟩ := exists_frob (F ⊔ E₀) u
  obtain ⟨nS, hnS⟩ := sig_fin b.tr.1 b.prime
  obtain ⟨nE, hnE⟩ := ram_bound fE
  choose! pO pO1 pO2 using fun P (hP : P ∈ O) => @exists_prime_under P (hO P hP).1
  obtain ⟨t, tp, t0, t1, tl, tm, tx, ts⟩ := pick_t (p := 2) H.chebDen b.imaginaryQuadratic₂ hm h2
    (s := padicValNat m (Nat.card (G ⧸ Gal N)) + 1 + padicValNat m f) (by omega) Nat.prime_two
    (d𝓛 0) (d𝓛 1) (n + nS + nE + O.sup pO + 2 * (m + 1) + Module.finrank ℚ ↥(K ⊔ F ⊔ E₀))
  have := Fact.mk tp
  have big : ∀ {p : ℕ} {P : Ideal Zb}, p.Prime → nS + O.sup pO < p → P.IsMaximal → (p : Zb) ∈ P →
      ¬ IsOverSetOrRamified F S P ∧ ∀ P' ∈ O, ¬ Same F P' P := fun {p P} a c d e => ⟨fun x => by
        obtain ⟨r, y, z⟩ := hnS P d x
        have := prime_unique d.ne_top a (mem_upTo.1 y).2 e z
        have := (mem_upTo.1 y).1; omega, fun P' x y => by
        have := prime_unique d.ne_top a (pO1 P' x) e (y.nat (pO2 P' x))
        have := Finset.le_sup (f := pO) x; omega⟩
  have tu : (t : Zb) ∉ u := fun a => (big tp (by omega) um a).1 uS
  obtain ⟨c, o, -, -, -, gN, go⟩ := ImprimitiveImage.residueCardOrderValuation_holds G (G ⧸ Gal N) m t 2 f (QuotientGroup.mk' _) (modCyclotomicCharacter t)
    g₀ hm tp f1 tm tx (.inl (by rw [modCyclotomicCharacter_frob um tu hg₀, hf]; simp))
  set g := g₀ ^ (Nat.card (G ⧸ Gal N) * o * m ^ (c - 1 - padicValNat m (Nat.card (G ⧸ Gal N))))
  have gN' : g ∈ Gal N := by simpa using gN
  have gl : g ∈ loc (F ⊔ E₀) u := (loc (F ⊔ E₀) u).pow_mem ⟨frob_Dec hg₀, hg₀.1⟩ _
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota t
  choose Nk fk hk using fun i => exists_ker fE (C.isRep (h i).1 ι)
  obtain ⟨N', fN', hN', nN'⟩ := @exists_normal (N ⊔ cyc t ⊔ Nk 0 ⊔ Nk 1)
    (fd_sup (fd_sup (fd_sup fN (fd_cyc tp.pos)) (fk 0)) (fk 1))
  simp only [sup_le_iff] at hN'
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := hN'
  have a5 : ∀ i, Nk i ≤ N' := Fin.forall_fin_two.2 ⟨a3, a4⟩
  obtain ⟨q, qp, -, -, ql, qu, w, wm, qw, φ, φ1, φ2⟩ := pick H.chebDen fN' nN' g (d𝓛 0) (d𝓛 0)
    (Q t + t * m ^ 2 + t + nS + O.sup pO)
  have φN : φ ∈ Gal N := by simpa using (Gal N).mul_mem gN' (inv_mem (Gal_anti a1 φ2))
  have dw := dec_le fN wm ((qu w wm qw).trans (Gal_anti a1)) φ1 φN
  have dE : Dec w ≤ Gal (F ⊔ E₀) := dw.trans (Gal_anti (le_sup_left.trans hN))
  have tw : (t : Zb) ∉ w := fun a => by have := prime_unique wm.ne_top tp qp a qw; omega
  have eφ : modCyclotomicCharacter t φ = modCyclotomicCharacter t g := by
    have := modCyclotomicCharacter_one (Gal_anti a2 φ2)
    rwa [map_mul, map_inv, inv_mul_eq_one] at this
  have qo : orderOf (q : ZMod t) = m := by
    rw [← card_bot qp wm qw, ← modCyclotomicCharacter_frob wm tw φ1, orderOf_units, eφ, go]
  obtain ⟨θ, hθ⟩ := tameExists w q t wm qp tp (by omega) qw
  obtain ⟨wS, wO⟩ := big qp (by omega) wm qw
  refine ⟨t, q, w, θ, tp, qp, by omega, by omega, by omega, wm, qw, wS, dE,
    dw.trans (Gal_anti (le_sup_right.trans hN)), qo, hθ, fun i => ?_⟩
  obtain ⟨hr, hw, hs, hu⟩ := h i
  have atl : ∀ P : Ideal Zb, P.IsMaximal → (t : Zb) ∈ P →
      W.unr (π i) P ∧ W.pd t (F ⊔ E₀) P (W.r (π i) t ι) := fun P a c => by
    have u0 := hu P a (big tp (by omega) a c).1 (big tp (by omega) a c).2
    exact ⟨u0, hr.fld ▸ Lc.fontaineLaffaille_potDiagonalisable _ hr.pol t ι P a c (hr.fld ▸ hnE t tp (by omega) P a c) u0
      (by rw [C.w0_wt _ hw]; omega)⟩
  have tO : ∀ P ∈ O, (t : Zb) ∉ P := fun P a c => (big tp (by omega) (hO P a).1 c).2 P a (.refl _ _)
  obtain ⟨π₁, h₁, w₁, g₁, u₁, s₁, s₂⟩ := move (ι := ι) C Lc Pr hm.pos hr b.unram (by omega) ts
    (noZeta_large f0 tp (by omega)) atl
    (h𝓛 i t ι (Fin.forall_fin_two (p := fun i => t ∈ 𝓛 i) |>.2 ⟨t0, t1⟩ i))
    (fun P => P.IsMaximal ∧ (IsOverSetOrRamified F S P ∨ (t : Zb) ∈ P)) (insert t (upTo nS)) (O ∪ {w})
    (fun P ρ => (P = w → TypeAt (F ⊔ E₀) w ρ q (pull ι θ)) ∧ (P ≠ w → ρ = W.r (π i) t ι))
    (fun P ⟨a, b⟩ => ⟨a, fun o => b.elim (fun c => by
      obtain ⟨q, d, e⟩ := hnS P a c; exact o q (by simp [d]) (mem_upTo.1 d).2 e)
      (o t (by simp) tp)⟩) (fun P a b => ⟨a, .inr b⟩)
    (fun P a => by
      rcases Finset.mem_union.1 a with a | a
      · exact ⟨(hO P a).1, fun P' x y => y.2.elim (fun z => (hO P a).2.1 (x.symm.sig z))
          fun z => tO P a (x.symm.nat z)⟩
      · obtain rfl := Finset.mem_singleton.1 a
        exact ⟨wm, fun P' x y => y.2.elim (fun z => wS (x.symm.sig z)) fun z => tw (x.symm.nat z)⟩)
    (fun P a P' c x => by
      simp only [Finset.mem_union, Finset.mem_singleton] at a c
      rcases a with a | rfl <;> rcases c with c | rfl
      exacts [hOO P a P' c x, (wO P a x).elim, (wO P' c x.symm).elim, rfl])
    (fun P a c => by
      by_contra x
      push Not at x
      exact c (hu P a (fun y => (x.1 a).1 y) fun P' y => x.2 P' (Finset.mem_union_left _ y)))
    (fun P hP => by
      by_cases e : P = w
      · subst e
        obtain ⟨χ, hχ, -⟩ := Lc.lemma71 t _ u _ fE um ((C.isRep hr ι).mono loc_le)
          (C.sp hr ι um (hs u um uS) fun _ => hw)
        obtain ⟨β, z, x1, x2, x3⟩ := hχ.roots gl go hm.pos
        have eg : red (W.r (π i) t ι) φ = red (W.r (π i) t ι) g := by
          have y := hk i _ (Gal_anti (a5 i) φ2)
          have := (C.isRep hr ι).1.red φ (Gal_anti (le_sup_left.trans hN) φN) _ y.1
          rw [y.2, mul_one, mul_inv_cancel_left] at this
          exact this.symm
        obtain ⟨ρ, y1, y2, y3⟩ := H.ind t P q _ (pull ι θ) _ φ β z wm qp qw dE qo (hθ.pull ι)
          ((C.isRep hr ι).mono loc_le) ((C.unramified_iff_galoisRep_unramified hr ι wm tw).1 (hu P wm wS wO)).red φ1 x1 x2
          (eg ▸ x3)
        exact ⟨inf_le_left.trans (dE.trans Gal_sup_le_right), ρ, ⟨fun _ => y3, fun x => (x rfl).elim⟩,
          y1, y2, fun x => (tw x).elim⟩
      · refine ⟨?_, _, ⟨fun x => (e x).elim, fun _ => rfl⟩, (C.isRep hr ι).mono loc_le, .refl _ _,
          fun x => ?_⟩
        · rcases hP with ⟨a, c | c⟩ | a
          exacts [b.split P a c, inf_le_left.trans (ts P a c), inf_le_left.trans
            ((hO P ((Finset.mem_union.1 a).resolve_right (by simpa using e))).2.2.trans
              Gal_sup_le_right)]
        · have a : P.IsMaximal := hP.elim And.left fun a =>
            (hO P ((Finset.mem_union.1 a).resolve_right (by simpa using e))).1
          exact ⟨(atl P a x).2, (C.ueq hr ι a x).1 (atl P a x).1, (C.w0 hr ι).1 hw P a x⟩)
  refine ⟨π₁, ⟨h₁, w₁, fun P a c => ?_, fun P a c d => u₁ P a ?_⟩, ?_, g₁,
    fun P a q' t' θ' x1 x2 x3 x4 => ?_⟩
  · obtain ⟨P', ρ, x, d, e, y⟩ := s₁ P ⟨a, .inl c⟩
    have c' := d.symm.sig c
    have tP : (t : Zb) ∉ P' := fun z => (big tp (by omega) x.1 z).1 c'
    rw [e.2 fun z => wS (z ▸ c')] at y
    exact C.st_same _ _ _ _ _ h₁ d (Lc.st_of_simB _ _ _ h₁ t ι P' _ x.1 tP
      (C.sp hr ι x.1 (hs P' x.1 c') fun _ => hw) y)
  · by_cases x : (t : Zb) ∈ P
    · exact .inl x
    · exact .inr fun P' y e => y.elim (fun y => y.2.elim (fun z => c (e.sig z)) fun z => x (e.nat z))
        fun y => d P' y e
  · obtain ⟨ρ, x, y⟩ := s₂ w (by simp)
    exact (C.typeAwayFromL π₁ h₁.pol t ι w q t θ wm tw tp qo hθ (h₁.fld ▸ dE)).2 (h₁.fld ▸
      Lc.typeAt_of_connects t _ w _ _ q t _ wm tw tp qo (hθ.pull ι) dE y (x.1 rfl))
  · obtain ⟨ρ, x, y⟩ := s₂ P (Finset.mem_union_left _ a)
    obtain ⟨z1, -, z3⟩ := hO P a
    rw [x.2 fun z => wO P a (z ▸ .refl _ _)] at y
    exact (C.typeAwayFromL π₁ h₁.pol t ι P q' t' θ' z1 (tO P a) x1 x2 x3 (h₁.fld ▸ z3)).2 (h₁.fld ▸
      Lc.typeAt_of_connects t _ P _ _ q' t' _ z1 (tO P a) x1 x2 (x3.pull ι) z3 y (hr.fld ▸
        (C.typeAwayFromL _ hr.pol t ι P q' t' θ' z1 (tO P a) x1 x2 x3 (hr.fld ▸ z3)).1 x4))

end World
end AutomorphyLiftingStatement
end
