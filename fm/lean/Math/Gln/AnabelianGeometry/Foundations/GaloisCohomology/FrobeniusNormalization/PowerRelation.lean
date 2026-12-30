import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.Nonvanishing
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.EmbeddingNonzero

noncomputable section

namespace PadicSections
namespace G

open HE TameActionUniqueness

theorem quotientTwistRelationsOfCount_holds : QuotientTwistRelationsOfCount := by
  intro ha hb3 h1 h2 p l hp hl hpl ka K _ _ _ _ _ hK D hR io ch hKo hCG m₀ t₀ ht₀ hk₀ y₀ si₀
    si₀' hy₀ hau₀ hw₀ m t ht hk y si si' hy hau hw
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP (Cl K) p := charP_algClosure_of_algebra (K := K) (ka := ka) p
  haveI : CharP D.Om p := charP_of_evaluation hp hR.1 hR.2.2.1
  have hO := hR.2.1
  have hIo := hKo.1
  have hQ : ∀ b, 1 ≤ b → 0 < Qb l D b - 1 := fun b _ => (TameCharacterTriviality.Qb_sub_one_pos_coprime_dvd hp hl hpl hO b).1
  have hS2 : ∀ M b, 1 ≤ b → ∀ x ∈ D.Omm M, x ≠ 0 → KummerClassVanishes p l D M x →
      ∀ g ∈ barPart (K := K) p (D.Km M).fixingSubgroup,
        ch M b x g ^ ((Qb l D b - 1) / l ^ padicValNat l (Qb l D b - 1)) = 1 :=
    fun M b hb x hx hx0 hz g hg => h2 p l hp hl hpl ka K hK D hR io ch hKo M b hb x hx hx0 hz g hg
  have hinj' : ∀ {s s' : Cl K → Cl K}, IsInverseConstantAutPair p s s' → ∀ a ∈ kSet (K := K) p,
      ∀ b ∈ kSet (K := K) p, s' a = s' b → a = b := by
    intro s s' h a ha b hb e
    rw [← (h.2.2.1 a ha).1, ← (h.2.2.1 b hb).1, e]
  have cpk : ∀ c ∈ algebraicConstants p D, si' (io c) ∈ kSet (K := K) p := fun c hc => hau.2.1 (hIo.2.1 hc)
  have epk : ∀ e ∈ algebraicConstants p D, si₀' (io e) ∈ kSet (K := K) p := fun e he => hau₀.2.1 (hIo.2.1 he)
  have cpinj : ∀ c ∈ algebraicConstants p D, ∀ c' ∈ algebraicConstants p D, si' (io c) = si' (io c') → c = c' :=
    fun c hc c' hc' e => hIo.1 hc hc' (hinj' hau _ (hIo.2.1 hc) _ (hIo.2.1 hc') e)
  have epinj : ∀ c ∈ algebraicConstants p D, ∀ c' ∈ algebraicConstants p D, si₀' (io c) = si₀' (io c') → c = c' :=
    fun c hc c' hc' e => hIo.1 hc hc' (hinj' hau₀ _ (hIo.2.1 hc) _ (hIo.2.1 hc') e)
  obtain ⟨E1, hE1f, hE1⟩ := h1 p hp ka K hK y hy {y₀}
  obtain ⟨E2, hE2f, hE2⟩ := h1 p hp ka K hK y₀ hy₀ {y}
  have hAt : ∀ c : D.Om, ∃ (m' C : ℕ) (U : Set (GK K)), c ∈ algebraicConstants p D → (t - c ∈ D.Omm m' ∧
      1 ≤ C ∧ Nat.Coprime C l ∧ IsOpen U ∧ (1 : GK K) ∈ U ∧
      ∀ b, 1 ≤ b → ∀ g ∈ U, g ∈ barPart (K := K) p ⊤ → g ∈ GLa l D m' b →
        ∀ w : Cl K, w ^ (Qb l D b - 1) = y - si' (io c) →
          ch m' b (t - c) g ^ C = si (g w / w) ^ C) := by
    intro c
    by_cases hc : c ∈ algebraicConstants p D
    · obtain ⟨m', C, U, hh⟩ := ha p l hp hl hpl ka K hK D hR io ch hKo t y si si' hau hw c hc
      exact ⟨m', C, U, fun _ => hh⟩
    · exact ⟨0, 0, ∅, fun h => absurd h hc⟩
  choose mt Ct Ut hAt using hAt
  have hAt0 : ∀ c : D.Om, ∃ (m' C : ℕ) (U : Set (GK K)), c ∈ algebraicConstants p D → (t₀ - c ∈ D.Omm m' ∧
      1 ≤ C ∧ Nat.Coprime C l ∧ IsOpen U ∧ (1 : GK K) ∈ U ∧
      ∀ b, 1 ≤ b → ∀ g ∈ U, g ∈ barPart (K := K) p ⊤ → g ∈ GLa l D m' b →
        ∀ w : Cl K, w ^ (Qb l D b - 1) = y₀ - si₀' (io c) →
          ch m' b (t₀ - c) g ^ C = si₀ (g w / w) ^ C) := by
    intro c
    by_cases hc : c ∈ algebraicConstants p D
    · obtain ⟨m', C, U, hh⟩ := ha p l hp hl hpl ka K hK D hR io ch hKo t₀ y₀ si₀ si₀' hau₀ hw₀ c hc
      exact ⟨m', C, U, fun _ => hh⟩
    · exact ⟨0, 0, ∅, fun h => absurd h hc⟩
  choose mt0 Ct0 Ut0 hAt0 using hAt0
  set bq := hE1f.toFinset.card + hE2f.toFinset.card + 6 with hbq
  have hFfin := rootsField_finite p l hp hl hpl bq (F := D.Om)
  set F := hFfin.toFinset with hFdef
  have hFk : ∀ c ∈ F, c ∈ algebraicConstants p D := fun c hc =>
    rootsField_mem_constants (p := p) (D := D) l hp hl hpl bq c (hFfin.mem_toFinset.1 hc)
  have hFsub : ∀ a ∈ F, ∀ b ∈ F, a - b ∈ F := fun a ha b hb =>
    hFfin.mem_toFinset.2 ((rootsField D.Om l bq).sub_mem (hFfin.mem_toFinset.1 ha)
      (hFfin.mem_toFinset.1 hb))
  have hFcard : F.card = Qb l D bq := (Nat.card_eq_card_finite_toFinset hFfin).symm
  set B1 := F.filter (fun c => si' (io c) ∈ E1) with hB1
  set B2 := F.filter (fun e => si₀' (io e) ∈ E2) with hB2
  have hB1c : B1.card ≤ hE1f.toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun c => si' (io c)) (fun c hc => ?_) (fun c hc c' hc' e => ?_)
    · exact hE1f.mem_toFinset.2 (Finset.mem_filter.1 hc).2
    · exact cpinj c (hFk c (Finset.mem_filter.1 hc).1) c' (hFk c' (Finset.mem_filter.1 hc').1) e
  have hB2c : B2.card ≤ hE2f.toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun c => si₀' (io c)) (fun c hc => ?_) (fun c hc c' hc' e => ?_)
    · exact hE2f.mem_toFinset.2 (Finset.mem_filter.1 hc).2
    · exact epinj c (hFk c (Finset.mem_filter.1 hc).1) c' (hFk c' (Finset.mem_filter.1 hc').1) e
  have hcard : B1.card + B2.card + 5 < F.card := by
    obtain ⟨hq0, -, hqd⟩ := TameCharacterTriviality.Qb_sub_one_pos_coprime_dvd (D := D) hp hl hpl hO bq
    have h1' := Nat.le_of_dvd hq0 hqd
    have h2' : bq < l ^ bq := Nat.lt_pow_self hl.one_lt
    omega
  choose mo hmo using hO.2.2.1
  set M := max m (max m₀ (max (F.sup mo) (max (F.sup mt) (F.sup mt0)))) with hMdef
  have hmono := hO.2.1
  have htM : t ∈ D.Omm M := hmono (le_max_left _ _) ht
  have ht₀M : t₀ ∈ D.Omm M := hmono (le_trans (le_max_left _ _) (le_max_right _ _)) ht₀
  have hcM : ∀ c ∈ F, c ∈ D.Omm M := fun c hc => hmono (le_trans (Finset.le_sup hc)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (hmo c)
  have hmtM : ∀ c ∈ F, mt c ≤ M := fun c hc => le_trans (Finset.le_sup hc)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_max_right _ _))))
  have hmt0M : ∀ c ∈ F, mt0 c ≤ M := fun c hc => le_trans (Finset.le_sup hc)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_max_right _ _))))
  have k0 : (0 : Cl K) ∈ kSet (K := K) p := ⟨1, le_rfl, by simp [hp.ne_zero]⟩
  have hy0 : y ≠ 0 := fun h => hy (h ▸ k0)
  have hy₀0 : y₀ ≠ 0 := fun h => hy₀ (h ▸ k0)
  have htc : ∀ c ∈ algebraicConstants p D, t - c ≠ 0 := fun c hc h => hk (by rw [sub_eq_zero.1 h]; exact hc)
  have ht₀c : ∀ c ∈ algebraicConstants p D, t₀ - c ≠ 0 := fun c hc h => hk₀ (by rw [sub_eq_zero.1 h]; exact hc)
  have hV1 := fun c (hc : c ∈ algebraicConstants p D ∧ si' (io c) ∉ E1) => hE1 (si' (io c)) (cpk c hc.1) hc.2
  choose v1 hyp503 hv1F0 hv1m hv1u hv1c hyp502 using hV1
  have hV2 := fun e (he : e ∈ algebraicConstants p D ∧ si₀' (io e) ∉ E2) => hE2 (si₀' (io e)) (epk e he.1) he.2
  choose v2 hyp505 hv2F0 hv2m hv2u hv2c hyp504 using hV2
  have g1 : ∀ {c e : D.Om}, (c ∈ F ∧ c ∉ B1 ∧ e ∈ F ∧ e ∉ B2) → c ∈ algebraicConstants p D ∧ si' (io c) ∉ E1 :=
    fun h => ⟨hFk _ h.1, fun hm => h.2.1 (Finset.mem_filter.2 ⟨h.1, hm⟩)⟩
  have g2 : ∀ {c e : D.Om}, (c ∈ F ∧ c ∉ B1 ∧ e ∈ F ∧ e ∉ B2) → e ∈ algebraicConstants p D ∧ si₀' (io e) ∉ E2 :=
    fun h => ⟨hFk _ h.2.2.1, fun hm => h.2.2.2 (Finset.mem_filter.2 ⟨h.2.2.1, hm⟩)⟩
  set R1 : D.Om → D.Om → Prop := fun c e => ∃ h : (c ∈ F ∧ c ∉ B1 ∧ e ∈ F ∧ e ∉ B2),
    v1 c (g1 h) (y₀ - si₀' (io e)) ≠ 0 with hR1
  set R2 : D.Om → D.Om → Prop := fun c e => ∃ h : (c ∈ F ∧ c ∉ B1 ∧ e ∈ F ∧ e ∉ B2),
    v2 e (g2 h) (y - si' (io c)) ≠ 0 with hR2
  set R3 : D.Om → D.Om → Prop := fun d e => (d + e ∈ F ∧ d + e ∉ B1 ∧ e ∈ F ∧ e ∉ B2) ∧
    t - t₀ - d ≠ 0 ∧ KummerClassVanishes p l D M ((t - t₀ - d) / (t₀ - e)) with hR3
  set R4 : D.Om → D.Om → Prop := fun d c => (c ∈ F ∧ c ∉ B1 ∧ c - d ∈ F ∧ c - d ∉ B2) ∧
    t - t₀ - d ≠ 0 ∧ KummerClassVanishes p l D M ((t - t₀ - d) / (t - c)) with hR4
  have u1 : ∀ c e e', R1 c e → R1 c e' → e = e' := by
    rintro c e e' ⟨h, hv⟩ ⟨h', hv'⟩
    by_contra hne
    exact TwistValuationUniqueness.val_uniq (hv1m c (g1 h)) (hv1u c (g1 h)) (hv1c c (g1 h)) hy₀
      (hv1F0 c (g1 h) y₀ (by simp) hy₀0) (epk e (hFk _ h.2.2.1)) (epk e' (hFk _ h'.2.2.1))
      (fun heq => hne (epinj _ (hFk _ h.2.2.1) _ (hFk _ h'.2.2.1) heq)) hv hv'
  have u2 : ∀ e c c', R2 c e → R2 c' e → c = c' := by
    rintro e c c' ⟨h, hv⟩ ⟨h', hv'⟩
    by_contra hne
    exact TwistValuationUniqueness.val_uniq (hv2m e (g2 h)) (hv2u e (g2 h)) (hv2c e (g2 h)) hy
      (hv2F0 e (g2 h) y (by simp) hy0) (cpk c (hFk _ h.1)) (cpk c' (hFk _ h'.1))
      (fun heq => hne (cpinj _ (hFk _ h.1) _ (hFk _ h'.1) heq)) hv hv'
  have u3 : ∀ d e e', R3 d e → R3 d e' → e = e' := by
    rintro d e e' ⟨h, hA, hz⟩ ⟨h', -, hz'⟩
    by_contra hne
    have he := hFk _ h.2.2.1
    have he' := hFk _ h'.2.2.1
    have ha1 := hAt0 e he
    have ha2 := hAt0 e' he'
    exact uniq_core hp hl hpl hO hKo (hS2 M) hau₀ hy₀
      ((D.Omm M).sub_mem ht₀M (hcM _ h.2.2.1)) ((D.Omm M).sub_mem ht₀M (hcM _ h'.2.2.1))
      (ht₀c e he) (ht₀c e' he') (epk e he) (epk e' he')
      (fun heq => hne (epinj _ he _ he' heq)) (hmt0M _ h.2.2.1) (hmt0M _ h'.2.2.1)
      ha1.1 ha2.1 ha1.2.2.1 ha2.2.2.1 ha1.2.2.2.1 ha1.2.2.2.2.1 ha2.2.2.2.1 ha2.2.2.2.2.1
      ha1.2.2.2.2.2 ha2.2.2.2.2.2 (hyp505 e (g2 h)) (hv2m e (g2 h)) (hv2u e (g2 h))
      (hv2c e (g2 h)) (hyp504 e (g2 h))
      ((D.Omm M).sub_mem ((D.Omm M).sub_mem htM ht₀M)
        (by have := (D.Omm M).sub_mem (hcM _ h.1) (hcM _ h.2.2.1); simpa using this)) hA hz hz'
  have u4 : ∀ d c c', R4 d c → R4 d c' → c = c' := by
    rintro d c c' ⟨h, hA, hz⟩ ⟨h', -, hz'⟩
    by_contra hne
    have hc := hFk _ h.1
    have hc' := hFk _ h'.1
    have ha1 := hAt c hc
    have ha2 := hAt c' hc'
    exact uniq_core hp hl hpl hO hKo (hS2 M) hau hy
      ((D.Omm M).sub_mem htM (hcM _ h.1)) ((D.Omm M).sub_mem htM (hcM _ h'.1))
      (htc c hc) (htc c' hc') (cpk c hc) (cpk c' hc')
      (fun heq => hne (cpinj _ hc _ hc' heq)) (hmtM _ h.1) (hmtM _ h'.1)
      ha1.1 ha2.1 ha1.2.2.1 ha2.2.2.1 ha1.2.2.2.1 ha1.2.2.2.2.1 ha2.2.2.2.1 ha2.2.2.2.2.1
      ha1.2.2.2.2.2 ha2.2.2.2.2.2 (hyp503 c (g1 h)) (hv1m c (g1 h)) (hv1u c (g1 h))
      (hv1c c (g1 h)) (hyp502 c (g1 h))
      ((D.Omm M).sub_mem ((D.Omm M).sub_mem htM ht₀M)
        (by have := (D.Omm M).sub_mem (hcM _ h.1) (hcM _ h.2.2.1); simpa using this)) hA hz hz'
  obtain ⟨c, hcF, e, heF, hcB, heB, nR1, nR2, hd0, nR3, nR4⟩ :=
    hb3 D.Om F hFsub B1 B2 (t - t₀) R1 R2 R3 R4 u1 u2 u3 u4 hcard
  have good : c ∈ F ∧ c ∉ B1 ∧ e ∈ F ∧ e ∉ B2 := ⟨hcF, hcB, heF, heB⟩
  have hck := hFk c hcF
  have hek := hFk e heF
  have hv1e : v1 c (g1 good) (y₀ - si₀' (io e)) = 0 := by
    by_contra h; exact nR1 ⟨good, h⟩
  have hv2c : v2 e (g2 good) (y - si' (io c)) = 0 := by
    by_contra h; exact nR2 ⟨good, h⟩
  have hx1M : t - c ∈ D.Omm M := (D.Omm M).sub_mem htM (hcM c hcF)
  have hx0M : t₀ - e ∈ D.Omm M := (D.Omm M).sub_mem ht₀M (hcM e heF)
  have hx10 := htc c hck
  have hx00 := ht₀c e hek
  set z := (t - c) / (t₀ - e) with hzdef
  have hzM : z ∈ D.Omm M := (D.Omm M).div_mem hx1M hx0M
  have hz0 : z ≠ 0 := div_ne_zero hx10 hx00
  have hzx : z * (t₀ - e) = t - c := div_mul_cancel₀ _ hx00
  have hA0 : t - t₀ - (c - e) ≠ 0 := fun h => hd0 (sub_eq_zero.1 h).symm
  have hio0 : io 0 = 0 := map_zero_of_isEquivariantConstantEmbedding hIo hp
  have Zt : (KummerClassVanishes p l D M z ∨ z ∈ algebraicConstants p D) →
      ∀ g ∈ barPart (K := K) p (D.Km M).fixingSubgroup, ∀ b, 1 ≤ b →
        ch M b z g ^ ((Qb l D b - 1) / l ^ padicValNat l (Qb l D b - 1)) = 1 := by
    rintro (hz | hzk) g hg b hb
    · exact hS2 M b hb z hzM hz0 hz g hg
    · have hgL : g ∈ GLa l D M b := RootsOfConstants.mem_levelGroup_of_fix_constants hl hpl hg.1 hg.2
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (io z) (hQ b hb)
      have hc' := hKo.2.2.2.2.2 M b hb z (le_sup_left (a := D.Omm M) hzM) hzk hz0 g hgL w hw
      have hwk := RootsOfConstants.root_const (hQ b hb) hw (hIo.2.1 hzk)
      have hiz : io z ≠ 0 := fun h0 => hz0 (hIo.1 hzk ⟨1, le_rfl, by simp [hp.ne_zero]⟩
        (h0.trans hio0.symm))
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact hiz (by rw [← hw, zero_pow (hQ b hb).ne'])
      rw [hc', hg.2 w hwk, div_self hw0, one_pow]
  have ha1 := hAt c hck
  have ha0 := hAt0 e hek
  have notzero : ¬ (KummerClassVanishes p l D M z ∨ z ∈ algebraicConstants p D) := fun hz =>
    QuotientKummerNonvanishing.not_kummer_vanishing_quotient hp hl hpl hO hKo hau hau₀ hy hy₀ hx1M hx0M hzM hx10 hx00 hz0 hzx
      (cpk c hck) (epk e hek) (hmtM c hcF) (hmt0M e heF) ha1.1 ha0.1 ha1.2.2.1 ha0.2.2.1
      ha1.2.2.2.1 ha1.2.2.2.2.1 ha0.2.2.2.1 ha0.2.2.2.2.1 ha1.2.2.2.2.2 ha0.2.2.2.2.2
      (hyp503 c (g1 good)) hv1e (hyp502 c (g1 good)) (Zt hz)
  have hznk : z ∉ algebraicConstants p D := fun h => notzero (Or.inr h)
  have hP0 : ¬ P0 p l D M z := by
    rintro (h | h | h)
    · exact notzero (Or.inl h)
    · have e1 : z - 1 = (t - t₀ - (c - e)) / (t₀ - e) := by
        rw [hzdef, div_sub_one hx00]; ring_nf
      exact nR3 ⟨⟨by simpa using hcF, by simpa using hcB, heF, heB⟩, hA0, by rw [← e1]; exact h⟩
    · have e1 : (z - 1) / z = (t - t₀ - (c - e)) / (t - c) := by
        rw [hzdef, div_sub_one hx00, div_div_div_cancel_right₀ hx00]; ring_nf
      exact nR4 ⟨⟨hcF, hcB, by simpa using heF, by simpa using heB⟩, hA0, by rw [← e1]; exact h⟩
  obtain ⟨yz, siz, siz', hyz, hauz, hwz⟩ : GOut p l D io ch z := by
    rcases hCG M z hzM hznk with h | h
    · exact absurd h hP0
    · exact h
  obtain ⟨mz, Cz, Uz, hzm, hCz1, hCzl, hUz, h1Uz, hAz⟩ :=
    ha p l hp hl hpl ka K hK D hR io ch hKo z yz siz siz' hauz hwz 0 ⟨1, le_rfl, by simp [hp.ne_zero]⟩
  rw [sub_zero] at hzm hAz
  have eyz : yz - siz' (io 0) = yz := by rw [hio0, TwistLevelRaising.si'_zero hauz, sub_zero]
  rw [eyz] at hAz
  set M' := max M mz with hM'
  have hMM : M ≤ M' := le_max_left _ _
  have hmzM : mz ≤ M' := le_max_right _ _
  have hx1M' := hmono hMM hx1M
  have hx0M' := hmono hMM hx0M
  have hzM' := hmono hMM hzM
  have hf1 : y - si' (io c) ≠ 0 := fun h' => hy (by rw [sub_eq_zero.1 h']; exact cpk c hck)
  have hf0 : y₀ - si₀' (io e) ≠ 0 := fun h' => hy₀ (by rw [sub_eq_zero.1 h']; exact epk e hek)
  have hyz0 : yz ≠ 0 := fun h => hyz (h ▸ k0)
  have hUo : IsOpen (Ut c ∩ Ut0 e ∩ Uz ∩ ((D.Km M').fixingSubgroup : Set (GK K))) :=
    ((ha1.2.2.2.1.inter ha0.2.2.2.1).inter hUz).inter (TwistLevelRaising.open_fix hO M')
  have h1U : (1 : GK K) ∈ Ut c ∩ Ut0 e ∩ Uz ∩ ((D.Km M').fixingSubgroup : Set (GK K)) :=
    ⟨⟨⟨ha1.2.2.2.2.1, ha0.2.2.2.2.1⟩, h1Uz⟩, Subgroup.one_mem _⟩
  have hmul : ∀ g, (D.Km M').fixingSubgroup ≤ (D.Km M').fixingSubgroup → g ∈ (D.Km M').fixingSubgroup →
      (∀ a ∈ kSet (K := K) p, g a = a) → ∀ b, 1 ≤ b →
        ch M' b (t - c) g = ch M' b z g * ch M' b (t₀ - e) g := by
    intro g _ hgM hgc b hb
    have hgL := RootsOfConstants.mem_levelGroup_of_fix_constants (b := b) hl hpl hgM hgc
    have e1 := hKo.2.2.1 M' b hb z (le_sup_left (a := D.Omm M') hzM') (t₀ - e)
      (le_sup_left (a := D.Omm M') hx0M') hz0 hx00 g hgL
    rwa [hzx] at e1
  have hCpos : (0 : ℤ) < ((Ct c * Ct0 e * Cz : ℕ) : ℤ) := by
    have := ha1.2.1; have := ha0.2.1
    exact_mod_cast Nat.pos_of_ne_zero (by positivity)
  obtain ⟨g, ⟨⟨⟨hgt, hg0⟩, hgz⟩, hgM⟩, hgc, Mg, nf, hMg, hnf, hact⟩ :=
    hyp502 c (g1 good) {y - si' (io c), y₀ - si₀' (io e), yz} _ hUo h1U
  have hn1 : nf (y - si' (io c)) ≠ 0 := by
    intro h0
    have := hnf _ (by simp) hf1
    rw [h0, Int.cast_zero] at this
    have hM : (0 : ℚ) < Mg := by exact_mod_cast hMg
    have := hyp503 c (g1 good)
    nlinarith
  have hn0 : nf (y₀ - si₀' (io e)) = 0 := by
    have := hnf _ (by simp) hf0
    rw [hv1e, mul_zero] at this
    exact_mod_cast this
  have rel1 := TwistRelationsAtZeros.rel_s1 hp hl hpl hO hau hau₀ hauz hf1 hf0 hyz0
    (fun N hN hc => by
      obtain ⟨ze, hze, hall⟩ := hact N hN hc
      exact ⟨ze, hze, hall _ (by simp) hf1, fun w hw => hn0 ▸ hall _ (by simp) hf0 w hw,
        hall _ (by simp) hyz0⟩)
    (fun b => ch M' b (t - c) g) (fun b => ch M' b (t₀ - e) g) (fun b => ch M' b z g)
    (TwistLevelRaising.raise hl hpl hO hKo hQ hx10 ((hmtM c hcF).trans hMM) ha1.1 ha1.2.2.2.2.2 hgt hgM hgc)
    (TwistLevelRaising.raise hl hpl hO hKo hQ hx00 ((hmt0M e heF).trans hMM) ha0.1 ha0.2.2.2.2.2 hg0 hgM
      hgc)
    (TwistLevelRaising.raise hl hpl hO hKo hQ hz0 hmzM hzm hAz hgz hgM hgc)
    (hmul g le_rfl hgM hgc)
  obtain ⟨g', ⟨⟨⟨hgt', hg0'⟩, hgz'⟩, hgM'⟩, hgc', Mg', nf', hMg', hnf', hact'⟩ :=
    hyp504 e (g2 good) {y - si' (io c), y₀ - si₀' (io e), yz} _ hUo h1U
  have hn2 : nf' (y₀ - si₀' (io e)) ≠ 0 := by
    intro h0
    have := hnf' _ (by simp) hf0
    rw [h0, Int.cast_zero] at this
    have hM : (0 : ℚ) < Mg' := by exact_mod_cast hMg'
    have := hyp505 e (g2 good)
    nlinarith
  have hn1' : nf' (y - si' (io c)) = 0 := by
    have := hnf' _ (by simp) hf1
    rw [hv2c, mul_zero] at this
    exact_mod_cast this
  have rel2 := TwistRelationsAtZeros.rel_s2 hp hl hpl hO hau hau₀ hauz hf1 hf0 hyz0
    (fun N hN hc => by
      obtain ⟨ze, hze, hall⟩ := hact' N hN hc
      exact ⟨ze, hze, fun w hw => hn1' ▸ hall _ (by simp) hf1 w hw, hall _ (by simp) hf0,
        hall _ (by simp) hyz0⟩)
    (fun b => ch M' b (t - c) g') (fun b => ch M' b (t₀ - e) g') (fun b => ch M' b z g')
    (TwistLevelRaising.raise hl hpl hO hKo hQ hx10 ((hmtM c hcF).trans hMM) ha1.1 ha1.2.2.2.2.2 hgt' hgM'
      hgc')
    (TwistLevelRaising.raise hl hpl hO hKo hQ hx00 ((hmt0M e heF).trans hMM) ha0.1 ha0.2.2.2.2.2 hg0' hgM'
      hgc')
    (TwistLevelRaising.raise hl hpl hO hKo hQ hz0 hmzM hzm hAz hgz' hgM' hgc')
    (hmul g' le_rfl hgM' hgc')
  exact ⟨siz, siz', _, _, _, _, hauz, mul_ne_zero hn1 hCpos.ne', neg_ne_zero.2
    (mul_ne_zero hn2 hCpos.ne'), rel1, rel2⟩

end G
end PadicSections
