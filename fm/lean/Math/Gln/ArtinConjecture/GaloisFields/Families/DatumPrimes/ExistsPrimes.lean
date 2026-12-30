import Gln.ArtinConjecture.GaloisFields.Families.DatumPrimes.IndexArithmetic
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob cyc qN)
open ArtinGalois.Data (LieOverSamePlace)
noncomputable section
namespace ArtinGaloisProofs.F0K_dat

theorem exists_primes (k F' : Fld) [NumberField F'] (hle : k ≤ F') (gs : Finset AbsGaloisRat) (Q : AbsGaloisRat → ℕ → Ideal Zb)
    (hmax : ∀ g ∈ gs, ∀ n, (Q g n).IsMaximal)
    (hdist : ∀ g ∈ gs, ∀ g' ∈ gs, ∀ n n', LieOverSamePlace k (Q g n) (Q g' n') → g = g' ∧ n = n') :
    ∃ (r : ℕ) (rep : Fin r → ℕ → Ideal Zb) (gi : Fin r → AbsGaloisRat), (∀ i, gi i ∈ gs) ∧
      (∀ i n, ∃ m ≥ n, ∃ σ ∈ Gal k, rep i n = σ • Q (gi i) m) ∧
      (∀ i n i' n', (rep i n).under (𝓞 F') = (rep i' n').under (𝓞 F') → i = i' ∧ n = n') ∧
      ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, (∀ i (P : Ideal Zb), P.IsMaximal → P.under (𝓞 F') = (rep i n).under (𝓞 F') →
          ∃ σ ∈ Gal k, P = σ • Q (gi i) n) ∧
        ∀ g' ∈ gs, ∀ σ ∈ Gal k, ∃ i, gi i = g' ∧ (σ • Q g' n).under (𝓞 F') = (rep i n).under (𝓞 F') := by
  classical
  let Mb := Nat.card (F' →ₐ[ℚ] Qb)
  have hPl := fun g n => finite_Pl_and_card_le_card_algHom k F' (Q g n)
  let cnt : ℕ → (gs → Fin (Mb + 1)) := fun n g => ⟨Nat.card (PlacesAboveConjugates k F' (Q g n)), Nat.lt_succ_of_le (hPl g n).2⟩
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  obtain ⟨c, hc⟩ : ∃ c, {n | cnt n = c} ∈ U := by
    have hU : (⋃ c ∈ (Set.univ : Set (gs → Fin (Mb + 1))), {n | cnt n = c}) ∈ U := by
      have : (⋃ c ∈ (Set.univ : Set (gs → Fin (Mb + 1))), {n | cnt n = c}) = Set.univ := by
        ext n; simp
      rw [this]; exact Filter.univ_mem
    obtain ⟨c, -, h⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).1 hU
    exact ⟨c, h⟩
  obtain ⟨S, hSU, hSc, hT⟩ := parity_split U _ hc
  let h := Nat.nth (fun n => n ∈ Sᶜ)
  have hmono : StrictMono h := Nat.nth_strictMono hT
  have hmem : ∀ a, h a ∈ Sᶜ := Nat.nth_mem_of_infinite hT
  have hcard : ∀ n, n ∈ S → ∀ g : gs, Nat.card (PlacesAboveConjugates k F' (Q g n)) = c g := fun n hn g =>
    congrArg Fin.val (congrFun (hSc hn) g)
  let eP : ∀ n, n ∈ S → ∀ g : gs, Fin (c g) ≃ PlacesAboveConjugates k F' (Q g n) := fun n hn g =>
    haveI := (hPl g n).1; (Finite.equivFinOfCardEq (hcard n hn g)).symm
  let ι := Σ g : gs, Fin (c g)
  let r := Fintype.card ι
  let eι : Fin r ≃ ι := (Fintype.equivFin ι).symm
  let gi : Fin r → AbsGaloisRat := fun i => ((eι i).1 : AbsGaloisRat)
  let sg : ∀ n (hn : n ∈ S) (s : ι), AbsGaloisRat := fun n hn s => Classical.choose (eP n hn s.1 s.2).2
  have sg_spec : ∀ n (hn : n ∈ S) (s : ι), sg n hn s ∈ Gal k ∧
      (eP n hn s.1 s.2 : RamanujanSelberg.Pl F').asIdeal = (sg n hn s • Q s.1 n).under (𝓞 F') :=
    fun n hn s => Classical.choose_spec (eP n hn s.1 s.2).2
  let repOf : ∀ n, n ∈ S → ι → Ideal Zb := fun n hn s => sg n hn s • Q s.1 n
  let rep : Fin r → ℕ → Ideal Zb := fun i n =>
    if hn : n ∈ S then repOf n hn (eι i) else Q (gi i) (h (r * n + i))
  have hgi : ∀ i, gi i ∈ gs := fun i => (eι i).1.2
  have hQmax : ∀ i m, (Q (gi i) m).IsMaximal := fun i m => hmax _ (hgi i) m
  have hrep_good : ∀ i n (hn : n ∈ S), rep i n = repOf n hn (eι i) := fun i n hn => by simp [rep, hn]
  have hrep_bad : ∀ i n, n ∉ S → rep i n = Q (gi i) (h (r * n + i)) := fun i n hn => by simp [rep, hn]
  have hform : ∀ i n, ∃ σ ∈ Gal k, rep i n = σ • Q (gi i) (if n ∈ S then n else h (r * n + i)) := by
    intro i n
    by_cases hn : n ∈ S
    · exact ⟨_, (sg_spec n hn (eι i)).1, by rw [hrep_good i n hn, if_pos hn]⟩
    · exact ⟨1, one_mem _, by rw [hrep_bad i n hn, if_neg hn, one_smul]⟩
  refine ⟨r, rep, gi, hgi, ?_, ?_, ?_⟩
  · intro i n
    obtain ⟨σ, hσ, e⟩ := hform i n
    refine ⟨_, ?_, σ, hσ, e⟩
    split_ifs with hn
    · exact le_rfl
    · have : 0 < r := Fin.pos i
      exact le_trans (le_trans (Nat.le_mul_of_pos_left n this) (Nat.le_add_right _ _)) (hmono.id_le _)
  · intro i n i' n' e
    obtain ⟨σ, hσ, e1⟩ := hform i n
    obtain ⟨σ', hσ', e2⟩ := hform i' n'
    have ek := under_eq_of_le hle e
    rw [e1, e2, under_smul hσ, under_smul hσ'] at ek
    obtain ⟨hg, hl⟩ := hdist _ (hgi i) _ (hgi i') _ _ ek
    by_cases hn : n ∈ S <;> by_cases hn' : n' ∈ S
    · rw [if_pos hn, if_pos hn'] at hl
      subst hl
      refine ⟨?_, rfl⟩
      rw [hrep_good i n hn, hrep_good i' n hn] at e
      have e3 : (eP n hn (eι i).1 (eι i).2 : RamanujanSelberg.Pl F') = eP n hn (eι i').1 (eι i').2 := by
        apply place_ext
        rw [(sg_spec n hn _).2, (sg_spec n hn _).2]; exact e
      have hg' : ((eι i).1 : AbsGaloisRat) = ((eι i').1 : AbsGaloisRat) := hg
      apply eι.injective
      generalize eι i = s at e3 hg'
      generalize eι i' = s' at e3 hg'
      obtain ⟨a, j⟩ := s
      obtain ⟨a', j'⟩ := s'
      have : a = a' := Subtype.ext hg'
      subst this
      have : j = j' := (eP n hn a).injective (Subtype.ext e3)
      rw [this]
    · rw [if_pos hn, if_neg hn'] at hl
      exact absurd (hl ▸ hmem _) (not_not.2 hn)
    · rw [if_neg hn, if_pos hn'] at hl
      exact absurd (hl ▸ hmem _) (not_not.2 hn')
    · rw [if_neg hn, if_neg hn'] at hl
      obtain ⟨h1, h2⟩ := eq_of_lin i.2 i'.2 (hmono.injective hl)
      exact ⟨Fin.ext h2, h1⟩
  · filter_upwards [show S ∈ (ArtinGalois.Fam.NatHyperfilter₂ : Filter ℕ) from hSU] with n hn
    refine ⟨fun i P hP hPu => ?_, fun g' hg' σ hσ => ?_⟩
    · have hr := hrep_good i n hn
      have := hQmax i n
      have : (rep i n).IsMaximal := by rw [hr]; exact smul_max _ _
      obtain ⟨τ, hτ, hPτ⟩ := CharactersWithLocalConditions.trans_primes F' (rep i n) P hPu.symm
      refine ⟨τ * sg n hn (eι i), mul_mem (Gal_anti hle hτ) (sg_spec n hn (eι i)).1, ?_⟩
      rw [hPτ, hr, mul_smul]
    · haveI := hmax g' hg' n
      have : (σ • Q g' n).IsMaximal := smul_max _ _
      let v : RamanujanSelberg.Pl F' := placeOf F' (σ • Q g' n) inferInstance
      have hv : v ∈ PlacesAboveConjugates k F' (Q g' n) := ⟨σ, hσ, rfl⟩
      let j := (eP n hn ⟨g', hg'⟩).symm ⟨v, hv⟩
      let i := eι.symm ⟨⟨g', hg'⟩, j⟩
      have he : eι i = ⟨⟨g', hg'⟩, j⟩ := eι.apply_symm_apply _
      refine ⟨i, by simp only [gi, he], ?_⟩
      rw [hrep_good i n hn, he]
      show _ = (sg n hn ⟨⟨g', hg'⟩, j⟩ • Q g' n).under (𝓞 F')
      rw [← (sg_spec n hn ⟨⟨g', hg'⟩, j⟩).2]
      show _ = ((eP n hn ⟨g', hg'⟩ j : PlacesAboveConjugates k F' (Q g' n)) : RamanujanSelberg.Pl F').asIdeal
      rw [show eP n hn ⟨g', hg'⟩ j = ⟨v, hv⟩ from (eP n hn ⟨g', hg'⟩).apply_symm_apply _]
      rfl

end ArtinGaloisProofs.F0K_dat
