import Gln.ArtinConjecture.AllFields.CharacterSpaces.InitialPoints
noncomputable section
namespace ArtinAllFields.Sheet.PadicTangentLemmas
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev Sheet
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n : ℕ} {O R R' : Type}
  [CommRing O] [PComplete p O] [CommRing R] [CommRing R']

section
variable {Γ Δ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ]
theorem taylor_padicIntPoint {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] (x : Pt O Γ R) : x.taylor.zp = x.zp.taylor := RingHom.ext fun μ => by
  change mapCoeff Γ x (prodEquiv O Γ Γ (push O _ (mapCoeff Γ _ μ))) = _
  rw [push_mapCoeff, prodEquiv_mapCoeff, mapCoeff_mapCoeff]; rfl

def tan (z : Pt O Γ R) (η : Γ →* Multiplicative ℤ_[p]) (μ : Iwasawa O Γ) : R := measureIntegral (z.taylor μ) fun g => (η g).toAdd
variable [PComplete p R] (z : Pt O Γ R) (η : Γ →* Multiplicative ℤ_[p])

theorem isDer_tan : IsDer z (tan z η) := by
  have c := continuous_hom η
  refine ⟨fun a b => by simp only [tan, map_add, moment_add_left _ _ c], fun a b => ?_⟩
  have := dvd_moment_mul_sub_sum (z.taylor a) (z.taylor b) (u := ![1, fun g => (η g).toAdd]) (v := ![fun g => (η g).toAdd, 1]) (c := 0) c
    (Fin.forall_fin_two.2 ⟨continuous_const, c⟩) (Fin.forall_fin_two.2 ⟨c, continuous_const⟩) (by simp [add_comm])
  simp only [map_zero, zero_dvd_iff, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, measureIntegral_one, Pt.aug_taylor] at this
  simp only [tan, map_mul]
  linear_combination this

theorem tan_of (g : Γ) : tan z η (of O g - 1) = z.chr g * padicIntHom p R (η g).toAdd := by
  rw [(isDer_tan z η).sub, (isDer_tan z η).one, sub_zero, tan, Pt.taylor_of, ← Algebra.smul_def, moment_smul_left _ (continuous_hom η), measureIntegral_of (continuous_hom η)]

theorem tan_pull (φ : Δ →ₜ* Γ) (ν) : tan z η (((Pt.univ O Γ).pull φ).zp ν) = measureIntegral ((z.pull φ).zp.taylor ν) fun g => (η (φ g)).toAdd := by
  change measureIntegral ((z.taylor.pull φ).zp ν) _ = _
  rw [Pt.taylor_pull, Pt.padicIntPoint_map, taylor_padicIntPoint]
  exact moment_push (continuous_hom η) φ _
end

def rat (x : Pt O (S.Tor N) R) (i j : Fin N) : Pt ℤ_[p] S.LevelClassGroup R := (x.pull (S.glob i / S.glob j)).zp

theorem map_linkIdeal_le {x : Pt O (S.Tor N) R} {𝔰 : Ideal (S.𝔸 O N)} {K : Ideal R} : (S.linkIdeal 𝔰).map x ≤ K ↔
    ∀ i j, i < j → S.zeta ∈ S.ratios 𝔰 i j → rat x i j S.zeta ∈ K ∧ rat x i j S.zeta' ∈ K := by
  simp only [linkIdeal, Ideal.map_le_iff_le_comap, iSup_le_iff, Ideal.span_le, Set.pair_subset_iff]; rfl


variable {s : ℕ} {a : Fin s → S.H} (b : IsUBasis S a)
include b
theorem exists_indep (hU : S.HasSplitArtinAndInjectiveUnits) {K : Type} [Field K] [CharP K p] {z : Pt O (S.Tor (n + 1)) K} {𝔰} (h : S.IsSeedPt 𝔰) (hz : ∀ μ, z μ = 0 → μ ∈ 𝔰) :
    ∃ e : Fin (n + 1) × Fin s ⊕ Fin n ⊕ Fin n → S.𝔸 O (n + 1), (∀ i, e i ∈ (⨆ i, S.GlobalCharacterIdeal O i) ⊔ S.linkIdeal 𝔰) ∧
      ∀ c : _ → K, (∀ η, ∑ i, c i * tan z η (e i) = 0) → ∀ i, c i = 0 := by
  choose par lt link _ using fun j : Fin n => h.seed j.succ j.succ_pos
  have m (j) := map_linkIdeal_le (x := Pt.univ O (S.Tor (n + 1))).1 (Ideal.map_id _).le _ _ (lt j) (link j).zeta_mem
  refine ⟨Sum.elim (fun k => of O (S.emb k.1 (a k.2)) - 1) (Sum.elim (fun j => rat (Pt.univ O _) (par j) j.succ S.zeta)
    fun j => rat (Pt.univ O _) (par j) j.succ S.zeta'), ?_, fun c hc => ?_⟩
  · rintro (k | j | j)
    · exact Ideal.mem_sup_left (Ideal.mem_iSup_of_mem k.1 (of_sub_one_mem_augIdeal ⟨_, b.mem _, rfl⟩))
    · exact Ideal.mem_sup_right (m j).1
    · exact Ideal.mem_sup_right (m j).2
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, tan_of, rat, tan_pull, ← Finset.sum_add_distrib] at hc
  have links (j) : c (.inr (.inl j)) = 0 ∧ c (.inr (.inr j)) = 0 := by
    induction j using WellFoundedGT.induction with | ind j ih => ?_
    have key (ξ) (hξ : ξ ∈ S.homs ℤ_[p]) :
        c (.inr (.inl j)) * rat z (par j) j.succ (S.zetaMul ξ) + c (.inr (.inr j)) * rat z (par j) j.succ (S.zetaMul (F.dε * ξ)) = 0 := by
      obtain ⟨f, hf⟩ := S.mem_homs_iff.1 hξ
      obtain ⟨η, hη⟩ : ∃ η : S.Tor (n + 1) →* Multiplicative ℤ_[p], ∀ i g, η (S.emb i g) = if j.succ = i then (f (S.art g))⁻¹ else 1 :=
        ⟨f⁻¹.comp (S.art.toMonoidHom.comp (Pi.evalMonoidHom _ j.succ)), fun i g => by
          change (f (S.art (S.emb i g j.succ)))⁻¹ = _
          rw [emb_apply]; split_ifs <;> simp only [map_one, inv_one]⟩
      have e := hc η
      have z₁ (k) : S.art (a k) = 1 := b.mem k
      have z₂ (μ : Iwasawa K S.LevelClassGroup) : measureIntegral μ (fun _ => (0 : ℤ_[p])) = 0 := by
        have := moment_smul_right μ (f := 1) continuous_const (0 : ℤ_[p])
        rwa [zero_smul, map_zero, zero_mul] at this
      simp only [glob_div, map_mul, map_inv, hη, z₁, map_one, inv_one, ite_self, toAdd_one, map_zero, mul_zero, Finset.sum_const_zero, zero_add, hU.artin_section] at e
      rw [Fintype.sum_eq_single j] at e
      · have o : (fun g => (f g).toAdd) = ξ ∘ S.out := funext fun g => by rw [Function.comp_apply, hf, toCl_out]
        simp only [if_neg (lt j).ne', if_true, one_mul, inv_inv, o] at e
        rw [zeta', zetaMul, Fld.Lev.int, moment_moment_taylor₂ _ isFn_dε.continuous (isFn_of_mem hξ).continuous] at e
        rw [apply_zetaMul (isFn_of_mem hξ), apply_zetaMul (isFn_dε.mul (isFn_of_mem hξ))]
        exact e
      · intro l ne
        obtain h | h := ne.lt_or_gt
        · have h := Fin.succ_lt_succ_iff.2 h
          simp only [if_neg h.ne', if_neg ((lt l).trans h).ne', inv_one, mul_one, toAdd_one, z₂, mul_zero, add_zero]
        · simp only [ih l h, zero_mul, add_zero]
    obtain ⟨ξ, h₁, ξ', h₂, ne⟩ := (link j).exists_minor
    replace ne : rat z (par j) j.succ _ ≠ 0 := fun e => ne (hz _ e)
    rw [RingHom.map_sub, RingHom.map_mul, RingHom.map_mul] at ne
    have two {x y a b a' b' : K} (ne : a * b' - a' * b ≠ 0) (e : x * a + y * b = 0) (e' : x * a' + y * b' = 0) : x = 0 ∧ y = 0 :=
      ⟨mul_right_cancel₀ ne (by linear_combination b' * e - b * e'), mul_right_cancel₀ ne (by linear_combination a * e' - a' * e)⟩
    exact two ne (key ξ h₁) (key ξ' h₂)
  rintro (k | j | j)
  · obtain ⟨η, hη⟩ := b.dual k.2
    have e := hc (η.comp (Pi.evalMonoidHom _ k.1))
    have d (l : Fin (n + 1) × Fin s) : padicIntHom p K (η.comp (Pi.evalMonoidHom _ k.1) (S.emb l.1 (a l.2))).toAdd = if l = k then 1 else 0 := by
      change padicIntHom p K (η (S.emb l.1 (a l.2) k.1)).toAdd = _
      rw [emb_apply]
      by_cases h : k.1 = l.1
      · simp [h, hη, Prod.ext_iff]
      · simp [h, Ne.symm h, Prod.ext_iff]
    simp only [links, zero_mul, add_zero, Finset.sum_const_zero, d] at e
    simpa using e
  · exact (links j).1
  · exact (links j).2

end ArtinAllFields.Sheet.PadicTangentLemmas
