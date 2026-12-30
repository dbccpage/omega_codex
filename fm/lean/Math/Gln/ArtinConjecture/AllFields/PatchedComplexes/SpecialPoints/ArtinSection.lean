import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFields.CyclicPatchedModules.S1
open ArtinSoluble ArtinAllFields ArtinAllFields.Fld Function
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev}

theorem surj_off (hS : S.Full) (v : S.primes)
    (l1 : ∀ η ∈ S.homs (ZMod p), (∀ w ∈ S, F.prime w ≠ v → w.IsDeep F.G → ∀ g : F.G, ↑g ∈ w.D → η g = 0) → ∃ c : ZMod p, η = c • F.σ) :
    Surjective (S.art.comp (S.part {v}ᶜ)) := by
  refine BaseChange₃.UnitsAndCharacters.surjective_of_chars (p := p) (S.art.comp (S.part {v}ᶜ)).toMonoidHom fun χ c z => ?_
  have van : ∀ w ∈ S, F.prime w ≠ v → ∀ g : F.G, ↑g ∈ w.D → χ (S.toCl g) = 0 := fun w hw ne g hg => by
    have := z (S.loc w g)
    have e : S.part {v}ᶜ (S.loc w g) = S.loc w g := S.ext_proj fun u => by
      rw [S.proj_part]
      split_ifs with h
      · rfl
      · obtain rfl : u = v := not_not.1 h
        exact (S.proj_incl_of_ne (Ne.symm ne) _).symm
    change χ (S.art (S.part {v}ᶜ (S.loc w g))) = 0 at this
    rwa [e, S.artin_loc hw g hg] at this
  obtain ⟨k, hk⟩ := l1 (χ ∘ S.toCl) (BaseChange₃.UnitsAndCharacters.comp_mem_homs c) fun w hw ne _ g hg => van w hw ne g hg
  obtain ⟨w, hw, ne, hwit⟩ : ∃ w ∈ S, F.prime w ≠ v ∧ F.IsWitness w := by
    obtain ⟨w, a, b⟩ := hS.witness
    obtain ⟨w', a', b'⟩ := hS.witnessBar
    by_cases h : F.prime w = v
    · refine ⟨w', S.isLevel.pPlaces_subset a'.1, fun h' => ?_, b'⟩
      obtain ⟨g, hg, rfl⟩ := F.prime_eq_iff.1 (h.trans h'.symm)
      exact a'.2 (by simpa using (E.isPrimeSet_P (K := F.G) F.le).stable g⁻¹ (inv_mem hg) _ a)
    · exact ⟨w, S.isLevel.pPlaces_subset (E.P_subset a), h, b⟩
  obtain ⟨g, hg, hσ⟩ := hwit
  have h0 := congrFun hk g
  simp only [comp_apply, van w hw ne g hg, Pi.smul_apply, smul_eq_mul, zero_eq_mul, hσ, or_false] at h0
  exact (toCl_surjective _ _).forall.2 fun x => by simpa [h0] using congrFun hk x

theorem exists_section (hS : S.Full) (hd : S.IsDeep) (f1 : F.F1) (v : S.primes)
    (l1 : ∀ η ∈ S.homs (ZMod p), (∀ w ∈ S, F.prime w ≠ v → w.IsDeep F.G → ∀ g : F.G, ↑g ∈ w.D → η g = 0) → ∃ c : ZMod p, η = c • F.σ) :
    ∃ c : S.LevelClassGroup →ₜ* S.H, (∀ g, S.art (c g) = g) ∧ ∀ g, S.proj v (c g) = 1 := by
  have surj : Surjective (S.art.prod (S.proj v)) := fun ⟨x, y⟩ => by
    obtain ⟨z, hz⟩ := surj_off hS v l1 (x / S.art (S.incl v y))
    change S.art (S.part {v}ᶜ z) = _ at hz
    refine ⟨S.incl v y * S.part {v}ᶜ z, Prod.ext ?_ ?_⟩
    · change S.art _ = x
      rw [map_mul, hz, mul_div_cancel]
    · change S.proj v _ = y
      rw [map_mul, S.proj_incl, S.proj_part, if_neg (fun h => h rfl), mul_one]
  obtain ⟨s₀, hs₀⟩ := (BaseChange₃.hypU_of_full hS).split
  obtain ⟨s, hs⟩ := BaseChange₃.UnitsAndCharacters.exists_section (p := p) (S.art.prod (S.proj v)) surj fun n x hx => by
    have h1 : S.art x ^ p ^ n = 1 := (map_pow S.art x _).symm.trans (congrArg Prod.fst hx)
    have h2 : S.proj v x ^ p ^ n = 1 := (map_pow (S.proj v) x _).symm.trans (congrArg Prod.snd hx)
    have e : (x / s₀ (S.art x)) ^ p ^ n = x ^ p ^ n := by rw [div_pow, ← map_pow s₀, h1, map_one, div_one]
    have hu : S.art (x / s₀ (S.art x)) = 1 := by rw [map_div, hs₀, div_self']
    generalize x / s₀ (S.art x) = u at e hu
    have fin : IsOfFinOrder (S.proj v u) := isOfFinOrder_iff_pow_eq_one.2
      ⟨p ^ n, pow_pos hp.out.pos n, by rw [← map_pow, e, map_pow, h2]⟩
    rcases hd _ (S.mem_primes.1 v.2) with wild | deep
    · obtain ⟨r, hr, hq, -, -, hnd, htor⟩ := BaseChange₃.exists_root hS
      have wit : F.IsWitness v.1.place := f1 _ wild
      obtain ⟨k, hk : S.proj v r ^ k = S.proj v u⟩ := (htor v wit).le fin
      refine ⟨u / r ^ k, ?_, ?_⟩
      · exact Prod.ext (show S.art _ = 1 by rw [map_div, hu, map_zpow, S.mem_U.1 hr, one_zpow, div_one])
          (show S.proj v _ = 1 by rw [map_div, map_zpow, hk, div_self'])
      · have : (r ^ k) ^ p ^ n = 1 := by
          rw [← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, hq, ← hnd v (BaseChange₃.UnitsAndCharacters.not_deep wit),
            orderOf_dvd_iff_zpow_eq_one, zpow_mul, zpow_natCast, hk, ← map_pow, e, map_pow, h2]
        rw [div_pow, this, div_one, e]
    · exact ⟨u, Prod.ext hu (BaseChange₃.UnitsAndCharacters.free_deep deep _ fin), e⟩
  refine ⟨s.comp (.inl S.LevelClassGroup v.1.H), fun g => congrArg Prod.fst (hs (g, 1)), fun g => congrArg Prod.snd (hs (g, 1))⟩

end ArtinAllFields.CyclicPatchedModules.S1
