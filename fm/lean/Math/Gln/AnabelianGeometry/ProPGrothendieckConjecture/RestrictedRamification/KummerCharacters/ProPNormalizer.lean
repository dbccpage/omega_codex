import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.KummerCharacters.ProPSylow
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.KummerCharacters.RankOneCharacters

noncomputable section
namespace ProPGrothendieck.RestrictedRamification
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Subgroup
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [Pf G] (c : Multiplicative ℤ_[p] →ₜ* G)

omit [Pf G] in
theorem ofAdd_pow_prime_pow_eq_ofAdd_mul (t : ℤ_[p]) (n : ℕ) : c (ofAdd t) ^ p ^ n = c (ofAdd ((p : ℤ_[p]) ^ n * t)) := by
  rw [← map_pow, ← ofAdd_nsmul]; simp

omit [Pf G] in
theorem isProPSubgroup_range : isProPSubgroup p c.toMonoidHom.range := by
  rintro _ ⟨t, rfl⟩ V
  have h : Filter.Tendsto (fun n : ℕ => c (ofAdd ((p : ℤ_[p]) ^ n * t.toAdd))) Filter.atTop (nhds (c (ofAdd (0 * t.toAdd)))) :=
    ((c.continuous_toFun.comp continuous_ofAdd).tendsto _).comp ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (PadicInt.norm_p (p := p) ▸ inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))).mul_const _)
  obtain ⟨n, hn⟩ := (h.eventually (V.isOpen.mem_nhds (by simp))).exists
  exact ⟨n, (ofAdd_pow_prime_pow_eq_ofAdd_mul c t.toAdd n).symm ▸ hn⟩

theorem normalisersSmall_holds : NormalisersSmall := by
  intro p _ G _ _ _ hp χ hχ T c c1 hc
  have hW : c.toMonoidHom.range ≤ χ.ker := by rintro _ ⟨t, rfl⟩; exact hc t
  have cW : IsClosed (χ.ker : Set G) := isClosed_singleton.preimage hχ
  have i : Function.Injective c := (injective_iff_map_eq_one c).2 fun t e => by
    by_contra h
    have s := PadicInt.unitCoeff_spec (x := t.toAdd) h
    generalize PadicInt.unitCoeff (x := t.toAdd) h = u at s
    have := eq_of_pow_prime_pow_eq_of_isProPSubgroup T (isProPSubgroup_range c) hW t.toAdd.valuation ⟨ofAdd u.1, rfl⟩ (one_mem _) ((ofAdd_pow_prime_pow_eq_ofAdd_mul c u.1 _).trans (by rw [mul_comm, ← s, one_pow]; exact e))
    refine c1 (ContinuousMonoidHom.ext fun r => ?_)
    simpa using (map_apply_ofAdd_eq_conj_of_one c c 1 continuous_const u.1 1 (by simpa using this.symm) (u⁻¹.1 * r.toAdd)).symm
  have ie : ∀ k, Function.Injective (padicPowerParametrization c k) := fun k => i.comp (mul_right_injective₀ (pow_ne_zero k (NeZero.ne (p : ℤ_[p]))))
  refine ⟨i, fun A => ?_⟩
  have r0 : charactersKillingRankLeOne p ∅ {h | χ h = 1 ∧ ∃ k, Commute (c (ofAdd 1) ^ p ^ k) h} := fun θ m θ' m' a ⟨a1, j, a2⟩ b ⟨b1, k, b2⟩ e e' => by
    have zr : c (ofAdd 1) ^ p ^ (j + k) ∈ c.toMonoidHom.range := ⟨_, map_pow c _ _⟩
    obtain ⟨P, l, z, hP, H⟩ := sylow_exists_proP_subgroup_le_with_same_image (p := p) (.of_card (n := 2) (by simp [sq])) (θ.prod θ') (by rw [MonoidHom.ker_prod]; exact IsOpen.inter m.1 m'.1)
      (χ.ker ⊓ centralizer {c (ofAdd 1) ^ p ^ (j + k)}) (cW.inter (Set.isClosed_centralizer _)) ⟨hW zr, mem_centralizer_singleton_iff.2 rfl⟩
      fun g hg => isProPSubgroup_range c g (zpowers_le.2 zr hg)
    obtain ⟨x, hx, ex⟩ := H a ⟨a1, mem_centralizer_singleton_iff.2 (by rw [pow_add, pow_mul]; exact (a2.pow_left _).symm)⟩
    obtain ⟨y, hy, ey⟩ := H b ⟨b1, mem_centralizer_singleton_iff.2 (by rw [add_comm, pow_add, pow_mul]; exact (b2.pow_left _).symm)⟩
    have := commute_trans_of_isProPSubgroup T hP (l.trans inf_le_left) z (fun h => one_ne_zero (congrArg toAdd (ie (j + k) (a₁ := ofAdd 1) (((ofAdd_pow_prime_pow_eq_ofAdd_mul c 1 _).symm.trans h).trans (map_one _).symm))))
      hy hx (mem_centralizer_singleton_iff.1 (l hy).2).symm (mem_centralizer_singleton_iff.1 (l hx).2).symm
    by_contra h
    exact e ((congrArg Prod.fst ex).symm.trans ((T ⊤ _ (comp_mem_continuousCharactersModN (Subgroup.subtype _) continuous_subtype_val m'.1) _ (comp_mem_continuousCharactersModN (Subgroup.subtype _) continuous_subtype_val m.1)
      ⟨y, trivial⟩ ⟨x, trivial⟩ (l hy).1 (l hx).1 fun k => h ((congrArg Prod.snd ey).symm.trans k)).2 (Subtype.ext this) ((congrArg Prod.snd ex).trans e')))
  have r1 : charactersKillingRankLeOne p {h | χ h = 1 ∧ ∃ k, Commute (c (ofAdd 1) ^ p ^ k) h} {h | χ h = 1 ∧ h ∈ OpenPartNormalizers c} := fun θ m θ' m' a ⟨a1, j, a2⟩ b ⟨b1, k, b2⟩ => by
    obtain ⟨ψ, s, t⟩ := exists_continuous_hom_commute_of_eq_one (padicPowerParametrization c (j + k)) (ie _) (χ.ker ⊓ normalizer (padicPowerImage c (j + k))) fun h m => nb_Z_eq_range_nb_e c _ ▸ conj_padicPowerParametrization_mem c _ m.2
    exact charactersKillingRankLeOne_of_hom_padicInt hp _ (cW.inter (isClosed_normalizer_padicPowerImage c _)) ψ s _ (fun h e => by exact ⟨h.2.1, j + k, (ofAdd_pow_prime_pow_eq_ofAdd_mul c 1 _).symm ▸ t h e⟩) θ m θ' m'
      a ⟨a1, normalizer_padicPowerImage_mono c (Nat.le_add_right j k) a2⟩ b ⟨b1, normalizer_padicPowerImage_mono c (Nat.le_add_left k j) b2⟩
  have r2 : charactersKillingRankLeOne p {h | χ h = 1 ∧ h ∈ OpenPartNormalizers c} (OpenPartNormalizers c) := fun θ m θ' m' a ⟨j, a2⟩ b ⟨k, b2⟩ =>
    charactersKillingRankLeOne_of_hom_padicInt hp _ (isClosed_normalizer_padicPowerImage c (j + k)) ((Units.coeHom _).comp (χ.comp (Subgroup.subtype _))) (Units.continuous_val.comp (hχ.comp continuous_subtype_val)) _
      (fun h e => by exact ⟨Units.ext e, j + k, h.2⟩) θ m θ' m' a (normalizer_padicPowerImage_mono c (Nat.le_add_right j k) a2) b (normalizer_padicPowerImage_mono c (Nat.le_add_left k j) b2)
  have := (encard_charactersKilling_union_le A r0).trans (mul_le_mul_right ((encard_charactersKilling_union_le A r1).trans (mul_le_mul_right (encard_charactersKilling_union_le A r2) _)) _)
  rwa [Set.union_empty, ← mul_assoc, ← mul_assoc, ← pow_three'] at this
end ProPGrothendieck.RestrictedRamification
