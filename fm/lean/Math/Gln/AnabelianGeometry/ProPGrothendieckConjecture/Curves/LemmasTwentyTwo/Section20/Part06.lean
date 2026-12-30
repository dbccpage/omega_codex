import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section20.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R ProPGrothendieck.CurveTowers.C AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {x : F} {N : Subfield F} [IsGalois N F] {L : IntermediateField (Qb p) F}
theorem exists_abv_eq_norm_const (h : IsSmoothWithCoordinate v D L x) {a} (m : a ∈ L) (a0 : a ≠ 0) : ∃ c : Qb p, v a = ‖c‖ := by
  obtain ⟨N, ϖ, -, s, -, b⟩ := h.2.1 {⟨a, m⟩}
  exact ((b _ (s _ (Finset.mem_singleton_self _))).1 a0).elim fun n e => ⟨_, e.trans (norm_zpow _ _).symm⟩
variable (H : dsC v D L x) (e : adjoin (Qb p) (N : Set F) = L) (n0 : ∀ c : ℚ_[p], algebraMap (Qb p) F (algebraMap _ _ c) ∈ N) (xN : x ∈ N)
include H e n0 xN
theorem algEquiv_mem_and_abv_eq (τ : F ≃ₐ[N] F) (a) (m : a ∈ L) : τ a ∈ L ∧ v (τ a) = v a := by
  obtain ⟨b, -, hb⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := ℚ_[p]) (L' := N) (algebraMap (Qb p) F) fun c => ⟨⟨_, n0 c⟩, rfl⟩
  have l : ∀ (τ : F ≃ₐ[N] F), ∀ a ∈ L, τ a ∈ L := fun τ a m => (Subfield.closure_le (t := L.toSubfield.comap (τ : F →+* F))).2 (Set.union_subset
    (by rintro _ ⟨c, rfl⟩; exact Set.mem_of_eq_of_mem (s := L) (hb τ c).symm (L.algebraMap_mem _)) fun a o => Set.mem_of_eq_of_mem (s := L) (τ.commutes ⟨a, o⟩) (e.le (subset_adjoin _ _ o))) (e.ge m)
  have k : ∀ (τ : F ≃ₐ[N] F), ∀ a ∈ ModelChart L x, τ a ∈ ModelChart L x := fun τ a o => ⟨l τ a o.1, c4_int (τ : F →+* F) (by
    rintro _ (rfl | ⟨c, l, rfl⟩)
    exacts [.inl (τ.commutes ⟨_, xN⟩), .inr ⟨b τ c, (isom_bar (b τ) c).trans_le l, hb τ c⟩]) o.2⟩
  have u : ∀ (τ : F ≃ₐ[N] F), ∀ a ∈ ModelChart L x, v (τ a) ≤ v a := fun τ a o => (eq_or_ne a 0).elim (fun z => by simp [z]) fun z => by
    obtain ⟨c, q⟩ := exists_abv_eq_norm_const H.sm o.1 z
    have := H.abs_le_one_of_isIntegral_polynomialRing (k τ _ (H.sat a o c⁻¹ (by rw [Algebra.smul_def, map_mul, H.hc, norm_inv, ← q, inv_mul_cancel₀ (v.pos z).ne']))).2
    rwa [Algebra.smul_def, map_mul, map_mul, ← hb, H.hc, isom_bar, norm_inv, ← q, inv_mul_le_one₀ (v.pos z)] at this
  have w : ∀ a ∈ ModelChart L x, v (τ a) = v a := fun a o => (u τ a o).antisymm (by simpa using u τ.symm _ (k τ a o))
  have r : ∀ a ∈ L, v a ≤ 1 → v (τ a) = v a := fun a m o => by
    obtain ⟨q, d, s⟩ := H.den m o
    simpa [w q (mem_dsB_of_mem_integralPolynomialRing H.sm.1.1 (mem_integralPolynomialRing_of_isNormOneDenominator d)), H.vD d] using w _ s
  exact ⟨l τ a m, (le_total (v a) 1).elim (r a m) fun o => by simpa using r _ (inv_mem m) (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ o)⟩
theorem abv_map_sub_self_lt_one_of_fixes_tame_roots (p2 : p ≠ 2) (nu : IsUnramifiedSubfield p v N) : (∀ g : Qb p ≃ₐ[maxUnramified p] Qb p, ∃ τ : F ≃ₐ[N] F, ∀ c, τ (algebraMap _ F c) = algebraMap _ F (g c)) ∧
    ∀ τ : F ≃ₐ[N] F, (∀ c : Qb p, PadicElementCondition c → τ (algebraMap _ F c) = algebraMap _ F c) → ∀ a ∈ L, v a ≤ 1 → v (τ a - a) < 1 := by
  have m1 := abv_eq_prime_zpow_of_mem_adjoin H.hv H.hc nu fun τ a m => (algEquiv_mem_and_abv_eq H e n0 xN τ a (e.le m)).2
  generalize hM : adjoin N (algebraMap _ F '' {c : Qb p | PadicElementCondition c}) = M at m1
  have : IsGalois M.toSubfield F := inferInstanceAs (IsGalois M F)
  have m0 : ∀ c : maxUnramified p, algebraMap (Qb p) F c ∈ M.toSubfield := fun c => (adjoin_le_iff (T := (M.toSubfield.comap (algebraMap (Qb p) F)).toIntermediateField fun c => M.algebraMap_mem ⟨_, n0 c⟩)).2
    (by rintro c ⟨n, -, b, o⟩; exact hM.le (subset_adjoin _ _ ⟨c, Te_of_pow_eq_one b o, rfl⟩)) c.2
  refine ⟨fun g => (exists_algEquiv_extending_constants_aut H.hc (c4_k0 p2) m0 m1 g).elim fun τ o => ⟨.ofRingEquiv (f := τ.toRingEquiv) fun a => τ.commutes ⟨a, M.algebraMap_mem a⟩, o⟩, fun τ h a m l => ?_⟩
  have : M ≤ (RingHom.eqLocusField (τ : F →+* F) (.id _)).toIntermediateField τ.commutes := hM.ge.trans (adjoin_le_iff.2 (by rintro _ ⟨c, t, rfl⟩; exact h c t))
  exact abv_map_sub_self_lt_one_of_mem_adjoin_range H.hv H.hc (c4_k0 p2) m0 m1 (.ofRingEquiv (f := τ.toRingEquiv) fun a => this a.2) (fun z => (algEquiv_mem_and_abv_eq H e n0 xN τ _ (L.algebraMap_mem z)).2)
    ((Subfield.closure_le (t := (adjoin M.toSubfield _).toSubfield)).2 (Set.union_subset (subset_adjoin _ _) fun a o => (adjoin M.toSubfield _).algebraMap_mem ⟨a, M.algebraMap_mem ⟨a, o⟩⟩) (e.ge m)) l
end ProPGrothendieck.CurveTowers.V
