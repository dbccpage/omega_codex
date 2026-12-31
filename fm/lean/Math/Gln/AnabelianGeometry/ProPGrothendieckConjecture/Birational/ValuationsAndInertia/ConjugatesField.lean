import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.SubnormalStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.KummerTheory.RootOfFixedElement

noncomputable section
namespace ProPGrothendieck.Birational₂
open Subgroup IntermediateField
section
variable {l : ℕ} {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
theorem pow_prime_pow_fixes_root {c : Ω ≃ₐ[F] Ω} (cy : FixesPowerRootsOfUnity l c) {n : ℕ} {b : Ω} (h : c (b ^ l ^ n) = b ^ l ^ n) : (c ^ l ^ n) b = b := by
  obtain rfl | b0 := eq_or_ne b 0
  · exact map_zero _
  obtain ⟨ζ, y, z⟩ := exists_rootOfUnity_iterate_eq_pow_mul (g := c.toRingEquiv) cy (k := 1) b0 h
  have := z (l ^ n)
  rw [y, one_mul, one_mul] at this
  rw [AlgEquiv.coe_pow]
  exact this
variable (l F Ω) in
def primePowerRootsFixingSubgroup : Subgroup (Ω ≃ₐ[F] Ω) := fixingSubgroup _ {z : Ω | ∃ n, z ^ l ^ n = 1}
theorem k2_K {c : Ω ≃ₐ[F] Ω} : c ∈ primePowerRootsFixingSubgroup l F Ω ↔ FixesPowerRootsOfUnity l c := (_root_.mem_fixingSubgroup_iff _).trans ⟨fun h n z e => h z ⟨n, e⟩, fun h z ⟨n, e⟩ => h n z e⟩
theorem k2_n : (primePowerRootsFixingSubgroup l F Ω).Normal := ⟨fun c h s => k2_K.2 fun n z e => by
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, k2_K.1 h n _ (by rw [← map_pow, e, map_one])]
  exact s.apply_symm_apply z⟩
variable [IsGalois F Ω]
theorem k2_c : IsClosed (primePowerRootsFixingSubgroup l F Ω : Set (Ω ≃ₐ[F] Ω)) := by
  convert isClosed_biInter (s := {z : Ω | ∃ n, z ^ l ^ n = 1}) fun z _ => isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := F) z) using 1
  exact Set.ext fun c => (_root_.mem_fixingSubgroup_iff _).trans (by rw [Set.mem_iInter₂]; rfl)
theorem k2_M (b : Ω) : ∃ M : IntermediateField F Ω, FiniteDimensional F M ∧ IsGalois F M ∧ ∀ c, c ∈ M.fixingSubgroup ↔ ∀ γ : Ω ≃ₐ[F] Ω, c (γ b) = γ b := by
  have o := stabilizer_isOpen_of_isIntegral (K := F) b
  have := quotient_finite_of_isOpen _ o
  have := finiteIndex_of_finite_quotient (H := MulAction.stabilizer (Ω ≃ₐ[F] Ω) b)
  have c := normalCore_isClosed _ (isClosed_of_isOpen _ o)
  have e := InfiniteGalois.fixingSubgroup_fixedField ⟨_, c⟩
  obtain ⟨u, v⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois (fixedField (MulAction.stabilizer (Ω ≃ₐ[F] Ω) b).normalCore)).1
    (e.symm ▸ ⟨isOpen_of_isClosed_of_finiteIndex _ c, normalCore_normal _⟩)
  refine ⟨_, u, v, fun s => e.symm ▸ ⟨fun h γ => γ.symm_apply_eq.1 (h γ⁻¹), fun h γ => (congrArg γ (h γ⁻¹)).trans (γ.apply_symm_apply b)⟩⟩
theorem pow_prime_pow_fixes_conjugate_root {M : IntermediateField F Ω} [IsGalois F M] {c : Ω ≃ₐ[F] Ω} (cy : FixesPowerRootsOfUnity l c) (m : c ∈ M.fixingSubgroup) {n : ℕ} {b : Ω} {x : M} (e : b ^ l ^ n = x) (γ : Ω ≃ₐ[F] Ω) :
    (c ^ l ^ n) (γ b) = γ b := pow_prime_pow_fixes_root cy (by
  rw [← map_pow, e]
  exact γ.symm_apply_eq.1 (((InfiniteGalois.normal_iff_isGalois M).2 ‹_›).1 c m γ⁻¹ x))
end
theorem k2_of (kf : KummerCharacterExists₂) (k0 : K0) (kv : SubnormalKummerSpanBound) : K2 := by
  intro l _ F Ω _ _ _ _ _ ba n B sn ne
  obtain ⟨f, hf⟩ := kf l F Ω
  have cB : IsClosed (B : Set (Ω ≃ₐ[F] Ω)) := by
    cases n with
    | zero => exact sn ▸ isClosed_univ
    | succ n => exact sn.1
  have key : ∀ s ∈ B, ∀ b, s b ≠ b → ∃ (M : IntermediateField F Ω) (_ : FiniteDimensional F M) (_ : IsGalois F M), (∀ c, c ∈ M.fixingSubgroup ↔ ∀ γ : Ω ≃ₐ[F] Ω, c (γ b) = γ b) ∧
      ∃ g ∈ B, g ∈ M.fixingSubgroup ∧ FixesPowerRootsOfUnity l g ∧ ∀ w, w = s * g * s⁻¹ * g⁻¹ → w ∈ M.fixingSubgroup ∧ FixesPowerRootsOfUnity l w ∧ ∃ x : M, f w x ≠ 0 ∧ ∃ n b, b ^ l ^ n = x.1 ∧ w b ≠ b := fun s m b o => by
    obtain ⟨M, _, _, h⟩ := k2_M (F := F) b
    obtain ⟨a, a0, t⟩ := k0 l F Ω f hf M ba
    obtain ⟨g, g1, g2, g3, σ, d⟩ := (kv l F Ω f hf M a n B a0 t sn s m fun u => o ((h s).1 u 1)).2
    refine ⟨M, ‹_›, ‹_›, h, g, g1, g2, g3, fun w e => ?_⟩
    have u1 := ((InfiniteGalois.normal_iff_isGalois M).2 ‹_›).1 g g2 s
    have u2 := k2_n.1 g (k2_K.2 g3) s
    have w1 : w ∈ M.fixingSubgroup := e ▸ mul_mem u1 (inv_mem g2)
    have w2 : FixesPowerRootsOfUnity l w := k2_K.1 (e ▸ mul_mem u2 (inv_mem (k2_K.2 g3)))
    have z : f w (σ a) ≠ 0 := fun z => by
      obtain ⟨κ, -, k⟩ := hf.co (σ a)
      have := (k w (w1 _)).2 g (g2 _)
      rw [(k w (w1 _)).1 w2, z, (k g (g2 _)).1 g3, show w.toRingEquiv = s.toRingEquiv * g.toRingEquiv * s.toRingEquiv⁻¹ * g.toRingEquiv⁻¹ from e ▸ rfl, e, inv_mul_cancel_right,
        (k _ (u1 _)).1 (k2_K.1 u2)] at this
      exact d (by simpa using this)
    refine ⟨w1, w2, σ a, z, by_contra fun u => z ((hf.ker w _ w2).2 ⟨1, one_pos, fun n b y => by_contra fun v => u ⟨n, b, y, v⟩⟩)⟩
  obtain ⟨⟨r, r1⟩, r2⟩ := ne_bot_iff_exists_ne_one.1 ne
  obtain ⟨b₀, hb⟩ := DFunLike.ne_iff.1 (mt Subtype.ext r2)
  obtain ⟨M₀, _, _, -, q, q1, -, -, q2⟩ := key r r1 b₀ hb
  obtain ⟨s, hs⟩ : ∃ s, s = r * q * r⁻¹ * q⁻¹ := ⟨_, rfl⟩
  have sB : s ∈ B := hs ▸ mul_mem (mul_mem (mul_mem r1 q1) (inv_mem r1)) (inv_mem q1)
  obtain ⟨s1, s2, x, s3, m, b, s4, s5⟩ := q2 s hs
  refine ⟨.of_injective (fun i : ℕ => (⟨s ^ i, pow_mem sB i⟩ : B)) fun i j e => ?_, ?_⟩
  · have := congrArg (fun c : B => f c.1 x) e
    simp only [hf.pow s _ _ s2] at this
    exact Nat.cast_injective (mul_right_cancel₀ s3 this)
  obtain ⟨M, _, _, h, g, g1, g2, g3, k⟩ := key s sB b s5
  obtain ⟨-, -, y, -, j, d, d1, d2⟩ := k _ rfl
  obtain ⟨N, _, _, hN⟩ := k2_M (F := F) d
  have := (InfiniteGalois.normal_iff_isGalois M).2 ‹_›
  let A := (zpowers (s : (Ω ≃ₐ[F] Ω) ⧸ M.fixingSubgroup)).comap (QuotientGroup.mk' _)
  have le : M.fixingSubgroup ≤ A := fun c u => ⟨0, ((QuotientGroup.eq_one_iff c).2 u).symm⟩
  refine ⟨B ⊓ (primePowerRootsFixingSubgroup l F Ω ⊓ A), ⟨⟨N.fixingSubgroup, N.fixingSubgroup_isOpen⟩, (InfiniteGalois.normal_iff_isGalois N).2 ‹_›⟩, inf_le_left,
    cB.inter (k2_c.inter (isClosed_of_isOpen _ (isOpen_mono le M.fixingSubgroup_isOpen))), fun c ⟨_, c1, i, c2⟩ => ⟨m + j, (hN _).2 fun γ => ?_⟩,
    s, ⟨sB, k2_K.2 s2, mem_zpowers _⟩, g, ⟨g1, k2_K.2 g3, le g2⟩, fun u => d2 ((hN _).1 u 1)⟩
  rw [pow_add, pow_mul]
  refine pow_prime_pow_fixes_conjugate_root (k2_K.1 (pow_mem c1 _)) ((QuotientGroup.eq_one_iff _).1 ?_) d1 γ
  rw [QuotientGroup.mk_pow, show (c : _ ⧸ M.fixingSubgroup) = _ from c2.symm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← QuotientGroup.mk_pow,
    (QuotientGroup.eq_one_iff _).2 ((h _).2 (pow_prime_pow_fixes_conjugate_root s2 s1 s4)), one_zpow]
end ProPGrothendieck.Birational₂
