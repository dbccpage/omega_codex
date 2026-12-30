import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.ExtensionSections.Topology
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.PowerAutomorphism.FreeSystemExtension

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.ExtensionSections
open AbsoluteGrothendieck.SecondMomentDistributions Topology Filter
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem tend_pow {R : Type} [CommRing R] [TopologicalSpace R] [Algebra ℤ_[p] R]
    [ContinuousSMul ℤ_[p] R] (a : R) :
    Tendsto (fun k : ℕ => ((p ^ k : ℕ) : R) * a) atTop (𝓝 0) := by
  have hn : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have h1 : Tendsto (fun k : ℕ => (p : ℤ_[p]) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn
  have h2 : Continuous fun x : ℤ_[p] => x • a := continuous_id.smul continuous_const
  have h3 := (h2.tendsto 0).comp h1
  rw [zero_smul] at h3
  refine h3.congr fun k => ?_
  simp only [Function.comp_apply]
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

variable {V R : Type} [Group V] [CommRing R] [TopologicalSpace V] [TopologicalSpace R] (D : twistedCocycleData V R)

theorem k_pow_mem [Algebra ℤ_[p] R] [ContinuousSMul ℤ_[p] R] (N : Set (twistedExtension D))
    (hN : IsOpen N) (h1 : (1 : twistedExtension D) ∈ N) (a : R) (ha : a ∈ D.A) :
    ∃ k : ℕ, twistedExtensionInclusion D a ha ^ (p ^ k) ∈ N := by
  have ht : Tendsto (fun k : ℕ => twistedExtensionInclusion D a ha ^ (p ^ k)) atTop (𝓝 1) := by
    apply tendsto_subtype_rng.2
    have e : (fun k : ℕ => ((twistedExtensionInclusion D a ha ^ (p ^ k)).1 : V × R)) =
        fun k => (1, ((p ^ k : ℕ) : R) * a) := by
      funext k; exact twistedExtensionInclusion_pow_val D a ha _
    rw [e]
    exact tendsto_const_nhds.prodMk_nhds (tend_pow p a)
  exact (ht.eventually (hN.mem_nhds h1)).exists

theorem twistedExtension_proP [IsTopologicalGroup V] [IsTopologicalRing R] [Algebra ℤ_[p] R]
    [ContinuousSMul ℤ_[p] R] [CompactSpace (twistedExtension D)] (hV : ProP p V) : ProP p (twistedExtension D) := by
  intro N hNo hNn
  have hfin : Finite (twistedExtension D ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNo
  have hpg : IsPGroup p (twistedExtension D ⧸ N) := by
    intro g
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
    set M : Subgroup V := N.map (twistedExtensionProj D) with hM
    have hsurj : Function.Surjective (twistedExtensionProj D) := fun v => ⟨twistedExtensionZeroSection D v, rfl⟩
    have hMn : M.Normal := hNn.map _ hsurj
    have hMo : IsOpen (M : Set V) := by
      apply M.isOpen_of_mem_nhds (g := 1)
      have : twistedExtensionZeroSection D ⁻¹' (N : Set (twistedExtension D)) ∈ 𝓝 (1 : V) :=
        (cont_j0 D).continuousAt.preimage_mem_nhds
          (hNo.mem_nhds (show twistedExtensionZeroSection D 1 ∈ (N : Set (twistedExtension D)) from N.one_mem))
      exact Filter.mem_of_superset this fun v hv => ⟨twistedExtensionZeroSection D v, hv, rfl⟩
    obtain ⟨_, hMp⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism.proP_quotient_finite_and_isPGroup p hV M hMo
    obtain ⟨a, ha⟩ := hMp (QuotientGroup.mk (twistedExtensionProj D x) : V ⧸ M)
    have hxa : twistedExtensionProj D x ^ p ^ a ∈ M := by
      rw [← QuotientGroup.mk_pow] at ha
      exact (QuotientGroup.eq_one_iff _).1 ha
    obtain ⟨n, hn, hnx⟩ := Subgroup.mem_map.1 hxa
    set y := x ^ p ^ a * n⁻¹ with hy
    have hy1 : y.1.1 = 1 := by
      have : twistedExtensionProj D y = 1 := by rw [hy, map_mul, map_inv, map_pow, hnx, mul_inv_cancel]
      exact this
    have hyk : y = twistedExtensionInclusion D y.1.2 y.2 := Subtype.ext (Prod.ext hy1 rfl)
    obtain ⟨b, hb⟩ := k_pow_mem p D N hNo N.one_mem y.1.2 y.2
    rw [← hyk] at hb
    refine ⟨a + b, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, pow_add, pow_mul]
    have e : x ^ p ^ a = y * n := by rw [hy, inv_mul_cancel_right]
    rw [e]
    have hq : ((y * n : twistedExtension D) : twistedExtension D ⧸ N) = (y : twistedExtension D ⧸ N) := by
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).2 hn, mul_one]
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hq, ← QuotientGroup.mk_pow,
      QuotientGroup.eq_one_iff]
    exact hb
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hpg
  exact ⟨n, hn⟩

end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.ExtensionSections
