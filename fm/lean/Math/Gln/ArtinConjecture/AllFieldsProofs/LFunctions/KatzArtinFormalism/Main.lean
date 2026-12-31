import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.TwistProductStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.KatzArtinFormalismAssembly

open ArtinAllFieldsProofs.Z

theorem mem_witt {p : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2) {u : ℂ_[p]} (hu : u ^ 4 = 1) :
    u ∈ ArtinSoluble.Z.K.Witt p := by
  unfold ArtinSoluble.Z.K.Witt
  refine Subring.le_topologicalClosure _ (Subring.subset_closure ⟨4, ?_, hu⟩)
  intro h
  have h2 : p ∣ 2 ^ 2 := by simpa using h
  exact hodd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 (hp.out.dvd_of_dvd_pow h2))

theorem exists_level {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {χ : G →* ℂ_[p]ˣ}
    (hχ : Cont χ) (n : ℕ) :
    ∃ U : OpenSubgroup G, ∀ g ∈ U, ‖(χ g : ℂ_[p]) - 1‖ ≤ (p : ℝ)⁻¹ ^ n := by
  have hr : (0 : ℝ) < (p : ℝ)⁻¹ ^ n :=
    pow_pos (inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)) n
  have hW : IsClopen ((fun g => (χ g : ℂ_[p])) ⁻¹' Metric.closedBall (1 : ℂ_[p]) ((p : ℝ)⁻¹ ^ n)) :=
    (IsUltrametricDist.isClopen_closedBall (1 : ℂ_[p]) hr.ne').preimage hχ
  obtain ⟨U, hU⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hW
    (by simp)
  refine ⟨U, fun g hg => ?_⟩
  have h := hU hg
  simpa [dist_eq_norm] using h

theorem val_algebraMap (hval : U.HeadVal) {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {χ : G →* ℂ_[p]ˣ} (hχ : Cont χ) (a : ArtinSoluble.Z.K.Witt p) (ha : ‖(a : ℂ_[p])‖ ≤ 1) :
    val (algebraMap (ArtinSoluble.Z.K.Witt p) (ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) a) χ = (a : ℂ_[p]) := by
  set v := val (algebraMap (ArtinSoluble.Z.K.Witt p) (ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) a) χ with hv
  have hV : HasVal (algebraMap (ArtinSoluble.Z.K.Witt p) (ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) a) χ v :=
    (hval p G G χ hχ).1 _
  have key : ∀ n : ℕ, ‖v - (a : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n := by
    intro n
    obtain ⟨U, hU⟩ := exists_level hχ n
    have h := hV n U hU
    rw [ArtinSoluble.Iwasawa.proj_algebraMap, MonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp)] at h
    have hout : ((1 : G) : G ⧸ U.toSubgroup).out ∈ U := by
      have h1 : ((((1 : G) : G ⧸ U.toSubgroup).out : G) : G ⧸ U.toSubgroup) = 1 :=
        QuotientGroup.out_eq' _
      exact (QuotientGroup.eq_one_iff _).1 h1
    have hc := hU _ hout
    set c : ℂ_[p] := (χ (((1 : G) : G ⧸ U.toSubgroup).out) : ℂ_[p])
    have e : v - (a : ℂ_[p]) = -((a : ℂ_[p]) * c - v) + (a : ℂ_[p]) * (c - 1) := by ring
    rw [e]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le (by rwa [norm_neg]) ?_)
    rw [norm_mul]
    calc ‖(a : ℂ_[p])‖ * ‖c - 1‖ ≤ 1 * (p : ℝ)⁻¹ ^ n :=
          mul_le_mul ha hc (norm_nonneg _) zero_le_one
      _ = (p : ℝ)⁻¹ ^ n := one_mul _
  have ht : Tendsto (fun n : ℕ => (p : ℝ)⁻¹ ^ n) atTop (𝓝 0) := by
    refine tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ?_)
    exact_mod_cast (Fact.out : p.Prime).one_lt
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' ht key))

theorem cont_of_trivial {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H : Subgroup G} (hH : IsOpen (H : Set G)) {α : G →* ℂ_[p]ˣ}
    (hα : ∀ g ∈ H, α g = 1) : Cont α := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun x => ?_)
  refine ⟨(fun g => x⁻¹ * g) ⁻¹' (H : Set G), hH.preimage (continuous_const.mul continuous_id),
    by simp, fun g hg => ?_⟩
  have h := hα _ hg
  rw [map_mul, map_inv, inv_mul_eq_one] at h
  rw [← h]

theorem isOpen_range (hR : B.InputRec) (hprof : U.HeadProfinite)
    (K : Type) [Field K] [NumberField K] (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra K K₁]
    (hab : IsAbelianGalois K K₁) (hK : IsTotallyComplex K) (S : Set (FinitePlaceType K)) (hS : S.Finite)
    (hu : Unram K K₁ S) (N : Gal K₁ (above K K₁ S) →ₜ* Gal K S) (hN : IsNorm K K₁ S N) :
    IsOpen (N.toMonoidHom.range : Set (Gal K S)) := by
  obtain ⟨rec, _, hker, _⟩ := hR K K₁ hab hK S hS hu N hN
  obtain ⟨_, _, _⟩ := hprof K S
  obtain ⟨_, _, _⟩ := hprof K₁ (above K K₁ S)
  have hcl : IsClosed (N.toMonoidHom.range : Set (Gal K S)) :=
    (isCompact_range (map_continuous N)).isClosed
  have hker' : rec.ker = N.toMonoidHom.range := by
    ext g
    rw [MonoidHom.mem_ker, hker g, ← SetLike.mem_coe, Subgroup.topologicalClosure_coe,
      hcl.closure_eq, SetLike.mem_coe]
  have : Finite (Gal K S ⧸ rec.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective rec)
  have : rec.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : N.toMonoidHom.range.FiniteIndex := hker' ▸ ‹rec.ker.FiniteIndex›
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ hcl

end ArtinAllFieldsLemmas.KatzArtinFormalismAssembly

open ArtinAllFieldsLemmas.KatzArtinFormalismAssembly in
open ArtinAllFieldsProofs.Z in
theorem ArtinAllFieldsProofs.Z.B.headArtinJoinT_holds : ArtinAllFieldsProofs.Z.B.HeadArtinJoinT := by
  unfold ArtinAllFieldsProofs.Z.B.HeadArtinJoinT
  intro hR hT hprof hval hdet hcrit hL htw p _ ι E _ _ ιE hs K _ _ _ K₁ _ _ _ _ _ hab
  obtain ⟨u0, hu0, hLu⟩ := hL hR hT p ι E ιE hs K K₁ hab
  have hu : ι u0 ^ 4 = 1 := by rw [← map_pow, hu0, map_one]
  refine ⟨ι u0, hu, ?_⟩
  intro S hS hU Θ Θ₁ hΘ hΘ₁ N hN χ hχ
  obtain ⟨_, _, _⟩ := hprof K S
  obtain ⟨_, _, _⟩ := hprof K₁ (above K K₁ S)
  have hK : IsTotallyComplex K := by
    have := hs.imag
    exact isTotallyComplex_of_algebra E K
  have hH : IsOpen (N.toMonoidHom.range : Set (Gal K S)) :=
    isOpen_range hR hprof K K₁ hab hK S hS.finite hU N hN
  obtain ⟨Ψ, hΨ⟩ := htw p (Gal K S) N.toMonoidHom.range hH Θ
  have hiff : ∀ α : Gal K S →* ℂ_[p]ˣ,
      (∀ g ∈ N.toMonoidHom.range, α g = 1) ↔ ∀ g, α (N g) = 1 := fun α =>
    ⟨fun h g => h _ ⟨g, rfl⟩, by rintro h _ ⟨g, rfl⟩; exact h g⟩
  have hΨ' : ∀ χ : Gal K S →* ℂ_[p]ˣ, Cont χ → val Ψ χ =
      ∏ᶠ α : {α : Gal K S →* ℂ_[p]ˣ // ∀ g, α (N g) = 1}, val Θ (χ * α.1) := by
    intro χ hc
    rw [hΨ χ hc]
    exact (finprod_comp_equiv (f := fun α : {α : Gal K S →* ℂ_[p]ˣ // ∀ g, α (N g) = 1} =>
      val Θ (χ * α.1)) (Equiv.subtypeEquivRight hiff))
  let a : ArtinSoluble.Z.K.Witt p := ⟨ι u0, mem_witt hs.odd hu⟩
  have ha : ‖(a : ℂ_[p])‖ ≤ 1 := le_of_eq <| (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num : 4 ≠ 0)).1
    (by rw [← norm_pow, show (a : ℂ_[p]) = ι u0 from rfl, hu, norm_one])
  let Φ₂ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) (Gal K S) := algebraMap (ArtinSoluble.Z.K.Witt p) _ a * Ψ
  have hR2 : ∀ χ : Gal K S →* ℂ_[p]ˣ, Cont χ → val Φ₂ χ =
      ι u0 * ∏ᶠ α : {α : Gal K S →* ℂ_[p]ˣ // ∀ g, α (N g) = 1}, val Θ (χ * α.1) := by
    intro χ hc
    rw [(hval p (Gal K S) (Gal K S) χ hc).2.1, val_algebraMap hval hc a ha, hΨ' χ hc]
  have hpush : ∀ χ : Gal K S →* ℂ_[p]ˣ, Cont χ →
      val (ArtinSoluble.Iwasawa.push (ArtinSoluble.Z.K.Witt p) N Θ₁) χ = val Θ₁ (χ.comp N.toMonoidHom) :=
    fun χ hc => (hval p (Gal K S) (Gal K₁ (above K K₁ S)) χ hc).2.2.2.2.2.2 N Θ₁
  have heq : ArtinSoluble.Iwasawa.push (ArtinSoluble.Z.K.Witt p) N Θ₁ = Φ₂ := by
    refine hdet p ι E ιE hs K S hS _ _ fun χ k hc hk => ?_
    rw [hpush χ hc, hR2 χ hc]
    obtain ⟨hk₁, hper, hkα⟩ := hcrit p ι E ιE hs K K₁ S hS N hN χ k hc hk
    obtain ⟨hcard, hbr⟩ := hLu S hS hU N hN
    have : Finite {α : Gal K S →* ℂ_[p]ˣ // ∀ g, α (N g) = 1} :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact Module.finrank_pos.ne')
    let := Fintype.ofFinite {α : Gal K S →* ℂ_[p]ˣ // ∀ g, α (N g) = 1}
    have hcN : Cont (χ.comp N.toMonoidHom) :=
      Continuous.comp (g := fun g => (χ g : ℂ_[p])) hc (map_continuous N)
    obtain ⟨F₁, hF₁, hF₁b, hv₁⟩ := hΘ₁ _ _ hcN hk₁
    have hcα : ∀ α : {α : Gal K S →* ℂ_[p]ˣ // ∀ g, α (N g) = 1}, Cont (χ * α.1) := fun α =>
      Continuous.mul hc (cont_of_trivial hH ((hiff α.1).2 α.2))
    choose F hF hFb hv using fun α : {α : Gal K S →* ℂ_[p]ˣ // ∀ g, α (N g) = 1} =>
      hΘ _ k (hcα α) (hkα α.1 α.2)
    have hFG : F₁ = fun s => u0 * ∏ α, F α s := by
      refine ArtinAllFieldsLemmas.KatzMeasureUniqueness.eq_of_far hF₁ (by fun_prop) ?_
      filter_upwards [hF₁b, Filter.eventually_all.2 hFb, hbr χ k hc hk] with s h1 h2 h3
      rw [h1, h3, finprod_eq_prod_of_fintype]
      exact congrArg (u0 * ·) (Finset.prod_congr rfl fun α _ => (h2 α).symm)
    rw [hv₁, hper, hFG, finprod_eq_prod_of_fintype, Finset.prod_congr rfl fun α _ => hv α,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      hcard, map_mul, map_prod]
    ring
  rw [← hpush χ hχ, heq, hR2 χ hχ]
