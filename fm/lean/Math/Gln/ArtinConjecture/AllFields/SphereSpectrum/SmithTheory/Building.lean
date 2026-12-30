import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.TubularNeighbourhoodDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.OrdinarySystems
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.LatticePoset.AcyclicResolutions
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.LatticePoset.LatticeIntervals
namespace ArtinAllFields.SphereSpectrum.SmithTheory
open Ch ArtinAllFields.Cx

namespace LatticePosetChains
open scoped Pointwise
variable {p N n : ℕ} [Fact p.Prime] {K G : Type} [Field K] [NumberField K] [Group G] [MulSemiringAction G K] (X : Side p K) (T : Set (Pl K))

variable (N n K G) in
noncomputable def latticeBuildingTube : BuildingTube N K G where
  P := LatticeInterval n (std K N n)
  act := LatticeInterval.act (abs_gl K N n)
  gal := LatticeInterval.act (abs_gal K N n)
  comm τ γ x := by
    have e (v : Fin N → K) : τ • γ • v = generalLinearEmbeddingMap (ArtinAllFields.Cx.gal K τ) γ • τ • v := funext ((ArtinAllFields.Cx.gal K τ).map_mulVec γ.val v)
    have f (A : AddSubgroup (Fin N → K)) : τ • γ • A = generalLinearEmbeddingMap (ArtinAllFields.Cx.gal K τ) γ • τ • A :=
      (A.map_map ..).trans ((congrArg (A.map ·) (AddMonoidHom.ext (by exact e))).trans (A.map_map ..).symm)
    exact LatticeInterval.ext (f x.lo) (f x.hi)
  triv τ h := by
    have e (v : Fin N → K) : τ • v = v := funext fun _ => h _
    have f (A : AddSubgroup (Fin N → K)) : τ • A = A := by ext; simp [AddSubgroup.mem_smul_pointwise_iff_exists, e]
    exact RelIso.ext fun x => LatticeInterval.ext (f x.lo) (f x.hi)

theorem isEquiv_aug (B : BuildingTube N K G) (x₀ : B.P) (acy : IsAcyclicSubcomplex₂ (SharesPointIn (G := GeneralLinearOver K N) (P := B.P) .univ)) {R Q : Type} [CommRing R] (U)
    (π : Submodule R (GA K N → Q → R)) : IsEquiv R 0 (B.aug X (coef T U π)) := by
  have w : (X.sys (coef T U π) .univ).Valid := BorelIwasawa.valid_sys X
  generalize coef T U π = 𝒮 at w
  have sub (s a) : a ∈ (B.core X 𝒮).sub s ↔ a = 0 ∨ SharesPointIn .univ s ∧ a ∈ 𝒮 := by
    rcases eq_or_ne a 0 with rfl | ne
    · exact iff_of_true (zero_mem _) (.inl rfl)
    obtain ⟨g, q, c⟩ : ∃ g q, a g q ≠ 0 := by simpa [funext_iff] using ne
    rw [B.mem_sub, or_iff_right ne]
    exact ⟨fun h => ⟨(h.2 g q c).imp fun _ => And.symm, h.1⟩, fun h => ⟨h.2, fun _ _ _ => h.1.imp fun _ => And.symm⟩⟩
  have anti (t s : List B.V) (u : t ⊆ s) : SharesPointIn .univ s → SharesPointIn .univ t := fun ⟨x, a, q⟩ => ⟨x, a, fun v k => q v (u k)⟩
  have act (γ) (s : List B.V) : SharesPointIn .univ s → SharesPointIn .univ (s.map (B.actVx γ)) := fun ⟨x, _, q⟩ =>
    ⟨B.act γ x, trivial, List.forall_mem_map.2 fun v k => ⟨x, q v k, rfl⟩⟩
  have v : (B.core X 𝒮).Valid :=
    ⟨fun _ => by ext1 <;> simp [BuildingTube.actVx], fun _ _ _ => by ext1 <;> simp [BuildingTube.actVx, mul_assoc, Set.image_image],
      fun _ _ e => mul_eq_right.1 (congrArg Vx.g e), w.lin, w.ρ_one, w.ρ_mul,
      fun t s _ u a m => (sub ..).2 (((sub ..).1 m).imp_right (.imp_left (anti t s u))), fun _ _ _ _ => le_rfl,
      fun γ s a m => (sub ..).2 (((sub ..).1 m).imp (by rintro rfl; rfl) (.imp (act γ s) (w.sub_act γ [] a))), by rintro _ _ _ rfl; rfl⟩
  exact Res.isEquiv (ok' := fun _ => True) ⟨v, rfl, sub, fun _ _ => id, ⟨x₀, trivial, nofun⟩, anti, act, acy⟩
    ⟨w, rfl, by simp +contextual, fun s a m => funext fun g => m g fun _ _ => .inr (.inr trivial), trivial, by simp, by simp, fun n z m cl =>
      open ArtinSoluble.L.Op in ⟨FiniteDomination.cone default z, FiniteDomination.ex_mem m fun _ _ l => FiniteDomination.delta_mem_span trivial (by simpa), FiniteDomination.bd_cone cl⟩⟩
    _ (fun γ i => Vx.ext rfl (Set.image_empty _).symm) (by simp)

open ArtinSoluble.Z.K in
theorem bounded (n0 : n ≠ 0) (h : ∀ v ∈ T, v.valuation K n < 1) (x : LatticeInterval n (std K N n)) :
    ∃ C, IsCompact C ∧ ∀ γ, LatticeInterval.act (abs_gl K N n) γ x = x → ArtinAllFields.Cx.part T (X.emb γ) ∈ C := by
  obtain ⟨k, hk⟩ := LatticeInterval.stab (abs_gl K N n) x
  have inv {γ} (e : LatticeInterval.act (abs_gl K N n) γ x = x) : LatticeInterval.act (abs_gl K N n) γ⁻¹ x = x := by
    rw [map_inv]; exact (OrderIso.symm_apply_eq _).2 e.symm
  let c : Kˣ := .mk0 (n ^ k : ℕ) (by simp [n0])
  have le {γ} (e : LatticeInterval.act (abs_gl K N n) γ x = x) (i j) : c * γ.val i j ∈ ring K n := by
    have : n ^ k • γ.val.mulVec (Pi.single j 1) i ∈ ring K n :=
      hk γ e (Pi.single j 1) (fun i _ => by by_cases q : i = j <;> simp [q]) i trivial
    simpa [c] using this
  have mem {γ} (e : LatticeInterval.act (abs_gl K N n) γ x = x) :
      (ArtinAllFields.Cx.part T (X.emb γ)).val ∈ (((princ c)⁻¹.val * ·) '' (Ad.integralFiniteAdeles₈ K : Set (Af K))).matrix := fun i j => by
    refine ⟨_, fun v => ?_, (princ c).inv_mul_cancel_left _⟩
    obtain ⟨y, q, l⟩ : ∃ y : K, (ArtinAllFields.Cx.part T (X.emb γ)).val.map (Ad.ev v) i j = algebraMap K _ y ∧ v.valuation K (c * y) ≤ 1 := by
      rw [Lc.map_part, Lc.map_emb]
      split_ifs with t
      · exact ⟨_, rfl, mem_ring.1 (le (inv e) j i) _ (h v t)⟩
      · exact ⟨_, rfl, mem_ring.1 (le e i j) _ (h v t)⟩
      · rw [Matrix.one_apply]; split_ifs
        exacts [⟨1, (map_one _).symm, by rw [mul_one]; exact Lc.valuation_nat_le v _⟩, ⟨0, (map_zero _).symm, by simp⟩]
    rw [← Ad.v_alg, map_mul, ← q] at l
    exact l
  exact ⟨_, Lc.isCompact_units (Ad.isCompact_integral_finiteAdeles.image (continuous_const_mul (princ c)⁻¹.val)).matrix, fun γ e =>
    ⟨mem e, by simpa only [map_inv] using mem (inv e)⟩⟩

theorem exists_nat (T : Finset (Pl K)) : ∃ n : ℕ, n ≠ 0 ∧ ArithmeticFunction.cardFactors n = T.card ∧ ∀ v ∈ T, v ∈ wild n K := by
  induction T using Finset.cons_induction with
  | empty => exact ⟨1, by simp⟩
  | cons v T _ ih =>
    obtain ⟨n, a, b, c⟩ := ih
    have := v.isMaximal
    obtain ⟨q, -, -, m, hq, -⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
    refine ⟨n * q, mul_ne_zero a hq.ne_zero, by simp [ArithmeticFunction.cardFactors_mul a hq.ne_zero, b, hq], ?_⟩
    simp only [Finset.forall_mem_cons, wild, Nat.cast_mul]
    exact ⟨Ideal.mul_mem_left _ _ m, fun w k => Ideal.mul_mem_right _ _ (c w k)⟩
end LatticePosetChains

theorem exists_buildingTube_isGood (N s D : ℕ) : ∃ r, ∀ (p : ℕ) [Fact p.Prime] (K G : Type) [Field K] [NumberField K] [Group G] [MulSemiringAction G K] (X : Side p K)
    (T : Set (Pl K)), IsLev p T → T.ncard ≤ s → deg K ≤ D → ∃ B : BuildingTube N K G, B.IsGood X T r := by
  refine ⟨N * (2 * D) * s + 1, fun p _ K G _ _ _ _ X T lev hs hD => ?_⟩
  obtain ⟨T, rfl⟩ := lev.finite.exists_finset_coe
  obtain ⟨n, n0, c, h⟩ := LatticePosetChains.exists_nat T
  have mono := LatticePosetChains.LatticeInterval.rank_mono (Λ := LatticePosetChains.std K N n) n0
  have := mono.wellFoundedLT
  have le (x : LatticePosetChains.LatticeInterval n (LatticePosetChains.std K N n)) : x.rank ≤ N * (2 * D) * s := by
    refine (x.rank_le n0).trans (Nat.mul_le_mul ?_ (by simpa [c] using hs))
    have := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    have := (NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K).ge.trans hD
    simpa [Module.finrank_pi_fintype] using Nat.mul_le_mul_left N (show Module.finrank ℚ K ≤ 2 * D by omega)
  exact ⟨LatticePosetChains.latticeBuildingTube N n K G, ⟨fun x => ⟨_, Nat.lt_succ_of_le (le x)⟩, fun _ _ l => mono l, fun γ x => Fin.ext (LatticePosetChains.LatticeInterval.rank_act _ γ x)⟩,
    LatticePosetChains.bounded X _ n0 fun v m => Lc.mem_wild.1 (h v m), fun R Q _ π _ =>
      LatticePosetChains.isEquiv_aug X _ (LatticePosetChains.latticeBuildingTube N n K G) (default : LatticePosetChains.LatticeInterval ..) (LatticePosetChains.acyclic_of_zigzag_contraction (P := LatticePosetChains.LatticeInterval n (LatticePosetChains.std K N n)) LatticePosetChains.LatticeInterval.contract) _ π⟩

end ArtinAllFields.SphereSpectrum.SmithTheory
