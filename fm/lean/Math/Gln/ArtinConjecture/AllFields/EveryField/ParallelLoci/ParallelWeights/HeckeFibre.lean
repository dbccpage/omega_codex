import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.ParallelWeights.OrdinaryCocycleJets
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.ParallelWeights.CompleteRings
noncomputable section
namespace ArtinAllFields.EF.ParallelLoci.ParallelWeights
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP LocalAtP.Lo
open scoped Classical Matrix
variable {p n b : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {O Λ κ T : Type} [CommRing O] [PComplete p O] [CommRing Λ] [IsCNL Λ] [Field κ] [CharZero κ]
  [IsAlgClosed κ] [Algebra Λ κ] [Algebra O κ] {S : D.K.Lev} {P : Pl D Empty n κ} [CommRing T] [IsCNL T] [Algebra T Λ] [Algebra T κ] [IsScalarTower T Λ κ]
  [FaithfulSMul T κ] (G : Generic A O Λ S b P) {d : Dat D.K n T} (hd : d.map (algebraMap T κ) = P.dat) {I : Ideal T}

theorem eps_tors {v : WildPrime D.K} {g : Dec v.1} (h : g.1 ∈ Tors v.1) : D.K.ε g.1 = 1 := by
  obtain ⟨c, a, -, -, k, -⟩ := D.K.exists_cyc
  obtain ⟨m, cc, -⟩ := (wildLev D.K).mem_homs_padic.1 (a _)
  exact (k _).1 (Pres.hom_tors ⟨.mk' (fun g : Dec v.1 => .ofAdd (c g.1)) fun _ _ => m _ _, cc.comp continuous_subtype_val⟩ h)

namespace Generic
include G
variable (T) in
def pows (v : TamePrime D.K) : Submodule T (Mat n κ) := .span T (.range fun i : Fin (n + 1) => (G.ρ (frob v.1) - 1) ^ i.1)

theorem exists_conj (γ : D.F.toSubgroup) : ∃ (Θ : Module.End κ (Mat n κ)) (s : ℤ), s * s = 1 ∧ ∀ g h : D.K.G, h.1 * γ = γ * g.1 → Θ (G.ρ (g ^ s)) = G.ρ h := by
  have k (g h : D.K.G) (e : h.1 * γ = γ * g.1) : G.u.ad (P.r γ) (G.u.μ (LocalAtP.star D 0 P.t P.l γ (P.r g))) = G.ρ h := by
    have := G.sol.mul _ γ.2 _ (D.K_le_F g.2)
    rw [← e, G.sol.mul _ (D.K_le_F h.2) _ γ.2, star_of_mem (D.K.le h.2)] at this
    simp only [Pl.mul] at this
    rw [Unit'.ad_eq, ← Unit'.μ_mul, ← this, Unit'.μ_mul]
    exact Matrix.mul_nonsing_inv_cancel_right _ _ (G.u.det (G.ur _))
  by_cases m : γ.1 ∈ D.E.E
  · exact ⟨G.u.ad (P.r γ), 1, rfl, fun g h e => by rw [← k g h e, star_of_mem m, zpow_one]; rfl⟩
  refine ⟨G.u.ad (P.r γ) * G.u.τ, -1, rfl, fun g h e => ?_⟩
  rw [← k g h e, isAssociativeExponents_zero.star_eq (z := (P.r ↑g⁻¹)ᵀ) m (by rw [← isAssociativeExponents_zero.transpose, ← G.r_mul_eq_dmul]; simp [G.sol.junk 1]), ← Unit'.τ_μ, zpow_neg_one]; rfl

include hd
theorem ρ_tau (v : TamePrime D.K) : G.ρ (tau v.1) - 1 = ∑ i, d.η v i • (G.ρ (frob v.1) - 1) ^ i.1 := by
  refine sub_eq_of_eq_add' ((congrArg (toMat P.t) (G.sol.chart v)).trans ((toMat_chart ..).trans ?_))
  simp only [← fun i => show algebraMap T κ (d.η v i) = P.η v i from congrArg (·.η v i) hd, algebraMap_smul]; rfl

open Polynomial in
theorem pows_eq (v) : G.pows T v = (aeval (R := T) (G.ρ (frob v.1) - 1)).range.toSubmodule := by
  have k (i) : algebraMap T κ (d.a v i) = (G.ρ (frob v.1) - 1).charpoly.coeff i := (congrArg (·.a v i) hd).trans (by simp only [Sol.dat, Sol.mat, G.sol.x]; rfl)
  unfold pows
  generalize G.ρ (frob v.1) - 1 = M at k
  have dg : M.charpoly.natDegree = n + 1 := by simp
  obtain ⟨q, e, deg, mo⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap T κ) (by
    rw [M.charpoly_monic.as_sum, dg, Finset.sum_range]
    exact add_mem (X_pow_mem_lifts ..) (sum_mem fun i _ => k i ▸ base_mul_mem_lifts _ (X_pow_mem_lifts ..))) M.charpoly_monic
  refine (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => by exact ⟨X ^ i.1, by simp⟩)).antisymm ?_
  rintro _ ⟨f, rfl⟩
  change aeval M f ∈ _
  rw [← aeval_modByMonic_eq_self_of_root (q := q) (by rw [← aeval_map_algebraMap κ, e, M.aeval_self_charpoly]),
    aeval_eq_sum_range' (natDegree_modByMonic_lt f mo (by rintro rfl; simp at deg)), deg, dg, Finset.sum_range]
  exact (Submodule.mem_span_range_iff_exists_fun T).2 ⟨_, rfl⟩

theorem exists_group {v : TamePrime D.K} (a : v.1.place ∈ A.set) (h : ∀ i, d.η v i ∈ I) :
    ∃ H : Subgroup (𝔾 p), IsClosed (H : Set (𝔾 p)) ∧ v.1.place.I ⊓ D.K.G ≤ H ∧ ∀ g : D.K.G, g.1 ∈ H ↔ G.ρ g - 1 ∈ I • G.pows T v := by
  have mul {x y} (a : x ∈ I • G.pows T v) (c : y ∈ G.pows T v) : x * y ∈ I • G.pows T v :=
    IsCont.map_mem_smul (LinearMap.mulRight T y) (by rw [G.pows_eq hd] at c ⊢; exact fun _ m => Subalgebra.mul_mem _ m c) a
  let M : Submonoid D.K.G := ⟨⟨{g | G.ρ g - 1 ∈ I • G.pows T v}, fun {x y} (a : _ ∈ I • G.pows T v) (c : _ ∈ I • G.pows T v) => by
    rw [Set.mem_setOf, show G.ρ (x * y) - 1 = (G.ρ x - 1) * (G.ρ y - 1) + ((G.ρ x - 1) + (G.ρ y - 1)) by rw [map_mul]; noncomm_ring]
    exact add_mem (mul a (Submodule.smul_le_right c)) (add_mem a c)⟩, by simp⟩
  have c : IsClosed (M : Set D.K.G) := closed_mem ((G.cont_μ.comp continuous_toF).sub (.const 1)) (I • G.pows T v)
    ((Submodule.fg_span (Set.finite_range _)).of_le Submodule.smul_le_right)
  let H : Subgroup D.K.G := ⟨M, fun {g} m => zpow_neg_one g ▸ c.mem_of_mapClusterPt (mapClusterPt_self_zpow_atTop_pow g (-1)) (.of_forall (M.pow_mem m))⟩
  replace c : IsClosed (H.map D.K.G.subtype : Set (𝔾 p)) := D.K.K.isClosed.isClosedMap_subtype_val _ c
  refine ⟨_, c, (isTau_tau v.2).1.I_le (K := D.K.K) (A.moving _ a) c ⟨tau v.1, ?_, rfl⟩, fun g => Subgroup.mem_map_iff_mem (K := H) (Subgroup.subtype_injective _)⟩
  change _ ∈ I • G.pows T v
  rw [G.ρ_tau hd]; exact sum_mem fun i _ => Submodule.smul_mem_smul (h i) (Submodule.subset_span ⟨i, rfl⟩)

theorem chart_mem {m} {w : Fin m → TamePrime D.K} (hw : Reps S w) (h : ∀ j i, d.η (w j) i ∈ I) (v i) : d.η v i ∈ I := by
  by_cases s : v.1 ∈ S.primes
  swap; · rw [(FaithfulSMul.algebraMap_eq_zero_iff T κ).1 ((congrArg (·.η v i) hd).trans (congrFun (G.sol.η_zero v s) i))]; exact zero_mem I
  obtain ⟨j, γ, hγ, e : γ • (w j).1.place = v.1.place⟩ := (Sum.exists.1 (hw.surj _ (S.mem_primes.1 s))).resolve_left
    fun ⟨u, γ, _, e⟩ => v.2 (by rw [Wild, ← e]; exact Place.smul_mem_pPlaces.2 u.1.2)
  have a : (w j).1.place ∈ A.set := (G.lev.mem _ (hw.mem (.inr j))).resolve_left (w j).2
  have a' := (G.lev.mem _ (S.mem_primes.1 s)).resolve_left v.2
  obtain ⟨H, -, le, hH⟩ := G.exists_group hd a (h j)
  obtain ⟨H', c, le', hH'⟩ := G.exists_group (I := ⊤) hd a' fun _ => trivial
  simp only [Submodule.top_smul, G.pows_eq hd, Subalgebra.mem_toSubmodule] at hH'
  replace le' := (isFrob_frob v.1).D_le (K := D.K.K) c le' ((hH' _).2 ⟨.X, by simp⟩)
  obtain ⟨Θ, s, sq, k⟩ := G.exists_conj ⟨γ, hγ⟩
  generalize w j = u at *
  have map : G.pows T u ≤ (G.pows T v).comap (Θ.restrictScalars T) := by
    rw [G.pows_eq hd u, ← Algebra.adjoin_singleton_eq_range_aeval]
    refine (Subalgebra.toSubmodule.monotone (Algebra.adjoin_singleton_le (S := Algebra.adjoin T ((Dec u.1).toSubmonoid.map G.ρ : Set (Mat n κ)))
      (sub_mem (by exact Algebra.subset_adjoin ⟨_, frob_mem u.1, rfl⟩) (one_mem _)))).trans ?_
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq, Submodule.span_le]
    rintro _ ⟨g, m, rfl⟩
    have x : γ * ↑(g ^ s) * γ⁻¹ ∈ v.1.place.D := show _ • v.1.place = _ by
      rw [← e, mul_smul, inv_smul_smul, mul_smul]; exact congrArg (γ • ·) (show (g ^ s).1 • u.1.place = _ from (Dec u.1).zpow_mem m s)
    have y := D.Γ_le_K (A.split _ a' x)
    have := (hH' ⟨_, y⟩).1 (le' ⟨x, y⟩)
    rw [← k (g ^ s) ⟨_, y⟩ (by simp), ← zpow_mul, sq, zpow_one] at this
    have := add_mem this (one_mem _)
    rwa [sub_add_cancel, ← Subalgebra.mem_toSubmodule, ← G.pows_eq hd] at this
  have x : γ⁻¹ * tau v.1 * γ ∈ u.1.place.I := Place.mem_I_smul.1 (by rw [e]; exact (isTau_tau v.2).1.1.1)
  have y := D.Γ_le_K (A.split _ a (Place.I_le_D _ x))
  have := IsCont.map_mem_smul (Θ.restrictScalars T) (P := G.pows T v) map ((hH (⟨_, y⟩ ^ s)).1 (H.zpow_mem (le ⟨x, y⟩) s))
  rw [LinearMap.restrictScalars_apply, map_sub, k _ (tau v.1) (by simp [mul_assoc]), show Θ 1 = 1 by simpa using k 1 1, G.ρ_tau hd] at this
  obtain ⟨η, m, e⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum ..).1 this
  rw [Finsupp.sum_fintype _ _ (by simp)] at e
  exact Fintype.linearIndependent_iffₛ.1 ((pow_indep (M := G.ρ (frob v.1)) (G.sep _ a')).restrict_scalars' T) _ _ e i ▸ m i

theorem weight_mem [Algebra O T] [IsScalarTower O T κ] {k : WildPrime D.K → ℕ → ℤ} (pk : ∀ v i, k v i = (if up v.1 then 1 else -1) * k (base D v) i)
    (bk : ∀ v i h, (RankInduction₂.blk D b).wt v i = some h → k v i = h) (i : Fin (n + 1))
    (h : ∀ (v : BaseWildPrime D) a, (RankInduction₂.blk D b).wt v i = none → d.δ v (inertiaGenerator v.1 a) i - epow O (inertiaGenerator v.1 a).1 (k v i) ∈ I)
    (v : WildPrime D.K) (g : Dec v.1) (m : g.1.1 ∈ v.1.place.I) : d.δ v g i - epow O g.1 (k v i) ∈ I := by
  obtain ⟨-, pa, fl⟩ := of_isPlLoc G.sol.toIsPlainLocalData G.cond
  have inj := FaithfulSMul.algebraMap_injective T κ
  have e (v g) : algebraMap T κ (d.δ v g i) = (P.c v g).y i i := (congrArg (·.δ v g i) hd).trans (congrArg (·.δ v g i) fl.symm)
  suffices H : ∀ v, base D v = v → ∀ g : Dec v.1, g.1.1 ∈ v.1.place.I → d.δ v g i - epow O g.1 (k v i) ∈ I by
    have pa := congrArg (· v g i i) pa
    by_cases u : up v.1
    · simp only [Lo.par, if_pos u, ys, ← e, inj.eq_iff] at pa
      simpa only [pa, epow, pull_ε, pk v, if_pos u, one_mul] using H _ (base_base v) _ (pull_I m)
    · simp only [Lo.par, if_neg u, ys, Matrix.transpose_apply, ← e, inj.eq_iff] at pa
      have := H _ (base_base v) _ (pull_I (g := g⁻¹) (inv_mem m))
      rwa [pa, epow, pull_ε, Subgroup.coe_inv, map_inv, inv_zpow', show -k (base D v) i = k v i by rw [pk v, if_neg u, neg_one_mul]] at this
  intro v bv g m
  rcases w : (RankInduction₂.blk D b).wt v i with _ | j
  swap
  · rw [bk v i j w, show d.δ v g i = epow O g.1 j from inj ((e v g).trans (((G.atv v).wt g i j w m).trans (IsScalarTower.algebraMap_apply O T κ _)))]; simp
  let χ : Dec v.1 →* T := ⟨⟨(d.δ v · i), inj (by simp [e, (G.atv v).one])⟩, fun a c => inj (by simp only [map_mul, e, (G.atv v).diag])⟩
  let ε : Dec v.1 →* T := ⟨⟨fun g => epow O g.1 (k v i), by simp [epow]⟩, fun _ _ => by simp [epow, mul_zpow]⟩
  obtain ⟨H, hH⟩ : ∃ H : Subgroup (Dec v.1), ∀ g, g ∈ H ↔ χ g - ε g ∈ I :=
    ⟨((Ideal.Quotient.mk I).toMonoidHom.comp χ).eqLocus ((Ideal.Quotient.mk I).toMonoidHom.comp ε), fun _ => Ideal.Quotient.eq⟩
  refine (hH g).1 ((inertiaGenerator_spec₂ v).2 H ?_ (fun g t => ?_) (fun a => (hH _).2 (h ⟨v, bv⟩ a w)) g m)
  · have c := (IsCont.padic G.pm ((algebraMap T Λ).comp ((algebraMap O T).comp (padicIntHom p O))) (f := fun g : Dec v.1 => (eps p g.1.1 ^ k v i).val)
      (Units.continuous_val.comp (by fun_prop))).map (Algebra.linearMap Λ κ)
    have c : IsCont Λ fun g => algebraMap T κ (χ g - ε g) := (((G.atv v).cont i i).sub c).congr fun g => by
      rw [map_sub, IsScalarTower.algebraMap_apply T Λ κ (ε g), ← e]; rfl
    convert closed_mem c (Submodule.map (Algebra.linearMap T κ) I) ((IsNoetherian.noetherian I).map _) using 1
    exact Set.ext fun g => (hH g).trans inj.mem_set_image.symm
  · rw [hH, show χ g = 1 from inj ((e v g).trans (by rw [(G.atv v).tors g i t, map_one]))]
    simp [ε, epow, eps_tors t]

end Generic
end ArtinAllFields.EF.ParallelLoci.ParallelWeights
