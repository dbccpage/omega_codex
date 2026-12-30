import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Ordinary.OrdinaryLine
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.OrdinaryTwist
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.PatchedFamilies.Ord
open Filter CategoryTheory ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {W0 : BasicWeightData D} {n cc i : ℕ} {χ : Arith D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql J.p}
  {φ : RamanujanSelberg.G D.K D.N → ℂ} {w : RamanujanSelberg.Pl D.K} {ϖ : w.adicCompletion D.K}

namespace Line
open ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f42 ArtinGaloisProofs.OrdinaryPartLine
open ArtinGalois.CyclicBaseChangeInputs (IsChi secondBlockDet)

theorem main {x : LocalCorrespondence.LF} {N b p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (hN : N = 2 * b + 1) (b0 : 0 < b) {σ σ' : LocalCorrespondence.Irr x N} (gen : σ'.Generic)
    (τ : x.G N →* x.G N) (hτ : ∀ g, τ (τ g) = g) (e : σ'.V ≃ₗ[ℂ] σ.V) (he : ∀ g v, e (σ'.π g v) = σ.π (τ g) (e v))
    {a ε r} (L : LocalCorrespondence.IsLocalLanglandsData a ε r) {ϖ : x.Kˣ} {χ} (hχ : ∀ᶠ c in atTop, IsChi c ϖ χ) {Φ} (hΦ : (a x Φ : x.K) = ϖ)
    {f κ R : ℝ} (hq : val ι x.q = f) (f0 : 0 < f) (κ2 : 2 ≤ κ) {s : Fin N → ℝ} (hs : ∀ k, s k = -(f * (κ * (b - k.1))))
    (hR : R = (p : ℝ) ^ (-(f * ((1 - κ) * b))))
    (ord : ∃ U : Fin N → LocalCorrespondence.WD x 1, LocalCorrespondence.WD.IsSum U 0 (r x N σ') ∧ ∀ k : Fin N, (k.1 < N - 1 → (U k).Unr) ∧ (k.1 = N - 1 →
      (∀ g, LocalCorrespondence.LF.deg g = 0 → (U k).ρ g 0 0 = χ (a x g)) ∧ (U k).N = 0 ∧ val ι ((U k).ρ Φ 0 0) = f * (κ * b)))
    (int : ∀ c, 1 ≤ c → IsChi c ϖ χ → (∀ ω, σ'.IsCentralCharacter ω → val ι (ω ϖ : ℂ) = ∑ k with k.1 < N, s k) ∧
      ∀ i v z, 0 < i → i < N → v ≠ 0 → v ∈ InvertiblePartEigenspace σ' (N - 1) c ϖ χ → z ≠ 0 → GEv (hkJ σ' (N - 1) χ (ArtinGalois.CyclicBaseChangeInputs.lp i ϖ)) z v →
        val ι x.q * (i * (N - i) / 2 : ℝ) + ∑ k with k.1 < i, s k ≤ val ι z) :
    ∃ α, Almost (r x N σ') Φ α ∧ α.card + 1 = N ∧ 0 ∉ α ∧ ∀ c, 1 ≤ c → IsChi c ϖ χ →
      ∀ U : Subgroup (x.G N), (∀ g, τ g ∈ U ↔ g ∈ ParahoricCongruenceSubgroup (N - 1) c ϖ ∧ χ (secondBlockDet (N - 1) g) = 1) →
      ∀ (t : ℕ → x.G N) (T : ℕ → Module.End ℂ (ArtinGalois.CohomologicalHeckeSystems.Fix σ U)), (∀ i, t i = τ (ArtinGalois.CyclicBaseChangeInputs.lp i ϖ)) → (∀ i, ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator σ U (t i) (T i)) →
      ∀ y ∈ ⨆ z : {z // ‖ι.symm z‖ = R}, (T (N - 1)).maxGenEigenspace z.1, (∀ g ∈ ParahoricCongruenceSubgroup (N - 1) c ϖ, σ.π (τ g) y.1 = χ (secondBlockDet (N - 1) g) • y.1) →
      ∀ i, 0 < i → i < N → T i y = ((x.q : ℂ) ^ (i * (N - i) / 2) * α.esymm i) • y := by
  subst hN hR
  have S : PartialSum₂ s (2 * b) = -(f * (κ * b)) := by
    simp only [PartialSum₂, hs]
    refine (sum_k (N := 2 * b + 1) (by omega) fun j => -(f * (κ * (b - j)))).trans ?_
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_lin]; push_cast; ring
  have S' : PartialSum₂ s (2 * b + 1) - PartialSum₂ s (2 * b) = f * (κ * b) := by
    simp only [PartialSum₂, Finset.sum_filter, Fin.is_lt, if_true]
    simp [Fin.sum_univ_castSucc, hs (.last _)]; ring
  obtain ⟨A, B, G⟩ := shape_good (σ := σ') (ι := ι) (r := r) L.1 hχ.exists.choose_spec hΦ (t := f * (κ * b)) ord
  refine ⟨Finset.univ.val.map fun k => A k ϖ, ?_, by simp, by simp, fun c hc hχ U hU t T ht hT y hy neb i i0 lt => ?_⟩
  · obtain ⟨P, ⟨U, sum, j, ch, -⟩, nil, -⟩ := G
    obtain ⟨_, ⟨X, rfl⟩, d, -⟩ := sum_mat sum
    refine ⟨nil, X, _, Finset.univ.map (Function.Embedding.inl.trans j.toEmbedding), d,
      Finset.forall_mem_map.2 fun k _ u h => (ch k u).trans (P.1 k _ (v_of_deg L.1 h)), ?_, ?_⟩
    · simp only [j.surjective.forall]; simp; omega
    · rw [Finset.map_val, Multiset.map_map, ← hΦ]; exact Multiset.map_congr rfl fun k _ => (ch k Φ).symm
  obtain ⟨hI, hS, hF⟩ := Partner.invertiblePartIsoJacquet₂ x _ (2 * b) c σ' gen (by omega) hc ϖ χ hχ
  have C : ArtinGaloisProofs.f42.Ctx σ' c ϖ χ ι s := ⟨hχ, hc, by omega, hI, hS, hF, hq ▸ f0, fun k k' h => by rw [hs, hs, hq, ← h]; push_cast; nlinarith,
    (int c hc hχ).1, (int c hc hχ).2⟩
  have p1 : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have le := Nat.le_of_lt_succ lt
  rw [← chP_odd ⟨b, rfl⟩ le]
  refine transport τ hτ e he hχ hc U hU T (fun i => ht i ▸ hT i) ?_ (fun z z0 => ?_) hy neb le fun v => hkJ_apply_of_mem_SelV Partner.l4 Partner.principalSeriesEigenspaceNeZero₂ L gen C (S' ▸ G) i0 le
  · rw [map_zero, norm_zero]; positivity
  · rw [eq_comm, ← Real.logb_eq_iff_rpow_eq (by linarith) p1.ne' (by simpa), hq, S, ArtinGalois.ParahoricJacquetModule.val]
    push_cast; constructor <;> intro <;> linarith

end Line

open Classical ArtinGaloisProofs.OrdinaryPartLine in
theorem local_value (ok : D.SatisfiesStandingConditions) (fin : IsOfFinOrder χ.μ) (hm : ∀ τ, χ.m τ = 0) (hφ : ArtinGalois.Fam.IsForm n χ φ) (hw : D.LiesAbovePlaceSet₂ D.P w) (hp)
    (hϖ : IsUnif ϖ) {σ} (hσ : ArtinGalois.Aut.Loc w φ σ) : ∃ a, Roots φ w a ∧ ∀ f : AbstractLevelHeckeAlgebra D c n →+* Ql J.p, EvF n χ φ f → ∀ᶠ cc in atTop,
    ∀ U : Subgroup (GL (Fin D.N) (w.adicCompletion D.K)), ↑U = UpLoc f cc w →
    ∀ (t : ℕ → GL (Fin D.N) (w.adicCompletion D.K)) (T : ℕ → Module.End ℂ (ArtinGalois.CohomologicalHeckeSystems.Fix σ U)),
    (∀ i, (t i).1 = .diagonal fun j => if j.1 < i then (if Str D w then ϖ else ϖ⁻¹) else 1) → (∀ i, ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator σ U (t i) (T i)) →
    ∀ y ∈ ⨆ z : {z // ‖J.iC.symm z‖ = ‖lowestWeightEigenvalue (basic D) ⟨w, hp⟩ ϖ‖}, (T (D.N - 1)).maxGenEigenspace z.1,
    (∀ g u, InLocalLevelSubgroup D n cc w g → IsLocAt D w g.1 u → σ.π g y.1 = inverseNebentypusValue f u • y.1) →
    ∀ i, 0 < i → i < D.N → T i y = ((Ideal.absNorm w.asIdeal : ℂ) ^ (i * (D.N - i) / 2) * a.esymm i) • y := by
  have llc := Z.Form.FC.llc
  obtain ⟨a, ε, r, L⟩ := llc.2.2.1
  have h : ∃ v : D.P, PlaceLiesAbove w v.1 := let ⟨v, m, o⟩ := hw; ⟨⟨v, m⟩, o⟩
  obtain ⟨u, rfl⟩ : ∃ u : (LocalCorrespondence.lf w).Kˣ, u.1 = ϖ := ⟨.mk0 _ (p_split hp hϖ).1, rfl⟩
  obtain ⟨k, -, lev⟩ := exists_c0 χ fin hm
  obtain ⟨η, hη, ψ⟩ := Line.exists_chi (ϖ := u) hϖ (Psi χ h) (Psi_one χ h) (Psi_mul χ h) (lev w hw h)
  obtain ⟨Φ, hΦ⟩ := (L.1 _).1 u
  have d := Line.deg_unif (Φ := Φ) L.1 (by rw [hΦ]; exact hϖ)
  obtain ⟨σ', same, tw, e, he⟩ := th_eq σ
  have dual s := Line.Partner.gk_dual_holds _ _ _ _ (tw s)
  have gen := Line.Partner.genIn _ _ _ _ _ hφ.1 hσ
  have gen : σ'.Generic := (Classical.em (Str D w)).elim (fun s => same s ▸ gen) fun s => Line.Partner.genTw _ _ _ _ (tw s) gen
  have str : Str D w ↔ D.AbP w := by rw [Str, if_pos hp]
  have wt : ArtinGalois.Fam.HasWt (basic D) φ := by simpa only [ArtinGalois.Fam.HasWt, parOf, lamOf_a χ hm] using hφ.2.2.1
  obtain ⟨α, al, card, ne, key⟩ := Line.main (N := D.N) J.iC J.hp (by have := J.hp; have := J.h7; omega) gen (localThetaTwist D w) (localThetaTwist_involutive w) e he L hη
    (congrArg Units.val hΦ) (κ := J.κ) (val_q llc hp) (mod_cast residue_degree_above_p_pos w) (mod_cast J.hκ) (s_eq llc hp) (norm_lowestWeightEigenvalue llc hp hϖ)
    (parameter_ordinary_of_ordinary χ h llc fin hm hp σ σ' hσ (same ∘ str.2) (dual ∘ mt str.1) L hϖ Φ (congrArg Units.val hΦ) η ψ fun v => hφ.2.2.2.2.2.1 v w)
    fun c => Line.Partner.twistedLocalIntegrality₂ J D φ hφ.1 hσ.1 wt w hw σ hσ σ' same tw c u η
  refine ⟨α, ⟨card, ne, fun π is v e ram => ⟨fun s => Line.euler L hσ is e ram (same s ▸ al) d,
    fun s => Line.euler L hσ is e ram (al.dual (L.2.2.dual _ _ _ _ (dual s))) d⟩⟩, fun f hf => ?_⟩
  filter_upwards [hη, eventually_ge_atTop 1] with cc hη hc U hU t T ht hT y hy neb
  refine key cc hc hη U (fun g => (Set.ext_iff.1 hU _).trans (level_iff hm hf.1 h hw hc hη ψ g)) t T
    (fun i => Units.ext ((ht i).trans (Line.tau_lp u).symm)) hT y hy fun g hg => ?_
  have m : localThetaTwist D w g ∈ BlockCongruenceSubgroup D w (D.N - 1) cc := (mem_parahoric_iff_localThetaTwist hη.1 hc _).2 (by rwa [localThetaTwist_involutive])
  refine (neb _ _ ((levelSubgroup_iff hw _).2 m) ((ArtinGaloisProofs.NebentypusLocalLevels.isLocAt_iff w _ _).2 rfl)).trans ?_
  rw [complexNebentypus_eq_char_lowerBlockDet hm hf.1 h hw hc hη ψ m, localThetaTwist_involutive]

end ArtinSoluble.L.PatchedFamilies.Ord
