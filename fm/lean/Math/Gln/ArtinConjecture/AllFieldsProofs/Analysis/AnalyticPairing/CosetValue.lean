import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.HolderOverconvergence
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.CosetValueTranslation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (F : Model 𝔈 K)
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E} (s : Bool)

set_option maxHeartbeats 800000 in
theorem shift_value (hS : S.IsUniv) (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, ∀ r, StdOver F S s 𝔉 j r →
    ∀ᶠ y in S.far 𝔈 ℂ_[p], ∀ u : ℤ → ℂ_[p]ˣ, StdValue F S s 𝔉 j y u → CosValue F S s 𝔉 j y u := by
  filter_upwards [𝔉.eventually_subgroup] with j hj r std
  obtain ⟨Us, hUs, op, -, le, -⟩ := hj
  have op' : IsOpen ((fun k : GL (Fin N) K × GL (Fin N) K => (k.1, k.2⁻¹)) ⁻¹' 𝔉.U j) :=
    op.preimage (continuous_fst.prodMk continuous_snd.inv)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (show (fun k : GL (Fin N) K × GL (Fin N) K => (k.1, k.2⁻¹)) ⁻¹' 𝔉.U j ∈ 𝓝 ((1, 1) : _ × _) from
    op'.mem_nhds ((hUs 1).1 (one_mem _)))
  obtain ⟨h, hlA, hlB⟩ := (((ArtinAllFields.EF.An.basis_lev).eventually_subset hA).and ((ArtinAllFields.EF.An.basis_lev).eventually_subset hB)).exists
  have sub : ∀ u ∈ lev K N h, ∀ v ∈ lev K N h, ((u, v) : _ × _) ∈ Us := fun u hu v hv => (hUs _).2 (hAB ⟨hlA hu, hlB hv⟩)
  have st : ∀ k, ∀ u ∈ lev K N h, ∀ v ∈ lev K N h, (k.1 * u, k.2 * v) ∈ 𝔉.U j ↔ k ∈ 𝔉.U j := by
    have st' : ∀ k ∈ 𝔉.U j, ∀ u ∈ lev K N h, ∀ v ∈ lev K N h, (k.1 * u, k.2 * v) ∈ 𝔉.U j := fun k hk u hu v hv => by
      have hk' : ((k.1, k.2⁻¹) : _ × _) ∈ Us := (hUs _).2 (by simpa using hk)
      have := (hUs _).1 (mul_mem (sub _ (ArtinAllFields.EF.An.Circ.conj_lev (show k.1 ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N from (le hk).1) hu) _ (inv_mem hv)) hk')
      simpa using this
    exact fun k u hu v hv => ⟨fun hk => by simpa using st' _ hk _ (inv_mem hu) _ (inv_mem hv), fun hk => st' k hk u hu v hv⟩
  filter_upwards [S.ev_lifts, S.of_near (E.eventually_conv (ShVal.isPoint (K := K)) r), S.of_near (tendsto_val_of_isWeakAdicLimit (E := E) (C := ℂ_[p]) (ShVal.isPoint (K := K)) r),
    S.of_far (P := fun x => IsAlg x.χ) (Vec.eventually_far.2 fun _ => ⟨0, fun _ _ h => h.isAlg⟩)] with y lifts cv lim alg
  intro u val g hg a ha b hb m D big Ω hΩ α β
  have hbg : b * g ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N := Subgroup.mul_mem _ hb hg
  let Ω₀ : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K := fun k => Ω (a * k.1, g⁻¹ * k.2 * (b * g))
  have e₀ : algebraMap (NormalClosureIntegers K) ℂ_[p] ∘ Ω₀ = (𝔉.U j).indicator fun k => monom m D (a * (k.1 * k.2) * (b * g)) := funext fun k => by
    have e := congrFun hΩ (a * k.1, g⁻¹ * k.2 * (b * g))
    have i : (a * k.1, g⁻¹ * k.2 * (b * g)) ∈ coset F 𝔉 j g a b ↔ k ∈ 𝔉.U j := by
      simp [coset, show g * (g⁻¹ * k.2 * (b * g)) * g⁻¹ * b⁻¹ = k.2 by group]
    simp only [Function.comp_apply] at e ⊢
    rw [show algebraMap (NormalClosureIntegers K) ℂ_[p] (Ω₀ k) = _ from e]
    by_cases n : k ∈ 𝔉.U j
    · rw [Set.indicator_of_mem n, Set.indicator_of_mem (i.2 n)]
      congr 1; group
    · rw [Set.indicator_of_notMem n, Set.indicator_of_notMem (mt i.1 n)]
  have inj : Function.Injective (algebraMap (NormalClosureIntegers K) ℂ_[p]) := (injective_iff_map_eq_zero _).2 fun x hx => by
    exact Subtype.ext (norm_eq_zero.1 ((norm_algebraMap' ℂ_[p] x.1).symm.trans ((congrArg norm hx).trans norm_zero)))
  have H : ShVal.Lip h Ω₀ := ⟨fun k n => inj (((congrFun e₀ k).trans (Set.indicator_of_notMem (fun n' => n (le n')) _)).trans (map_zero _).symm),
    fun e k u hu v hv => by
      have hle : (lev K N (h + e) : Set (GL (Fin N) K)) ⊆ lev K N h := ArtinAllFields.EF.An.basis_lev.antitone (Nat.le_add_right h e)
      have i := st k u (hle hu) v (hle hv)
      have q : ∀ k, algebraMap (NormalClosureIntegers K) ℂ_[p] (Ω₀ k) = _ := congrFun e₀
      rw [ArtinAllFields.EF.An.Overconvergence.dvd_iff, map_sub, q, q]
      by_cases n : k ∈ 𝔉.U j
      · rw [Set.indicator_of_mem n, Set.indicator_of_mem (i.2 n)]
        have hw := mul_mem (ArtinAllFields.EF.An.Circ.conj_lev (inv_mem hbg) (ArtinAllFields.EF.An.Circ.conj_lev (inv_mem (show k.2 ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N from (le n).2)) hu))
          (ArtinAllFields.EF.An.Circ.conj_lev (inv_mem hbg) hv)
        refine le_of_eq_of_le ?_ ((ArtinAllFields.EF.An.Overconvergence.monom_cong (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha (Subgroup.mul_mem _ (le n).1 (le n).2)) hbg)
          (ArtinAllFields.EF.An.basis_lev.antitone (Nat.le_add_left e h) hw) m D).2)
        with_reducible congr 3
        all_goals group
      · rw [Set.indicator_of_notMem n, Set.indicator_of_notMem (mt i.1 n), sub_zero, norm_zero]
        positivity⟩
  have P : (fun k => algebraMap (NormalClosureIntegers K) ℂ_[p] (Ω₀ k)) ∈ ShVal.prods s y.1.χ :=
    Set.mem_of_eq_of_mem e₀ (ShVal.monom_prods (F := F) le st alg big m a (b * g))
  have key := ShVal.value_eq (F := F) (s := s) cv lim lifts H P (fun α β => std a ha (b * g) hbg m D Ω₀ e₀ α β)
    (fun α β => val a ha (b * g) hbg m D big Ω₀ e₀ α β) (inv_mem ha) (one_mem _) (show g ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N from hg)
    (mul_mem (inv_mem hg) (inv_mem hb)) α β
  rw [show (fun k : GL (Fin N) K × GL (Fin N) K => Ω₀ (a⁻¹ * k.1 * 1, g * k.2 * (g⁻¹ * b⁻¹))) = Ω from
    funext fun k => congrArg Ω (Prod.ext (by group) (by group))] at key
  simp only [show ∀ k : GL (Fin N) K × GL (Fin N) K, Ω₀ (a⁻¹ * k.1 * 1, g * k.2 * (g⁻¹ * b⁻¹)) = Ω k from
    fun k => congrArg Ω (Prod.ext (by group) (by group))] at key
  exact key

end ArtinAllFieldsProofs.AnalyticPairing
