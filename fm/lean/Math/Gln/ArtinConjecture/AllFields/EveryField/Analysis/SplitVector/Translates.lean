import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.CosetValueTranslation
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalDefs
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.An.SplitVector
open ArtinAllFieldsProofs.AnalyticPairing ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (HasAdicSumModPowers)
open scoped ArtinAllFields.EF.Op.Weak
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] {F : Model 𝔈 K}
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  {X Y : Pole p (F.Idx N) → Pole p (F.Idx N) → E.𝔸 (NormalClosureIntegers K)} {w : Emb p K → ℤ} {u : Vec.Pt K → ℂ_[p]} {f : GL (Fin N) K × GL (Fin N) K → ℂ_[p]}

variable (S) in
def translateFirstVariable (c : GL (Fin N) K) (X : Pole p (F.Idx N) → Pole p (F.Idx N) → E.𝔸 (NormalClosureIntegers K)) (α β : Pole p (F.Idx N)) : E.𝔸 (NormalClosureIntegers K) :=
  ↑(E.univ (NormalClosureIntegers K) (S.π (c⁻¹).det)) *
    Classical.epsilon fun y => HasAdicSumModPowers (fun α' => algebraMap (Z2 p) (NormalClosureIntegers K) (𝔈.mat (F.mulMat ↑c⁻¹ 1) α' α) • X α' β) y

variable (S) in
theorem exists_wSum_and_tra_eq {β} (n : Tendsto (X · β) cofinite (𝓝 0)) (c : GL (Fin N) K) (α) :
    ∃ y, HasAdicSumModPowers (fun α' => ShVal.cf F c⁻¹ 1 α' α • X α' β) y ∧ translateFirstVariable S c X α β = ↑(E.univ (NormalClosureIntegers K) (S.π (c⁻¹).det)) * y :=
  ⟨_, Classical.epsilon_spec (p := fun y => HasAdicSumModPowers (fun α' => ShVal.cf F c⁻¹ 1 α' α • X α' β) y)
    ⟨_, .of_tendsto (IsLinearTopology.tendsto_smul_zero (NormalClosureIntegers K) _ _ n)⟩, rfl⟩

theorem tra_sub_mul_tra_mem_ideal {β} (n : Tendsto (X · β) cofinite (𝓝 0)) (n' : Tendsto (Y · β) cofinite (𝓝 0)) {J : Ideal (E.𝔸 (NormalClosureIntegers K))} {z}
    (h : ∀ α, X α β - z * Y α β ∈ J) (c : GL (Fin N) K) (α) : translateFirstVariable S c X α β - z * translateFirstVariable S c Y α β ∈ J := by
  obtain ⟨x, hx, a⟩ := exists_wSum_and_tra_eq S n c α
  obtain ⟨y, hy, b⟩ := exists_wSum_and_tra_eq S n' c α
  rw [a, b, mul_left_comm, ← mul_sub]
  refine J.mul_mem_left _ ((hx.sub (hy.mul_left z)).mem fun i => ?_)
  rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm, ← mul_sub]
  exact J.mul_mem_left _ (h i)

variable (S w u X f) in
structure Has : Prop where
  rad : ∃ r, ∀ α β, (X α β).Over r r
  val : ∀ᶠ y in S.far 𝔈 ℂ_[p], y.1.η = 1 → (∀ σ, w σ ≤ integerWeights y.1.χ σ) → ∀ α β,
    E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (X α β) y.2 = u y.1 * ShVal.doublePairing F true f y.1 α β

theorem Has.isOver (H : Has S X w u f) (α β) : (X α β).IsOver := H.rad.elim fun _ h => (h α β).isOver

theorem Has.translate (H : Has S X w u f) (n : ∀ β, Tendsto (X · β) cofinite (𝓝 0))
    (P : ∀ χ, IsAlg χ → (∀ σ, w σ ≤ integerWeights χ σ) → f ∈ ShVal.prods true χ) {c : GL (Fin N) K} (hc : c ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N) :
    Has S (translateFirstVariable S c X) w u fun k => f (c⁻¹ * k.1, k.2) := by
  obtain ⟨r, o⟩ := H.rad
  refine ⟨⟨r, fun α β => ?_⟩, ?_⟩
  · obtain ⟨x, hx, a⟩ := exists_wSum_and_tra_eq S (n β) c α
    rw [a, Edge.coe_univ]
    exact (IsWeakAdicLimit.isOver (L := atTop) hx (.of_forall fun t => Bdry.Over.sum t fun i _ => Vec.CoefficientExtension₂.over_smul _ (o i β))).smul _
  filter_upwards [H.val, S.ev_lifts, S.of_near (E.eventually_conv (ShVal.isPoint (K := K)) r),
    S.of_near (tendsto_val_of_isWeakAdicLimit (E := E) (C := ℂ_[p]) (ShVal.isPoint (K := K)) r),
    S.of_far (P := fun x => IsAlg x.χ) (Vec.eventually_far.2 fun _ => ⟨0, fun _ _ h => h.isAlg⟩)] with y v lifts cv lim alg η big α β
  obtain ⟨x, hx, a⟩ := exists_wSum_and_tra_eq S (n β) c α
  obtain ⟨ox, vx⟩ := ShVal.val_sum cv lim hx.hasSum (o · β) (v η big · β) (ShVal.hasSum_doublePairing_left (P _ alg big) c⁻¹ 1 α β)
  rw [a, Edge.coe_univ, Edge.val, Bdry.Conv.val_mul cv (Bdry.over_algebraMap (c := r) (m := 0) _) ox, Bdry.Conv.val_algebraMap cv, ← Edge.val, ev_of, vx]
  simp only [lifts _ (ShVal.det_norm (inv_mem hc)), Algebra.algebraMap_self, RingHom.id_apply, mul_one]
  rw [mul_left_comm, mul_inv_cancel_left₀ (Units.ne_zero _)]

theorem eq_zero (hS : S.IsUniv) {x : E.𝔸 (NormalClosureIntegers K)} (hx : x.IsOver)
    (h : ∀ᶠ z in S.far 𝔈 ℂ_[p], z.1.η = 1 → (∀ σ, w σ ≤ integerWeights z.1.χ σ) → E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) x z.2 = 0) : x = 0 := by
  obtain ⟨δ, hδ⟩ := hS.exists_character_weights_eq w
  obtain ⟨z, l⟩ := hS.exists_tendsto 𝔈
  refine E.eq_zero (ShVal.isPoint (K := K)) z ((algebraMap (PadicAlgCl p) ℂ_[p]).injective.comp Subtype.val_injective) hx δ fun ξ k => ?_
  exact (tendsto_id.const_mul_atTop' two_pos).frequently ((eventually_inf_principal.1 ((l (δ * ξ)).eventually h)).mono
    fun n a => a (hδ ξ k _ _).1 rfl fun σ => by rw [(hδ ξ k _ _).2]).frequently

theorem Has.eq_sum (hS : S.IsUniv) {J : Type} {R : Finset J} {Y : J → Pole p (F.Idx N) → Pole p (F.Idx N) → E.𝔸 (NormalClosureIntegers K)}
    {g : J → GL (Fin N) K × GL (Fin N) K → ℂ_[p]} (H : Has S X w u f) (H' : ∀ r ∈ R, Has S (Y r) w u (g r))
    (P : ∀ r χ, IsAlg χ → (∀ σ, w σ ≤ integerWeights χ σ) → g r ∈ ShVal.prods true χ) (q : f = ∑ r ∈ R, g r) (α β) : X α β = ∑ r ∈ R, Y r α β := by
  have o := fun r h => (H' r h).isOver α β
  have os : (∑ r ∈ R, Y r α β).IsOver := (Bdry.dagger (E.I (NormalClosureIntegers K)) (E.T (NormalClosureIntegers K))).sum_mem o
  refine sub_eq_zero.1 (eq_zero (𝔈 := 𝔈) (w := w) hS ((H.isOver α β).sub os) ?_)
  filter_upwards [H.val, R.eventually_all.2 fun r h => (H' r h).val, S.of_near (E.val_sub (ShVal.isPoint (K := K)) (H.isOver α β) os),
    S.of_near (E.val_sum (ShVal.isPoint (K := K)) R o),
    S.of_far (P := fun x => IsAlg x.χ) (Vec.eventually_far.2 fun _ => ⟨0, fun _ _ h => h.isAlg⟩)] with y v v' a b alg η big
  obtain ⟨T, hT⟩ := ShVal.exists_pair_form (F := F) (s := true) y.1 α β
  rw [a, b, v η big, sub_eq_zero, q, hT _ (Submodule.sum_mem _ fun r _ => P r _ alg big), map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r h => by rw [v' r h η big, hT _ (P r _ alg big)]

theorem std_prods (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, ∀ (a b m) (D : Emb p K → ℤ) χ, IsAlg χ → (∀ σ, (N : ℤ) + D σ ≤ integerWeights χ σ) →
    ArtinAllFieldsProofs.AnalyticPairing.stdFn 𝔉 j a b m D ∈ ShVal.prods true χ := by
  filter_upwards [𝔉.eventually_subgroup] with j ⟨Us, hUs, op, _, le, _⟩ a b m D χ alg big
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (show (fun k : GL (Fin N) K × GL (Fin N) K => (k.1, k.2⁻¹)) ⁻¹' 𝔉.U j ∈ 𝓝 ((1, 1) : _ × _) from
    (op.preimage (continuous_fst.prodMk continuous_snd.inv)).mem_nhds ((hUs 1).1 (one_mem _)))
  obtain ⟨h, hlA, hlB⟩ := ((basis_lev.eventually_subset hA).and (basis_lev.eventually_subset hB)).exists
  have sub : ∀ u ∈ lev K N h, ∀ v ∈ lev K N h, ((u, v) : _ × _) ∈ Us := fun u hu v hv => (hUs _).2 (hAB ⟨hlA hu, hlB hv⟩)
  have st : ∀ k ∈ 𝔉.U j, ∀ u ∈ lev K N h, ∀ v ∈ lev K N h, (k.1 * u, k.2 * v) ∈ 𝔉.U j := fun k hk u hu v hv => by
    have hk' : ((k.1, k.2⁻¹) : _ × _) ∈ Us := (hUs _).2 (by simpa using hk)
    simpa using (hUs _).1 (mul_mem (sub _ (Circ.conj_lev (show k.1 ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N from (le hk).1) hu) _ (inv_mem hv)) hk')
  exact ShVal.monom_prods (F := F) (h := h) le
    (fun k u hu v hv => ⟨fun hk => by simpa using st _ hk _ (inv_mem hu) _ (inv_mem hv), fun hk => st k hk u hu v hv⟩) alg big m a b

theorem std_sum {𝔉 : Vec.Frame N F} {j j' : ℕ} {R : Finset (GL (Fin N) K)}
    (le : ∀ r ∈ R, ∀ k : GL (Fin N) K × GL (Fin N) K, (r⁻¹ * k.1, k.2) ∈ 𝔉.U j' → k ∈ 𝔉.U j)
    (un : ∀ k ∈ 𝔉.U j, ∃! r, r ∈ R ∧ (r⁻¹ * k.1, k.2) ∈ 𝔉.U j') (a b m D) :
    ArtinAllFieldsProofs.AnalyticPairing.stdFn 𝔉 j a b m D = ∑ r ∈ R, fun k => ArtinAllFieldsProofs.AnalyticPairing.stdFn 𝔉 j' (a * r) b m D (r⁻¹ * k.1, k.2) := by
  funext k
  simp only [Finset.sum_apply, ArtinAllFieldsProofs.AnalyticPairing.stdFn]
  by_cases hk : k ∈ 𝔉.U j
  · obtain ⟨r, ⟨hr, i⟩, uni⟩ := un k hk
    rw [Finset.sum_eq_single_of_mem r hr fun r' h n => Set.indicator_of_notMem (fun i => n (uni r' ⟨h, i⟩)) _, Set.indicator_of_mem hk, Set.indicator_of_mem i]
    simp only [mul_assoc, mul_inv_cancel_left]
  · rw [Set.indicator_of_notMem hk]
    exact (Finset.sum_eq_zero fun r h => Set.indicator_of_notMem (mt (le r h k) hk) _).symm

end ArtinAllFields.EF.An.SplitVector
