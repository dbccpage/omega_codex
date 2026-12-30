import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.CosetTiling
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.OverconvergentProduct
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}
  {F : Model 𝔈 K} {S : Site K E} {𝒱 : Weight N} {f f' : GG K N → ℂ_[p]}

namespace OverconvergentVectorExistence
variable {W W₁ : Set (GG K N)} {f₁ f₁' : GG K N → ℂ_[p]}

variable (F S 𝒱) in
def Pair (f f' : GG K N → ℂ_[p]) : Prop :=
  f ∈ coef₂ K 𝒱 ∧ f' ∈ coef₂ K (flat 𝒱) ∧ IsOverconvergentVector F 𝒱 S fun x => nt F 𝒱 x f + nt F (flat 𝒱) x f'

variable (F S 𝒱) in
def IsPairOnSet (f f' : GG K N → ℂ_[p]) (W : Set (GG K N)) : Prop := Pair F S 𝒱 (W.indicator f) (W.indicator f')

theorem Pair.add (h : Pair F S 𝒱 f f') (k : Pair F S 𝒱 f₁ f₁') : Pair F S 𝒱 (f + f₁) (f' + f₁') :=
  ⟨add_mem h.1 k.1, add_mem h.2.1 k.2.1, (h.2.2.add k.2.2).congr (.of_forall fun x _ => by
    simp only [map_add, Pi.add_apply]; exact add_add_add_comm ..)⟩

theorem IsPairOnSet.empty : IsPairOnSet F S 𝒱 f f' ∅ := by
  simp only [IsPairOnSet, Pair, Set.indicator_empty', map_zero, add_zero]; exact ⟨zero_mem _, zero_mem _, .zero⟩

theorem IsPairOnSet.union (A B) (d : Disjoint A B) (h : IsPairOnSet F S 𝒱 f f' A) (k : IsPairOnSet F S 𝒱 f f' B) : IsPairOnSet F S 𝒱 f f' (A ∪ B) := by
  simp only [IsPairOnSet, Set.indicator_union_of_disjoint d]; exact Pair.add h k

theorem IsPairOnSet.comp (h : IsPairOnSet F S 𝒱 f f' W) {a b c} (ha : a ∈ compactSubgroupGL K N) (hb : b ∈ compactSubgroupGL K N) (hc : c ∈ compactSubgroupGL K N)
    (e : ∀ k : GG K N, ((a * k.1, b * k.2 * c) ∈ W ↔ k ∈ W₁) ∧ f (a * k.1, b * k.2 * c) = f₁ k ∧ f' (a * k.1, b * k.2 * c) = f₁' k) :
    IsPairOnSet F S 𝒱 f₁ f₁' W₁ := by
  classical
  have eq {f f₁ : GG K N → ℂ_[p]} (h : ∀ k : GG K N, f (a * k.1, b * k.2 * c) = f₁ k) :
      W₁.indicator f₁ = fun k => W.indicator f ((a, b) * k * (1, c)) := by
    ext k; simp only [Set.indicator_apply, Prod.mul_def, mul_one, h, (e k).1]
  rw [IsPairOnSet, eq fun k => (e k).2.1, eq fun k => (e k).2.2]
  have m : a * 1 * (b * c) ∈ cpt K N := mul_mem (mul_mem ha (one_mem _)) (mul_mem hb hc)
  exact ⟨comp_mem_coef₂ h.1 _ _, comp_mem_coef₂ h.2.1 _ _,
    ((h.2.2.pull ((Matrix.isUnit_fromBlocks_zero₂₁ (B := 0)).2 ⟨F.isUnit_mulMat a 1, F.isUnit_mulMat b c⟩)).twist m.2).congr
      (.of_forall fun x hx => by rw [nt_translate_eq_smul_pull hx h.1, nt_translate_eq_smul_pull (pos_flat.2 hx) h.2.1, map_add, smul_add])⟩

variable (hp : 7 ≤ p) (hS : S.IsUniv)

section
include hp hS

theorem on_prod (hW : Adm F W) {C C'} (hC : IsRat 𝒱 C) (hC' : IsRat (flat 𝒱) C')
    (h : ∀ k ∈ W, ‖cf 𝒱 C (k.1 * k.2) + cf (flat 𝒱) C' (k.1 * k.2)‖ ≤ 1) :
    IsPairOnSet F S 𝒱 (fun k => cf 𝒱 C (k.1 * k.2)) (fun k => cf (flat 𝒱) C' (k.1 * k.2)) W := by
  refine hW.tile hp 𝒱.isLeast.1.choose.pos .empty IsPairOnSet.union fun 𝔉 k hk => ?_
  obtain ⟨D, e⟩ := exists_matrixCoeff_translate _ C k.1 k.2
  obtain ⟨D', e'⟩ := exists_matrixCoeff_translate _ C' k.1 k.2
  filter_upwards [𝔉.eventually_subgroup, 𝔉.isOverconvergent_prodFn_add hS 𝒱 ((isRat_iff _ D).2 fun g => e g ▸ hC _) ((isRat_iff _ D').2 fun g => e' g ▸ hC' _)
    (by simpa only [← matrixCoeff_one_eq_trace, e, e', mul_one] using h k hk)] with j ⟨_, _, o, c, _⟩ oc
  have : IsPairOnSet F S 𝒱 (fun k => cf 𝒱 D (k.1 * k.2)) (fun k => cf (flat 𝒱) D' (k.1 * k.2)) (𝔉.U j) :=
    ⟨prodFn_mem o c D, prodFn_mem o c D', oc⟩
  exact this.comp ((compactSubgroupGL K N).inv_mem (hW.sub hk).1) (one_mem _) ((compactSubgroupGL K N).inv_mem (hW.sub hk).2) fun l => by
    simp [e, e', mul_assoc]

theorem on_conj {g} (hg : g ∈ compactSubgroupGL K N) {C C'} (hC : IsRat 𝒱 C) (hC' : IsRat (flat 𝒱) C') {k : GG K N}
    (h : ‖cf 𝒱 C (k.1 * (g * k.2 * g⁻¹)) + cf (flat 𝒱) C' (k.1 * k.2)‖ ≤ 1) : ∀ᶠ W in around F k,
      IsPairOnSet F S 𝒱 (fun k => cf 𝒱 C (k.1 * (g * k.2 * g⁻¹))) (fun k => cf (flat 𝒱) C' (k.1 * k.2)) W := by
  have c : Continuous fun k : GG K N => cf 𝒱 C (k.1 * (g * k.2 * g⁻¹)) + cf (flat 𝒱) C' (k.1 * k.2) :=
    ((continuous_matrixCoeff _ C).comp' (by fun_prop)).add ((continuous_matrixCoeff _ C').comp' continuous_mul)
  filter_upwards [eventually_around ((c.tendsto k).eventually_mem
    ((IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).mem_nhds (mem_closedBall_zero_iff.2 h)))
    fun z l => by simp only [conj_cen, cen_cancel]] with W ⟨a, le⟩
  have a' : Adm F {k | (k.1, g⁻¹ * k.2 * g) ∈ W} := ⟨a.1.preimage (by fun_prop), fun l hl => ⟨(a.2 hl).1,
    (mul_mem_cancel_left (inv_mem hg)).1 ((mul_mem_cancel_right hg).1 (a.2 hl).2)⟩, fun z l => by
      simpa only [Set.mem_setOf_eq, conj_cen] using a.3 z (l.1, g⁻¹ * l.2 * g)⟩
  refine (on_prod hp hS a' hC hC' fun l hl => ?_).comp (one_mem _) hg (inv_mem hg) fun l => by
    simp only [cf_flat_mul_conj]; simp [mul_assoc]
  rw [← cf_flat_mul_conj 𝒱 C' _ _ g⁻¹]; simpa [mul_assoc] using le _ hl

theorem on_rat (hf : f ∈ rat₂ K 𝒱) {C'} (hC' : IsRat (flat 𝒱) C') {k : GG K N} (h : ‖f k + cf (flat 𝒱) C' (k.1 * k.2)‖ ≤ 1) :
    ∀ᶠ W in around F k, IsPairOnSet F S 𝒱 f (fun k => cf (flat 𝒱) C' (k.1 * k.2)) W := by
  induction hf using AddSubmonoid.closure_induction generalizing C' with
  | mem f m => obtain ⟨g, hg, C, hC, rfl⟩ := m; exact on_conj hp hS hg hC hC' h
  | zero =>
    have := on_conj (F := F) (k := k) hp hS (one_mem _) ((isRat_iff 𝒱 0).2 (by simp [matrixCoeff_zero])) hC'
    simp only [matrixCoeff_zero] at this
    exact this h
  | add f f₁ hf _ a b =>
    obtain ⟨A, hA, e⟩ := exists_value (flat 𝒱) (k.1 * k.2) (neg_mem ((of_rat₂ F hf).2 k))
    obtain ⟨B, rfl⟩ := add_left_surjective A C'
    simp only [isRat_iff, matrixCoeff_add] at hC' hA h ⊢
    filter_upwards [a hA (by simp [e]), b (C' := B) (fun g => (add_mem_cancel_left (hA g)).1 (hC' g))
      ((congrArg norm (by rw [e, Pi.add_apply]; ring)).trans_le h)] with W a b
    have := Pair.add a b
    rwa [← Set.indicator_add', ← Set.indicator_add'] at this

theorem main (m : f ∈ coef₂ K 𝒱) (m' : f' ∈ coef₂ K (flat 𝒱)) (r : ∀ k, f k ∈ unramifiedQuadraticSubfield p) (r' : ∀ k, f' k ∈ unramifiedQuadraticSubfield p)
    (i : Invt F f) (i' : Invt F f') (s : support f ⊆ cpt K N ×ˢ cpt K N) (s' : support f' ⊆ cpt K N ×ˢ cpt K N)
    (h : ∀ k, ‖f k + f' k‖ ≤ 1) : IsOverconvergentVector F 𝒱 S fun x => nt F 𝒱 x f + nt F (flat 𝒱) x f' := by
  obtain ⟨𝔉, -⟩ := exists_frame F hp 𝒱.isLeast.1.choose.pos one_pos
  rw [← Set.indicator_eq_self.2 s, ← Set.indicator_eq_self.2 s']
  refine ((adm_sq F 𝔉).glue (P := IsPairOnSet F S 𝒱 f f') .empty IsPairOnSet.union fun k => ?_).2.2
  obtain ⟨g, hg, e⟩ := exists_germ m r k
  obtain ⟨g', hg', e'⟩ := exists_germ m' r' k
  obtain ⟨C, rfl⟩ := rat₂_flat hg'
  filter_upwards [on_rat hp hS hg ((isRat_iff _ C).2 fun g => by simpa using (of_rat₂ F hg').2 (g, 1))
    (by simpa only [← e.self_of_nhds, ← e'.self_of_nhds] using h k), eventually_around (e.and e') fun z l => by
      simp only [i z l, i' z l, (of_rat₂ F hg).1 z l, cen_cancel]] with W a b
  rwa [IsPairOnSet, Set.indicator_congr (g := f) fun l hl => (b.2 l hl).1, Set.indicator_congr (g := f') fun l hl => (b.2 l hl).2] at a

end

theorem invt (h : IsGood F 𝒱 f) : Invt F f := fun z k => by rw [h.inv, map_inv, mul_inv_cancel_left]

theorem mem_unramifiedQuadraticSubfield_and_norm_le {c} (h : c ∈ W2 p) : c ∈ unramifiedQuadraticSubfield p ∧ ‖c‖ ≤ 1 :=
  ⟨Exists.elim h fun x hx => ⟨⟨x, hx.1.1⟩, hx.2⟩, IsRingOfIntegersOfClosed.le h⟩

end OverconvergentVectorExistence

theorem IsGood.isOverconvergentVector_of_isGood (hp : 7 ≤ p) (hS : S.IsUniv) (h : IsGood F 𝒱 f) : IsOverconvergentVector F 𝒱 S fun x => nt F 𝒱 x f := by
  simpa only [map_zero, add_zero] using OverconvergentVectorExistence.main hp hS (f' := 0) h.mem (zero_mem _) (fun k => (OverconvergentVectorExistence.mem_unramifiedQuadraticSubfield_and_norm_le (h.int k)).1) (fun _ => zero_mem _)
    (OverconvergentVectorExistence.invt h) (fun _ _ => rfl) h.supp (by simp) fun k => by simpa using (OverconvergentVectorExistence.mem_unramifiedQuadraticSubfield_and_norm_le (h.int k)).2


theorem IsGood.isOC_inv_p_smul_nt_sub (hp : 7 ≤ p) (hS : S.IsUniv) (h : IsGood F 𝒱 f) (h' : IsGood F (flat 𝒱) f')
    (e : ∀ k, ‖f k - f' k‖ < 1) : IsOverconvergentVector F 𝒱 S fun x => (p : ℂ_[p])⁻¹ • (nt F 𝒱 x f - nt F (flat 𝒱) x f') := by
  have r {c} (h : c ∈ W2 p) : (p : ℂ_[p])⁻¹ * c ∈ OverconvergentVectorExistence.unramifiedQuadraticSubfield p := mul_mem (inv_mem (natCast_mem _ _)) (OverconvergentVectorExistence.mem_unramifiedQuadraticSubfield_and_norm_le h).1
  have le {c} (h : c ∈ W2 p) (lt : ‖c‖ < 1) : ‖(p : ℂ_[p])⁻¹ * c‖ ≤ 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, unramifiedQuadraticInclusion k = c := (OverconvergentVectorExistence.mem_unramifiedQuadraticSubfield_and_norm_le h).1
    obtain rfl | k0 := eq_or_ne k 0
    · simp
    obtain ⟨n, hn⟩ := Q2.exists_norm k0
    have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (by omega)
    rw [norm_emb, hn, zpow_lt_one_iff_right₀ p1] at lt
    rw [norm_mul, norm_emb, hn, norm_inv, LocalModelProperties.norm_p, inv_inv, ← zpow_one_add₀ (by positivity)]
    exact zpow_le_one_of_nonpos₀ p1.le (by omega)
  have := OverconvergentVectorExistence.main (F := F) hp hS (Submodule.smul_mem _ (p : ℂ_[p])⁻¹ h.mem) (Submodule.smul_mem _ (p : ℂ_[p])⁻¹ (neg_mem h'.mem))
    (fun k => r (h.int k)) (fun k => r (neg_mem (h'.int k))) (fun z k => by simp only [Pi.smul_apply, OverconvergentVectorExistence.invt h z k])
    (fun z k => by simp only [Pi.smul_apply, Pi.neg_apply, OverconvergentVectorExistence.invt h' z k]) (fun _ n => h.supp (right_ne_zero_of_mul n))
    (fun _ n => h'.supp (neg_ne_zero.1 (right_ne_zero_of_mul n))) fun k => by
      simpa only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, sub_eq_add_neg, mul_add] using le (sub_mem (h.int k) (h'.int k)) (e k)
  simpa only [map_smul, map_neg, sub_eq_add_neg, smul_add] using this


end ArtinSoluble.L.Vec
