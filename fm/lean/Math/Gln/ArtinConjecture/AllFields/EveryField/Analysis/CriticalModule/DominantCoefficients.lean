import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.BoundedSets
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.FreeSmoothCompact
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Analyticity.Supports
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] {m : Emb p K → ℤ}

variable (K N) in
def plus (o : Bool) : Set (GL (Fin N) K) := {x | (∀ i j, ‖x i j‖ ≤ 1) ∧ (∀ i j, j < i → ‖cond o (x i j) (x j i)‖ < 1) ∧ ∀ i, i.1 ≠ cond o (N - 1) 0 → ‖x i i‖ = 1}

variable (hp : 2 < p)
include hp

theorem Par.under_coef (P : Par N) (big : ∀ σ ∈ cmType K P.s, P.big ≤ m σ) :
    ∃ h c, ∀ φ ∈ P.coefs K, Under (doms N K P.s h) c fun x => φ x / algHom m x.det := open CofactorAnalyticity in by
  have big (σ) (h : σ ∈ cmType K P.s) : (N + ∑ i, P.𝒱.hw i : ℕ) ≤ m σ - P.k := by
    have := big σ h; rw [Par.big] at this; push_cast at this ⊢; linarith [le_abs_self P.k]
  obtain ⟨ψ, ⟨h, c, u⟩, e⟩ := glue (s := P.s) (ι := Crit K P.s P.𝒱 × AffinoidPoint K N) (T := OrientedIwahoriSet N K P.o) isClopen_pl_and_orientedIwahoriSet.2 (fun _ h => h.1.1)
    (fun x v => ∀ i, v i = P.coef i.1 i.2 x / algHom m x.det) (fun x h i => by simp [Par.coef, Par.cut, CofactorAnalyticity.ori_mem_iw_iff, h]) fun a ha => by
    obtain ⟨a, rfl⟩ := a.isUnit_iff_isUnit_det.2 (ne_of_norm ha.1.2).isUnit
    have E (o) (x : GL (Fin N) K) (σ) : cond o (mats x.val σ) (mats x.val σ)⁻¹.transpose = mats (idOrInverseTranspose o x).val σ := by
      cases o
      · rw [cond_false, mats, ← map_matrix_inv_of_isUnit_det _ (Matrix.isUnits_det_units x), ← Matrix.coe_units_inv]; rfl
      · rfl
    have n (σ) : (mats a.val σ).det ≠ 0 := by rw [det_mats]; exact det_ne a σ
    refine (regular (G := fun X => cond P.o X X⁻¹.transpose) (m := fun σ => m σ - P.k) hp ha.1.1 (good_of_mem_iwahori (CofactorAnalyticity.ori_mem_iw_iff.2 ha)) (fun σ => ?_) (fun σ => ?_)
      (by cases P.o; exacts [isRig_inv big, isRig_id big]) (absurd · (Matrix.isUnits_det_units a).ne_zero) Prod.fst Prod.snd).imp fun ψ h => ⟨h.1, h.2.mono fun x e t i => ?_⟩
    · rw [← E]; cases P.o
      exacts [continuous_id.matrix_transpose.continuousAt.comp (continuousAt_matrix_inv _ (by simpa using n σ)), tendsto_id]
    · cases P.o
      · filter_upwards [ev_mat _ σ, ev_unit (mats a.val) (continuous_apply σ).matrix_det (n σ)] with U ⟨B, h⟩ u
        exact ⟨B⁻¹.transpose, fun X => by rw [Matrix.transpose_map, map_matrix_inv_of_isUnit_det _ (u _ fun X => by rw [← det_map, h]), h]; rfl⟩
      · exact ev_mat _ σ
    · simp only [e, E, update_mul₂ _ (iwahori_le_monoid (CofactorAnalyticity.ori_mem_iw_iff.2 t)), Par.coef, Par.cut, CofactorAnalyticity.ori_mem_iw_iff.2 t, if_true, algHom_apply,
        Matrix.GeneralLinearGroup.val_det_apply, zpow_sub₀ (det_ne x _), Finset.prod_div_distrib, div_div_eq_mul_div, mul_comm]
  exact ⟨h, c, fun _ ⟨f, ω, k⟩ => k ▸ u_congr (u (f, ω)) fun x => e x _⟩

theorem under_plus (hN : 2 ≤ N) (s) (𝒱 : Weight N) (big : ∀ σ ∈ cmType K s, (N + ∑ i, 𝒱.hw i : ℕ) ≤ m σ) (neg : ∀ σ ∈ cmType K !s, m σ ≤ 0) :
    ∃ h c, ∀ (f : Crit K s 𝒱) (ω : AffinoidPoint K N), Under (doms N K s h) c ((plus N K true).indicator fun x => f (ω.mul x) / algHom m x.det) := open CofactorAnalyticity in by
  have G {a} (h : a ∈ CofactorAnalyticity.IntegralNearTriangularSet N K true) : CofactorAnalyticity.Good a := ⟨h.1, h.2.2 0 (by simp; omega), fun i n => h.2.1 i 0 (Fin.pos_iff_ne_zero.2 n)⟩
  obtain ⟨ψ, ⟨h, c, u⟩, e⟩ := glue (s := s) (ι := Crit K s 𝒱 × AffinoidPoint K N) (T := CofactorAnalyticity.IntegralNearTriangularSet N K true) isClopen_pl_and_orientedIwahoriSet.1 (fun _ h => h.1)
    (fun x v => ∀ i, v i = (plus N K true).indicator (fun x => i.1 (i.2.mul x) / algHom m x.det) x) (fun x h i => (Set.indicator_of_notMem (s := plus N K true) h _).symm) fun a ha =>
    (regular (G := fun X => X) hp ha.1 (G ha) (fun _ => tendsto_id) (ev_mat _) (isRig_id big) (fun _ => neg) Prod.fst Prod.snd).imp fun ψ h => ⟨h.1, h.2.mono fun x e t i => by
      simp only [e, update_mul₂ _ (G t).mon, Set.indicator_of_mem (s := plus N K true) t]⟩
  exact ⟨h, c, fun f ω => u_congr (u (f, ω)) fun x => e x _⟩

theorem under_companion (s) (𝒱 : Weight N) (S : Finset (Emb p K)) {𝔰 : Emb p K} (hS : insert 𝔰 S ⊆ cmType K !s)
    (big : ∀ σ ∈ cmType K s, (N + ∑ i, 𝒱.hw i : ℕ) ≤ m σ) (neg : ∀ σ ∈ cmType K !s, m σ ≤ (∑ i with i ≠ 0, 𝒱.hw i : ℕ) + if σ = 𝔰 then 1 else 0) :
    ∃ h c : ℕ, ∀ (d : GL (Fin N) K →₀ NormalClosureIntegers K) (e : ℕ), ↑d.support ⊆ plus N K false →
      (∀ g ∈ doms N K s h, ‖d.sum fun x a => algebraMap _ ℂ_[p] a * algHom m x.det * g x‖ ≤ (p : ℝ)⁻¹ ^ (e + c)) →
      ∀ f ∈ Crit.fil s 𝒱 (insert 𝔰 S), ∃ g, (d.sum fun x a => Polynomial.C a • Crit.act s 𝒱 (dg N 0 x.det * idOrInverseTranspose false x) f) - p ^ e • g ∈ Crit.fil s 𝒱 S := open CofactorAnalyticity in by
  obtain ⟨hs, hS⟩ := Finset.insert_subset_iff.1 hS
  let ι := Crit K s 𝒱 × {ω : AffinoidPoint K N // ω.w = 0}
  obtain ⟨ψ, ⟨h, c, u⟩, H⟩ := glue (s := s) (ι := ι) (T := CofactorAnalyticity.IntegralNearTriangularSet N K false) isClopen_pl_and_orientedIwahoriSet.1 (fun _ h => h.1)
    (fun x v => x.val ∈ CofactorAnalyticity.IntegralNearTriangularSet N K false → ∀ f ∈ Crit.fil s 𝒱 (insert 𝔰 S), ∃ q ∈ Crit.fil s 𝒱 S, ∀ ω,
      v (f, ω) = (f (put ω.1 fun σ => cof (mats x.val σ) * ω.1.y σ) - q ω.1) / algHom m x.det) (fun _ h k => absurd k h) fun a ha => by
    by_cases z : a.det = 0
    · refine (singular (ι := ι) ha.1 (good_cof ha) z (isRig_cof big) hs neg Prod.fst (·.2.1) (·.2.2)).imp fun ψ h => ⟨h.1, ?_⟩
      filter_upwards [h.2, ((continuous_id.matrix_det.norm.tendsto' a 0 (by simp [z])).eventually_le_const (del_pos (K := K))).comap Units.val] with x e l t _ f hf
      exact (exists_bd hp hS hf t l).imp fun q k => ⟨k.1, fun ω => by rw [e, k.2 _ ω.2]⟩
    · exact (regular (ι := ι) hp ha.1 (good_cof ha) (tendsto_cof a) (fun σ => (ev_mat _ σ).mono fun U ⟨B, h⟩ => ⟨cof B, fun X => by rw [map_cof, h]⟩)
        (isRig_cof big) (absurd · z) Prod.fst (·.2.1)).imp fun ψ h => ⟨h.1, h.2.mono fun x e _ _ f _ => ⟨0, zero_mem _, fun ω => by simp only [e, Crit.zero_apply, sub_zero]⟩⟩
  obtain ⟨k, hk⟩ := (((CritCl.tend (p := p)).const_mul c).eventually_le_const (u := 1) (by simp)).exists
  refine ⟨h, k, fun d e sup sm f hf => ?_⟩
  choose! q mq H using fun x t => H x t f hf
  have L (g : GL (Fin N) K → ℂ_[p]) : Finsupp.linearCombination ℂ_[p] g (d.sum fun x a => .single x (algebraMap _ ℂ_[p] a * algHom m x.det)) =
      d.sum fun x a => algebraMap _ ℂ_[p] a * algHom m x.det * g x := by simp only [map_finsuppSum, Finsupp.linearCombination_single, smul_eq_mul]
  obtain ⟨g, hg⟩ := mem_of_small hp (S := S) (e := e) (f := d.sum fun x a => Polynomial.C a • (Crit.act s 𝒱 (dg N 0 x.det * idOrInverseTranspose false x) f - q x)) fun ω z => by
    refine (congrArg norm ?_).trans_le ((u (f, ⟨ω, z⟩) _ _ (by positivity) fun g m => (congrArg norm (L g)).trans_le (sm g m)).trans ?_)
    · rw [L]
      refine (map_finsuppSum (AddMonoidHom.mk' (fun f : Crit K s 𝒱 => f ω) fun _ _ => Crit.add_apply) _ _).trans (Finsupp.sum_congr fun x t => ?_)
      have M : dg N 0 x.det * idOrInverseTranspose false x ∈ mon K N := CofactorAnalyticity.Good.mon (by rw [val_cof]; exact good_cof (sup t))
      simp only [AddMonoidHom.mk'_apply, Crit.smul_apply, Crit.sub_apply, Polynomial.aeval_C, Crit.act_apply hp M, ← update_mul₂ _ M, val_cof, mats_cof, H x (sup t),
        mul_assoc, mul_div_cancel₀ _ (Units.ne_zero _)]
    · rw [pow_add, mul_left_comm]; exact mul_le_of_le_one_right (by positivity) hk
  simp only [smul_sub, Finsupp.sum_sub] at hg
  rw [sub_right_comm] at hg
  exact ⟨g, (Submodule.sub_mem_iff_left _ (sum_mem fun x t => Submodule.smul_mem _ _ (mq x (sup t)))).1 hg⟩

end ArtinAllFields.EF.An
