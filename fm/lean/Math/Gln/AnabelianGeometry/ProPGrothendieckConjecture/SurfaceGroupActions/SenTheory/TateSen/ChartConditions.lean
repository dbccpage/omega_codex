import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CanonicalOperatorStatements

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X} (M : CompletedChartRing c)
theorem norm_zC₂ (a : ℤ_[p]) : ‖zC p a‖ = ‖a‖ := padicComplex_norm_algebraMap (a : ℚ_[p])
theorem galois_smul_zC (σ : padicAbsGaloisGroup p) (a : ℤ_[p]) : σ • zC p a = zC p a := padicAbsGalois_smul_algebraMap σ (a : ℚ_[p])
theorem CompletedChartRing.inj {a b : M.A} (h : ∀ V, M.e V a = M.e V b) : a = b :=
  sub_eq_zero.1 (norm_le_zero_iff.1 ((M.nm _ 0).2 fun V => by rw [map_sub, h, sub_self, norm_zero]))
theorem CompletedChartRing.k_norm (z : ℂ_[p]) : ‖M.k z‖ ≤ ‖z‖ := (M.nm _ _).2 fun V => by rw [M.ek]
theorem CompletedChartRing.k_act (st : ∀ s ∈ c.G, ∀ V ∈ c.Y, s • V ∈ c.Y) (s : c.G) (z : ℂ_[p]) : s • M.k z = M.k (X.res s • z) := M.inj fun W => by
  rw [M.eq s ⟨_, st _ s⁻¹.2 _ W.2⟩ W _ (smul_inv_smul s.1 W.1).symm, M.ek, M.ek]
theorem mem_pointwiseFixer_iff_forall {S : Set X.Ω} {s : X.Au} : s ∈ X.PointwiseFixingSubgroup S ↔ ∀ x ∈ S, s x = x := mem_fixingSubgroup_iff _
theorem Fx_antitone {S T : Set X.Ω} (h : S ⊆ T) : X.PointwiseFixingSubgroup T ≤ X.PointwiseFixingSubgroup S := fun _ hs => mem_pointwiseFixer_iff_forall.2 fun x hx => mem_pointwiseFixer_iff_forall.1 hs x (h hx)
theorem CompletedChartRing.IsAdmissibleChartRing.top (cp : TateSenCompletion) {T : Set X.Ω} {k e} (h : M.IsAdmissibleChartRing T k e) (i : (X.PointwiseFixingSubgroup T).subgroupOf c.G →* X.Au) (hi : ∀ s, i s = s.1.1) :
    TateSenConditions p (⊤ : Subring M.A) (c.κ ∘ i) (X.χ.comp i) k e (c.H.comap i) {N | ∃ U ⊆ c.UnramifiedElements, c.IsFiniteStableSet U ∧ N = (X.PointwiseFixingSubgroup U).comap i} := by
  obtain ⟨R, hR, h⟩ := h
  obtain ⟨h1, h2⟩ := h _ i _ rfl hi rfl
  exact (cp p _ M.A h1.one h1.iso R _ _ _ _ _ _ h1 (hR ▸ M.de) h2).1
end
theorem ch_of_ku_cp_tx_ab_ti_uc : KummerTowerGroup → TateSenCompletion → TateSenMatrices → AbhyankarTameRoots → ChartRingLevels → UnramifiedContinuity → ChartBasisAndOperators := by
  intro ku cp tx ab ti uc p _ X hp c n S ρ S₀ δ hρ hU f0 o0 d0
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have e0 : 0 < min δ 1 / (p : ℝ) ^ 12 := by positivity
  obtain ⟨T1, s1, o1, st1, b1⟩ := uc p X hp c n S ρ hρ hU _ e0
  obtain ⟨T2, s2, st2, o2⟩ := ((ku p X hp c).2.1 _ (st1.1.union f0)).1
  have o2 := o2 (Set.union_subset o1 o0)
  obtain ⟨e, c', he, hτ, hY, hY0, hO, hA, -⟩ := ab p X hp c T2 o2 st2
  have le : c'.G ≤ c.G := fun s hs => mem_pointwiseFixer_iff_forall.2 fun x hx => by rw [hx, ← hτ 0, map_pow, mem_pointwiseFixer_iff_forall.1 hs _ rfl]
  have st : ∀ U, c.IsFiniteStableSet U → c'.IsFiniteStableSet U := fun U h => ⟨h.1, fun s hs => h.2 s (le hs)⟩
  refine ⟨e, c', he, hτ, hY, hY0, hO, fun M => ?_⟩
  filter_upwards [(ti p X hp c' M).2 T2 (hO ▸ o2) (st _ st2) hA] with k ⟨T, s3, fT, oT, _, k1, k2⟩
  have t1 : T1 ⊆ T := Set.subset_union_left.trans (s2.trans s3)
  refine ⟨T, ((Set.union_subset_union_left _ s1).trans s2).trans s3, fT, hO ▸ oT, k1, k2, ?_⟩
  rintro J i rfl hi
  let f : ℤ_[p] →+* M.A := M.k.comp (zC p)
  have iG : ∀ s, i s ∈ c.G := fun s => hi s ▸ le s.1.2
  have iT : ∀ s, i s ∈ X.PointwiseFixingSubgroup T1 := fun s => hi s ▸ Fx_antitone t1 s.2
  have nf : ∀ (x : Matrix (Fin n) (Fin n) ℤ_[p]) a b, ‖(x.map f - 1) a b‖ ≤ ‖(x - 1) a b‖ := fun x a b => by
    have : x.map f - 1 = (x - 1).map f := by rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_sub, map_one]
    rw [this]; exact (M.k_norm _).trans_eq (norm_zC₂ _)
  obtain ⟨d, θ, Θ, h1, h2⟩ := tx p _ M.A _ _ k _ _ _ _ n (fun s => (ρ (i s)).map f) hp (k1.top M cp i hi) e0.le (by rw [div_mul_cancel₀ _ (by positivity)]; exact min_le_right _ _)
    (fun s t => by
      rw [map_mul, hρ.2.2.1 _ (Fx_antitone s1 (iT s)) _ (Fx_antitone s1 (iT t)), Matrix.map_mul]
      congr 1; ext a b
      exact ((M.k_act (fun s hs => ((ku p X hp c').1 s hs).2.2.1) s.1 _).trans (congrArg M.k (galois_smul_zC _ _))).symm)
    (fun a b ε hε => by
      obtain ⟨U, -, oU, sU, bU⟩ := uc p X hp c n S ρ hρ hU ε hε
      refine ⟨_, ⟨U, hO ▸ oU, st _ sU, rfl⟩, fun s hs => le_trans (le_of_eq ?_) ((nf (ρ (i s)) a b).trans (bU _ ⟨iG s, hs⟩ a b))⟩
      simp only [map_one, hρ.2.1, Matrix.sub_apply, Matrix.map_one _ f.map_zero f.map_one])
    fun s a b => (nf _ a b).trans (b1 _ ⟨iG s, iT s⟩ a b)
  have w : (p : ℝ) ^ 6 * (min δ 1 / (p : ℝ) ^ 12) ≤ δ := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p1.le (show 6 ≤ 12 by omega)) e0.le).trans ?_
    rw [mul_div_cancel₀ _ (by positivity)]; exact min_le_left _ _
  have w2 : (p : ℝ) ^ (k + 6) * (min δ 1 / (p : ℝ) ^ 12) ≤ p ^ k * δ := by rw [pow_add, mul_assoc]; exact mul_le_mul_of_nonneg_left w (by positivity)
  exact ⟨d, θ, Θ, h1, fun a b => ⟨(h2 a b).1.trans w, (h2 a b).2.1.trans w2, (h2 a b).2.2.trans w2⟩⟩
end ProPGrothendieck.SenTheoryCharts
