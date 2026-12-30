import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.LiftIndependencePoint
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.InducedTowerSupport.Iff3
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory ArtinAllFields.Cx ArtinAllFields.EF ArtinAllFields.EF.An ArtinAllFields.EF.Sh
attribute [local instance] integersPadicAlgebra

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Num D.K} {V : Block D 𝔫} {S : D.K.Lev}
  {δ : EveryFieldAutomorphy.Chars D (PadicAlgCl p)} {ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)} {η : ArtinAllFields.EF.RankInduction₂.TamePrime D.K → Fin D.N → PadicAlgCl p}
  {E' : PField p} [FiniteDimensional ℚ_[p] E']

abbrev integralCriticalTest (V : Block D 𝔫) (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* EveryFieldAutomorphy.IntegerSubring₂ E') (w : EveryFieldAutomorphy.IntegerSubring₂ E') (e : ℕ) (x : V.ι → Fin D.N → EveryFieldAutomorphy.IntegerSubring₂ E') :
    Tower D.N 𝔫.K (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E')) := fun i =>
  V.critTest (fun u => (algebraMap (EveryFieldAutomorphy.IntegerSubring₂ E') (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E') i.1)).comp (j u)) (algebraMap (EveryFieldAutomorphy.IntegerSubring₂ E') (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E') i.1) w) e
    fun u k => algebraMap (EveryFieldAutomorphy.IntegerSubring₂ E') (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E') i.1) (x u k)

abbrev algTestO (V : Block D 𝔫) (𝒱' : Weight D.N) (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* EveryFieldAutomorphy.IntegerSubring₂ E') : Tower D.N 𝔫.K (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E')) := fun i =>
  Sh.one.obj (V.ind (V.alg' 𝒱' fun u => (algebraMap (EveryFieldAutomorphy.IntegerSubring₂ E') (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E') i.1)).comp (j u)))

theorem two_lt (D : Setting p) : 2 < p := by have := D.B.seven_le; omega

theorem two_le_N (D : Setting p) : 2 ≤ D.N := by have := D.two_le; show 2 ≤ 2 * D.b + 1; omega

theorem occurs_critical_iff_integral (deep : S.IsDeep) (L : V.Lift S δ ρ η) (m : ∀ a, L.b.f a ∈ E') (w : L.B) (e c : ℕ) (x : V.ι → Fin D.N → L.B) (hx : ∀ u i, x u i ∣ p ^ c) :
    L.HeckePolynomialsOccur (fun _ _ r => V.critTest (fun u => r.comp (L.j u)) (r w) e fun u i => r (x u i)) ↔
      OcO V (yO L m) ρ (integralCriticalTest V (fun u => (gO L.b m).comp (L.j u)) (gO L.b m w) e fun u i => gO L.b m (x u i)) := by
  have nil (n : ℕ) : IsNilpotent (p : TruncatedStageRing L.B n) := (isSt_st L.B.p_nonunit n).nil
  obtain ⟨b, sl⟩ := V.toPlaces.isSlope_crit V.𝒱 V.k e nil (fun i u => (algebraMap L.B (TruncatedStageRing L.B i.1)).comp (L.j u)) (fun i => algebraMap L.B (TruncatedStageRing L.B i.1) w)
    (fun i u k => algebraMap L.B (TruncatedStageRing L.B i.1) (x u (k - 1))) (two_lt D) (two_le_N D) (c := c)
    fun i u a => by simpa using map_dvd (algebraMap L.B (TruncatedStageRing L.B i.1)) (hx u (a - 1))
  refine iff_ocO deep L m _ _ (c := b) ?_ sl fun i => ?_
  · exact (V.toPlaces.isTest_crit V.𝒱 V.k e nil (fun i u => (algebraMap L.B (TruncatedStageRing L.B i.1)).comp (L.j u)) (fun i => algebraMap L.B (TruncatedStageRing L.B i.1) w)
      (fun i u k => algebraMap L.B (TruncatedStageRing L.B i.1) (x u (k - 1))) (two_lt D)).isTower 𝔫
  · exact V.toPlaces.nonempty_baseChange_critical_test V.𝒱 V.k e _ _ (two_lt D) (nil _) (φO L.b m i) _

theorem occurs_induced_iff_integral (deep : S.IsDeep) (L : V.Lift S δ ρ η) (m : ∀ a, L.b.f a ∈ E') (𝒱' : Weight D.N) :
    L.HeckePolynomialsOccur (fun _ _ r => Sh.one.obj (V.ind (V.alg' 𝒱' fun u => r.comp (L.j u)))) ↔ OcO V (yO L m) ρ (algTestO V 𝒱' fun u => (gO L.b m).comp (L.j u)) := by
  have nil (n : ℕ) : IsNilpotent (p : TruncatedStageRing L.B n) := (isSt_st L.B.p_nonunit n).nil
  refine iff_ocO deep L m _ _ (c := 0) ?_ ?_ fun i => ?_
  · exact (V.toPlaces.isTest_ind_rows' V.k nil (fun i u => (algebraMap L.B (TruncatedStageRing L.B i.1)).comp (L.j u))
      fun u σ => if ArtinSoluble.L.side σ = V.s u then V.𝒱 else 𝒱').isTower 𝔫
  · rw [pow_zero]
    exact V.toPlaces.isSlope_ind_rows' V.k nil (fun i u => (algebraMap L.B (TruncatedStageRing L.B i.1)).comp (L.j u)) fun u σ => if ArtinSoluble.L.side σ = V.s u then V.𝒱 else 𝒱'
  · exact ind_rows' V _ (nil _) (φO L.b m i) V.k _

theorem integralOccurrence_scale (deep : S.IsDeep) (L : V.Lift S δ ρ η) (m : ∀ a, L.b.f a ∈ E') (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* EveryFieldAutomorphy.IntegerSubring₂ E') (w : EveryFieldAutomorphy.IntegerSubring₂ E') (e b : ℕ)
    (x : V.ι → Fin D.N → EveryFieldAutomorphy.IntegerSubring₂ E') :
    OcO V (yO L m) ρ (integralCriticalTest V j w (e + b) (p ^ b • x)) ↔ OcO V (yO L m) ρ (integralCriticalTest V j w e x) := by
  have st := isSt_St_integers (p := p) E'
  have nil (n : ℕ) : IsNilpotent (p : TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E') n) := (st n).nil
  have ok : (yO L m).Ok := SmallSlope.map_ok (L.small.ok deep L.B.p_nonunit) (φO L.b m)
  have tw (e : ℕ) (x : V.ι → Fin D.N → EveryFieldAutomorphy.IntegerSubring₂ E') : IsTower V.blk.V (integralCriticalTest V j w e x) :=
    (V.toPlaces.isTest_crit V.𝒱 V.k e nil (fun i u => (algebraMap (EveryFieldAutomorphy.IntegerSubring₂ E') (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E') i.1)).comp (j u))
      (fun i => algebraMap (EveryFieldAutomorphy.IntegerSubring₂ E') (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E') i.1) w) (fun i u k => algebraMap (EveryFieldAutomorphy.IntegerSubring₂ E') (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E') i.1) (x u (k - 1))) (two_lt D)).isTower 𝔫
  obtain ⟨c, hc⟩ := V.toPlaces.rescale (N := D.N) e b
  refine SmallSlope.oc_iff_of_qIsog ok V.set_le (pt_ae E') (tw _ _) (tw _ _) (c * 2) fun i => ?_
  obtain ⟨f, hf⟩ := hc _ _ (V.toPlaces.good_crit V.𝒱 V.k (fun u => (algebraMap (EveryFieldAutomorphy.IntegerSubring₂ E') (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E') i.1)).comp (j u)) (two_lt D) (nil _)
    (algebraMap (EveryFieldAutomorphy.IntegerSubring₂ E') (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E') i.1) w)) fun u k => algebraMap (EveryFieldAutomorphy.IntegerSubring₂ E') (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E') i.1) (x u (k - 1))
  have e1 : (fun u k => algebraMap (EveryFieldAutomorphy.IntegerSubring₂ E') (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E') i.1) ((p ^ b • x) u (k - 1))) =
      p ^ b • fun u k => algebraMap (EveryFieldAutomorphy.IntegerSubring₂ E') (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E') i.1) (x u (k - 1)) := by
    funext u k; simp
  have hq := rIsog_qIsog hf
  rw [Nat.cast_pow, ← pow_mul] at hq
  show ∃ f : V.test _ (e + b) (fun u k => algebraMap (EveryFieldAutomorphy.IntegerSubring₂ E') (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E') i.1) ((p ^ b • x) u (k - 1))) ⟶ _, IsIsogenyQuasiIsoUpToScalar _ f
  rw [e1]
  exact ⟨f, hq⟩

theorem exists_common (L L' : V.Lift S δ ρ η) :
    ∃ (E' : PField p) (_ : FiniteDimensional ℚ_[p] E'), (∀ a, L.b.f a ∈ E') ∧ ∀ a, L'.b.f a ∈ E' := by
  obtain ⟨E₁, -, f₁, m₁⟩ := L.b.finite
  obtain ⟨E₂, -, f₂, m₂⟩ := L'.b.finite
  exact ⟨E₁ ⊔ E₂, inferInstance, fun a => (le_sup_left : E₁ ≤ E₁ ⊔ E₂) (m₁ a), fun a => (le_sup_right : E₂ ≤ E₁ ⊔ E₂) (m₂ a)⟩

omit [FiniteDimensional ℚ_[p] E'] in
theorem integralPointHom_comp_eq (L L' : V.Lift S δ ρ η) (m : ∀ a, L.b.f a ∈ E') (m' : ∀ a, L'.b.f a ∈ E') :
    (fun u => (gO L'.b m').comp (L'.j u)) = fun u => (gO L.b m).comp (L.j u) :=
  funext fun u => RingHom.ext fun a => Subtype.ext ((L'.j_eq u a).trans (L.j_eq u a).symm)

theorem Φ_iff (deep : S.IsDeep) (L : V.Lift S δ ρ η) (w : L.B) {e c : ℕ} {x : V.ι → Fin D.N → L.B} {z : EveryFieldAutomorphy.InV D → Fin D.N → PadicAlgCl p}
    (hx : ∀ u i, x u i ∣ p ^ c ∧ L.b.f (x u i) * z (V.idx u) i = p ^ e * V.q u ^ (V.𝒱.hw i + i.rev)) :
    V.Φ S (L.b.f w) z δ ρ η ↔ L.HeckePolynomialsOccur fun _ _ r => V.critTest (fun u => r.comp (L.j u)) (r w) e fun u i => r (x u i) := by
  refine ⟨?_, fun h => ⟨L, w, e, c, x, rfl, hx, h⟩⟩
  rintro ⟨L', w', e', c', x', hw, hx', h⟩
  obtain ⟨E', _, m, m'⟩ := exists_common L L'
  have ew : gO L'.b m' w' = gO L.b m w := Subtype.ext hw
  have ex : p ^ e' • (fun u i => gO L.b m (x u i)) = p ^ e • fun u i => gO L'.b m' (x' u i) := by
    funext u i
    refine Subtype.ext ?_
    have z0 : z (V.idx u) i ≠ 0 := by
      refine right_ne_zero_of_mul (a := L.b.f (x u i)) ?_
      rw [(hx u i).2]
      refine mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) (pow_ne_zero _ ?_)
      rw [V.q_eq]
      exact Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne p))
    simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, Subring.coe_mul, SubmonoidClass.coe_pow, SubringClass.coe_natCast, integralPointHom_val]
    apply mul_right_cancel₀ z0
    rw [mul_assoc, mul_assoc, (hx u i).2, (hx' u i).2]
    ring
  rw [occurs_critical_iff_integral deep L m w e c x fun u i => (hx u i).1, ← integralOccurrence_scale deep L m _ _ e e', ex, ← ew, ← integralPointHom_comp_eq L L' m m', Nat.add_comm e e',
    integralOccurrence_scale deep L m _ _ e' e, integralOccurrence_congr_lift L L' m m']
  exact (occurs_critical_iff_integral deep L' m' w' e' c' x' fun u i => (hx' u i).1).1 h

theorem Ψ_iff (deep : S.IsDeep) (L : V.Lift S δ ρ η) (𝒱' : Weight D.N) :
    V.Ψ S 𝒱' δ ρ η ↔ L.HeckePolynomialsOccur fun _ _ r => Sh.one.obj (V.ind (V.alg' 𝒱' fun u => r.comp (L.j u))) := by
  refine ⟨?_, fun h => ⟨L, h⟩⟩
  rintro ⟨L', h⟩
  obtain ⟨E', _, m, m'⟩ := exists_common L L'
  rw [occurs_induced_iff_integral deep L m 𝒱', ← integralPointHom_comp_eq L L' m m', integralOccurrence_congr_lift L L' m m']
  exact (occurs_induced_iff_integral deep L' m' 𝒱').1 h

end ArtinAllFieldsProofs.InducedTowerSupport.Iff3
