import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.EigensectionSaturation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.SectionMapEigensections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.EigensectionSubspace.TorsionPointValues

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.TransportRankOne.Tra AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC CC1 : Type} [NontriviallyNormedField CC] [CharZero CC]
  [NontriviallyNormedField CC1] [CharZero CC1] {R h h1 : ℕ}

theorem tr_rep {T B : Matrix (Fin R) (Fin R) (PowerSeries CC)}
    {N : Submodule (PowerSeries CC) (Fin R → PowerSeries CC)} (hN : tr_St T N)
    (hT : (1 - T) * T = (X : PowerSeries CC) • B) {x : CC} {v v0 : Fin R → PowerSeries CC}
    (h0 : ∀ i, ThetaConnection T v0 i = (1 + C x * X) * v0 i) (he : tr_Th T v - (1 + C x * X : PowerSeries CC) • v ∈ N)
    {c : PowerSeries CC} (hc : c ≠ 0) (hv : c • (v - v0) ∈ N) : v - v0 ∈ N := by
  refine tr_nopole hN (tr_sat hN hT hc hv) (x := x) ?_
  rw [map_sub, show tr_Th T v0 = (1 + C x * X : PowerSeries CC) • v0 from funext h0, smul_sub,
    sub_sub_sub_cancel_right]
  exact he

theorem tr_fin_map {E : Type} [AddCommGroup E] [Module CC E] (J N : Submodule CC E) [FiniteDimensional CC J] :
    Module.finrank CC J - Module.finrank CC ↥(J ⊓ N) = Module.finrank CC (J.map N.mkQ) := by
  have h := LinearMap.finrank_range_add_finrank_ker (N.mkQ.domRestrict J)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
    ← Submodule.finrank_map_subtype_eq J, Submodule.map_comap_subtype] at h
  omega

theorem tr_dim (γ : CC ≃+* CC1) {E E1 : Type} [AddCommGroup E] [Module CC E] [AddCommGroup E1] [Module CC1 E1]
    (S : E →+ E1) (hs : ∀ (a : CC) w, S (a • w) = γ a • S w) (N J : Submodule CC E) (N1 J1 : Submodule CC1 E1)
    [FiniteDimensional CC J] [FiniteDimensional CC1 J1] (hN : ∀ w, S w ∈ N1 ↔ w ∈ N)
    (hon : ∀ w1, ∃ w, S w - w1 ∈ N1) (h1 : ∀ w ∈ J, ∃ w1 ∈ J1, S w - w1 ∈ N1)
    (h2 : ∀ w1 ∈ J1, ∃ w ∈ J, S w - w1 ∈ N1) :
    Module.finrank CC1 J1 - Module.finrank CC1 ↥(J1 ⊓ N1) = Module.finrank CC J - Module.finrank CC ↥(J ⊓ N) := by
  rw [tr_fin_map, tr_fin_map]
  let Q : E ⧸ N →+ E1 ⧸ N1 := QuotientAddGroup.map N.toAddSubgroup N1.toAddSubgroup S fun w hw => (hN w).2 hw
  have hQ : ∀ w, Q (N.mkQ w) = N1.mkQ (S w) := fun w => rfl
  have hE : ∀ a b : E1, N1.mkQ a = N1.mkQ b ↔ a - b ∈ N1 := fun a b => Submodule.Quotient.eq N1
  have inj : ∀ v w, N1.mkQ (S v) = N1.mkQ (S w) → N.mkQ v = N.mkQ w := fun v w e =>
    (Submodule.Quotient.eq N).2 ((hN _).1 (by rw [map_sub]; exact (hE _ _).1 e))
  refine finrank_eq_of_semilinear_bijective γ Q (map_add Q) (fun a w => ?_) ⟨fun v w e => ?_, fun w1 => ?_⟩ _ _ fun w => ?_
  · obtain ⟨w, rfl⟩ := N.mkQ_surjective w
    rw [← map_smul, hQ, hQ, hs, map_smul]
  · obtain ⟨v, rfl⟩ := N.mkQ_surjective v
    obtain ⟨w, rfl⟩ := N.mkQ_surjective w
    exact inj v w e
  · obtain ⟨w1, rfl⟩ := N1.mkQ_surjective w1
    obtain ⟨w, hw⟩ := hon w1
    exact ⟨N.mkQ w, (hE _ _).2 hw⟩
  · obtain ⟨w, rfl⟩ := N.mkQ_surjective w
    constructor
    · rintro ⟨v, hv, e⟩
      obtain ⟨w1, g1, g2⟩ := h1 v hv
      exact ⟨w1, g1, by rw [← e, hQ]; exact ((hE _ _).2 g2).symm⟩
    · rintro ⟨w1, g1, e⟩
      obtain ⟨v, hv, g2⟩ := h2 w1 g1
      exact ⟨v, hv, inj _ _ (((hE _ _).2 g2).trans e)⟩

theorem tr_adj {O P : Type} [CommRing O] [CommRing P] (j : O →+* P) (hj : Function.Injective j) {n : ℕ}
    (W : Matrix (Fin R) (Fin n) O) (L : Matrix (Fin n) (Fin R) O) (u : Fin R → O) (g : Fin n → P)
    (e0 : j ∘ u = W.map j *ᵥ g) : (L * W).det • u = W *ᵥ ((L * W).adjugate *ᵥ (L *ᵥ u)) := by
  have hm : ∀ {a b : ℕ} (A : Matrix (Fin a) (Fin b) O) (x : Fin b → O), j ∘ (A *ᵥ x) = A.map j *ᵥ (j ∘ x) :=
    fun A x => funext fun i => RingHom.map_mulVec j A x i
  refine hj.comp_left ?_
  show j ∘ _ = j ∘ _
  rw [hm, hm, hm, e0, mulVec_mulVec g, mulVec_mulVec g, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.adjugate_mul,
    show ((L * W).det • (1 : Matrix (Fin n) (Fin n) O)).map j = j (L * W).det • (1 : Matrix (Fin n) (Fin n) P) from
      Matrix.ext fun a b => by simp [Matrix.one_apply, apply_ite j], smul_mulVec, one_mulVec, mulVec_smul, ← e0]
  funext r
  simp

theorem tr_val_span {β : (Fin h → ℤ_[p]) → CC} (H : holomorphicClosureProperties₂ β) {v : PowerSeries CC → CC} (V : torsionValueProperties β v) {n : ℕ}
    {w : Fin n → Fin R → PowerSeries CC} (hw : ∀ f r, Hol β (w f r))
    (hi : LinearIndependent CC fun f r => v (w f r)) {u : Fin R → PowerSeries CC} (hu : ∀ r, Hol β (u r))
    (hs : u ∈ Submodule.span (PowerSeries CC) (Set.range w)) :
    (fun r => v (u r)) ∈ Submodule.span CC (Set.range fun f r => v (w f r)) := by
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hs
  let W : Matrix (Fin R) (Fin n) (holomorphicSubring₂ H) := Matrix.of fun r f => ⟨w f r, hw f r⟩
  let u' : Fin R → holomorphicSubring₂ H := fun r => ⟨u r, hu r⟩
  obtain ⟨L0, hL0⟩ := (Matrix.toLin' (W.map (torsionValueRingHom H V))).exists_leftInverse_of_injective (by
    rw [LinearMap.ker_eq_bot']
    intro a ha
    refine funext (Fintype.linearIndependent_iff.1 hi a (funext fun r => ?_))
    have := congrFun ha r
    simpa [Matrix.mulVec, dotProduct, W, torsionValueRingHom, mul_comm] using this)
  let L : Matrix (Fin n) (Fin R) (holomorphicSubring₂ H) := (LinearMap.toMatrix' L0).map fun a => ⟨C a, H.C a⟩
  have hL : (L * W).map (torsionValueRingHom H V) = 1 := by
    have e : L.map (torsionValueRingHom H V) = LinearMap.toMatrix' L0 := Matrix.ext fun i j => V.C _
    rw [Matrix.map_mul, e, ← LinearMap.toMatrix'_toLin' (W.map _), ← LinearMap.toMatrix'_comp, hL0,
      LinearMap.toMatrix'_id]
  have key := tr_adj (holomorphicSubring₂ H).subtype Subtype.val_injective W L u' g (funext fun r => by
    have := congrFun hg r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    show u r = _
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  refine (Submodule.mem_span_range_iff_exists_fun _).2
    ⟨fun f => torsionValueRingHom H V (((L * W).adjugate *ᵥ (L *ᵥ u')) f), funext fun r => ?_⟩
  have := congrArg (torsionValueRingHom H V) (congrFun key r)
  rw [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, hL, Matrix.det_one,
    one_mul] at this
  refine Eq.trans ?_ this.symm
  generalize (L * W).adjugate *ᵥ (L *ᵥ u') = b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, map_sum, map_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem valAt_transport_eq (γ : CC →+* CC1) (c : CC1) {β : (Fin h → ℤ_[p]) → CC} {β1 : (Fin h1 → ℤ_[p]) → CC1}
    (q : (Fin h → ℤ_[p]) ≃ (Fin h1 → ℤ_[p])) (hγ : ∀ a, ‖γ a‖ = ‖a‖) (hc : ‖c‖ = 1)
    (hβ : ∀ a, β1 (q a) = c * γ (β a)) {ψ : AddChar (Fin h → ℤ_[p]) CC} {ψ1 : AddChar (Fin h1 → ℤ_[p]) CC1}
    (hψ : ∀ a, ψ1 (q a) = γ (ψ a)) {f : PowerSeries CC} (hf : Hol β f) {a : CC} {a1 : CC1} (ha : ValAt β ψ f a)
    (ha1 : ValAt β1 ψ1 (mapRescaleRingHom γ c f) a1) : a1 = γ a := by
  obtain ⟨r0, h0⟩ := ha
  obtain ⟨r1, h1⟩ := ha1
  obtain ⟨T, g, e, hg⟩ := hf (max (max r0 r1) 1) (lt_max_of_lt_right one_pos)
  rw [h0 _ ((le_max_left _ _).trans (le_max_left _ _)) T g ⟨e, hg⟩,
    h1 (max (max r0 r1) 1) ((le_max_right _ _).trans (le_max_left _ 1)) (T.map q.toEmbedding) (fun b => mapRescaleRingHom γ c (g (q.symm b)))
      ⟨?_, fun b hb => ?_⟩, Finset.sum_map, map_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply, hψ, map_mul, ← coeff_zero_eq_constantCoeff_apply,
      coeff_rescaleMap, pow_zero, one_mul]
  · rw [Finset.sum_map, e, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply, map_mul, rescaleMap_es, hβ]
  · have := hg _ (Finset.mem_map_equiv.mp hb)
    unfold Conv at this ⊢
    simpa only [coeff_rescaleMap, norm_mul, norm_pow, hc, one_pow, one_mul, hγ] using this

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
