import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
section
open NumberField Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.CuspidalCongruenceTransfer
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TotallyRealModularity TotallyRealModularity.ChebotarevDegreeOne₃
open AutomorphicRepresentationsGL (Cusp Hecke CP)
open PolarisedDeformation (pt c1 UnramifiedWithFrobeniusCharpoly)
open AutomorphicTensorProduct (cf)
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

def ReducesToResidualCharpoly (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (p : ℂ[X]) (φ : G) : Prop := ∃ H : (Ol l)[X],
  (H.map (algebraMap (Ol l) (Ql l))).map ι.toRingHom = p ∧
    H.map (IsLocalRing.residue (Ol l)) = (red R φ⁻¹).val.charpoly

lemma res_zero_iff (x : Ol l) : IsLocalRing.residue (Ol l) x = 0 ↔ ‖(x : Ql l)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, ← PadicAlgCl.valuation_coe]
  exact_mod_cast Iff.rfl

lemma clopen_ball : IsClopen (Metric.ball (0 : Ql l) 1) := IsUltrametricDist.isClopen_ball 0 1

lemma red_trace (R : Rep 2 (Ol l)) (g : G) :
    (red R g).val.trace = IsLocalRing.residue (Ol l) (R g).val.trace := by
  simp [red, Matrix.trace_fin_two]

lemma cg_trace (ι : Ql l ≃+* ℂ) {R : Rep 2 (Ol l)} {q : ℕ} {a b : ℂ} {φ : G} {x y : Ol l}
    (h : ReducesToResidualCharpoly ι R (hs q {a, b}) φ) (hx : ι (x : Ql l) = ((√(q : ℝ) : ℝ) : ℂ) * a)
    (hy : ι (y : Ql l) = ((√(q : ℝ) : ℝ) : ℂ) * b) :
    IsLocalRing.residue (Ol l) (R φ⁻¹).val.trace = IsLocalRing.residue (Ol l) (x + y) := by
  obtain ⟨H, h1, h2⟩ := h
  have c := congrArg (fun p => p.coeff 1) h1
  simp only [Polynomial.coeff_map, hs_coeff, ← hx, ← hy] at c
  have e : H.coeff 1 = -(x + y) := by
    apply Subtype.val_injective
    apply ι.injective
    simpa using c
  have c2 := congrArg (fun p => p.coeff 1) h2
  simp only [Polynomial.coeff_map, e] at c2
  rw [← red_trace, Matrix.trace_eq_neg_charpoly_coeff]
  simp only [Fintype.card_fin] at *
  rw [← c2]
  simp

theorem pair_cg [IsCMField K] (ι : Ql l ≃+* ℂ) {π₁ π₂ : Cusp K (Fin 1)} (h₁ : HasComplexParametersPlusMinusOne π₁) (h₂ : HasComplexParametersPlusMinusOne π₂)
    {R : Rep 2 (Ol l)} (hR : IsRep (Gal K) R) (irr : Irr (Gal K) (red R))
    (hf : AlmostAllDegreeOnePlaces K fun P hP => ∀ φ, IsFrob K P φ →
      ReducesToResidualCharpoly ι R (hs (GaloisComparison.qq K P) (sI {cf π₁ one_pos, cf π₂ one_pos} P hP)) φ) : False := by
  obtain ⟨ν₁, B₁, c₁, d₁⟩ := char_data ι h₁
  obtain ⟨ν₂, B₂, c₂, d₂⟩ := char_data ι h₂
  obtain ⟨B₃, d₃⟩ := hf
  set d : G → Ql l := fun g => (gen R g).val.trace - ((ν₁ g : Ol l) : Ql l) - ((ν₂ g : Ol l) : Ql l) with hd
  have dc : ContinuousOn d (Gal K) :=
    ((continuous_id.matrix_trace.comp_continuousOn hR.2).sub c₁.2).sub c₂.2
  have dv : ∀ g, d g = (((R g).val.trace - (ν₁ g : Ol l) - (ν₂ g : Ol l) : Ol l) : Ql l) := fun g => by
    simp [hd, gen, Matrix.trace_fin_two]
  have bc : ContinuousOn (fun g => (Metric.ball (0 : Ql l) 1).boolIndicator (d g)) (Gal K) :=
    ((continuous_boolIndicator_iff_isClopen _).2 clopen_ball).comp_continuousOn dc
  have t : ∀ g ∈ Gal K, ‖d g‖ < 1 := fun g hg => by
    have := UnitarySimilitudeShimura.FromSplitPrimes.dense_deg1 (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) bc (continuousOn_const (c := true)) (B₁ ∪ B₂ ∪ B₃)
      (fun P hP o hD φ hφ => ?_) hg
    · simpa [Set.boolIndicator] using this
    obtain ⟨α, a1, a2⟩ := d₁ P hP fun p hp => o p (by simp [hp])
    obtain ⟨β, b1, b2⟩ := d₂ P hP fun p hp => o p (by simp [hp])
    have F := d₃ P hP (fun p hp => o p (by simp [hp])) hD φ hφ
    have e : sI {cf π₁ one_pos, cf π₂ one_pos} P hP = {α, β} := by
      simp only [sI, AutomorphicTensorProduct.satI, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind]
      rw [a1, b1]; rfl
    rw [e] at F
    have r := cg_trace ι F (a2 φ hφ) (b2 φ hφ)
    have z : ‖d φ⁻¹‖ < 1 := by
      rw [dv, ← res_zero_iff, sub_sub, map_sub, r, sub_self]
    simp [Set.boolIndicator, z]
  have t2 : ∀ g ∈ Gal K, (red R g).val.trace =
      IsLocalRing.residue (Ol l) (ν₁ g) + IsLocalRing.residue (Ol l) (ν₂ g) := fun g hg => by
    have z := (res_zero_iff _).2 (by rw [← dv]; exact t g hg)
    rw [red_trace]
    rw [map_sub, map_sub, sub_sub, sub_eq_zero] at z
    exact z
  refine not_irr (A := kl l) (fun a ha b hb => ?_) irr _ _ (fun a ha b hb => ?_) (fun a ha b hb => ?_) t2
  · simp [red, hR.1 a ha b hb]
  · simp [c₁.1 a ha b hb]
  · simp [c₂.1 a ha b hb]

theorem cusp_cg [IsCMField K] (ι : Ql l ≃+* ℂ) (A : AutomorphicTensorProduct.Isob K) (R : Rep 2 (Ol l)) (rk : AutomorphicTensorProduct.rank A = 2)
    (hc : ∀ w, TotallyRealFunctoriality.coI A w = {(1, 0), (-1, 0)}) (hR : IsRep (Gal K) R) (irr : Irr (Gal K) (red R))
    (hf : AlmostAllDegreeOnePlaces K fun P hP => ∀ φ, IsFrob K P φ → ReducesToResidualCharpoly ι R (hs (GaloisComparison.qq K P) (sI A P hP)) φ) :
    ∃ π : Cusp K (Fin 2), A = {cf π two_pos} := by
  have h1 : ∀ B : Multiset (AutomorphicTensorProduct.CF K), Multiset.card B ≤ (B.map AutomorphicTensorProduct.CF.rk).sum := fun B => by
    induction B using Multiset.induction with
    | empty => simp
    | cons c s ih =>
      have : 0 < c.rk := c.2
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
      omega
  have h1 : Multiset.card A ≤ 2 := (h1 A).trans_eq rk
  obtain h0 | h0 | h0 : Multiset.card A = 0 ∨ Multiset.card A = 1 ∨ Multiset.card A = 2 := by omega
  · rw [Multiset.card_eq_zero] at h0
    subst h0
    simp [AutomorphicTensorProduct.rank] at rk
  · obtain ⟨c, rfl⟩ := Multiset.card_eq_one.1 h0
    rw [rank_singleton_eq_rk] at rk
    obtain ⟨⟨n, π⟩, hn⟩ := c
    obtain rfl : n = 2 := rk
    exact ⟨π, rfl⟩
  · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 h0
    rw [rank_pair_eq_add] at rk
    simp only [coI_pair] at hc
    obtain ⟨⟨n, π₁⟩, hn⟩ := a
    obtain ⟨⟨m, π₂⟩, hm⟩ := b
    have e : n + m = 2 := rk
    have hn' : 0 < n := hn
    have hm' : 0 < m := hm
    obtain rfl : n = 1 := by omega
    obtain rfl : m = 1 := by omega
    exfalso
    have pm : ∀ w, π₁.parC w + π₂.parC w = {(1, 0), (-1, 0)} := hc
    refine pair_cg ι (π₁ := π₁) (π₂ := π₂) (fun w x hx => ?_) (fun w x hx => ?_) hR irr hf
    · have := (pm w ▸ Multiset.mem_add.2 (Or.inl hx) : x ∈ ({(1, 0), (-1, 0)} : Multiset (ℤ × ℂ)))
      simpa using this
    · have := (pm w ▸ Multiset.mem_add.2 (Or.inr hx) : x ∈ ({(1, 0), (-1, 0)} : Multiset (ℤ × ℂ)))
      simpa using this
end ModularityOverCMFields.CuspidalCongruenceTransfer
end
end
section
open NumberField Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.ResidualCongruenceCuspidality
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TotallyRealModularity TotallyRealModularity.ChebotarevDegreeOne₃ ModularityOverCMFields.CuspidalCongruenceTransfer
open AutomorphicRepresentationsGL (Cusp Hecke CP)
open PolarisedDeformation (pt c1 UnramifiedWithFrobeniusCharpoly)
open AutomorphicTensorProduct (cf)
variable {l : ℕ} [Fact l.Prime] {K M : Fld} [NumberField K]

lemma frob_down [FiniteDimensional ℚ M] (hKM : K ≤ M) {P : Ideal Zb} (hP : P.IsMaximal) (hD : Dec P ≤ Gal M) {φ : G}
    (hφ : IsFrob M P φ) : IsFrob K P φ := by
  have := hP
  have q : GaloisComparison.qq M P = GaloisComparison.qq K P := PolarisedDeformation.hi.qq_eq_of_loc_le_gal hKM fun x hx => hD hx.1
  exact ⟨Gal_anti hKM hφ.1, fun x => by
    change φ • x - x ^ GaloisComparison.qq K P ∈ P
    rw [← q]
    exact hφ.2 x⟩

lemma cg_of_frob (ι : Ql l ≃+* ℂ) {R : Rep 2 (Ol l)} {P : Ideal Zb} {H : ℂ[X]} (h : UnramifiedWithFrobeniusCharpoly ι K P R H) {ψ : G}
    (hψ : IsFrob K P ψ) : ReducesToResidualCharpoly ι R H ψ := by
  refine ⟨(R ψ⁻¹).val.charpoly, ?_, ?_⟩
  · rw [← h.2 ψ hψ, ← Matrix.charpoly_map]
    rfl
  · rw [← Matrix.charpoly_map]
    rfl

theorem not_congruent_sum_characters_of_irreducible_over_ext [IsCMField K] [NumberField M] (ι : Ql l ≃+* ℂ) (hKM : K ≤ M) {π₁ π₂ : Cusp K (Fin 1)} (h₁ : HasComplexParametersPlusMinusOne π₁)
    (h₂ : HasComplexParametersPlusMinusOne π₂) {R : Rep 2 (Ol l)} (hR : IsRep (Gal M) R) (irr : Irr (Gal M) (red R))
    (hf : AlmostAllDegreeOnePlaces M fun P hP => ∀ φ, IsFrob K P φ →
      ReducesToResidualCharpoly ι R (hs (GaloisComparison.qq K P) (sI {cf π₁ one_pos, cf π₂ one_pos} P hP)) φ) : False := by
  obtain ⟨ν₁, B₁, c₁, d₁⟩ := char_data ι h₁
  obtain ⟨ν₂, B₂, c₂, d₂⟩ := char_data ι h₂
  obtain ⟨B₃, d₃⟩ := hf
  set d : G → Ql l := fun g => (gen R g).val.trace - ((ν₁ g : Ol l) : Ql l) - ((ν₂ g : Ol l) : Ql l) with hd
  have sub : (Gal M : Set G) ⊆ Gal K := fun x hx => Gal_anti hKM hx
  have dc : ContinuousOn d (Gal M) :=
    ((continuous_id.matrix_trace.comp_continuousOn hR.2).sub (c₁.2.mono sub)).sub (c₂.2.mono sub)
  have dv : ∀ g, d g = (((R g).val.trace - (ν₁ g : Ol l) - (ν₂ g : Ol l) : Ol l) : Ql l) := fun g => by
    simp [hd, gen, Matrix.trace_fin_two]
  have bc : ContinuousOn (fun g => (Metric.ball (0 : Ql l) 1).boolIndicator (d g)) (Gal M) :=
    ((continuous_boolIndicator_iff_isClopen _).2 clopen_ball).comp_continuousOn dc
  have t : ∀ g ∈ Gal M, ‖d g‖ < 1 := fun g hg => by
    have := UnitarySimilitudeShimura.FromSplitPrimes.dense_deg1 (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) bc (continuousOn_const (c := true)) (B₁ ∪ B₂ ∪ B₃)
      (fun P hP o hD φ hφ => ?_) hg
    · simpa [Set.boolIndicator] using this
    have hφK : IsFrob K P φ := frob_down hKM hP hD hφ
    obtain ⟨α, a1, a2⟩ := d₁ P hP fun p hp => o p (by simp [hp])
    obtain ⟨β, b1, b2⟩ := d₂ P hP fun p hp => o p (by simp [hp])
    have F := d₃ P hP (fun p hp => o p (by simp [hp])) hD φ hφK
    have e : sI {cf π₁ one_pos, cf π₂ one_pos} P hP = {α, β} := by
      simp only [sI, AutomorphicTensorProduct.satI, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind]
      rw [a1, b1]; rfl
    rw [e] at F
    have r := cg_trace ι F (a2 φ hφK) (b2 φ hφK)
    have z : ‖d φ⁻¹‖ < 1 := by
      rw [dv, ← res_zero_iff, sub_sub, map_sub, r, sub_self]
    simp [Set.boolIndicator, z]
  have t2 : ∀ g ∈ Gal M, (red R g).val.trace =
      IsLocalRing.residue (Ol l) (ν₁ g) + IsLocalRing.residue (Ol l) (ν₂ g) := fun g hg => by
    have z := (res_zero_iff _).2 (by rw [← dv]; exact t g hg)
    rw [red_trace]
    rw [map_sub, map_sub, sub_sub, sub_eq_zero] at z
    exact z
  refine not_irr (A := kl l) (fun a ha b hb => ?_) irr _ _ (fun a ha b hb => ?_) (fun a ha b hb => ?_) t2
  · simp [red, hR.1 a ha b hb]
  · simp [c₁.1 a (sub ha) b (sub hb)]
  · simp [c₂.1 a (sub ha) b (sub hb)]

theorem cuspidal_of_congruent_irreducible_over_ext [IsCMField K] [NumberField M] (ι : Ql l ≃+* ℂ) (hKM : K ≤ M) (A : AutomorphicTensorProduct.Isob K) (R : Rep 2 (Ol l))
    (rk : AutomorphicTensorProduct.rank A = 2) (hc : ∀ w, TotallyRealFunctoriality.coI A w = {(1, 0), (-1, 0)}) (hR : IsRep (Gal M) R)
    (irr : Irr (Gal M) (red R))
    (hf : AlmostAllDegreeOnePlaces M fun P hP => ∀ φ, IsFrob K P φ → ReducesToResidualCharpoly ι R (hs (GaloisComparison.qq K P) (sI A P hP)) φ) :
    ∃ π : Cusp K (Fin 2), A = {cf π two_pos} := by
  have h1 : ∀ B : Multiset (AutomorphicTensorProduct.CF K), Multiset.card B ≤ (B.map AutomorphicTensorProduct.CF.rk).sum := fun B => by
    induction B using Multiset.induction with
    | empty => simp
    | cons c s ih =>
      have : 0 < c.rk := c.2
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
      omega
  have h1 : Multiset.card A ≤ 2 := (h1 A).trans_eq rk
  obtain h0 | h0 | h0 : Multiset.card A = 0 ∨ Multiset.card A = 1 ∨ Multiset.card A = 2 := by omega
  · rw [Multiset.card_eq_zero] at h0
    subst h0
    simp [AutomorphicTensorProduct.rank] at rk
  · obtain ⟨c, rfl⟩ := Multiset.card_eq_one.1 h0
    rw [rank_singleton_eq_rk] at rk
    obtain ⟨⟨n, π⟩, hn⟩ := c
    obtain rfl : n = 2 := rk
    exact ⟨π, rfl⟩
  · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 h0
    rw [rank_pair_eq_add] at rk
    simp only [coI_pair] at hc
    obtain ⟨⟨n, π₁⟩, hn⟩ := a
    obtain ⟨⟨m, π₂⟩, hm⟩ := b
    have e : n + m = 2 := rk
    have hn' : 0 < n := hn
    have hm' : 0 < m := hm
    obtain rfl : n = 1 := by omega
    obtain rfl : m = 1 := by omega
    exfalso
    have pm : ∀ w, π₁.parC w + π₂.parC w = {(1, 0), (-1, 0)} := hc
    refine not_congruent_sum_characters_of_irreducible_over_ext ι hKM (π₁ := π₁) (π₂ := π₂) (fun w x hx => ?_) (fun w x hx => ?_) hR irr hf
    · have := (pm w ▸ Multiset.mem_add.2 (Or.inl hx) : x ∈ ({(1, 0), (-1, 0)} : Multiset (ℤ × ℂ)))
      simpa using this
    · have := (pm w ▸ Multiset.mem_add.2 (Or.inr hx) : x ∈ ({(1, 0), (-1, 0)} : Multiset (ℤ × ℂ)))
      simpa using this
end ModularityOverCMFields.ResidualCongruenceCuspidality
end
end
section
open NumberField Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.BaseChangeCuspidality
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TotallyRealModularity TotallyRealModularity.ChebotarevDegreeOne₃ ModularityOverCMFields.CuspidalCongruenceTransfer
open AutomorphicRepresentationsGL (Cusp Hecke CP)
open PolarisedDeformation (pt c1 UnramifiedWithFrobeniusCharpoly)
open AutomorphicTensorProduct (cf)
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

lemma lift_gl (M : GL (Fin 2) (kl l)) :
    ∃ M' : GL (Fin 2) (Ol l), Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol l)) M' = M := by
  have s := IsLocalRing.residue_surjective (R := Ol l)
  let X : Matrix (Fin 2) (Fin 2) (Ol l) := fun i j => (s (M.val i j)).choose
  have hX : X.map (IsLocalRing.residue (Ol l)) = M.val := by
    ext i j
    exact (s (M.val i j)).choose_spec
  have hd : IsUnit X.det := by
    have e : IsLocalRing.residue (Ol l) X.det = M.val.det := by
      rw [RingHom.map_det, ← hX]
      rfl
    refine isUnit_of_map_unit (IsLocalRing.residue (Ol l)) _ ?_
    rw [e]
    exact (Matrix.isUnits_det_units M)
  refine ⟨Matrix.GeneralLinearGroup.mk'' X hd, Units.ext ?_⟩
  exact hX

theorem exists_lift {ρb : Rep 2 (kl l)} (hh : IsHom (Gal K) ρb) {N : Fld} (fN : FiniteDimensional ℚ N)
    (hN : ∀ g ∈ Gal K ⊓ Gal N, ρb g = 1) : ∃ R : Rep 2 (Ol l), red R = ρb ∧
      ContinuousOn (fun g => ((gen R g).val : Matrix (Fin 2) (Fin 2) (Ql l))) (Gal K) := by
  refine ⟨fun g => (lift_gl (ρb g)).choose, funext fun g => (lift_gl (ρb g)).choose_spec, fun g₀ h₀ => ?_⟩
  refine (continuousWithinAt_const (b := (gen (fun g => (lift_gl (ρb g)).choose) g₀).val)).congr_of_eventuallyEq ?_ rfl
  have o : {g : G | g₀⁻¹ * g ∈ Gal N} ∈ nhds g₀ :=
    ((isOpen_Gal N).preimage (continuous_const_mul g₀⁻¹)).mem_nhds (by simp [one_mem])
  filter_upwards [mem_nhdsWithin_of_mem_nhds o, self_mem_nhdsWithin] with g hg hK
  have e : ρb g = ρb g₀ := by
    have hu : g₀⁻¹ * g ∈ Gal K := (Gal K).mul_mem ((Gal K).inv_mem h₀) hK
    have u := hN _ ⟨hu, hg⟩
    have := hh g₀ h₀ _ hu
    rw [u, mul_one, mul_inv_cancel_left] at this
    exact this
  simp only [gen, e]

theorem not_congruent_sum_characters_of_irreducible [IsCMField K] (ι : Ql l ≃+* ℂ) {π₁ π₂ : Cusp K (Fin 1)} (h₁ : HasComplexParametersPlusMinusOne π₁) (h₂ : HasComplexParametersPlusMinusOne π₂)
    {R : Rep 2 (Ol l)}
    (hc : ContinuousOn (fun g => ((gen R g).val : Matrix (Fin 2) (Fin 2) (Ql l))) (Gal K))
    (hh : IsHom (Gal K) (red R)) (irr : Irr (Gal K) (red R))
    (hf : AlmostAllDegreeOnePlaces K fun P hP => ∀ φ, IsFrob K P φ →
      ReducesToResidualCharpoly ι R (hs (GaloisComparison.qq K P) (sI {cf π₁ one_pos, cf π₂ one_pos} P hP)) φ) : False := by
  obtain ⟨ν₁, B₁, c₁, d₁⟩ := char_data ι h₁
  obtain ⟨ν₂, B₂, c₂, d₂⟩ := char_data ι h₂
  obtain ⟨B₃, d₃⟩ := hf
  set d : G → Ql l := fun g => (gen R g).val.trace - ((ν₁ g : Ol l) : Ql l) - ((ν₂ g : Ol l) : Ql l) with hd
  have dc : ContinuousOn d (Gal K) :=
    ((continuous_id.matrix_trace.comp_continuousOn hc).sub c₁.2).sub c₂.2
  have dv : ∀ g, d g = (((R g).val.trace - (ν₁ g : Ol l) - (ν₂ g : Ol l) : Ol l) : Ql l) := fun g => by
    simp [hd, gen, Matrix.trace_fin_two]
  have bc : ContinuousOn (fun g => (Metric.ball (0 : Ql l) 1).boolIndicator (d g)) (Gal K) :=
    ((continuous_boolIndicator_iff_isClopen _).2 clopen_ball).comp_continuousOn dc
  have t : ∀ g ∈ Gal K, ‖d g‖ < 1 := fun g hg => by
    have := UnitarySimilitudeShimura.FromSplitPrimes.dense_deg1 (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) bc (continuousOn_const (c := true)) (B₁ ∪ B₂ ∪ B₃)
      (fun P hP o hD φ hφ => ?_) hg
    · simpa [Set.boolIndicator] using this
    obtain ⟨α, a1, a2⟩ := d₁ P hP fun p hp => o p (by simp [hp])
    obtain ⟨β, b1, b2⟩ := d₂ P hP fun p hp => o p (by simp [hp])
    have F := d₃ P hP (fun p hp => o p (by simp [hp])) hD φ hφ
    have e : sI {cf π₁ one_pos, cf π₂ one_pos} P hP = {α, β} := by
      simp only [sI, AutomorphicTensorProduct.satI, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind]
      rw [a1, b1]; rfl
    rw [e] at F
    have r := cg_trace ι F (a2 φ hφ) (b2 φ hφ)
    have z : ‖d φ⁻¹‖ < 1 := by
      rw [dv, ← res_zero_iff, sub_sub, map_sub, r, sub_self]
    simp [Set.boolIndicator, z]
  have t2 : ∀ g ∈ Gal K, (red R g).val.trace =
      IsLocalRing.residue (Ol l) (ν₁ g) + IsLocalRing.residue (Ol l) (ν₂ g) := fun g hg => by
    have z := (res_zero_iff _).2 (by rw [← dv]; exact t g hg)
    rw [red_trace]
    rw [map_sub, map_sub, sub_sub, sub_eq_zero] at z
    exact z
  refine not_irr (A := kl l) (fun a ha b hb => ?_) irr _ _ (fun a ha b hb => ?_) (fun a ha b hb => ?_) t2
  · exact hh a ha b hb
  · simp [c₁.1 a ha b hb]
  · simp [c₂.1 a ha b hb]

theorem cuspidal_of_congruent_irreducible [IsCMField K] (ι : Ql l ≃+* ℂ) (A : AutomorphicTensorProduct.Isob K) (R : Rep 2 (Ol l)) (rk : AutomorphicTensorProduct.rank A = 2)
    (hw : ∀ w, TotallyRealFunctoriality.coI A w = {(1, 0), (-1, 0)})
    (hc : ContinuousOn (fun g => ((gen R g).val : Matrix (Fin 2) (Fin 2) (Ql l))) (Gal K))
    (hh : IsHom (Gal K) (red R)) (irr : Irr (Gal K) (red R))
    (hf : AlmostAllDegreeOnePlaces K fun P hP => ∀ φ, IsFrob K P φ → ReducesToResidualCharpoly ι R (hs (GaloisComparison.qq K P) (sI A P hP)) φ) :
    ∃ π : Cusp K (Fin 2), A = {cf π two_pos} := by
  have h1 : ∀ B : Multiset (AutomorphicTensorProduct.CF K), Multiset.card B ≤ (B.map AutomorphicTensorProduct.CF.rk).sum := fun B => by
    induction B using Multiset.induction with
    | empty => simp
    | cons c s ih =>
      have : 0 < c.rk := c.2
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
      omega
  have h1 : Multiset.card A ≤ 2 := (h1 A).trans_eq rk
  obtain h0 | h0 | h0 : Multiset.card A = 0 ∨ Multiset.card A = 1 ∨ Multiset.card A = 2 := by omega
  · rw [Multiset.card_eq_zero] at h0
    subst h0
    simp [AutomorphicTensorProduct.rank] at rk
  · obtain ⟨c, rfl⟩ := Multiset.card_eq_one.1 h0
    rw [rank_singleton_eq_rk] at rk
    obtain ⟨⟨n, π⟩, hn⟩ := c
    obtain rfl : n = 2 := rk
    exact ⟨π, rfl⟩
  · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 h0
    rw [rank_pair_eq_add] at rk
    simp only [coI_pair] at hw
    obtain ⟨⟨n, π₁⟩, hn⟩ := a
    obtain ⟨⟨m, π₂⟩, hm⟩ := b
    have e : n + m = 2 := rk
    have hn' : 0 < n := hn
    have hm' : 0 < m := hm
    obtain rfl : n = 1 := by omega
    obtain rfl : m = 1 := by omega
    exfalso
    have pm : ∀ w, π₁.parC w + π₂.parC w = {(1, 0), (-1, 0)} := hw
    refine not_congruent_sum_characters_of_irreducible ι (π₁ := π₁) (π₂ := π₂) (fun w x hx => ?_) (fun w x hx => ?_) hc hh irr hf
    · have := (pm w ▸ Multiset.mem_add.2 (Or.inl hx) : x ∈ ({(1, 0), (-1, 0)} : Multiset (ℤ × ℂ)))
      simpa using this
    · have := (pm w ▸ Multiset.mem_add.2 (Or.inr hx) : x ∈ ({(1, 0), (-1, 0)} : Multiset (ℤ × ℂ)))
      simpa using this
end ModularityOverCMFields.BaseChangeCuspidality
end
end
