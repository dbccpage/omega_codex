import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)
namespace FlatSectionsExistence
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}

def inducedSectionSpaceAtZero (π : ∀ i, Cusp K (Fin (m i))) (T : Submodule ℂ (StandardMaximalCompactAdelic K (∑ i, m i) → ℂ)) : Submodule ℂ (Fa K (∑ i, m i)) where
  carrier := {f | IsContinuousInducedSection π 0 f ∧ HasKTypesIn T f}
  add_mem' := by
    rintro f g ⟨⟨hf, hfu, hfi⟩, hfT⟩ ⟨⟨hg, hgu, hgi⟩, hgT⟩
    refine ⟨⟨hf.add hg, fun u hu x => ?_, fun i x => ?_⟩, fun a => ?_⟩
    · simp only [Pi.add_apply, hfu u hu x, hgu u hu x]
    · have := (π i).1.add_mem (hfi i x) (hgi i x)
      convert this using 1
      funext h
      simp only [Pi.add_apply, mul_add]
    · exact T.add_mem (hfT a) (hgT a)
  zero_mem' := by
    refine ⟨⟨continuous_const, fun u hu x => rfl, fun i x => ?_⟩, fun a => T.zero_mem⟩
    convert (π i).1.zero_mem using 1
    funext h
    simp
  smul_mem' := by
    rintro c f ⟨⟨hf, hfu, hfi⟩, hfT⟩
    refine ⟨⟨hf.const_smul c, fun u hu x => ?_, fun i x => ?_⟩, fun a => ?_⟩
    · simp only [Pi.smul_apply, hfu u hu x]
    · convert (π i).1.smul_mem c (hfi i x) using 1
      funext h
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · exact T.smul_mem c (hfT a)
def twL (Hf : G K (∑ i, m i) → Fin r → ℝ) (t : ℂ) : Fa K (∑ i, m i) →ₗ[ℂ] Fa K (∑ i, m i) where
  toFun := twH Hf t
  map_add' f g := by
    funext x
    simp only [twH, Pi.add_apply, mul_add]
  map_smul' c f := by
    funext x
    simp only [twH, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
theorem flatTwist_zero (Hf : G K (∑ i, m i) → Fin r → ℝ) (f : Fa K (∑ i, m i)) : twH Hf 0 f = f := by
  funext x
  simp [twH]
theorem exists_sec (hW : KTypeSectionsFinite) (hm : ∀ i, 0 < m i) (π : ∀ i, Cusp K (Fin (m i))) (T : Submodule ℂ (StandardMaximalCompactAdelic K (∑ i, m i) → ℂ))
    (Hf : G K (∑ i, m i) → Fin r → ℝ) (hT : GoodT T) : ∃ (d : ℕ) (sec : ℂ → Vec d →ₗ[ℂ] _), IsSec π T Hf sec := by
  obtain ⟨U, hU, hWU⟩ := (hW K r m π hm T hT.fd).1
  have hle : inducedSectionSpaceAtZero π T ≤ U := fun f hf => hWU f hf.1 hf.2
  have : FiniteDimensional ℂ (inducedSectionSpaceAtZero π T) := Submodule.finiteDimensional_of_le hle
  let e := (Module.finBasis ℂ (inducedSectionSpaceAtZero π T)).equivFun
  refine ⟨_, fun t => (twL Hf t) ∘ₗ (inducedSectionSpaceAtZero π T).subtype ∘ₗ e.symm.toLinearMap, ?_, ?_, ?_⟩
  · intro t w
    simp only [LinearMap.comp_apply, twL, LinearMap.coe_mk, AddHom.coe_mk, flatTwist_zero]
  · intro w w' h
    simp only [LinearMap.comp_apply, twL, LinearMap.coe_mk, AddHom.coe_mk, flatTwist_zero] at h
    exact e.symm.injective (Subtype.ext h)
  · intro f
    constructor
    · rintro ⟨w, rfl⟩
      simp only [LinearMap.comp_apply, twL, LinearMap.coe_mk, AddHom.coe_mk, flatTwist_zero]
      exact (e.symm w).2
    · intro hf
      refine ⟨e ⟨f, hf⟩, ?_⟩
      simp [twL, flatTwist_zero]
theorem lev_act (hL1 : ∀ y y' : ∀ i, G K (m i), adelicBlockDiagonal (y * y') = adelicBlockDiagonal y * adelicBlockDiagonal y') (hL3 : adelicBlockDiagonal (1 : ∀ i, G K (m i)) = 1)
    (f : Fa K (∑ i, m i)) (y : ∀ i, G K (m i)) (χ : Fin r → ℂ)
    (h : ∀ i g, f (adelicBlockDiagonal (Pi.mulSingle i (y i)) * g) = χ i * f g) (g : G K (∑ i, m i)) :
    f (adelicBlockDiagonal y * g) = (∏ i, χ i) * f g := by
  have key : ∀ s : Finset (Fin r), ∀ g, f (adelicBlockDiagonal (fun i => if i ∈ s then y i else 1) * g) = (∏ i ∈ s, χ i) * f g := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro g
      have : (fun i => if i ∈ (∅ : Finset (Fin r)) then y i else 1) = (1 : ∀ i, G K (m i)) := by
        funext i
        simp
      rw [this, hL3]
      simp
    | insert a s ha ih =>
      intro g
      have : (fun i => if i ∈ insert a s then y i else 1) =
          Pi.mulSingle a (y a) * (fun i => if i ∈ s then y i else 1) := by
        funext i
        by_cases hi : i = a
        · subst hi
          simp [ha]
        · simp [hi]
      rw [this, hL1, mul_assoc, h, ih, Finset.prod_insert ha, mul_assoc]
  have := key Finset.univ g
  simpa using this
end FlatSectionsExistence
end IsobaricSumTheory
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)
namespace FlatSectionsExistence
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
theorem logAbsDet_one₃ (hB : Bas) {n : ℕ} : LogAbsDet (1 : G K n) = 0 := by
  have := (hB K n).2.2.1 1
  rwa [map_one] at this
theorem logAbsDet_centralScalar_eq (hB : Bas) {n : ℕ} (τ : ℝ) : LogAbsDet (aSc τ : G K n) = dK K * n * τ := by
  rw [(hB K n).2.2.2.2.2.1 τ, (hB K n).2.2.2.2.1]
  simp
  ring
theorem hf_left (hB : Bas) (hL : Lev) (hm : ∀ i, 0 < m i) {Hf : G K (∑ i, m i) → Fin r → ℝ} (hH : IsIwasawaLogHeight m Hf)
    {p : G K (∑ i, m i)} {y : ∀ i, G K (m i)} (hp : HasAdelicLeviComponent p y) (g : G K (∑ i, m i)) (i : Fin r) :
    Hf (p * g) i = LogAbsDet (y i) + Hf g i := by
  obtain ⟨-, -, -, -, L5, -, -, -, L9, -⟩ := hL hB K r m hm
  obtain ⟨p', y', k, hk, hp', rfl⟩ := L9 g
  rw [← mul_assoc, hH.2 _ _ k hk (L5 _ _ _ _ hp hp'), hH.2 _ _ k hk hp']
  exact (hB K (m i)).2.1 _ _
theorem single_rat (hB : Bas) (hL : Lev) (hG : Big) (hm : ∀ i, 0 < m i) {π : ∀ i, Cusp K (Fin (m i))}
    {f : Fa K (∑ i, m i)} (hf : IsContinuousInducedSection π 0 f) (i : Fin r) (γ : GL (Fin (m i)) K) (g : G K (∑ i, m i)) :
    f (adelicBlockDiagonal (Pi.mulSingle i (rationalToAdelicGL₄ K _ γ)) * g) = f g := by
  obtain ⟨-, -, L3, -⟩ := hL hB K r m hm
  have hinv := ((hG hB K (m i) (hm i) (π i)).2.1 _ (hf.2.2 i g)).2.1 γ 1
  simpa [(hB K (m i)).2.2.1 γ, logAbsDet_one₃ hB, L3] using hinv
theorem single_aSc (hB : Bas) (hL : Lev) (hm : ∀ i, 0 < m i) {π : ∀ i, Cusp K (Fin (m i))}
    {f : Fa K (∑ i, m i)} (hf : IsContinuousInducedSection π 0 f) (i : Fin r) {s : ℂ} (hs : ∀ φ ∈ (π i).1, HasSplitCentralExponent s φ) (τ : ℝ)
    (g : G K (∑ i, m i)) :
    f (adelicBlockDiagonal (Pi.mulSingle i (aSc τ)) * g) = exp ((s + rho m i) * ((dK K * m i * τ : ℝ) : ℂ)) * f g := by
  obtain ⟨-, -, L3, -⟩ := hL hB K r m hm
  have hc := hs _ (hf.2.2 i g) τ 1
  simp only [mul_one, logAbsDet_centralScalar_eq hB, logAbsDet_one₃ hB, Pi.mulSingle_one, L3, one_mul] at hc
  simp only [add_zero, one_mul, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero] at hc
  set F := f (adelicBlockDiagonal (Pi.mulSingle i (aSc τ)) * g)
  have h2 : F = exp (rho m i * ((dK K * m i * τ : ℝ) : ℂ)) * (exp (-(rho m i * ((dK K * m i * τ : ℝ) : ℂ))) * F) := by
    rw [← mul_assoc, ← Complex.exp_add]
    simp
  have hc' : exp (-(rho m i * ((dK K * m i * τ : ℝ) : ℂ))) * F = exp (s * ((dK K * m i * τ : ℝ) : ℂ)) * f g := by
    push_cast
    push_cast at hc
    exact hc
  rw [h2, hc', ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring
theorem rat_inv (hB : Bas) (hL : Lev) (hG : Big) (hm : ∀ i, 0 < m i) {π : ∀ i, Cusp K (Fin (m i))}
    {f : Fa K (∑ i, m i)} (hf : IsContinuousInducedSection π 0 f) {γ : GL (Fin (∑ i, m i)) K} (hγ : γ ∈ RationalParabolic₂ K m) (g : G K (∑ i, m i)) :
    f (rationalToAdelicGL₄ K _ γ * g) = f g := by
  obtain ⟨L1, L2, L3, -, L5, L6, -, -, -, L10, -⟩ := hL hB K r m hm
  obtain ⟨y, hy⟩ := ((L10 γ).1).1 hγ
  have hp := (L10 γ).2.2 y hy
  set q : ∀ i, G K (m i) := fun i => rationalToAdelicGL₄ K _ (y i) with hq
  have hu : HasAdelicLeviComponent (rationalToAdelicGL₄ K _ γ * (adelicBlockDiagonal q)⁻¹) (1 : ∀ i, G K (m i)) := by
    have := L5 _ _ _ _ hp (L6 _ _ (L1 q)).1
    rwa [mul_inv_cancel] at this
  have e : rationalToAdelicGL₄ K _ γ * g = (rationalToAdelicGL₄ K _ γ * (adelicBlockDiagonal q)⁻¹) * (adelicBlockDiagonal q * g) := by group
  rw [e, hf.2.1 _ hu, lev_act L2 L3 f q (fun _ => 1) (fun i g' => by simpa using single_rat hB hL hG hm hf i (y i) g') g]
  simp
theorem flatTwist_rationalParabolic_mul (hB : Bas) (hL : Lev) (hG : Big) (hm : ∀ i, 0 < m i) {π : ∀ i, Cusp K (Fin (m i))}
    {Hf : G K (∑ i, m i) → Fin r → ℝ} (hH : IsIwasawaLogHeight m Hf)
    {f : Fa K (∑ i, m i)} (hf : IsContinuousInducedSection π 0 f) (t : ℂ) {γ : GL (Fin (∑ i, m i)) K} (hγ : γ ∈ RationalParabolic₂ K m) (g : G K (∑ i, m i)) :
    twH Hf t f (rationalToAdelicGL₄ K _ γ * g) = twH Hf t f g := by
  obtain ⟨-, -, -, -, -, -, -, -, -, L10, -⟩ := hL hB K r m hm
  obtain ⟨y, hy⟩ := ((L10 γ).1).1 hγ
  have hp := (L10 γ).2.2 y hy
  have e : ∀ i, Hf (rationalToAdelicGL₄ K _ γ * g) i = Hf g i := fun i => by
    rw [hf_left hB hL hm hH hp g i, (hB K (m i)).2.2.1 (y i), zero_add]
  simp only [twH, e, rat_inv hB hL hG hm hf hγ g]
theorem aBl_act (hB : Bas) (hL : Lev) (hm : ∀ i, 0 < m i) {π : ∀ i, Cusp K (Fin (m i))}
    {f : Fa K (∑ i, m i)} (hf : IsContinuousInducedSection π 0 f) {s : Fin r → ℂ} (hs : ∀ i, ∀ φ ∈ (π i).1, HasSplitCentralExponent (s i) φ) (τ : Fin r → ℝ)
    (g : G K (∑ i, m i)) :
    f (blockSplitTorusElement m τ * g) = exp (∑ i, (s i + rho m i) * ((dK K * m i * τ i : ℝ) : ℂ)) * f g := by
  obtain ⟨-, L2, L3, -, -, -, -, -, -, -, L11, -⟩ := hL hB K r m hm
  rw [L11, lev_act L2 L3 f _ (fun i => exp ((s i + rho m i) * ((dK K * m i * τ i : ℝ) : ℂ)))
    (fun i g' => single_aSc hB hL hm hf i (hs i) (τ i) g') g, Complex.exp_sum]
theorem flatTwist_blockSplitTorusElement_mul (hB : Bas) (hL : Lev) (hm : ∀ i, 0 < m i) {π : ∀ i, Cusp K (Fin (m i))}
    {Hf : G K (∑ i, m i) → Fin r → ℝ} (hH : IsIwasawaLogHeight m Hf)
    {f : Fa K (∑ i, m i)} (hf : IsContinuousInducedSection π 0 f) {s : Fin r → ℂ} (hs : ∀ i, ∀ φ ∈ (π i).1, HasSplitCentralExponent (s i) φ) (t : ℂ) (τ : Fin r → ℝ)
    (g : G K (∑ i, m i)) :
    twH Hf t f (blockSplitTorusElement m τ * g) = exp (∑ i, (s i + rho m i + t * rho m i) * ((dK K * m i * τ i : ℝ) : ℂ)) * twH Hf t f g := by
  obtain ⟨L1, -, -, -, -, -, -, -, -, -, L11, -⟩ := hL hB K r m hm
  have hp : HasAdelicLeviComponent (blockSplitTorusElement m τ : G K _) fun i => aSc (τ i) := by
    rw [L11]
    exact L1 _
  have e : ∀ i, Hf (blockSplitTorusElement m τ * g) i = dK K * m i * τ i + Hf g i := fun i => by
    rw [hf_left hB hL hm hH hp g i, logAbsDet_centralScalar_eq hB]
  simp only [twH, e, aBl_act hB hL hm hf hs τ g]
  rw [mul_left_comm, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring
theorem exists_cen (hm : ∀ i, 0 < m i) (s : Fin r → ℂ) : ∃ c : ℂ, c * ((∑ i, m i : ℕ) : ℂ) = ∑ i, s i * m i := by
  by_cases h0 : ∑ i, m i = 0
  · refine ⟨0, ?_⟩
    rw [zero_mul]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    have h1 := (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ i)
    have h2 := hm i
    omega
  · exact ⟨_, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 h0)⟩
end FlatSectionsExistence
open FlatSectionsExistence in
theorem induced_family_sections : FlatSectionsExistenceOfInputs := by
  intro hB hL hG hW hI K _ _ r m π hm T Hf hT hH
  refine ⟨exists_sec hW hm π T Hf hT, ?_⟩
  rintro d sec ⟨h1, h2, h3⟩
  have hex : ∀ i, ∃ x, HasSplitExponentRealPart (π i) x := fun i => (hG hB K (m i) (hm i) (π i)).1
  choose x hx using hex
  have hex2 := fun i => (hx i).2
  choose s hsre hs using hex2
  have hsec : ∀ w, IsContinuousInducedSection π 0 (sec 0 w) ∧ HasKTypesIn T (sec 0 w) := fun w => (h3 _).1 ⟨w, rfl⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, L13, -⟩ := hL hB K r m hm
  obtain ⟨c, hc⟩ := exists_cen hm s
  refine ⟨c, fun i => x i + rho m i, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t w
    rw [h1 t w]
    have hcs : Continuous fun g => ∑ i, rho m i * Hf g i :=
      continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp hH.1)
    exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hcs))).mul (hsec w).1.1
  · intro t w w' h
    apply h2
    rw [h1 t w, h1 t w'] at h
    funext g
    have h' := congrFun h g
    simp only [twH] at h'
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) h'
  · intro t w γ hγ g
    rw [h1 t w]
    exact flatTwist_rationalParabolic_mul hB hL hG hm hH (hsec w).1 t hγ g
  · intro t w τ g
    have e : (aSc τ : G K (∑ i, m i)) = blockSplitTorusElement m (fun _ => τ) := (hB K _).2.2.2.2.2.1 τ
    have hρ : ∑ i, (rho m i : ℂ) * (m i : ℂ) = 0 := by exact_mod_cast L13
    have e2 : ∀ i, (s i + rho m i + t * rho m i) * ((dK K * m i * τ : ℝ) : ℂ) =
        ((dK K : ℂ) * τ) * (s i * m i) + ((1 + t) * (dK K : ℂ) * τ) * ((rho m i : ℂ) * (m i : ℂ)) := fun i => by
      push_cast
      ring
    rw [e, h1 t w, flatTwist_blockSplitTorusElement_mul hB hL hm hH (hsec w).1 hs t _ g]
    congr 2
    simp only [e2]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hρ, mul_zero, add_zero, ← hc]
    ring
  · intro w
    obtain ⟨C, hC⟩ := ((hW K r m π hm T hT.fd).2 _ (hsec w).1 (hsec w).2).2 hT.cont x hx
    refine ⟨C, fun t p y k hk hp => ?_⟩
    have hC' := hC p y k hk hp
    have e : Hf (p * k) = fun i => LogAbsDet (y i) := hH.2 p y k hk hp
    rw [h1 t w]
    simp only [twH, e, norm_mul, Complex.norm_exp]
    rw [Complex.re_mul_ofReal]
    have e2 : ∑ i, (x i + rho m i + t.re * rho m i) * LogAbsDet (y i) =
        ∑ i, (x i + rho m i) * LogAbsDet (y i) + t.re * ∑ i, rho m i * LogAbsDet (y i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e2, Real.exp_add]
    calc _ ≤ Real.exp (t.re * ∑ i, rho m i * LogAbsDet (y i)) * (C * Real.exp (∑ i, (x i + rho m i) * LogAbsDet (y i))) :=
          mul_le_mul_of_nonneg_left hC' (Real.exp_pos _).le
      _ = _ := by ring
  · intro t τ
    refine ⟨exp (∑ i, (s i + rho m i + t * rho m i) * ((dK K * m i * τ i : ℝ) : ℂ)), ?_, fun w g => ?_⟩
    · rw [Complex.norm_exp, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_mul_ofReal]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.re_mul_ofReal, hsre]
    · rw [h1 t w]
      exact flatTwist_blockSplitTorusElement_mul hB hL hm hH (hsec w).1 hs t τ g
end IsobaricSumTheory
end
end
