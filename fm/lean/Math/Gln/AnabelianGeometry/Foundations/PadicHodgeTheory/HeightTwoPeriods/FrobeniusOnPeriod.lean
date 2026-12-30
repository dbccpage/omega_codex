import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.HeightTwoPeriods.PeriodInjective
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

section RB
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K]

theorem map_finsum_of_injective₂ {X Y ι : Type} [AddCommMonoid X] [AddCommMonoid Y] (φ : X →+ Y) (hφ : Function.Injective φ)
    (g : ι → X) : φ (∑ᶠ i, g i) = ∑ᶠ i, φ (g i) := by
  by_cases h : (Function.support g).Finite
  · exact φ.map_finsum h
  · have hs : Function.support (fun i => φ (g i)) = Function.support g := by
      ext i
      simp only [Function.mem_support, ne_eq, map_eq_zero_iff φ hφ]
    have h' : ¬ (Function.support (fun i => φ (g i))).Finite := by rwa [hs]
    rw [finsum_of_infinite_support h, finsum_of_infinite_support h', map_zero]

def PolarGapDataRestrict (D : PolarGapData r O) (O₀ : Subring O) (h : ∀ p j i, D.a p j i ∈ O₀) : PolarGapData r O₀ where
  Γ := D.Γ
  a := fun p j i => ⟨D.a p j i, h p j i⟩
  ec := fun p => by
    refine ⟨fun hp => ?_, Subtype.ext (D.ec p).2.1, fun p' hp' hp => ?_, fun j i => (D.ec p).2.2.2 j i⟩
    · funext j i
      apply Subtype.ext
      show D.a p j i = 0
      rw [(D.ec p).1 hp]; rfl
    · apply Subtype.ext
      have e := (D.ec p).2.2.1 p' hp' hp
      simp only [po] at e ⊢
      rw [e]
      split_ifs <;> rfl
  ml := fun p p' f hf j n => by
    have e := map_finsum_of_injective₂ (ι := ℤ) (O₀.subtype : O₀ →+* O).toAddMonoidHom Subtype.val_injective
    have e' := map_finsum_of_injective₂ (ι := PolarIndex r) (O₀.subtype : O₀ →+* O).toAddMonoidHom Subtype.val_injective
    have hF := D.ml p p' (fun j n => (f j n : O)) (fun j n => by
      show (f j n : O) = _
      rw [hf j n]
      exact (e _).trans (finsum_congr fun i => by simp)) j n
    apply Subtype.ext
    refine (e' _).trans ((finsum_congr fun s => ?_).trans (hF.trans ?_))
    · simp [po]
    · split_ifs <;> simp
  rs := fun p p' => by
    have e := map_finsum_of_injective₂ (ι := ℤ) (O₀.subtype : O₀ →+* O).toAddMonoidHom Subtype.val_injective
    apply Subtype.ext
    have h0 := D.rs p p'
    simp only [Subring.coe_zero]
    rw [← h0, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun j _ => (e _).trans (finsum_congr fun i => by simp)

def CoverRestrictCoefficients {D : PolarGapData r O} (O₀ : Subring O) (h : ∀ p j i, D.a p j i ∈ O₀) (C : PolarGapLaurentChart D S K) :
    PolarGapLaurentChart (PolarGapDataRestrict D O₀ h) S K where
  toLr := C.toLr
  toCe := C.toCe
  ι := C.ι.comp O₀.subtype
  io := fun c => C.io c
  ft := fun x => C.ft x

end RB

theorem norm_map_pow_sub_pow_le_of_isApproximateHom {T : Type} [NormedCommRing T] [IsUltrametricDist T] (_h1 : ‖(1 : T)‖ ≤ 1) {l : ℕ} [Fact l.Prime]
    {s : ℂ_[l] → T} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hN : IsApproximateHom s ρ) (z : ℂ_[l]) (hz : ‖z‖ ≤ 1) :
    ∀ n, ‖s (z ^ n) - s z ^ n‖ ≤ ρ := by
  have hsz : ‖s z‖ ≤ 1 := ((hN.2 z z hz hz).1).trans (max_le hz hρ1)
  intro n
  induction n with
  | zero => simpa using hN.1
  | succ n ih =>
    have hzn : ‖z ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
    have e : s (z ^ (n + 1)) - s z ^ (n + 1) = (s (z ^ n * z) - s (z ^ n) * s z) + (s (z ^ n) - s z ^ n) * s z := by
      rw [pow_succ, pow_succ]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hN.2 _ _ hzn hz).2.2 ?_)
    exact (norm_mul_le _ _).trans ((mul_le_mul ih hsz (norm_nonneg _) hρ0).trans (by simp))


theorem frobenius_polar_log_eq_smul {K KT T O : Type} [NormedCommRing K] [NormedCommRing KT] [NormedCommRing T] [NormedCommRing O]
    {l r : ℕ} {D : PolarGapData r O} (C : Ce K) (CT : PolarGapLaurentChart D T KT) (ψT : C.Z l →+ CT.toCe.Z l) (τφ : CT.toCe.Z l →+ CT.toCe.Z l)
    (φ : T →+* T) (Ψφ : KT →+* KT) (LT : CT.toCe.Q → KT) (hupφ : ∀ x j i, CT.co (Ψφ x) j i = φ (CT.co x j i))
    (hLg : ∀ y, Ψφ (LT (CT.toCe.at y 0)) = LT (CT.toCe.at (τφ y) 0)) (c : ℤ)
    (hkey : τφ.comp ψT = ψT.comp (c • AddMonoidHom.id (C.Z l))) (p : PolarIndex r) (y : C.Z l) :
    φ (po (CT.co (LT (CT.toCe.at (ψT y) 0))) p) = po (CT.co (LT (CT.toCe.at (ψT (c • y)) 0))) p := by
  have e1 : τφ (ψT y) = ψT (c • y) := by
    have e0 := DFunLike.congr_fun hkey y
    simpa using e0
  rw [← e1, ← hLg]
  simp only [po, hupφ]

section CO
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {k : FinitePadicSubfield l} {O K R K' : Type} [NormedCommRing O] [NormedCommRing K]
  [NormedCommRing R] [NormedCommRing K'] {D : PolarGapData r O}

theorem exists_period_mem_frobenius_eq_smul (hN1 : N1) (hN3 : N3) (hL2 : L2) (hL3 : L3) (hW2 : W2) {ρ : ℝ} {f : ℕ} (P : HeightTwoPeriodRing k ρ f R)
    (C : PolarGapLaurentChart D ℂ_[l] K) (C' : PolarGapLaurentChart D R K') (ψ : C.toCe.Z l →+ C'.toCe.Z l) (hψ : C.LiftsCoefficientMap C' P.s ρ ψ)
    (L' : C'.toCe.Q → K') (hLo' : C'.toCe.Lo l L') (hι : ∀ c, C'.ι c ∈ P.R₀)
    (hιφ0 : ∀ c, P.φ ⟨C'.ι c, hι c⟩ = ⟨C'.ι c, hι c⟩) (hsι : ∀ c, ‖c‖ ≤ 1 → ‖P.s (C.ι c) - C'.ι c‖ ≤ ρ) (ε : ℤˣ)
    (hLf : C.LiftsCoefficientMap C (fun z => z ^ l ^ 2) ρ (((ε : ℤ) * l) • AddMonoidHom.id (C.toCe.Z l))) (lg : C.toCe.Z l →+ R)
    (hlg : ∀ y, lg y = po (C'.co (L' (C'.toCe.at (ψ y) 0))) (0, 0)) (x : C.toCe.Z l) :
    ∃ h : lg x ∈ P.R₀, P.φ ⟨_, h⟩ = (ε : ℤ) • l • (⟨_, h⟩ : P.R₀) := by
  have : IsUltrametricDist ℂ_[l] := C.ul.1
  have : IsUltrametricDist R := P.ul.1.1
  obtain ⟨hρ0, hρ1, hlρ, hlC, hlR, -⟩ := heightTwoPeriodRing_norm_bounds P
  have hl := (Fact.out : l.Prime)
  have hT : IsClosed (P.R₀ : Set R) := P.ul.2.2.2.2.2.1
  have hN : IsApproximateHom P.s ρ := P.ul.2.2.2.2.2.2.1
  let ιT : O →+* P.R₀ := C'.ι.codRestrict P.R₀ hι
  have hιφ : ∀ c, P.φ (ιT c) = ιT c := hιφ0
  have hs : ∀ z, ‖z‖ ≤ 1 → P.s z ∈ P.R₀ := fun z hz => (P.li z hz).2.2.1
  obtain ⟨CT, -, hCTι⟩ := hL2 r O P.R₀ (CoeffSubringSeries C' P.R₀ hT) D (CoeffSubringLaurentRing C' P.R₀ hT) ιT fun c => C'.io c
  have : IsUltrametricDist P.R₀ := CT.ul.1
  have hlT : ‖(l : P.R₀)‖ < 1 := by
    have e : ((l : P.R₀) : R) = l := map_natCast P.R₀.subtype l
    show ‖((l : P.R₀) : R)‖ < 1
    rw [e]; exact hlR
  have hNT := isApproximateHom_unitBallRestriction P.R₀ P.s hs hN
  have hsιT : ∀ c, ‖c‖ ≤ 1 → ‖UnitBallRestriction P.R₀ P.s hs (C.ι c) - CT.ι c‖ ≤ ρ := by
    intro c hc
    have h1 : ‖C.ι c‖ ≤ 1 := (C.io c).trans hc
    rw [hCTι]
    show ‖((UnitBallRestriction P.R₀ P.s hs (C.ι c) : R) - (ιT c : R))‖ ≤ ρ
    rw [coe_unitBallRestriction P.R₀ P.s hs h1]
    exact hsι c hc
  obtain ⟨ψT, hψT, huT⟩ := hW2 l r O ℂ_[l] K P.R₀ (CoeffSubringSeries C' P.R₀ hT) D C CT (UnitBallRestriction P.R₀ P.s hs) ρ
    Fact.out hlC hlT hρ0 hρ1 hNT hsιT
  have hlKT : ‖(l : CoeffSubringSeries C' P.R₀ hT)‖ < 1 := norm_natCast_lt_one_of_Lr CT.toLr hlT
  have hlK' : ‖(l : K')‖ < 1 := norm_natCast_lt_one_of_Lr C'.toLr hlR
  obtain ⟨Ψ, τ, hup, -, hLfτ, hLog⟩ := contracting_ringHom_acts_on_cover CT C' P.R₀.subtype (fun x => le_rfl)
    (fun c => by rw [hCTι]; rfl) hlKT hlK'
  have hup' : ∀ x j i, C'.co (Ψ x) j i = (CT.co x j i : R) := hup
  have hcomp := lifts_comp₂ hN1 C CT C' (UnitBallRestriction P.R₀ P.s hs) P.R₀.subtype hρ0 hρ1 hNT
    (nearHom_of_ringHom P.R₀.subtype (fun x => le_rfl) hρ0.le) ψT τ hψT (hLfτ ρ hρ0.le hρ1)
  have hcomp' := lifts_congr_of_close C C' (P.R₀.subtype ∘ UnitBallRestriction P.R₀ P.s hs) P.s (fun c hc => by
    show ‖(UnitBallRestriction P.R₀ P.s hs c : R) - P.s c‖ ≤ ρ
    rw [coe_unitBallRestriction P.R₀ P.s hs hc, sub_self, norm_zero]; exact hρ0.le) _ hcomp
  obtain ⟨ψ0, -, hu⟩ := hW2 l r O ℂ_[l] K R K' D C C' P.s ρ Fact.out hlC hlR hρ0 hρ1 hN hsι
  have heq : τ.comp ψT = ψ := (hu _ hcomp').trans (hu _ hψ).symm
  have hlk : (l : k.1) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hinvR : P.al ((l : k.1)⁻¹) ∈ P.R₀ := by
    have hq : ((l : k.1)⁻¹) = algebraMap ℚ_[l] k.1 ((l : ℚ_[l])⁻¹) := by rw [map_inv₀, map_natCast]
    exact ((P.cs _).2.2.2.2.2 (Or.inr ⟨_, hq⟩)).1
  have hlt : (l : R) * P.al ((l : k.1)⁻¹) = 1 := by
    rw [← map_natCast P.al l, ← map_mul, mul_inv_cancel₀ hlk, map_one]
  have hnl : ∀ y : R, ‖(l : R) * y‖ = ‖y‖ / l := by
    intro y
    rw [← map_natCast P.al l, (P.cs _).2.2.1 y]
    have e : (((l : k.1) : ℂ_[l])) = (l : ℂ_[l]) := by push_cast; rfl
    rw [e, PadicSections.G.CyclotomicUniformizerNorm.norm_l]
    field_simp
  have hQl' : C'.toCe.IsScaledPrimeInvertible l := ql_of_norm_natCast_mul hL3 C' hl _ hlt hnl
  have hQlT : CT.toCe.IsScaledPrimeInvertible l := ql_of_norm_natCast_mul hL3 CT hl ⟨_, hinvR⟩ (Subtype.ext (by push_cast; exact hlt))
    (fun y => by show ‖((l : P.R₀) : R) * (y : R)‖ = ‖(y : R)‖ / l; push_cast; exact hnl y)
  obtain ⟨-, -, LT, hLoT, -⟩ := hN3 l _ CT.toCe hQlT
  have hLg := hLog hQlT hQl' LT L' hLoT hLo'
  let v : C.toCe.Z l → P.R₀ := fun y => po (CT.co (LT (CT.toCe.at (ψT y) 0))) (0, 0)
  have hv : ∀ y, lg y = (v y : R) := by
    intro y
    rw [hlg, ← heq]
    show po (C'.co (L' (C'.toCe.at (τ (ψT y)) 0))) (0, 0) = _
    rw [show L' (C'.toCe.at (τ (ψT y)) 0) = Ψ (LT (CT.toCe.at (ψT y) 0)) from (hLg (ψT y)).symm]
    simp only [po]
    rw [hup']
    rfl
  have hφn : ∀ y : P.R₀, ‖P.φ y‖ ≤ ‖y‖ := fun y => (P.nm.2 y).1
  obtain ⟨Ψφ, τφ, hupφ, -, hLfφ, hLogφ⟩ := contracting_ringHom_acts_on_cover CT CT P.φ hφn (fun c => by rw [hCTι]; exact hιφ c) hlKT hlKT
  have hupφ' : ∀ x j i, CT.co (Ψφ x) j i = P.φ (CT.co x j i) := hupφ
  have hLgφ := hLogφ hQlT hQlT LT LT hLoT hLoT
  have h1T : ‖(1 : P.R₀)‖ ≤ 1 := CT.ul.2.2
  have hNφ : IsApproximateHom P.φ ρ := nearHom_of_ringHom P.φ hφn hρ0.le
  have hNq : IsApproximateHom (fun z : ℂ_[l] => z ^ l ^ 2) ρ := isApproximateHom_pow_prime_pow₂ hl hρ0.le hlρ
  have hA := lifts_comp₂ hN1 C CT CT (UnitBallRestriction P.R₀ P.s hs) P.φ hρ0 hρ1 hNT hNφ ψT τφ hψT (hLfφ ρ hρ0.le hρ1)
  have hB := lifts_comp₂ hN1 C C CT (fun z : ℂ_[l] => z ^ l ^ 2) (UnitBallRestriction P.R₀ P.s hs) hρ0 hρ1 hNq hNT
    (((ε : ℤ) * l) • AddMonoidHom.id (C.toCe.Z l)) ψT hLf hψT
  have hB' := lifts_congr_of_close C CT (UnitBallRestriction P.R₀ P.s hs ∘ fun z : ℂ_[l] => z ^ l ^ 2)
    (P.φ ∘ UnitBallRestriction P.R₀ P.s hs) (fun c hc => by
      have e1 : P.φ (UnitBallRestriction P.R₀ P.s hs c) = UnitBallRestriction P.R₀ P.s hs c ^ l ^ 2 := by
        obtain ⟨h, he⟩ := (P.li c hc).2.2
        have e0 : UnitBallRestriction P.R₀ P.s hs c = ⟨P.s c, h⟩ := Subtype.ext (coe_unitBallRestriction _ _ hs hc)
        rw [e0]; exact Subtype.ext (by rw [he, SubmonoidClass.coe_pow])
      show ‖UnitBallRestriction P.R₀ P.s hs (c ^ l ^ 2) - P.φ (UnitBallRestriction P.R₀ P.s hs c)‖ ≤ ρ
      rw [e1]; exact norm_map_pow_sub_pow_le_of_isApproximateHom h1T hρ0.le hρ1.le hNT c hc _) _ hB
  have hNφs : IsApproximateHom (P.φ ∘ UnitBallRestriction P.R₀ P.s hs) ρ := nearHom_comp h1T hρ1.le hNT hNφ
  have hsιφ : ∀ c, ‖c‖ ≤ 1 → ‖(P.φ ∘ UnitBallRestriction P.R₀ P.s hs) (C.ι c) - CT.ι c‖ ≤ ρ := fun c hc => by
    have e : (P.φ ∘ UnitBallRestriction P.R₀ P.s hs) (C.ι c) - CT.ι c =
        P.φ (UnitBallRestriction P.R₀ P.s hs (C.ι c) - CT.ι c) := by
      rw [map_sub, hCTι, hιφ]; rfl
    rw [e]; exact (hφn _).trans (hsιT c hc)
  obtain ⟨ψ1, -, hu1⟩ := hW2 l r O ℂ_[l] K P.R₀ _ D C CT (P.φ ∘ UnitBallRestriction P.R₀ P.s hs) ρ Fact.out hlC hlT
    hρ0 hρ1 hNφs hsιφ
  have hkey : τφ.comp ψT = ψT.comp (((ε : ℤ) * l) • AddMonoidHom.id (C.toCe.Z l)) :=
    (hu1 _ hA).trans (hu1 _ hB').symm
  have hφv : ∀ y, P.φ (v y) = v (((ε : ℤ) * l) • y) := fun y =>
    frobenius_polar_log_eq_smul C.toCe CT ψT τφ P.φ Ψφ LT hupφ' hLgφ _ hkey (0, 0) y
  have hvs : ∀ y, v (((ε : ℤ) * l) • y) = ((ε : ℤ) * l) • v y := by
    intro y
    apply Subtype.ext
    rw [← hv, map_zsmul, hv]
    rfl
  have hmem : lg x ∈ P.R₀ := by rw [hv x]; exact (v x).2
  refine ⟨hmem, ?_⟩
  have e : (⟨_, hmem⟩ : P.R₀) = v x := Subtype.ext (hv x)
  rw [e, hφv, hvs, mul_smul, natCast_zsmul]


end CO

end PadicSections.G.LocalCurveModels
