import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.ArchimedeanSeparation
import Gln.Functoriality.SmallRank.Assembly.TensorProducts.RankThreeRamanujan
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.ComplexParameters
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange.ArchimedeanSeparation
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction.Ar ArchimedeanWhittakerTheory.InfinityTypeSeparation
open BaseChangeAndInduction.UnitarityOfLifts (uu yy unitaryNormalisation_unitary f_eq)
variable {k : Fld} [NumberField k]
theorem re_sum (I : T.LocInf) {n : ℕ} (u : Cusp k (Fin n)) (hu : u.Unitary) (w : CP k) : ((u.parC w).map fun x => x.2.re).sum = 0 := by
  obtain ⟨ω, hω⟩ := u.exists_cc
  let y : ℂˣ := Units.mk0 2 two_ne_zero
  have a := ((I k n u).2 w).2.2.2 ω hω y
  have b := AutomorphicTensorProduct.ComplexGammaQuotient.cc_norm u hu hω (adelicDet (jC w (GeneralLinearGroup.scalar (Fin 1) y)))
  rw [a, LocalHarmonicAnalysis.Lr.G.norm_complexCharacter _ _ y.ne_zero] at b
  have e : ‖((y : ℂˣ) : ℂ)‖ = 2 := by simp [y]
  rw [e] at b
  have c : 2 * (((u.parC w).map fun x : ℤ × ℂ => x.2).sum).re = 0 := by
    by_contra h
    exact absurd b (by
      rcases lt_or_gt_of_ne h with h | h
      · exact (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) h).ne
      · exact (Real.one_lt_rpow (by norm_num) h).ne')
  have d : (((u.parC w).map fun x : ℤ × ℂ => x.2).sum).re = ((u.parC w).map fun x => x.2.re).sum := by
    rw [show (fun x : ℤ × ℂ => x.2.re) = Complex.reAddGroupHom ∘ (fun x : ℤ × ℂ => x.2) from rfl, ← Multiset.map_map, ← map_multiset_sum]
    rfl
  rw [← d]; linarith
theorem card_complexParameter (I : T.LocInf) {n : ℕ} (u : Cusp k (Fin n)) (w : CP k) : Multiset.card (u.parC w) = n := by
  obtain ⟨a, -, e, -⟩ := (((I k n u).2 w).1 (u.parC w)).2 rfl
  rw [e]; simp
theorem unit_of_par (I : T.LocInf) (ρ : CF k) (w : CP k) (h : ∀ x ∈ ρ.f.parC w, x.2.re = 0) : ρ.f.Unitary := by
  have e := f_eq ρ
  have e1 : ρ.f.parC w = ((uu ρ).parC w).map fun x => (x.1, x.2 + (yy ρ : ℂ)) := by
    conv_lhs => rw [e]
    exact complexParameter_twAbs₂ I _ _ w
  have h1 : ∀ x ∈ (uu ρ).parC w, x.2.re = -yy ρ := fun x m => by
    have := h _ (e1 ▸ Multiset.mem_map_of_mem (fun x : ℤ × ℂ => (x.1, x.2 + (yy ρ : ℂ))) m)
    simp at this
    linarith
  have h2 := re_sum I (uu ρ) (unitaryNormalisation_unitary ρ) w
  rw [Multiset.map_congr rfl h1, Multiset.map_const', Multiset.sum_replicate, card_complexParameter I] at h2
  have y0 : yy ρ = 0 := by
    have : (ρ.rk : ℝ) ≠ 0 := by exact_mod_cast ρ.2.ne'
    simpa [this] using h2
  rw [e, y0]
  simpa [AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_zero] using unitaryNormalisation_unitary ρ
def HasWeightZeroImaginaryExponent (A : Isob k) (w : CP k) : Prop := ∀ x ∈ complexPlaceParameters A w, x.1 = 0 ∧ x.2.re = 0
theorem unit_and_im0_of_wTen (In : AutomorphicTensorProduct.In) (M : TensorProductLocalParameters.StrongMultiplicityOnePair) [IsCMField k] {X Z B : Isob k} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (W : IsWeakTensorProduct₂ X Z B) {w : CP k}
    (hX : HasWeightZeroImaginaryExponent X w) (hZ : HasWeightZeroImaginaryExponent Z w) : AutomorphicTensorProduct.Unit B ∧ HasWeightZeroImaginaryExponent B w := by
  obtain ⟨e1, e2⟩ := inf_nu In M X Z B uX uZ W w
  have key : ∀ x ∈ complexPlaceParameters B w, x.1 = 0 ∧ x.2.re = 0 := fun x m => by
    have a : x.2 + (x.1 : ℂ) / 2 ∈ pz (complexPlaceParameters B w) := Multiset.mem_map.2 ⟨x, m, rfl⟩
    have b : x.2 - (x.1 : ℂ) / 2 ∈ antiholomorphicExponents (complexPlaceParameters B w) := Multiset.mem_map.2 ⟨x, m, rfl⟩
    rw [e1] at a
    rw [e2] at b
    have ra : (x.2 + (x.1 : ℂ) / 2).re = 0 := by
      obtain ⟨p, hp, a⟩ := Multiset.mem_bind.1 a
      obtain ⟨p', hp', e⟩ := Multiset.mem_map.1 a
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hp
      obtain ⟨y', hy', rfl⟩ := Multiset.mem_map.1 hp'
      rw [← e]
      simp [(hX y hy).1, (hX y hy).2, (hZ y' hy').1, (hZ y' hy').2]
    have rb : (x.2 - (x.1 : ℂ) / 2).re = 0 := by
      obtain ⟨p, hp, a⟩ := Multiset.mem_bind.1 b
      obtain ⟨p', hp', e⟩ := Multiset.mem_map.1 a
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hp
      obtain ⟨y', hy', rfl⟩ := Multiset.mem_map.1 hp'
      rw [← e]
      simp [(hX y hy).1, (hX y hy).2, (hZ y' hy').1, (hZ y' hy').2]
    simp only [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.intCast_re] at ra rb
    have l : (x.1 : ℝ) = 0 := by linarith
    exact ⟨by exact_mod_cast l, by linarith⟩
  exact ⟨fun ρ m => unit_of_par LocalHarmonicAnalysis.locAll.2.1 ρ w fun x hx => (key x (Multiset.mem_bind.2 ⟨ρ, m, hx⟩)).2, key⟩
variable [IsCMField k]
theorem pow_I (I : In) (M : TensorProductLocalParameters.StrongMultiplicityOnePair) (t : AutomorphicTensorProduct.T1) (hk : Base k) (A : Isob k) (uA : AutomorphicTensorProduct.Unit A) (w₀ : CP k) (pA : HasWeightZeroImaginaryExponent A w₀) (j : ℕ) :
    ∃ P, AutomorphicTensorProduct.Unit P ∧ HasWeightZeroImaginaryExponent P w₀ ∧ ∀ w, SphI A w → SphI A (cv w) → SphI P w ∧ ∀ α ∈ satI A w, α ^ (j + 1) ∈ satI P w := by
  induction j with
  | zero => exact ⟨A, uA, pA, fun w a _ => ⟨a, fun α m => by simpa using m⟩⟩
  | succ j ih =>
    obtain ⟨P, uP, pP, sP⟩ := ih
    obtain ⟨B, -, hs, -⟩ := t k P A hk uP uA
    have key : ∀ w, SphI A w → SphI A (cv w) → SphI B w ∧ satI B w = tens (satI P w) (satI A w) := fun w a b =>
      hs w (fun π m => (Multiset.mem_add.1 m).elim ((sP (cv w) b (by rwa [conjPlace_conjPlace₂])).1 π) (b π)) (sP w a b).1 a
    have W : IsWeakTensorProduct₂ P A B := by
      filter_upwards [sph_ev I A, (Function.Involutive.injective conjPlace_conjPlace₂).tendsto_cofinite.eventually (sph_ev I A)] with w a b
      exact (key w a b).2
    obtain ⟨uB, pB⟩ := unit_and_im0_of_wTen I M uP uA W pP pA
    refine ⟨B, uB, pB, fun w a b => ⟨(key w a b).1, fun α m => ?_⟩⟩
    rw [(key w a b).2, pow_succ]
    exact Multiset.mem_bind.2 ⟨_, (sP w a b).2 α m, Multiset.mem_map_of_mem _ m⟩
theorem norm_satI_eq_one_of_im0 (I : In) (M : TensorProductLocalParameters.StrongMultiplicityOnePair) (t : AutomorphicTensorProduct.T1) (hk : Base k) (A : Isob k) (uA : AutomorphicTensorProduct.Unit A) (w₀ : CP k) (pA : HasWeightZeroImaginaryExponent A w₀) (w : AutomorphicTensorProduct.Pl k)
    (a : SphI A w) (b : SphI A (cv w)) (α : ℂ) (m : α ∈ satI A w) : ‖α‖ = 1 := by
  have key : ∀ j : ℕ, ‖α‖ ^ (2 * j) < SymplecticTransfer.qv w ∧ ‖α⁻¹‖ ^ (2 * j) < SymplecticTransfer.qv w := fun j => by
    rcases j with _ | j
    · simpa using one_lt_q w
    obtain ⟨P, uP, -, sP⟩ := pow_I I M t hk A uA w₀ pA j
    obtain ⟨s, p⟩ := sP w a b
    obtain ⟨ρ, hρ, hm⟩ := Multiset.mem_bind.1 (p α m)
    have := ((I.exp k ρ.rk ρ.f w ρ.2 (uP ρ hρ)).1 (s ρ hρ)).1 _ hm
    rw [norm_pow, ← inv_pow, norm_pow, ← pow_mul, ← pow_mul, mul_comm (j + 1)] at this
    exact this
  have ne : α ≠ 0 := by
    obtain ⟨ρ, hρ, hm⟩ := Multiset.mem_bind.1 m
    exact CMBaseChange.sat_ne I ρ (a ρ hρ) hm
  have c := le_one_of_pow fun j => (key j).1
  have d := le_one_of_pow fun j => (key j).2
  rw [norm_inv] at d
  exact le_antisymm c ((inv_le_one₀ (norm_pos_iff.2 ne)).1 d)
theorem aux_statement_of_cm_statement (M : TotallyRealFunctoriality.MbX) : TensorProductLocalParameters.StrongMultiplicityOnePair := fun k _ n m ρ π e u l z e' u' l' z' a b hn hm uρ uπ h h' g =>
  ⟨1, one_ne_zero, (M k n m ρ π e u l z e' u' l' z' a b hn hm uρ uπ h h' g).trans (BaseChangeAndInduction.MeromorphicEq.of_eq fun s => by simp [TotallyRealFunctoriality.gP])⟩
end CMBaseChange.ArchimedeanSeparation
namespace CMBaseChange
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct ArchimedeanSeparation
theorem temperedness_from_infinite_place (C : AutomorphicTensorProduct.Core) (M : TotallyRealFunctoriality.MbX) (_H : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) : TotallyRealFunctoriality.TemperedOfInfinitePlace := fun k _ _ Bk π uπ ⟨φ, hφ⟩ => by
  have I := C.gl
  have uπ' : AutomorphicTensorProduct.Unit ({π} : Isob k) := unit_one.2 uπ
  let w : CP k := ⟨_, IsTotallyComplex.isComplex (InfinitePlace.mk φ)⟩
  have p0 : HasWeightZeroImaginaryExponent ({π} : Isob k) w := fun x hx => by
    have hx' : x ∈ π.f.parC w := by simpa [BaseChangeAndInduction.Ar.complexPlaceParameters] using hx
    have hr : ¬ (InfinitePlace.mk φ).IsReal := InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)
    by_cases e : φ = (InfinitePlace.mk φ).embedding
    · refine hφ x ?_
      rw [Cusp.parameterAtEmbedding, dif_neg hr, if_pos e]
      exact hx'
    · have := hφ (-x.1, x.2) (by
        rw [Cusp.parameterAtEmbedding, dif_neg hr, if_neg e]
        exact Multiset.mem_map_of_mem (fun a : ℤ × ℂ => (-a.1, a.2)) hx')
      simpa using this
  filter_upwards [sph_ev I ({π} : Isob k), (Function.Involutive.injective conjPlace_conjPlace₂).tendsto_cofinite.eventually (sph_ev I ({π} : Isob k))] with v a b
  exact ⟨a, fun α m => norm_satI_eq_one_of_im0 I (aux_statement_of_cm_statement M) (finalT1 C) Bk _ uπ' w p0 v a b α m⟩
end CMBaseChange
