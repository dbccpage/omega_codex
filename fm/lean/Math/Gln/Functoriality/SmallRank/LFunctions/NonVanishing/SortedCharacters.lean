import Gln.Functoriality.SmallRank.LFunctions.NonVanishing.ShiftedFunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.AsaiProductBound
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.LocalCharacters
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.IrreducibleSupportProducts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction AutomorphicTensorProduct UnitaryConverseTheorem.N UnitaryConverseTheorem.TwistChoiceAlgebra
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open UnitaryLift (V Ov cO cP chosenPlaceAbove₂ Split residueCardAbove invAsaiLValueAtOne yV zc RealSubfieldPlacesOutside ZZ ofIsobaricDatum)
theorem sort_ex {α : Type} (M : Multiset α) (f : α → ℝ) {n : ℕ} (h : M.card = n) :
    ∃ e : Fin n → α, Finset.univ.val.map e = M ∧ Antitone fun i => f (e i) := by
  obtain ⟨l, hl⟩ := Quot.exists_rep M
  have : l.length = n := by rw [← h, ← hl]; rfl
  subst this
  refine ⟨l.get ∘ Tuple.sort (fun i => -f (l.get i)), ?_, fun i j hij => ?_⟩
  · rw [← Multiset.map_map, Multiset.map_univ_val_equiv, Fin.univ_val_map, List.ofFn_get]; exact hl
  · have := Tuple.monotone_sort (fun i => -f (l.get i)) hij
    simpa using this
variable {k : Fld} [NumberField k] {n : ℕ} {S : Finset (AutomorphicTensorProduct.Pl k)}
def sN (Y : Multiset (CF k × ℝ)) (w : AutomorphicTensorProduct.Pl k) : Multiset ℂ :=
  Y.bind fun p => (sat (p.1.f.loc w)).map (· * (SymplecticTransfer.qv w : ℂ) ^ (-(p.2 : ℂ)))
def IsUnitarySphericalShiftedFamily (Y : Multiset (CF k × ℝ)) (S : Finset (AutomorphicTensorProduct.Pl k)) : Prop :=
  ∀ p ∈ Y, p.1.f.Unitary ∧ 0 ≤ p.2 ∧ p.2 < 1 / 2 ∧ ∀ v ∉ S, (p.1.f.loc v).Sph
structure SortedCharacterDatum (Y : Multiset (CF k × ℝ)) (S : Finset (AutomorphicTensorProduct.Pl k)) (n : ℕ) where
  e : SymplecticTransfer.Pf k S → Fin n → ℂ × Bool
  Z : SymplecticTransfer.Pf k S → Multiset ℂ
  he : ∀ v, Finset.univ.val.map (e v) = (Z v).map (·, false) + (Z v).map (·, true)
  an : ∀ v, Antitone fun i => (e v i).1.re
  bd : ∀ v i, -1 / 2 < (e v i).1.re ∧ (e v i).1.re < 1
  ne : ∀ v, Z v ≠ 0
  su : ∀ v : SymplecticTransfer.Pf k S, (Y.bind fun π => (supp (localComponentClass π.1.f v.1)).map (tw (nu _ (π.2 : ℂ)))) = (Z v).map fun z => BaseChangeAndInduction.ch (nu _ z)
  sa : ∀ v : SymplecticTransfer.Pf k S, sN Y v.1 = (Z v).map fun z => (SymplecticTransfer.qv v.1 : ℂ) ^ (-z)
theorem nonempty_sortedCharacterDatum (I : In) {Y : Multiset (CF k × ℝ)} (h : IsUnitarySphericalShiftedFamily Y S) (hn : 1 ≤ n) (hr : 2 * (Y.map fun p => p.1.rk).sum = n) :
    Nonempty (SortedCharacterDatum Y S n) := by
  have ex : ∀ (v : SymplecticTransfer.Pf k S) (p : CF k × ℝ), ∃ Z : Multiset ℂ, p ∈ Y →
      sat (p.1.f.loc v.1) = Z.map (fun z => (SymplecticTransfer.qv v.1 : ℂ) ^ (-z)) ∧
      supp (localComponentClass p.1.f v.1) = Z.map (fun z => BaseChangeAndInduction.ch (nu _ z)) ∧ (∀ z ∈ Z, |z.re| < 1 / 2) ∧ Z.card = p.1.rk := fun v p => by
    by_cases m : p ∈ Y
    · obtain ⟨u, -, -, s⟩ := h p m
      obtain ⟨Z, a, b, c⟩ := BaseChangeAndInduction.UnitarityOfLifts.exists_satake_exponents_lt_half I.glob I.exp p.1.f p.1.2 u v.1 (s v.1 v.2)
      obtain ⟨⟨α, -, e⟩, -⟩ := (I.glob k _ p.1.f v.1 p.1.2).2.2.2.2.2.2.2.2.2.1 (s v.1 v.2)
      refine ⟨Z, fun _ => ⟨a, b, c, ?_⟩⟩
      have := congrArg Multiset.card (a.symm.trans e)
      simpa [ms] using this
    · exact ⟨0, fun c => absurd c m⟩
  choose Z hZ using ex
  let W : SymplecticTransfer.Pf k S → Multiset ℂ := fun v => Y.bind fun p => (Z v p).map (· + (p.2 : ℂ))
  have cW : ∀ v, 2 * (W v).card = n := fun v => by
    rw [← hr, Multiset.card_bind]
    congr 2
    exact Multiset.map_congr rfl fun p m => by simp [(hZ v p m).2.2.2]
  have bW : ∀ v, ∀ z ∈ W v, -1 / 2 < z.re ∧ z.re < 1 := fun v z m => by
    obtain ⟨p, mp, m⟩ := Multiset.mem_bind.1 m
    obtain ⟨y, my, rfl⟩ := Multiset.mem_map.1 m
    have := abs_lt.1 ((hZ v p mp).2.2.1 y my)
    have := h p mp
    simp only [Complex.add_re, Complex.ofReal_re]
    constructor <;> linarith [this.2.1, this.2.2.1]
  choose e he an using fun v => sort_ex ((W v).map (·, false) + (W v).map (·, true)) (fun a => a.1.re) (n := n)
    (by rw [Multiset.card_add, Multiset.card_map, Multiset.card_map, ← cW v]; ring)
  refine ⟨⟨e, W, he, an, fun v i => ?_, fun v z => ?_, fun v => ?_, fun v => ?_⟩⟩
  · have m : e v i ∈ (W v).map (·, false) + (W v).map (·, true) := he v ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    rcases Multiset.mem_add.1 m with m | m <;> obtain ⟨z, mz, ez⟩ := Multiset.mem_map.1 m <;> rw [← ez] <;> exact bW v z mz
  · have := cW v
    rw [z, Multiset.card_zero] at this
    omega
  · simp only [W, Multiset.map_bind]
    refine Multiset.bind_congr fun p m => ?_
    rw [(hZ v p m).2.1, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp, twist_charClass]
    rw [← BaseChangeAndInduction.nu_add, add_comm]
  · simp only [W, sN, Multiset.map_bind]
    refine Multiset.bind_congr fun p m => ?_
    rw [(hZ v p m).1, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp]
    rw [neg_add, Complex.cpow_add _ _ (UnitaryConverseTheorem.N.B.q_ne _)]
variable [IsCMField k] {Y : Multiset (CF k × ℝ)} (L : SortedCharacterDatum Y S n) (μ : Bool → Hecke k)
def cL (v : SymplecticTransfer.Pf k S) (i : Fin n) : Chr (ptV k v.1) := nu _ ((L.e v i).1.im * Complex.I) * lch (μ (L.e v i).2) v.1
theorem cL_cont (v i) : Continuous (cL L μ v i) := (E.continuous_normQuasicharacter (x := ptV k v.1) _).mul (BaseChangeAndInduction.continuous_heckeChar_localChar _ v.1)
theorem cL_norm (hu : ∀ b, UH (μ b)) (v i x) : ‖(cL L μ v i x : ℂ)‖ = 1 := by
  rw [cL, MonoidHom.mul_apply, Units.val_mul, norm_mul, norm_localCharacter_eq_one (hu _), UnitaryConverseTheorem.N.B.nu_norm (by simp), mul_one]
def dat (hu : ∀ b, UH (μ b)) : AutomorphicTensorProduct.Datum S n 1 where
  fam v := unitaryCharFamily v.1 (cL L μ v) (cL_cont L μ v) (cL_norm L μ hu v)
  z v i := ((L.e v i).1.re : ℂ)
  lang v := L.an v
  bd v i := by
    have := L.bd v i
    rw [Complex.ofReal_re, abs_le]; constructor <;> linarith [this.1, this.2]
  unr := (Subtype.val_injective.tendsto_cofinite.eventually ((LocalCoefficients.BaseChangeRankOne.unr_ae (μ false)).and (LocalCoefficients.BaseChangeRankOne.unr_ae (μ true)))).mono
    fun v hv => unitaryCharFamily_unr _ _ _ _ fun i x d => by
      have a := normChar_eq_one_of_norm_eq_one (x := ptV k v.1) (u := x) d ((L.e v i).1.im * Complex.I)
      have b : lch (μ (L.e v i).2) v.1 x = 1 := by
        cases (L.e v i).2
        exacts [hv.1 x d, hv.2 x d]
      exact (MonoidHom.mul_apply _ _ _).trans ((congrArg₂ (· * ·) a b).trans (one_mul 1))
variable (hu : ∀ b, UH (μ b))
theorem characterDatum_condition : IsUnitaryCharacterDatum (zero (dat L μ hu)) (cL L μ) := fun v => ⟨rfl, Function.injective_id, unitaryCharFamily_π v.1 (cL L μ v) (cL_cont L μ v) (cL_norm L μ hu v)⟩
theorem dat_low : CyclicBaseChange.ExponentsAboveNegHalf (ofIsobaricDatum (dat L μ hu)) := fun v i => (L.bd v i).1
theorem nu_cL (v i) : nu _ (blockShift (dat L μ hu) v i) * cL L μ v i = lch (μ (L.e v i).2) v.1 * nu _ (L.e v i).1 := by
  have e : blockShift (dat L μ hu) v i = ((L.e v i).1.re : ℂ) := rfl
  conv_rhs => rw [← Complex.re_add_im (L.e v i).1, BaseChangeAndInduction.nu_add]
  rw [e, cL]
  exact MonoidHom.ext fun u => by simp only [MonoidHom.mul_apply]; rw [← mul_assoc, mul_comm]
def un (χ : Hecke k) (w : AutomorphicTensorProduct.Pl k) : ℂ := (lch χ w (SymplecticTransfer.unif w) : ℂ)
theorem y_eq {v : RealSubfieldPlacesOutside S} {x : ZZ ((ofIsobaricDatum (dat L μ hu)).F v)} (hx : UnitaryLift.IsSat ((ofIsobaricDatum (dat L μ hu)).F v) x) (s : ℂ) (w : Ov v.1)
    (a : Fin n) : yV ((ofIsobaricDatum (dat L μ hu)).F v) x (fun j => (ofIsobaricDatum (dat L μ hu)).Z v j + s) w a =
      (SymplecticTransfer.qv w.1 : ℂ) ^ (-(L.e (v.pf w) a).1) * (un (μ (L.e (v.pf w) a).2) w.1 * (SymplecticTransfer.qv w.1 : ℂ) ^ (-s)) := by
  have h1 := sat_eq (characterDatum_condition L μ hu) (w := v.pf w) (hx w) a
  show zc x w a * (SymplecticTransfer.qv w.1 : ℂ) ^ (-(((L.e (v.pf w) a).1.re : ℂ) + s)) = _
  have h2 : zc x w a = (SymplecticTransfer.qv w.1 : ℂ) ^ (-((L.e (v.pf w) a).1.im * Complex.I)) * un (μ (L.e (v.pf w) a).2) w.1 := by
    refine h1.trans ?_
    rw [cL, MonoidHom.mul_apply, Units.val_mul]
    exact congrArg (· * _) (QuadraticCharacterInduction.nu_unif (x := ptV k w.1) _)
  rw [h2]
  conv_rhs => rw [← Complex.re_add_im (L.e (v.pf w) a).1]
  rw [neg_add, neg_add, Complex.cpow_add _ _ (UnitaryConverseTheorem.N.B.q_ne _), Complex.cpow_add _ _ (UnitaryConverseTheorem.N.B.q_ne _)]
  ring
theorem unr_dat {w : SymplecticTransfer.Pf k S} (h : ((dat L μ hu).fam w).Unr) (b : Bool) : (μ b).Unr w.1 := fun u d => by
  obtain ⟨z, mz⟩ := Multiset.exists_mem_of_ne_zero (L.ne w)
  have m : (z, b) ∈ Finset.univ.val.map (L.e w) := by
    rw [L.he w]
    cases b
    exacts [Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ mz)), Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ mz))]
  obtain ⟨a, -, ea⟩ := Multiset.mem_map.1 m
  let g : GL ((TemperedForms.trivialBlocks n).B a) (AdelicSymplecticBasics.Fv k w.1) :=
    ⟨diagonal fun _ => u.val, diagonal fun _ => (u⁻¹).val, by simp, by simp⟩
  have hd : g.val.det = u.val := (det_unique _).trans (diagonal_apply_eq _ _)
  have hg : g ∈ SymplecticTransfer.IntegralGLSubgroup w.1 _ := SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun i j => by
    rw [Subsingleton.elim i j]; exact (congrArg _ (diagonal_apply_eq _ _)).trans_le d.le, (congrArg _ hd).trans d⟩
  have e1 := h.2 a g hg
  have e3 := characterDatum_apply (characterDatum_condition L μ hu) w a g u hd (1 : ℂ)
  have e4 : (1 : ℂ) = (cL L μ w a u : ℂ) • (1 : ℂ) := (LinearMap.congr_fun e1 (1 : ℂ)).symm.trans e3
  have a1 := normChar_eq_one_of_norm_eq_one (x := ptV k w.1) (u := u) d ((L.e w a).1.im * Complex.I)
  rw [cL, MonoidHom.mul_apply, a1, one_mul, ea, smul_eq_mul, mul_one] at e4
  exact Units.ext e4.symm
end CyclicBaseChange.IrreducibleSupportProducts
