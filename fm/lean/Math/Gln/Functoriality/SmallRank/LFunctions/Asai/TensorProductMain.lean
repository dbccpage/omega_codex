import Gln.Functoriality.SmallRank.LFunctions.Asai.TemperedProducts
import Gln.Functoriality.SmallRank.LFunctions.Asai.RankinSelbergPoleOrder
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement02
import Gln.Functoriality.SmallRank.LFunctions.Asai.SymmetricSquareMultisets
import Gln.Functoriality.SmallRank.LFunctions.Asai.WeilDeligneTensorSquare
import Gln.Functoriality.SmallRank.LFunctions.Asai.GlobalIdentity
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.CharacterParameters
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GlobalStatement
import Gln.Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.WeightZero
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Gln.Functoriality.SmallRank.LFunctions.SatoTate.ParameterWeights
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.LFunctions.Asai.FamilyIntegral
import Gln.Functoriality.SmallRank.LFunctions.Asai.SphericalHeckeEigenfunctions
import Gln.Functoriality.SmallRank.LFunctions.ExteriorSquare.LittlewoodCombinatorics
import Gln.Functoriality.SmallRank.LFunctions.Asai.PoleTheorem
import Gln.Functoriality.SmallRank.LFunctions.Asai.OrderCaseAnalysis
import Gln.Functoriality.SmallRank.LFunctions.Asai.HeckeCharacterExtension
import Gln.Functoriality.SmallRank.LFunctions.Asai.DirichletMeans
import Gln.Functoriality.SmallRank.LFunctions.Asai.RamifiedQuadraticBaseChange
import Gln.Functoriality.SmallRank.LFunctions.Asai.FirstCoefficientMeans
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SplitMultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.Assembly.CMFields.Main
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.A
namespace TemperedFormProduct
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL
open ArtinSatoTate (sa saI pr PlaceNorm₂)
theorem multiset_bind_bind_map_comm {α β : Type} (f : ℂ → ℂ → ℂ) (A : Multiset α) (B : Multiset β) (s : α → Multiset ℂ) (t : β → Multiset ℂ) :
    ((A.bind s).bind fun x => (B.bind t).map (f x)) = A.bind fun a => B.bind fun b => (s a).bind fun x => (t b).map (f x) := by
  rw [Multiset.bind_assoc]
  refine Multiset.bind_congr fun a _ => ?_
  simp only [Multiset.map_bind]
  exact Multiset.bind_bind _ _
theorem tens_card (s t : Multiset ℂ) : Multiset.card (AutomorphicTensorProduct.tens s t) = Multiset.card s * Multiset.card t := by
  simp [AutomorphicTensorProduct.tens, Multiset.card_bind, Multiset.map_const', Multiset.sum_replicate]
theorem tens_sum (s t : Multiset ℂ) : (AutomorphicTensorProduct.tens s t).sum = s.sum * t.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [AutomorphicTensorProduct.tens]
  | cons x s ih =>
    have : AutomorphicTensorProduct.tens (x ::ₘ s) t = t.map (x * ·) + AutomorphicTensorProduct.tens s t := by simp [AutomorphicTensorProduct.tens]
    rw [this, Multiset.sum_add, ih, Multiset.sum_map_mul_left]
    simp [add_mul]
theorem norm_sum_unitary_le_card (s : Multiset ℂ) (h : ∀ x ∈ s, ‖x‖ = 1) : ‖s.sum‖ ≤ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have a := norm_add_le x s.sum
    have b := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have c := h x (Multiset.mem_cons_self _ _)
    push_cast
    linarith
theorem bounded_multiset_map_sum {ι α : Type} (B : Multiset α) (g : α → ι → ℂ) (h : ∀ b ∈ B, Bdd (g b)) :
    Bdd fun v => (B.map fun b => g b v).sum := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨0, .of_forall fun v => by simp⟩
  | cons x B ih =>
    obtain ⟨C, hC⟩ := h x (Multiset.mem_cons_self _ _)
    obtain ⟨D, hD⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    refine ⟨C + D, (hC.and hD).mono fun v e => ?_⟩
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add e.1 e.2)
theorem count_sum {α : Type} (a : α) (B : Multiset α) :
    ((B.count a : ℕ) : ℂ) = (B.map fun b => ((if a = b then 1 else 0 : ℤ) : ℂ)).sum := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons x B ih =>
    rw [Multiset.count_cons, Multiset.map_cons, Multiset.sum_cons, ← ih]
    by_cases h : a = x
    · subst h; simp [add_comm]
    · simp [h]
section
variable {k : Fld} [NumberField k]
theorem eventually_norm_satake_eq_one_of_mem {C : Multiset (UC k)} (h : Tm C) {a : UC k} (ha : a ∈ C) : ∀ᶠ v in cofinite, ∀ x ∈ sa a v, ‖x‖ = 1 :=
  h.mono fun _ hv x hx => hv x (Multiset.mem_bind.2 ⟨a, ha, hx⟩)
theorem hasPlaceMean_satake_sum_mul_conj_for_pairing (lg : LogEulerProductOrderEqMean) (mb : DirichletMeanRules₂) (hp : IsSummableNormSystem (fun v : AutomorphicTensorProduct.Pl k => (SymplecticTransfer.qv v : ℝ))) (a b : UC k)
    (ta : ∀ᶠ v in cofinite, ∀ x ∈ sa a v, ‖x‖ = 1) (tb : ∀ᶠ v in cofinite, ∀ x ∈ sa b v, ‖x‖ = 1) :
    HasPlaceMean (fun v => (sa a v).sum * conj (sa b v).sum) ((if a = b then 1 else 0 : ℤ) : ℂ) := by
  have ca := ArtinSatoTate.Wt.sa_card AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds a
  have cb := ArtinSatoTate.Wt.sa_card AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds b
  refine (mb _ _ hp).1 _ _ _ ?_ (core lg hp a b (fun v => AutomorphicTensorProduct.tens (sa a v) ((sa b v).map (·⁻¹))) (a.1.1 * b.1.1) ?_)
  · filter_upwards [tb] with v h
    rw [tens_sum]
    congr 1
    rw [map_multiset_sum, Multiset.map_congr rfl fun y hy => Complex.inv_eq_conj (h y hy)]
  · filter_upwards [ta, tb, ca, cb] with v h1 h2 h3 h4
    refine ⟨rfl, fun x hx => ?_, ?_⟩
    · obtain ⟨y, hy, hx⟩ := Multiset.mem_bind.1 hx
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
      rw [norm_mul, norm_inv, h1 y hy, h2 w hw]; simp
    · rw [tens_card, Multiset.card_map, h3.1, h4.1]
theorem bdd_pair (a b : UC k) (ta : ∀ᶠ v in cofinite, ∀ x ∈ sa a v, ‖x‖ = 1) (tb : ∀ᶠ v in cofinite, ∀ x ∈ sa b v, ‖x‖ = 1) :
    Bdd fun v => (sa a v).sum * conj (sa b v).sum := by
  refine ⟨(a.1.1 : ℝ) * b.1.1, ?_⟩
  filter_upwards [ta, tb, ArtinSatoTate.Wt.sa_card AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds a, ArtinSatoTate.Wt.sa_card AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds b] with v h1 h2 h3 h4
  rw [norm_mul, Complex.norm_conj]
  have e1 := norm_sum_unitary_le_card _ h1
  have e2 := norm_sum_unitary_le_card _ h2
  rw [h3.1] at e1
  rw [h4.1] at e2
  exact mul_le_mul e1 e2 (norm_nonneg _) (by positivity)
end
end TemperedFormProduct
open TemperedFormProduct
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL
open ArtinSatoTate (sa saI pr PlaceNorm₂)
theorem plK (lg : LogEulerProductOrderEqMean) : PlK := fun k _ => by
  have hp : IsSummableNormSystem (fun v : AutomorphicTensorProduct.Pl k => (SymplecticTransfer.qv v : ℝ)) := by
    refine ⟨fun v => ?_, fun s hs => ?_⟩
    · have : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℕ) := by exact_mod_cast DirichletSeriesPositivity.two_le_norm k v
      simpa [SymplecticTransfer.qv] using this
    · have := (DirichletSeriesPositivity.ideal_summable k hs).comp_injective (i := fun v : AutomorphicTensorProduct.Pl k => v.asIdeal)
        fun a b e => HeightOneSpectrum.ext e
      simpa [SymplecticTransfer.qv, Function.comp_def] using this
  refine ⟨hp, ?_, fun π => ⟨(PolarisedDeformation.mm2.sph_ae' {TotallyRealFunctoriality.ofUnitaryCusp π}).mono fun _ h => h _ (Multiset.mem_singleton_self _), fun v s => ?_⟩⟩
  · have := core lg hp (UC.one k) (UC.one k) (fun _ => {1}) 1 (.of_forall fun v => ⟨by
      rw [ArtinSatoTate.Wt.sa_one AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds]; simp [AutomorphicTensorProduct.tens], by simp, by simp⟩)
    simpa using this
  · obtain ⟨-, -, h1, h2⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds k π.1.1 π.1.2 v
    obtain ⟨α, hα⟩ := h1.1 s
    have e : sa π v = ms α := h2 α hα
    refine ⟨rfl, by rw [e]; simp, fun a ha => ?_⟩
    rw [e] at ha
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨-, z, -, hz⟩ := hα
    rw [hz]
    have q0 : ((SymplecticTransfer.qv v : ℝ) : ℂ) ≠ 0 := by
      have := AutomorphicTensorProduct.one_lt_q v
      exact Complex.ofReal_ne_zero.2 (by linarith : (0 : ℝ) < SymplecticTransfer.qv v).ne'
    rw [Complex.cpow_def_of_ne_zero q0]
    exact Complex.exp_ne_zero _
theorem ip (lg : LogEulerProductOrderEqMean) (mb : DirichletMeanRules₂) (pk : PlK) : TemperedTraceOrthogonality := fun k _ A B hA hB => by
  obtain ⟨hp, -, -⟩ := pk k
  let m : UC k → UC k → ℂ := fun a b => ((if a = b then 1 else 0 : ℤ) : ℂ)
  let h : UC k → UC k → AutomorphicTensorProduct.Pl k → ℂ := fun a b v => (sa a v).sum * conj (sa b v).sum
  have R := mb _ _ hp
  have step : ∀ a ∈ A, Bdd (fun v => (B.map fun b => h a b v).sum) ∧
      HasPlaceMean (fun v => (B.map fun b => h a b v).sum) (B.map (m a)).sum := fun a ha => by
    have c : ∀ b ∈ B, Bdd (h a b) ∧ HasPlaceMean (h a b) (m a b) := fun b hb =>
      ⟨bdd_pair a b (eventually_norm_satake_eq_one_of_mem hA ha) (eventually_norm_satake_eq_one_of_mem hB hb), hasPlaceMean_satake_sum_mul_conj_for_pairing lg mb hp a b (eventually_norm_satake_eq_one_of_mem hA ha) (eventually_norm_satake_eq_one_of_mem hB hb)⟩
    exact ⟨bounded_multiset_map_sum B (h a) fun b hb => (c b hb).1, R.2.2.2.2.2.2.1 (UC k) B (h a) (m a) c⟩
  have out := R.2.2.2.2.2.2.1 (UC k) A (fun a v => (B.map fun b => h a b v).sum) (fun a => (B.map (m a)).sum) step
  have e1 : (fun v => tr A v * conj (tr B v)) = fun v => (A.map fun a => (B.map fun b => h a b v).sum).sum := funext fun v => by
    have t : ∀ C : Multiset (UC k), tr C v = (C.map fun a => (sa a v).sum).sum := fun C => Multiset.sum_bind _ _
    rw [t, t, map_multiset_sum, Multiset.map_map, ← Multiset.sum_map_mul_right]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_)
    simp only [h, Multiset.sum_map_mul_left]
    simp
  have e2 : ((pr A B : ℕ) : ℂ) = (A.map fun a => (B.map (m a)).sum).sum := by
    rw [pr, Nat.cast_multiset_sum, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => count_sum a B)
  rw [e1, e2]
  exact out
theorem tensorProductExists_of_hypotheses (O : TotallyRealFunctoriality.Open) : TensorProductExists₃ := fun k _ hk A B hA => by
  have mem : ∀ a b : UC k, ∃ S, RamanujanSelberg.IsTemperedAlmostEverywhere₄ a → M1 a b S := fun a b => by
    by_cases T : RamanujanSelberg.IsTemperedAlmostEverywhere₄ a
    · rcases hk with t | t
      · have := t
        have r : RamanujanSelberg.R2 k := RamanujanSelberg.TemperedSatakeParameter.b2' (hH O) (parU' O) RamanujanSelberg.parS RamanujanSelberg.satakeLocalComponentProperties_holds k (TotallyRealFunctoriality.theoremC O).c2 (TotallyRealFunctoriality.tensor O).1
        obtain ⟨S, h⟩ := tr_mem r a b T
        exact ⟨S, fun _ => h⟩
      · have := t
        obtain ⟨S, h⟩ := cm_mem O a b T
        exact ⟨S, fun _ => h⟩
    · exact ⟨0, fun h => absurd h T⟩
  choose f hf using mem
  have Ta : ∀ a ∈ A, ∀ b, M1 a b (f a b) := fun a ha b => hf a b (tpAE_of_eventually_norm_eq_one a (eventually_norm_satake_eq_one_of_mem hA ha))
  refine ⟨A.bind fun a => B.bind (f a), fun v sA sB => ⟨fun ρ hρ => ?_, ?_⟩, fun τ => ?_⟩
  · obtain ⟨a, ha, hρ⟩ := Multiset.mem_bind.1 hρ
    obtain ⟨b, hb, hρ⟩ := Multiset.mem_bind.1 hρ
    exact ((Ta a ha b).1 v (sA a ha) (sB b hb)).1 ρ hρ
  · refine Eq.trans ?_ (multiset_bind_bind_map_comm (· * ·) A B (sa · v) (sa · v)).symm
    show (A.bind fun a => B.bind (f a)).bind (sa · v) = _
    rw [Multiset.bind_assoc]
    refine Multiset.bind_congr fun a ha => ?_
    rw [Multiset.bind_assoc]
    refine Multiset.bind_congr fun b hb => ?_
    exact ((Ta a ha b).1 v (sA a ha) (sB b hb)).2
  · refine Eq.trans ?_ (multiset_bind_bind_map_comm (· + ·) A B (RamanujanSelberg.inf · τ) (RamanujanSelberg.inf · τ)).symm
    show (A.bind fun a => B.bind (f a)).bind (RamanujanSelberg.inf · τ) = _
    rw [Multiset.bind_assoc]
    refine Multiset.bind_congr fun a ha => ?_
    rw [Multiset.bind_assoc]
    refine Multiset.bind_congr fun b _ => ?_
    exact (Ta a ha b).2 τ
end CyclicBaseChange.A
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.A
namespace TensorSquareMultisets
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL
open ArtinSatoTate (sa saI pr)
open TemperedFormProduct (tens_card tens_sum norm_sum_unitary_le_card bounded_multiset_map_sum eventually_norm_satake_eq_one_of_mem)
theorem sum_inv (s : Multiset ℂ) (h : ∀ x ∈ s, ‖x‖ = 1) : (s.map (·⁻¹)).sum = conj s.sum := by
  have : s.map (·⁻¹) = s.map (conj ·) := Multiset.map_congr rfl fun x hx => Complex.inv_eq_conj (h x hx)
  rw [this, map_multiset_sum]
theorem sq_tens (s t : Multiset ℂ) : ((AutomorphicTensorProduct.tens s t).map (· ^ 2)).sum = (s.map (· ^ 2)).sum * (t.map (· ^ 2)).sum := by
  rw [← tens_sum]
  congr 1
  simp [AutomorphicTensorProduct.tens, Multiset.map_bind, Multiset.bind_map, mul_pow]
theorem sum_sq_eq_of_card_eq_three (s : Multiset ℂ) (hc : Multiset.card s = 3) (h0 : ∀ a ∈ s, a ≠ 0) :
    (s.map (· ^ 2)).sum = s.sum ^ 2 - 2 * (s.map fun a => s.prod * a⁻¹).sum := by
  obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.1 hc
  have ha := h0 a (by simp)
  have hb := h0 b (by simp)
  have hc' := h0 c (by simp)
  simp
  field_simp
  ring
theorem norm_prod (s : Multiset ℂ) (h : ∀ x ∈ s, ‖x‖ = 1) : ‖s.prod‖ = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.prod_cons, norm_mul, h x (Multiset.mem_cons_self _ _), ih fun y hy => h y (Multiset.mem_cons_of_mem hy), one_mul]
theorem tens_single (c : ℂ) (s : Multiset ℂ) : AutomorphicTensorProduct.tens {c} s = s.map (c * ·) := by simp [AutomorphicTensorProduct.tens]
theorem sums_single (c : ℂ) (s : Multiset ℂ) : sums {c} s = s.map (c + ·) := by simp [sums]
theorem tens_unit {s t : Multiset ℂ} (hs : ∀ x ∈ s, ‖x‖ = 1) (ht : ∀ x ∈ t, ‖x‖ = 1) : ∀ x ∈ AutomorphicTensorProduct.tens s t, ‖x‖ = 1 := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := Multiset.mem_bind.1 hx
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
  rw [norm_mul, hs a ha, ht b hb, one_mul]
theorem inv_unit {s : Multiset ℂ} (hs : ∀ x ∈ s, ‖x‖ = 1) : ∀ x ∈ s.map (·⁻¹), ‖x‖ = 1 := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  rw [norm_inv, hs a ha, inv_one]
theorem bdd_mul {ι : Type} {g h : ι → ℂ} (a : Bdd g) (b : Bdd h) : Bdd fun v => g v * h v := by
  obtain ⟨C, hC⟩ := a
  obtain ⟨D, hD⟩ := b
  refine ⟨C * D, (hC.and hD).mono fun v e => ?_⟩
  rw [norm_mul]
  exact mul_le_mul e.1 e.2 (norm_nonneg _) ((norm_nonneg _).trans e.1)
theorem bdd_conj {ι : Type} {g : ι → ℂ} (a : Bdd g) : Bdd fun v => conj (g v) := by
  obtain ⟨C, hC⟩ := a
  exact ⟨C, hC.mono fun v e => by rwa [Complex.norm_conj]⟩
theorem bdd_c {ι : Type} (c : ℂ) {g : ι → ℂ} (a : Bdd g) : Bdd fun v => c * g v :=
  bdd_mul ⟨‖c‖, .of_forall fun _ => le_rfl⟩ a
theorem bdd_add {ι : Type} {g h : ι → ℂ} (a : Bdd g) (b : Bdd h) : Bdd fun v => g v + h v := by
  obtain ⟨C, hC⟩ := a
  obtain ⟨D, hD⟩ := b
  exact ⟨C + D, (hC.and hD).mono fun v e => (norm_add_le _ _).trans (add_le_add e.1 e.2)⟩
section
variable {k : Fld} [NumberField k]
theorem isobaricSatake_singleton₅ (ρ : UC k) (v : AutomorphicTensorProduct.Pl k) : saI {ρ} v = sa ρ v := by simp [saI]
theorem isobaricSatake_add (A B : Multiset (UC k)) (v : AutomorphicTensorProduct.Pl k) : saI (A + B) v = saI A v + saI B v := Multiset.add_bind _ _ _
theorem isobaricInfChar_singleton (ρ : UC k) (τ : k →+* ℂ) : inI {ρ} τ = RamanujanSelberg.inf ρ τ := by simp [inI]
theorem isobaricInfChar_add (A B : Multiset (UC k)) (τ : k →+* ℂ) : inI (A + B) τ = inI A τ + inI B τ := Multiset.add_bind _ _ _
theorem spherical_singleton_iff₂ (ρ : UC k) (v : AutomorphicTensorProduct.Pl k) : AllSphericalAt {ρ} v ↔ RamanujanSelberg.sph ρ v := by simp [AllSphericalAt]
theorem tr_one (ρ : UC k) (v : AutomorphicTensorProduct.Pl k) : tr {ρ} v = (sa ρ v).sum := by rw [tr, isobaricSatake_singleton₅]
theorem tempered_singleton_iff₂ (ρ : UC k) : Tm {ρ} ↔ ∀ᶠ v in cofinite, ∀ a ∈ sa ρ v, ‖a‖ = 1 := by simp only [Tm, isobaricSatake_singleton₅]
theorem tempered_of_subset {A B : Multiset (UC k)} (h : ∀ ρ ∈ B, ρ ∈ A) (hA : Tm A) : Tm B :=
  hA.mono fun v hv a ha => by
    obtain ⟨ρ, hρ, h'⟩ := Multiset.mem_bind.1 ha
    exact hv a (Multiset.mem_bind.2 ⟨ρ, h ρ hρ, h'⟩)
theorem eventually_spherical_cofinite (pk : PlK) (A : Multiset (UC k)) : ∀ᶠ v in cofinite, AllSphericalAt A v := by
  induction A using Multiset.induction_on with
  | empty => exact .of_forall fun v π h => by simp at h
  | cons x A ih =>
    filter_upwards [ih, ((pk k).2.2 x).1] with v a b π h
    rcases Multiset.mem_cons.1 h with rfl | h
    · exact b
    · exact a π h
theorem tempered_of_isT {A B C : Multiset (UC k)} (pk : PlK) (h : IsTensorProductForm₂ A B C) (hA : Tm A) (hB : Tm B) : Tm C := by
  filter_upwards [hA, hB, eventually_spherical_cofinite pk A, eventually_spherical_cofinite pk B] with v a b c d
  rw [(h.1 v c d).2]
  exact tens_unit a b
theorem bdd_f (pk : PlK) (ρ : UC k) (hρ : ∀ᶠ v in cofinite, ∀ a ∈ sa ρ v, ‖a‖ = 1) (f : ℂ → ℂ) (hf : ∀ x, ‖x‖ = 1 → ‖f x‖ = 1) :
    Bdd fun v => ((sa ρ v).map f).sum := by
  refine ⟨ρ.1.1, ?_⟩
  filter_upwards [hρ, ((pk k).2.2 ρ).1] with v a b
  have e := norm_sum_unitary_le_card ((sa ρ v).map f) fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact hf y (a y hy)
  rwa [Multiset.card_map, (((pk k).2.2 ρ).2 v b).2.1] at e
theorem tr_bind (A : Multiset (UC k)) (v : AutomorphicTensorProduct.Pl k) : tr A v = (A.map fun ρ => (sa ρ v).sum).sum := Multiset.sum_bind _ _
theorem p2_bind (A : Multiset (UC k)) (v : AutomorphicTensorProduct.Pl k) : p2 A v = (A.map fun ρ => p2 {ρ} v).sum := by
  simp only [p2, saI, Multiset.map_bind, Multiset.sum_bind]
  simp
theorem bdd_tr (pk : PlK) (A : Multiset (UC k)) (hA : Tm A) : Bdd (tr A) := by
  have : tr A = fun v => (A.map fun ρ => (sa ρ v).sum).sum := funext (tr_bind A)
  rw [this]
  refine bounded_multiset_map_sum A (fun ρ v => (sa ρ v).sum) fun ρ hρ => ?_
  simpa using bdd_f pk ρ (eventually_norm_satake_eq_one_of_mem hA hρ) id fun x h => h
theorem bounded_trace_mul_conj_trace (pk : PlK) {A B : Multiset (UC k)} (hA : Tm A) (hB : Tm B) : Bdd fun v => tr A v * conj (tr B v) :=
  bdd_mul (bdd_tr pk A hA) (bdd_conj (bdd_tr pk B hB))
theorem inner_multiplicity_congr_of_trace_eq (ip : TemperedTraceOrthogonality) (mb : DirichletMeanRules₂) (pk : PlK) {A B C D : Multiset (UC k)} (hA : Tm A) (hB : Tm B) (hC : Tm C) (hD : Tm D)
    (h : ∀ᶠ v in cofinite, tr A v * conj (tr B v) = tr C v * conj (tr D v)) : pr A B = pr C D := by
  have R := mb _ _ (pk k).1
  have := R.2.2.2.2.1 _ _ _ (R.1 _ _ _ h (ip k A B hA hB)) (ip k C D hC hD)
  exact_mod_cast this
theorem exists_ev (mb : DirichletMeanRules₂) (pk : PlK) {P : AutomorphicTensorProduct.Pl k → Prop} (h : ∀ᶠ v in cofinite, P v) : ∃ v, P v := by
  by_contra hn
  have R := mb _ _ (pk k).1
  have e : ∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite, (1 : ℂ) = 0 := h.mono fun v hv => (hn ⟨v, hv⟩).elim
  have z : HasPlaceMean (k := k) (fun _ => 0) 0 := by simp [Mean]
  exact one_ne_zero (R.2.2.2.2.1 _ _ _ (R.1 _ _ _ e (pk k).2.1) z)
theorem sq_mean (ip : TemperedTraceOrthogonality) (mb : DirichletMeanRules₂) (pk : PlK) {A B : Multiset (UC k)} (hA : Tm A) (hB : Tm B) :
    HasPlaceMean (fun v => (tr A v - 2 * tr B v) * conj (tr A v - 2 * tr B v)) ((pr A A : ℂ) + -2 * pr A B + (-2 * pr B A + 4 * pr B B)) := by
  have R := mb _ _ (pk k).1
  have a := bounded_trace_mul_conj_trace pk hA hA
  have b := bdd_c (-2) (bounded_trace_mul_conj_trace pk hA hB)
  have c := bdd_c (-2) (bounded_trace_mul_conj_trace pk hB hA)
  have d := bdd_c 4 (bounded_trace_mul_conj_trace pk hB hB)
  have m := R.2.1 _ _ _ _ (bdd_add a b) (bdd_add c d)
    (R.2.1 _ _ _ _ a b (ip k A A hA hA) (R.2.2.1 _ _ (-2) (ip k A B hA hB)))
    (R.2.1 _ _ _ _ c d (R.2.2.1 _ _ (-2) (ip k B A hB hA)) (R.2.2.1 _ _ 4 (ip k B B hB hB)))
  refine R.1 _ _ _ (.of_forall fun v => ?_) m
  simp only [map_sub, map_mul, Complex.conj_ofNat]
  ring
end
theorem one_le_pr_of_mem {k : Fld} [NumberField k] {X S : Multiset (UC k)} {A : UC k} (h : A ∈ X) (h' : A ∈ S) : 1 ≤ pr X S := by
  have : S.count A ∈ X.map fun B => S.count B := Multiset.mem_map_of_mem _ h
  exact (Multiset.one_le_count_iff_mem.2 h').trans (Multiset.le_sum_of_mem this)
theorem card_le_pr' {k : Fld} [NumberField k] (Z : Multiset (UC k)) : Multiset.card Z ≤ pr Z Z := by
  have := Multiset.card_nsmul_le_sum (s := Z.map fun B => Z.count B) (a := 1) fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact Multiset.one_le_count_iff_mem.2 hy
  simpa [pr] using this
theorem pr_singleton_left {k : Fld} [NumberField k] (Y : UC k) (X : Multiset (UC k)) : pr {Y} X = X.count Y := by simp [pr]
theorem pr_singleton_right {k : Fld} [NumberField k] (Y : UC k) (X : Multiset (UC k)) : pr X {Y} = X.count Y := by
  induction X using Multiset.induction_on with
  | empty => simp [pr]
  | cons x X ih =>
    simp only [pr, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    rw [ih, Multiset.count_cons, Multiset.count_singleton]
    by_cases h : x = Y
    · subst h; simp [add_comm]
    · simp [h, Ne.symm h]
theorem exists_singleton_of_pr_self_eq_one {k : Fld} [NumberField k] (A : Multiset (UC k)) (h : pr A A = 1) : ∃ Y, A = {Y} := by
  have a := card_le_pr' A
  rw [h] at a
  have b : Multiset.card A ≠ 0 := fun e => by
    rw [Multiset.card_eq_zero.1 e] at h
    simp [pr] at h
  exact Multiset.card_eq_one.1 (by omega)
theorem mul_conj_one {p : ℂ} (h : ‖p‖ = 1) : p * conj p = 1 := by
  rw [← Complex.inv_eq_conj h, mul_inv_cancel₀ (norm_ne_zero_iff.1 (by rw [h]; exact one_ne_zero))]
theorem r_unit {s : Multiset ℂ} (hs : ∀ x ∈ s, ‖x‖ = 1) : ∀ x ∈ s.map (fun a => s.prod * a⁻¹), ‖x‖ = 1 := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  rw [norm_mul, norm_inv, hs a ha, norm_prod s hs, inv_one, one_mul]
theorem tens_add_l (s s' t : Multiset ℂ) : AutomorphicTensorProduct.tens (s + s') t = AutomorphicTensorProduct.tens s t + AutomorphicTensorProduct.tens s' t := Multiset.add_bind _ _ _
theorem sums_add_l (s s' t : Multiset ℂ) : sums (s + s') t = sums s t + sums s' t := Multiset.add_bind _ _ _
section
variable {k : Fld} [NumberField k]
theorem erase_add_singleton {A : Multiset (UC k)} {Y : UC k} (h : Y ∈ A) : A.erase Y + {Y} = A := by
  rw [add_comm, Multiset.singleton_add, Multiset.cons_erase h]
theorem isobaricSatake_erase_add {A : Multiset (UC k)} {Y : UC k} (h : Y ∈ A) (v : AutomorphicTensorProduct.Pl k) : saI (A.erase Y) v + sa Y v = saI A v := by
  rw [← isobaricSatake_singleton₅ Y v, ← isobaricSatake_add, erase_add_singleton h]
theorem isobaricInfChar_erase_add {A : Multiset (UC k)} {Y : UC k} (h : Y ∈ A) (τ : k →+* ℂ) : inI (A.erase Y) τ + RamanujanSelberg.inf Y τ = inI A τ := by
  rw [← isobaricInfChar_singleton Y τ, ← isobaricInfChar_add, erase_add_singleton h]
theorem sp_erase₂ {A : Multiset (UC k)} {Y : UC k} {v : AutomorphicTensorProduct.Pl k} (h : AllSphericalAt A v) : AllSphericalAt (A.erase Y) v :=
  fun ρ hρ => h ρ (Multiset.mem_of_mem_erase hρ)
theorem tempered_of_satake_inv (pk : PlK) (π π' : UC k) (s' : ∀ v, (RamanujanSelberg.sph π' v ↔ RamanujanSelberg.sph π v) ∧ (RamanujanSelberg.sph π v → sa π' v = (sa π v).map (·⁻¹)))
    (hT : Tm {π}) : Tm {π'} := by
  rw [tempered_singleton_iff₂] at hT ⊢
  filter_upwards [hT, ((pk k).2.2 π).1] with v a b
  rw [(s' v).2 b]
  exact inv_unit a
theorem z_at {π π' : UC k} {Z : Multiset (UC k)} (hZ : IsTensorProductForm₂ {π} {π'} Z)
    (s' : ∀ v, (RamanujanSelberg.sph π' v ↔ RamanujanSelberg.sph π v) ∧ (RamanujanSelberg.sph π v → sa π' v = (sa π v).map (·⁻¹))) (v : AutomorphicTensorProduct.Pl k) (h : RamanujanSelberg.sph π v) :
    AllSphericalAt Z v ∧ saI Z v = AutomorphicTensorProduct.tens (sa π v) ((sa π v).map (·⁻¹)) := by
  have := hZ.1 v ((spherical_singleton_iff₂ π v).2 h) ((spherical_singleton_iff₂ π' v).2 ((s' v).1.2 h))
  rwa [isobaricSatake_singleton₅, isobaricSatake_singleton₅, (s' v).2 h] at this
end
end TensorSquareMultisets
end CyclicBaseChange.A
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.A
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL
open ArtinSatoTate (sa saI pr)
open TemperedFormProduct (tens_card tens_sum eventually_norm_satake_eq_one_of_mem)
open TensorSquareMultisets
theorem a1c (fs : FrobeniusSchurSign) (ip : TemperedTraceOrthogonality) (te : TensorProductExists₃) (du : Dua) (mb : DirichletMeanRules₂) (pk : PlK) : A1c := fun k _ hk π Y X h3 hT hX hY => by
  obtain ⟨hp, h1, hU⟩ := pk k
  obtain ⟨D1, -, D3, D4, -⟩ := du k
  obtain ⟨π', -, s', -⟩ := D1 π
  have R := mb _ _ hp
  have tD : Tm {π'} := tempered_of_satake_inv pk π π' s' hT
  obtain ⟨Z, hZ⟩ := te k hk {π} {π'} hT
  have tZ : Tm Z := tempered_of_isT pk hZ hT tD
  have uπ := (tempered_singleton_iff₂ π).1 hT
  have G : ∀ᶠ v in cofinite, RamanujanSelberg.sph π v ∧ (∀ a ∈ sa π v, ‖a‖ = 1) ∧ saI X v = AutomorphicTensorProduct.tens (sa π v) (sa π v) ∧
      sa Y v = (sa π v).map fun a => (sa π v).prod * a⁻¹ := by
    filter_upwards [(hU π).1, uπ, hX, hY] with v a b c d using ⟨a, b, c, d⟩
  have tX : Tm X := G.mono fun v g => by rw [g.2.2.1]; exact tens_unit g.2.1 g.2.1
  have tY : Tm {Y} := (tempered_singleton_iff₂ Y).2 (G.mono fun v g => by rw [g.2.2.2]; exact r_unit g.2.1)
  have G' : ∀ᶠ v in cofinite, tr X v = (sa π v).sum * (sa π v).sum ∧ tr Z v = (sa π v).sum * conj (sa π v).sum ∧
      p2 Z v = (tr X v - 2 * tr {Y} v) * conj (tr X v - 2 * tr {Y} v) := G.mono fun v g => by
    obtain ⟨g1, g2, g3, g4⟩ := g
    have zt := (z_at hZ s' v g1).2
    have a : tr X v = (sa π v).sum * (sa π v).sum := by rw [tr, g3, tens_sum]
    have b : tr Z v = (sa π v).sum * conj (sa π v).sum := by rw [tr, zt, tens_sum, sum_inv _ g2]
    have c : p2 {π} v = tr X v - 2 * tr {Y} v := by
      rw [a, tr_one, g4, p2, isobaricSatake_singleton₅, sum_sq_eq_of_card_eq_three _ (by rw [((hU π).2 v g1).2.1, h3]) ((hU π).2 v g1).2.2]
      ring
    refine ⟨a, b, ?_⟩
    rw [← c, p2, zt, sq_tens, p2, isobaricSatake_singleton₅, Multiset.map_map]
    congr 1
    have : ((sa π v).map ((· ^ 2) ∘ (·⁻¹))) = ((sa π v).map (· ^ 2)).map (·⁻¹) := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun x _ => by simp
    rw [this, sum_inv]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    simp [g2 y hy]
  have hXZ : pr X X = pr Z Z := inner_multiplicity_congr_of_trace_eq ip mb pk tX tX tZ tZ (G'.mono fun v g => by
    rw [g.1, g.2.1]
    simp only [map_mul, Complex.conj_conj]
    ring)
  obtain ⟨χ, uχ, hχ⟩ := D4 (UC.one k) D3.2.2
  have hc : ∀ᶠ v in cofinite, cx χ v = 1 := hχ.mono fun v e => by
    rw [(D3.1 v).2] at e
    exact (Multiset.singleton_inj.1 e).symm
  have hε : ∀ ρ, ∃ ε : ℤ, ρ ∈ Z → HasPlaceMean (fun v => p2 {ρ} v * cx χ v) ε ∧ ε ≤ 1 := fun ρ => by
    by_cases h : ρ ∈ Z
    · obtain ⟨ε, m, a, b⟩ := fs k hk ρ χ ((tempered_singleton_iff₂ ρ).2 (eventually_norm_satake_eq_one_of_mem tZ h)) uχ
      refine ⟨ε, fun _ => ⟨m, ?_⟩⟩
      by_cases s : IsTwistedSelfDual ρ (cx χ)
      · rcases a s with rfl | rfl <;> simp
      · rw [b s]; simp
    · exact ⟨0, fun h' => (h h').elim⟩
  choose ε hε using hε
  have bd : ∀ ρ ∈ Z, Bdd (fun v => p2 {ρ} v * cx χ v) := fun ρ h => by
    obtain ⟨C, hC⟩ := bdd_f pk ρ (eventually_norm_satake_eq_one_of_mem tZ h) (· ^ 2) (fun x e => by simp [e])
    exact ⟨C, (hC.and hc).mono fun v e => by simpa [p2, isobaricSatake_singleton₅, e.2] using e.1⟩
  have MZ := R.2.2.2.2.2.2.1 (UC k) Z (fun ρ v => p2 {ρ} v * cx χ v) (fun ρ => (ε ρ : ℂ)) fun ρ h => ⟨bd ρ h, (hε ρ h).1⟩
  have MZ' : HasPlaceMean (fun v => (tr X v - 2 * tr {Y} v) * conj (tr X v - 2 * tr {Y} v)) (Z.map fun ρ => (ε ρ : ℂ)).sum :=
    R.1 _ _ _ (by
      filter_upwards [G', hc] with v g c
      simp only [c, mul_one]
      rw [← p2_bind]
      exact g.2.2) MZ
  have E := R.2.2.2.2.1 _ _ _ (sq_mean ip mb pk tX tY) MZ'
  rw [pr_singleton_left, pr_singleton_right, pr_singleton_left, Multiset.count_singleton_self] at E
  have E' : (pr X X : ℤ) + -2 * (X.count Y : ℤ) + (-2 * (X.count Y : ℤ) + 4 * 1) = (Z.map ε).sum := by
    have : (((Z.map ε).sum : ℤ) : ℂ) = (Z.map fun ρ => (ε ρ : ℂ)).sum := by
      rw [Int.cast_multiset_sum, Multiset.map_map]
      rfl
    rw [← this] at E
    exact_mod_cast E
  have L : (Z.map ε).sum ≤ Multiset.card Z := by
    have := Multiset.sum_le_card_nsmul (Z.map ε) 1 fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
      exact (hε y hy).2
    simpa using this
  have C := card_le_pr' Z
  have : 0 < X.count Y := by omega
  exact Multiset.count_pos.1 this
theorem a1 (ac : A1c) (ip : TemperedTraceOrthogonality) (te : TensorProductExists₃) (du : Dua) (mb : DirichletMeanRules₂) (pk : PlK) : A1 := fun k _ hk π h3 hT => by
  obtain ⟨hp, h1, hU⟩ := pk k
  obtain ⟨D1, D2, D3, -, -⟩ := du k
  obtain ⟨π', -, s', i'⟩ := D1 π
  obtain ⟨ω, -, sω, iω⟩ := D2 π
  have uπ := (tempered_singleton_iff₂ π).1 hT
  have tD : Tm {π'} := tempered_of_satake_inv pk π π' s' hT
  have G : ∀ᶠ v in cofinite, RamanujanSelberg.sph π v ∧ ∀ a ∈ sa π v, ‖a‖ = 1 := (hU π).1.and uπ
  have tω : Tm {ω} := (tempered_singleton_iff₂ ω).2 (G.mono fun v g => by
    rw [(sω v g.1).2]
    simpa using norm_prod _ g.2)
  obtain ⟨X, hX⟩ := te k hk {π} {π} hT
  obtain ⟨Z, hZ⟩ := te k hk {π} {π'} hT
  obtain ⟨Y₀, hY⟩ := te k hk {ω} {π'} tω
  have tX := tempered_of_isT pk hX hT hT
  have tZ := tempered_of_isT pk hZ hT tD
  have tY := tempered_of_isT pk hY tω tD
  have xv : ∀ v, RamanujanSelberg.sph π v → AllSphericalAt X v ∧ saI X v = AutomorphicTensorProduct.tens (sa π v) (sa π v) := fun v h => by
    have := hX.1 v ((spherical_singleton_iff₂ π v).2 h) ((spherical_singleton_iff₂ π v).2 h)
    rwa [isobaricSatake_singleton₅] at this
  have zv := z_at hZ s'
  have yv : ∀ v, RamanujanSelberg.sph π v → AllSphericalAt Y₀ v ∧ saI Y₀ v = (sa π v).map fun a => (sa π v).prod * a⁻¹ := fun v h => by
    have := hY.1 v ((spherical_singleton_iff₂ ω v).2 (sω v h).1) ((spherical_singleton_iff₂ π' v).2 ((s' v).1.2 h))
    rw [isobaricSatake_singleton₅, isobaricSatake_singleton₅, (sω v h).2, (s' v).2 h, tens_single, Multiset.map_map] at this
    exact this
  have xi : ∀ τ, inI X τ = sums (RamanujanSelberg.inf π τ) (RamanujanSelberg.inf π τ) := fun τ => by rw [hX.2 τ, isobaricInfChar_singleton]
  have zi : ∀ τ, inI Z τ = sums (RamanujanSelberg.inf π τ) ((RamanujanSelberg.inf π τ).map (-·)) := fun τ => by rw [hZ.2 τ, isobaricInfChar_singleton, isobaricInfChar_singleton, i']
  have yi : ∀ τ, inI Y₀ τ = (RamanujanSelberg.inf π τ).map fun z => (RamanujanSelberg.inf π τ).sum - z := fun τ => by
    rw [hY.2 τ, isobaricInfChar_singleton, isobaricInfChar_singleton, iω, i', sums_single, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => by simp [sub_eq_add_neg]
  have pY : pr Y₀ Y₀ = pr {π} {π} := inner_multiplicity_congr_of_trace_eq ip mb pk tY tY hT hT (G.mono fun v g => by
    have hp := mul_conj_one (norm_prod _ g.2)
    have : tr Y₀ v = (sa π v).prod * conj (sa π v).sum := by
      rw [tr, (yv v g.1).2, Multiset.sum_map_mul_left, sum_inv _ g.2]
    rw [this, tr_one]
    simp only [map_mul, Complex.conj_conj]
    linear_combination ((sa π v).sum * conj (sa π v).sum) * hp)
  have p1 : pr {π} {π} = 1 := by rw [pr_singleton_left, Multiset.count_singleton_self]
  obtain ⟨Y, rfl⟩ := exists_singleton_of_pr_self_eq_one Y₀ (pY.trans p1)
  have mY : Y ∈ X := ac k hk π Y X h3 hT ((hU π).1.mono fun v a => (xv v a).2)
    ((hU π).1.mono fun v a => by rw [← isobaricSatake_singleton₅ Y v]; exact (yv v a).2)
  have hS : ∀ v, RamanujanSelberg.sph π v → saI (X.erase Y) v + (sa π v).map (fun a => (sa π v).prod * a⁻¹) = AutomorphicTensorProduct.tens (sa π v) (sa π v) := fun v h => by
    rw [← (yv v h).2, isobaricSatake_singleton₅, isobaricSatake_erase_add mY, (xv v h).2]
  have hSi : ∀ τ, inI (X.erase Y) τ + (RamanujanSelberg.inf π τ).map (fun z => (RamanujanSelberg.inf π τ).sum - z) = sums (RamanujanSelberg.inf π τ) (RamanujanSelberg.inf π τ) := fun τ => by
    rw [← yi, isobaricInfChar_singleton, isobaricInfChar_erase_add mY, xi]
  have t1 : Tm {UC.one k} := (tempered_singleton_iff₂ _).2 (.of_forall fun v a ha => by
    rw [(D3.1 v).2, Multiset.mem_singleton] at ha
    simp [ha])
  have q1 : pr {UC.one k} Z = pr {π} {π} := inner_multiplicity_congr_of_trace_eq ip mb pk t1 tZ hT hT (G.mono fun v g => by
    simp only [tr, isobaricSatake_singleton₅, (D3.1 v).2, (zv v g.1).2, tens_sum, sum_inv _ g.2, map_mul, Complex.conj_conj, Multiset.sum_singleton]
    ring)
  have mO : UC.one k ∈ Z := Multiset.one_le_count_iff_mem.1 (by rw [← pr_singleton_left, q1, p1])
  have tS : Tm (X.erase Y) := tempered_of_subset (fun ρ h => Multiset.mem_of_mem_erase h) tX
  obtain ⟨W, hW⟩ := te k hk (X.erase Y) {π'} tS
  have tW := tempered_of_isT pk hW tS tD
  have wv : ∀ v, RamanujanSelberg.sph π v → AllSphericalAt W v ∧ saI W v = AutomorphicTensorProduct.tens (saI (X.erase Y) v) ((sa π v).map (·⁻¹)) := fun v h => by
    have := hW.1 v (sp_erase₂ (xv v h).1) ((spherical_singleton_iff₂ π' v).2 ((s' v).1.2 h))
    rwa [isobaricSatake_singleton₅, (s' v).2 h] at this
  have wi : ∀ τ, inI W τ = sums (inI (X.erase Y) τ) ((RamanujanSelberg.inf π τ).map (-·)) := fun τ => by rw [hW.2 τ, isobaricInfChar_singleton, i']
  have hS0 : X.erase Y ≠ 0 := fun e => by
    obtain ⟨v, g⟩ := exists_ev mb pk G
    have c := congrArg Multiset.card (hS v g.1)
    rw [e, tens_card] at c
    simp [saI, ((hU π).2 v g.1).2.1, h3] at c
  obtain ⟨A, hA⟩ := Multiset.exists_mem_of_ne_zero hS0
  have q2 : pr {π} W = pr X (X.erase Y) := inner_multiplicity_congr_of_trace_eq ip mb pk hT tW tX tS (G.mono fun v g => by
    simp only [tr, isobaricSatake_singleton₅, (xv v g.1).2, (wv v g.1).2, tens_sum, sum_inv _ g.2, map_mul, Complex.conj_conj]
    ring)
  have mW : π ∈ W := Multiset.one_le_count_iff_mem.1 (by
    rw [← pr_singleton_left, q2]
    exact one_le_pr_of_mem (Multiset.mem_of_mem_erase hA) hA)
  refine ⟨⟨X.erase Y, fun v h => ⟨sp_erase₂ (xv v h).1, hS v h⟩, hSi⟩,
    ⟨Z.erase (UC.one k), fun v h => ⟨sp_erase₂ (zv v h).1, ?_⟩, fun τ => ?_⟩,
    ⟨W.erase π, fun v h => ⟨sp_erase₂ (wv v h).1, ?_⟩, fun τ => ?_⟩⟩
  · have e := isobaricSatake_erase_add mO v
    rw [(D3.1 v).2, (zv v h).2] at e
    exact e
  · have e := isobaricInfChar_erase_add mO τ
    rw [D3.2.1 τ, zi] at e
    exact e
  · show saI (W.erase π) v + (sa π v + AutomorphicTensorProduct.tens ((sa π v).map fun z => (sa π v).prod * z⁻¹) ((sa π v).map (·⁻¹))) =
      AutomorphicTensorProduct.tens (AutomorphicTensorProduct.tens (sa π v) (sa π v)) ((sa π v).map (·⁻¹))
    rw [← hS v h, tens_add_l, ← (wv v h).2, ← isobaricSatake_erase_add mW v, add_assoc]
  · show inI (W.erase π) τ + (RamanujanSelberg.inf π τ + sums ((RamanujanSelberg.inf π τ).map fun z => (RamanujanSelberg.inf π τ).sum - z) ((RamanujanSelberg.inf π τ).map (-·))) =
      sums (sums (RamanujanSelberg.inf π τ) (RamanujanSelberg.inf π τ)) ((RamanujanSelberg.inf π τ).map (-·))
    rw [← hSi τ, sums_add_l, ← wi, ← isobaricInfChar_erase_add mW τ, add_assoc]
end CyclicBaseChange.A
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical Kronecker
noncomputable section
namespace CyclicBaseChange.A
namespace SymmSquareLocalExactness
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open ArtinSatoTate (sa saI)
theorem centralCharacter_eq_det_three (S : SupercuspidalCorrespondenceExists) (x : Pt) (π : Cusp x.k (Fin 3)) {ω : Hecke x.k} (h : π.IsCC ω) (σ : x.W →* Mat 3 ℂ) (s : Smooth σ)
    (e : ch σ = chP x (π.par x)) (t) (w : x.W) : Z x (ω.cusp.par x) t w = (σ w).det := by
  have L := LocalCoefficients.locF_holds _ 3 π x.v
  rw [TotallyRealFunctoriality.CentralCharacterParameters.char_par' S x ω, Z_parQ LocalCoefficients.wlf x ((LocalCoefficients.habs _).2 ω |>.2 x.v).1]
  exact (((LocalCoefficients.recs S).1 x).cc _ _ _ _ σ L.1.1 (L.2.2.2.2.2.1 ω h) s e w).symm
theorem norm_tens {s t : Multiset ℂ} (hs : ∀ a ∈ s, ‖a‖ = 1) (ht : ∀ a ∈ t, ‖a‖ = 1) : ∀ a ∈ tens s t, ‖a‖ = 1 := fun a ha => by
  obtain ⟨x, hx, ha⟩ := Multiset.mem_bind.1 ha
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ha
  rw [norm_mul, hs x hx, ht y hy, one_mul]
end SymmSquareLocalExactness
open SymmSquareLocalExactness
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open ArtinSatoTate (sa saI)
theorem a1x (O : TotallyRealFunctoriality.Open) (c : A1c) (t5 : TemperedRankAtMostFive) (du : Dua) (pk : PlK) : A1x := fun k _ tr π0 h3 => by
  obtain ⟨⟨n, f⟩, hn, u⟩ := π0
  obtain rfl : n = 3 := h3
  have O2 := O.op4.op3.op2
  have I := O.core.gl
  let π : UC k := ⟨⟨3, f⟩, hn, u⟩
  have hp : 0 < 3 := by norm_num
  let P : CF k := cf f hp
  let ω : Hecke k := CMBaseChange.om P
  have hω : f.IsCC ω := f.exists_cc.choose_spec
  have ud : f.dual.Unitary := BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual (A := {P}) (fun _ m => by rw [Multiset.mem_singleton.1 m]; exact u)
    (cf f.dual hp) (by simp [dualI, P])
  have ut : (f.dual.tw ω).Unitary := BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ _ (CMBaseChange.UH_om_of_unitary u) ud
  let Y : UC k := ⟨⟨3, f.dual.tw ω⟩, hn, ut⟩
  have Tm0 : Tm {π} := t5 k tr π (by show 3 ≤ 5; omega)
  have n1 := TemperedFormProduct.eventually_norm_satake_eq_one_of_mem Tm0 (Multiset.mem_singleton_self π)
  have T := TemperedFormProduct.tpAE_of_eventually_norm_eq_one π n1
  have Te : TotallyRealAndCMFunctoriality.Tempered π := O2.tensorSymmetricClause_cmField k π tr (by show 3 ≤ 5; omega)
  have tp : CMBaseChange.IsTemperedAlmostEverywhere₃ ({TotallyRealFunctoriality.ofUnitaryCusp π} : AutomorphicTensorProduct.Isob k) := T.mono fun v e =>
    ⟨CyclicBaseChange.TemperedTensorCases.spherical_singleton_ofUnitaryCusp e.1, fun a ha => e.2 a (by rwa [CyclicBaseChange.TemperedTensorCases.isobaricSatake_singleton_ofUnitaryCusp] at ha)⟩
  obtain ⟨C, w, rk⟩ : ∃ C : AutomorphicTensorProduct.Isob k, AutomorphicTensorProduct.IsWeakTensorProduct₂ {TotallyRealFunctoriality.ofUnitaryCusp π} {TotallyRealFunctoriality.ofUnitaryCusp π} C ∧ AutomorphicTensorProduct.rank C = 3 * 3 := by
    rcases tr with t | t
    · have := t
      obtain ⟨B, r, sp, -⟩ := (TotallyRealFunctoriality.tensor O).1 k {TotallyRealFunctoriality.ofUnitaryCusp π} {TotallyRealFunctoriality.ofUnitaryCusp π} (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π)
      exact ⟨B, ((PolarisedDeformation.mm2.sph_ae' _).and (PolarisedDeformation.mm2.sph_ae' _)).mono fun v h => (sp v trivial h.1 h.2).2,
        by rw [r, TotallyRealFunctoriality.rank_one']⟩
    · have := t
      obtain ⟨B, r, sp, -⟩ := (TotallyRealFunctoriality.tensor O).2 k {TotallyRealFunctoriality.ofUnitaryCusp π} {TotallyRealFunctoriality.ofUnitaryCusp π} (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π)
      exact ⟨B, (((PolarisedDeformation.mm2.sph_ae' {TotallyRealFunctoriality.ofUnitaryCusp π}).and (PolarisedDeformation.mm2.sph_ae' {TotallyRealFunctoriality.ofUnitaryCusp π})).and
        (CyclicBaseChange.TemperedTensorCases.eventually_cofinite_conjPlace₄ (PolarisedDeformation.mm2.sph_ae' _))).mono fun v e => (sp v e.2 e.1.1 e.1.2).2, by rw [r, TotallyRealFunctoriality.rank_one']⟩
  have uC := CMBaseChange.uni O.core.gl k _ _ C (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π) tp w
  obtain ⟨X, rfl⟩ := CyclicBaseChange.TemperedTensorCases.lift C uC
  have fin := fun v => TemperedFormProduct.finite_parameter_eq_tensor O2.sch O2.smF O2.t3F tr π _ (X.map TotallyRealFunctoriality.ofUnitaryCusp) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π) uC w Te v
  have finX : ∀ v, (X.bind fun ρ => ρ.1.2.par (ptV k v)) = tenP (f.par (ptV k v)) (f.par (ptV k v)) := fun v =>
    (Multiset.bind_map _ _ _).symm.trans ((fin v).trans (congrArg _ (TotallyRealFunctoriality.localParameter_singleton_unitaryCusp v π)))
  have WX : ∀ᶠ v in cofinite, saI X v = tens (sa π v) (sa π v) := w.mono fun v e => by
    have a : AutomorphicTensorProduct.satI (X.map TotallyRealFunctoriality.ofUnitaryCusp) v = saI X v := CyclicBaseChange.TemperedTensorCases.isobaricSatake_map_ofUnitaryCusp X v
    rw [← a, e, CyclicBaseChange.TemperedTensorCases.isobaricSatake_singleton_ofUnitaryCusp]
    rfl
  have hY : ∀ᶠ v in cofinite, sa Y v = (sa π v).map fun a => (sa π v).prod * a⁻¹ := by
    filter_upwards [PolarisedDeformation.mm2.sph_ae' {TotallyRealFunctoriality.ofUnitaryCusp π}] with v s
    have s0 : (f.loc v).Sph := s _ (Multiset.mem_singleton_self _)
    obtain ⟨d1, d2⟩ := AutomorphicTensorProduct.sat_dual I.glob I.exp hp u s0
    obtain ⟨t, hl, e⟩ := CMBaseChange.centralCharacter_spherical I P s0
    have wv := (CMBaseChange.sph_tw I (cf f.dual hp) ud ω hl d1).2
    show AutomorphicTensorProduct.sat ((f.dual.tw ω).loc v) = (AutomorphicTensorProduct.sat (f.loc v)).map fun a => (AutomorphicTensorProduct.sat (f.loc v)).prod * a⁻¹
    refine wv.trans ?_
    show Multiset.map _ (AutomorphicTensorProduct.sat (f.dual.loc v)) = _
    rw [d2, Multiset.map_map]
    exact Multiset.map_congr rfl fun a _ => by
      show a⁻¹ * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-t) = _
      rw [show ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-t) = (AutomorphicTensorProduct.sat (f.loc v)).prod from e, mul_comm]
  have mem : Y ∈ X := c k tr π Y X rfl Tm0 WX hY
  have TX : ∀ ρ ∈ X, TotallyRealAndCMFunctoriality.Tempered ρ := fun ρ hρ => by
    have T' : RamanujanSelberg.IsTemperedAlmostEverywhere₄ ρ := TemperedFormProduct.tpAE_of_eventually_norm_eq_one ρ (by
      filter_upwards [WX, n1] with v a b z hz
      have : z ∈ saI X v := Multiset.mem_bind.2 ⟨ρ, hρ, hz⟩
      rw [a] at this
      exact norm_tens b b z this)
    exact O2.t4 k ρ tr (T'.mono fun v hv => (RamanujanSelberg.TemperedSatakeParameter.tempered_parameter_iff_of_spherical (TemperedFormProduct.hH O) ρ v hv.1).2 hv)
  obtain ⟨S0, rfl⟩ := Multiset.exists_cons_of_mem mem
  refine ⟨S0.map fun ρ => (ρ, (0 : ℝ)), Y, ω, fun p hp' => ?_, ?_, hω, rfl, HEq.rfl, fun v => ?_, fun tR w' => ?_, fun w' => ?_⟩
  · obtain ⟨ρ, -, rfl⟩ := Multiset.mem_map.1 hp'
    rfl
  · have e : 3 + (S0.map fun ρ => ρ.1.1).sum = 3 * 3 := by
      have h := rk
      simp only [AutomorphicTensorProduct.rank, Multiset.map_map, Multiset.map_cons, Multiset.sum_cons, Function.comp_def] at h
      exact h
    show ((S0.map fun ρ => (ρ, (0 : ℝ))).map fun p => p.1.1.1).sum = 6
    rw [Multiset.map_map]
    show (S0.map fun ρ => ρ.1.1).sum = 6
    omega
  · have e : (TotallyRealAndCMFunctoriality.isobaricLocalParameters (S0.map fun ρ => (ρ, (0 : ℝ)))).fin v = S0.bind fun ρ => ρ.1.2.par (ptV k v) := by
      simp [TotallyRealAndCMFunctoriality.isobaricLocalParameters, TotallyRealAndCMFunctoriality.cuspidalLocalParameters, Multiset.bind_map]
    have O3 := LocalCoefficients.Det.parOps O2.sch 3 (ptV k v) f
    have e2 : tenP (dualP (f.par (ptV k v))) (ω.cusp.par (ptV k v)) = Y.1.2.par (ptV k v) := by
      show _ = (f.dual.tw ω).par (ptV k v)
      rw [(LocalCoefficients.Det.parOps O2.sch 3 (ptV k v) f.dual).2.1 ω, O3.1, TotallyRealFunctoriality.CentralCharacterParameters.char_par' O2.sch]
    refine SymmSquareLocalExactness.sym2 (f.par (ptV k v)) (ω.cusp.par (ptV k v)) _ O3.2.2.2.2.1 (fun σ s e t w => centralCharacter_eq_det_three O2.sch _ f hω σ s e t w) ?_
    rw [e, e2, ← finX v, Multiset.cons_bind, add_comm]
  · have := tR
    have a := (TotallyRealFunctoriality.c2g O2.sch O2.smF O2.t3F O2.reX (CMBaseChange.uni O.core.gl) π _ _ (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π) w Te).2.2 w'
    rw [TotallyRealFunctoriality.realParameterOfSum_singleton_unitaryCusp] at a
    have e : (TotallyRealAndCMFunctoriality.isobaricLocalParameters (S0.map fun ρ => (ρ, (0 : ℝ)))).re w' = S0.bind fun ρ => ρ.1.2.parR w' := by
      simp [TotallyRealAndCMFunctoriality.isobaricLocalParameters, TotallyRealAndCMFunctoriality.cuspidalLocalParameters, Multiset.bind_map]
    rw [e]
    refine Eq.trans ?_ a
    show _ = ((Y ::ₘ S0).map TotallyRealFunctoriality.ofUnitaryCusp).bind fun ρ => ρ.f.parR w'
    rw [Multiset.bind_map, Multiset.cons_bind, add_comm]
    rfl
  · have e : (TotallyRealAndCMFunctoriality.isobaricLocalParameters (S0.map fun ρ => (ρ, (0 : ℝ)))).co w' = S0.bind fun ρ => ρ.1.2.parC w' := by
      simp [TotallyRealAndCMFunctoriality.isobaricLocalParameters, TotallyRealAndCMFunctoriality.cuspidalLocalParameters, Multiset.bind_map]
    rw [e]
    rcases tr with t | t
    · exact absurd (t.isReal w'.1) (InfinitePlace.not_isReal_iff_isComplex.2 w'.2)
    · have := t
      have e0 : ∀ w, BaseChangeAndInduction.Ar.complexPlaceParameters ({TotallyRealFunctoriality.ofUnitaryCusp π} : AutomorphicTensorProduct.Isob k) w = f.parC w := fun w => Multiset.singleton_bind _ _
      have tZ : ∀ w, ∀ x ∈ BaseChangeAndInduction.Ar.complexPlaceParameters ({TotallyRealFunctoriality.ofUnitaryCusp π} : AutomorphicTensorProduct.Isob k) w, x.2.re = 0 := fun w x hx =>
        Te.2.2 w x (by rw [e0] at hx; exact hx)
      have tB : ∀ w, ∀ x ∈ BaseChangeAndInduction.Ar.complexPlaceParameters ((Y ::ₘ S0).map TotallyRealFunctoriality.ofUnitaryCusp) w, x.2.re = 0 := fun w x hx => by
        obtain ⟨p, hp', hx⟩ := Multiset.mem_bind.1 hx
        obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 hp'
        exact (TX ρ hρ).2.2 w x hx
      have a := co_ex O.core.gl ArchimedeanWhittakerTheory.mb _ _ _ (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π) w tB tZ tZ w'
      have e1 : BaseChangeAndInduction.Ar.complexPlaceParameters ({TotallyRealFunctoriality.ofUnitaryCusp π} : AutomorphicTensorProduct.Isob k) w' = f.parC w' := Multiset.singleton_bind _ _
      rw [ArchimedeanWhittakerTheory.InfinityTypeSeparation.projectionDatum, e1] at a
      refine Eq.trans ?_ a
      show _ = ((Y ::ₘ S0).map TotallyRealFunctoriality.ofUnitaryCusp).bind fun ρ => ρ.f.parC w'
      rw [Multiset.bind_map, Multiset.cons_bind, add_comm]
      rfl
end CyclicBaseChange.A
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.L.UnitaryCuspFormChoice
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct SymmetricPowerDeduction.Loc
variable {k : Fld} [NumberField k] {n : ℕ}
theorem realParameter_twist_abs_imaginary (π : Cusp k (Fin n)) (t : ℝ) (w : RP k) :
    (π.twAbs (t * Complex.I)).parR w = tenP (l := locR) (π.parR w) {(.inl (false, t), 0)} := by
  rw [Cusp.twAbs_eq, ((LocalCoefficients.locInf k n π).1 w).2.2.2.1 _ false t 0 fun y => ?_]
  show ((abI _ : ℝ) : ℂ) ^ (t * Complex.I : ℂ) = _
  simp [abI, adelicDet, jR, chR, Pi.mulSingle_apply, apply_ite, Finset.prod_ite_eq']
theorem resRC_tensor_imaginary_twist (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) (t : ℝ) :
    restrictRealParameterToComplex (tenP (l := locR) φ {(.inl (false, t), 0)}) = (restrictRealParameterToComplex φ).map fun a => (a.1, a.2 + t * Complex.I) := by
  have h : ∀ a : SymmetricPowerDeduction.RI × ℝ, restrictRealParameterToComplex ((locR.ten a.1 (.inl (false, t))).map fun c => (c, a.2 + 0)) =
      (restrictRealParameterToComplex {a}).map fun a => (a.1, a.2 + t * Complex.I) := by
    rintro ⟨a | a, x⟩ <;> simp [locR, SymmetricPowerDeduction.RI.realWeilTensorDecomposition, restrictRealParameterToComplex] <;> ring_nf <;> simp
  show restrictRealParameterToComplex (φ.bind fun a => ({(.inl (false, t), 0)} : Multiset (SymmetricPowerDeduction.RI × ℝ)).bind fun b =>
    (locR.ten a.1 b.1).map fun c => (c, a.2 + b.2)) = _
  simp only [Multiset.singleton_bind]
  induction φ using Multiset.induction_on with
  | empty => simp [restrictRealParameterToComplex]
  | cons a φ ih =>
    have e1 : ∀ (x y : Multiset (SymmetricPowerDeduction.RI × ℝ)), restrictRealParameterToComplex (x + y) = restrictRealParameterToComplex x + restrictRealParameterToComplex y := fun x y => by simp [restrictRealParameterToComplex]
    have e2 : a ::ₘ φ = {a} + φ := rfl
    rw [Multiset.cons_bind, e1, ih, e2, e1, Multiset.map_add, ← h a]
theorem infChar_twist_abs_imaginary (π : Cusp k (Fin n)) (t : ℝ) (τ : k →+* ℂ) :
    (π.twAbs (t * Complex.I)).inf τ = (π.inf τ).map (· + t * Complex.I) := by
  simp only [Cusp.inf]
  split_ifs with hr hc
  · rw [realParameter_twist_abs_imaginary, resRC_tensor_imaginary_twist]
    simp only [pz, Multiset.map_map, Function.comp]
    exact Multiset.map_congr rfl fun a _ => by ring
  · rw [CMBaseChange.ArchimedeanSeparation.complexParameter_twAbs₂ LocalCoefficients.locInf]
    simp only [pz, Multiset.map_map, Function.comp]
    exact Multiset.map_congr rfl fun a _ => by ring
  · rw [CMBaseChange.ArchimedeanSeparation.complexParameter_twAbs₂ LocalCoefficients.locInf]
    simp only [antiholomorphicExponents, Multiset.map_map, Function.comp]
    exact Multiset.map_congr rfl fun a _ => by ring
theorem card_res (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Multiset.card (restrictRealParameterToComplex φ) = Multiset.card (ArtinSatoTate.wtP φ) := by
  induction φ using Multiset.induction_on with
  | empty => simp [restrictRealParameterToComplex, ArtinSatoTate.wtP]
  | cons a φ ih =>
    obtain ⟨a | a, x⟩ := a <;> simp_all [restrictRealParameterToComplex, ArtinSatoTate.wtP]
theorem card_inf (π : UC k) (τ : k →+* ℂ) : Multiset.card (π.1.2.inf τ) = π.1.1 := by
  simp only [Cusp.inf]
  split_ifs with hr hc
  · rw [pz, Multiset.card_map, card_res]; exact ArtinSatoTate.Wt.card_par π _
  · rw [pz, Multiset.card_map]; exact CMBaseChange.ArchimedeanSeparation.card_complexParameter LocalCoefficients.locInf _ _
  · rw [antiholomorphicExponents, Multiset.card_map]; exact CMBaseChange.ArchimedeanSeparation.card_complexParameter LocalCoefficients.locInf _ _
theorem norm_t (π : UC k) (h0 : ∑ τ, (π.1.2.inf τ).sum = 0) (t : ℝ) (e : π.1.2.twAbs (t * Complex.I) = π.1.2.dual) : t = 0 := by
  have h : ∑ τ : k →+* ℂ, ((π.1.2.twAbs (t * Complex.I)).inf τ).sum = ∑ τ : k →+* ℂ, (π.1.2.dual.inf τ).sum := by rw [e]
  simp only [infChar_twist_abs_imaginary, A.UnitaryCuspFormDual.inf_dual, Multiset.sum_map_add, Multiset.sum_map_neg', Multiset.map_id', Multiset.map_const',
    Multiset.sum_replicate, card_inf, Finset.sum_add_distrib, Finset.sum_neg_distrib, h0] at h
  have c : 0 < Fintype.card (k →+* ℂ) := by
    rw [NumberField.Embeddings.card]; exact Module.finrank_pos
  have p := π.2.1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, zero_add, neg_zero] at h
  have : (t : ℂ) = 0 := by
    have c' : (Fintype.card (k →+* ℂ) : ℂ) ≠ 0 := by exact_mod_cast c.ne'
    have p' : (π.1.1 : ℂ) ≠ 0 := by exact_mod_cast p.ne'
    simpa [c', p', Complex.I_ne_zero] using h
  exact_mod_cast this
end CyclicBaseChange.L.UnitaryCuspFormChoice
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.L.UnitaryCuspFormChoice
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open CyclicBaseChange.A CyclicBaseChange.A.TensorSquareMultisets
open ArtinSatoTate (sa saI pr)
open CyclicBaseChange.A.TemperedFormProduct (tens_sum)
variable {k : Fld} [NumberField k]
theorem abs_def (b : UC k) (t : ℝ) : b.abs t = ⟨⟨b.1.1, b.1.2.twAbs (t * Complex.I)⟩, b.2.1, b.2.2.abs t⟩ := UC.ext' (UC.abs_val b t)
theorem rk_abs (b : UC k) (t : ℝ) : (b.abs t).1.1 = b.1.1 := by rw [abs_def]
theorem sa_abs (I : AutomorphicTensorProduct.In) (b : UC k) (t : ℝ) (v : AutomorphicTensorProduct.Pl k) (h : RamanujanSelberg.sph b v) : RamanujanSelberg.sph (b.abs t) v ∧
    sa (b.abs t) v = (sa b v).map (· * (SymplecticTransfer.qv v : ℂ) ^ (-(t * Complex.I))) := by
  rw [abs_def]
  exact BaseChangeAndInduction.UnitarityOfLifts.sat_twAbs I.glob I.exp b.1.2 b.2.1 b.2.2 v h _
theorem q_unit (t : ℝ) (v : AutomorphicTensorProduct.Pl k) : ‖(SymplecticTransfer.qv v : ℂ) ^ (-(t * Complex.I))‖ = 1 := by
  have h : (0 : ℝ) < (SymplecticTransfer.qv v : ℝ) := SymplecticTransfer.residueCard_pos₃ v
  have : ((SymplecticTransfer.qv v : ℝ) : ℂ) = (SymplecticTransfer.qv v : ℂ) := by simp
  rw [← this, Complex.norm_cpow_eq_rpow_re_of_pos h]
  simp
theorem abs_neg (a b : UC k) (t : ℝ) (h : a = b.abs t) : b = a.abs (-t) := by
  subst h
  refine UC.ext' ?_
  rw [UC.abs_val, abs_def]
  simp only
  rw [AutomorphicRepresentationsGL.twAbs_add]
  have : (t : ℂ) * Complex.I + ((-t : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
  rw [this, AutomorphicRepresentationsGL.twAbs_zero]
theorem one_tw (I : AutomorphicTensorProduct.In) (ip : TemperedTraceOrthogonality) (mb : DirichletMeanRules₂) (pk : PlK) (du : Dua) {a b c : UC k} {Z : Multiset (UC k)} {t : ℝ}
    (ta : Tm {a}) (tb : Tm {b}) (tZ : Tm Z)
    (hZ : ∀ᶠ v in cofinite, saI Z v = AutomorphicTensorProduct.tens (sa a v) ((sa b v).map (·⁻¹)))
    (hc : c ∈ Z) (e : c = (UC.one k).abs t) : a = b.abs t := by
  obtain ⟨hp, h1, hU⟩ := pk k
  obtain ⟨-, -, D3, -, -⟩ := du k
  have G : ∀ᶠ v in cofinite, RamanujanSelberg.sph b v ∧ (∀ x ∈ sa b v, ‖x‖ = 1) ∧ saI Z v = AutomorphicTensorProduct.tens (sa a v) ((sa b v).map (·⁻¹)) := by
    filter_upwards [(hU b).1, (tempered_singleton_iff₂ b).1 tb, hZ] with v x y z using ⟨x, y, z⟩
  have tb' : Tm {b.abs t} := (tempered_singleton_iff₂ _).2 (G.mono fun v g x hx => by
    rw [(sa_abs I b t v g.1).2] at hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    rw [norm_mul, g.2.1 y hy, q_unit, one_mul])
  have tc : Tm {c} := tempered_of_subset (fun ρ h => by rw [Multiset.mem_singleton.1 h]; exact hc) tZ
  have E : pr Z {c} = pr {a} {b.abs t} := inner_multiplicity_congr_of_trace_eq ip mb pk tZ tc ta tb' (G.mono fun v g => by
    have c1 : sa c v = {(SymplecticTransfer.qv v : ℂ) ^ (-(t * Complex.I))} := by
      rw [e, (sa_abs I _ t v (D3.1 v).1).2, (D3.1 v).2]
      simp
    rw [tr_one c, tr_one a, tr_one (b.abs t), c1, tr, g.2.2, tens_sum, sum_inv _ g.2.1, (sa_abs I b t v g.1).2, Multiset.sum_singleton,
      Multiset.sum_map_mul_right, Multiset.map_id']
    simp only [map_mul]
    ring)
  rw [pr_singleton_right, pr_singleton_left] at E
  have : 0 < Multiset.count a {b.abs t} := by
    rw [← E]; exact Multiset.count_pos.2 hc
  exact Multiset.mem_singleton.1 (Multiset.count_pos.1 this)
theorem pick_rho {n : ℕ} (hn : 2 ≤ n) (π : UC k) (hπ : π.1.1 = n) (X : Multiset (UC k)) (hr : (X.map fun ρ => ρ.1.1).sum = n ^ 2)
    {o : UC k} (ho : o ∈ X) (h1 : o.1.1 = 1) : ∃ ρ ∈ X.erase o, ∀ t, ρ ≠ π.abs t := by
  by_contra h
  push Not at h
  have e : ((X.erase o).map fun ρ => ρ.1.1) = Multiset.replicate (Multiset.card (X.erase o)) n := by
    rw [Multiset.eq_replicate]
    refine ⟨by simp, fun b hb => ?_⟩
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 hb
    obtain ⟨t, rfl⟩ := h ρ hρ
    rw [rk_abs, hπ]
  have s : (X.map fun ρ => ρ.1.1).sum = 1 + Multiset.card (X.erase o) * n := by
    conv_lhs => rw [← Multiset.cons_erase ho]
    rw [Multiset.map_cons, Multiset.sum_cons, e, Multiset.sum_replicate, h1, smul_eq_mul]
  rw [hr] at s
  have d : n ∣ 1 := (Nat.dvd_add_left (Dvd.intro_left _ rfl)).1 (s ▸ Dvd.intro_left n (by ring) : n ∣ 1 + Multiset.card (X.erase o) * n)
  have := Nat.le_of_dvd one_pos d
  omega
section
open CyclicBaseChange.L
theorem dF_add (a b : Multiset ℂ) (x : ℂ) : dF (a + b) x = dF a x * dF b x := by simp [dF]
theorem isEntirePartialLFunction_congr {S : Finset (AutomorphicTensorProduct.Pl k)} {Y Y' : AutomorphicTensorProduct.Pl k → Multiset ℂ} {e : ℕ} {f : ℂ → ℂ} (h : ∀ v ∉ S, Y v = Y' v)
    (F : IsEntirePartialLFunction₂ S Y e f) : IsEntirePartialLFunction₂ S Y' e f := by
  refine ⟨F.1, F.2.1, fun s hs => ?_⟩
  obtain ⟨L, a, b⟩ := F.2.2 s hs
  refine ⟨L, ?_, b⟩
  convert a using 3 with v
  rw [h v.1 v.2]
theorem isEntirePartialLFunction_zero (S : Finset (AutomorphicTensorProduct.Pl k)) : IsEntirePartialLFunction₂ S (fun _ => 0) 0 fun _ => 1 := by
  refine ⟨differentiable_const _, fun a b => ⟨1, 0, fun s _ _ => by simp⟩, fun s _ => ⟨1, ?_, by simp⟩⟩
  simp [dF, hasProd_one]
theorem isEntirePartialLFunction_add {S : Finset (AutomorphicTensorProduct.Pl k)} {Y Y' : AutomorphicTensorProduct.Pl k → Multiset ℂ} {f g : ℂ → ℂ} (F : IsEntirePartialLFunction₂ S Y 0 f) (G : IsEntirePartialLFunction₂ S Y' 0 g) :
    IsEntirePartialLFunction₂ S (fun v => Y v + Y' v) 0 fun s => f s * g s := by
  refine ⟨F.1.mul G.1, fun a b => ?_, fun s hs => ?_⟩
  · obtain ⟨C, N, h⟩ := F.2.1 a b
    obtain ⟨C', N', h'⟩ := G.2.1 a b
    refine ⟨C * C', N + N', fun s p q => ?_⟩
    have e1 := h s p q
    have e2 := h' s p q
    rw [norm_mul, pow_add]
    calc ‖f s‖ * ‖g s‖ ≤ (C * (1 + |s.im|) ^ N) * (C' * (1 + |s.im|) ^ N') :=
          mul_le_mul e1 e2 (norm_nonneg _) ((norm_nonneg _).trans e1)
      _ = _ := by ring
  · obtain ⟨L, a, b⟩ := F.2.2 s hs
    obtain ⟨L', a', b'⟩ := G.2.2 s hs
    refine ⟨L * L', ?_, by simp only [pow_zero, one_mul] at b b' ⊢; rw [b, b']⟩
    convert a.mul a' using 2 with v
    rw [dF_add, mul_inv]
theorem exists_isEntirePartialLFunction_isobaric {S : Finset (AutomorphicTensorProduct.Pl k)} (W : Multiset (UC k)) (h : ∀ c ∈ W, ∃ f, IsEntirePartialLFunction₂ S (sa c) 0 f) : ∃ E, IsEntirePartialLFunction₂ S (saI W) 0 E := by
  induction W using Multiset.induction_on with
  | empty => exact ⟨_, isEntirePartialLFunction_congr (fun v _ => by simp [saI]) (isEntirePartialLFunction_zero S)⟩
  | cons c W ih =>
    obtain ⟨f, hf⟩ := h c (Multiset.mem_cons_self _ _)
    obtain ⟨E, hE⟩ := ih fun d hd => h d (Multiset.mem_cons_of_mem hd)
    exact ⟨_, isEntirePartialLFunction_congr (fun v _ => by simp [saI]) (isEntirePartialLFunction_add hf hE)⟩
end
end CyclicBaseChange.L.UnitaryCuspFormChoice
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.L.UnitaryCuspFormChoice
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open CyclicBaseChange.A CyclicBaseChange.A.TensorSquareMultisets
open ArtinSatoTate (sa saI pr)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k]
theorem nS (S : Finset (AutomorphicTensorProduct.Pl k)) : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.eventually_cofinite_notMem
theorem hasControlledRamification_mono (cb : ConductorControlBasic) {S : Finset (AutomorphicTensorProduct.Pl k)} {l l' : AutomorphicTensorProduct.Pl k → ℕ} {μ μ' : (k →+* ℂ) → ℝ} {a : CF k} (h : HasControlledRamification S l μ a)
    (hμ : ∀ τ, 0 ≤ μ τ) (hl : ∀ v, l v ≤ l' v) (hm : ∀ τ, μ τ ≤ μ' τ) : HasControlledRamification S l' μ' a := by
  obtain ⟨_, c⟩ := cb a.rk
  exact (c k S l μ a rfl hμ).2.2.2.1 l' μ' hl hm h
theorem eq_abs_of_du (a b : UC k) (t : ℝ) (h : RankinSelbergTheory.Du a.1.2 b.1.2.dual t) : a = b.abs (-t) := by
  obtain ⟨⟨n, f⟩, ha⟩ := a
  obtain ⟨⟨m, g⟩, hb⟩ := b
  obtain ⟨h, e⟩ := h
  dsimp only at h g f
  subst h
  have := congrArg Cusp.dual e
  refine UC.ext' ?_
  rw [UC.abs_val]
  dsimp only at this ⊢
  rw [BaseChangeAndInduction.CuspFormLocalComponents₂.dual_twAbs, Cusp.dual_dual, Cusp.dual_dual] at this
  have e' : ((-t : ℝ) : ℂ) * Complex.I = -(t * Complex.I) := by push_cast; ring
  rw [e', this]
theorem ofUnitaryCusp_inj {a b : UC k} (h : TotallyRealFunctoriality.ofUnitaryCusp a = TotallyRealFunctoriality.ofUnitaryCusp b) : a = b := UC.ext' (congrArg (fun x : CF k => x.1) h)
theorem satake_singleton_ofUnitaryCusp (c : UC k) (v : AutomorphicTensorProduct.Pl k) : satI {TotallyRealFunctoriality.ofUnitaryCusp c} v = sa c v := by simp [satI, sa, TotallyRealFunctoriality.ofUnitaryCusp]
theorem satake_map_ofUnitaryCusp (X : Multiset (UC k)) (v : AutomorphicTensorProduct.Pl k) : satI (X.map TotallyRealFunctoriality.ofUnitaryCusp) v = saI X v := by
  simp only [satI, saI, Multiset.bind_map]; rfl
theorem rank_map (X : Multiset (UC k)) : rank (X.map TotallyRealFunctoriality.ofUnitaryCusp) = (X.map fun ρ => ρ.1.1).sum := by
  simp only [rank, Multiset.map_map]; rfl
theorem support_tensor_le_level (I : AutomorphicTensorProduct.In) {N C : ℕ} (hC : ∀ (x : Pt) ψ (S T U : Multiset (Cl x)) (l : ℕ) (c : ℂ), GoodPsi x ψ → AllCuspidal S → AllCuspidal T → AllCuspidal U →
    BaseChangeAndInduction.rk S ≤ N → BaseChangeAndInduction.rk T ≤ N → BaseChangeAndInduction.rk U ≤ N → AllHaveCongruenceFixedVector S l → AllHaveCongruenceFixedVector T l → c ≠ 0 →
    (∀ χ : Chr x, Continuous χ → MeromorphicEq (multisetGammaFactor (U.map (tw χ)) {ch 1} ψ) fun s => c * multisetGammaFactor (S.map (tw χ)) T ψ s) →
    AllHaveCongruenceFixedVector U (C * (l + cψ ψ + 1))) (π : CF k) (A : AutomorphicTensorProduct.Isob k) (uπ : π.f.Unitary) (uA : AutomorphicTensorProduct.Unit A) (W : IsWeakTensorProduct₂ {π} {π} A)
    (hπ : π.rk ≤ N) (hA : rank A ≤ N) (v : AutomorphicTensorProduct.Pl k) (l : ℕ) (h : AllHaveCongruenceFixedVector (isobaricSupport {π} v) l) : AllHaveCongruenceFixedVector (isobaricSupport A v) (C * (l + cψ (ψv v) + 1)) := by
  have u1 : AutomorphicTensorProduct.Unit {π} := fun a ha => by rw [Multiset.mem_singleton.1 ha]; exact uπ
  obtain ⟨c, hc⟩ := I.weakProductFinitePlacesNonunitary₂ k {π} {π} A u1 u1 W
  have cuspCondition₂ : ∀ B : AutomorphicTensorProduct.Isob k, AllCuspidal (isobaricSupport B v) := fun B a ha => by
    obtain ⟨b, -, hb⟩ := Multiset.mem_bind.1 ha
    exact LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp (by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent]; exact b.2) a hb
  have r1 : BaseChangeAndInduction.rk (isobaricSupport {π} v) ≤ N := by rw [AutomorphicTensorProduct.rk_isobaricSupport]; simpa [rank] using hπ
  refine hC _ _ _ _ _ l (c v) (WeilDeligneTheory.F.psi_good _) (cuspCondition₂ _) (cuspCondition₂ _) (cuspCondition₂ _) r1 r1 (by rw [AutomorphicTensorProduct.rk_isobaricSupport]; exact hA) h h (hc v).1 fun χ k => ?_
  have := (hc v).2 χ k
  rwa [isobaricTwistedLocalGamma, AutomorphicTensorProduct.isobaricSupport_one, isobaricTwistedLocalGamma] at this
theorem exists_isEntirePartialLFunction_of_ne_abs (dua : Dua) (rs : RankinSelbergFunctionsExist) {S : Finset (AutomorphicTensorProduct.Pl k)} (c : UC k) (hs : ∀ v ∉ S, RamanujanSelberg.sph c v)
    (hn : ∀ t, c ≠ (UC.one k).abs t) : ∃ f, IsEntirePartialLFunction₂ S (sa c) 0 f := by
  obtain ⟨-, -, D3, -, -⟩ := dua k
  have ne : TotallyRealFunctoriality.ofUnitaryCusp c ≠ TotallyRealFunctoriality.ofUnitaryCusp (UC.one k) := fun e => hn 0 (by rw [UC.abs_zero]; exact ofUnitaryCusp_inj e)
  obtain ⟨h1, f, F, -⟩ := rs k S (TotallyRealFunctoriality.ofUnitaryCusp c) (TotallyRealFunctoriality.ofUnitaryCusp (UC.one k)) c.2.2 (UC.one k).2.2 (fun v hv => ⟨hs v hv, (D3.1 v).1⟩)
    (Or.inr fun t d => hn (-t) (eq_abs_of_du c (UC.one k) t d))
  rw [if_neg ne] at F
  refine ⟨f, isEntirePartialLFunction_congr (fun v hv => ?_) F⟩
  rw [h1 v hv, satake_singleton_ofUnitaryCusp, satake_singleton_ofUnitaryCusp, (D3.1 v).2]
  simp only [tn, inv_one, Multiset.map_singleton, mul_one]
  exact (Multiset.bind_singleton _ (fun a => a)).trans (Multiset.map_id' _)
end CyclicBaseChange.L.UnitaryCuspFormChoice
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.L
namespace UnitaryCuspFormChoice
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open CyclicBaseChange.A CyclicBaseChange.A.TensorSquareMultisets
open ArtinSatoTate (sa saI pr)
open CyclicBaseChange.A.TemperedFormProduct (tens_sum tens_card eventually_norm_satake_eq_one_of_mem)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k]
theorem pairs {P : CF k → CF k → Prop} {o π π' : CF k} (h1 : P o π) (h2 : P π o) (h3 : P o π') (h4 : P π' o) (h5 : P π π')
    (h6 : P π' π) : ∀ a ∈ [o, π, π'], ∀ b ∈ [o, π, π'], a ≠ b → P a b := by
  intro a ha b hb hab
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> first | exact absurd rfl hab | assumption
theorem rank_eq_of_du {n m : ℕ} {a : Cusp k (Fin n)} {b : Cusp k (Fin m)} {t : ℝ} (d : RankinSelbergTheory.Du a b t) : n = m := let ⟨h, _⟩ := d; h
theorem satake_singleton_eq_local (a : CF k) (v : AutomorphicTensorProduct.Pl k) : satI {a} v = AutomorphicTensorProduct.sat (a.f.loc v) := by simp [satI]
theorem one_self_dual_pairwise_not_twist (I : AutomorphicTensorProduct.In) (cb : ConductorControlBasic) {n : ℕ} (hn : 2 ≤ n) {C : ℕ} (hC : 1 ≤ C) {S : Finset (AutomorphicTensorProduct.Pl k)} {l : AutomorphicTensorProduct.Pl k → ℕ}
    {μ : (k →+* ℂ) → ℝ} (π : CF k) (hr : π.rk = n) (hμ : ∀ τ, 0 ≤ μ τ) (hc : HasControlledRamification S l μ π) (ht : TpO S π)
    (h0 : ∑ τ, (π.f.inf τ).sum = 0) (hne : du π ≠ π) :
    (du π).rk ≤ n ^ 2 ∧ HasControlledRamification S (fun v => C * (l v + cψ (ψv v) + 1)) (fun τ => 2 * μ τ) (du π) ∧ TpO S (du π) ∧
    TotallyRealFunctoriality.ofUnitaryCusp (UC.one k) ≠ du π ∧ π ≠ du π ∧
    (∀ a ∈ [TotallyRealFunctoriality.ofUnitaryCusp (UC.one k), π, du π], ∀ b ∈ [TotallyRealFunctoriality.ofUnitaryCusp (UC.one k), π, du π], a ≠ b → ∀ t, ¬ RankinSelbergTheory.Du a.f b.f.dual t) := by
  have hu := hc.1
  have r1 : (TotallyRealFunctoriality.ofUnitaryCusp (UC.one k)).rk = 1 := rfl
  have r2 : (du π).rk = n := hr
  have N : ∀ t : ℝ, π.f.twAbs (t * Complex.I) = π.f.dual → False := fun t e => by
    have t0 := norm_t (⟨π.1, π.2, hu⟩ : UC k) h0 t e
    subst t0
    have e2 : π.f.dual = π.f := by
      rw [← e]
      simp [AutomorphicRepresentationsGL.twAbs_zero]
    apply hne
    have : cf π.f.dual π.2 = cf π.f π.2 := by rw [e2]
    exact this
  refine ⟨by rw [r2]; nlinarith, ?_, fun v hv α hα => ?_, fun e => ?_, hne.symm, pairs ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have C1 : HasControlledRamification S l μ (du π) := by
      obtain ⟨_, c⟩ := cb π.rk
      exact (c k S l μ π rfl hμ).2.1 hc
    refine hasControlledRamification_mono cb C1 hμ (fun v => ?_) (fun τ => by linarith [hμ τ])
    calc l v ≤ 1 * (l v + cψ (ψv v) + 1) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ hC
  · have e := (BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp π.f π.2 hu v (hc.2.1 v hv)).2
    rw [satake_singleton_eq_local] at hα
    have hα' : α ∈ AutomorphicTensorProduct.sat (π.f.dual.loc v) := hα
    rw [e] at hα'
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hα'
    rw [norm_inv, ht v hv β (by rw [satake_singleton_eq_local]; exact hβ), inv_one]
  · have := congrArg (fun a : CF k => a.rk) e
    simp only [r1, r2] at this
    omega
  · intro t d; have := rank_eq_of_du d; omega
  · intro t d; have := rank_eq_of_du d; omega
  · intro t d; have := rank_eq_of_du d; omega
  · intro t d; have := rank_eq_of_du d; omega
  · rintro t ⟨h, e⟩
    have e' : π.f.dual.dual.twAbs (t * Complex.I) = π.f.dual := e
    rw [Cusp.dual_dual] at e'
    exact N t e'
  · rintro t ⟨h, e⟩
    have e' : π.f.dual.twAbs (t * Complex.I) = π.f.dual.dual := e
    have e3 := congrArg Cusp.dual e'
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.dual_twAbs, Cusp.dual_dual] at e3
    refine N (-t) ?_
    have e2 : ((-t : ℝ) : ℂ) * Complex.I = -(t * Complex.I) := by push_cast; ring
    rw [e2]
    exact e3
theorem one_pair_pairwise_not_twist (I : AutomorphicTensorProduct.In) (te : TensorProductExists₃) (ip : TemperedTraceOrthogonality) (dua : Dua) (pk : PlK) (mb : DirichletMeanRules₂) (cb : ConductorControlBasic) (rs : RankinSelbergFunctionsExist) {n Cx : ℕ} (hn : 2 ≤ n)
    (hCx : ∀ (x : Pt) ψ (S T U : Multiset (Cl x)) (l : ℕ) (c : ℂ), GoodPsi x ψ → AllCuspidal S → AllCuspidal T → AllCuspidal U →
      BaseChangeAndInduction.rk S ≤ n ^ 2 → BaseChangeAndInduction.rk T ≤ n ^ 2 → BaseChangeAndInduction.rk U ≤ n ^ 2 → AllHaveCongruenceFixedVector S l → AllHaveCongruenceFixedVector T l → c ≠ 0 →
      (∀ χ : Chr x, Continuous χ → MeromorphicEq (multisetGammaFactor (U.map (tw χ)) {ch 1} ψ) fun s => c * multisetGammaFactor (S.map (tw χ)) T ψ s) →
      AllHaveCongruenceFixedVector U (Cx * (l + cψ ψ + 1)))
    (hk : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k) {S : Finset (AutomorphicTensorProduct.Pl k)} {l : AutomorphicTensorProduct.Pl k → ℕ} {μ : (k →+* ℂ) → ℝ} (π : CF k) (hr : π.rk = n) (hμ : ∀ τ, 0 ≤ μ τ)
    (hc : HasControlledRamification S l μ π) (ht : TpO S π) (hd : du π = π) :
    ∃ π' : CF k, π'.rk ≤ n ^ 2 ∧ HasControlledRamification S (fun v => (Cx + 1 : ℕ) * (l v + cψ (ψv v) + 1)) (fun τ => 2 * μ τ) π' ∧ TpO S π' ∧
    TotallyRealFunctoriality.ofUnitaryCusp (UC.one k) ≠ π ∧ TotallyRealFunctoriality.ofUnitaryCusp (UC.one k) ≠ π' ∧ π ≠ π' ∧
    (∀ a ∈ [TotallyRealFunctoriality.ofUnitaryCusp (UC.one k), π, π'], ∀ b ∈ [TotallyRealFunctoriality.ofUnitaryCusp (UC.one k), π, π'], a ≠ b → ∀ t, ¬ RankinSelbergTheory.Du a.f b.f.dual t) ∧
    (π' = du π ∨ du π = π ∧ ∃ E E' : ℂ → ℂ, ∃ Y Y' : AutomorphicTensorProduct.Pl k → Multiset ℂ, IsEntirePartialLFunction₂ S Y 0 E ∧ IsEntirePartialLFunction₂ S Y' 0 E' ∧
      ∀ v ∉ S, pt2 π (du π') v = satI {π} v + Y v ∧ pt2 π' (du π) v = satI {π} v + Y' v) := by
  obtain ⟨hp, h1, hU⟩ := pk k
  obtain ⟨D1, -, D3, -, -⟩ := dua k
  obtain ⟨πU, rfl⟩ : ∃ πU : UC k, TotallyRealFunctoriality.ofUnitaryCusp πU = π := ⟨⟨π.1, π.2, hc.1⟩, rfl⟩
  have hs : ∀ v ∉ S, RamanujanSelberg.sph πU v := hc.2.1
  have un : ∀ v ∉ S, ∀ a ∈ sa πU v, ‖a‖ = 1 := fun v hv a ha => ht v hv a (by rw [satake_singleton_ofUnitaryCusp]; exact ha)
  have tπ : Tm {πU} := (tempered_singleton_iff₂ _).2 ((nS S).mono un)
  have inv : ∀ v ∉ S, (sa πU v).map (·⁻¹) = sa πU v := fun v hv => by
    have e := (BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp πU.1.2 πU.2.1 πU.2.2 v (hs v hv)).2
    have d : satI {du (TotallyRealFunctoriality.ofUnitaryCusp πU)} v = satI {TotallyRealFunctoriality.ofUnitaryCusp πU} v := by rw [hd]
    rw [satake_singleton_ofUnitaryCusp, satake_singleton_eq_local] at d
    have d' : AutomorphicTensorProduct.sat (πU.1.2.dual.loc v) = sa πU v := d
    exact e.symm.trans d'
  have real : ∀ v ∉ S, conj (sa πU v).sum = (sa πU v).sum := fun v hv => by rw [← sum_inv _ (un v hv), inv v hv]
  obtain ⟨X, hX⟩ := te k hk {πU} {πU} tπ
  have xv : ∀ v ∉ S, AllSphericalAt X v ∧ saI X v = AutomorphicTensorProduct.tens (sa πU v) (sa πU v) := fun v hv => by
    have := hX.1 v ((spherical_singleton_iff₂ πU v).2 (hs v hv)) ((spherical_singleton_iff₂ πU v).2 (hs v hv))
    rwa [isobaricSatake_singleton₅] at this
  have tX := tempered_of_isT pk hX tπ tπ
  have o1 : ∀ v, tr {UC.one k} v = 1 := fun v => by rw [tr_one, (D3.1 v).2]; simp
  have t1 : Tm {UC.one k} := (tempered_singleton_iff₂ _).2 (.of_forall fun v a ha => by
    rw [(D3.1 v).2] at ha
    simp [Multiset.mem_singleton.1 ha])
  have cnt : X.count (UC.one k) = 1 := by
    have E : pr X {UC.one k} = pr {πU} {πU} := inner_multiplicity_congr_of_trace_eq ip mb pk tX t1 tπ tπ ((nS S).mono fun v hv => by
      rw [o1, tr_one, real v hv, tr, (xv v hv).2, tens_sum]; simp)
    rwa [pr_singleton_right, pr_singleton_left, Multiset.count_singleton_self] at E
  have ho : UC.one k ∈ X := Multiset.count_pos.1 (by omega)
  have hrk : (X.map fun ρ => ρ.1.1).sum = n ^ 2 := by
    obtain ⟨v, hv⟩ := exists_ev mb pk (nS S)
    have a := congrArg Multiset.card (xv v hv).2
    rw [tens_card, ((hU πU).2 v (hs v hv)).2.1, saI, Multiset.card_bind] at a
    have b : (X.map (Multiset.card ∘ fun ρ => sa ρ v)) = X.map fun ρ => ρ.1.1 :=
      Multiset.map_congr rfl fun ρ h => ((hU ρ).2 v ((xv v hv).1 ρ h)).2.1
    rw [b] at a
    rw [a, sq]
    exact congrArg₂ (· * ·) hr hr
  obtain ⟨ρ, hρ, hnt⟩ := pick_rho hn πU hr X hrk ho D3.2.2
  have hρX := Multiset.mem_of_mem_erase hρ
  have hZX : ∀ᶠ v in cofinite, saI X v = AutomorphicTensorProduct.tens (sa πU v) ((sa πU v).map (·⁻¹)) := (nS S).mono fun v hv => by
    rw [inv v hv]; exact (xv v hv).2
  have no1 : ∀ t, ρ ≠ (UC.one k).abs t := fun t e => by
    have a := one_tw I ip mb pk dua tπ tπ tX hZX hρX e
    have t0 := UC.abs_eq a
    rw [t0, UC.abs_zero] at e
    rw [e] at hρ
    have := Multiset.count_pos.2 hρ
    rw [Multiset.count_erase_self, cnt] at this
    omega
  have tρ : Tm {ρ} := (tempered_singleton_iff₂ ρ).2 (eventually_norm_satake_eq_one_of_mem tX hρX)
  have hsρ : ∀ v ∉ S, RamanujanSelberg.sph ρ v := fun v hv => (xv v hv).1 ρ hρX
  have uρ : ∀ v ∉ S, ∀ a ∈ sa ρ v, ‖a‖ = 1 := fun v hv a ha =>
    tens_unit (un v hv) (un v hv) a (by rw [← (xv v hv).2]; exact Multiset.mem_bind.2 ⟨ρ, hρX, ha⟩)
  obtain ⟨ρs, -, sρ, -⟩ := D1 ρ
  have tρs := tempered_of_satake_inv pk ρ ρs sρ tρ
  obtain ⟨Z, hZ⟩ := te k hk {πU} {ρs} tπ
  obtain ⟨Z', hZ'⟩ := te k hk {ρ} {πU} tρ
  have zv : ∀ v ∉ S, AllSphericalAt Z v ∧ saI Z v = AutomorphicTensorProduct.tens (sa πU v) ((sa ρ v).map (·⁻¹)) := fun v hv => by
    have := hZ.1 v ((spherical_singleton_iff₂ πU v).2 (hs v hv)) ((spherical_singleton_iff₂ ρs v).2 ((sρ v).1.2 (hsρ v hv)))
    rwa [isobaricSatake_singleton₅, isobaricSatake_singleton₅, (sρ v).2 (hsρ v hv)] at this
  have zv' : ∀ v ∉ S, AllSphericalAt Z' v ∧ saI Z' v = AutomorphicTensorProduct.tens (sa ρ v) ((sa πU v).map (·⁻¹)) := fun v hv => by
    have := hZ'.1 v ((spherical_singleton_iff₂ ρ v).2 (hsρ v hv)) ((spherical_singleton_iff₂ πU v).2 (hs v hv))
    rw [isobaricSatake_singleton₅, isobaricSatake_singleton₅] at this
    rw [inv v hv]
    exact this
  have tZ := tempered_of_isT pk hZ tπ tρs
  have tZ' := tempered_of_isT pk hZ' tρ tπ
  have c0 : 0 < X.count ρ := Multiset.count_pos.2 hρX
  have πZ : πU ∈ Z := by
    have E : pr Z {πU} = pr X {ρ} := inner_multiplicity_congr_of_trace_eq ip mb pk tZ tπ tX tρ ((nS S).mono fun v hv => by
      rw [tr_one πU, tr_one ρ, tr, tr, (zv v hv).2, (xv v hv).2, tens_sum, tens_sum, sum_inv _ (uρ v hv), real v hv]
      ring)
    rw [pr_singleton_right, pr_singleton_right] at E
    exact Multiset.count_pos.1 (E ▸ c0)
  have πZ' : πU ∈ Z' := by
    have E : pr Z' {πU} = pr {ρ} X := inner_multiplicity_congr_of_trace_eq ip mb pk tZ' tπ tρ tX ((nS S).mono fun v hv => by
      rw [tr_one πU, tr_one ρ, tr, tr, (zv' v hv).2, (xv v hv).2, tens_sum, tens_sum, sum_inv _ (un v hv)]
      simp only [map_mul, real v hv]
      ring)
    rw [pr_singleton_right, pr_singleton_left] at E
    exact Multiset.count_pos.1 (E ▸ c0)
  have hZa : ∀ᶠ v in cofinite, saI Z v = AutomorphicTensorProduct.tens (sa πU v) ((sa ρ v).map (·⁻¹)) := (nS S).mono fun v hv => (zv v hv).2
  have hZa' : ∀ᶠ v in cofinite, saI Z' v = AutomorphicTensorProduct.tens (sa ρ v) ((sa πU v).map (·⁻¹)) := (nS S).mono fun v hv => (zv' v hv).2
  obtain ⟨E, hE⟩ : ∃ E, IsEntirePartialLFunction₂ S (saI (Z.erase πU)) 0 E := exists_isEntirePartialLFunction_isobaric _ fun c h => exists_isEntirePartialLFunction_of_ne_abs dua rs c
    (fun v hv => (zv v hv).1 c (Multiset.mem_of_mem_erase h))
    fun t e => hnt (-t) (abs_neg _ _ _ (one_tw I ip mb pk dua tπ tρ tZ hZa (Multiset.mem_of_mem_erase h) e))
  obtain ⟨E', hE'⟩ : ∃ E, IsEntirePartialLFunction₂ S (saI (Z'.erase πU)) 0 E := exists_isEntirePartialLFunction_isobaric _ fun c h => exists_isEntirePartialLFunction_of_ne_abs dua rs c
    (fun v hv => (zv' v hv).1 c (Multiset.mem_of_mem_erase h))
    fun t e => hnt t (one_tw I ip mb pk dua tρ tπ tZ' hZa' (Multiset.mem_of_mem_erase h) e)
  have nd1 : ∀ t, ¬ RankinSelbergTheory.Du (TotallyRealFunctoriality.ofUnitaryCusp πU).f (TotallyRealFunctoriality.ofUnitaryCusp ρ).f.dual t := fun t d => hnt _ (abs_neg _ _ _ (eq_abs_of_du πU ρ t d))
  have nd2 : ∀ t, ¬ RankinSelbergTheory.Du (TotallyRealFunctoriality.ofUnitaryCusp ρ).f (TotallyRealFunctoriality.ofUnitaryCusp πU).f.dual t := fun t d => hnt _ (eq_abs_of_du ρ πU t d)
  have R1 := (rs k S (TotallyRealFunctoriality.ofUnitaryCusp πU) (TotallyRealFunctoriality.ofUnitaryCusp ρ) πU.2.2 ρ.2.2 (fun v hv => ⟨hs v hv, hsρ v hv⟩) (Or.inr nd1)).1
  have R2 := (rs k S (TotallyRealFunctoriality.ofUnitaryCusp ρ) (TotallyRealFunctoriality.ofUnitaryCusp πU) ρ.2.2 πU.2.2 (fun v hv => ⟨hsρ v hv, hs v hv⟩) (Or.inr nd2)).1
  have hn1 : (TotallyRealFunctoriality.ofUnitaryCusp πU).rk ≠ 1 := by omega
  have hle : ρ.1.1 ≤ n ^ 2 := by
    rw [← hrk]
    exact Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hρX)
  have ctl : HasControlledRamification S (fun v => Cx * (l v + cψ (ψv v) + 1)) (fun τ => 2 * μ τ) (TotallyRealFunctoriality.ofUnitaryCusp ρ) := by
    refine ⟨ρ.2.2, hsρ, fun v hv => ?_, fun τ z hz => ?_⟩
    · have W : IsWeakTensorProduct₂ {TotallyRealFunctoriality.ofUnitaryCusp πU} {TotallyRealFunctoriality.ofUnitaryCusp πU} (X.map TotallyRealFunctoriality.ofUnitaryCusp) := (nS S).mono fun v hv => by
        rw [satake_map_ofUnitaryCusp, satake_singleton_ofUnitaryCusp]; exact (xv v hv).2
      have A := support_tensor_le_level I hCx (TotallyRealFunctoriality.ofUnitaryCusp πU) (X.map TotallyRealFunctoriality.ofUnitaryCusp) πU.2.2
        (fun a ha => by obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 ha; exact c.2.2) W
        (by rw [hr]; nlinarith) (by rw [rank_map, hrk]) v (l v) (hc.2.2.1 v hv)
      exact fun a ha => A a (Multiset.mem_bind.2 ⟨TotallyRealFunctoriality.ofUnitaryCusp ρ, Multiset.mem_map_of_mem _ hρX, by simpa [isobaricSupport] using ha⟩)
    · have m : z ∈ inI X τ := Multiset.mem_bind.2 ⟨ρ, hρX, hz⟩
      rw [hX.2 τ, isobaricInfChar_singleton] at m
      obtain ⟨a, ha, hb⟩ := Multiset.mem_bind.1 m
      obtain ⟨b, hb2, rfl⟩ := Multiset.mem_map.1 hb
      have e1 := hc.2.2.2 τ a ha
      have e2 := hc.2.2.2 τ b hb2
      have := norm_add_le a b
      linarith
  refine ⟨TotallyRealFunctoriality.ofUnitaryCusp ρ, hle, hasControlledRamification_mono cb ctl (fun τ => by linarith [hμ τ]) (fun v => Nat.mul_le_mul_right _ (Nat.le_succ _)) fun τ => le_rfl,
    fun v hv a ha => uρ v hv a (by rwa [satake_singleton_ofUnitaryCusp] at ha), fun e => hn1 (congrArg (fun a : CF k => a.rk) e).symm,
    fun e => no1 0 (by rw [UC.abs_zero]; exact (ofUnitaryCusp_inj e).symm),
    fun e => hnt 0 (by rw [UC.abs_zero]; exact (ofUnitaryCusp_inj e).symm),
    pairs ?_ ?_ ?_ ?_ ?_ ?_, Or.inr ⟨hd, E, E', _, _, hE, hE', fun v hv => ⟨?_, ?_⟩⟩⟩
  · intro t d; exact hn1 (rank_eq_of_du d).symm
  · intro t d; exact hn1 (rank_eq_of_du d)
  · intro t d; exact no1 _ (abs_neg _ _ _ (eq_abs_of_du _ ρ t d))
  · intro t d; exact no1 _ (eq_abs_of_du ρ _ t d)
  · exact nd1
  · exact nd2
  · rw [R1 v hv, satake_singleton_ofUnitaryCusp, satake_singleton_ofUnitaryCusp]
    exact (zv v hv).2.symm.trans ((isobaricSatake_erase_add πZ v).symm.trans (add_comm _ _))
  · rw [R2 v hv, satake_singleton_ofUnitaryCusp, satake_singleton_ofUnitaryCusp]
    exact (zv' v hv).2.symm.trans ((isobaricSatake_erase_add πZ' v).symm.trans (add_comm _ _))
end UnitaryCuspFormChoice
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryCuspFormChoice in
theorem pick (I : AutomorphicTensorProduct.In) (te : A.TensorProductExists₃) (ip : A.TemperedTraceOrthogonality) (dua : A.Dua) (pk : A.PlK) (mb : A.DirichletMeanRules₂) (lx : CuspidalTripleLevelBound) (cb : ConductorControlBasic) (rs : RankinSelbergFunctionsExist) : Pick := fun n hn => by
  obtain ⟨Cx, hCx⟩ := lx (n ^ 2)
  refine ⟨Cx + 1, fun k _ hk S l μ π hr hμ hc ht h0 => ?_⟩
  intro o
  by_cases hd : du π = π
  · exact one_pair_pairwise_not_twist I te ip dua pk mb cb rs hn hCx hk π hr hμ hc ht hd
  · obtain ⟨a, b, c, d, e, f⟩ := one_self_dual_pairwise_not_twist I cb hn (C := Cx + 1) (by omega) π hr hμ hc ht h0 hd
    refine ⟨du π, a, b, c, fun h => ?_, d, e, f, Or.inl rfl⟩
    have := congrArg (fun a : CF k => a.rk) h
    have r1 : (TotallyRealFunctoriality.ofUnitaryCusp (UC.one k)).rk = 1 := rfl
    simp only [o, r1, hr] at this
    omega
end CyclicBaseChange.L
end
end
section
namespace CyclicBaseChange.A
theorem flickerIntegralPole_holds : FlickerIntegralPole := asP (globP dominatedFamilyContinuation_holds) (dist hkE)
theorem asF' (I : AutomorphicTensorProduct.In) : AsF := asF I flickerIntegralPole_holds (unramifiedHeckeExtension_of_extension (SolubleTowers.extC SolubleTowers.extA)) (splitStrongMultiplicityOne_of_split (SolubleTowers.splitC I))
theorem plK' : PlK := plK logEulerProductOrderEqMean_holds
theorem ip' : TemperedTraceOrthogonality := ip logEulerProductOrderEqMean_holds meanB plK'
variable (O : TotallyRealFunctoriality.Open)
include O
theorem bCq' : BCq := bCq O.core.gl O.bcW ip' dual_cusp_form_properties meanB plK'
theorem fS' : FrobeniusSchurSign := fS (frobeniusSchurCM_of (asF' O.core.gl) (bCq' O) logEulerProductOrderEqMean_holds meanB besselInequality_holds plK') (bCq' O) meanB besselInequality_holds plK'
theorem a1c' : A1c := a1c (fS' O) ip' (tensorProductExists_of_hypotheses O) dual_cusp_form_properties meanB plK'
theorem a1' : A1 := a1 (a1c' O) ip' (tensorProductExists_of_hypotheses O) dual_cusp_form_properties meanB plK'
end CyclicBaseChange.A
end
