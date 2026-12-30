import Gln.Functoriality.TensorProducts.JacquetIntegral.LimitsAlongLine
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Statement
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.LocalComponent
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CuspidalTransfers
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.ArchimedeanParameters.StandardModules
import Gln.Functoriality.Statements.ArchimedeanParameters.CuspFormStatement
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ClassDeterminesRepresentation
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RadialAverage
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.SchurComplement
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.J.StandardModuleBlocks₂
section lgjs
open Matrix Set
open AutomorphicRepresentationsGL ArchimedeanWhittakerTheory.R
open UnitaryWhittaker.GammaStripBound (sc HasDisjointPairBlocksAt nx bq)
open CyclicBaseChange.C (blockRealParameter)

variable {m : ℕ} {e k : Fin m → ℕ} {c : Fin m → ℂ}

def fs (k : Fin m → ℕ) : Finset (Fin m) := Finset.univ.filter fun i => ¬ sc k i

theorem st_ns' (hL : HasDisjointPairBlocksAt k) (i : Fin m) : ¬ sc k (st k i) := by
  by_cases h : sc k i
  · obtain ⟨j, hj, hk⟩ := h
    rw [UnitaryWhittaker.BlockParameterCone.st_snd hj hk]
    intro hs
    have := UnitaryWhittaker.GammaStripBound.sc_z hL hs
    omega
  · rw [UnitaryWhittaker.GammaStripBound.blockStart_eq_self_of_not_second h]; exact h

theorem mem_fs (hL : HasDisjointPairBlocksAt k) (i : Fin m) : st k i ∈ fs k := by
  simp only [fs, Finset.mem_filter, Finset.mem_univ, true_and]; exact st_ns' hL i

theorem st_iff {i a : Fin m} (hi : ¬ sc k i) : st k a = i ↔ a = i ∨ (0 < k i ∧ a.val = i.val + 1) := by
  constructor
  · intro h
    by_cases ha : sc k a
    · obtain ⟨j, hj, hk⟩ := ha
      rw [UnitaryWhittaker.BlockParameterCone.st_snd hj hk] at h
      subst h
      exact Or.inr ⟨hk, by omega⟩
    · rw [UnitaryWhittaker.GammaStripBound.blockStart_eq_self_of_not_second ha] at h; exact Or.inl h
  · rintro (h | ⟨hk, h⟩)
    · subst h; exact UnitaryWhittaker.GammaStripBound.blockStart_eq_self_of_not_second hi
    · exact UnitaryWhittaker.BlockParameterCone.st_snd (by omega) hk

theorem st_mono (i j : Fin m) (h : i ≤ j) : st k i ≤ st k j := by
  have a1 := UnitaryWhittaker.ConeParameterPoint.st_le k i
  have a2 := UnitaryWhittaker.ConeParameterPoint.le_st k j
  rcases h.lt_or_eq with h | h
  · have : i.val < j.val := h
    show (st k i).val ≤ (st k j).val
    omega
  · rw [h]

abbrev oi (k : Fin m → ℕ) := (fs k).orderIsoOfFin rfl

def sβ (hL : HasDisjointPairBlocksAt k) : SymplecticTransfer.Blocks m where
  r := (fs k).card
  blk i := (oi k).symm ⟨st k i, mem_fs hL i⟩
  mono i j h := (oi k).symm.monotone (Subtype.mk_le_mk.2 (st_mono i j h))
  surj t := ⟨((oi k) t : Fin m), by
    have h1 : ¬ sc k ((oi k) t : Fin m) := by
      have := ((oi k) t).2
      simp only [fs, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    have e : (⟨st k ((oi k) t : Fin m), mem_fs hL _⟩ : fs k) = (oi k) t := Subtype.ext (UnitaryWhittaker.GammaStripBound.blockStart_eq_self_of_not_second h1)
    show (oi k).symm ⟨st k ((oi k) t : Fin m), mem_fs hL _⟩ = t
    rw [e, OrderIso.symm_apply_apply]⟩

theorem oi_blk_eq_st (hL : HasDisjointPairBlocksAt k) (i : Fin m) : ((oi k) ((sβ hL).blk i) : Fin m) = st k i := by
  show ((oi k) ((oi k).symm ⟨st k i, mem_fs hL i⟩) : Fin m) = st k i
  rw [OrderIso.apply_symm_apply]

theorem not_sc_oi (t : Fin (fs k).card) : ¬ sc k ((oi k) t : Fin m) := by
  have := ((oi k) t).2
  simp only [fs, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this

theorem block_orderIso_apply (hL : HasDisjointPairBlocksAt k) (t : Fin (fs k).card) : (sβ hL).blk ((oi k) t : Fin m) = t := by
  show (oi k).symm ⟨st k ((oi k) t : Fin m), mem_fs hL _⟩ = t
  have e : (⟨st k ((oi k) t : Fin m), mem_fs hL _⟩ : fs k) = (oi k) t := Subtype.ext (UnitaryWhittaker.GammaStripBound.blockStart_eq_self_of_not_second (not_sc_oi t))
  rw [e, OrderIso.symm_apply_apply]

theorem blk_iff (hL : HasDisjointPairBlocksAt k) (a b : Fin m) : (sβ hL).blk a = (sβ hL).blk b ↔ st k a = st k b := by
  constructor
  · intro h
    rw [← oi_blk_eq_st hL a, ← oi_blk_eq_st hL b, h]
  · intro h
    show (oi k).symm ⟨st k a, _⟩ = (oi k).symm ⟨st k b, _⟩
    congr 1
    exact Subtype.ext h

theorem blk_eq_iff (hL : HasDisjointPairBlocksAt k) (a : Fin m) (t : Fin (fs k).card) :
    (sβ hL).blk a = t ↔ st k a = ((oi k) t : Fin m) := by
  constructor
  · intro h; rw [← oi_blk_eq_st hL a, h]
  · intro h
    have := (blk_iff hL a ((oi k) t : Fin m)).2 (by rw [h, UnitaryWhittaker.GammaStripBound.blockStart_eq_self_of_not_second (not_sc_oi t)])
    rw [this, block_orderIso_apply]

def ent (e k : Fin m → ℕ) (c : Fin m → ℂ) (i : Fin m) : SymmetricPowerDeduction.RI × ℝ :=
  (if h : 0 < k i then .inr (⟨k i, h⟩, (c i).im) else .inl (decide (Odd (e i)), (c i).im), (c i).re)

def sa (e k : Fin m → ℕ) (c : Fin m → ℂ) (t : Fin (fs k).card) : SymmetricPowerDeduction.RI × ℝ := ent e k c ((oi k) t)
def sε (e k : Fin m → ℕ) (t : Fin (fs k).card) : ℕ := e (nx ((oi k) t : Fin m))

theorem sa_blk (hL : HasDisjointPairBlocksAt k) (i : Fin m) : sa e k c ((sβ hL).blk i) = ent e k c (st k i) := by
  simp only [sa, oi_blk_eq_st hL i]

theorem map_orderIso_univ_eq (k : Fin m → ℕ) : (Finset.univ : Finset (Fin (fs k).card)).val.map (fun t => ((oi k) t : Fin m)) = (fs k).val := by
  have e : (Finset.univ.map ((fs k).orderEmbOfFin rfl).toEmbedding) = fs k := by
    apply Finset.coe_injective
    rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]
    exact Finset.range_orderEmbOfFin _ _
  have e2 : (fun t => ((oi k) t : Fin m)) = (fs k).orderEmbOfFin rfl := funext fun t => Finset.coe_orderIsoOfFin_apply _ _ _
  rw [e2]
  conv_rhs => rw [← e]
  rw [Finset.map_val]
  rfl

theorem blockParameter_eq_map_univ : blockRealParameter e k c = (Finset.univ : Finset (Fin (fs k).card)).val.map (sa e k c) := by
  unfold blockRealParameter
  rw [show sa e k c = ent e k c ∘ (fun t => ((oi k) t : Fin m)) from rfl, ← Multiset.map_map, map_orderIso_univ_eq]
  rfl

theorem card_B (hL : HasDisjointPairBlocksAt k) (t : Fin (fs k).card) : Fintype.card ((sβ hL).B t) = (sa e k c t).1.dim := by
  set i : Fin m := ((oi k) t : Fin m) with hi
  have ns : ¬ sc k i := not_sc_oi t
  have e1 : Fintype.card ((sβ hL).B t) = (Finset.univ.filter fun a => st k a = i).card := by
    rw [show Fintype.card ((sβ hL).B t) = Fintype.card {a // (sβ hL).blk a = t} from rfl, Fintype.card_subtype]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact blk_eq_iff hL a t
  rw [e1]
  by_cases hk : 0 < k i
  · have hn := UnitaryWhittaker.GammaStripBound.nextIndex_val hL hk
    have ne : i ≠ nx i := fun q => by
      have := congrArg Fin.val q
      omega
    have e2 : (Finset.univ.filter fun a => st k a = i) = {i, nx i} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, st_iff ns]
      constructor
      · rintro (h | ⟨-, h⟩)
        · exact Or.inl h
        · exact Or.inr (Fin.ext (by omega))
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨hk, by rw [h]; exact hn⟩
    rw [e2, Finset.card_pair ne]
    simp [sa, ent, ← hi, dif_pos hk, SymmetricPowerDeduction.RI.dim]
  · have e2 : (Finset.univ.filter fun a => st k a = i) = {i} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, st_iff ns]
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact h
        · exact absurd h hk
      · exact Or.inl
    rw [e2, Finset.card_singleton]
    simp [sa, ent, ← hi, dif_neg hk, SymmetricPowerDeduction.RI.dim]

theorem anti (hA : Antitone fun i => (c (st k i)).re) : Antitone fun t : Fin (fs k).card => (sa e k c t).2 := by
  intro t t' h
  have h1 := hA ((oi k).monotone h)
  simp only [UnitaryWhittaker.GammaStripBound.blockStart_eq_self_of_not_second (not_sc_oi t), UnitaryWhittaker.GammaStripBound.blockStart_eq_self_of_not_second (not_sc_oi t')] at h1
  simpa [sa, ent] using h1

theorem realCharacter_eq_of_mod_two_eq {e₁ e₂ : ℕ} (h : e₁ % 2 = e₂ % 2) (u : ℂ) {x : ℝ} (hx : x ≠ 0) : chR e₁ u x = chR e₂ u x := by
  simp only [chR]
  congr 1
  rcases lt_or_gt_of_ne hx with q | q
  · have s1 : ((SignType.sign x : ℝ) : ℂ) = -1 := by rw [sign_neg q]; simp
    rw [s1, neg_one_pow_eq_pow_mod_two (R := ℂ), h, ← neg_one_pow_eq_pow_mod_two]
  · rw [sign_pos q]
    simp

theorem toNat_par (n : ℕ) : (decide (Odd n)).toNat % 2 = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have : ¬ Odd n := by rw [Nat.odd_iff]; omega
    simp [this, h]
  · have : Odd n := by rw [Nat.odd_iff]; omega
    simp [this, h]

theorem realInducingCharacter_eq_realCharacter₂ (hL : HasDisjointPairBlocksAt k) (par : ∀ i j : Fin m, 0 < k i → j.val = i.val + 1 → (e i + e j + k i + 1) % 2 = 0)
    (i : Fin m) (x : ℝ) (hx : x ≠ 0) : realInducingCharacter (sβ hL) (sa e k c) (sε e k) i x = chR (e i) (bq k c i) x := by
  have ha := sa_blk (e := e) (c := c) hL i
  have hε : sε e k ((sβ hL).blk i) = e (nx (st k i)) := by simp only [sε, oi_blk_eq_st hL i]
  by_cases hs : sc k i
  · obtain ⟨j, hj, hk⟩ := hs
    have hst : st k i = j := UnitaryWhittaker.BlockParameterCone.st_snd hj hk
    have hn : nx j = i := Fin.ext (by rw [UnitaryWhittaker.GammaStripBound.nextIndex_val hL hk]; omega)
    have hns : ¬ ∃ b, i < b ∧ (sβ hL).blk b = (sβ hL).blk i := by
      rintro ⟨b, hb, he⟩
      rw [blk_iff, hst] at he
      have hjs : ¬ sc k j := by rw [← hst]; exact st_ns' hL i
      rcases (st_iff hjs).1 he with h | ⟨-, h⟩
      · have : b.val < i.val := by rw [h]; omega
        exact absurd hb (by rw [Fin.lt_def]; omega)
      · exact absurd hb (by rw [Fin.lt_def]; omega)
    have hb : bq k c i = c j - (k j : ℂ) / 2 := by rw [← hn]; exact UnitaryWhittaker.GammaStripBound.bq_nx_eq_sub_half c hL hk
    simp only [realInducingCharacter, ha, hst, ent, dif_pos hk, if_neg hns, hε, hn, PNat.mk_coe, Complex.re_add_im, hb]
  · have hst : st k i = i := UnitaryWhittaker.GammaStripBound.blockStart_eq_self_of_not_second hs
    rw [hst] at ha hε
    by_cases hk : 0 < k i
    · have hn := UnitaryWhittaker.GammaStripBound.nextIndex_val hL hk
      have hex : ∃ b, i < b ∧ (sβ hL).blk b = (sβ hL).blk i := ⟨nx i, by rw [Fin.lt_def]; omega, by
        rw [blk_iff, hst, UnitaryWhittaker.BlockParameterCone.st_snd (j := i) (by omega) hk]⟩
      simp only [realInducingCharacter, ha, ent, dif_pos hk, if_pos hex, hε]
      rw [UnitaryWhittaker.GammaStripBound.bq_eq_add_half_of_not_sc c hs, Complex.re_add_im]
      refine realCharacter_eq_of_mod_two_eq ?_ _ hx
      have := par i (nx i) hk hn
      show (k i + 1 + e (nx i)) % 2 = e i % 2
      omega
    · simp only [realInducingCharacter, ha, ent, dif_neg hk]
      rw [UnitaryWhittaker.GammaStripBound.bq_eq_add_half_of_not_sc c hs, Complex.re_add_im]
      have k0 : k i = 0 := by omega
      rw [k0]
      simp only [CharP.cast_eq_zero, zero_div, add_zero]
      exact realCharacter_eq_of_mod_two_eq (toNat_par _) _ hx

theorem stdLoc' : StdLoc := by
  intro m e k c hL par hA
  refine ⟨sβ hL, sa e k c, sε e k, fun t => by convert card_B (e := e) (c := c) hL t, anti hA, blockParameter_eq_map_univ, ?_⟩
  rw [(ArchimedeanWeilGroup.local_dictionary.2.1 m (sβ hL) (sa e k c) (sε e k))]
  have hp : AutomorphicRepresentationsGL.principalSeriesKFinite (realInducingCharacter (sβ hL) (sa e k c) (sε e k)) = AutomorphicRepresentationsGL.principalSeriesKFinite fun i => chR (e i) (bq k c i) :=
    (ArchimedeanWeilGroup.local_dictionary.1 ℝ m _).2.2 _ fun i x hx => realInducingCharacter_eq_realCharacter₂ hL par i x hx
  ext f
  simp only [ArchimedeanWeilGroup.realStandardModuleGenerators, RealLocalBlockModule, Set.mem_setOf_eq, hp]
  refine and_congr_right fun _ => ⟨fun H i j hk hj => ?_, fun H a b C x hab hbl he => ?_⟩
  · have ns : ¬ sc k i := fun hs => by have := UnitaryWhittaker.GammaStripBound.sc_z hL hs; omega
    have hst : st k i = i := UnitaryWhittaker.GammaStripBound.blockStart_eq_self_of_not_second ns
    have hlt : i < j := by rw [Fin.lt_def]; omega
    have hbl : (sβ hL).blk i = (sβ hL).blk j := by
      rw [blk_iff, hst, UnitaryWhittaker.BlockParameterCone.st_snd (j := i) (by omega) hk]
    have he : sa e k c ((sβ hL).blk i) = (.inr (⟨k i, hk⟩, (c i).im), (c i).re) := by
      rw [sa_blk hL i, hst]; simp [ent, dif_pos hk]
    intro r hr m' g hm
    exact H i j _ _ hlt hbl he r hr m' g hm
  · rw [blk_iff] at hbl
    set j := st k a with hj
    have hjs : ¬ sc k j := st_ns' hL a
    rw [sa_blk hL a, ← hj] at he
    have hk : 0 < k j := by
      by_contra q
      simp [ent, dif_neg q] at he
    simp only [ent, dif_pos hk, Prod.mk.injEq, Sum.inr.injEq] at he
    obtain ⟨he1, -⟩ := he
    rcases (st_iff hjs).1 hj.symm with ha | ⟨-, ha⟩
    · rcases (st_iff hjs).1 hbl.symm with hb | ⟨-, hb⟩
      · exact absurd hab (by rw [ha, hb]; exact lt_irrefl _)
      · rw [ha]
        intro r hr m' g hm
        simp only [← he1, PNat.mk_coe] at hm
        exact H _ b hk hb r hr m' g hm
    · rcases (st_iff hjs).1 hbl.symm with hb | ⟨-, hb⟩
      · exact absurd hab (by rw [Fin.lt_def]; omega)
      · exact absurd hab (by rw [Fin.lt_def]; omega)


end lgjs

section lgjs2
open Set


theorem exists_determining_points_of_finrank_le {X : Type} : ∀ (d : ℕ) (U : Submodule ℂ (X → ℂ)), FiniteDimensional ℂ U → Module.finrank ℂ U ≤ d →
    ∃ (n : ℕ) (x : Fin n → X), ∀ s ∈ U, (∀ j, s (x j) = 0) → s = 0 := by
  intro d
  induction d with
  | zero =>
    intro U _ hd
    refine ⟨0, Fin.elim0, fun s hs _ => ?_⟩
    have : U = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    rw [this] at hs
    exact (Submodule.mem_bot ℂ).1 hs
  | succ d ih =>
    intro U _ hd
    by_cases h : ∀ s ∈ U, s = 0
    · exact ⟨0, Fin.elim0, fun s hs _ => h s hs⟩
    push Not at h
    obtain ⟨s₀, hs₀, h0⟩ := h
    obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 h0
    let U' : Submodule ℂ (X → ℂ) := U ⊓ LinearMap.ker (LinearMap.proj z₀ : (X → ℂ) →ₗ[ℂ] ℂ)
    have hle : U' ≤ U := inf_le_left
    have : FiniteDimensional ℂ U' := Submodule.finiteDimensional_of_le hle
    have hlt : U' < U := lt_of_le_of_ne hle fun e => by
      have h1 : s₀ ∈ U' := e ▸ hs₀
      exact hz₀ (by simpa [U'] using h1.2)
    have := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨n, x, hx⟩ := ih U' ‹_› (by omega)
    refine ⟨n + 1, Fin.cons z₀ x, fun s hs hz => hx s ⟨hs, ?_⟩ fun j => ?_⟩
    · exact LinearMap.mem_ker.2 (by simpa using hz 0)
    · simpa using hz j.succ

theorem exists_interpolation_points_of_finiteDimensional {X : Type} (U : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ U] :
    ∃ (n : ℕ) (x : Fin n → X) (ℓ : Fin n → X → ℂ), (∀ j, ℓ j ∈ U) ∧ ∀ s ∈ U, ∀ z, s z = ∑ j, s (x j) * ℓ j z := by
  obtain ⟨n, x, hx⟩ := exists_determining_points_of_finrank_le _ U ‹_› le_rfl
  let ev : U →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun s j => (s : X → ℂ) (x j)
      map_add' := fun s t => rfl
      map_smul' := fun c s => rfl }
  have inj : LinearMap.ker ev = ⊥ := LinearMap.ker_eq_bot'.2 fun s hs => Subtype.ext (hx s s.2 fun j => congrFun hs j)
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective ev inj
  refine ⟨n, x, fun j => (L (Pi.single j 1) : X → ℂ), fun j => (L _).2, fun s hs z => ?_⟩
  have e1 : (⟨s, hs⟩ : U) = L (ev ⟨s, hs⟩) := by rw [← LinearMap.comp_apply, hL, LinearMap.id_apply]
  have e2 : ev ⟨s, hs⟩ = ∑ j, s (x j) • (Pi.single j 1 : Fin n → ℂ) := by
    ext i
    simp [ev, Finset.sum_apply, Pi.single_apply]
  have := congrArg (fun u : U => (u : X → ℂ) z) e1
  simp only at this
  rw [this, e2, map_sum]
  simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

section interp
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type}
def Ind (T : Finset ι) (Φ : (∀ i, G i) → ℂ) : Prop := ∀ i ∈ T, ∀ (g : ∀ i, G i) z, Φ (Function.update g i z) = Φ g
def SlicesMemSubmodule₂ (U : ∀ i, Submodule ℂ (G i → ℂ)) (T : Finset ι) (Φ : (∀ i, G i) → ℂ) : Prop :=
  ∀ i ∉ T, ∀ y : ∀ i, G i, (fun z => Φ (Function.update y i z)) ∈ U i
def PartialProductGenerators₂ (U : ∀ i, Submodule ℂ (G i → ℂ)) (T : Finset ι) : Set ((∀ i, G i) → ℂ) :=
  {F | ∃ (u : ∀ i, G i → ℂ) (Φ : (∀ i, G i) → ℂ), (∀ i ∈ T, u i ∈ U i) ∧ Ind T Φ ∧ SlicesMemSubmodule₂ U T Φ ∧
    F = fun g => (∏ i ∈ T, u i (g i)) * Φ g}

theorem generators_subset_span_insert (U : ∀ i, Submodule ℂ (G i → ℂ)) (hU : ∀ i, FiniteDimensional ℂ (U i)) {T : Finset ι} {i₀ : ι}
    (hi : i₀ ∉ T) : PartialProductGenerators₂ U T ⊆ Submodule.span ℂ (PartialProductGenerators₂ U (insert i₀ T)) := by
  rintro F ⟨u, Φ, hu, hI, hS, rfl⟩
  have := hU i₀
  obtain ⟨n, x, ℓ, hℓ, hexp⟩ := exists_interpolation_points_of_finiteDimensional (U i₀)
  have key : ∀ g, Φ g = ∑ j, Φ (Function.update g i₀ (x j)) * ℓ j (g i₀) := by
    intro g
    have := hexp _ (hS i₀ hi g) (g i₀)
    simpa only [Function.update_eq_self] using this
  have e : (fun g => (∏ i ∈ T, u i (g i)) * Φ g) = ∑ j, fun g =>
      (∏ i ∈ insert i₀ T, Function.update u i₀ (ℓ j) i (g i)) * Φ (Function.update g i₀ (x j)) := by
    funext g
    rw [Finset.sum_apply, key g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.prod_insert hi, Function.update_self]
    have hp : ∏ i ∈ T, Function.update u i₀ (ℓ j) i (g i) = ∏ i ∈ T, u i (g i) :=
      Finset.prod_congr rfl fun i hiT => by
        have ne : i ≠ i₀ := fun h => hi (h ▸ hiT)
        rw [Function.update_of_ne ne]
    rw [hp]
    ring
  rw [e]
  refine Submodule.sum_mem _ fun j _ => Submodule.subset_span
    ⟨Function.update u i₀ (ℓ j), fun g => Φ (Function.update g i₀ (x j)), ?_, ?_, ?_, rfl⟩
  · intro i hi'
    rcases Finset.mem_insert.1 hi' with rfl | h
    · rw [Function.update_self]; exact hℓ j
    · have ne : i ≠ i₀ := fun e => hi (e ▸ h)
      rw [Function.update_of_ne ne]; exact hu i h
  · intro i hi' g z
    rcases Finset.mem_insert.1 hi' with rfl | h
    · simp only [Function.update_idem]
    · have ne : i ≠ i₀ := fun e => hi (e ▸ h)
      show Φ (Function.update (Function.update g i z) i₀ (x j)) = Φ (Function.update g i₀ (x j))
      rw [Function.update_comm ne]
      exact hI i h _ z
  · intro i hi' y
    have ne : i ≠ i₀ := fun e => hi' (e ▸ Finset.mem_insert_self _ _)
    have hT : i ∉ T := fun h => hi' (Finset.mem_insert_of_mem h)
    have := hS i hT (Function.update y i₀ (x j))
    simpa only [Function.update_comm ne] using this

theorem interp (U : ∀ i, Submodule ℂ (G i → ℂ)) (hU : ∀ i, FiniteDimensional ℂ (U i)) (F : (∀ i, G i) → ℂ)
    (hF : ∀ (y : ∀ i, G i) i, (fun z => F (Function.update y i z)) ∈ U i) :
    F ∈ Submodule.span ℂ {Φ | ∃ u : ∀ i, G i → ℂ, (∀ i, u i ∈ U i) ∧ Φ = fun g => ∏ i, u i (g i)} := by
  have step : ∀ T : Finset ι, F ∈ Submodule.span ℂ (PartialProductGenerators₂ U T) := by
    intro T
    refine Finset.induction_on T ?_ ?_
    · exact Submodule.subset_span ⟨fun _ _ => 1, F, by simp, by simp [Ind], fun i _ y => hF y i, by funext g; simp⟩
    · intro i₀ T hi ih
      exact Submodule.span_le.2 (generators_subset_span_insert U hU hi) ih
  refine Submodule.span_le.2 ?_ (step Finset.univ)
  rintro _ ⟨u, Φ, hu, hI, -, rfl⟩
  have hc : ∀ g g' : ∀ i, G i, Φ g = Φ g' := by
    intro g g'
    have : ∀ S : Finset ι, Φ g = Φ (fun i => if i ∈ S then g' i else g i) := by
      intro S
      refine Finset.induction_on S (by simp) ?_
      intro a S ha ih
      rw [ih]
      have e : (fun i => if i ∈ insert a S then g' i else g i) =
          Function.update (fun i => if i ∈ S then g' i else g i) a (g' a) := by
        funext i
        by_cases h : i = a
        · subst h; simp
        · rw [Function.update_of_ne h]; simp [h]
      rw [e, hI a (Finset.mem_univ a)]
    simpa using this Finset.univ
  by_cases hne : Nonempty (∀ i, G i)
  · obtain ⟨g₀⟩ := hne
    have : (fun g => (∏ i ∈ Finset.univ, u i (g i)) * Φ g) = Φ g₀ • fun g => ∏ i, u i (g i) := by
      funext g; rw [hc g g₀]; simp [mul_comm]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, fun i => hu i (Finset.mem_univ i), rfl⟩)
  · have : (fun g => (∏ i ∈ Finset.univ, u i (g i)) * Φ g) = 0 := funext fun g => absurd ⟨g⟩ hne
    rw [this]; exact Submodule.zero_mem _
end interp

end lgjs2

section lgjs3
open NumberField Matrix MeasureTheory Filter Topology Set
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem jR1 (w : RP K) (z : GL (Fin m) ℝ) : ((jR w z : G K m).1 : ArchimedeanGL₃ K m) = (Pi.mulSingle w z, 1) := rfl
theorem jC1 (w : CP K) (z : GL (Fin m) ℂ) : ((jC w z : G K m).1 : ArchimedeanGL₃ K m) = (1, Pi.mulSingle w z) := rfl

def sR (w : RP K) : (ArchimedeanGL₃ K m → ℂ) →ₗ[ℂ] (GL (Fin m) ℝ → ℂ) where
  toFun u z := u ((jR w z : G K m).1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def sC (w : CP K) : (ArchimedeanGL₃ K m → ℂ) →ₗ[ℂ] (GL (Fin m) ℂ → ℂ) where
  toFun u z := u ((jC w z : G K m).1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tri_one {𝕜 : Type} [RCLike 𝕜] : ((1 : GL (Fin m) 𝕜).val).BlockTriangular id := by
  simpa using (Matrix.blockTriangular_one : Matrix.BlockTriangular (1 : Matrix (Fin m) (Fin m) 𝕜) id)

theorem iwasawa_decomposition_trivial_at_real_place (y : ArchimedeanGL₃ K m) (w : RP K) (hy : y.1 w = 1) :
    ∃ b κ : ArchimedeanGL₃ K m, InArchimedeanBorel b ∧ κ ∈ ArchimedeanMaximalCompactGL K m ∧ y = b * κ ∧ κ.1 w = 1 := by
  have h1 : ∀ v, ∃ b : GL (Fin m) ℝ, ∃ κ ∈ UnitaryMaximalCompact ℝ (Fin m), b.val.BlockTriangular id ∧ y.1 v = b * κ ∧ (v = w → κ = 1) := fun v => by
    by_cases hv : v = w
    · subst hv; exact ⟨1, 1, (UnitaryMaximalCompact ℝ _).one_mem, tri_one, by rw [hy, mul_one], fun _ => rfl⟩
    · obtain ⟨b, κ, hκ, hb, e⟩ := AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ (y.1 v); exact ⟨b, κ, hκ, hb, e, fun h => absurd h hv⟩
  have h2 : ∀ v, ∃ b : GL (Fin m) ℂ, ∃ κ ∈ UnitaryMaximalCompact ℂ (Fin m), b.val.BlockTriangular id ∧ y.2 v = b * κ := fun v => AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ (y.2 v)
  choose b₁ κ₁ hκ₁ hb₁ e₁ h₁ using h1
  choose b₂ κ₂ hκ₂ hb₂ e₂ using h2
  exact ⟨(b₁, b₂), (κ₁, κ₂), ⟨hb₁, hb₂⟩, Subgroup.mem_prod.2 ⟨(Subgroup.mem_pi _).2 fun v _ => hκ₁ v, (Subgroup.mem_pi _).2 fun v _ => hκ₂ v⟩,
    Prod.ext (funext e₁) (funext e₂), h₁ w rfl⟩

theorem iwasawa_decomposition_complex_place_eq_one (y : ArchimedeanGL₃ K m) (w : CP K) (hy : y.2 w = 1) :
    ∃ b κ : ArchimedeanGL₃ K m, InArchimedeanBorel b ∧ κ ∈ ArchimedeanMaximalCompactGL K m ∧ y = b * κ ∧ κ.2 w = 1 := by
  have h1 : ∀ v, ∃ b : GL (Fin m) ℝ, ∃ κ ∈ UnitaryMaximalCompact ℝ (Fin m), b.val.BlockTriangular id ∧ y.1 v = b * κ := fun v => AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ (y.1 v)
  have h2 : ∀ v, ∃ b : GL (Fin m) ℂ, ∃ κ ∈ UnitaryMaximalCompact ℂ (Fin m), b.val.BlockTriangular id ∧ y.2 v = b * κ ∧ (v = w → κ = 1) := fun v => by
    by_cases hv : v = w
    · subst hv; exact ⟨1, 1, (UnitaryMaximalCompact ℂ _).one_mem, tri_one, by rw [hy, mul_one], fun _ => rfl⟩
    · obtain ⟨b, κ, hκ, hb, e⟩ := AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ (y.2 v); exact ⟨b, κ, hκ, hb, e, fun h => absurd h hv⟩
  choose b₁ κ₁ hκ₁ hb₁ e₁ using h1
  choose b₂ κ₂ hκ₂ hb₂ e₂ h₂ using h2
  exact ⟨(b₁, b₂), (κ₁, κ₂), ⟨hb₁, hb₂⟩, Subgroup.mem_prod.2 ⟨(Subgroup.mem_pi _).2 fun v _ => hκ₁ v, (Subgroup.mem_pi _).2 fun v _ => hκ₂ v⟩,
    Prod.ext (funext e₁) (funext e₂), h₂ w rfl⟩

variable {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {μ : Par K m} {f : ArchimedeanGL₃ K m → ℂ}

theorem sliceR (hf : Sect e l μ f) (y : ArchimedeanGL₃ K m) (w : RP K) :
    (fun z => f (Function.update y.1 w z, y.2)) ∈
      (Submodule.span ℂ ((fun κ => SymplecticTransfer.rt κ f) '' (ArchimedeanMaximalCompactGL K m : Set (ArchimedeanGL₃ K m)))).map (sR w) := by
  obtain ⟨b, κ, hb, hκ, hy, hκw⟩ := iwasawa_decomposition_trivial_at_real_place ((Function.update y.1 w 1, y.2) : ArchimedeanGL₃ K m) w (by simp)
  refine ⟨cBI e l μ b • SymplecticTransfer.rt κ f, Submodule.smul_mem _ _ (Submodule.subset_span ⟨κ, hκ, rfl⟩), funext fun z => ?_⟩
  have e1 : ((Function.update y.1 w z, y.2) : ArchimedeanGL₃ K m) = (Function.update y.1 w 1, y.2) * (jR w z : G K m).1 := by
    rw [jR1]
    refine Prod.ext (funext fun v => ?_) (by simp)
    by_cases h : v = w
    · subst h; simp
    · simp [h]
  have e2 : κ * (jR w z : G K m).1 = (jR w z : G K m).1 * κ := by
    rw [jR1]
    refine Prod.ext (funext fun v => ?_) (by simp)
    by_cases h : v = w
    · subst h; simp [hκw]
    · simp [Pi.mulSingle_eq_of_ne h]
  show cBI e l μ b * f ((jR w z : G K m).1 * κ) = f (Function.update y.1 w z, y.2)
  rw [e1, hy, mul_assoc, e2, hf.2 b _ hb]

theorem sliceC (hf : Sect e l μ f) (y : ArchimedeanGL₃ K m) (w : CP K) :
    (fun z => f (y.1, Function.update y.2 w z)) ∈
      (Submodule.span ℂ ((fun κ => SymplecticTransfer.rt κ f) '' (ArchimedeanMaximalCompactGL K m : Set (ArchimedeanGL₃ K m)))).map (sC w) := by
  obtain ⟨b, κ, hb, hκ, hy, hκw⟩ := iwasawa_decomposition_complex_place_eq_one ((y.1, Function.update y.2 w 1) : ArchimedeanGL₃ K m) w (by simp)
  refine ⟨cBI e l μ b • SymplecticTransfer.rt κ f, Submodule.smul_mem _ _ (Submodule.subset_span ⟨κ, hκ, rfl⟩), funext fun z => ?_⟩
  have e1 : ((y.1, Function.update y.2 w z) : ArchimedeanGL₃ K m) = (y.1, Function.update y.2 w 1) * (jC w z : G K m).1 := by
    rw [jC1]
    refine Prod.ext (by simp) (funext fun v => ?_)
    by_cases h : v = w
    · subst h; simp
    · simp [h]
  have e2 : κ * (jC w z : G K m).1 = (jC w z : G K m).1 * κ := by
    rw [jC1]
    refine Prod.ext (by simp) (funext fun v => ?_)
    by_cases h : v = w
    · subst h; simp [hκw]
    · simp [Pi.mulSingle_eq_of_ne h]
  show cBI e l μ b * f ((jC w z : G K m).1 * κ) = f (y.1, Function.update y.2 w z)
  rw [e1, hy, mul_assoc, e2, hf.2 b _ hb]

set_option maxHeartbeats 800000 in
theorem smR {Ψ : RankinSelbergTheory.G K m → ℂ} (hΨ : RankinSelbergTheory.Sm Ψ) (w : RP K) (κ : ArchimedeanGL₃ K m) :
    SmoothG (fun z : GL (Fin m) ℝ => Ψ (((jR w z : G K m).1 * κ, 1))) := by
  let L : (Fin m → Fin m → ℝ) →ₗ[ℝ] ArchimedeanMatrixAlgebra₂ K m := (LinearMap.mulRight ℝ (rI κ)) ∘ₗ AutomorphicRepComparison.LocalComponent.lR (K := K) (n := m) w
  let c0 : ArchimedeanMatrixAlgebra₂ K m := (1 - AutomorphicRepComparison.LocalComponent.lR (K := K) (n := m) w (1 : Matrix (Fin m) (Fin m) ℝ)) * rI κ
  have hL : ∀ X, c0 + L X = (1 - AutomorphicRepComparison.LocalComponent.lR (K := K) (n := m) w (1 : Matrix (Fin m) (Fin m) ℝ) + AutomorphicRepComparison.LocalComponent.lR w X) * rI κ := fun X => by
    simp only [c0, L, LinearMap.comp_apply, LinearMap.mulRight_apply, add_mul]
  have hcd : ContDiff ℝ ∞ (fun X : Fin m → Fin m → ℝ => c0 + L X) :=
    contDiff_const.add (LinearMap.toContinuousLinearMap L).contDiff
  refine ⟨fun X => RankinSelbergTheory.lc Ψ 1 (c0 + L X), (hΨ 1).comp hcd.contDiffOn ?_, fun z => ?_⟩
  · intro X hX
    refine ⟨(jR w (GeneralLinearGroup.mkOfDetNeZero (Matrix.of X) hX) : G K m).1 * κ, ?_⟩
    show _ = c0 + L X
    rw [hL, map_mul, ← AutomorphicRepComparison.LocalComponent.eR]
    rfl
  · show Ψ _ = RankinSelbergTheory.lc Ψ 1 (c0 + L (fun a b => z.val a b))
    rw [hL, show (fun a b => z.val a b) = z.val from rfl, AutomorphicRepComparison.LocalComponent.eR, ← map_mul, RankinSelbergTheory.A1.localChart_matrixRealisation, one_mul]

set_option maxHeartbeats 800000 in
theorem smC {Ψ : RankinSelbergTheory.G K m → ℂ} (hΨ : RankinSelbergTheory.Sm Ψ) (w : CP K) (κ : ArchimedeanGL₃ K m) :
    SmoothG (fun z : GL (Fin m) ℂ => Ψ (((jC w z : G K m).1 * κ, 1))) := by
  let L : (Fin m → Fin m → ℂ) →ₗ[ℝ] ArchimedeanMatrixAlgebra₂ K m := (LinearMap.mulRight ℝ (rI κ)) ∘ₗ AutomorphicRepComparison.LocalComponent.lC (K := K) (n := m) w
  let c0 : ArchimedeanMatrixAlgebra₂ K m := (1 - AutomorphicRepComparison.LocalComponent.lC (K := K) (n := m) w (1 : Matrix (Fin m) (Fin m) ℂ)) * rI κ
  have hL : ∀ X, c0 + L X = (1 - AutomorphicRepComparison.LocalComponent.lC (K := K) (n := m) w (1 : Matrix (Fin m) (Fin m) ℂ) + AutomorphicRepComparison.LocalComponent.lC w X) * rI κ := fun X => by
    simp only [c0, L, LinearMap.comp_apply, LinearMap.mulRight_apply, add_mul]
  have hcd : ContDiff ℝ ∞ (fun X : Fin m → Fin m → ℂ => c0 + L X) :=
    contDiff_const.add (LinearMap.toContinuousLinearMap L).contDiff
  refine ⟨fun X => RankinSelbergTheory.lc Ψ 1 (c0 + L X), (hΨ 1).comp hcd.contDiffOn ?_, fun z => ?_⟩
  · intro X hX
    refine ⟨(jC w (GeneralLinearGroup.mkOfDetNeZero (Matrix.of X) hX) : G K m).1 * κ, ?_⟩
    show _ = c0 + L X
    rw [hL, map_mul, ← AutomorphicRepComparison.LocalComponent.eC]
    rfl
  · show Ψ _ = RankinSelbergTheory.lc Ψ 1 (c0 + L (fun a b => z.val a b))
    rw [hL, show (fun a b => z.val a b) = z.val from rfl, AutomorphicRepComparison.LocalComponent.eC, ← map_mul, RankinSelbergTheory.A1.localChart_matrixRealisation, one_mul]


end lgjs3

section lgjs4
open NumberField Matrix MeasureTheory Filter Topology Set
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem cB_chR_one₂ (e : Fin m → ℕ) (u : Fin m → ℂ) : AutomorphicRepresentationsGL.BadulescuRenardClassification.cB (fun i => chR (e i) (u i)) (1 : GL (Fin m) ℝ) = 1 := by
  simp [AutomorphicRepresentationsGL.BadulescuRenardClassification.cB, chR]
theorem cB_chC_one₂ (l : Fin m → ℤ) (u : Fin m → ℂ) : AutomorphicRepresentationsGL.BadulescuRenardClassification.cB (fun i => chC (l i) (u i)) (1 : GL (Fin m) ℂ) = 1 := by
  simp [AutomorphicRepresentationsGL.BadulescuRenardClassification.cB, chC]

variable {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {μ : Par K m}

theorem borelCharacter_realInclusion (w : RP K) (b : GL (Fin m) ℝ) :
    cBI e l μ (jR w b : G K m).1 = AutomorphicRepresentationsGL.BadulescuRenardClassification.cB (fun i => chR (e w i) (μ.1 w i)) b := by
  rw [jR1]
  simp only [cBI]
  rw [Finset.prod_eq_single w (fun v _ hv => by rw [Pi.mulSingle_eq_of_ne hv]; exact cB_chR_one₂ _ _) (by simp),
    Pi.mulSingle_eq_same]
  simp [cB_chC_one₂]
theorem borelCharacter_complexInclusion (w : CP K) (b : GL (Fin m) ℂ) :
    cBI e l μ (jC w b : G K m).1 = AutomorphicRepresentationsGL.BadulescuRenardClassification.cB (fun i => chC (l w i) (μ.2 w i)) b := by
  rw [jC1]
  simp only [cBI, Pi.one_apply, cB_chR_one₂, Finset.prod_const_one, one_mul]
  rw [Finset.prod_eq_single w (fun v _ hv => by rw [Pi.mulSingle_eq_of_ne hv]; exact cB_chC_one₂ _ _) (by simp),
    Pi.mulSingle_eq_same]

theorem inBorel_realInclusion (w : RP K) {b : GL (Fin m) ℝ} (hb : b.val.BlockTriangular id) : InArchimedeanBorel (jR w b : G K m).1 := by
  rw [jR1]
  refine ⟨fun v => ?_, fun v => tri_one⟩
  show ((Pi.mulSingle w b : RP K → GL (Fin m) ℝ) v).val.BlockTriangular id
  by_cases h : v = w
  · subst h; simpa using hb
  · rw [Pi.mulSingle_eq_of_ne h]; exact tri_one
theorem inBorel_complexInclusion (w : CP K) {b : GL (Fin m) ℂ} (hb : b.val.BlockTriangular id) : InArchimedeanBorel (jC w b : G K m).1 := by
  rw [jC1]
  refine ⟨fun v => tri_one, fun v => ?_⟩
  show ((Pi.mulSingle w b : CP K → GL (Fin m) ℂ) v).val.BlockTriangular id
  by_cases h : v = w
  · subst h; simpa using hb
  · rw [Pi.mulSingle_eq_of_ne h]; exact tri_one

theorem jR_fst_mem_KI (w : RP K) {κ : GL (Fin m) ℝ} (hκ : κ ∈ UnitaryMaximalCompact ℝ (Fin m)) : (jR w κ : G K m).1 ∈ ArchimedeanMaximalCompactGL K m := by
  rw [jR1]
  refine Subgroup.mem_prod.2 ⟨(Subgroup.mem_pi _).2 fun v _ => ?_, (Subgroup.mem_pi _).2 fun v _ => (UnitaryMaximalCompact ℂ _).one_mem⟩
  show (Pi.mulSingle w κ : RP K → GL (Fin m) ℝ) v ∈ UnitaryMaximalCompact ℝ (Fin m)
  by_cases h : v = w
  · subst h; simpa using hκ
  · rw [Pi.mulSingle_eq_of_ne h]; exact (UnitaryMaximalCompact ℝ _).one_mem
theorem jC_fst_mem_KI (w : CP K) {κ : GL (Fin m) ℂ} (hκ : κ ∈ UnitaryMaximalCompact ℂ (Fin m)) : (jC w κ : G K m).1 ∈ ArchimedeanMaximalCompactGL K m := by
  rw [jC1]
  refine Subgroup.mem_prod.2 ⟨(Subgroup.mem_pi _).2 fun v _ => (UnitaryMaximalCompact ℝ _).one_mem, (Subgroup.mem_pi _).2 fun v _ => ?_⟩
  show (Pi.mulSingle w κ : CP K → GL (Fin m) ℂ) v ∈ UnitaryMaximalCompact ℂ (Fin m)
  by_cases h : v = w
  · subst h; simpa using hκ
  · rw [Pi.mulSingle_eq_of_ne h]; exact (UnitaryMaximalCompact ℂ _).one_mem

variable {k : RP K → Fin m → ℕ} {c : Par K m} {u : ArchimedeanGL₃ K m → ℂ}

theorem sR_apply (w) (u : ArchimedeanGL₃ K m → ℂ) (z) : sR w u z = u ((jR w z : G K m).1) := rfl
set_option maxHeartbeats 800000 in
theorem kFinite_restrict_real_place (hu : IsMaximalCompactFinite u) (w : RP K) : IsRightTranslationFinite (UnitaryMaximalCompact ℝ (Fin m) : Set (GL (Fin m) ℝ)) (sR w u) := by
  have hK : FiniteDimensional ℂ (Submodule.span ℂ ((fun κ => SymplecticTransfer.rt κ u) '' (ArchimedeanMaximalCompactGL K m : Set (ArchimedeanGL₃ K m)))) := hu
  unfold IsRightTranslationFinite
  refine Submodule.finiteDimensional_of_le
    (S₂ := (Submodule.span ℂ ((fun κ => SymplecticTransfer.rt κ u) '' (ArchimedeanMaximalCompactGL K m : Set (ArchimedeanGL₃ K m)))).map (sR w)) (Submodule.span_le.2 ?_)
  rintro _ ⟨κ₀, hκ₀, rfl⟩
  refine Submodule.mem_map.2 ⟨SymplecticTransfer.rt (jR w κ₀ : G K m).1 u, Submodule.subset_span ⟨_, jR_fst_mem_KI w hκ₀, rfl⟩, funext fun z => ?_⟩
  rw [sR_apply]
  show u ((jR w z : G K m).1 * (jR w κ₀ : G K m).1) = sR w u (z * κ₀)
  rw [sR_apply, map_mul]; rfl
theorem sC_apply (w) (u : ArchimedeanGL₃ K m → ℂ) (z) : sC w u z = u ((jC w z : G K m).1) := rfl
set_option maxHeartbeats 800000 in
theorem kFinite_restrict_complex_place (hu : IsMaximalCompactFinite u) (w : CP K) : IsRightTranslationFinite (UnitaryMaximalCompact ℂ (Fin m) : Set (GL (Fin m) ℂ)) (sC w u) := by
  have hK : FiniteDimensional ℂ (Submodule.span ℂ ((fun κ => SymplecticTransfer.rt κ u) '' (ArchimedeanMaximalCompactGL K m : Set (ArchimedeanGL₃ K m)))) := hu
  unfold IsRightTranslationFinite
  refine Submodule.finiteDimensional_of_le
    (S₂ := (Submodule.span ℂ ((fun κ => SymplecticTransfer.rt κ u) '' (ArchimedeanMaximalCompactGL K m : Set (ArchimedeanGL₃ K m)))).map (sC w)) (Submodule.span_le.2 ?_)
  rintro _ ⟨κ₀, hκ₀, rfl⟩
  refine Submodule.mem_map.2 ⟨SymplecticTransfer.rt (jC w κ₀ : G K m).1 u, Submodule.subset_span ⟨_, jC_fst_mem_KI w hκ₀, rfl⟩, funext fun z => ?_⟩
  rw [sC_apply]
  show u ((jC w z : G K m).1 * (jC w κ₀ : G K m).1) = sC w u (z * κ₀)
  rw [sC_apply, map_mul]; rfl

theorem sR_mem (hu : IsKFiniteBlockSection e l k c u) (w : RP K) (hs : SmoothG (sR w u)) : sR w u ∈ RealLocalBlockModule (e w) (k w) ((bp k c).1 w) := by
  refine ⟨⟨hs, kFinite_restrict_real_place hu.2 w, fun b g hb => ?_⟩, fun i j hi hj r hr p g hp => ?_⟩
  · show u ((jR w (b * g) : G K m).1) = _ * u ((jR w g : G K m).1)
    rw [map_mul, Prod.fst_mul, hu.1.1.2 _ _ (inBorel_realInclusion w hb), borelCharacter_realInclusion]
    rfl
  · have := hu.1.2 w i j hi hj r hr p (jR w g : G K m).1 hp
    have e1 : ∀ θ, sR w u (r θ * g) = u ((jR w (r θ) : G K m).1 * (jR w g : G K m).1) := fun θ => by
      show u _ = u _; rw [map_mul]; rfl
    simp only [e1]
    exact this
theorem sC_mem (hu : IsKFiniteBlockSection e l k c u) (w : CP K) (hs : SmoothG (sC w u)) : sC w u ∈ principalSeriesKFinite fun i => chC (l w i) (c.2 w i) := by
  refine ⟨hs, kFinite_restrict_complex_place hu.2 w, fun b g hb => ?_⟩
  show u ((jC w (b * g) : G K m).1) = _ * u ((jC w g : G K m).1)
  rw [map_mul, Prod.fst_mul, hu.1.1.2 _ _ (inBorel_complexInclusion w hb), borelCharacter_complexInclusion]
  rfl

variable {f : ArchimedeanGL₃ K m → ℂ}
theorem smooth_restrict_of_mem_span_translates {Ψ : RankinSelbergTheory.G K m → ℂ} (hΨ : RankinSelbergTheory.Sm Ψ) {d : ℂ} (hf : ∀ g, f g = d * Ψ ((g, 1))) {u : ArchimedeanGL₃ K m → ℂ}
    (hu : u ∈ Submodule.span ℂ ((fun κ => SymplecticTransfer.rt κ f) '' (ArchimedeanMaximalCompactGL K m : Set (ArchimedeanGL₃ K m)))) :
    (∀ w, SmoothG (sR w u)) ∧ ∀ w, SmoothG (sC w u) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨κ, -, rfl⟩ := hx
    refine ⟨fun w => ?_, fun w => ?_⟩
    · have e1 : sR w (SymplecticTransfer.rt κ f) = d • fun z => Ψ (((jR w z : G K m).1 * κ, 1)) := funext fun z => hf _
      rw [e1]; exact AutomorphicRepresentationsGL.Loc.smoothG_smul d (smR hΨ w κ)
    · have e1 : sC w (SymplecticTransfer.rt κ f) = d • fun z => Ψ (((jC w z : G K m).1 * κ, 1)) := funext fun z => hf _
      rw [e1]; exact AutomorphicRepresentationsGL.Loc.smoothG_smul d (smC hΨ w κ)
  | zero => exact ⟨fun w => by rw [map_zero]; exact AutomorphicRepresentationsGL.Loc.smoothG_const 0, fun w => by rw [map_zero]; exact AutomorphicRepresentationsGL.Loc.smoothG_const 0⟩
  | add x y _ _ hx hy =>
    exact ⟨fun w => by rw [map_add]; exact AutomorphicRepresentationsGL.Loc.smoothG_add₂ (hx.1 w) (hy.1 w),
      fun w => by rw [map_add]; exact AutomorphicRepresentationsGL.Loc.smoothG_add₂ (hx.2 w) (hy.2 w)⟩
  | smul a x _ hx =>
    exact ⟨fun w => by rw [map_smul]; exact AutomorphicRepresentationsGL.Loc.smoothG_smul a (hx.1 w), fun w => by rw [map_smul]; exact AutomorphicRepresentationsGL.Loc.smoothG_smul a (hx.2 w)⟩

theorem rep_of (hR : RepEx) {lN : Measure (ArchUnipotent K m)} {ν : Measure (ArchimedeanGL₃ K m)} (hlN : lN.IsHaarMeasure) (hν : ν.IsHaarMeasure)
    (hk : IsDiscreteSeriesBlockData k) (par : CyclicBaseChange.C.BlockParityCondition e k) (hf : IsKFiniteBlockSection e l k c f) : ∃ (Ψ : RankinSelbergTheory.G K m → ℂ) (d : ℂ), RankinSelbergTheory.Sm Ψ ∧ ∀ g, f g = d * Ψ ((g, 1)) := by
  have := hν
  obtain ⟨D, a, F, hD, hDc, ha, -, hF, -, -, -, hrel⟩ := hR K m e l k c lN ν hlN hν hk par f hf
  obtain ⟨C, r, hC⟩ := hF.b1 (bp k c)
  have hc : Continuous (RightConvolutionAction₂ ν a (F (bp k c))) :=
    ArchimedeanWhittakerTheory.ArchimedeanHeightBounds.rk_cont (hF.c1 _) hC (UnitaryWhittaker.SectionKernelFamily.isRapidDecayKernel_of_test ha).1 ((UnitaryWhittaker.SectionKernelFamily.isRapidDecayKernel_of_test ha).2 r)
  refine ⟨fun p => ∫ x, a (rI x) * (fun q : RankinSelbergTheory.G K m => RightConvolutionAction₂ ν a (F (bp k c)) q.1) (p * (x, 1)) ∂ν, (D c)⁻¹,
    RankinSelbergTheory.S1.smooth_convolution_test ha (hc.comp continuous_fst), fun g => ?_⟩
  have h1 := hrel c g
  rw [show FlatTwist₂ k c c f = f from FontaineMazurTheory.J.C.flatSection_self f _] at h1
  show f g = (D c)⁻¹ * RightConvolutionAction₂ ν a (RightConvolutionAction₂ ν a (F (bp k c))) g
  rw [h1]
  field_simp

end lgjs4

section lgjs5
open NumberField Matrix MeasureTheory Filter Topology Set
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem exists_finite_pur_mem_span (VR : RP K → Submodule ℂ (GL (Fin m) ℝ → ℂ)) (VC : CP K → Submodule ℂ (GL (Fin m) ℂ → ℂ))
    (hR : ∀ w, FiniteDimensional ℂ (VR w)) (hC : ∀ w, FiniteDimensional ℂ (VC w)) :
    ∃ s : Set (ArchimedeanGL₃ K m → ℂ), s.Finite ∧ ∀ u u', (∀ w, u w ∈ VR w) → (∀ w, u' w ∈ VC w) → FontaineMazurTheory.archimedeanPureTensor u u' ∈ Submodule.span ℂ s := by
  let bR := fun w => Module.finBasis ℂ (VR w)
  let bC := fun w => Module.finBasis ℂ (VC w)
  refine ⟨Set.range fun p : (∀ w, Fin (Module.finrank ℂ (VR w))) × (∀ w, Fin (Module.finrank ℂ (VC w))) =>
    FontaineMazurTheory.archimedeanPureTensor (fun w => (bR w (p.1 w) : GL (Fin m) ℝ → ℂ)) (fun w => (bC w (p.2 w) : GL (Fin m) ℂ → ℂ)), Set.finite_range _,
    fun u u' hu hu' => ?_⟩
  have eR : ∀ w z, u w z = ∑ j, (bR w).repr ⟨u w, hu w⟩ j * (bR w j : GL (Fin m) ℝ → ℂ) z := fun w z => by
    have := congrArg (fun v : VR w => (v : GL (Fin m) ℝ → ℂ) z) ((bR w).sum_repr ⟨u w, hu w⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have eC : ∀ w z, u' w z = ∑ j, (bC w).repr ⟨u' w, hu' w⟩ j * (bC w j : GL (Fin m) ℂ → ℂ) z := fun w z => by
    have := congrArg (fun v : VC w => (v : GL (Fin m) ℂ → ℂ) z) ((bC w).sum_repr ⟨u' w, hu' w⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have key : FontaineMazurTheory.archimedeanPureTensor u u' = ∑ p : (∀ w, Fin (Module.finrank ℂ (VR w))) × (∀ w, Fin (Module.finrank ℂ (VC w))),
      ((∏ w, (bR w).repr ⟨u w, hu w⟩ (p.1 w)) * ∏ w, (bC w).repr ⟨u' w, hu' w⟩ (p.2 w)) •
        FontaineMazurTheory.archimedeanPureTensor (fun w => (bR w (p.1 w) : GL (Fin m) ℝ → ℂ)) (fun w => (bC w (p.2 w) : GL (Fin m) ℂ → ℂ)) := by
    funext g
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, FontaineMazurTheory.archimedeanPureTensor]
    rw [Finset.prod_congr rfl fun w _ => eR w (g.1 w), Finset.prod_congr rfl fun w _ => eC w (g.2 w),
      Finset.prod_univ_sum, Finset.prod_univ_sum, Fintype.piFinset_univ, Fintype.piFinset_univ, Finset.sum_mul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  rw [key]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

variable {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {k : RP K → Fin m → ℕ} {μ : Par K m}
  {u : RP K → GL (Fin m) ℝ → ℂ} {u' : CP K → GL (Fin m) ℂ → ℂ}

theorem sect_pur_of_mem_prin (hu : ∀ w, u w ∈ principalSeriesKFinite fun i => chR (e w i) (μ.1 w i)) (hu' : ∀ w, u' w ∈ principalSeriesKFinite fun i => chC (l w i) (μ.2 w i)) :
    Sect e l μ (FontaineMazurTheory.archimedeanPureTensor u u') := by
  have c1 : ∀ w, Continuous (u w) := fun w => AutomorphicRepresentationsGL.Loc.smoothG_continuous_comp (hu w).1 (γ := id) fun a b => by fun_prop
  have c2 : ∀ w, Continuous (u' w) := fun w => AutomorphicRepresentationsGL.Loc.smoothG_continuous_comp (hu' w).1 (γ := id) fun a b => by fun_prop
  refine ⟨(continuous_finsetProd _ fun w _ => (c1 w).comp ((continuous_apply w).comp continuous_fst)).mul
    (continuous_finsetProd _ fun w _ => (c2 w).comp ((continuous_apply w).comp continuous_snd)), fun b g hb => ?_⟩
  simp only [FontaineMazurTheory.archimedeanPureTensor, cBI, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
  rw [Finset.prod_congr rfl fun w _ => (hu w).2.2 (b.1 w) (g.1 w) (hb.1 w),
    Finset.prod_congr rfl fun w _ => (hu' w).2.2 (b.2 w) (g.2 w) (hb.2 w), Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp only [AutomorphicRepresentationsGL.BadulescuRenardClassification.cB]
  ring

theorem KF_pur_of_finU (hu : ∀ w, IsRightTranslationFinite (UnitaryMaximalCompact ℝ (Fin m) : Set (GL (Fin m) ℝ)) (u w)) (hu' : ∀ w, IsRightTranslationFinite (UnitaryMaximalCompact ℂ (Fin m) : Set (GL (Fin m) ℂ)) (u' w)) :
    IsMaximalCompactFinite (FontaineMazurTheory.archimedeanPureTensor u u') := by
  obtain ⟨s, hs, hm⟩ := exists_finite_pur_mem_span (K := K) (fun w => Submodule.span ℂ ((fun κ => SymplecticTransfer.rt κ (u w)) '' (UnitaryMaximalCompact ℝ (Fin m) : Set (GL (Fin m) ℝ))))
    (fun w => Submodule.span ℂ ((fun κ => SymplecticTransfer.rt κ (u' w)) '' (UnitaryMaximalCompact ℂ (Fin m) : Set (GL (Fin m) ℂ)))) (fun w => hu w) (fun w => hu' w)
  have : FiniteDimensional ℂ (Submodule.span ℂ s) := FiniteDimensional.span_of_finite ℂ hs
  refine FontaineMazurTheory.J.C.kf_of (U := Submodule.span ℂ s) fun κ hκ => ?_
  have h1 := (Subgroup.mem_pi _).1 (Subgroup.mem_prod.1 hκ).1
  have h2 := (Subgroup.mem_pi _).1 (Subgroup.mem_prod.1 hκ).2
  have e1 : SymplecticTransfer.rt κ (FontaineMazurTheory.archimedeanPureTensor u u') = FontaineMazurTheory.archimedeanPureTensor (fun w => SymplecticTransfer.rt (κ.1 w) (u w)) (fun w => SymplecticTransfer.rt (κ.2 w) (u' w)) := rfl
  rw [e1]
  exact hm _ _ (fun w => Submodule.subset_span ⟨κ.1 w, h1 w (Set.mem_univ _), rfl⟩)
    (fun w => Submodule.subset_span ⟨κ.2 w, h2 w (Set.mem_univ _), rfl⟩)

end lgjs5

section lgjs6
open NumberField Matrix MeasureTheory Filter Topology Set
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)


abbrev ArchimedeanGeneralLinearFactor (K : Type) [Field K] [NumberField K] (m : ℕ) : RP K ⊕ CP K → Type := Sum.elim (fun _ => GL (Fin m) ℝ) (fun _ => GL (Fin m) ℂ)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
def toP (g : ArchimedeanGL₃ K m) : ∀ i : RP K ⊕ CP K, ArchimedeanGeneralLinearFactor K m i
  | .inl w => g.1 w
  | .inr w => g.2 w
def ofP (p : ∀ i : RP K ⊕ CP K, ArchimedeanGeneralLinearFactor K m i) : ArchimedeanGL₃ K m := (fun w => p (.inl w), fun w => p (.inr w))
def ArchimedeanSubmoduleFamily (UR : RP K → Submodule ℂ (GL (Fin m) ℝ → ℂ)) (UC : CP K → Submodule ℂ (GL (Fin m) ℂ → ℂ)) :
    ∀ i : RP K ⊕ CP K, Submodule ℂ (ArchimedeanGeneralLinearFactor K m i → ℂ)
  | .inl w => UR w
  | .inr w => UC w

theorem ofP_updateFactorLinear (p : ∀ i : RP K ⊕ CP K, ArchimedeanGeneralLinearFactor K m i) (w : RP K) (z : GL (Fin m) ℝ) :
    ofP (Function.update p (.inl w) z) = (Function.update (ofP p).1 w z, (ofP p).2) := by
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · show Function.update p (.inl w) z (.inl v) = Function.update (fun w => p (.inl w)) w z v
    by_cases h : v = w
    · subst h
      exact (Function.update_self (Sum.inl v) z p).trans (Function.update_self v z (fun w => p (.inl w))).symm
    · exact (Function.update_of_ne (fun e => h (Sum.inl_injective e)) z p).trans
        (Function.update_of_ne h z (fun w => p (.inl w))).symm
  · show Function.update p (.inl w) z (.inr v) = p (.inr v)
    exact Function.update_of_ne Sum.inr_ne_inl _ _
theorem ofPlaces_update_complex (p : ∀ i : RP K ⊕ CP K, ArchimedeanGeneralLinearFactor K m i) (w : CP K) (z : GL (Fin m) ℂ) :
    ofP (Function.update p (.inr w) z) = ((ofP p).1, Function.update (ofP p).2 w z) := by
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · show Function.update p (.inr w) z (.inl v) = p (.inl v)
    exact Function.update_of_ne Sum.inl_ne_inr _ _
  · show Function.update p (.inr w) z (.inr v) = Function.update (fun w => p (.inr w)) w z v
    by_cases h : v = w
    · subst h
      exact (Function.update_self (Sum.inr v) z p).trans (Function.update_self v z (fun w => p (.inr w))).symm
    · exact (Function.update_of_ne (fun e => h (Sum.inr_injective e)) z p).trans
        (Function.update_of_ne h z (fun w => p (.inr w))).symm

theorem splittingOfFiniteDimExpansion_proof : SplittingOfFiniteDimExpansion := by
  intro hR K _ _ m e l k c lN ν hlN hν hk par P Q hP hQ f
  have memP : ∀ w (x : GL (Fin m) ℝ → ℂ), x ∈ P w ↔ x ∈ RealLocalBlockModule (e w) (k w) ((bp k c).1 w) := fun w x => by rw [← hP w]; rfl
  have memQ : ∀ w (x : GL (Fin m) ℂ → ℂ), x ∈ Q w ↔ x ∈ principalSeriesKFinite fun i => chC (l w i) (c.2 w i) := fun w x => by rw [← hQ w]; rfl
  constructor
  · intro hf
    refine (Submodule.span_le.2 ?_ : ArchimedeanTensorSubmodule P Q ≤ FontaineMazurTheory.J.C.KFiniteBlockSectionSubmodule e l k c) hf
    rintro _ ⟨u, u', hu, hu', rfl⟩
    have hu1 : ∀ w, u w ∈ RealLocalBlockModule (e w) (k w) ((bp k c).1 w) := fun w => (memP w _).1 (hu w)
    have hu2 : ∀ w, u' w ∈ principalSeriesKFinite fun i => chC (l w i) (c.2 w i) := fun w => (memQ w _).1 (hu' w)
    refine ⟨⟨sect_pur_of_mem_prin (fun w => (hu1 w).1) hu2, UnitaryWhittaker.BlockSchurComplement.blk_prI fun w i j hi hj r hr p g hp => (hu1 w).2 i j hi hj r hr p g hp⟩,
      KF_pur_of_finU (fun w => (hu1 w).1.2.1) fun w => (hu2 w).2.1⟩
  · intro hf
    obtain ⟨Ψ, d, hΨ, hfΨ⟩ := rep_of hR hlN hν hk par hf
    set Vs := Submodule.span ℂ ((fun κ => SymplecticTransfer.rt κ f) '' (ArchimedeanMaximalCompactGL K m : Set (ArchimedeanGL₃ K m))) with hVs
    have hK : FiniteDimensional ℂ Vs := hf.2
    have hSM : Vs ≤ FontaineMazurTheory.J.C.KFiniteBlockSectionSubmodule e l k c := Submodule.span_le.2 (by rintro _ ⟨κ, hκ, rfl⟩; exact FontaineMazurTheory.J.C.isKFiniteBlockSection_rightTranslate hf hκ)
    have hfin : ∀ i, FiniteDimensional ℂ (ArchimedeanSubmoduleFamily (fun w => Vs.map (sR w)) (fun w => Vs.map (sC w)) i) := by
      intro i
      cases i with
      | inl w => exact (inferInstance : FiniteDimensional ℂ (Vs.map (sR w)))
      | inr w => exact (inferInstance : FiniteDimensional ℂ (Vs.map (sC w)))
    have hI := interp (ArchimedeanSubmoduleFamily (fun w => Vs.map (sR w)) (fun w => Vs.map (sC w))) hfin (fun p => f (ofP p)) (by
      intro y i
      cases i with
      | inl w =>
        show (fun z : GL (Fin m) ℝ => f (ofP (Function.update y (.inl w) z))) ∈ Vs.map (sR w)
        simp only [ofP_updateFactorLinear]
        exact sliceR hf.1.1 (ofP y) w
      | inr w =>
        show (fun z : GL (Fin m) ℂ => f (ofP (Function.update y (.inr w) z))) ∈ Vs.map (sC w)
        simp only [ofPlaces_update_complex]
        exact sliceC hf.1.1 (ofP y) w)
    have ef : f = LinearMap.funLeft ℂ ℂ (toP (K := K) (m := m)) (fun p => f (ofP p)) := rfl
    rw [ef]
    have hmap := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ (toP (K := K) (m := m))) hI
    rw [Submodule.map_span] at hmap
    refine (Submodule.span_le.2 ?_ : _ ≤ ArchimedeanTensorSubmodule P Q) hmap
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨fun w => u (.inl w), fun w => u (.inr w), fun w => ?_, fun w => ?_, ?_⟩
    · have h1 : u (.inl w) ∈ Vs.map (sR w) := hu (.inl w)
      obtain ⟨v, hv, e1⟩ := h1
      have := sR_mem (hSM hv) w ((smooth_restrict_of_mem_span_translates hΨ hfΨ hv).1 w)
      rw [e1] at this
      exact (memP w _).2 this
    · have h1 : u (.inr w) ∈ Vs.map (sC w) := hu (.inr w)
      obtain ⟨v, hv, e1⟩ := h1
      have := sC_mem (hSM hv) w ((smooth_restrict_of_mem_span_translates hΨ hfΨ hv).2 w)
      rw [e1] at this
      exact (memQ w _).2 this
    · funext g
      simp only [LinearMap.funLeft_apply, FontaineMazurTheory.archimedeanPureTensor]
      rw [Fintype.prod_sum_type]
      rfl

end lgjs6

end FontaineMazurTheory.J.StandardModuleBlocks₂
namespace FontaineMazurTheory.J
theorem stdLoc : StdLoc := StandardModuleBlocks₂.stdLoc'
theorem splittingOfFiniteDimExpansion_holds : SplittingOfFiniteDimExpansion := StandardModuleBlocks₂.splittingOfFiniteDimExpansion_proof
end FontaineMazurTheory.J
