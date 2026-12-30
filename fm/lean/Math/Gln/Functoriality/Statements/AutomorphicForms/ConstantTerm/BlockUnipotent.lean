import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.LanglandsConverseDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnipotentRadical
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Basic
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.ConstantTermMeasure
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.LeviDecomposition
import Gln.Functoriality.Statements.Adeles.ParabolicSubgroups.IwasawaDecomposition
section
open NumberField Matrix Finset
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.V.BlockUnipotent₂
open RamanujanSelberg (Blk blk uni)
open RamanujanSelberg.UnipotentRadicalParametrization (uni_val blk_pos blk_neg uni_add)
variable {r : ℕ} {m : Fin r → ℕ}
def cu (m : Fin r → ℕ) (i : Fin r) : ℕ := ∑ l with l < i, m l
def sg (i : Fin r) (a : Fin (m i)) : Fin (∑ i, m i) := finSigmaFinEquiv (⟨i, a⟩ : Σ i, Fin (m i))
def bk (a : Fin (∑ i, m i)) : Fin r := (finSigmaFinEquiv.symm a).1
theorem blockPosition_val (i : Fin r) (a : Fin (m i)) : (sg i a).val = cu m i + a.val := by
  unfold sg cu
  rw [finSigmaFinEquiv_apply]
  congr 1
  refine sum_bij (fun x _ => Fin.castLE i.2.le x) (fun x _ => mem_filter.2 ⟨mem_univ _, x.2⟩) (fun x _ y _ e => by simpa using e)
    (fun j hj => ⟨⟨j, by simpa using hj⟩, mem_univ _, rfl⟩) fun _ _ => rfl
theorem exists_sg_bk_eq (a : Fin (∑ i, m i)) : ∃ b : Fin (m (bk a)), sg (bk a) b = a :=
  ⟨(finSigmaFinEquiv.symm a).2, finSigmaFinEquiv.apply_symm_apply a⟩
theorem blockPosition_inj {i : Fin r} {a b : Fin (m i)} : sg i a = sg i b ↔ a = b := by
  constructor
  · intro h
    have := congrArg Fin.val h
    rw [blockPosition_val, blockPosition_val] at this
    exact Fin.ext (by omega)
  · rintro rfl; rfl
theorem cu_add_le_cu_of_lt {i j : Fin r} (h : i < j) : cu m i + m i ≤ cu m j := by
  unfold cu
  have h1 : ∑ x ∈ insert i (univ.filter (· < i)), m x ≤ ∑ x with x < j, m x :=
    sum_le_sum_of_subset fun x hx => by
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hx ⊢
      rcases hx with rfl | hx
      exacts [h, hx.trans h]
  rw [sum_insert (by simp)] at h1
  omega
theorem cu_add_le_sum (i : Fin r) : cu m i + m i ≤ ∑ l, m l := by
  unfold cu
  have h1 : ∑ x ∈ insert i (univ.filter (· < i)), m x ≤ ∑ x, m x :=
    sum_le_sum_of_subset fun x hx => mem_univ _
  rw [sum_insert (by simp)] at h1
  omega
theorem cu_le_cu_of_le {i j : Fin r} (h : i ≤ j) : cu m i ≤ cu m j := by
  rcases h.lt_or_eq with h | rfl
  · have := cu_add_le_cu_of_lt (m := m) h
    omega
  · exact le_rfl
theorem cutPoint_blockIndex_bounds (a : Fin (∑ i, m i)) : cu m (bk a) ≤ a.val ∧ a.val < cu m (bk a) + m (bk a) := by
  obtain ⟨b, hb⟩ := exists_sg_bk_eq a
  have := blockPosition_val _ b
  rw [hb] at this
  have := b.2
  omega
theorem lt_cutPoint_of_blockIndex_lt {a : Fin (∑ i, m i)} {i : Fin r} (h : bk a < i) : a.val < cu m i := by
  have := cutPoint_blockIndex_bounds a
  have := cu_add_le_cu_of_lt (m := m) h
  omega
theorem cutPoint_le_of_le_blockIndex {a : Fin (∑ i, m i)} {i : Fin r} (h : i ≤ bk a) : cu m i ≤ a.val :=
  (cu_le_cu_of_le h).trans (cutPoint_blockIndex_bounds a).1
theorem bk_sg_eq (i : Fin r) (a : Fin (m i)) : bk (sg i a) = i := by
  unfold bk sg
  rw [Equiv.symm_apply_apply]
section mat
variable {A : Type} [CommRing A]
def em (i : Fin r) (a : ℕ) (p : Blk (m i) a) : Blk (∑ i, m i) (cu m i + a) :=
  ⟨(sg i p.1.1, sg i p.1.2), by rw [blockPosition_val, blockPosition_val]; have := p.2; omega⟩
theorem em_inj (i : Fin r) (a : ℕ) : Function.Injective (em (m := m) i a) := by
  intro p q h
  have h1 := congrArg (fun z => z.1.1) h
  have h2 := congrArg (fun z => z.1.2) h
  exact Subtype.ext (Prod.ext (blockPosition_inj.1 h1) (blockPosition_inj.1 h2))
theorem levi_uni (i : Fin r) (a : ℕ) (ha : a ≤ m i) (x : Blk (∑ i, m i) (cu m i + a) → A) :
    AutomorphicRepresentation.HasLeviBlocks (uni x) (Pi.mulSingle i (uni fun p => x (em i a p))) := by
  refine ⟨fun c d hcd => ?_, fun i' p q => ?_⟩
  · have hd : d.val < c.val := by
      have h1 := lt_cutPoint_of_blockIndex_lt (m := m) (a := d) (i := bk c) hcd
      have h2 := (cutPoint_blockIndex_bounds c).1
      omega
    rw [uni_val, one_apply_ne (fun e => by rw [e] at hd; omega), zero_add, blk_neg]
    omega
  · change (uni x).val (sg i' p) (sg i' q) = _
    by_cases h : i' = i
    · subst h
      rw [Pi.mulSingle_eq_same, uni_val, uni_val]
      congr 1
      · by_cases e : p = q
        · rw [e, one_apply_eq, one_apply_eq]
        · rw [one_apply_ne (fun z => e (blockPosition_inj.1 z)), one_apply_ne e]
      · by_cases k : p.val < a ∧ a ≤ q.val
        · rw [blk_pos _ k, blk_pos x (by rw [blockPosition_val, blockPosition_val]; omega)]
          rfl
        · rw [blk_neg _ k, blk_neg x (by rw [blockPosition_val, blockPosition_val]; omega)]
    · rw [Pi.mulSingle_eq_of_ne h, uni_val, blk_neg, add_zero]
      · by_cases e : p = q
        · rw [e, one_apply_eq, Units.val_one, one_apply_eq]
        · rw [one_apply_ne (fun z => e (blockPosition_inj.1 z))]; exact (one_apply_ne e).symm
      · rcases lt_or_gt_of_ne h with h | h
        · have := cu_add_le_cu_of_lt (m := m) h
          have := q.2
          rw [blockPosition_val, blockPosition_val]
          omega
        · have := cu_add_le_cu_of_lt (m := m) h
          have := q.2
          rw [blockPosition_val, blockPosition_val]
          omega
theorem rows (S : GL (Fin (∑ i, m i)) A → Prop) (h1 : S 1) (hm : ∀ T U, S T → S U → S (T * U))
    (hT : ∀ i : Fin r, 0 < i.val → ∀ x : Blk (∑ i, m i) (cu m i) → A, S (uni x))
    (U : GL (Fin (∑ i, m i)) A) (hU : ∀ a b, ¬ bk a < bk b → U.val a b = (1 : Matrix _ _ A) a b) : S U := by
  have key : ∀ (s : ℕ) (U : GL (Fin (∑ i, m i)) A), (∀ a b, ¬ bk a < bk b → U.val a b = (1 : Matrix _ _ A) a b) →
      (∀ a, s ≤ a.val → ∀ b, U.val a b = (1 : Matrix _ _ A) a b) → S U := by
    intro s
    induction s with
    | zero =>
      intro U _ h
      have : U = 1 := Units.ext (Matrix.ext fun a b => h a (Nat.zero_le _) b)
      rw [this]
      exact h1
    | succ s ih =>
      intro U hU hr
      by_cases hs : s < ∑ i, m i
      · let a0 : Fin (∑ i, m i) := ⟨s, hs⟩
        by_cases hl : (bk a0).val + 1 < r
        · let i1 : Fin r := ⟨(bk a0).val + 1, hl⟩
          have hi : bk a0 < i1 := Fin.lt_def.2 (Nat.lt_succ_self _)
          have hs1 : s < cu m i1 := lt_cutPoint_of_blockIndex_lt (a := a0) hi
          let x : Blk (∑ i, m i) (cu m i1) → A := fun p => if p.1.1 = a0 then U.val a0 p.1.2 else 0
          have hinv : uni x * uni (-x) = 1 := by
            rw [← uni_add, add_neg_cancel]
            refine Units.ext ?_
            show 1 + blk 0 = 1
            have : blk (0 : Blk (∑ i, m i) (cu m i1) → A) = 0 := by
              ext a b
              by_cases k : a.val < cu m i1 ∧ cu m i1 ≤ b.val
              · rw [blk_pos _ k]; rfl
              · rw [blk_neg _ k]; rfl
            rw [this, add_zero]
          have hU' : ∀ a b, (uni (-x) * U).val a b = if a = a0 then (1 : Matrix _ _ A) a b else U.val a b := by
            intro a b
            have e0 : (uni (-x) * U).val a b = U.val a b + ∑ c, blk (-x) a c * U.val c b := by
              show ((1 + blk (-x)) * U.val) a b = _
              rw [add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
            rw [e0]
            by_cases ha : a = a0
            · subst ha
              rw [if_pos rfl]
              have e1 : ∑ c, blk (-x) a0 c * U.val c b = blk (-x) a0 b * U.val b b := by
                refine Finset.sum_eq_single b (fun c _ hc => ?_) (fun h => absurd (mem_univ _) h)
                by_cases k : a0.val < cu m i1 ∧ cu m i1 ≤ c.val
                · rw [hr c (by have := k.2; omega) b, one_apply_ne hc, mul_zero]
                · rw [blk_neg _ k, zero_mul]
              rw [e1, hU b b (lt_irrefl _), one_apply_eq, mul_one]
              by_cases k : cu m i1 ≤ b.val
              · have k' : a0.val < cu m i1 ∧ cu m i1 ≤ b.val := ⟨hs1, k⟩
                rw [blk_pos _ k']
                have ne : a0 ≠ b := fun e => by rw [← e] at k; exact absurd k (not_le.2 hs1)
                simp [x, one_apply_ne ne]
              · have k' : ¬ (a0.val < cu m i1 ∧ cu m i1 ≤ b.val) := fun z => k z.2
                rw [blk_neg _ k', add_zero]
                refine hU a0 b fun z => k (cutPoint_le_of_le_blockIndex (a := b) ?_)
                exact Fin.le_def.2 (Nat.succ_le_of_lt (Fin.lt_def.1 z))
            · rw [if_neg ha]
              have : ∑ c, blk (-x) a c * U.val c b = 0 := by
                refine Finset.sum_eq_zero fun c _ => ?_
                by_cases k : a.val < cu m i1 ∧ cu m i1 ≤ c.val
                · rw [blk_pos _ k]
                  simp [x, ha]
                · rw [blk_neg _ k, zero_mul]
              rw [this, add_zero]
          have e : U = uni x * (uni (-x) * U) := by rw [← mul_assoc, hinv, one_mul]
          rw [e]
          refine hm _ _ (hT i1 (Nat.succ_pos _) x) (ih _ (fun a b hab => ?_) (fun a ha b => ?_))
          · rw [hU']
            split_ifs with z
            · rfl
            · exact hU a b hab
          · rw [hU']
            split_ifs with z
            · rfl
            · refine hr a ?_ b
              have : a.val ≠ s := fun q => z (Fin.ext q)
              omega
        · refine ih U hU fun a ha b => ?_
          by_cases z : a.val = s
          · refine hU a b fun q => hl ?_
            have h1 : a = a0 := Fin.ext z
            have := (bk b).2
            rw [h1] at q
            have := Fin.lt_def.1 q
            omega
          · exact hr a (by omega) b
      · refine ih U hU fun a ha b => hr a ?_ b
        have := a.2
        omega
  exact key (∑ i, m i) U hU (fun a ha => absurd a.2 (by omega))
end mat
end AutomorphicRepComparison.V.BlockUnipotent₂
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace AutomorphicRepComparison.V.BlockUnipotent₂
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Blk blk uni)
open RamanujanSelberg.UnipotentRadicalParametrization (uni_val blk_pos blk_neg wt rad_uni ne_of_blk wt_le)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct φK jG tG)
open IsobaricSumTheory (adelicUnipotent)
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
def push {ι ι' : Type} (e : ι' → ι) (he : Function.Injective e) (M : Avg K ι) : Avg K ι' :=
  letI := M.ms
  letI : MeasurableSpace (ι → AdeleRingProduct K) := borel _
  letI : MeasurableSpace (ι' → AdeleRingProduct K) := borel _
  haveI : BorelSpace (ι → AdeleRingProduct K) := ⟨rfl⟩
  haveI : BorelSpace (ι' → AdeleRingProduct K) := ⟨rfl⟩
  have c : Continuous fun x : ι → AdeleRingProduct K => fun p => x (e p) := continuous_pi fun p => continuous_apply _
  { Z := M.Z
    ms := M.ms
    ν := M.ν
    prob := M.prob
    p := fun z q => M.p z (e q)
    mp := c.measurable.comp M.mp
    Q := (fun x : ι → AdeleRingProduct K => fun p => x (e p)) '' M.Q
    cpt := M.cpt.image c
    mem := fun z => ⟨_, M.mem z, rfl⟩
    inv := fun F hF b => by
      have h := M.inv (fun x => F fun p => x (e p)) ⟨hF.1.comp c, fun a u => hF.2 (fun q => a (e q)) _⟩
        (Function.extend e b 0)
      have s : ∀ x : ι → AdeleRingProduct K, (fun p => (x + Function.extend e b 0) (e p)) = (fun p => x (e p)) + b := fun x =>
        funext fun p => by simp [he.extend_apply]
      simpa only [s] using h }
theorem pushforward_mean {ι ι' : Type} (e : ι' → ι) (he : Function.Injective e) (M : Avg K ι) (F : (ι' → AdeleRingProduct K) → ℂ) :
    (push e he M).av F = M.av fun x => F fun p => x (e p) := rfl
def radicalCoordinates₂ {j : ℕ} (g : GK K N) : Blk N j → AdeleRingProduct K := fun p => (jG g).val p.1.1 p.1.2
theorem jG_uniA_eq_uni {j : ℕ} (x : Blk N j → AdeleRingProduct K) : jG (adelicUnipotent x : GK K N) = uni x := LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self _
theorem crd_uniA_eq_self {j : ℕ} (x : Blk N j → AdeleRingProduct K) : radicalCoordinates₂ (adelicUnipotent x : GK K N) = x := by
  funext p
  show (jG (adelicUnipotent x : GK K N)).val p.1.1 p.1.2 = _
  rw [jG_uniA_eq_uni]
  exact RamanujanSelberg.UnipotentRadicalParametrization.uni_ent x p
theorem jG_entry_eq_one_entry_of_mem_radA {w : Fin N → ℤ} {g : GK K N} (h : g ∈ adelicUnipotentRadical K (Fin N) w) (a b : Fin N) (l : w a ≤ w b) :
    (jG g).val a b = (1 : Matrix (Fin N) (Fin N) (AdeleRingProduct K)) a b := by
  obtain ⟨h1, h2, h3⟩ := mem_adelicUnipotentRadical.1 h
  refine LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w' => (h1 w' a b l).trans ?_) (fun w' => (h2 w' a b l).trans ?_) ((h3 a b l).trans ?_) <;>
    simp only [Matrix.one_apply] <;> split_ifs <;> rfl
theorem adelicUnipotent_eq_of_mem_radical (c : Fin N) {g : GK K N} (h : g ∈ adelicUnipotentRadical K (Fin N) (wt c)) : adelicUnipotent (j := c.val + 1) (radicalCoordinates₂ g) = g :=
  IsobaricSumTheory.ConstantTermAveraging.adelicGLEmbedding_injective (by
    rw [jG_uniA_eq_uni]
    refine Units.ext (Matrix.ext fun a b => ?_)
    rw [uni_val]
    by_cases k : a.val < c.val + 1 ∧ c.val + 1 ≤ b.val
    · rw [blk_pos _ k, one_apply_ne (ne_of_blk k), zero_add]
      rfl
    · rw [blk_neg _ k, add_zero]
      exact (jG_entry_eq_one_entry_of_mem_radA h a b (wt_le k)).symm)
theorem adelicUnipotent_mem_radical (c : Fin N) (x : Blk N (c.val + 1) → AdeleRingProduct K) : (adelicUnipotent x : GK K N) ∈ adelicUnipotentRadical K (Fin N) (wt c) := by
  have e : ∀ {B : Type} [CommRing B] (f : AdeleRingProduct K →+* B), GeneralLinearGroup.map f (uni x) = uni fun p => f (x p) :=
    fun f => RamanujanSelberg.UnipotentRadicalParametrization.map_uni f x
  refine mem_adelicUnipotentRadical.2 ⟨fun w => ?_, fun w => ?_, ?_⟩
  · show SymplecticTransfer.Rad _ (GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eR w) (uni x)).val
    rw [e]
    exact rad_uni c _
  · show SymplecticTransfer.Rad _ (GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eC w) (uni x)).val
    rw [e]
    exact rad_uni c _
  · show SymplecticTransfer.Rad _ (GeneralLinearGroup.map (RingHom.snd _ _) (uni x)).val
    rw [e]
    exact rad_uni c _
theorem adelicUnipotent_mem_normOne (c : Fin N) (x : Blk N (c.val + 1) → AdeleRingProduct K) : (adelicUnipotent x : GK K N) ∈ G1 K (Fin N) :=
  mem_normOneSubgroup.2 (by rw [adelicDet_eq_one_of_mem_unipotentRadical (adelicUnipotent_mem_radical c x), ideleNorm_one₂])
theorem continuous_blockCoordinate {j : ℕ} : Continuous (radicalCoordinates₂ (K := K) (N := N) (j := j)) :=
  continuous_pi fun p => by
    have h : Continuous fun g : GK K N => (jG g).val := Units.continuous_val.comp LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous
    exact (continuous_apply_apply _ _).comp h
theorem blockCoordinate_mul {j : ℕ} (g h : GK K N) (hg : jG g = uni (radicalCoordinates₂ (j := j) g)) (hh : jG h = uni (radicalCoordinates₂ (j := j) h)) :
    radicalCoordinates₂ (j := j) (g * h) = radicalCoordinates₂ g + radicalCoordinates₂ h := by
  have : g * h = adelicUnipotent (radicalCoordinates₂ (j := j) g + radicalCoordinates₂ (j := j) h) := IsobaricSumTheory.ConstantTermAveraging.adelicGLEmbedding_injective (by
    rw [map_mul, hg, hh, jG_uniA_eq_uni, RamanujanSelberg.UnipotentRadicalParametrization.uni_add])
  rw [this, crd_uniA_eq_self]
theorem avg_q (c : Fin N) (ν : Measure ((adelicUnipotentRadical K (Fin N) (wt c)).subgroupOf (G1 K (Fin N)))) (E)
    (q : SymplecticTransfer.IsQ (Γ1 K (Fin N)) ((adelicUnipotentRadical K (Fin N) (wt c)).subgroupOf (G1 K (Fin N))) ν E) :
    ∃ M : Avg K (Blk N (c.val + 1)), ∀ F, M.av F = ∫ z in E, F (radicalCoordinates₂ z.1.1) ∂ν := by
  letI : MeasurableSpace (Blk N (c.val + 1) → AdeleRingProduct K) := borel _
  haveI : BorelSpace (Blk N (c.val + 1) → AdeleRingProduct K) := ⟨rfl⟩
  haveI lc : LocallyCompactSpace ((adelicUnipotentRadical K (Fin N) (wt c)).subgroupOf (G1 K (Fin N))) := by
    rw [← RamanujanSelberg.UnipotentRadicalParametrization.rad_eq c]
    infer_instance
  obtain ⟨Q, hQ, hE⟩ := q.2.2.2
  let co : ((adelicUnipotentRadical K (Fin N) (wt c)).subgroupOf (G1 K (Fin N))) → Blk N (c.val + 1) → AdeleRingProduct K := fun z => radicalCoordinates₂ z.1.1
  have cco : Continuous co := continuous_blockCoordinate.comp (continuous_subtype_val.comp continuous_subtype_val)
  have mem : ∀ z : ((adelicUnipotentRadical K (Fin N) (wt c)).subgroupOf (G1 K (Fin N))), z.1.1 ∈ adelicUnipotentRadical K (Fin N) (wt c) :=
    fun z => Subgroup.mem_subgroupOf.1 z.2
  have key : ∀ f : (Blk N (c.val + 1) → AdeleRingProduct K) → ℂ, ∫ z in E, f (if z ∈ Q then co z else 0) ∂ν = ∫ z in E, f (co z) ∂ν := fun f =>
    integral_congr_ae ((ae_restrict_mem₀ q.2.1.nullMeasurableSet).mono fun z hz => by
      show f (if z ∈ Q then co z else 0) = _
      rw [if_pos (hE hz)])
  have hj : ∀ z : ((adelicUnipotentRadical K (Fin N) (wt c)).subgroupOf (G1 K (Fin N))), jG z.1.1 = uni (co z) := fun z => by
    rw [← jG_uniA_eq_uni]
    exact congrArg jG (adelicUnipotent_eq_of_mem_radical c (mem z)).symm
  have cm : ∀ u v : ((adelicUnipotentRadical K (Fin N) (wt c)).subgroupOf (G1 K (Fin N))), co (u * v) = co u + co v := fun u v =>
    blockCoordinate_mul u.1.1 v.1.1 (hj u) (hj v)
  refine ⟨{ Z := _, ν := ν.restrict E, prob := q.prob, p := fun z => if z ∈ Q then co z else 0,
            mp := Measurable.ite hQ.measurableSet cco.measurable measurable_const,
            Q := insert 0 (co '' Q), cpt := (hQ.image cco).insert 0, mem := fun z => ?_, inv := fun F hF b => ?_ },
          fun F => key F⟩
  · show (if z ∈ Q then co z else 0) ∈ _
    split_ifs with hz
    · exact .inr ⟨z, hz, rfl⟩
    · exact .inl rfl
  · rw [key F, key fun u => F (u + b)]
    let B : ((adelicUnipotentRadical K (Fin N) (wt c)).subgroupOf (G1 K (Fin N))) :=
      ⟨⟨adelicUnipotent b, adelicUnipotent_mem_normOne c b⟩, Subgroup.mem_subgroupOf.2 (adelicUnipotent_mem_radical c b)⟩
    have cB : co B = b := crd_uniA_eq_self b
    have := q.integral_mul_right (f := fun u => F (co u)) (fun γ hγ u => ?_) B
    · simpa only [cm, cB] using this
    · obtain ⟨g, hg⟩ := mem_Γ1.1 hγ
      show F (co (γ * u)) = F (co u)
      rw [cm]
      have : co γ = fun p => φK K (g.val p.1.1 p.1.2) := by
        funext p
        show (jG γ.1.1).val p.1.1 p.1.2 = _
        rw [← hg, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]
        rfl
      rw [this]
      exact hF.2 (fun p => g.val p.1.1 p.1.2) _
end AutomorphicRepComparison.V.BlockUnipotent₂
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.V
namespace BlockUnipotent₂
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Blk blk uni)
open RamanujanSelberg.UnipotentRadicalParametrization (wt)
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct φK jG tG)
open IsobaricSumTheory (adelicUnipotent)
open InducedModule (adelicBlockDiagonal₂ slc dlt AdelicLevi)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
theorem leviEmbedding_rational (γ : ∀ i, GL (Fin (m i)) K) :
    (adelicBlockDiagonal₂ (fun i => rationalToAdelicGL₄ K _ (γ i)) : GK K (∑ i, m i)) = rationalToAdelicGL₄ K _ (IsobaricSumTheory.blockDiagonalGL₄ γ) :=
  IsobaricSumTheory.ConstantTermAveraging.adelicGLEmbedding_injective ((IsobaricSumTheory.ELev3.jG_levi_eq _).trans (by
    rw [LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, IsobaricSumTheory.ELev1.map_leviMatrix]
    simp only [LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]))
theorem cond {c : Finset ℕ} (hcut : ∀ j, 0 < j → j < ∑ i, m i → (j ∈ c ↔ ∃ i, j = ∑ l with l < i, m l))
    (γ : ∀ i, GL (Fin (m i)) K) : ∀ j ∈ c, ∀ a b : Fin (∑ i, m i), b.val < j → j ≤ a.val → (IsobaricSumTheory.blockDiagonalGL₄ γ).val a b = 0 := by
  intro j hj a b hb ha
  obtain ⟨i, rfl⟩ := (hcut _ (by omega) (by have := a.2; omega)).1 hj
  have h1 : bk b < i := not_le.1 fun z => by
    have := cutPoint_le_of_le_blockIndex (m := m) z
    unfold cu at this
    omega
  have h2 : i ≤ bk a := not_lt.1 fun z => by
    have := lt_cutPoint_of_blockIndex_lt (m := m) z
    unfold cu at this
    omega
  exact (IsobaricSumTheory.ELev1.levi_leviMatrix γ).1 (lt_of_lt_of_le h1 h2)
theorem isLeviRationalInvariant_of_cuts {c : Finset ℕ} {f : Fa K (∑ i, m i)} (hC : InC c f)
    (hcut : ∀ j, 0 < j → j < ∑ i, m i → (j ∈ c ↔ ∃ i, j = ∑ l with l < i, m l)) : IsLeviRationalInvariant₂ f := fun γ g => by
  rw [leviEmbedding_rational]
  exact hC.1 _ (cond hcut γ) g
theorem unipotentInvariant_of_cuts (hm : ∀ i, 0 < m i) {c : Finset ℕ} {f : Fa K (∑ i, m i)} (hC : InC c f)
    (hcut : ∀ j, 0 < j → j < ∑ i, m i → (j ∈ c ↔ ∃ i, j = ∑ l with l < i, m l)) : IsUnipotentRadicalInvariant₃ f := by
  obtain ⟨-, -, -, -, -, l6, -⟩ := IsobaricSumTheory.lev_main IsobaricSumTheory.bas_main K r m hm
  intro u hu g
  have hL := (l6 u _ hu).2.2.2
  have e := rows (A := AdeleRingProduct K) (m := m) (fun V => ∀ g, f (tG V * g) = f g)
    (fun g => by
      have : (tG (1 : GL (Fin (∑ i, m i)) (AdeleRingProduct K)) : GK K _) = 1 := by
        rw [← map_one jG]
        exact LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self 1
      rw [this, one_mul])
    (fun T U hT hU g => by rw [IsobaricSumTheory.Bas.tG_map_mul, mul_assoc, hT, hU])
    (fun i hi x g => by
      have h0 : 0 < cu m i := by
        have := cu_add_le_cu_of_lt (m := m) (i := ⟨0, by have := i.2; omega⟩) (j := i) (Fin.lt_def.2 hi)
        have := hm ⟨0, by have := i.2; omega⟩
        omega
      have h1 : cu m i < ∑ l, m l := by
        have := cu_add_le_sum (m := m) i
        have := hm i
        omega
      exact hC.2 _ ((hcut _ h0 h1).2 ⟨i, rfl⟩) x g)
    (jG u) (fun a b hab => ?_)
  · have := e g
    rwa [show (tG (jG u) : GK K _) = u from LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self u] at this
  · rcases lt_or_eq_of_le (not_lt.1 hab) with h | h
    · rw [hL.1 h, one_apply_ne]
      rintro rfl
      exact lt_irrefl _ h
    · obtain ⟨⟨i, p⟩, rfl⟩ := finSigmaFinEquiv.surjective a
      obtain ⟨⟨i', q⟩, rfl⟩ := finSigmaFinEquiv.surjective b
      have hi : i' = i := by
        have e1 := bk_sg_eq (m := m) i p
        have e2 := bk_sg_eq (m := m) i' q
        unfold sg at e1 e2
        rw [← e2, ← e1]
        exact h
      subst hi
      rw [hL.2 i' p q]
      have : ((jG ((1 : ∀ i, GK K (m i)) i')).val) = 1 := by
        rw [Pi.one_apply, map_one]
        rfl
      rw [this]
      by_cases z : p = q
      · rw [z, one_apply_eq, one_apply_eq]
      · rw [one_apply_ne z, one_apply_ne]
        exact fun w => z (blockPosition_inj.1 w)
theorem hasAdelicLeviComponent_adelicUnipotent (hm : ∀ i, 0 < m i) (i : Fin r) (a : ℕ) (ha : a ≤ m i) (x : Blk (∑ i, m i) (cu m i + a) → AdeleRingProduct K) :
    HasAdelicLeviComponent (adelicUnipotent x : GK K (∑ i, m i)) (Pi.mulSingle i (adelicUnipotent fun p => x (em i a p))) := by
  obtain ⟨-, -, -, -, -, -, l7, -⟩ := IsobaricSumTheory.lev_main IsobaricSumTheory.bas_main K r m hm
  refine l7 _ _ ?_
  rw [jG_uniA_eq_uni]
  have : (fun i' => jG ((Pi.mulSingle i (adelicUnipotent fun p => x (em i a p)) : ∀ i, GK K (m i)) i')) =
      Pi.mulSingle i (uni fun p => x (em i a p)) := by
    funext i'
    by_cases h : i' = i
    · subst h
      rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, jG_uniA_eq_uni]
    · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h, map_one]
  rw [this]
  exact levi_uni i a ha x
theorem apply_uniA_mul_eq_apply_levG_mul_of_NI (hm : ∀ i, 0 < m i) {f : Fa K (∑ i, m i)} (hN : IsUnipotentRadicalInvariant₃ f) (i : Fin r) (a : ℕ) (ha : a ≤ m i)
    (x : Blk (∑ i, m i) (cu m i + a) → AdeleRingProduct K) (G : GK K (∑ i, m i)) :
    f (adelicUnipotent x * G) = f (adelicBlockDiagonal₂ (Pi.mulSingle i (adelicUnipotent fun p => x (em i a p))) * G) := by
  obtain ⟨-, g2, -, -, -, -, g7, g8, -⟩ := InducedModule.grp K r m
  set y : AdelicLevi K m := Pi.mulSingle i (adelicUnipotent fun p => x (em i a p))
  have h1 := hasAdelicLeviComponent_adelicUnipotent hm i a ha x
  have h2 := (g8 _ _ (g2 y)).1
  have h3 := g7 _ _ _ _ h1 h2
  rw [mul_inv_cancel] at h3
  have := hN _ h3 (adelicBlockDiagonal₂ y * G)
  rw [← this]
  congr 1
  group
theorem g1_single (i : Fin r) (c : Fin (m i)) (t : Blk (m i) (c.val + 1) → AdeleRingProduct K) (i' : Fin r) :
    (Pi.mulSingle i (adelicUnipotent t) : AdelicLevi K m) i' ∈ G1 K (Fin (m i')) := by
  by_cases h : i' = i
  · subst h
    rw [Pi.mulSingle_eq_same]
    exact adelicUnipotent_mem_normOne c t
  · rw [Pi.mulSingle_eq_of_ne h]
    exact one_mem _
theorem leviModulus_mulSingle_unipotent (i : Fin r) (c : Fin (m i)) (t : Blk (m i) (c.val + 1) → AdeleRingProduct K) :
    dlt (Pi.mulSingle i (adelicUnipotent t) : AdelicLevi K m) = 1 := by
  unfold dlt
  have : ∀ i', abI (adelicDet ((Pi.mulSingle i (adelicUnipotent t) : AdelicLevi K m) i')) ^ AutomorphicRepresentation.rho m i' = 1 := fun i' => by
    rw [mem_normOneSubgroup.1 (g1_single i c t i'), Real.one_rpow]
  simp [this]
theorem update_mul_eq_mulSingle_mul (y : AdelicLevi K m) (i : Fin r) (A h : GK K (m i)) :
    Function.update y i (A * h) = Pi.mulSingle i A * Function.update y i h := by
  funext i'
  by_cases e : i' = i
  · subst e
    simp
  · simp [e]
theorem slice_eq {f : Fa K (∑ i, m i)} (g : GK K (∑ i, m i)) (i : Fin r) (y : AdelicLevi K m) (c : Fin (m i))
    (t : Blk (m i) (c.val + 1) → AdeleRingProduct K) (h : GK K (m i)) :
    vr (slc (rt g f)) i y (adelicUnipotent t * h) = (dlt (Function.update y i h))⁻¹ *
      f (adelicBlockDiagonal₂ (Pi.mulSingle i (adelicUnipotent t)) * (adelicBlockDiagonal₂ (Function.update y i h) * g)) := by
  obtain ⟨-, -, g3, -⟩ := InducedModule.grp K r m
  show (dlt (Function.update y i (adelicUnipotent t * h)))⁻¹ * f (adelicBlockDiagonal₂ (Function.update y i (adelicUnipotent t * h)) * g) = _
  rw [update_mul_eq_mulSingle_mul, (g3 _ _).1, (g3 _ _).2.1, leviModulus_mulSingle_unipotent, one_mul, mul_assoc]
theorem per_of {f : Fa K (∑ i, m i)} (hf : Continuous f) (hM : IsLeviRationalInvariant₂ f) (i : Fin r) (a : ℕ) (G : GK K (∑ i, m i)) :
    Per fun t : Blk (m i) a → AdeleRingProduct K => f (adelicBlockDiagonal₂ (Pi.mulSingle i (adelicUnipotent t) : AdelicLevi K m) * G) := by
  obtain ⟨-, -, g3, -, g5, -⟩ := InducedModule.grp K r m
  refine ⟨hf.comp ((g5.comp ((continuous_mulSingle i).comp (IsobaricSumTheory.Bas.continuous_adelicUnipotent a))).mul continuous_const), fun b u => ?_⟩
  show f (adelicBlockDiagonal₂ (Pi.mulSingle i (adelicUnipotent ((fun p => φK K (b p)) + u)) : AdelicLevi K m) * G) = f (adelicBlockDiagonal₂ (Pi.mulSingle i (adelicUnipotent u) : AdelicLevi K m) * G)
  rw [IsobaricSumTheory.Bas.adelicUnipotent_add, IsobaricSumTheory.ConstantTermAveraging.adelicUnipotent_rational, Pi.mulSingle_mul, (g3 _ _).1, mul_assoc]
  have e : (Pi.mulSingle i (rationalToAdelicGL₄ K _ (uni b)) : AdelicLevi K m) =
      fun i' => rationalToAdelicGL₄ K _ ((Pi.mulSingle i (uni b) : ∀ i, GL (Fin (m i)) K) i') := by
    funext i'
    by_cases h : i' = i
    · subst h
      simp
    · simp [h]
  rw [e]
  exact hM _ _
theorem cs_of (hA : Avs) (hm : ∀ i, 0 < m i) {c : Finset ℕ} {f : Fa K (∑ i, m i)} (hf : Continuous f)
    (hcut : ∀ j, 0 < j → j < ∑ i, m i → (j ∈ c ↔ ∃ i, j = ∑ l with l < i, m l))
    (hav : ∀ j, 0 < j → j < ∑ i, m i → j ∉ c → ∃ M : Avg K (RamanujanSelberg.Blk (∑ i, m i) j), cterm M f = 0)
    (hN : IsUnipotentRadicalInvariant₃ f) (hM : IsLeviRationalInvariant₂ f) (g : GK K (∑ i, m i)) (i : Fin r) (y : AdelicLevi K m) : IsCuspidalFunction (vr (slc (rt g f)) i y) := by
  intro x
  rintro U ⟨c', ⟨b, hb⟩, rfl⟩ ν E q g1
  obtain ⟨M2, hM2⟩ := avg_q c' ν E q
  have ha : c'.val + 1 < m i := by
    have := Fin.lt_def.1 hb
    have := b.2
    omega
  have hj0 : 0 < cu m i + (c'.val + 1) := by omega
  have hjN : cu m i + (c'.val + 1) < ∑ l, m l := by
    have := cu_add_le_sum (m := m) i
    omega
  have hjc : cu m i + (c'.val + 1) ∉ c := fun hc => by
    obtain ⟨i', e⟩ := (hcut _ hj0 hjN).1 hc
    change _ = cu m i' at e
    rcases lt_trichotomy i' i with h | h | h
    · have := cu_add_le_cu_of_lt (m := m) h
      omega
    · subst h
      omega
    · have := cu_add_le_cu_of_lt (m := m) h
      omega
  obtain ⟨M, hM0⟩ := hav _ hj0 hjN hjc
  set h0 : GK K (m i) := g1.1 * x with hh0
  set G : GK K (∑ i, m i) := adelicBlockDiagonal₂ (Function.update y i h0) * g with hG
  set F : (Blk (m i) (c'.val + 1) → AdeleRingProduct K) → ℂ := fun t => f (adelicBlockDiagonal₂ (Pi.mulSingle i (adelicUnipotent t) : AdelicLevi K m) * G) with hF
  have hP : Per F := per_of hf hM i _ G
  have e1 : (push (em i (c'.val + 1)) (em_inj i _) M).av F = 0 := by
    rw [pushforward_mean]
    have : (fun x : Blk (∑ i, m i) (cu m i + (c'.val + 1)) → AdeleRingProduct K => F fun p => x (em i (c'.val + 1) p)) =
        fun x => f (adelicUnipotent x * G) := funext fun x => (apply_uniA_mul_eq_apply_levG_mul_of_NI hm hN i _ ha.le x G).symm
    rw [this]
    exact congrFun hM0 G
  have e2 : M2.av F = 0 := ((hA K _).2 M2 _ F hP).trans e1
  rw [hM2] at e2
  have e3 : ∀ u : ((adelicUnipotentRadical K (Fin (m i)) (wt c')).subgroupOf (G1 K (Fin (m i)))),
      res1 (rt x (vr (slc (rt g f)) i y)) (u * g1) =
        (dlt (Function.update y i h0))⁻¹ * F (radicalCoordinates₂ u.1.1) := fun u => by
    show vr (slc (rt g f)) i y (u.1.1 * g1.1 * x) = _
    have : u.1.1 = adelicUnipotent (j := c'.val + 1) (radicalCoordinates₂ u.1.1) := (adelicUnipotent_eq_of_mem_radical c' (Subgroup.mem_subgroupOf.1 u.2)).symm
    rw [mul_assoc]
    conv_lhs => rw [this]
    exact slice_eq g i y c' _ h0
  simp only [e3]
  rw [integral_const_mul, e2, mul_zero]
end BlockUnipotent₂
theorem ctC : CtC := fun hA K _ _ r m hm c f hf hC hcut hav =>
  have hN := BlockUnipotent₂.unipotentInvariant_of_cuts hm hC hcut
  have hM := BlockUnipotent₂.isLeviRationalInvariant_of_cuts hC hcut
  ⟨hN, hM, fun g i y => BlockUnipotent₂.cs_of hA hm hf hcut hav hN hM g i y⟩
end AutomorphicRepComparison.V
end
end
