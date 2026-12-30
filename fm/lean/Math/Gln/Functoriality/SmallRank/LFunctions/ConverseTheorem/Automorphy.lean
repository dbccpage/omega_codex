import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.MirabolicWeakApproximation
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.AdditiveCharacter
section
open NumberField Filter MeasureTheory Complex Matrix Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.MirabolicAutomorphy
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂ cp_jF_snd localComponent_finiteEmbedding_of_ne₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct φK)
open RankinSelbergTheory (em iT ad χb)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
section
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
def eS (S : Finset (AdelicSymplecticBasics.Pl K)) : FiniteAdeles₄ K := ∑ v ∈ S, upd v 0 1
theorem eval_placeIdempotent (S : Finset (AdelicSymplecticBasics.Pl K)) (w) : ev w (eS S) = if w ∈ S then 1 else 0 := by
  rw [eS]; exact UnitaryConverseTheorem.ev_sum S (fun _ => 1) w
theorem placeIdempotent_mul_self (S : Finset (AdelicSymplecticBasics.Pl K)) : eS S * eS S = eS S := ext_ev fun w => by
  rw [map_mul, eval_placeIdempotent]; split_ifs <;> simp
def pM (S : Finset (AdelicSymplecticBasics.Pl K)) (m : ℕ) : Matrix (Fin m) (Fin m) (FiniteAdeles₄ K) →* Matrix (Fin m) (Fin m) (FiniteAdeles₄ K) where
  toFun M := (1 - eS S) • 1 + eS S • M
  map_one' := by rw [sub_smul, one_smul]; abel
  map_mul' M N := by
    have h := placeIdempotent_mul_self S
    have h1 : (1 - eS S) * (1 - eS S) = 1 - eS S := by linear_combination h
    have h2 : (1 - eS S) * eS S = 0 := by linear_combination -h
    have h3 : eS S * (1 - eS S) = 0 := by linear_combination -h
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    simp only [smul_add, smul_smul, h, h1, h2, h3, zero_smul, add_zero, zero_add]
def pG (S : Finset (AdelicSymplecticBasics.Pl K)) (m : ℕ) : GL (Fin m) (FiniteAdeles₄ K) →* GL (Fin m) (FiniteAdeles₄ K) := Units.map (pM S m)
theorem continuous_projectionToS (S : Finset (AdelicSymplecticBasics.Pl K)) : Continuous (pG S m) := Continuous.units_map _ (by
  refine continuous_matrix fun i j => ?_
  show Continuous fun M : Matrix (Fin m) (Fin m) (FiniteAdeles₄ K) => (((1 - eS S) • (1 : Matrix _ _ (FiniteAdeles₄ K))) i j + eS S * M i j)
  exact continuous_const.add (continuous_const.mul (continuous_id.matrix_elem i j)))
theorem pG_apply₂ (S : Finset (AdelicSymplecticBasics.Pl K)) (g : GL (Fin m) (FiniteAdeles₄ K)) (i j) :
    (pG S m g).val i j = (1 - eS S) * (1 : Matrix _ _ (FiniteAdeles₄ K)) i j + eS S * g.val i j := rfl
theorem cp_pG_of_mem {S : Finset (AdelicSymplecticBasics.Pl K)} {v} (hv : v ∈ S) (g : GL (Fin m) (FiniteAdeles₄ K)) : cp v (pG S m g) = cp v g :=
  Units.ext (Matrix.ext fun i j => by
    show ev v ((pG S m g).val i j) = ev v (g.val i j)
    rw [pG_apply₂, map_add, map_mul, map_mul, map_sub, map_one, eval_placeIdempotent, if_pos hv]; simp)
theorem cp_pG_of_not_mem {S : Finset (AdelicSymplecticBasics.Pl K)} {v} (hv : v ∉ S) (g : GL (Fin m) (FiniteAdeles₄ K)) : cp v (pG S m g) = 1 :=
  Units.ext (Matrix.ext fun i j => by
    show ev v ((pG S m g).val i j) = (1 : Matrix _ _ _) i j
    rw [pG_apply₂, map_add, map_mul, map_mul, map_sub, map_one, eval_placeIdempotent, if_neg hv]
    simp [Matrix.one_apply, apply_ite (ev v)])
theorem ex_X (x : ∀ u : AdelicSymplecticBasics.Pl K, GLv (Fin m) u) (T : Finset (AdelicSymplecticBasics.Pl K)) :
    ∃ X : GLFiniteAdeles K m, (∀ u ∈ T, cp u X = x u) ∧ ∀ v ∉ T, cp v X = 1 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun v _ => map_one _⟩
  | insert a T ha ih =>
    obtain ⟨X, h1, h2⟩ := ih
    refine ⟨X * (finitePlaceEmbeddingGL a (x a)).2, fun u hu => ?_, fun v hv => ?_⟩
    · rcases Finset.mem_insert.1 hu with rfl | hu'
      · rw [map_mul, h2 _ ha, one_mul, cp_jF_snd]
      · rw [map_mul, h1 u hu', localComponent_finiteEmbedding_of_ne₂ (by rintro rfl; exact ha hu'), mul_one]
    · have h3 : v ≠ a := fun e => hv (e ▸ Finset.mem_insert_self _ _)
      rw [map_mul, h2 v fun e => hv (Finset.mem_insert_of_mem e), localComponent_finiteEmbedding_of_ne₂ h3, one_mul]
theorem span_wh' {v : AdelicSymplecticBasics.Pl K} {ρ : Rp (GLv (Fin m) v)} {ψ : AddChar (Fv K v) Circle}
    {W} (hW : W ∈ Submodule.span ℂ (Wh ρ ψ)) (u : GLv (Fin m) v) (hu : SymplecticTransfer.UniT u) (h) :
    W (u * h) = (ψ (SymplecticTransfer.supA u.val) : ℂ) * W h := by
  induction hW using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Λ, hΛ, y, rfl⟩ := hx
    simp only [map_mul, Module.End.mul_apply]
    exact hΛ u hu _
  | zero => simp
  | add x y _ _ a b => simp only [Pi.add_apply, a, b, mul_add]
  | smul c x _ a => simp only [Pi.smul_apply, a, smul_eq_mul]; ring
theorem additiveCharacter_single_place (v : AdelicSymplecticBasics.Pl K) (x : Fv K v) :
    LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK K ((0, upd v 0 x) : LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K) = (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v x : ℂ) := by
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap, LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdelicChar_update]
  simp [LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI]
end
variable {k : Fld} [NumberField k] {n : ℕ} {D : Dat k n} {L : D.L} {W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ}
def gA (S : Finset (AdelicSymplecticBasics.Pl k)) (X : GLFiniteAdeles k (n + 1)) (a : G k (n + 1)) : G k (n + 1) := (a.1, pG S _ a.2 * X)
theorem continuous_gA (S : Finset (AdelicSymplecticBasics.Pl k)) (X : GLFiniteAdeles k (n + 1)) : Continuous (gA S X) :=
  continuous_fst.prodMk (((continuous_projectionToS S).comp continuous_snd).mul continuous_const)
def wA (L : D.L) (W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ) (x : ∀ u : AdelicSymplecticBasics.Pl k, GLv (Fin n) u) (a : G k (n + 1)) : ℂ :=
  W a.1 * ∏ u ∈ D.S, (L u).w true (cp u a.2 * emb n.le_succ (x u))
def IsEmbeddedAtRamifiedPlaces (S : Finset (AdelicSymplecticBasics.Pl k)) (x : ∀ u : AdelicSymplecticBasics.Pl k, GLv (Fin n) u) (X : GLFiniteAdeles k (n + 1)) : Prop :=
  (∀ u ∈ S, cp u X = emb n.le_succ (x u)) ∧ ∀ v ∉ S, cp v X = 1
theorem wg {x} {X} (hX : IsEmbeddedAtRamifiedPlaces D.S x X) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (b a : G k (n + 1)) :
    GlobalWhittakerProduct₂ L true W ξ (b * gA D.S X a) = wA L W x (b * a) * ξ b.2 := by
  have e1 : ξ (b.2 * (pG D.S _ a.2 * X)) = ξ b.2 := by
    have := congrFun (rt_congr_off_finset hξ (h := pG D.S _ a.2 * X) (h' := 1) fun v hv => by
      rw [map_mul, cp_pG_of_not_mem hv, hX.2 v hv, one_mul, map_one]) b.2
    simpa [SymplecticTransfer.rightTranslate_apply₂] using this
  have e2 : ∀ u ∈ D.S, (L u).w true (cp u (b * gA D.S X a).2) = (L u).w true (cp u (b * a).2 * emb n.le_succ (x u)) :=
    fun u hu => by
      congr 1
      simp only [gA, Prod.snd_mul, map_mul, cp_pG_of_mem hu, hX.1 u hu, mul_assoc]
  unfold GlobalWhittakerProduct₂ wA
  rw [Finset.prod_congr rfl e2]
  simp only [gA, Prod.fst_mul, Prod.snd_mul, e1]
  ring
theorem wg1 {x} {X} (hX : IsEmbeddedAtRamifiedPlaces D.S x X) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (a : G k (n + 1)) :
    GlobalWhittakerProduct₂ L true W ξ (gA D.S X a) = wA L W x a * ξ 1 := by
  simpa using wg (L := L) (W := W) hX hξ 1 a
theorem whittakerData_of_embedded (H : Ctx L W) {x} {X} (hX : IsEmbeddedAtRamifiedPlaces D.S x X) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (h1 : ξ 1 ≠ 0) :
    SemilocalWhittakerData (LocalWhittakerSpaces D.φ) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK k) (wA L W x) := by
  refine ⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK, fun v W' hW' u hu a => ?_, ?_, fun h hh a => ?_, fun u hu hU a => ?_⟩
  · rw [additiveCharacter_single_place, span_wh' hW' u hu a]
    have := UnitaryLift.PsiM.std_eq (ptV k v.1)
    congr 3
  · have e : wA L W x = fun a => GlobalWhittakerProduct₂ L true W ξ (gA D.S X a) / ξ 1 := funext fun a => by
      rw [wg1 hX hξ, mul_div_cancel_right₀ _ h1]
    rw [e]
    exact ((H.gt ξ hξ).cont.comp (continuous_gA _ _)).div_const _
  · unfold wA
    rw [show (a * ((1, h) : G k (n + 1))).1 = a.1 from mul_one a.1]
    refine congrArg _ (Finset.prod_congr rfl fun u hu => ?_)
    rw [Prod.snd_mul, map_mul, LocalHarmonicAnalysis.NumberFieldFlath.mem_trivialAtSubgroup_iff₂.1 hh u hu, mul_one]
  · have c := (H.gt ξ hξ).wh u hU (gA D.S X a)
    rw [wg hX hξ, wg1 hX hξ] at c
    have e : ξ u.2 = ξ 1 := by
      have := congrFun (rt_congr_off_finset hξ (h := u.2) (h' := 1) fun v hv => by
        rw [map_one]; exact LocalHarmonicAnalysis.NumberFieldFlath.mem_supportedAtSubgroup.1 hu v hv) 1
      simpa [SymplecticTransfer.rightTranslate_apply₂] using this
    rw [e, ← mul_assoc] at c
    exact mul_right_cancel₀ h1 c
end UnitaryConverseTheorem.Cp.MirabolicAutomorphy
end
end
section
open NumberField Filter MeasureTheory Complex Matrix Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.MirabolicAutomorphy
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct φK)
open RankinSelbergTheory (em iT ad χb)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb emb_val upperLeftEmbedMatrix_apply xk uniT_xk emb_uni mirabolic_decomposition₂ eA_vecMul_emb)
open RankinSelbergTheory.RootExchange₂ (em_rat)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
theorem locallyUniformAbsConv_of_comp {ι ι' X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : ι ≃ ι') {f : ι → Y → ℂ} {f' : ι' → X → ℂ}
    {g : X → Y} (hg : Continuous g) (h : ∀ i x, f' (e i) x = f i (g x)) (hl : LocallyUniformAbsConv f) : LocallyUniformAbsConv f' := by
  obtain ⟨s, hs⟩ := hl
  refine ⟨s ∘ g, fun u hu x => ?_⟩
  obtain ⟨t, ht, hev⟩ := hs u hu (g x)
  refine ⟨g ⁻¹' t, hg.continuousAt.preimage_mem_nhds ht, ?_⟩
  have tt : Tendsto (fun t' : Finset ι' => t'.map e.symm.toEmbedding) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (b.map e.toEmbedding)).mono fun t' h' i hi => by
      have := h' (Finset.mem_map_of_mem e.toEmbedding hi)
      exact Finset.mem_map.2 ⟨e i, this, by simp⟩
  filter_upwards [tt.eventually hev] with t' h' y hy
  have := h' (g y) hy
  rw [Finset.sum_map] at this
  have e2 : ∀ i ∈ t', ‖f (e.symm.toEmbedding i) (g y)‖ = ‖f' i y‖ := fun i _ => by
    rw [← h]; simp
  rw [Finset.sum_congr rfl e2] at this
  exact this
section reps
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem uni_of_emb {h : GL (Fin n) K} (H : SymplecticTransfer.UniT (emb n.le_succ h)) : SymplecticTransfer.UniT h := fun i j l => by
  have := H i.castSucc j.castSucc (by simpa using l)
  rw [emb_val, upperLeftEmbedMatrix_apply, dif_pos ⟨i.2, j.2⟩] at this
  simpa [Matrix.one_apply] using this
def MirabolicCosetRepresentatives (R : Set (GL (Fin (n + 1)) K)) (y : Fin (n + 1) → K) : Set (GL (Fin (n + 1)) K) :=
  {a | (y = SymplecticTransfer.eA (n + 1) K ∧ ∃ q : RationalUnipotentQuotient K n, a = emb n.le_succ q.out) ∨ (y ≠ SymplecticTransfer.eA (n + 1) K ∧ a ∈ R ∧ SymplecticTransfer.eA (n + 1) K ᵥ* a.val = y)}
theorem out_rel (g : GL (Fin n) K) : g * (Quotient.out (Quotient.mk'' g : RationalUnipotentQuotient K n))⁻¹ ∈ CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp n 0 K := by
  have h : QuotientGroup.rightRel (CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp n 0 K) (Quotient.out (Quotient.mk'' g : RationalUnipotentQuotient K n)) g := by
    apply Quotient.exact'
    rw [Quotient.out_eq']
  rwa [QuotientGroup.rightRel_apply] at h
theorem isReps_mirabolicCosetRepresentatives {R : Set (GL (Fin (n + 1)) K)}
    (hR : ∀ γ, ∃! r, r ∈ R ∧ ∃ x ∈ CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp (n + 1) 0 K, γ = x * r) : IsReps (MirabolicCosetRepresentatives R) := by
  intro y
  refine ⟨?_, fun a ha => ?_⟩
  · rintro a (⟨rfl, q, rfl⟩ | ⟨-, -, h⟩)
    · exact eA_vecMul_emb _
    · exact h
  by_cases hy : y = SymplecticTransfer.eA (n + 1) K
  · subst hy
    obtain ⟨g, u, rfl⟩ := mirabolic_decomposition₂ ha
    set q : RationalUnipotentQuotient K n := Quotient.mk'' g
    have hq := uni_row (out_rel g)
    refine ⟨emb n.le_succ q.out, ⟨Or.inl ⟨rfl, q, rfl⟩, xk (Nat.lt_succ_self n) u * emb n.le_succ (g * q.out⁻¹), (uniT_xk _ _).mul (emb_uni _ hq), ?_⟩, ?_⟩
    · rw [mul_assoc, ← map_mul]; simp
    · rintro a' ⟨⟨-, q', rfl⟩ | ⟨h, -⟩, ν, hν, e⟩
      · have hu : SymplecticTransfer.UniT (g * q'.out⁻¹) := uni_of_emb (by
          have : emb n.le_succ (g * q'.out⁻¹) = (xk (Nat.lt_succ_self n) u)⁻¹ * ν := by
            rw [map_mul, map_inv, eq_inv_mul_iff_mul_eq, ← mul_assoc, e, mul_inv_cancel_right]
          rw [this]
          exact (uniT_xk _ _).inv.mul hν)
        have : q' = q := by
          rw [← Quotient.out_eq' q']
          refine Quotient.sound' ?_
          rw [QuotientGroup.rightRel_apply]
          exact row_uni hu
        rw [this]
      · exact absurd rfl h
  · obtain ⟨r, ⟨hr, x, hx, e⟩, hu⟩ := hR a
    refine ⟨r, ⟨Or.inr ⟨hy, hr, ?_⟩, x, uni_row hx, e⟩, ?_⟩
    · rw [← ha, e, Units.val_mul, ← vecMul_vecMul, isMirabolic_of_unitriangular (uni_row hx)]
    · rintro r' ⟨⟨h, -⟩ | ⟨-, hr', -⟩, ν, hν, e'⟩
      · exact absurd h hy
      · exact hu r' ⟨hr', ν, row_uni hν, e'⟩
def eqQ (R : Set (GL (Fin (n + 1)) K)) : RationalUnipotentQuotient K n ≃ MirabolicCosetRepresentatives R (SymplecticTransfer.eA (n + 1) K) :=
  Equiv.ofBijective (fun q => ⟨emb n.le_succ q.out, Or.inl ⟨rfl, q, rfl⟩⟩) ⟨fun q q' e => by
    have e1 : emb n.le_succ q.out = emb n.le_succ q'.out := congrArg Subtype.val e
    have e2 : q.out = q'.out := Units.ext (Matrix.ext fun i j => by
      have := congrArg (fun A : GL (Fin (n + 1)) K => A.val i.castSucc j.castSucc) e1
      simpa only [emb_val, upperLeftEmbedMatrix_apply, Fin.val_castSucc, dif_pos (And.intro i.2 j.2)] using this)
    rw [← Quotient.out_eq' q, ← Quotient.out_eq' q', e2], by
    rintro ⟨a, ⟨-, q, rfl⟩ | ⟨h, -⟩⟩
    · exact ⟨q, rfl⟩
    · exact absurd rfl h⟩
end reps
end UnitaryConverseTheorem.Cp.MirabolicAutomorphy
end
end
section
open NumberField Filter MeasureTheory Complex Matrix Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.MirabolicAutomorphy
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct φK)
open RankinSelbergTheory (em iT ad χb)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb)
open RankinSelbergTheory.RootExchange₂ (em_rat)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
variable {k : Fld} [NumberField k] {n : ℕ} {D : Dat k n} {L : D.L} {W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ}
def kk (n : ℕ) (x : ℝ) : ℂ := ((x ^ (-(1 + ((n + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ)
theorem term_eq (w : G k (n + 1) → ℂ) (ξ : GLFiniteAdeles k (n + 1) → ℂ) (a) (γ : GL (Fin (n + 1)) k) :
    term D.S w (kk n) ξ a 1 γ = w (rationalToAdelicGL₄ k _ γ * a) * ξ (rationalToAdelicGL₄ k _ γ).2 := by
  have p := detNormOutside_pos (S := D.S) γ
  unfold term kk
  rw [one_mul, mul_assoc (w _), ← Complex.ofReal_mul, ← Real.rpow_add p]
  simp
theorem nz0 (H : Ctx L W) (hn : 1 ≤ n) (h1 : W 1 ≠ 0)
    (hc : ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), LocallyUniformAbsConv fun (q : RationalUnipotentQuotient k n) g => GlobalWhittakerProduct₂ L true W ξ (em n.le_succ (rationalToAdelicGL₄ k _ q.out) * g))
    (h0 : ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), ∀ g, InRamifiedLevel L g → ser (GlobalWhittakerProduct₂ L true W ξ) g = 0) : False := by
  choose x hx hx' using fun u => (L u).sup1
  obtain ⟨X, hX1, hX2⟩ := ex_X (fun u => emb n.le_succ (x u)) D.S
  have hX : IsEmbeddedAtRamifiedPlaces D.S x X := ⟨hX1, hX2⟩
  obtain ⟨ξ0, hξ0, h10⟩ := UnitaryConverseTheorem.exists_one H.lf
  obtain ⟨R, hR⟩ := SymplecticTransfer.exists_reps_left (CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp (n + 1) 0 k)
  have hτ : ∀ {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (q : RationalUnipotentQuotient k n) a,
      term D.S (wA L W x) (kk n) ξ a 1 (eqQ R q) = GlobalWhittakerProduct₂ L true W ξ (em n.le_succ (rationalToAdelicGL₄ k _ q.out) * gA D.S X a) := fun hξ q a => by
    rw [term_eq, wg hX hξ, em_rat]
    rfl
  have := UnitaryConverseTheorem.whittakerCoefficientFormula_holds k D.S (n + 1) (LocalWhittakerSpaces D.φ) (by omega) H.lf (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK k) (wA L W x) (MirabolicCosetRepresentatives R) (Pif (LocalWhittakerSpaces D.φ) : Set _) (kk n)
    (whittakerData_of_embedded H hX hξ0 h10) (isReps_mirabolicCosetRepresentatives hR) (Submodule.span_eq _) (by simp [kk])
    (fun ξ hξ => ⟨locallyUniformAbsConv_of_comp (eqQ R) (continuous_gA _ _) (hτ hξ) (hc ξ hξ), fun a => by
      rw [← (eqQ R).tsum_eq]
      simp only [hτ hξ]
      exact U_zero H hξ (h0 ξ hξ) _⟩)
  unfold wA at this
  refine mul_ne_zero h1 (Finset.prod_ne_zero_iff.2 fun u hu => ?_) this
  simpa using hx u
theorem summable_of_locallyUniformAbsConv {ι X : Type} [TopologicalSpace X] {f : ι → X → ℂ} (h : LocallyUniformAbsConv f) (x) : Summable fun i => f i x := by
  obtain ⟨s, hs⟩ := h
  have : HasSum (fun i => ‖f i x‖) (s x) := by
    rw [HasSum, SummationFilter.unconditional_filter]
    refine Uniform.tendsto_nhds_right.2 fun V hV => ?_
    obtain ⟨t, ht, hev⟩ := hs V hV x
    exact hev.mono fun m hm => hm x (mem_of_mem_nhds ht)
  exact Summable.of_norm this.summable
theorem globalWhittakerProduct_add_apply₂ (ξ η : GLFiniteAdeles k (n + 1) → ℂ) (b g) : GlobalWhittakerProduct₂ L b W (ξ + η) g = GlobalWhittakerProduct₂ L b W ξ g + GlobalWhittakerProduct₂ L b W η g := by
  simp only [GlobalWhittakerProduct₂, Pi.add_apply]; ring
theorem globalWhittakerProduct_smul_apply₂ (c : ℂ) (ξ : GLFiniteAdeles k (n + 1) → ℂ) (b g) : GlobalWhittakerProduct₂ L b W (c • ξ) g = c * GlobalWhittakerProduct₂ L b W ξ g := by
  simp only [GlobalWhittakerProduct₂, Pi.smul_apply, smul_eq_mul]; ring
theorem _root_.UnitaryConverseTheorem.Cp.tAut : AutomorphyOfSeriesAgreement := by
  intro hL hG hC hV hIn k _ n D L
  obtain ⟨hLF, hloc⟩ := hL hIn k n D
  obtain ⟨W, hW, hW1⟩ := D.fam.ne
  obtain ⟨C, hCuv⟩ := hV hIn k n D L
  have H : Ctx L W := ⟨hW, fun v hv => (hloc v hv).2.2.2.1, hLF, fun ξ hξ => (hG hIn k n D L W hW ξ hξ true).1,
    fun ξ hξ => (hG hIn k n D L W hW ξ hξ false).2, ⟨C, fun ξ hξ g hg => hCuv W hW ξ hξ g hg⟩⟩
  have hn : 1 ≤ n := by have := D.hn; omega
  have cv := fun ξ (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) => hC k n hn true _ (H.gt ξ hξ)
  have hadd : ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), ∀ η ∈ Pif (LocalWhittakerSpaces D.φ), ∀ g, ser (GlobalWhittakerProduct₂ L true W (ξ + η)) g =
      ser (GlobalWhittakerProduct₂ L true W ξ) g + ser (GlobalWhittakerProduct₂ L true W η) g := fun ξ hξ η hη g => by
    unfold ser
    simp only [globalWhittakerProduct_add_apply₂]
    exact (summable_of_locallyUniformAbsConv (cv ξ hξ).1 g).tsum_add (summable_of_locallyUniformAbsConv (cv η hη).1 g)
  have hsmul : ∀ (c : ℂ) ξ g, ser (GlobalWhittakerProduct₂ L true W (c • ξ)) g = c * ser (GlobalWhittakerProduct₂ L true W ξ) g := fun c ξ g => by
    unfold ser
    simp only [globalWhittakerProduct_smul_apply₂]
    exact tsum_mul_left
  let L' : Pif (LocalWhittakerSpaces D.φ) →ₗ[ℂ] (G k (n + 1) → ℂ) :=
    { toFun := fun ξ => Phi L W ξ.1
      map_add' := fun ξ η => funext fun g => hadd ξ.1 ξ.2 η.1 η.2 _
      map_smul' := fun c ξ => funext fun g => hsmul c ξ.1 _ }
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_extend L'
  have hΨξ : ∀ ξ (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)), Ψ ξ = Phi L W ξ := fun ξ hξ => congrArg (fun f => f ⟨ξ, hξ⟩) hΨ
  refine ⟨Ψ, fun ξ hξ => ?_, ?_⟩
  · rw [hΨξ ξ hξ]
    refine ⟨phi_cont H hξ (cv ξ hξ).2.1, moderateGrowth_automorphicExtension₂ H hξ (cv ξ hξ).2.2, fun γ a => phi_rat H hξ γ (exists_rational_inv_mul_inRamifiedLevel L a), fun h hh => ?_⟩
    rw [hΨξ _ (rInv_Pif_of_locFam H.lf h ξ hξ)]
    funext g
    rw [automorphicExtension_rightTranslate₂ H hξ hh (exists_rational_inv_mul_inRamifiedLevel L g), SymplecticTransfer.rightTranslate_apply₂]
  · by_contra hcon
    push Not at hcon
    refine nz0 H hn hW1 (fun ξ hξ => (cv ξ hξ).1) fun ξ hξ g hg => ?_
    rw [← automorphicExtension_eq_whittakerSeries₂ H hξ g hg, ← hΨξ ξ hξ, hcon ξ hξ]
    rfl
end UnitaryConverseTheorem.Cp.MirabolicAutomorphy
end
end
