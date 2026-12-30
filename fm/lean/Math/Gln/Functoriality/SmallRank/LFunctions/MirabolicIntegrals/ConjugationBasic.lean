import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.AsC
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele eR eC eV)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb upperLeftEmbedMatrix emb_val upperLeftEmbedMatrix_apply xk)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n m : ℕ} (E : Emb K L)

theorem A_ap (x : AdeleRingProduct K) : E.A x = (E.R x.1, E.F x.2) := rfl
theorem R_cont : Continuous E.R := (AddMonoidHomClass.isometry_of_norm E.R E.R_norm).continuous
theorem A_cont : Continuous E.A := ((R_cont E).comp continuous_fst).prodMk (E.F_cont.comp continuous_snd)
theorem A_rat (a : K) : E.A (φK K a) = φK L (algebraMap K L a) := E.rat a
theorem jG_iota_eq_map (g : G K n) : jG (E.ι g) = GeneralLinearGroup.map E.A (jG g) := LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self _
theorem vG_iota_eq_map (g : G K n) : adelicMatrixHom₂ (E.ι g) = (adelicMatrixHom₂ g).map E.A := by
  have := congrArg Units.val (jG_iota_eq_map E g); exact this
theorem ι_cont : Continuous (E.ι : G K n → _) := by
  rw [LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.isEmbedding.continuous_iff]
  show Continuous fun g => jG (E.ι g)
  simp only [jG_iota_eq_map]
  exact (SymplecticTransfer.glMap_cont (A_cont E)).comp LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous
theorem ι_rat (γ : GL (Fin n) K) : E.ι (rationalToAdelicGL₄ K _ γ) = rationalToAdelicGL₄ L _ (GeneralLinearGroup.map (algebraMap K L) γ) :=
  LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by
    rw [jG_iota_eq_map, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]
    exact Units.ext (Matrix.ext fun a b => A_rat E _))
theorem map_emb {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (h : n ≤ m) (g : GL (Fin n) A) :
    GeneralLinearGroup.map f (emb h g) = emb h (GeneralLinearGroup.map f g) := Units.ext (Matrix.ext fun a b => by
  show f ((emb h g).val a b) = (emb h (GeneralLinearGroup.map f g)).val a b
  rw [emb_val, emb_val, upperLeftEmbedMatrix_apply, upperLeftEmbedMatrix_apply]
  split_ifs
  · rfl
  · simp only [one_apply]; split_ifs <;> simp)
theorem adelicMatrix_blockEmbedding (h : n ≤ m) (g : G K n) : jG (em h g) = emb h (jG g) := LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self _
theorem ι_em (h : n ≤ m) (g : G K n) : E.ι (em h g) = em h (E.ι g) := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by
  rw [jG_iota_eq_map, adelicMatrix_blockEmbedding, adelicMatrix_blockEmbedding, jG_iota_eq_map, map_emb])
theorem adelicMatrix_unipotentColumn_eq (x : AdelicRowVector K (Fin n)) : jG (uu x) = xk (Nat.lt_succ_self n) x := RankinSelbergTheory.C2.jH_yk_eq_xk _ x
theorem baseChange_unipotentColumn (x : AdelicRowVector K (Fin n)) : E.ι (uu x) = uu fun i => E.A (x i) := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by
  rw [jG_iota_eq_map, adelicMatrix_unipotentColumn_eq, adelicMatrix_unipotentColumn_eq, RankinSelbergTheory.C2.map_xk])
def MapRowVector {ι : Type} (x : AdelicRowVector K ι) : AdelicRowVector L ι := fun i => E.A (x i)
theorem act_ι (x : AdelicRowVector K (Fin n)) (g : G K n) : act (MapRowVector E x) (E.ι g) = MapRowVector E (act x g) := funext fun j => by
  show (MapRowVector E x ᵥ* adelicMatrixHom₂ (E.ι g)) j = E.A ((x ᵥ* adelicMatrixHom₂ g) j)
  rw [vG_iota_eq_map, RingHom.map_vecMul]; rfl
theorem rationalVector_algebraMap {ι : Type} (ξ : ι → K) : rv (fun i => algebraMap K L (ξ i)) = MapRowVector E (rv ξ) :=
  funext fun i => (A_rat E _).symm
theorem lastBasis_eq_algebraMap : SymplecticTransfer.eA n L = fun i => algebraMap K L (SymplecticTransfer.eA n K i) := funext fun i => by
  simp only [SymplecticTransfer.eA]; split_ifs <;> simp
theorem lr_ι (g : G K n) : lr (E.ι g) = fun i => E.A (lr g i) := by
  show act (rv (SymplecticTransfer.eA n L)) (E.ι g) = MapRowVector E (act (rv (SymplecticTransfer.eA n K)) g)
  rw [lastBasis_eq_algebraMap (K := K), rationalVector_algebraMap E, act_ι]
theorem lcm_le {v : Pl K} (w : placesOver₃ L v) (b : Fv K v) : ‖lcm w b‖ ≤ 1 ↔ ‖b‖ ≤ 1 := by
  obtain ⟨e, e0, he⟩ := (exists_completion_hom_of_mem_plOv w.2).choose_spec.val (mem_placesOver_iff₃.1 w.2)
  rw [WeilDeligneTheory.F.nle, WeilDeligneTheory.F.nle]
  show Valued.v ((exists_completion_hom_of_mem_plOv w.2).choose b) ≤ 1 ↔ _
  rw [he]; exact pow_le_one_iff e0
theorem exists_mem_plOv (v : Pl K) : ∃ w : Pl L, w ∈ placesOver₃ L v := by
  have hm : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  obtain ⟨Q, hQ⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) v.asIdeal
  have h0 : Q ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver v.ne_bot hQ
  exact ⟨⟨Q, hQ.1, h0⟩, mem_placesOver_iff₃.2 hQ.2.1.symm⟩
theorem F_mem (x : FiniteAdeles₄ K) : E.F x ∈ IntegralFiniteAdeles₃ L ↔ x ∈ IntegralFiniteAdeles₃ K := by
  rw [mem_integralFiniteAdeles, mem_integralFiniteAdeles]
  constructor
  · intro h v
    obtain ⟨w, hw⟩ := exists_mem_plOv (L := L) v
    have := h w
    have e := E.F_ev v ⟨w, hw⟩ x
    rw [show ev w (E.F x) = _ from e] at this
    exact (lcm_le ⟨w, hw⟩ _).1 this
  · intro h w
    have hw := BaseChangeAndInduction.QuadraticCharacterInduction.mem_under (K := K) w
    rw [show ev w (E.F x) = _ from E.F_ev _ ⟨w, hw⟩ x]
    exact (lcm_le ⟨w, hw⟩ _).2 (h _)
theorem lev_A {ι : Type} [Fintype ι] (N : ℕ) (x : AdelicRowVector K ι) : Lev N (MapRowVector E x) ↔ Lev N x := by
  refine forall_congr' fun i => ?_
  show (N : FiniteAdeles₄ L) * E.F (x i).2 ∈ IntegralFiniteAdeles₃ L ↔ _
  rw [show (N : FiniteAdeles₄ L) = E.F (N : FiniteAdeles₄ K) from (map_natCast E.F N).symm, ← map_mul, F_mem]
theorem inf_A {ι : Type} [Fintype ι] (x : AdelicRowVector K ι) : ‖inf (MapRowVector E x)‖ = ‖inf x‖ := by
  rw [Pi.norm_def, Pi.norm_def]
  congr 2
  funext i
  exact Subtype.ext (E.R_norm _)
theorem wt_A (N : ℕ) (k : ℝ) (x : AdelicRowVector K (Fin n)) : wt N k (fun i => E.A (x i)) = wt N k x := by
  show wt N k (MapRowVector E x) = _
  simp only [wt, lev_A, inf_A]
end RankinSelbergTheory.AsC
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.AsC
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele eR eC eV)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb upperLeftEmbedMatrix emb_val upperLeftEmbedMatrix_apply xk)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n m : ℕ} (E : Emb K L)

def tI : (AdeleRingProduct L)ˣ →* IdeleGroup₃ L :=
  ((MonoidHom.pi fun w => Units.map (eR w).toMonoidHom).prod (MonoidHom.pi fun w => Units.map (eC w).toMonoidHom)).prod
    (Units.map (RingHom.snd _ _).toMonoidHom)
def iA : IdeleGroup₃ K →* IdeleGroup₃ L := tI.comp ((Units.map E.A.toMonoidHom).comp (ideleToAdele (K := K)).toHomUnits)
theorem vI_iA_eq (x : IdeleGroup₃ K) : ideleToAdele (iA E x) = E.A (ideleToAdele x) := rfl
theorem continuous_ideleBaseChange : Continuous (iA E) := by
  have u : Continuous fun x : IdeleGroup₃ K => (Units.map E.A.toMonoidHom) ((ideleToAdele (K := K)).toHomUnits x) :=
    Units.continuous_iff.2 ⟨(A_cont E).comp LocalHarmonicAnalysis.FlathNumberField.continuous_vI,
      show Continuous fun x : IdeleGroup₃ K => E.A (ideleToAdele x⁻¹) from (A_cont E).comp (LocalHarmonicAnalysis.FlathNumberField.continuous_vI.comp continuous_inv)⟩
  exact ((continuous_pi fun w => (Continuous.units_map _ (LocalHarmonicAnalysis.FlathNumberField.continuous_realComponent w)).comp u).prodMk
    (continuous_pi fun w => (Continuous.units_map _ (LocalHarmonicAnalysis.FlathNumberField.continuous_complexComponent w)).comp u)).prodMk
    ((Continuous.units_map _ continuous_snd).comp u)
theorem ideleBaseChange_rational (a : Kˣ) : iA E (principalIdele₂ K a) = principalIdele₂ L (Units.map (algebraMap K L).toMonoidHom a) :=
  LocalHarmonicAnalysis.FlathNumberField.injective_vI (by rw [vI_iA_eq, LocalHarmonicAnalysis.FlathNumberField.vI_ratI_eq, LocalHarmonicAnalysis.FlathNumberField.vI_ratI_eq]; exact A_rat E _)
theorem val_archimedeanScalarIdele (t : ℝ) : ideleToAdele (aI t : IdeleGroup₃ K) = (Real.exp t • (1 : ArchimedeanCompletionProduct K), 1) :=
  Prod.ext (Prod.ext (funext fun w => by simp [ideleToAdele, aI]) (funext fun w => by simp [ideleToAdele, aI])) rfl
theorem iA_aI (t : ℝ) : iA E (aI t) = aI t := LocalHarmonicAnalysis.FlathNumberField.injective_vI (by
  rw [vI_iA_eq, val_archimedeanScalarIdele, val_archimedeanScalarIdele, A_ap]
  simp [E.R_smul])
include E in
theorem ideleNorm_scalar_div_sq (t : ℝ) : abI (aI t : IdeleGroup₃ L) / abI (aI t : IdeleGroup₃ K) ^ 2 = 1 := by
  rw [ideleNorm_archimedeanScalar, ideleNorm_archimedeanScalar, E.dk, ← Real.exp_nat_mul, div_eq_one_iff_eq (Real.exp_pos _).ne']
  congr 1; push_cast; ring
def qa (x : IdeleGroup₃ K) : ℝ := abI (iA E x) / abI x ^ 2
theorem qa_pos_idele (x : IdeleGroup₃ K) : 0 < qa E x := div_pos (ideleNorm_pos₂ _) (pow_pos (ideleNorm_pos₂ _) 2)
theorem qa_map_mul (x y : IdeleGroup₃ K) : qa E (x * y) = qa E x * qa E y := by
  simp only [qa, map_mul, ideleNorm_mul₃]; rw [mul_pow, mul_div_mul_comm]
theorem qa_map_one : qa E (1 : IdeleGroup₃ K) = 1 := by simp [qa, ideleNorm_one₂]
theorem qa_map_pow (x : IdeleGroup₃ K) (k : ℕ) : qa E (x ^ k) = qa E x ^ k := by
  induction k with
  | zero => simp [qa_map_one]
  | succ k ih => rw [pow_succ, qa_map_mul, ih, pow_succ]
theorem qa_map_inv (x : IdeleGroup₃ K) : qa E x⁻¹ = (qa E x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← qa_map_mul, inv_mul_cancel, qa_map_one])
theorem continuous_qa : Continuous (qa E) := by
  unfold qa
  exact (continuous_ideleNorm₃.comp (continuous_ideleBaseChange E)).div (continuous_ideleNorm₃.pow 2) fun x => (pow_pos (ideleNorm_pos₂ _) 2).ne'
theorem qa_ratI (a : Kˣ) : qa E (principalIdele₂ K a) = 1 := by simp [qa, ideleBaseChange_rational, ideleNorm_principal_eq_one]
theorem qa_aI (t : ℝ) : qa E (aI t) = 1 := by rw [qa, iA_aI, ideleNorm_scalar_div_sq E]
theorem exists_qa_le : ∃ B, ∀ x : IdeleGroup₃ K, qa E x ≤ B := by
  obtain ⟨C, hC, hC1, h⟩ := idele1_cpt (K := K)
  obtain ⟨B, hB⟩ := hC.bddAbove_image (continuous_qa E).continuousOn
  refine ⟨B, fun x => ?_⟩
  have d : (dK K : ℝ) ≠ 0 := by exact_mod_cast (dK_pos (K := K)).ne'
  set t := Real.log (abI x) / dK K with ht
  have e : abI (aI (-t) * x : IdeleGroup₃ K) = 1 := by
    rw [ideleNorm_mul₃, ideleNorm_archimedeanScalar, mul_neg, ht, mul_div_cancel₀ _ d, Real.exp_neg, Real.exp_log (ideleNorm_pos₂ _),
      inv_mul_cancel₀ (ideleNorm_pos₂ _).ne']
  obtain ⟨q, hq⟩ := h _ e
  have := hB ⟨_, hq, rfl⟩
  rwa [qa_map_mul, qa_map_mul, qa_ratI, qa_aI, one_mul, one_mul] at this
theorem qa_eq_one (x : IdeleGroup₃ K) : qa E x = 1 := by
  obtain ⟨B, hB⟩ := exists_qa_le E
  have key : ∀ y : IdeleGroup₃ K, qa E y ≤ 1 := fun y => by
    by_contra c
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B (not_le.1 c)
    exact absurd (hB (y ^ k)) (by rw [qa_map_pow]; exact not_le.2 hk)
  refine le_antisymm (key x) ?_
  have := key x⁻¹
  rw [qa_map_inv] at this
  exact (inv_le_one₀ (qa_pos_idele E x)).1 this
theorem ideleNorm_ideleBaseChange (x : IdeleGroup₃ K) : abI (iA E x) = abI x ^ 2 := by
  have := qa_eq_one E x
  rwa [qa, div_eq_one_iff_eq (pow_pos (ideleNorm_pos₂ _) 2).ne'] at this
theorem iA_mem_I1 {t : IdeleGroup₃ K} (h : t ∈ I1 K) : iA E t ∈ I1 L := by
  show abI _ = 1
  rw [ideleNorm_ideleBaseChange, show abI t = 1 from h, one_pow]
theorem det_baseChange₄ (g : G K n) : adelicDet (E.ι g) = iA E (adelicDet g) := LocalHarmonicAnalysis.FlathNumberField.injective_vI (by
  rw [vI_iA_eq, ← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, ← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, jG_iota_eq_map]
  exact (RingHom.map_det E.A _).symm)
theorem ad_ι (g : G K n) : ad (E.ι g) = ad g ^ 2 := by
  show abI _ = abI _ ^ 2
  rw [det_baseChange₄, ideleNorm_ideleBaseChange]
theorem ι_sc (z : IdeleGroup₃ K) : E.ι (scA z : G K n) = scA (iA E z) := vG_injective (by
  rw [vG_iota_eq_map, vG_scA_eq_diagonal, vG_scA_eq_diagonal]
  exact Matrix.ext fun a b => by
    by_cases h : a = b
    · subst h; simp [vI_iA_eq]
    · simp [h])
theorem tG_iota (g : G K n) : AutomorphicRepresentationsGL.tG (E.ι g) = AutomorphicRepresentationsGL.tG g := by
  show Real.log (ad _) / _ = Real.log (ad _) / _
  rw [ad_ι, Real.log_pow, E.dk]
  push_cast
  rw [show (Fintype.card (Fin n) : ℝ) * (2 * (dK K : ℝ)) = 2 * (Fintype.card (Fin n) * dK K) by ring,
    mul_div_mul_left _ _ two_ne_zero]
theorem pj_iota_fst (g : G K n) : (pj (E.ι g)).1 = E.ι (pj g).1 := by
  show scA (aI (-AutomorphicRepresentationsGL.tG (E.ι g))) * E.ι g = E.ι (scA (aI (-AutomorphicRepresentationsGL.tG g)) * g)
  rw [map_mul, ι_sc, iA_aI, tG_iota]
theorem baseChange_inverseTranspose (g : G K n) : E.ι (iT g) = iT (E.ι g) := vG_injective (by
  rw [vG_iota_eq_map, vG_iT_eq_transpose, vG_iT_eq_transpose, ← map_inv, vG_iota_eq_map]; rfl)
theorem mv_ι (hn : 0 < n) (g : G K n) : mv (E.ι g) ≤ mv g := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_mv fun ξ a t b c => ?_
  have e : act (rv fun i => algebraMap K L (ξ i)) (scA (iA E t) * E.ι g) = MapRowVector E (act (rv ξ) (scA t * g)) := by
    rw [rationalVector_algebraMap E, ← ι_sc, ← map_mul, act_ι]
  have := mv_le (g := E.ι g) (ξ := fun i => algebraMap K L (ξ i))
    (fun h => a (funext fun i => (algebraMap K L).injective (by simpa using congrFun h i))) (iA_mem_I1 E b)
    (by rw [e]; exact (lev_A E 1 _).2 c)
  rwa [e, inf_A] at this
theorem dd_iota_le (hn : 0 < n) (g : G K n) : dd (E.ι g) ≤ dd g := by
  show mv _ ≤ mv _
  rw [pj_iota_fst]; exact mv_ι E hn _
theorem dd'_ι (hn : 0 < n) (g : G K n) : dd' (E.ι g) ≤ dd' g := by
  show dd _ ≤ dd _
  rw [← baseChange_inverseTranspose]; exact dd_iota_le E hn _
end RankinSelbergTheory.AsC
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.AsC
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele eR eC eV)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb upperLeftEmbedMatrix emb_val upperLeftEmbedMatrix_apply xk)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n m : ℕ} (E : Emb K L)

section alg
variable {A B : Type} [CommRing A] [CommRing B]
theorem one_map (f : A →+* B) {ι : Type} [DecidableEq ι] (a b : ι) : f ((1 : Matrix ι ι A) a b) = (1 : Matrix ι ι B) a b := by
  simp only [one_apply]; split_ifs <;> simp
theorem uni_map (f : A →+* B) {u : GL (Fin n) A} (h : SymplecticTransfer.UniT u) : SymplecticTransfer.UniT (GeneralLinearGroup.map f u) := fun a b hab => by
  show f (u.val a b) = _
  rw [h a b hab, one_map]
theorem superdiagSum_map (f : A →+* B) (u : Matrix (Fin n) (Fin n) A) : SymplecticTransfer.supA (u.map f) = f (SymplecticTransfer.supA u) := by
  simp only [SymplecticTransfer.supA, map_sum, Matrix.map_apply, apply_ite f, map_zero]
theorem ent (h : L →+* B) (a : Lˣ) (X : GL (Fin n) B) (i j : Fin n) :
    (GeneralLinearGroup.map h (diagonalPowerMatrix₂ a n) * X * (GeneralLinearGroup.map h (diagonalPowerMatrix₂ a n))⁻¹).val i j =
      h ((a ^ (n - 1 - i.val) : Lˣ) : L) * X.val i j * h (((a ^ (n - 1 - j.val))⁻¹ : Lˣ) : L) := by
  have e1 : (GeneralLinearGroup.map h (diagonalPowerMatrix₂ a n)).val = Matrix.diagonal fun i : Fin n => h ((a ^ (n - 1 - i.val) : Lˣ) : L) := by
    show (Matrix.diagonal fun i : Fin n => ((a ^ (n - 1 - i.val) : Lˣ) : L)).map h = _
    ext x y
    by_cases e : x = y
    · subst e; simp
    · simp [e]
  have e2 : ((GeneralLinearGroup.map h (diagonalPowerMatrix₂ a n))⁻¹).val = Matrix.diagonal fun i : Fin n => h (((a ^ (n - 1 - i.val))⁻¹ : Lˣ) : L) := by
    show (Matrix.diagonal fun i : Fin n => (((a ^ (n - 1 - i.val))⁻¹ : Lˣ) : L)).map h = _
    ext x y
    by_cases e : x = y
    · subst e; simp
    · simp [e]
  rw [Units.val_mul, Units.val_mul, e1, e2, Matrix.mul_diagonal, Matrix.diagonal_mul]
theorem uni_conj (h : L →+* B) (a : Lˣ) {X : GL (Fin n) B} (hX : SymplecticTransfer.UniT X) :
    SymplecticTransfer.UniT (GeneralLinearGroup.map h (diagonalPowerMatrix₂ a n) * X * (GeneralLinearGroup.map h (diagonalPowerMatrix₂ a n))⁻¹) := fun i j hij => by
  rw [ent, hX i j hij]
  by_cases e : i = j
  · subst e
    rw [one_apply_eq, mul_one, ← map_mul, Units.mul_inv, map_one]
  · simp [one_apply, e]
theorem sup_conj (h : L →+* B) (a : Lˣ) (X : GL (Fin n) B) :
    SymplecticTransfer.supA (GeneralLinearGroup.map h (diagonalPowerMatrix₂ a n) * X * (GeneralLinearGroup.map h (diagonalPowerMatrix₂ a n))⁻¹).val = h a * SymplecticTransfer.supA X.val := by
  simp only [SymplecticTransfer.supA, Finset.mul_sum, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with c
  · rw [ent]
    have hj := Fin.covBy_iff.1 c
    rw [Nat.covBy_iff_add_one_eq] at hj
    have e : n - 1 - i.val = (n - 1 - j.val) + 1 := by have := j.2; omega
    have e2 : h ((a ^ (n - 1 - i.val) : Lˣ) : L) * h (((a ^ (n - 1 - j.val))⁻¹ : Lˣ) : L) = h a := by
      rw [← map_mul, ← Units.val_mul, e, pow_succ', mul_comm a, mul_inv_cancel_comm]
    rw [mul_right_comm, e2]
  · rfl
end alg
theorem jG_D_eq_map_dD : jG (E.D n) = GeneralLinearGroup.map (φK L) (diagonalPowerMatrix₂ E.δ n) := LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map _
theorem jG_kappa_eq_conj (g : G K n) : jG (E.κ g) = GeneralLinearGroup.map (φK L) (diagonalPowerMatrix₂ E.δ n) * GeneralLinearGroup.map E.A (jG g) *
    (GeneralLinearGroup.map (φK L) (diagonalPowerMatrix₂ E.δ n))⁻¹ := by
  show jG (E.D n * E.ι g * (E.D n)⁻¹) = _
  rw [map_mul, map_mul, map_inv, jG_D_eq_map_dD, jG_iota_eq_map]
theorem κ_uni {u : G K n} (h : SymplecticTransfer.UniT (jG u)) : SymplecticTransfer.UniT (jG (E.κ u)) := by
  rw [jG_kappa_eq_conj]; exact uni_conj _ _ (uni_map _ h)
theorem κ_sup (u : G K n) : SymplecticTransfer.supA (jG (E.κ u)).val = φK L E.δ * E.A (SymplecticTransfer.supA (jG u).val) := by
  rw [jG_kappa_eq_conj, sup_conj]; congr 1; exact superdiagSum_map _ _
theorem κ_chi (u : G K n) : χK L (SymplecticTransfer.supA (jG (E.κ u)).val) = 1 := by
  rw [κ_sup]; exact E.trA _
theorem unitriangular_adelicMatrix_of_inN {u : ArchimedeanGL₃ K n} (h : IsArchimedeanUnitriangular u) : SymplecticTransfer.UniT (jG ((u, 1) : G K n)) := fun a b hab => by
  refine LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => ?_) (fun w => ?_) ?_
  · rw [one_map (eR w)]; exact h.1 w a b hab
  · rw [one_map (eC w)]; exact h.2 w a b hab
  · exact (one_map (RingHom.snd (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) a b).symm
theorem κI_nn {u : ArchimedeanGL₃ K n} (h : IsArchimedeanUnitriangular u) : IsArchimedeanUnitriangular (E.κI u) ∧ cb true (E.κI u) = 1 := by
  have hY := κ_uni E (unitriangular_adelicMatrix_of_inN h)
  refine ⟨⟨fun w a b hab => ?_, fun w a b hab => ?_⟩, ?_⟩
  · show eR w ((jG (E.κ ((u, 1) : G K n))).val a b) = _
    rw [hY a b hab, one_map]
  · show eC w ((jG (E.κ ((u, 1) : G K n))).val a b) = _
    rw [hY a b hab, one_map]
  · have s1 : ∀ w, SymplecticTransfer.supA ((E.κI u).1 w).val = (SymplecticTransfer.supA (jG (E.κ ((u, 1) : G K n))).val).1.1 w := fun w =>
      superdiagSum_map (eR w) (jG (E.κ ((u, 1) : G K n))).val
    have s2 : ∀ w, SymplecticTransfer.supA ((E.κI u).2 w).val = (SymplecticTransfer.supA (jG (E.κ ((u, 1) : G K n))).val).1.2 w := fun w =>
      superdiagSum_map (eC w) (jG (E.κ ((u, 1) : G K n))).val
    rw [cb, if_pos rfl, LocalHarmonicAnalysis.StrongMultiplicityOne₂.genericUnipotentCharacter]
    simp only [s1, s2]
    have e : trI (SymplecticTransfer.supA (jG (E.κ ((u, 1) : G K n))).val).1 = 0 := by
      rw [κ_sup]; exact E.trR _
    rw [trI] at e
    rw [e]; simp
theorem ι_fst (g : G K n) : (E.ι g).1 = (E.ι ((g.1, 1) : G K n)).1 :=
  Prod.ext (funext fun w => Units.ext (Matrix.ext fun a b => rfl)) (funext fun w => Units.ext (Matrix.ext fun a b => rfl))
theorem κ_fst (g : G K n) : (E.κ g).1 = E.κI g.1 :=
  congrArg (fun x => (E.D n).1 * x * ((E.D n)⁻¹).1) (ι_fst E g)
theorem localComponent_baseChange {v : Pl K} (w : placesOver₃ L v) (g : G K n) :
    cp w.1 (E.ι g).2 = GeneralLinearGroup.map (lcm w) (cp v g.2) :=
  Units.ext (Matrix.ext fun a b => E.F_ev v w _)
theorem localComponent_twistedEmbedding {v : Pl K} (w : placesOver₃ L v) (g : G K n) : cp w.1 (E.κ g).2 = E.κv w (cp v g.2) := by
  show cp w.1 (E.D n * E.ι g * (E.D n)⁻¹).2 = cp w.1 (E.D n).2 * GeneralLinearGroup.map (lcm w) (cp v g.2) * (cp w.1 (E.D n).2)⁻¹
  rw [Prod.snd_mul, Prod.snd_mul, Prod.snd_inv, map_mul, map_mul, map_inv, localComponent_baseChange]
theorem localComponent_diagonalTwist (w : Pl L) : cp w (E.D n).2 = GeneralLinearGroup.map (algebraMap L (Fv L w)) (diagonalPowerMatrix₂ E.δ n) :=
  Units.ext (Matrix.ext fun a b => ev_alg ..)
theorem κv_eq {v : Pl K} (w : placesOver₃ L v) (u : GLv (Fin n) v) : E.κv w u =
    GeneralLinearGroup.map (algebraMap L (Fv L w.1)) (diagonalPowerMatrix₂ E.δ n) * GeneralLinearGroup.map (lcm w) u *
      (GeneralLinearGroup.map (algebraMap L (Fv L w.1)) (diagonalPowerMatrix₂ E.δ n))⁻¹ := by
  rw [Emb.κv, localComponent_diagonalTwist]
theorem κv_uni {v : Pl K} (w : placesOver₃ L v) {u : GLv (Fin n) v} (h : SymplecticTransfer.UniT u) : SymplecticTransfer.UniT (E.κv w u) := by
  rw [κv_eq]; exact uni_conj _ _ (uni_map _ h)
theorem κv_sup {v : Pl K} (w : placesOver₃ L v) (u : GLv (Fin n) v) :
    SymplecticTransfer.supA (E.κv w u).val = algebraMap L (Fv L w.1) E.δ * lcm w (SymplecticTransfer.supA u.val) := by
  rw [κv_eq, sup_conj]; congr 1; exact superdiagSum_map _ _
theorem cmp : Cmp := by
  intro K L _ _ _ _ _ E n
  refine ⟨ι_cont E, ι_rat E, fun m h g => ι_em E h g, baseChange_unipotentColumn E, fun g => ⟨ad_ι E g, lr_ι E g, fun hn => ⟨dd_iota_le E hn g, dd'_ι E hn g⟩⟩,
    wt_A E, fun g => ⟨κ_fst E g, fun v w => localComponent_twistedEmbedding E w g⟩, fun u hu => ⟨κ_uni E hu, κ_chi E u⟩, fun u hu => κI_nn E hu,
    fun v u hu => ⟨fun w => κv_uni E w hu, ?_⟩⟩
  simp only [κv_sup]
  exact E.prodAdditiveCharacterTrivial v _
end RankinSelbergTheory.AsC
theorem CMBaseChange.cmp : CMBaseChange.Cmp := RankinSelbergTheory.AsC.cmp
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.AsC
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele eR eC eV)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb upperLeftEmbedMatrix emb_val upperLeftEmbedMatrix_apply xk)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n m : ℕ} (E : Emb K L)

open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (AdelicColumnRadical ColumnRadicalFundamentalDomain νV qV sA rG jH mem_adelicColumnRadical psK mem_ΓL jH_rG_eq_map χK_cont χK_nrm χK_rat)
variable {A : Type} [CommRing A]
theorem dgV (h : L →+* A) (t : Fin n → Lˣ) :
    (GeneralLinearGroup.map h (SymplecticTransfer.dg t)).val = Matrix.diagonal fun i => h (t i) := by
  show (Matrix.diagonal fun i => (t i).val).map h = _
  ext x y
  by_cases e : x = y
  · subst e; simp
  · simp [e]
theorem diagonalGL_inv₄ (t : Fin n → Lˣ) : SymplecticTransfer.dg t⁻¹ = (SymplecticTransfer.dg t)⁻¹ := rfl
theorem diagonal_conj_entry (h : L →+* A) (t : Fin n → Lˣ) (X : GL (Fin n) A) (i j : Fin n) :
    (GeneralLinearGroup.map h (SymplecticTransfer.dg t) * X * (GeneralLinearGroup.map h (SymplecticTransfer.dg t))⁻¹).val i j =
      h (t i) * X.val i j * h ((t j)⁻¹ : Lˣ) := by
  rw [← map_inv, ← diagonalGL_inv₄, Units.val_mul, Units.val_mul, dgV, dgV, Matrix.mul_diagonal, Matrix.diagonal_mul]; rfl
theorem adelicMatrix_diagonal_conj (t : Fin n → Lˣ) (u : GG L n) : jH ((rG (SymplecticTransfer.dg t) : GG L n) * u * (rG (SymplecticTransfer.dg t))⁻¹) =
    GeneralLinearGroup.map (φK L) (SymplecticTransfer.dg t) * jH u * (GeneralLinearGroup.map (φK L) (SymplecticTransfer.dg t))⁻¹ := by
  rw [map_mul, map_mul, map_inv, jH_rG_eq_map]
theorem diagonal_conj_mem_unipotent (t : Fin n → Lˣ) {k : ℕ} {u : GG L n} (hu : u ∈ AdelicColumnRadical n L k) :
    (rG (SymplecticTransfer.dg t) : GG L n) * u * (rG (SymplecticTransfer.dg t))⁻¹ ∈ AdelicColumnRadical n L k := by
  rw [mem_adelicColumnRadical] at hu ⊢
  intro i j hij
  rw [adelicMatrix_diagonal_conj]
  show (GeneralLinearGroup.map (φK L) (SymplecticTransfer.dg t) * jH u * (GeneralLinearGroup.map (φK L) (SymplecticTransfer.dg t))⁻¹).val i j = _
  rw [diagonal_conj_entry, show (jH u).val i j = _ from hu i j hij]
  by_cases e : j = i
  · subst e
    rw [if_pos rfl, mul_one, ← map_mul, Units.mul_inv, map_one]
  · simp [e]
theorem hU (t : Fin n → Lˣ) (k : ℕ) (u : GG L n) :
    u ∈ AdelicColumnRadical n L k ↔ (rG (SymplecticTransfer.dg t) : GG L n) * u * (rG (SymplecticTransfer.dg t))⁻¹ ∈ AdelicColumnRadical n L k := by
  refine ⟨diagonal_conj_mem_unipotent t, fun h => ?_⟩
  have := diagonal_conj_mem_unipotent t⁻¹ h
  rw [diagonalGL_inv₄, map_inv] at this
  simpa [mul_assoc] using this
theorem sA_d {a : Lˣ} {k : ℕ} {t : Fin n → Lˣ} (ht : ∀ i j : Fin n, i ⋖ j → k ≤ j.val → t i = a * t j)
    {u : GG L n} (hu : u ∈ AdelicColumnRadical n L k) :
    sA ((rG (SymplecticTransfer.dg t) : GG L n) * u * (rG (SymplecticTransfer.dg t))⁻¹) = φK L a * sA u := by
  simp only [sA, SymplecticTransfer.supA, Finset.mul_sum, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with c
  · rw [adelicMatrix_diagonal_conj, diagonal_conj_entry]
    by_cases e : k ≤ j.val
    · have e2 : φK L (t j).val * φK L ((t j)⁻¹ : Lˣ).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
      have e3 : ∀ p q r s : AdeleRingProduct L, q * s = 1 → p * q * r * s = p * r := fun p q r s h => by
        linear_combination (p * r) * h
      rw [ht i j c e, Units.val_mul, map_mul]
      exact e3 _ _ _ _ e2
    · have := (mem_adelicColumnRadical.1 hu) i j (.inr (not_le.1 e))
      have z : (jH u).val i j = 0 := by
        rw [show (jH u).val i j = _ from this, if_neg c.lt.ne']
      rw [z]; simp
  · rfl
theorem χa_ap (a : Lˣ) (x : AdeleRingProduct L) : χa a x = χK L (φK L a * x) := rfl
theorem W_d {Φ : G L n → ℂ} (hΦ : RankinSelbergTheory.C2.IsMirabolicAutomorphic Φ) {a : Lˣ} {k : ℕ} {t : Fin n → Lˣ}
    (ht : ∀ i j : Fin n, i ⋖ j → k ≤ j.val → t i = a * t j)
    (hd : ∀ g, Φ (rationalToAdelicGL₄ L _ (SymplecticTransfer.dg t) * g) = Φ g) (g : G L n) :
    PartialWhittakerCoefficient (χa a) k Φ g = PartialWhittakerCoefficient (χK L) k Φ (rationalToAdelicGL₄ L _ (SymplecticTransfer.dg t) * g) := by
  have key := (qV (F := L) (n := n) k).integral_conj (qV k) (g := (rG (SymplecticTransfer.dg t) : GG L n)) (hU t k)
    (fun u _ => SymplecticTransfer.conj_mem_iff (mem_ΓL.2 ⟨_, rfl⟩) u)
    (f := fun u => Φ (u.1 * (rationalToAdelicGL₄ L _ (SymplecticTransfer.dg t) * g)) * conj (χK L (sA u))) (RankinSelbergTheory.C2.whittakerIntegrand_rational_invariant psK hΦ _)
  rw [PartialWhittakerCoefficient, PartialWhittakerCoefficient, ← key]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have e : (((rG (SymplecticTransfer.dg t) : GG L n) * u.1 * (rG (SymplecticTransfer.dg t))⁻¹ : GG L n)).1 * (rationalToAdelicGL₄ L _ (SymplecticTransfer.dg t) * g) =
      rationalToAdelicGL₄ L _ (SymplecticTransfer.dg t) * (u.1.1 * g) := by
    show rationalToAdelicGL₄ L _ (SymplecticTransfer.dg t) * u.1.1 * (rationalToAdelicGL₄ L _ (SymplecticTransfer.dg t))⁻¹ * (rationalToAdelicGL₄ L _ (SymplecticTransfer.dg t) * g) = _
    group
  show Φ (u.1.1 * g) * conj (χK L (φK L a * sA u.1)) = _
  show _ = Φ ((((rG (SymplecticTransfer.dg t) : GG L n) * u.1 * (rG (SymplecticTransfer.dg t))⁻¹ : GG L n)).1 * (rationalToAdelicGL₄ L _ (SymplecticTransfer.dg t) * g)) *
    conj (χK L (sA ((rG (SymplecticTransfer.dg t) : GG L n) * u.1 * (rG (SymplecticTransfer.dg t))⁻¹)))
  rw [e, hd, sA_d ht u.2]
theorem ps_a (a : Lˣ) : IsNondegenerateAdeleCharacter (χa a) := by
  refine ⟨χK_cont.comp (continuous_const_mul _), fun x => χK_nrm _, fun q => ?_, fun x h => psK.nd x fun y => ?_⟩
  · rw [χa_ap, ← map_mul]; exact χK_rat _
  · have := h (φK L ((a⁻¹ : Lˣ) : L) * y)
    rw [χa_ap, ← mul_assoc, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul] at this
    exact this
theorem dD_mem_rowGrp (a : Lˣ) : diagonalPowerMatrix₂ a n ∈ CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp n (n - 1) L := by
  intro i j hi hj
  have e : i.val + 1 = n := by have := i.2; omega
  show (Matrix.diagonal fun i : Fin n => ((a ^ (n - 1 - i.val) : Lˣ) : L)) i j = _
  by_cases c : j = i
  · subst c
    rw [Matrix.diagonal_apply_eq, if_pos rfl, show n - 1 - j.val = 0 by omega]; simp
  · rw [Matrix.diagonal_apply_ne _ (Ne.symm c), if_neg c]
theorem cl2 (a : Lˣ) (n : ℕ) (Φ : G L n → ℂ) (h1 : Continuous Φ) (h2 : IsMirabolicRationalInvariant Φ) (g : G L n) :
    PartialWhittakerCoefficient (χa a) 1 Φ g = PartialWhittakerCoefficient (χK L) 1 Φ (rationalToAdelicGL₄ L _ (diagonalPowerMatrix₂ a n) * g) := by
  refine W_d (RankinSelbergTheory.C2.mirabolicAutomorphic_of_continuous_of_invariant h1 h2) (t := fun i => a ^ (n - 1 - i.val)) (fun i j c _ => ?_)
    (fun g => h2 _ ⟨diagonalPowerMatrix₂ a n, dD_mem_rowGrp a, rfl⟩ g) g
  have hj := Fin.covBy_iff.1 c
  rw [Nat.covBy_iff_add_one_eq] at hj
  have := j.2
  show a ^ (n - 1 - i.val) = a * a ^ (n - 1 - j.val)
  rw [← pow_succ']; congr 1; omega
def tM (c : Lˣ) (m n : ℕ) (i : Fin m) : Lˣ := c ^ (m - 1 - max i.val (n - 1))
theorem rational_diagonal_comm_blockEmbedding (c : Lˣ) (l : n ≤ m) (h : G L n) :
    rationalToAdelicGL₄ L _ (SymplecticTransfer.dg (tM c m n)) * em l h = em l h * rationalToAdelicGL₄ L _ (SymplecticTransfer.dg (tM c m n)) := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by
  rw [map_mul, map_mul, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, adelicMatrix_blockEmbedding]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, dgV, emb_val]
  refine Matrix.ext fun a b => ?_
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, upperLeftEmbedMatrix_apply]
  by_cases e : a.val < n ∧ b.val < n
  · have t : tM c m n a = tM c m n b := by
      simp only [tM]
      rw [show max a.val (n - 1) = max b.val (n - 1) by omega]
    rw [dif_pos e, t, mul_comm]
  · rw [dif_neg e]
    by_cases f : a = b
    · subst f; rw [mul_comm]
    · simp [f])
theorem partialWhittakerCoefficient_rightTranslate (χ : AddChar (AdeleRingProduct L) ℂ) (k : ℕ) (x g : G L n) (φ : G L n → ℂ) : PartialWhittakerCoefficient χ k (SymplecticTransfer.rt x φ) g = PartialWhittakerCoefficient χ k φ (g * x) := by
  simp only [PartialWhittakerCoefficient, SymplecticTransfer.rt, mul_assoc]
theorem cl3 (c : Lˣ) (n m : ℕ) (l : n < m) (φ : G L m → ℂ) (hn : 0 < n) (hφ : RankinSelbergTheory.IsSmoothBoundedCuspidal φ) : ∃ M : ℕ, 0 < M ∧ ∀ N : ℕ, ∃ C, 0 ≤ C ∧ ∀ h,
    ‖PartialWhittakerCoefficient (χa c) n φ (em l.le h)‖ ≤ C * small2 h ^ N * wt M N (lr h) := by
  obtain ⟨M, M0, -, H⟩ := RankinSelbergTheory.C2.partialWhittakerCoefficient_weight_majorant (RankinSelbergTheory.C2.fourierCoefficientMajorant_of_decay RankinSelbergTheory.A2.decay) l true hn (RankinSelbergTheory.L2.smoothCuspidal_rightTranslate hφ (rationalToAdelicGL₄ L _ (SymplecticTransfer.dg (tM c m n))))
  refine ⟨M, M0, fun N => ?_⟩
  obtain ⟨C, C0, H⟩ := H N
  refine ⟨C, C0, fun h => ?_⟩
  have e : PartialWhittakerCoefficient (χa c) n φ (em l.le h) = PartialWhittakerCoefficient (χb L true) n (SymplecticTransfer.rt (rationalToAdelicGL₄ L _ (SymplecticTransfer.dg (tM c m n))) φ) (em l.le h) := by
    rw [W_d (RankinSelbergTheory.C2.pa_of_au hφ.toCu.toAu) (t := tM c m n) (fun i j d e => ?_) (fun g => hφ.inv _ g), rational_diagonal_comm_blockEmbedding, partialWhittakerCoefficient_rightTranslate]
    · rfl
    · have hj := Fin.covBy_iff.1 d
      rw [Nat.covBy_iff_add_one_eq] at hj
      have := j.2
      simp only [tM]
      rw [← pow_succ']; congr 1; omega
  rw [e]; exact H h
theorem conjAll : Conj := fun L _ _ a => ⟨ps_a a, fun n A h1 h2 g => cl2 a n A h1 h2 g, fun n m l φ hn hφ => cl3 a n m l φ hn hφ⟩
end RankinSelbergTheory.AsC
theorem CMBaseChange.conj : CMBaseChange.Conj := RankinSelbergTheory.AsC.conjAll
end
end
