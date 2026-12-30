import Gln.ArtinConjecture.GaloisFields.Statements.Slices.LocalSlicePieces
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Main
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.X.Fr
open NumberField IsDedekindDomain Matrix ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal
open ArtinGalois.PW (conjOf places Chosen)
open scoped Classical nonZeroDivisors

namespace NonvanishingSliceCount
section
variable {K : Type} [Field K] [NumberField K]

theorem q_pos (w : RamanujanSelberg.Pl K) : 0 < RamanujanSelberg.q w := Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot))

def nm (m : RamanujanSelberg.Pl K →₀ ℤ) : ℝ := m.prod fun w e => RamanujanSelberg.q w ^ e

theorem nm_add (a b : RamanujanSelberg.Pl K →₀ ℤ) : nm (a + b) = nm a * nm b := Finsupp.prod_add_index' (by simp) fun w => zpow_add₀ (q_pos w).ne'

variable (K)
theorem exists_div {L : ℕ} (h : 0 < L) : ∃ e : RamanujanSelberg.Pl K →₀ ℤ, 0 ≤ e ∧ (∀ w : RamanujanSelberg.Pl K, ‖(L : w.adicCompletion K)‖ = RamanujanSelberg.q w ^ (-e w)) ∧
    nm e = L ^ Module.finrank ℚ K := by
  have ne : (L : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have hI : Ideal.span {(L : 𝓞 K)} ≠ 0 := mt Ideal.span_singleton_eq_bot.1 ne
  obtain ⟨e, he⟩ : ∃ e : RamanujanSelberg.Pl K →₀ ℤ, ∀ w, e w = (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {(L : 𝓞 K)})).factors :=
    ⟨.ofSupportFinite _ (Associates.finite_factors hI), fun _ => rfl⟩
  have k (w : RamanujanSelberg.Pl K) : RamanujanSelberg.q w ^ e w = Ideal.absNorm (w.maxPowDividing (.span {(L : 𝓞 K)})) := by
    simp [he, RamanujanSelberg.q, HeightOneSpectrum.maxPowDividing]
  refine ⟨e, fun w => by simp [he], fun w => ?_, ?_⟩
  · rw [_root_.zpow_neg, k]
    exact eq_inv_of_mul_eq_one_left (by simpa only [map_natCast] using HeightOneSpectrum.embedding_mul_absNorm (K := K) (v := w) ne)
  simp only [nm, Finsupp.prod, k]
  rw [← Nat.cast_prod, ← map_prod, ← finprod_eq_prod_of_mulSupport_subset, Ideal.finprod_heightOneSpectrum_factorization hI,
    Ideal.absNorm_span_natCast, RingOfIntegers.rank, Nat.cast_pow]
  exact fun w n => Finsupp.mem_support_iff.2 fun z => n (by simpa [z] using (k w).symm)

theorem count : ∃ C : ℝ, 0 < C ∧ ∀ x ≥ (1 : ℝ), {m : RamanujanSelberg.Pl K →₀ ℤ | 0 ≤ m ∧ nm m ≤ x}.Finite ∧ {m : RamanujanSelberg.Pl K →₀ ℤ | 0 ≤ m ∧ nm m ≤ x}.ncard ≤ C * x := by
  obtain ⟨C, one, hC⟩ := ((NumberField.Ideal.tendsto_norm_le_div_atTop K).comp tendsto_natCast_atTop_atTop).bddAbove_range.exists_ge 1
  refine ⟨C, by linarith, fun x hx => ?_⟩
  let I (m : RamanujanSelberg.Pl K →₀ ℤ) : Ideal (𝓞 K) := ∏ w ∈ m.support, w.asIdeal ^ (m w).toNat
  have nat {m : RamanujanSelberg.Pl K →₀ ℤ} (h : 0 ≤ m) (w) : ((m w).toNat : ℤ) = m w := Int.toNat_of_nonneg (h w)
  have cnt {m} (h : 0 ≤ m) (w : RamanujanSelberg.Pl K) : m w = FractionalIdeal.count K w (FractionalIdeal.coeIdealHom (𝓞 K)⁰ K (I m)) := by
    rw [← FractionalIdeal.count_finsuppProd K w m]
    simp only [I, map_prod, map_pow, ← zpow_natCast, nat h]; rfl
  have inj : {m | 0 ≤ m ∧ nm m ≤ x}.InjOn I := fun a h b k e => Finsupp.ext fun w => by rw [cnt h.1, cnt k.1, e]
  have map : {m | 0 ≤ m ∧ nm m ≤ x}.MapsTo I {J | Ideal.absNorm J ≤ ⌊x⌋₊} := fun m h => Nat.le_floor (by
    simp only [I, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow, ← zpow_natCast, nat h.1]; exact h.2)
  have fin := Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) ⌊x⌋₊
  have := (div_le_iff₀ (Nat.cast_pos.2 (Nat.floor_pos.2 hx))).1 (hC _ ⟨⌊x⌋₊, rfl⟩)
  simp only [Nat.cast_le] at this
  exact ⟨.of_injOn map inj fin, (Nat.cast_le.2 (Set.ncard_le_ncard_of_injOn I map inj fin)).trans
    (le_trans this (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by linarith)))⟩
end

section
variable {R : Type} [CommRing R] {N r : ℕ}

theorem isUnit_upperLeftBlock (h : r ≤ N) (a : GL (Fin r) R) :
    IsUnit (of fun i j : Fin N => if h : i.val < r ∧ j.val < r then a.val ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← isUnit_submatrix_equiv finSumFinEquiv finSumFinEquiv]
  convert (isUnit_fromBlocks_zero₂₁ (B := 0) (D := (1 : Matrix (Fin m) _ R))).2 ⟨a.isUnit, isUnit_one⟩
  ext (i | i) (j | j) <;> simp [one_apply, Fin.ext_iff] <;> omega

theorem row_mul {A : Matrix (Fin N) (Fin N) R} {i l} (h : ∀ j, A i j = if l = j then 1 else 0) (B : Matrix (Fin N) (Fin N) R) (j) : (A * B) i j = B l j := by
  simp [Matrix.mul_apply, h]

def blockSwap₂ (h : 2 * r ≤ N) (i : Fin N) : Fin N := ⟨if i.1 < r then i + (N - r) else if N - r ≤ i.1 then i - (N - r) else i, by split_ifs <;> omega⟩

theorem blockSwap_blockSwap (h : 2 * r ≤ N) (i) : blockSwap₂ h (blockSwap₂ h i) = i := by ext; simp only [blockSwap₂]; split_ifs <;> omega

theorem s0_apply {K : Type} [Field K] (f : K →+* R) (h : 2 * r ≤ N) (i j) : (blockSwapMatrix N r).map f i j = if blockSwap₂ h i = j then 1 else 0 := by
  simp only [blockSwapMatrix, blockSwap₂, Matrix.map_apply, of_apply, Fin.ext_iff]
  split_ifs <;> first | omega | simp

theorem norm_det {F : Type} [NormedField F] [IsUltrametricDist F] (A : Matrix (Fin r) (Fin r) F) (h : ∀ i j, ‖A i j‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  rw [det_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => by
    simpa using Finset.prod_le_one₀ (s := .univ) (fun _ _ => norm_nonneg _) fun i _ => h (σ i) i
end

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {g : GlobalChoices k} {N r L : ℕ} {a : RamanujanSelberg.G k r} {s : RamanujanSelberg.G k N} {Φ Ψ : RamanujanSelberg.G k N → ℂ} {t : ValuationSlice k}
  {B M : ℝ} {y : ℕ → ℝ}

def ev (w : RamanujanSelberg.Pl k) : RamanujanSelberg.Ad k →+* w.adicCompletion k :=
  { toFun := fun a => a.2 w, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }

theorem cpt_val (w : RamanujanSelberg.Pl k) : (cpt w s).val = (ev w).mapMatrix s.val := rfl
theorem c_c (x) : g.c (g.c x) = x := (ArtinGalois.BaseChangeLemmaOfInputs.tConj_holds k g.c g.hc).1 x
theorem c_norm (x) (w : RamanujanSelberg.Pl k) : ‖ev w (g.c x)‖ = ‖ev (conjOf w) x‖ := (ArtinGalois.BaseChangeLemmaOfInputs.tConj_holds k g.c g.hc).2 x w
theorem localAbsDet_eq (w) : localAbsDet a w = ‖ev w a.val.det‖ := by rw [localAbsDet, cpt_val, RingHom.map_det]

theorem conj_conj (w : RamanujanSelberg.Pl k) : conjOf (conjOf w) = w := by
  simp only [ArtinGaloisProofs.a12_conj.conjOf_cPl]; exact AutomorphyLiftingStatement.cPl_cPl ..

theorem mem_symmetricSpace_act_of_mem (h : g.InAdelicSymmetricSpace s) (x) : g.InAdelicSymmetricSpace (g.act s x) := by
  have e : g.bar (g.bar x) = x := Units.ext (Matrix.ext fun _ _ => c_c _)
  simp only [GlobalChoices.InAdelicSymmetricSpace, GlobalChoices.act, GlobalChoices.bar, map_mul, map_inv] at h e ⊢
  rw [e, eq_inv_of_mul_eq_one_right h]; group

theorem toUnit_val₄ {A : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)} (h : IsUnit A) : (GlobalChoices.un A).val = A := by rw [GlobalChoices.un, dif_pos h]; rfl

theorem toUnit_apply {A : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)} {i j} (h : A i j = if i = j then 1 else 0) : (GlobalChoices.un A).val i j = if i = j then 1 else 0 := by
  by_cases u : IsUnit A
  · rwa [toUnit_val₄ u]
  · rw [GlobalChoices.un, dif_neg u, Units.val_one, Matrix.one_apply]

variable (g a s) in
def Low (h : r ≤ N) : Prop := ∀ i j : Fin r, s.val ⟨N - r + i, by omega⟩ ⟨j, by omega⟩ = g.c (a.val i j)

theorem low_act (h : 2 * r ≤ N) {u : RamanujanSelberg.G k N} (e : s = g.act (GlobalChoices.un ((blockSwapMatrix N r).map (algebraMap k _)))
      (GlobalChoices.un (of fun i j => if h : i.val < r ∧ j.val < r then a.val ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0) * u))
    (hu : ∀ i j : Fin N, j.1 < r ∨ N - r ≤ i.1 → u.val i j = if i = j then 1 else 0) : g.InAdelicSymmetricSpace s ∧ Low g a s (by omega) := by
  have hS := s0_apply (algebraMap k (RamanujanSelberg.Ad k)) h
  generalize (blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k)) = S at e hS
  have sq : S * S = 1 := Matrix.ext fun i j => by rw [row_mul (hS i), hS, blockSwap_blockSwap, Matrix.one_apply]
  have v := toUnit_val₄ (A := S) ⟨⟨S, S, sq, sq⟩, rfl⟩
  have hA := toUnit_val₄ (isUnit_upperLeftBlock (N := N) (by omega) a)
  generalize GlobalChoices.un S = s₀ at e v
  generalize GlobalChoices.un (k := k) (N := N) _ = A at e hA
  have bar (x : RamanujanSelberg.G k N) (i j) : (g.bar x).val i j = g.c (x.val i j) := rfl
  refine ⟨e ▸ mem_symmetricSpace_act_of_mem (Units.ext ?_) _, fun i j => ?_⟩
  · rwa [Units.val_mul, v, show (g.bar s₀).val = S from Matrix.ext fun i j => by rw [bar, v, hS]; simp]
  have k : A * (u * s) = s₀ * g.bar (A * u) := by rw [e, GlobalChoices.act]; group
  have := congrArg (fun x : RamanujanSelberg.G _ N => x.val ⟨N - r + i, by omega⟩ ⟨j, by omega⟩) k
  simp only [Units.val_mul] at this
  have no : ¬ N - r + i.1 < r := by omega
  rw [row_mul (A := A.val) (l := ⟨N - r + i, by omega⟩) (fun j => by simp [hA, no]),
    row_mul fun j => hu ⟨N - r + i, by omega⟩ j (.inr (by simp)), v, row_mul (hS _), bar] at this
  rw [this]; congr 1
  rw [Units.val_mul, Matrix.mul_apply]
  simp only [fun l => hu l ⟨j, by omega⟩ (.inl j.2), mul_boole, Fintype.sum_ite_eq']
  simp [hA, blockSwap₂, no]

theorem exists_low (h : 2 * r ≤ N) (n : g.H N r Φ ab a ≠ 0) : ∃ s, Φ s ≠ 0 ∧ g.InAdelicSymmetricSpace s ∧ Low g a s (by omega) := by
  obtain ⟨b, n⟩ := MeasureTheory.exists_ne_zero_of_integral_ne_zero (right_ne_zero_of_mul n)
  refine ⟨_, left_ne_zero_of_mul n, low_act h rfl fun i j o => toUnit_apply ?_⟩
  rw [of_apply, dif_neg (by tauto)]

theorem of_slice (h : 2 * r ≤ N) (n : slice g N r (Ψ * Φ) M t ≠ 0) :
    ∃ (a : RamanujanSelberg.G k r) (s : _), (∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v)) ∧ Φ s ≠ 0 ∧ g.InAdelicSymmetricSpace s ∧ Low g a s (by omega) := by
  obtain ⟨a, n⟩ := Function.ne_iff.1 n
  obtain ⟨e, n⟩ := ite_ne_right_iff.1 n
  obtain ⟨s, n, l⟩ := exists_low h (left_ne_zero_of_mul n)
  exact ⟨a, s, e, right_ne_zero_of_mul n, l⟩

theorem norm_bar (w : RamanujanSelberg.Pl k) : ‖(of fun i j => ev w (g.c (a.val i j))).det‖ = localAbsDet a (conjOf w) := by
  rw [localAbsDet_eq, ← c_norm (g := g), RingEquiv.map_det, RingHom.map_det]; rfl

theorem absDet_mul_pow_le_one (z : Size g Φ B L y) (n : Φ s ≠ 0) (i : g.InAdelicSymmetricSpace s) {h} (l : Low g a s h) (v : (places k).V) :
    avF a v * ‖(L : v.1.adicCompletion k)‖ ^ (2 * r) ≤ 1 := by
  obtain ⟨u, one, int⟩ := z.supp s i n
  have key (w : RamanujanSelberg.Pl k) : (‖(L : w.adicCompletion k)‖ * ‖ev w u‖) ^ r * localAbsDet a (conjOf w) ≤ 1 := by
    have := norm_det ((L * ev w u) • of fun i j => ev w (g.c (a.val i j))) fun i j => Valued.toNormedField.norm_le_one_iff.2 (by
      convert int w ⟨N - r + i, by omega⟩ ⟨j, by omega⟩ using 2
      rw [cpt_val, RingHom.mapMatrix_apply, Matrix.map_apply, Units.val_mul, show (RamanujanSelberg.blockScalarDiagonal N u).val = diagonal fun _ => u.1 from
        congrArg diagonal (funext fun i : Fin N => if_pos i.2), diagonal_mul, l, map_mul]
      exact mul_assoc ..)
    rwa [det_smul, norm_mul, norm_bar, norm_pow, norm_mul, Fintype.card_fin] at this
  have pos (w) : 0 ≤ localAbsDet a w := norm_nonneg _
  have eL := c_norm (g := g) L v.1
  simp only [map_natCast] at eL
  have eu : (‖ev v.1 u‖ * ‖ev (conjOf v.1) u‖) ^ r = 1 := by rw [← c_norm (g := g), ← norm_mul, ← map_mul, one]; simp
  have : localAbsDet a v.1 * localAbsDet a (conjOf v.1) * ‖(L : v.1.adicCompletion k)‖ ^ (2 * r) ≤ 1 := by
    refine le_of_eq_of_le ?_ (mul_le_one₀ (key v.1) (mul_nonneg (by positivity) (pos _)) (key (conjOf v.1)))
    rw [conj_conj, ← eL]
    linear_combination -(localAbsDet a v.1 * localAbsDet a (conjOf v.1) * ‖(L : v.1.adicCompletion k)‖ ^ (2 * r)) * eu
  unfold avF; split_ifs with sp
  · exact this
  rw [show conjOf v.1 = v.1 from not_not.1 sp] at this
  obtain o | o := le_total (localAbsDet a v.1) 1
  · exact mul_le_one₀ o (by positivity) (pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ..))
  · exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (pos _) o) (by positivity)).trans this

def emb : (places k).V ↪ RamanujanSelberg.Pl k := .subtype _

theorem Q_eq (t : ValuationSlice k) : t.Q = nm (t.embDomain emb) := (Finsupp.prod_embDomain (v := t) (f := emb) (g := fun w e => RamanujanSelberg.q w ^ e)).symm
theorem Q_pos (t : ValuationSlice k) : 0 < t.Q := Finset.prod_pos fun _ _ => zpow_pos (q_pos _) _
theorem emb_in (t : ValuationSlice k) {w} (h : Chosen w) : t.embDomain emb w = t ⟨w, h⟩ := Finsupp.embDomain_apply_self emb t ⟨w, h⟩
theorem emb_out (t : ValuationSlice k) {w} (h : ¬ Chosen w) : t.embDomain emb w = 0 := Finsupp.embDomain_notin_range _ _ _ fun ⟨v, e⟩ => h (e ▸ v.2)

theorem prod_conj {T : Finset (RamanujanSelberg.Pl k)} (st : ∀ w ∈ T, conjOf w ∈ T) (f : RamanujanSelberg.Pl k → ℝ) : ∏ w ∈ T, f (conjOf w) = ∏ w ∈ T, f w :=
  Finset.prod_nbij' conjOf conjOf st st (fun w _ => conj_conj w) (fun w _ => conj_conj w) fun _ _ => rfl

theorem prod_localAbsDet (e : ∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v)) {T : Finset (RamanujanSelberg.Pl k)} (st : ∀ w ∈ T, conjOf w ∈ T) (sub : (t.embDomain emb).support ⊆ T) :
    ∏ w ∈ T, localAbsDet a w = t.Q⁻¹ := by
  trans (∏ w ∈ T, if Chosen w then localAbsDet a w else 1) * ∏ w ∈ T, if Chosen w then 1 else localAbsDet a w
  · rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun w _ => by split_ifs <;> simp
  rw [← prod_conj st fun w => if Chosen w then 1 else _, Q_eq, nm, Finsupp.prod_of_support_subset _ sub _ (by simp),
    ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  have c : Chosen (conjOf w) ↔ ¬ WellOrderingRel w (conjOf w) := by rw [Chosen, conj_conj]
  by_cases h : Chosen w
  swap; · simp [h, emb_out t h, c.2 (asymm (not_not.1 h))]
  rw [emb_in t h, ← _root_.zpow_neg, if_pos h]
  refine .trans ?_ (e ⟨w, h⟩)
  by_cases sp : conjOf w = w
  · rw [sp, if_pos h, mul_one]; exact (if_neg (not_not.2 sp)).symm
  · rw [if_neg fun n => (trichotomous_of WellOrderingRel (conjOf w) w).elim h (·.elim sp (c.1 n))]; exact (if_pos sp).symm

theorem le_Q (z : Size g Φ B L y) (h₁ : 1 ≤ r) (h : 2 * r < N) (n : slice g N r (Ψ * Φ) M t ≠ 0) : t.Q⁻¹ ≤ y r := by
  obtain ⟨a, s, e, n, i, l⟩ := of_slice h.le n
  have low (w : RamanujanSelberg.Pl k) : ‖ArtinGalois.KA.lowMinor (cpt w s).val r (by omega)‖ = localAbsDet a (conjOf w) := by
    rw [← norm_bar (g := g)]; simp only [← l _ _]; rfl
  obtain ⟨A, sub, mem⟩ : ∃ A, (t.embDomain emb).support ⊆ A ∧ ∀ w : RamanujanSelberg.Pl k, (L : 𝓞 k) ∈ w.asIdeal → w ∈ A :=
    ⟨_ ∪ (Ideal.finite_factors (I := .span {(L : 𝓞 k)}) (by simp [z.pos.ne'])).toFinset, Finset.subset_union_left, fun w m => by simp [m]⟩
  have st : ∀ w ∈ A ∪ A.image conjOf, conjOf w ∈ A ∪ A.image conjOf := by have := conj_conj (k := k); grind
  have := z.minor s i n r (by omega) h₁ h (fun w => by
    rw [← norm_ne_zero_iff, low]; exact norm_ne_zero_iff.2 (GeneralLinearGroup.det_ne_zero _)) _ st fun w m => Finset.mem_union_left _ (mem w m)
  simpa only [low, prod_conj st (localAbsDet a), prod_localAbsDet e st (sub.trans Finset.subset_union_left)] using this
end NonvanishingSliceCount
open NonvanishingSliceCount

theorem SlMin_holds : ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.SlMin := fun k _ _ g n _ _ => ⟨0, fun _ _ => ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ z r m t ne =>
  have m := Finset.mem_Icc.1 m
  inv_le_of_inv_le₀ (Q_pos t) (le_Q z m.1 (by omega) ne)⟩⟩

theorem SlCnt_holds : ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.SlCnt := by
  intro k _ _ g n _ _
  obtain ⟨C, pos, hC⟩ := count k
  refine ⟨(2 * n * Module.finrank ℚ k + 1 : ℕ), 0, fun _ _ => ⟨0, fun _ _ _ Ψ _ M _ _ => ⟨C, fun Φ B L y _ _ z r m x hx => ?_⟩⟩⟩
  replace m := (Finset.mem_Icc.1 m).2
  obtain ⟨e, e0, he, ne⟩ := exists_div k (pow_pos z.pos (2 * r))
  rw [Nat.cast_pow, ← pow_mul] at ne
  have hL : (1 : ℝ) ≤ L := Nat.one_le_cast.2 z.pos
  have one : 1 ≤ nm e := ne ▸ one_le_pow₀ hL
  obtain ⟨fin, le⟩ := hC _ (one_le_mul_of_one_le_of_one_le one hx)
  have inj : Function.Injective fun t : ValuationSlice k => e + t.embDomain emb := (add_right_injective e).comp (Finsupp.embDomain_injective _)
  have map : {t : ValuationSlice k | slice g _ r (Ψ * Φ) M t ≠ 0 ∧ t.Q ≤ x}.MapsTo (fun t => e + t.embDomain emb) {m | 0 ≤ m ∧ nm m ≤ nm e * x} := by
    refine fun t h => ⟨fun w => ?_, by rw [nm_add, ← Q_eq]; exact mul_le_mul_of_nonneg_left h.2 (by linarith)⟩
    change 0 ≤ e w + t.embDomain emb w
    by_cases c : Chosen w
    swap; · rw [emb_out t c, add_zero]; exact e0 w
    obtain ⟨a, s, av, n, i, l⟩ := of_slice (by omega) h.1
    have : RamanujanSelberg.q w ^ (-t ⟨w, c⟩) * ‖(L : w.adicCompletion k)‖ ^ (2 * r) ≤ 1 := av ⟨w, c⟩ ▸ absDet_mul_pow_le_one z n i l ⟨w, c⟩
    rw [← norm_pow, ← Nat.cast_pow, he, ← zpow_add₀ (q_pos w).ne',
      zpow_le_one_iff_right₀ (a := RamanujanSelberg.q w) (Nat.one_lt_cast.2 (HeightOneSpectrum.one_lt_absNorm w))] at this
    rw [emb_in t c]; linarith
  refine ⟨.of_injOn map inj.injOn fin, (Nat.cast_le.2 (Set.ncard_le_ncard_of_injOn _ map inj.injOn fin)).trans (le.trans ?_)⟩
  rw [Real.rpow_natCast, mul_pow, ne]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ hL (Nat.le_succ_of_le (Nat.mul_le_mul_right _ (by omega))))
    (le_self_pow₀ hx (by omega)) (by linarith) (by positivity)) pos.le

end ArtinSoluble.X.Fr
