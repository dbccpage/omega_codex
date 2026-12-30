import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralContraction.CentralDirection
import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.ComparisonProperties
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.Injective
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2Eisenstein.ComplexBorelSubgroup
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.Products
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.HarmonicClassKunneth
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (contr complexify₂)
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

section alt
variable {Mo Nn I : Type} [AddCommGroup Mo] [Module ℂ Mo] [AddCommGroup Nn] [Module ℂ Nn] [Fintype I] [LinearOrder I]

theorem alternating_insert_eq_sign_smul {m : ℕ} (ω : Mo [⋀^Fin (m + 1)]→ₗ[ℂ] Nn) (v : I → Mo) (i : I) (P : Finset I) (hP : P.card = m)
    (hi : i ∉ P) (hP' : (insert i P).card = m + 1) :
    ω (Fin.cons (v i) (fun x => v (P.orderEmbOfFin hP x))) =
      ((-1 : ℂ) ^ (P.filter (· < i)).card) • ω (fun x => v ((insert i P).orderEmbOfFin hP' x)) := by
  set g' := (insert i P).orderEmbOfFin hP'
  have hp : (P.filter (· < i)).card < m + 1 := Nat.lt_succ_of_le (hP ▸ Finset.card_filter_le _ _)
  set p : Fin (m + 1) := ⟨_, hp⟩
  have hjp : g' p = i := by
    obtain ⟨q, hq⟩ : i ∈ Set.range g' := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 (Finset.mem_insert_self i P)
    have := UnitaryBaseChange.ExteriorMultiplicationMatrices.card_filter_lt_orderEmbOfFin (insert i P) hP' q
    rw [hq, Finset.filter_insert, if_neg (lt_irrefl i)] at this
    have : q = p := Fin.ext this.symm
    rw [← this, hq]
  have hsa : (fun x => g' (p.succAbove x)) = P.orderEmbOfFin hP := by
    apply Finset.orderEmbOfFin_unique
    · intro x
      have hm := Finset.orderEmbOfFin_mem (insert i P) hP' (p.succAbove x)
      rcases Finset.mem_insert.1 hm with h | h
      · exact absurd (g'.injective (h.trans hjp.symm)) (Fin.succAbove_ne p x)
      · exact h
    · exact g'.strictMono.comp (Fin.strictMono_succAbove p)
  have he : (fun x => v (g' x)) = p.insertNth (v i) (fun x => v (P.orderEmbOfFin hP x)) := by
    rw [Fin.eq_insertNth_iff]
    exact ⟨by simp [hjp], funext fun x => congrArg v (congrFun hsa x)⟩
  rw [he, AlternatingMap.map_insertNth, ← Int.cast_smul_eq_zsmul ℂ, smul_smul]
  have hpv : ((p : Fin (m + 1)) : ℕ) = (P.filter (· < i)).card := rfl
  push_cast
  rw [hpv, ← mul_pow]
  simp [Matrix.vecCons]

theorem contr_alt {δ : Type} [Fintype δ] [DecidableEq δ] {m : ℕ} (z : I → ℝ) (v : I → Mo)
    (ω : Mo [⋀^Fin (m + 1)]→ₗ[ℂ] Nn) (φ : Nn →ₗ[ℂ] (δ → ℂ)) (t : ℂ) (P : Finset I) (b : δ) :
    ((contr z ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ fun q : Finset I × δ => if h : q.1.card = m + 1 then
      t * φ (ω (fun x => v (q.1.orderEmbOfFin h x))) q.2 else 0) (P, b) =
    if h : P.card = m then t * φ (ω (Fin.cons (∑ i, (z i : ℂ) • v i) (fun x => v (P.orderEmbOfFin h x)))) b
    else 0 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [contr, Matrix.sum_apply, Matrix.smul_apply, Matrix.transpose_apply, UnitaryBaseChange.eps, Matrix.of_apply, smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hP : P.card = m
  · rw [dif_pos hP]
    have hlin : ω (Fin.cons (∑ i, (z i : ℂ) • v i) (fun x => v (P.orderEmbOfFin hP x))) =
        ∑ i, (z i : ℂ) • ω (Fin.cons (v i) (fun x => v (P.orderEmbOfFin hP x))) := by
      show (ω.toMultilinearMap.curryLeft (∑ i, (z i : ℂ) • v i)) (fun x => v (P.orderEmbOfFin hP x)) = _
      simp only [map_sum, map_smul, MultilinearMap.sum_apply, MultilinearMap.smul_apply]
      rfl
    rw [hlin, map_sum, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ P
    · rw [if_neg (not_not.2 hi)]
      obtain ⟨c0, hc0⟩ : i ∈ Set.range (P.orderEmbOfFin hP) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 hi
      rw [ω.map_eq_zero_of_eq _ (i := (0 : Fin (m + 1))) (j := c0.succ) (by simp [hc0]) (Fin.succ_ne_zero c0).symm,
        map_zero, Pi.zero_apply, mul_zero, mul_zero]
    · have hP' : (insert i P).card = m + 1 := by rw [Finset.card_insert_of_notMem hi, hP]
      rw [if_pos hi, dif_pos hP', alternating_insert_eq_sign_smul ω v i P hP hi hP', map_smul, Pi.smul_apply, smul_eq_mul]
      ring
  · rw [dif_neg hP]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ P
    · simp [hi]
    · have : (insert i P).card ≠ m + 1 := by rw [Finset.card_insert_of_notMem hi]; omega
      simp [this]
end alt

variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {j : DworkFamily.St.Qb →+* ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N} {Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D}

theorem sum_zP_smul_Yf_eq_centralDirection (hY : IsBasisVectorTransport j M ι Yf) (hi : IsStandardIdentification j M ι) :
    ∑ i, ((centralDirectionData M.u.lie).a i : ℂ) • Yf i = zV D j := by
  obtain ⟨sg, hsg⟩ := ArtinGaloisProofs.CartanDecompositionInjectivity.exists_sign_Yf_apply_eq_ite hY hi
  have hA := (centralDirectionData M.u.lie).hA
  rw [A0_one] at hA
  have hpl : ∀ l, ∑ a, ((centralDirectionData M.u.lie).a (toLex ⟨l, a⟩) : ℂ) • Sy.HermitianBasisMatrix₂ a = 1 := by
    intro l
    have h := (congrFun hA l).symm
    simp only [LocallySymmetricDeRham.noncompactCombination, Finset.sum_apply, Pi.smul_apply, Pi.one_apply] at h
    rw [← (Equiv.sum_comp (toLex (α := (Σ _ : (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n).I, Sy.ιP (M.n + 1)))) _), Fintype.sum_sigma,
      Finset.sum_eq_single l] at h
    · refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h
      erw [UnitaryBaseChange.Sym.pi_Y]
      rw [Pi.single_eq_same, Complex.coe_smul]
      rfl
    · intro l' _ hne
      refine Finset.sum_eq_zero fun a _ => ?_
      erw [UnitaryBaseChange.Sym.pi_Y]
      rw [Pi.single_eq_of_ne (Ne.symm hne), smul_zero]
    · simp
  have key : ∀ κ, Phi D j κ → ∑ i, ((centralDirectionData M.u.lie).a i : ℂ) • Yf i κ = 1 := by
    intro κ hκ
    rw [← (Equiv.sum_comp (toLex (α := (Σ _ : (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n).I, Sy.ιP (M.n + 1)))) _), Fintype.sum_sigma]
    refine (Finset.sum_eq_single (plQ (D := D) κ) (fun l' _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    rotate_left
    · simp only [fun a => hsg (plQ (D := D) κ) a κ hκ, if_true]
      simp only [← map_smul, ← map_sum]
      refine (congrArg (fun W => (Matrix.reindexLinearEquiv ℂ ℂ (finCongr M.hN) (finCongr M.hN)).symm
        (ArtinGaloisProofs.CartanDecompositionInjectivity.rd (M.n + 1) (sg κ) W)) (hpl (plQ (D := D) κ))).trans ?_
      rw [show ArtinGaloisProofs.CartanDecompositionInjectivity.rd (M.n + 1) (sg κ) 1 = 1 from by cases sg κ <;> simp [ArtinGaloisProofs.CartanDecompositionInjectivity.rd]]
      simp [Matrix.reindex_apply]
    · refine Finset.sum_eq_zero fun a _ => ?_
      rw [hsg l' a κ hκ, if_neg (Ne.symm hne), smul_zero]
  funext κ
  simp only [Finset.sum_apply, Pi.smul_apply, zV]
  by_cases hκ : Phi D j κ
  · rw [if_pos hκ, key κ hκ]
  · have hq : Phi D j (cj D κ) := not_not.1 ((ArtinGaloisProofs.CochainHeckeDifferential.phi_xor D j κ).not.1 hκ)
    rw [if_neg hκ]
    have h := congrArg (fun X => -Matrix.conjTranspose X) (key _ hq)
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, ← Finset.sum_neg_distrib,
      Complex.star_def, Complex.conj_ofReal] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    have h2 := ArtinGaloisProofs.CartanDecompositionInjectivity.conjTranspose_Yf_conj_eq_neg hY i hq
    rw [ArtinGaloisProofs.CochainHeckeDifferential.conjEmbedding_conjEmbedding₃] at h2
    rw [← Matrix.conjTranspose_conjTranspose (Yf i κ), h2, Matrix.conjTranspose_neg, smul_neg]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}
  {U : Subgroup (FiniteAdelicGL₁₁ D)} {ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ)} {tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ}

theorem TfQ_horizontal_of_kills_centralDirection (hY : IsBasisVectorTransport j M ι Yf) (hi : IsStandardIdentification j M ι) {k : ℕ} (ω : Om D j ρi U k)
    (h : ∀ X (m : Fin k) (c : ℂ), X m = c • zV D j → (ω : Alt D V k) X = 0) (x) :
    (contr (centralDirectionData M.u.lie).a ⊗ₖ (1 : Matrix (ArtinGalois.ArchimedeanStandardDatum.δN M.l) (ArtinGalois.ArchimedeanStandardDatum.δN M.l) ℂ)) *ᵥ TfQ M ι ev Yf tw k ω x = 0 := by
  cases k with
  | zero =>
    funext ⟨P, b⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    simp only [TfQ, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hq
    · have : q.1 = ∅ := Finset.card_eq_zero.1 hq
      simp [Matrix.kroneckerMap_apply, contr, Matrix.sum_apply, UnitaryBaseChange.eps, this, (Finset.insert_ne_empty _ _).symm]
    · simp
  | succ m =>
    funext ⟨P, b⟩
    refine (contr_alt (centralDirectionData M.u.lie).a Yf (ω : Alt D V (m + 1))
      (ev ∘ₗ LinearMap.proj (R := ℂ) (φ := fun _ => V) (ι x)) (tw x) P b).trans ?_
    split_ifs with hP
    · rw [sum_zP_smul_Yf_eq_centralDirection hY hi, h _ 0 1 (by simp)]
      simp
    · rfl

theorem form_eq_zero_of_smul_zV (hY : IsBasisVectorTransport j M ι Yf) (hi : IsStandardIdentification j M ι) (hev : IsCoefficientIntertwiner j M ρi ι ev) (htw : IsRealPowerOfAbsDet M tw) {k : ℕ}
    (ω : Om D j ρi U k)
    (h : ∀ x, (contr (centralDirectionData M.u.lie).a ⊗ₖ (1 : Matrix (ArtinGalois.ArchimedeanStandardDatum.δN M.l) (ArtinGalois.ArchimedeanStandardDatum.δN M.l) ℂ)) *ᵥ
      TfQ M ι ev Yf tw k ω x = 0)
    (X) (m : Fin k) (c : ℂ) (hX : X m = c • zV D j) : (ω : Alt D V k) X = 0 := by
  cases k with
  | zero => exact m.elim0
  | succ p =>
    have h0 : (ω : Alt D V (p + 1)).curryLeft (zV D j) = 0 := by
      refine ArtinGaloisProofs.CartanDecompositionInjectivity.alt_zero _ Yf (fun Z => ∀ κ, Z (cj D κ) = Z κ)
        (fun Y hY' => ω.2.1 _ ⟨hY'.choose.succ, by simpa [Matrix.vecCons] using hY'.choose_spec⟩)
        (fun Z => ArtinGaloisProofs.CartanDecompositionInjectivity.decomp hY hi Z) fun P hP => ?_
      funext y
      obtain ⟨x, rfl⟩ := ι.surjective y
      obtain ⟨s, hs⟩ := htw
      apply hev.1.1
      rw [Pi.zero_apply, map_zero]
      funext b
      have h1 := (contr_alt (centralDirectionData M.u.lie).a Yf (ω : Alt D V (p + 1))
        (ev ∘ₗ LinearMap.proj (R := ℂ) (φ := fun _ => V) (ι x)) (tw x) P b).symm.trans (congrFun (h x) (P, b))
      rw [dif_pos hP, sum_zP_smul_Yf_eq_centralDirection hY hi] at h1
      refine (mul_eq_zero.1 h1).resolve_left ?_
      rw [hs x]
      exact Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ _) s).ne'
    have h1 : ∀ Y : Fin p → ComplexLieAlgebraCoordinates D, (ω : Alt D V (p + 1)) (Fin.cons (c • zV D j) Y) = 0 := fun Y => by
      have := congrArg (fun f : Alt D V p => c • f Y) h0
      refine ((ω : Alt D V (p + 1)).toMultilinearMap.cons_smul Y c (zV D j)).trans ?_
      simpa [Matrix.vecCons] using this
    rw [← Fin.insertNth_self_removeNth m X, AlternatingMap.map_insertNth, hX]
    show _ • (ω : Alt D V (p + 1)) (Fin.cons (c • zV D j) _) = 0
    rw [h1, smul_zero]
end ArtinGaloisProofs.HarmonicClassKunneth
