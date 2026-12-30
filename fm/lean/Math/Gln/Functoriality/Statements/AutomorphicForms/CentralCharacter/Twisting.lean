import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.FormalSumStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.IsobaricSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open CharactersWithLocalConditions (Fld Gal)
open AdmissibleField.In (atEm cjC IndFin IndInf ResFin ResInf)
open TotallyRealAndCMFunctoriality (cuspidalLocalParameters isobaricLocalParameters)
open SymmetricPowerDeduction.Loc (sup tenP shift)
namespace J
variable {k k' : Fld} [NumberField k] [NumberField k']
abbrev shRe (x : ℝ) (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Multiset (SymmetricPowerDeduction.RI × ℝ) := φ.map fun a => (a.1, a.2 + x)
abbrev shCo (x : ℝ) (φ : Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) := φ.map fun a => (a.1, a.2 + (x : ℂ))
def shFam (x : ℝ) (φ : TotallyRealAndCMFunctoriality.Fam k) : TotallyRealAndCMFunctoriality.Fam k :=
  ⟨fun v => shift x (φ.fin v), fun w => shRe x (φ.re w), fun w => shCo x (φ.co w)⟩
theorem fam_ext {φ ψ : TotallyRealAndCMFunctoriality.Fam k} (h1 : ∀ v, φ.fin v = ψ.fin v) (h2 : ∀ v, φ.re v = ψ.re v) (h3 : ∀ v, φ.co v = ψ.co v) :
    φ = ψ := by
  cases φ; cases ψ; congr
  exacts [funext h1, funext h2, funext h3]
theorem shFam_zero (φ : TotallyRealAndCMFunctoriality.Fam k) : shFam 0 φ = φ :=
  fam_ext (fun v => SymmetricPowerDeduction.Loc.shift_zero _) (fun v => by simp [shFam, shRe]) fun v => by simp [shFam, shCo]
theorem famC_twAbs (S : SupercuspidalCorrespondenceExists) (D : WeilDeligneDictionary.ParameterDimensionFormulas) {n : ℕ} (π : Cusp k (Fin n)) (x : ℝ) : famC (π.twAbs x) = shFam x (famC π) :=
  fam_ext (fun v => (D.1 S (WeilDeligneTheory.ptV k v) n π).2 x) (fun w => TotallyRealFunctoriality.parR_twAbs π x w) fun w => TotallyRealFunctoriality.complexParameter_twAbs π x w
theorem tw_back {n : ℕ} (π : Cusp k (Fin n)) (x : ℝ) : (π.twAbs (-x : ℝ)).twAbs x = π := by
  rw [twAbs_add, ← Complex.ofReal_add, neg_add_cancel, Complex.ofReal_zero, twAbs_zero]
theorem expI_twAbs {n : ℕ} (π : Cusp k (Fin n)) (h : π.Unitary) (x : ℝ) : HasDeterminantExponent (π.twAbs x) x := by
  unfold HasDeterminantExponent
  rwa [twAbs_add, ← Complex.ofReal_add, add_neg_cancel, Complex.ofReal_zero, twAbs_zero]
theorem exU (S : SupercuspidalCorrespondenceExists) (D : WeilDeligneDictionary.ParameterDimensionFormulas) {n : ℕ} (π : Cusp k (Fin n)) (x : ℝ) (hn : 0 < n) (h : HasDeterminantExponent π x) :
    ∃ σ : UC k, σ.1.1 = n ∧ famC π = shFam x (cuspidalLocalParameters σ) :=
  ⟨⟨⟨n, π.twAbs (-x : ℝ)⟩, hn, h⟩, rfl, by
    conv_lhs => rw [← tw_back π x]
    exact famC_twAbs S D _ x⟩
theorem bind_eq {α β : Type} (l : List α) (f : α → Multiset β) :
    (l : Multiset α).bind f = ∑ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [← Multiset.cons_coe, Multiset.cons_bind, ih]
    exact (Fin.sum_univ_succ (n := l.length) fun i => f ((a :: l).get i)).symm
theorem sum_eq {α : Type} (l : List α) (f : α → ℕ) :
    ((l : Multiset α).map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [← Multiset.cons_coe, Multiset.map_cons, Multiset.sum_cons, ih]
    exact (Fin.sum_univ_succ (n := l.length) fun i => f ((a :: l).get i)).symm
theorem sumI_shFam_recS (S : SupercuspidalCorrespondenceExists) (D : WeilDeligneDictionary.ParameterDimensionFormulas) (A : TotallyRealAndCMFunctoriality.FormalIsobaricSum k) (x : ℝ) (u : Set ℝ) (h : ∀ p ∈ A, p.2 + x ∈ u) :
    IsSumOfCuspidalParameters (shFam x (isobaricLocalParameters A)) (TotallyRealAndCMFunctoriality.rank A) u := by
  induction A using Quotient.inductionOn with
  | _ l =>
  refine ⟨l.length, fun i => (l.get i).1.1.1, fun i => (l.get i).1.1.2.twAbs (((l.get i).2 + x : ℝ) : ℂ),
    fun i => (l.get i).2 + x, sum_eq l _, fun i => ⟨(l.get i).1.2.1, expI_twAbs _ (l.get i).1.2.2 _,
      h _ (List.get_mem l i)⟩, ?_⟩
  simp only [famC_twAbs S D]
  refine fam_ext (fun v => ?_) (fun w => ?_) fun w => ?_
  · show shift x (Multiset.bind (Multiset.ofList l) _) = _
    rw [SymmetricPowerDeduction.Loc.shift_bind, bind_eq]
    exact Finset.sum_congr rfl fun i _ => SymmetricPowerDeduction.Loc.shift_shift _ _ _
  · show Multiset.map _ (Multiset.bind (Multiset.ofList l) _) = _
    rw [Multiset.map_bind, bind_eq]
    exact Finset.sum_congr rfl fun i _ => by simp [shFam, shRe, famC, cuspidalLocalParameters, add_assoc]
  · show Multiset.map _ (Multiset.bind (Multiset.ofList l) _) = _
    rw [Multiset.map_bind, bind_eq]
    exact Finset.sum_congr rfl fun i _ => by simp [shFam, shCo, famC, cuspidalLocalParameters, add_assoc]
theorem sumI_shFam_recS_of_unitary (S : SupercuspidalCorrespondenceExists) (D : WeilDeligneDictionary.ParameterDimensionFormulas) (A : TotallyRealAndCMFunctoriality.FormalIsobaricSum k) (x : ℝ) (h : TotallyRealAndCMFunctoriality.Unitary A) :
    IsSumOfCuspidalParameters (shFam x (isobaricLocalParameters A)) (TotallyRealAndCMFunctoriality.rank A) {x} := sumI_shFam_recS S D A x _ fun p hp => by simp [h p hp]
theorem multiset_map_finset_sum₉ {α β γ : Type} (f : α → β) (s : Finset γ) (g : γ → Multiset α) :
    Multiset.map f (∑ i ∈ s, g i) = ∑ i ∈ s, Multiset.map f (g i) := map_sum (Multiset.mapAddMonoidHom f) g s
theorem indP_shift₂ (x y : WeilDeligneTheory.Pt) (s) (t : ℝ) (φ : WeilDeligneTheory.Par y) : indP x y s (shift t φ) = shift t (indP x y s φ) := by
  simp only [indP, shift, Multiset.map_bind, Multiset.bind_map]
  exact Multiset.bind_congr fun a _ => (Multiset.map_map (fun a => (a.1, a.2 + t)) (fun c => (c, a.2)) _).symm
theorem resP_shift₂ (x y : WeilDeligneTheory.Pt) (s) (t : ℝ) (φ : WeilDeligneTheory.Par x) : resP x y s (shift t φ) = shift t (resP x y s φ) := by
  simp only [resP, shift, Multiset.map_bind, Multiset.bind_map]
  exact Multiset.bind_congr fun a _ => (Multiset.map_map (fun a => (a.1, a.2 + t)) (fun c => (c, a.2)) _).symm
theorem weilInductionComplexReal_sh (t : ℝ) (φ) : weilInductionComplexReal (shCo t φ) = shRe t (weilInductionComplexReal φ) := by
  simp [weilInductionComplexReal, shRe, shCo, Multiset.map_bind, Multiset.bind_map]
theorem resRC_shRe (t : ℝ) (φ) : restrictRealParameterToComplex (shRe t φ) = shCo t (restrictRealParameterToComplex φ) := by
  simp only [restrictRealParameterToComplex, shRe, shCo, Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr ?_
  rintro ⟨a | a, y⟩ - <;> simp [add_right_comm]
theorem cjC_shCo (t : ℝ) (φ) : cjC (shCo t φ) = shCo t (cjC φ) := by
  simp [cjC, shCo]
theorem atEm_sh (t : ℝ) (φ : TotallyRealAndCMFunctoriality.Fam k) (τ) : atEm (shFam t φ) τ = shCo t (atEm φ τ) := by
  unfold atEm
  split_ifs
  exacts [resRC_shRe _ _, rfl, cjC_shCo _ _]
theorem indFin_sh (h : k ≤ k') (t : ℝ) {φ' φ} (H : IndFin h φ' φ) : IndFin h (shFam t φ') (shFam t φ) := fun v => by
  show shift t (φ.fin v) = _
  rw [H v]
  simp only [indFin, shFam, indP_shift₂]
  exact multiset_map_finset_sum₉ _ _ _
theorem indInf_sh (h : k ≤ k') (t : ℝ) {φ' φ} (H : IndInf h φ' φ) : IndInf h (shFam t φ') (shFam t φ) :=
  ⟨fun v => by
    show shRe t (φ.re v) = _
    rw [H.1 v]
    simp only [shFam, weilInductionComplexReal_sh]
    simp only [shRe, Multiset.map_add, multiset_map_finset_sum₉],
  fun v => by
    show shCo t (φ.co v) = _
    rw [H.2 v]
    simp only [atEm_sh]
    simp only [shCo, multiset_map_finset_sum₉]⟩
theorem resFin_sh (h : k ≤ k') (t : ℝ) {φ φ'} (H : ResFin h φ φ') : ResFin h (shFam t φ) (shFam t φ') := fun v w o => by
  show shift t (φ'.fin w) = _
  rw [H v w o]
  exact (resP_shift₂ _ _ _ _ _).symm
theorem resInf_sh (h : k ≤ k') (t : ℝ) {φ φ'} (H : ResInf h φ φ') : ResInf h (shFam t φ) (shFam t φ') :=
  ⟨fun v w o => congrArg (shRe t) (H.1 v w o), fun w => by rw [atEm_sh]; exact congrArg (shCo t) (H.2 w)⟩
theorem isSymR_shRe (j : ℕ) (t : ℝ) {φ ψ} (H : TotallyRealAndCMFunctoriality.IsSymPowerRealPlace j φ ψ) : TotallyRealAndCMFunctoriality.IsSymPowerRealPlace j (shRe t φ) (shRe (j * t) ψ) := by
  rcases H with ⟨e, e', s, s', x, x', rfl, rfl⟩ | ⟨m, s, x, rfl, rfl⟩
  · refine .inl ⟨e, e', s, s', x + t, x' + t, by simp [shRe], ?_⟩
    rw [shRe, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => Prod.ext rfl (by simp only [Function.comp]; ring)
  · refine .inr ⟨m, s, x + t, by simp [shRe], ?_⟩
    rw [shRe, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => Prod.ext rfl (by simp only [Function.comp]; ring)
theorem isSymC_shCo (j : ℕ) (t : ℝ) {φ ψ} (H : AdmissibleField.In.IsSymC j φ ψ) : AdmissibleField.In.IsSymC j (shCo t φ) (shCo (j * t) ψ) := by
  obtain ⟨a, b, rfl, rfl⟩ := H
  refine ⟨(a.1, a.2 + t), (b.1, b.2 + t), by simp [shCo], ?_⟩
  rw [shCo, Multiset.map_map]
  refine Multiset.map_congr rfl fun i hi => Prod.ext rfl ?_
  have := Nat.lt_succ_iff.1 (Multiset.mem_range.1 hi)
  simp [Nat.cast_sub this]
  ring
theorem symI_shFam (D : WeilDeligneDictionary.ParameterDimensionFormulas) (j : ℕ) (t : ℝ) {φ ψ : TotallyRealAndCMFunctoriality.Fam k} (H : IsSymmetricPowerFamily j φ ψ) : IsSymmetricPowerFamily j (shFam t φ) (shFam (j * t) ψ) :=
  ⟨fun v => (D.2.1 _ j _ _ (H.1 v)).2 t, fun w => isSymR_shRe j t (H.2.1 w), fun w => isSymC_shCo j t (H.2.2 w)⟩
theorem shift_cancel {l : SymmetricPowerDeduction.Loc} (x : ℝ) {φ ψ : l.Par} (h : shift x φ = shift x ψ) : φ = ψ := by
  have := congrArg (shift (-x)) h
  rwa [SymmetricPowerDeduction.Loc.shift_shift, SymmetricPowerDeduction.Loc.shift_shift, add_neg_cancel, SymmetricPowerDeduction.Loc.shift_zero, SymmetricPowerDeduction.Loc.shift_zero] at this
theorem tenP_shift₂ {l : SymmetricPowerDeduction.Loc} (x x' : ℝ) (φ φ' : l.Par) :
    tenP (shift x φ) (shift x' φ') = shift (x + x') (tenP φ φ') := by
  rw [SymmetricPowerDeduction.Loc.shift_tensorParameter, SymmetricPowerDeduction.Loc.tensorParameter_shift, SymmetricPowerDeduction.Loc.shift_shift, add_comm]
theorem tenC_shCo_shCo (x x' : ℝ) (φ φ' : Multiset (ℤ × ℂ)) :
    AdmissibleField.In.tenC (shCo x φ) (shCo x' φ') = shCo (x + x') (AdmissibleField.In.tenC φ φ') := by
  simp only [AdmissibleField.In.tenC, shCo, Multiset.map_bind, Multiset.bind_map, Multiset.map_map]
  refine Multiset.bind_congr fun a _ => Multiset.map_congr rfl fun b _ => Prod.ext rfl ?_
  simp only [Function.comp, Prod.snd_add, Complex.ofReal_add]
  ring
theorem isTen_sh (x x' : ℝ) {φ φ' χ : TotallyRealAndCMFunctoriality.Fam k} (H : AdmissibleField.In.IsTensorFamily₂ φ φ' χ) :
    AdmissibleField.In.IsTensorFamily₂ (shFam x φ) (shFam x' φ') (shFam (x + x') χ) :=
  ⟨fun v => by
    show shift (x + x') (χ.fin v) = tenP (shift x (φ.fin v)) (shift x' (φ'.fin v))
    rw [H.1 v, tenP_shift₂],
  fun w => by
    show shRe (x + x') (χ.re w) = _
    rw [H.2.1 w]
    exact (tenP_shift₂ x x' _ _).symm,
  fun w => by
    show shCo (x + x') (χ.co w) = AdmissibleField.In.tenC (shCo x (φ.co w)) (shCo x' (φ'.co w))
    rw [H.2.2 w, tenC_shCo_shCo]⟩
theorem temperedAE_of_shFam_exponent_eq (x : ℝ) (σ : UC k) (h : ∀ᶠ v in cofinite, ∀ a ∈ (shFam x (cuspidalLocalParameters σ)).fin v, a.2 = x) :
    TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere σ :=
  h.mono fun v hv a ha => by
    have := hv (a.1, a.2 + x) (Multiset.mem_map.2 ⟨a, ha, rfl⟩)
    simpa using this
end J
open J in
theorem twJ : TwJ := fun S D k _ => by
  refine ⟨fun C π x j hx => ?_, fun C n n' π π' x x' hn hn' hx hx' => ?_, fun k' _ h => ⟨fun C n π x hn hx => ?_, fun C n π x hn hx => ?_⟩⟩
  · obtain ⟨σ, e, hσ⟩ := exU S D π x two_pos hx
    obtain ⟨A, hA, H⟩ := C σ e j
    exact ⟨_, _, sumI_shFam_recS_of_unitary S D A _ hA, hσ ▸ symI_shFam D j x H⟩
  · obtain ⟨σ, e, hσ⟩ := exU S D π x hn hx
    obtain ⟨σ', e', hσ'⟩ := exU S D π' x' hn' hx'
    obtain ⟨A, r, H, H2, T⟩ := C σ σ'
    have r' : TotallyRealAndCMFunctoriality.rank A = n * n' := by rw [r, e, e']
    rw [hσ, hσ']
    refine ⟨shFam (x + x') (isobaricLocalParameters A), ?_, fun v => ?_, fun v a b => ?_, fun t => ?_⟩
    · have := sumI_shFam_recS S D A (x + x') Set.univ fun _ _ => trivial
      rwa [r'] at this
    · show sup (shift (x + x') ((isobaricLocalParameters A).fin v)) = sup (tenP (shift x ((cuspidalLocalParameters σ).fin v)) (shift x' ((cuspidalLocalParameters σ').fin v)))
      rw [tenP_shift₂, SymmetricPowerDeduction.Loc.sup_shift, SymmetricPowerDeduction.Loc.sup_shift, H v]
    · have a' : sup ((cuspidalLocalParameters σ).fin v) = (cuspidalLocalParameters σ).fin v :=
        shift_cancel x ((SymmetricPowerDeduction.Loc.sup_shift x _).symm.trans a)
      have b' : sup ((cuspidalLocalParameters σ').fin v) = (cuspidalLocalParameters σ').fin v :=
        shift_cancel x' ((SymmetricPowerDeduction.Loc.sup_shift x' _).symm.trans b)
      show shift (x + x') ((isobaricLocalParameters A).fin v) = tenP (shift x ((cuspidalLocalParameters σ).fin v)) (shift x' ((cuspidalLocalParameters σ').fin v))
      rw [tenP_shift₂, H2 v a' b']
    · obtain ⟨u, w⟩ := T (t.imp (temperedAE_of_shFam_exponent_eq x σ) (temperedAE_of_shFam_exponent_eq x' σ'))
      have := sumI_shFam_recS_of_unitary S D A (x + x') u
      rw [r'] at this
      exact ⟨this, isTen_sh x x' w⟩
  · obtain ⟨σ, e, hσ⟩ := exU S D π x hn hx
    obtain ⟨A, hA, H, H'⟩ := C σ
    exact ⟨_, _, sumI_shFam_recS_of_unitary S D A _ hA, hσ ▸ indFin_sh h x H, hσ ▸ indInf_sh h x H'⟩
  · obtain ⟨σ, e, hσ⟩ := exU S D π x hn hx
    obtain ⟨A, hA, H, H'⟩ := C σ
    exact ⟨_, _, sumI_shFam_recS_of_unitary S D A _ hA, hσ ▸ resFin_sh h x H, hσ ▸ resInf_sh h x H'⟩
end AutomorphicRepComparison
end
