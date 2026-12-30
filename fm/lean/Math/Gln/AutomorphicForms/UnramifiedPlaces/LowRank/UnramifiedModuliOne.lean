import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.FromGeometry

noncomputable section
namespace UnramifiedPlaces.Rank

section
open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top GeneralLinearForms.Descent

theorem unitModuli_of_unramified {K : Type} [Field K] [NumberField K] (U : Main.Unramified K) : AllRanksTemperedAE K := fun _ f _ h => h.mono fun v ⟨a, ha⟩ => ⟨a, ha, U f v a ha⟩

theorem descent_irreducibility_of_unramified (U : ∀ (k : Type) [Field k] [NumberField k], Main.Unramified k) (ex : Descent.RationalInductionAndBaseChange) : Descent.Irs := by
  intro K _ _
  have D := Descent.degs K
  have A := s_lr K (U K)
  have ind := ((inverseRootsTwistInduction_holds K).2 A).2 (s_lr ℚ (U ℚ)) (ex K).1
  have up := fun (γ : Sys ℚ) (h : IsWeaklyAutomorphic γ) => isWeaklyAutomorphic_baseChange D (Descent.was K) (unitModuli_of_unramified (U K)) (Descent.wbc (ex K).2) h
  have nt := numberFieldPlaces_aux_holds ℚ K
  choose T _ hT using D.fib
  refine ⟨fun v j => ⟨∑ w ∈ T v, if w.asIdeal.inertiaDeg (𝓞 ℚ) ∣ j then w.asIdeal.inertiaDeg (𝓞 ℚ) else 0, ?_, ?_, fun γ => ?_⟩,
    fun v hv γ => ?_, up, fun α h => (ind α h).1, fun S r c γ hc e v hv => ?_⟩
  · rw [← RootPowerSums.sum_ramificationIdx_mul_inertiaDeg₂ (hT v)]
    refine Finset.sum_le_sum fun w _ => ?_
    have := w.isPrime
    split_ifs
    · exact Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos _ _)
    · exact Nat.zero_le _
  · rintro rfl
    obtain ⟨w, hw⟩ := nt.2.1 v
    exact Finset.sum_pos (fun u _ => by simpa using (nt.2.2 u).1) ⟨w, (hT v w).2 hw⟩
  · rw [IR, inductionToRat_eq_sum_nthRoots hT, RootPowerSums.ps_sum, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [res, (hT v w).1 hw, Multiset.bind_map, FunctorialLifts₂.ps_bind]
    simp only [RootPowerSums.ps_roots (nt.2.2 w).1]
    rw [Multiset.sum_map_mul_left, FunctorialLifts₂.ps]
  · rw [IR, inductionToRat_eq_sum_nthRoots hT, ← RootPowerSums.sum_ramificationIdx_mul_inertiaDeg₂ (hT v), Finset.sum_smul]
    refine Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨a, b⟩ := hv w ((hT v w).1 hw)
    have : Polynomial.nthRoots 1 = fun z : ℂ => ({z} : Multiset ℂ) := funext fun z => by simp [Polynomial.nthRoots]
    simpa [res, a, b, (hT v w).1 hw, this] using Multiset.bind_singleton (s := γ v) id
  · have off := D.up _ (ev_notMem S)
    have rs : ∀ w : Pl K, w.under (𝓞 ℚ) ∉ S → res K γ w = (∑ i, res K (c i)) w := fun w hw => by
      simp only [Finset.sum_apply, res, e _ hw]
      exact map_sum (Multiset.mapAddMonoidHom _) _ _
    have wγ : IsWeaklyAutomorphic γ := (IsWeaklyAutomorphic.sum Finset.univ c fun i _ => (hc i).wa).congr ((ev_notMem S).mono fun u hu => by simp [e u hu])
    rw [IR, (ind _ (up γ wγ)).2, inductionToRat_eq_sum_nthRoots hT, inductionToRat_eq_sum_nthRoots hT]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hw : w.under (𝓞 ℚ) ∉ S := (hT v w).1 hw ▸ hv
    rw [A.congr _ _ (off.mono rs), RootPowerSums.lr_sum A _ _ fun i => up _ (hc i).wa, rs w hw, Finset.sum_apply, Finset.sum_apply]
    refine congrArg (Multiset.bind · _) (Finset.sum_congr rfl fun i _ => ?_)
    obtain ⟨f, hf⟩ := (hc i).1
    obtain ⟨Y, -, u, s, -⟩ := (ex K).2 f
    exact (A.sat Y (res K (c i)) ⟨u, off.mono fun x hx => s x _ (hf _ hx)⟩).2 w _ (s w _ (hf _ hw))
end

section
open NumberField Filter Topology Complex RamanujanSelberg Automorphic Automorphic.Primes FormsAsCovers.Close
open scoped Classical ComplexConjugate
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Descent

theorem geoHigh (R : Descent.St_rankin) (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L) (hE : LanglandsGroupTheory.Equipped L)
    (k : Type) [Field k] [NumberField k] (U : Main.Unramified k) (H : ∀ α : Sys k, LanglandsGroupTheory.Represents Θ α →
      ∃ (S : Finset (Pl k)) (r : ℕ) (c : Fin r → Sys k), (∀ i, IsUnimodularCuspidalOff S (c i) ∧ LanglandsGroupTheory.Represents Θ (c i)) ∧ ∀ v ∉ S, α v = ∑ i, c i v)
    (n : ℕ) (hn : 3 ≤ n) (f : FormsOfAllRanks.Statement.Eigenform n k) (G : FormsAsCovers.Close.Geometry f) : LanglandsGroupTheory.Represents Θ (FormsAsCovers.Statement.params f) := by
  by_contra na
  obtain ⟨g, hg⟩ := (s_eig k).2 n (by omega) (ofReleaseK f)
  have ha : IsUnimodularCuspidalOff f.S (FormsAsCovers.Statement.params f) := ⟨⟨g, hg⟩, fun v hv => U g v _ (hg v hv)⟩
  have hb : IsUnimodularCuspidalOff f.S (cj (FormsAsCovers.Statement.params f)) := ⟨(Main.Top.s_RankinSelbergIntegrals_satakeTheoryBasicProperties k).cj _ _ ha.1, fun v hv z hz => by
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    exact (RCLike.norm_conj _).trans (ha.2 v hv w hw)⟩
  have bA := (Descent.auxiliary_assembly_step_holds k).tm _ ha.tm
  have e (v) : tr (cj (FormsAsCovers.Statement.params f)) v = conj (tr (FormsAsCovers.Statement.params f) v) := (map_multiset_sum conj _).symm
  obtain ⟨r1, r2⟩ := R k _ _ _ ha hb
  refine G L Θ hE (fun L' _ _ Θ' s => ?_) (Geo.persists (A := tr (FormsAsCovers.Statement.params f)) bA r1 (r2.imp (fun h => by simpa only [e] using h) fun ⟨t, h⟩ =>
    ⟨t, (ev_notMem f.S).mono fun v hv => ?_⟩))
  · have u := Geo.uncorrelated (Θ := Θ') bA fun α h => let ⟨_, _, _, hc, e⟩ := H α (h.transfer s); Geo.orth R ha na hc e
    have u1 := u 1
    have u2 := u (-I)
    simp only [one_mul, neg_mul, neg_re, I_mul_re, neg_neg] at u1 u2
    exact ⟨u1, u2⟩
  · rw [← e]
    refine (congrArg Multiset.sum (h v hv)).trans ?_
    rw [Multiset.sum_map_mul_right, Multiset.map_id']; rfl
end

open NumberField Filter RamanujanSelberg
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Descent

def AllOfHigh : Prop := ∀ {R : ∀ (E : Type) [Field E] [NumberField E], Sys E → Prop}, Descent.Pre R → Descent.Irs → ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M],
  4 * Module.finrank ℚ GaussianRationalField < Module.finrank ℚ M → AllRanksTemperedAE GaussianRationalField → (∀ S : Finset (Pl GaussianRationalField), ProductsExactOff S) →
  (∀ α β, R GaussianRationalField α → R GaussianRationalField β → R GaussianRationalField (ProductsFromTransfers.tn α (cj β))) → (∀ α, R GaussianRationalField α → IsWeaklyAutomorphic α) →
  (∀ S (f : Form GaussianRationalField) c, 3 ≤ f.n → Par f S c → R GaussianRationalField c) → ∀ (S : Finset (Pl GaussianRationalField)) (c : Sys GaussianRationalField), IsUnimodularCuspidalOff S c → R GaussianRationalField c

theorem exists_big : ∃ (M : Type) (_ : Field M) (_ : NumberField M), IsGalois ℚ M ∧ 4 * Module.finrank ℚ GaussianRationalField < Module.finrank ℚ M := by
  have c : @IsCyclotomicExtension {11} ℚ (CyclotomicField 11 ℚ) _ _ DivisionRing.toRatAlgebra := by
    convert CyclotomicField.isCyclotomicExtension 11 ℚ; exact Subsingleton.elim ..
  refine ⟨CyclotomicField 11 ℚ, inferInstance, inferInstance, @IsCyclotomicExtension.isGalois {11} ℚ _ _ _ _ c, ?_⟩
  have cy := FormsAsCovers.Close.cyclotomic
  have a := IsCyclotomicExtension.Rat.finrank 4 GaussianRationalField
  have b := IsCyclotomicExtension.Rat.finrank 11 (CyclotomicField 11 ℚ)
  exact lt_of_eq_of_lt (congrArg (4 * ·) a) (lt_of_lt_of_eq (by decide) b.symm)

theorem core (low : AllOfHigh) (U : ∀ (k : Type) [Field k] [NumberField k], Main.Unramified k) (pr : ∀ S : Finset (Pl GaussianRationalField), ProductsExactOff S)
    (ex : Descent.RationalInductionAndBaseChange) (geo : Descent.Geo) (pot : Descent.Potential) : Descent.Core := by
  refine ⟨Best.baseChange_of_C6 (ex GaussianRationalField).2, fun L _ _ Θ hE => ?_⟩
  have P := Descent.s_pre L Θ hE
  have aQ := s_lr ℚ (U ℚ)
  have ir := descent_irreducibility_of_unramified U ex
  have cone := Descent.s_cone Descent.s_lim s_null
  have wQ : ∀ γ : Sys ℚ, LanglandsGroupTheory.Represents Θ γ → IsWeaklyAutomorphic γ := fun γ h => Descent.s_patch s_tr (s_cmp s_refl aQ) aQ ir (Descent.s_near aQ cone ir) _ P γ h (pot L Θ hE γ h)
  have : IsGalois ℚ GaussianRationalField := @IsCyclotomicExtension.isGalois {4} ℚ GaussianRationalField _ _ _ FormsAsCovers.Close.cyclotomic
  have wK : ∀ α : Sys GaussianRationalField, LanglandsGroupTheory.Represents Θ α → IsWeaklyAutomorphic α := Descent.s_rise cone ir _ P wQ GaussianRationalField
  have high : ∀ S (f : Form GaussianRationalField) c, 3 ≤ f.n → Par f S c → LanglandsGroupTheory.Represents Θ c := fun T f d hn hf => by
    obtain ⟨E, hq⟩ := (s_eig GaussianRationalField).1 f T d hf
    refine (geoHigh Descent.s_rankin L Θ hE GaussianRationalField (U GaussianRationalField) (fun α h => ?_) _ hn (toReleaseK E) (geo _ hn _)).congr (T.eventually_cofinite_notMem.mono hq)
    obtain ⟨S, r, c, hc, e⟩ := (wK α h).fam
    refine ⟨S, r, c, fun i => ⟨hc i, ((Descent.s_part _ P).1 GaussianRationalField wK S _ (hc i)).2 α (∑ j ∈ Finset.univ.erase i, c j) h
      ((Descent.was GaussianRationalField).sum _ _ _ fun j _ => (hc j).wa) (S.eventually_cofinite_notMem.mono fun v hv => ?_)⟩, e⟩
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), e v hv, Finset.sum_apply]
  have hT : ∀ α β : Sys GaussianRationalField, LanglandsGroupTheory.Represents Θ α → LanglandsGroupTheory.Represents Θ β → LanglandsGroupTheory.Represents Θ (ProductsFromTransfers.tn α (cj β)) := fun α β a b => by
    obtain ⟨n, hn⟩ := (Descent.was GaussianRationalField).tm β (wK β b)
    have d : LanglandsGroupTheory.Represents Θ fun v => (β v).map (·⁻¹) := b.dual
    have d' : LanglandsGroupTheory.Represents Θ (cj β) := d.congr (hn.mono fun v hv => Multiset.map_congr rfl fun z hz => Complex.inv_eq_conj (hv.2 z hz))
    have t : LanglandsGroupTheory.Represents Θ fun v => tensor (α v) (cj β v) := a.tensor d'
    exact t.congr (.of_forall fun v => multiset_tensor_eq_ten _ _)
  obtain ⟨M, _, _, _, big⟩ := exists_big
  have all : ∀ S (c : Sys GaussianRationalField), IsUnimodularCuspidalOff S c → LanglandsGroupTheory.Represents Θ c := low P ir M big (unitModuli_of_unramified (U GaussianRationalField)) pr hT wK high
  refine ⟨wQ, fun n f => ?_, fun S c hc => ⟨(Descent.s_part _ P).2 ir wQ GaussianRationalField all S c hc, ((Descent.s_part _ P).1 ℚ wQ S c hc).1⟩⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · exact P.congr GaussianRationalField _ _ (P.sum GaussianRationalField 0 Fin.elim0 fun i => i.elim0) (.of_forall fun v => by simp [FormsAsCovers.Statement.params])
  · obtain ⟨g, hg⟩ := (s_eig GaussianRationalField).2 n hn (ofReleaseK f)
    exact all f.S _ ⟨⟨g, hg⟩, fun v hv => U GaussianRationalField g v _ (hg v hv)⟩

end UnramifiedPlaces.Rank
