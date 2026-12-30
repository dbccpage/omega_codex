import Gln.AutomorphicForms.UnramifiedPlaces.LowRank.RankAtMostTwo
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.UnderRamanujan.RationalAutomorphy

noncomputable section
namespace UnramifiedPlaces.Join

section
open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate Pointwise
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Descent
open GeneralLinearForms.Descent.Part (bt ta)
open GeneralLinearForms.ProductsFromTransfers (tn)
open UnramifiedPlaces.Rank (tr_mul Cus_empty_ch_of_Chr recip inner_le_mul_inner_of_eventually weaklyAutomorphic_tensor_of_cuspidal member exists_high)

variable {K : Type} [Field K] [NumberField K]

theorem exists_induced (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] (down : ∀ χ : Pl M → ℂ, Chr χ → IsWeaklyAutomorphic (inductionToRat (ch χ))) : ∃ χ : Pl M → ℂ, Chr χ ∧
    HasMeanInnerProduct (tr (inductionToRat (ch χ))) (tr (inductionToRat (ch χ))) 1 ∧ ∀ᶠ w in cofinite, (inductionToRat (ch χ) w).card = Module.finrank ℚ M := by
  obtain ⟨⟨χ, hχ⟩, hres, -⟩ := Descent.chi M
  have g1 : ∀ v : Pl M, Hk.gal (1 : Gal(M/ℚ)) v = v := fun v => HeightOneSpectrum.ext (one_smul _ _)
  have c1 : Chr χ := by simpa only [g1] using (hχ 1).1
  have n0 : ∀ v, χ v ≠ 0 := fun v h => by simpa [h] using (allFieldsUnramifiedCharacterRules_holds M).norm χ c1 v
  have A := auxiliary_assembly_step_holds M
  have b1 := bt (Cus_empty_ch_of_Chr c1).wa
  have wγ := down χ c1
  have wr : IsWeaklyAutomorphic (res M (inductionToRat (ch χ))) := (IsWeaklyAutomorphic.sum Finset.univ (fun σ : Gal(M/ℚ) => ch fun v => χ (Hk.gal σ v)) fun σ _ => (Cus_empty_ch_of_Chr (hχ σ).1).wa).congr
    (hres.mono fun v hv => by
      rw [hv, Finset.sum_apply]
      rfl)
  refine ⟨χ, c1, ?_, ?_⟩
  · have et : tr (res M (inductionToRat (ch χ))) =ᶠ[cofinite] tr (∑ σ : Gal(M/ℚ), ch fun v => χ (Hk.gal σ v)) := hres.mono fun v hv => by
      unfold tr
      rw [hv, Finset.sum_apply]
      rfl
    have o : ∀ σ : Gal(M/ℚ), HasMeanInnerProduct (tr (ch χ)) (tr (ch fun v => χ (Hk.gal σ v))) (if σ = 1 then 1 else 0) := fun σ => by
      have p := IsUnimodularCuspidalOff.ip A (Cus_empty_ch_of_Chr c1) (Cus_empty_ch_of_Chr (hχ σ).1)
      by_cases h : σ = 1
      · have q : EqOff ∅ (ch χ) (ch fun v => χ (Hk.gal σ v)) := fun v _ => by simp only [ch, h, g1]
        rw [if_pos q] at p
        rwa [if_pos h]
      · have q : ¬ EqOff ∅ (ch χ) (ch fun v => χ (Hk.gal σ v)) := fun x => (hχ σ).2 h 1 one_pos (.of_forall fun v => by
          have y : χ v = χ (Hk.gal σ v) := Multiset.singleton_inj.1 (x v (Finset.notMem_empty v))
          show (χ (Hk.gal σ v) / χ v) ^ 1 = 1
          rw [← y, div_self (n0 v), one_pow])
        rw [if_neg q] at p
        rwa [if_neg h]
    obtain ⟨n, hn⟩ := (waP ℚ _ _ wγ wγ).1
    have h2 := Pair.sum_r A Finset.univ (fun σ : Gal(M/ℚ) => tr (ch fun v => χ (Hk.gal σ v))) (fun σ => if σ = 1 then 1 else 0) b1
      fun σ _ => ⟨bt (Cus_empty_ch_of_Chr (hχ σ).1).wa, o σ⟩
    have h3 := Pair.congr A b1 (bt wr) .rfl et (recip b1 (bt wr) hn)
    rw [match_tr_sum] at h3
    have h4 : (n : ℂ) = 1 := (Pair.unique h3 h2).trans (by simp)
    rwa [h4] at hn
  · obtain ⟨n, hn⟩ := (was ℚ).tm _ wγ
    obtain ⟨v, -, h1, h2⟩ := ((degs M).inf.and_eventually (((degs M).up _ hn).and hres)).exists
    have k := congrArg Multiset.card (h2 (ch χ))
    rw [res, Multiset.card_map, h1.1, Multiset.card_sum] at k
    have k' : n = Nat.card Gal(M/ℚ) := by simpa [ch] using k
    exact hn.mono fun w hw => hw.1.trans (k'.trans (IsGalois.card_aut_eq_finrank ℚ M))

theorem exists_small [UnderRamanujan.RamH] {R : ∀ (E : Type) [Field E] [NumberField E], Sys E → Prop} (P : Pre_s R) (ir : UnderRamanujan.WeakAutomorphyResIndRules K) (wQ : ∀ γ, R ℚ γ → IsWeaklyAutomorphic γ)
    (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (big : 4 * Module.finrank ℚ K < Module.finrank ℚ M) :
    ∃ (s : Sys K) (m N : ℕ), R K s ∧ HasMeanInnerProduct (tr s) (tr s) N ∧ (∀ᶠ v in cofinite, (s v).card = m) ∧ 4 * N < m := by
  have rχ : ∀ χ : Pl M → ℂ, Chr χ → R ℚ (inductionToRat (ch χ)) := fun χ c1 =>
    P.induce M _ (P.congr M _ _ (P.twist M _ χ (P.restrict M _ P.one) c1) (.of_forall fun v => by simp [tw, res, SatakeSystemBackground.one, ch]))
  obtain ⟨χ, c1, h1, hm⟩ := exists_induced M fun χ c => wQ _ (rχ χ c)
  have rγ := rχ χ c1
  have wγ := wQ _ rγ
  clear rχ
  generalize inductionToRat (ch χ) = γ at h1 hm rγ wγ
  have ws := ir.up _ wγ
  have wi := ir.down _ ws
  obtain ⟨N, hN⟩ := (waP ℚ _ _ wi wγ).1
  have le : N ≤ Module.finrank ℚ K * 1 := inner_le_mul_inner_of_eventually (bt wi) (bt wγ) (bt wγ) hN (by rwa [Nat.cast_one]) (.of_forall fun v => by
    obtain ⟨m, hm, -, e⟩ := ir.pow v 1
    have e1 : tr (IR K γ) v = m * tr γ v := by simpa [FunctorialLifts₂.ps, tr] using e γ
    refine ⟨m, by exact_mod_cast hm, ?_⟩
    rw [show tr (inductionToRat (res K γ)) v = _ from e1, ofReal_natCast, mul_assoc])
  refine ⟨res K γ, Module.finrank ℚ M, N, P.restrict K _ rγ, recip (bt ws) (bt ws) hN, ((degs K).up _ hm).mono fun v hv => ?_, by omega⟩
  rw [res, Multiset.card_map]
  exact hv

theorem all_of_high [UnderRamanujan.RamH] {R : ∀ (E : Type) [Field E] [NumberField E], Sys E → Prop} (P : Pre_s R) (ir : UnderRamanujan.WeakAutomorphyResIndRules K) (wQ : ∀ γ, R ℚ γ → IsWeaklyAutomorphic γ)
    (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (big : 4 * Module.finrank ℚ K < Module.finrank ℚ M) (pr : ∀ S : Finset (Pl K), ProductsExactOff S)
    (hT : ∀ α β, R K α → R K β → R K (tn α (cj β))) (ds : ∀ α, R K α → IsWeaklyAutomorphic α)
    (high : ∀ S (f : Form K) c, 3 ≤ f.n → Par f S c → R K c) (S : Finset (Pl K)) (c : Sys K) (hc : IsUnimodularCuspidalOff S c) : R K c := by
  obtain ⟨f, hf⟩ := hc.1
  rcases le_or_gt 3 f.n with h3 | h3
  · exact high S f c h3 hf
  obtain ⟨s, m, N, rs, hs, hm, lt⟩ := exists_small P ir wQ M big
  have wp := weaklyAutomorphic_tensor_of_cuspidal (UnderRamanujan.fl K) pr hc (ds s rs)
  obtain ⟨T, r, d, hd, e⟩ := wp.fam
  choose g hg using fun i => (hd i).1
  obtain ⟨i, hi⟩ := exists_high hc hf h3 (ds s rs) hs hm lt wp hd e hg
  have rα := hT _ _ (high T (g i) _ hi (hg i)) rs
  obtain ⟨n, hn⟩ := member hd e i
  have nz : ¬ HasMeanInnerProduct (tr c) (tr (tn (d i) (cj s))) 0 := fun z => by
    have q : (fun v => tr (tn c s) v * conj (tr (d i) v)) = fun v => tr c v * conj (tr (tn (d i) (cj s)) v) := funext fun v => by
      rw [tr_mul c s, Uniq.trace_tensor_conj, map_mul, conj_conj]
      ring
    rw [HasMeanInnerProduct, q] at hn
    have y := Pair.unique z hn
    have y' : 0 = 1 + n := by exact_mod_cast y
    omega
  obtain ⟨δ, w, e'⟩ := Descent.mem K S c _ hc (ds _ rα) nz
  exact ((Descent.s_part_s R P).1 K ds S c hc).2 _ δ rα w e'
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

theorem exists_big : ∃ (M : Type) (_ : Field M) (_ : NumberField M), IsGalois ℚ M ∧ 4 * Module.finrank ℚ GaussianRationalField < Module.finrank ℚ M := by
  have c : @IsCyclotomicExtension {11} ℚ (CyclotomicField 11 ℚ) _ _ DivisionRing.toRatAlgebra := by
    convert CyclotomicField.isCyclotomicExtension 11 ℚ; exact Subsingleton.elim ..
  refine ⟨CyclotomicField 11 ℚ, inferInstance, inferInstance, @IsCyclotomicExtension.isGalois {11} ℚ _ _ _ _ c, ?_⟩
  have cy := FormsAsCovers.Close.cyclotomic
  have a := IsCyclotomicExtension.Rat.finrank 4 GaussianRationalField
  have b := IsCyclotomicExtension.Rat.finrank 11 (CyclotomicField 11 ℚ)
  exact lt_of_eq_of_lt (congrArg (4 * ·) a) (lt_of_lt_of_eq (by decide) b.symm)

theorem _root_.UnramifiedPlaces.coreQ (ram : ∀ n, RamanujanBound.Statement.Ramanujan n) (pre : Descent.St_pre) (aut : NoTransfers.AutomorphyOverRat) (pr : ∀ S : Finset (Pl GaussianRationalField), ProductsExactOff S)
    (wi : WeakInduction ℚ GaussianRationalField) (wb : WeakBaseChange ℚ GaussianRationalField) (ti : HalfIntegralAtInfinity GaussianRationalField) (hG : A.Geo) : UnderRamanujan.RationalParameterCorrespondence := by
  have : UnderRamanujan.RamH := ⟨ram⟩
  have cy := FormsAsCovers.Close.cyclotomic
  have I2 : AutomorphicGLn.Statement.IsImaginaryQuadratic GaussianRationalField := FormsAsCovers.Close.isImaginaryQuadratic
  have : IsTotallyComplex GaussianRationalField := IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) GaussianRationalField (by norm_num)
  have geo : Descent.Geo := fun n hn f => hG GaussianRationalField n f hn (allowedExponents_of_halfIntegral GaussianRationalField I2.degree ti n (by omega) f)
  intro L _ _ Θ hE
  have I := UnderRamanujan.ir0 wi wb
  have Q := pre L Θ hE
  have P : Pre_s fun _ _ _ => LanglandsGroupTheory.Represents Θ := ⟨Q.level, Q.one, Q.congr, Q.sum, Q.twist, Q.induce, Q.restrict⟩
  have wQ := aut L Θ hE
  have : IsGalois ℚ GaussianRationalField := @IsCyclotomicExtension.isGalois {4} ℚ GaussianRationalField _ _ _ FormsAsCovers.Close.cyclotomic
  have wK : ∀ α : Sys GaussianRationalField, LanglandsGroupTheory.Represents Θ α → IsWeaklyAutomorphic α := UnderRamanujan.rise_at (Descent.s_cone Descent.s_lim s_null) I P wQ
  have high : ∀ S (f : Form GaussianRationalField) c, 3 ≤ f.n → Par f S c → LanglandsGroupTheory.Represents Θ c := fun T f d hn hf => by
    obtain ⟨E, hq⟩ := (s_eig GaussianRationalField).1 f T d hf
    refine (geoHigh Descent.s_rankin L Θ hE GaussianRationalField (UnderRamanujan.unr GaussianRationalField) (fun α h => ?_) _ hn (toReleaseK E) (geo _ hn _)).congr (T.eventually_cofinite_notMem.mono hq)
    obtain ⟨S, r, c, hc, e⟩ := (wK α h).fam
    refine ⟨S, r, c, fun i => ⟨hc i, ((Descent.s_part_s _ P).1 GaussianRationalField wK S _ (hc i)).2 α (∑ j ∈ Finset.univ.erase i, c j) h
      ((Descent.was GaussianRationalField).sum _ _ _ fun j _ => (hc j).wa) (S.eventually_cofinite_notMem.mono fun v hv => ?_)⟩, e⟩
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), e v hv, Finset.sum_apply]
  have hT : ∀ α β : Sys GaussianRationalField, LanglandsGroupTheory.Represents Θ α → LanglandsGroupTheory.Represents Θ β → LanglandsGroupTheory.Represents Θ (ProductsFromTransfers.tn α (cj β)) := fun α β a b => by
    obtain ⟨n, hn⟩ := (Descent.was GaussianRationalField).tm β (wK β b)
    have d : LanglandsGroupTheory.Represents Θ fun v => (β v).map (·⁻¹) := b.dual
    have d' : LanglandsGroupTheory.Represents Θ (cj β) := d.congr (hn.mono fun v hv => Multiset.map_congr rfl fun z hz => Complex.inv_eq_conj (hv.2 z hz))
    have t : LanglandsGroupTheory.Represents Θ fun v => tensor (α v) (cj β v) := a.tensor d'
    exact t.congr (.of_forall fun v => multiset_tensor_eq_ten _ _)
  obtain ⟨M, _, _, _, big⟩ := exists_big
  exact ⟨wQ, UnderRamanujan.part_at I P wQ (all_of_high P I wQ M big pr hT wK high)⟩

end UnramifiedPlaces.Join

namespace GeneralLinearForms.UnderRamanujan
open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top GeneralLinearForms.Link
open GeneralLinearForms.Descent hiding auxiliary_assembly_step_holds degs was indM waP spl unr fl frame4

theorem _root_.UnramifiedPlaces.automorphy_rat_of_potential [RamH] (pre : St_pre) (wi : ∀ (K : Type) [Field K] [NumberField K], WeakInduction ℚ K)
    (bc : ∀ (K : Type) [Field K] [NumberField K], AdelicTransferComparison.UnramifiedBaseChangeTransfer ℚ K) (pot : Potential) : NoTransfers.AutomorphyOverRat := fun L _ _ Θ hE γ h =>
  have aQ := s_lr ℚ (unr ℚ)
  have ir : Irs := fun K _ _ => inverseRootRules_of_weakInduction₂ (wi K) (bc K)
  s_patch s_tr (s_cmp s_refl aQ) aQ ir (s_near aQ (s_cone s_lim s_null) ir) _ (pre L Θ hE) γ h (pot L Θ hE γ h)

end GeneralLinearForms.UnderRamanujan
