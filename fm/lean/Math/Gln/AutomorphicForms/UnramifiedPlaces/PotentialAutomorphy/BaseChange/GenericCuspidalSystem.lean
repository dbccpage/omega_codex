import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BaseChange.LocalInequalities
import Gln.AutomorphicForms.UnramifiedPlaces.LowRank.RankAtMostTwo
import Gln.AutomorphicForms.UnramifiedPlaces.LowRank.UnramifiedModuliOne

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspidalSystemBaseChange
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Descent
open GeneralLinearForms.Local (lr LocalRootRules)
open GeneralLinearForms.Descent.Part (bt ta)

variable {K : Type} [Field K] [NumberField K]

theorem localRoots_eq_of_cuspidal₂ (A : LocalRootRules K) {S : Finset (Pl K)} {c : Sys K} (hc : IsUnimodularCuspidalOff S c) {w : Pl K} (hw : w ∉ S) : lr c w = c w := by
  obtain ⟨f, hf⟩ := hc.1
  have s : ∀ x ∉ S, RealIsobaricSum.HasIsobaricSatakeParameters ⟨1, fun _ => f, 0⟩ x (c x) := fun x hx => ⟨fun _ => c x, fun _ => hf x hx, by simp⟩
  exact (A.sat ⟨1, fun _ => f, 0⟩ c ⟨fun _ => rfl, (ev_notMem S).mono s⟩).2 w _ (s w hw)

theorem neg_mem_inertRoots_of_mem {c : Sys ℚ} {w : Pl ℚ} (iw : Inert K w) {z : ℂ} (hz : z ∈ c w) : -z ∈ IR K c w := by
  choose T _ hT using (degs K).fib
  obtain ⟨v, hv, f2⟩ := iw
  have u := (hv v).2 rfl
  rw [IR, inductionToRat_eq_sum_nthRoots hT, Multiset.mem_sum]
  refine ⟨v, (hT w v).2 u, Multiset.mem_bind.2 ⟨z ^ 2, ?_, ?_⟩⟩
  · rw [res, u, f2]
    exact Multiset.mem_map.2 ⟨z, hz, rfl⟩
  · rw [f2]
    exact (Polynomial.mem_nthRoots two_pos).2 (neg_sq z)

theorem irr_inert (U : Unr) (ex : ExFin) (le : Module.finrank ℚ K ≤ 2) {w : Pl ℚ} {S : Finset (Pl ℚ)} {c : Sys ℚ} (iw : Inert K w) (hw : w ∉ S)
    (hc : IsUnimodularCuspidalOff S c) (g : Gen 2 (c w)) : Irr (res K c) := by
  have I := ex.1 K
  have A := Local.s_lr ℚ (U ℚ)
  have M := auxiliary_assembly_step_holds ℚ
  obtain ⟨f, hf⟩ := hc.1
  have bc := bt hc.wa
  have cc := ((was ℚ).cuspCondition₂ S c hc).2
  have wr := I.up c hc.wa
  have wα : IsWeaklyAutomorphic (IR K c) := I.down _ wr
  have rc : ∀ {m : ℂ}, HasMeanInnerProduct (tr c) (tr (IR K c)) m → HasMeanInnerProduct (tr (res K c)) (tr (res K c)) (conj m) := fun h => UnramifiedPlaces.Rank.recip (bt wr) (bt wr) (Pair.symm M h)
  have n0 : ¬ HasMeanInnerProduct (tr c) (tr (IR K c)) 0 := fun h => by
    have z := Part.zero wr (by simpa only [map_zero] using rc h)
    obtain ⟨v, -, h1, h2⟩ := ((degs K).inf.and_eventually (Filter.Eventually.and z ((degs K).up _ (ev_notMem S)))).exists
    have h3 : c (v.under (𝓞 ℚ)) = 0 := Multiset.map_eq_zero.1 h1
    have h4 := (hf _ h2).1
    rw [h3, Multiset.card_zero] at h4
    exact f.pos.ne h4
  obtain ⟨δ, wδ, e⟩ := Descent.mem ℚ S c _ hc wα n0
  by_cases h0 : HasMeanInnerProduct (tr c) (tr δ) 0
  · have x := rc (Pair.congr M bc (Pair.bd_add bc (bt wδ)) .rfl (ta e).symm (Pair.add_r M bc bc (bt wδ) cc h0))
    rw [add_zero, map_one] at x
    exact x
  exfalso
  obtain ⟨δ', wδ', e'⟩ := Descent.mem ℚ S c _ hc wδ h0
  have l := I.loc S 1 (fun _ => c) c (fun _ => hc) (fun v _ => by simp) w hw
  rw [A.congr _ _ e, A.add.2 _ _ hc.wa wδ, A.congr _ _ e', A.add.2 _ _ hc.wa wδ', Pi.add_apply, Pi.add_apply, localRoots_eq_of_cuspidal₂ A hc hw] at l
  obtain ⟨m, hm, -, p⟩ := I.pow w 0
  have t := third_zero l.symm (hm.trans le) (p c)
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (f.pos.trans_eq (hf w hw).1.symm)
  have y := neg_mem_inertRoots_of_mem iw hz
  rw [t, Multiset.mem_add, or_self] at y
  refine gen_neg g (fun z0 => ?_) hz y
  have n := hc.2 w hw z hz
  rw [z0, norm_zero] at n
  exact zero_ne_one n

theorem finrank_gaussian_field_le_two : Module.finrank ℚ GaussianRationalField ≤ 2 := by
  have cy := FormsAsCovers.Close.cyclotomic
  have a := IsCyclotomicExtension.Rat.finrank 4 GaussianRationalField
  exact le_of_eq_of_le a (by decide)

theorem irreducible_res_gaussian_of_generic (U : Unr) (ex : ExFin) {w : Pl ℚ} {S : Finset (Pl ℚ)} {c : Sys ℚ} (iw : Inert GaussianRationalField w) (hw : w ∉ S) (hc : IsUnimodularCuspidalOff S c) (g : Gen 2 (c w)) :
    Irr (res GaussianRationalField c) := irr_inert (K := GaussianRationalField) U ex finrank_gaussian_field_le_two iw hw hc g

theorem deg_le (v : Pl K) : v.asIdeal.inertiaDeg (𝓞 ℚ) ≤ Module.finrank ℚ K := by
  obtain ⟨T, -, hT⟩ := (degs K).fib (v.under (𝓞 ℚ))
  have := v.isPrime
  rw [← RootPowerSums.sum_ramificationIdx_mul_inertiaDeg₂ hT]
  exact (Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos _ _)).trans
    (Finset.single_le_sum (f := fun w : Pl K => w.asIdeal.ramificationIdx (𝓞 ℚ) * w.asIdeal.inertiaDeg (𝓞 ℚ)) (fun _ _ => Nat.zero_le _) ((hT v).2 rfl))

theorem cuspidal_res_of_irreducible (U : Unr) (ex : ExFin) {S : Finset (Pl ℚ)} {S' : Finset (Pl K)} (o : Over S S') {c : Sys ℚ} (hc : IsUnimodularCuspidalOff S c) (ic : Irr (res K c)) :
    IsUnimodularCuspidalOff S' (res K c) := by
  obtain ⟨f, hf⟩ := hc.1
  obtain ⟨Y, rk, u, s⟩ := (ex.2 K).2 f ((ev_notMem S).mono fun v hv => ⟨_, hf v hv⟩)
  have u' : ∀ i, Y.x i = 0 := u
  have h : ∀ v : Pl K, ∃ b : Fin Y.r → Multiset ℂ, v ∉ S' → (∀ i, Sat v (Y.f i).φ (b i)) ∧ res K c v = ∑ i, b i := fun v => by
    by_cases hv : v ∈ S'
    · exact ⟨0, fun x => (x hv).elim⟩
    · obtain ⟨b, h1, h2⟩ := s v _ (hf _ fun x => hv ((o v).2 x))
      refine ⟨b, fun _ => ⟨h1, h2.trans (Finset.sum_congr rfl fun i _ => ?_)⟩⟩
      simp [u' i]
  choose b hb using h
  have hd : ∀ i, IsUnimodularCuspidalOff S' (fun v => b v i) := fun i => ⟨⟨Y.f i, fun v hv => (hb v hv).1 i⟩, fun v hv => U K (Y.f i) v _ ((hb v hv).1 i)⟩
  have r1 : Y.r ≤ 1 := UnramifiedPlaces.Rank.count (d := fun i v => b v i) hd (fun v hv => (hb v hv).2) ((ex.1 K).up c hc.wa) (a := 1) (by rw [Nat.cast_one]; exact ic)
  have sub : Subsingleton (Fin Y.r) := Fin.subsingleton_iff_le_one.2 r1
  obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun i => (Y.f i).n) (f.pos.trans_eq rk.symm).ne'
  have e : ∀ v ∉ S', res K c v = b v i := fun v hv => (hb v hv).2.trans (Fintype.sum_subsingleton _ i)
  refine ⟨⟨Y.f i, fun v hv => ?_⟩, fun v hv => ?_⟩
  · rw [e v hv]
    exact (hb v hv).1 i
  · rw [e v hv]
    exact (hd i).2 v hv

theorem exists_cuspidal_res_and_generic (U : Unr) (ex : ExFin) (E : Type) [Field E] [NumberField E] {N h : ℕ} (le : Module.finrank ℚ E ≤ N) {w : Pl ℚ} {S : Finset (Pl ℚ)} {c : Sys ℚ}
    (hw : w ∉ S) (hc : IsUnimodularCuspidalOff S c) (ic : Irr (res E c)) (g : Gen (N * h) (c w)) : ∃ S', IsUnimodularCuspidalOff S' (res E c) ∧ ∃ v ∉ S', Gen h (res E c v) := by
  have nt := Main.Top.numberFieldPlaces_aux_holds ℚ E
  obtain ⟨S', o⟩ := nt.1 S
  obtain ⟨v, rfl⟩ := nt.2.1 w
  exact ⟨S', cuspidal_res_of_irreducible U ex o hc ic, v, fun x => hw ((o v).1 x), gen_pow (nt.2.2 v).1 (gen_mono g (Nat.mul_le_mul_right h ((deg_le v).trans le)))⟩

theorem sq_le_norm {φ ψ : Pl K → ℂ} (bφ : Bd φ) (bψ : Bd ψ) (h1 : HasMeanInnerProduct φ φ 1) {k m : ℕ} (hk : HasMeanInnerProduct φ ψ k) (hm : HasMeanInnerProduct ψ ψ m) : k ^ 2 ≤ m := by
  have M := auxiliary_assembly_step_holds K
  have b := Pair.bd_smul (k : ℂ) bφ
  have bw := Pair.bd_sub bψ b
  have hw := Pair.sub_l M bψ b bw (Pair.sub_r M bψ bψ b hm (Pair.smul_r M (k : ℂ) (Pair.symm M hk)))
    (Pair.sub_r M b bψ b (Pair.smul_l M (k : ℂ) hk) (Pair.smul_l M (k : ℂ) (Pair.smul_r M (k : ℂ) h1)))
  have z : HasDirichletMean₂ (fun _ : Pl K => (0 : ℂ)) 0 := hasDirichletMean_zero_of_eventually_zero (.of_forall fun _ => rfl)
  have l := M.le _ _ _ _ (Pair.bd_const 0) (Pair.bounded_mul_conj bw bw) (.of_forall fun v => by rw [re_sq]; exact sq_nonneg _) z hw
  rw [cs_value, zero_re, sub_nonneg] at l
  exact_mod_cast l

section
variable {R : Cls} (P : Pre R) (A : AllAlg R) (I : InductionRestrictionRules K)
include P A I

theorem norm_res {γ : Sys ℚ} (rγ : R ℚ γ) {a b : ℕ} (ha : HasMeanInnerProduct (tr (res K γ)) (tr (res K γ)) a) (hb : HasMeanInnerProduct (tr γ) (tr γ) b) : a ≤ Module.finrank ℚ K * b := by
  have rs := P.restrict K _ rγ
  have ri := P.induce K _ rs
  have bγ := (auxiliary_assembly_step_holds ℚ).tm _ ((A ℚ).tm _ rγ)
  have bs := (auxiliary_assembly_step_holds K).tm _ ((A K).tm _ rs)
  obtain ⟨k, hk⟩ := (A ℚ).ip _ _ ri rγ
  have u := Pair.unique ha (UnramifiedPlaces.Rank.recip bs bs hk)
  obtain rfl : a = k := by exact_mod_cast u
  refine UnramifiedPlaces.Rank.inner_le_mul_inner_of_eventually ((auxiliary_assembly_step_holds ℚ).tm _ ((A ℚ).tm _ ri)) bγ bγ hk hb (.of_forall fun v => ?_)
  obtain ⟨m, hm, -, e⟩ := I.pow v 1
  have e1 : tr (IR K γ) v = m * tr γ v := by simpa [FunctorialLifts₂.ps, tr] using e γ
  refine ⟨m, by exact_mod_cast hm, ?_⟩
  rw [show tr (inductionToRat (res K γ)) v = _ from e1, ofReal_natCast, mul_assoc]

theorem norm_res_ind {ρ : Sys K} (rρ : R K ρ) (iρ : Irr ρ) {m : ℕ} (hm : HasMeanInnerProduct (tr (res K (inductionToRat ρ))) (tr (res K (inductionToRat ρ))) m) : m ≤ Module.finrank ℚ K ^ 2 := by
  have ri := P.induce K _ rρ
  have bρ := (auxiliary_assembly_step_holds K).tm _ ((A K).tm _ rρ)
  have bs := (auxiliary_assembly_step_holds K).tm _ ((A K).tm _ (P.restrict K _ ri))
  obtain ⟨k, hk⟩ := (A ℚ).ip _ _ ri ri
  exact norm_le (sq_le_norm bρ bs iρ (UnramifiedPlaces.Rank.recip bρ bs hk) hm) (norm_res P A I ri hm hk)
end

theorem det_res_eq_res_det (γ : Sys ℚ) : dt (res K γ) = res K (dt γ) := funext fun _ => prod_pow _ _

end UnramifiedPlaces.PotentialAutomorphy.CuspidalSystemBaseChange
