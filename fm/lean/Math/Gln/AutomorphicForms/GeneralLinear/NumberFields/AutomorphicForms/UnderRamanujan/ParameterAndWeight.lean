import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.UnderRamanujan.Hypothesis
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Exponents
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Shifts
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.UnitarySatakeParameter
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.EulerFactorTraces
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.DeterminantTwist
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Weight

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.UnderRamanujan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)

structure Frame0 : Type 1 where
  Z : Type
  [grp : Group Z]
  [top : TopologicalSpace Z]
attribute [instance] Frame0.grp Frame0.top
structure Frame4 : Type 1 extends Frame0 where
  IsFrobenius : Nat.Primes → Z → Prop
  ι : WeilReal →ₜ* Z
  Fr : Nat.Primes → Z
  frob : ∀ p, IsFrobenius p (Fr p)
  completes : ∀ {d : ℕ} (π : Param Z d), ∃ μ, HasShifts (fun w => (π (ι w)).val.trace) μ ∧
    Nonempty (Completion (fun p => (π (Fr p)).val.charpoly.roots) μ)
  RepK : ∀ (E : Type) [Field E] [NumberField E], (Pl E → Multiset ℂ) → Prop
  repQ : ∀ γ, RepK ℚ γ ↔ IsWeaklyAutomorphic γ
  level : ∀ (E : Type) [Field E] [NumberField E], Level E (RepK E)
  congrK : ∀ (E : Type) [Field E] [NumberField E] α β, RepK E α → (∀ᶠ v in cofinite, α v = β v) → RepK E β
  tensorK : ∀ (E : Type) [Field E] [NumberField E] α β, RepK E α → RepK E β → RepK E fun v => tensor (α v) (β v)
  dualK : ∀ (E : Type) [Field E] [NumberField E] α, RepK E α → RepK E fun v => (α v).map (·⁻¹)
  induce : ∀ (E : Type) [Field E] [NumberField E] α (γ : Pl ℚ → Multiset ℂ), RepK E α → (∀ᶠ p : Nat.Primes in cofinite, ∀ w : Pl ℚ, ((p : ℕ) : 𝓞 ℚ) ∈ w.asIdeal → 0 ∉ γ w ∧
    ∀ T : Finset (Pl E), (∀ v, v ∈ T ↔ ((p : ℕ) : 𝓞 E) ∈ v.asIdeal) → ∀ x : ℂ, ((γ w).map fun z => 1 - z * x).prod = ∏ v ∈ T, ((α v).map fun z => 1 - z * x ^ primeDegreeK v).prod) → RepK ℚ γ
  restrict : ∀ (E : Type) [Field E] [NumberField E] α (γ : Pl ℚ → Multiset ℂ), RepK ℚ γ → (∀ᶠ p : Nat.Primes in cofinite, ∀ w : Pl ℚ, ((p : ℕ) : 𝓞 ℚ) ∈ w.asIdeal →
    ∀ v : Pl E, ((p : ℕ) : 𝓞 E) ∈ v.asIdeal → α v = (γ w).map (· ^ primeDegreeK v)) → RepK E α
  character : ∀ (E : Type) [Field E] [NumberField E] (χ : IdeleClassGroup (𝓞 E) E →ₜ* Circle), RepK E fun v => {charAt v χ}
  tg : IsTopologicalGroup Z
  dense : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (γ : Z →ₜ* G) (C : Set G), IsClosed C →
    (∀ᶠ p : Nat.Primes in cofinite, ∀ θ, IsFrobenius p θ → γ θ ∈ C) → ∀ z, γ z ∈ C
  sub : ∀ (E : Type) [Field E] [NumberField E], Subgroup Z
  indexK : ∀ (E : Type) [Field E] [NumberField E], (sub E).index = Module.finrank ℚ E
  Frob : ∀ (E : Type) [Field E] [NumberField E], Pl E → sub E → Prop
  exK : ∀ (E : Type) [Field E] [NumberField E], ∀ᶠ v in cofinite, ∃ u, Frob E v u
  repIff : ∀ (E : Type) [Field E] [NumberField E] α, RepK E α ↔ ∃ (d : ℕ) (ρ : Param (sub E) d), HasEig (Frob E) ρ α
  conj_mem : ∀ (E : Type) [Field E] [NumberField E] g u, g * ι (toWeil u) * g⁻¹ ∈ sub E
  induced : ∀ (E : Type) [Field E] [NumberField E] (d : ℕ) (ρ : Param (sub E) d) α, HasEig (Frob E) ρ α → ∃ (e : ℕ) (σ : Param Z e),
    (∀ z, (σ z).val.charpoly.roots.sum = inducedClassFunction (fun u => (ρ u).val.charpoly.roots.sum) z) ∧ ∀ᶠ p : Nat.Primes in cofinite, ∀ θ, IsFrobenius p θ →
      ∀ T : Finset (Pl E), (∀ v, v ∈ T ↔ ((p : ℕ) : 𝓞 E) ∈ v.asIdeal) → ∀ x : ℂ,
        ((σ θ).val.charpoly.roots.map fun z => 1 - z * x).prod = ∏ v ∈ T, ((α v).map fun z => 1 - z * x ^ primeDegreeK v).prod
  prime : ∀ᶠ p : Nat.Primes in cofinite, ∀ θ, IsFrobenius p θ →
    ∃ v : Pl ℚ, ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal ∧ ∃ u : sub ℚ, u.val = θ ^ primeDegree v ∧ Frob ℚ v u

def Frame4.w (F : Frame4) (ζ : ℂ) : F.Z := F.ι (toWeil (expUnit₃ ζ))
theorem w_add (F : Frame4) (ζ ζ') : F.w (ζ + ζ') = F.w ζ * F.w ζ' := by
  rw [Frame4.w, Frame4.w, Frame4.w, ← map_mul, ← map_mul]; congr 2; exact Units.ext (exp_add _ _)
theorem w_pow (F : Frame4) (ζ) (j : ℕ) : F.w (j * ζ) = F.w ζ ^ j := by
  rw [Frame4.w, Frame4.w, ← map_pow, ← map_pow]; congr 2; exact Units.ext (exp_nat_mul _ _)
theorem w_cont (F : Frame4) : Continuous F.w :=
  F.ι.continuous.comp (toWeil.continuous.comp (Units.continuous_iff.2 ⟨continuous_exp, continuous_exp.inv₀ exp_ne_zero⟩))
theorem ex_pow (z ζ : ℂ) (j : ℕ) : ex z (j * ζ) = ex z ζ ^ j := by
    rw [ex, ex, ← exp_nat_mul]; congr 1
    simp only [mul_re, mul_im, natCast_re, natCast_im]; push_cast; ring
theorem ex_dense' (X : Type) [Finite X] (σ : X → ℂ) (hσ : Function.Injective σ) : Dense {ζ | Function.Injective fun τ => ex (σ τ) ζ} :=
  (dense_iInter_of_isOpen (f := fun p : {p : X × X // p.1 ≠ p.2} => {ζ | ex (σ p.1.1) ζ = ex (σ p.1.2) ζ}ᶜ)
    (fun _ => (isClosed_eq (ex_cont _) (ex_cont _)).isOpen_compl) fun p => ex_dense (hσ.ne p.2)).mono
      fun _ h a b e => by
        by_contra ne
        exact Set.mem_iInter.1 h ⟨(a, b), ne⟩ e

section
variable (F : Frame4) (K : Type) [Field K] [NumberField K]
def AtInfinity : Prop := ∃ b : F.Z ⧸ F.sub K ≃ (K →+* ℂ), ∀ (d : ℕ) (ρ : Param (F.sub K) d) α L, HasEig (F.Frob K) ρ α → HasIsobaricInfinitesimalCharacter₂ α L →
  ∀ (g : F.Z) (ζ : ℂ) (x : F.sub K), x.val = g⁻¹ * F.ι (toWeil (expUnit₃ ζ)) * g → (ρ x).val.charpoly.roots = (L (b g)).map (ex · ζ)
end
def Den : Prop := ∀ (F : Frame4) (r : ℕ) (d : Fin r → ℕ) (ρ : ∀ i, Param F.Z (d i)) (e : ℕ) (σ : Param F.Z e) (m : ℕ), 0 < m →
  (∀ᶠ p : Nat.Primes in cofinite, ∀ θ, F.IsFrobenius p θ → (σ θ ^ m).val.trace = ∑ i, (ρ i θ ^ m).val.trace) → ∀ ζ, (σ (F.w ζ)).val.trace = ∑ i, (ρ i (F.w ζ)).val.trace
def RationalParameterArchimedeanTrace : Prop := ∀ (F : Frame4) (e : ℕ) (σ : Param F.Z e) (γ : Sys ℚ) L τ, IsWeaklyAutomorphic γ → HasIsobaricInfinitesimalCharacter₂ γ L →
  (∀ᶠ p : Nat.Primes in cofinite, ∀ θ, F.IsFrobenius p θ → ∀ v : Pl ℚ, ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal → (σ θ).val.trace = tr γ v) → ∀ ζ, (σ (F.w ζ)).val.trace = tx (L τ) ζ
def InducedParameterArchimedeanTrace : Prop := ∀ (F : Frame4) (K : Type) [Field K] [NumberField K], WeakInduction ℚ K → ∀ (d : ℕ) (ρ : Param (F.sub K) d) α L, HasEig (F.Frob K) ρ α → HasIsobaricInfinitesimalCharacter₂ α L →
  ∀ ζ, inducedClassFunction (fun u => (ρ u).val.trace) (F.w ζ) = ∑ τ, tx (L τ) ζ

theorem auxiliary_parameter_step_holds : Mns := dirichletMeanRulesImplication_holds s_chr
theorem degs : Degs := s_deg auxiliary_parameter_step_holds
theorem was : Was := cuspidalSumRulesImplication_holds auxiliary_parameter_step_holds s_chr
theorem indM : InducedDirichletMeans := inducedMeansImplication_holds auxiliary_parameter_step_holds degs
theorem waP : WaP := distinctTwistsImplication_holds auxiliary_parameter_step_holds s_chr was
theorem spl : TemperedAndSplit := s_split s_uni auxiliary_parameter_step_holds degs s_dec.2 (s_ad s_dec.1 s_dec.2) (s_abel auxiliary_parameter_step_holds degs)

theorem ring (F : Frame4) (K : Type) [Field K] [NumberField K] : LanglandsGroupStatements.Ring (F.RepK K) := by
  have dg := degs
  have chr := s_chr
  have im := indM
  have d := dg K
  have tm := fun α h => (spl K _ (F.level K) α h).1
  have htn : ∀ α β, F.RepK K α → F.RepK K β → F.RepK K (ProductsFromTransfers.tn α β) := fun α β a b =>
    F.congrK K _ _ (F.tensorK K α β a b) (.of_forall fun v => multiset_tensor_eq_ten _ _)
  refine ⟨tm, F.congrK K, htn, fun α a => ?_, fun α e a he => ?_, fun α a => ?_, fun γ h => ?_, fun α h => (spl K _ (F.level K) α h).2⟩
  · obtain ⟨n, hn⟩ := tm α a
    exact F.congrK K _ _ (F.dualK K α a) (hn.mono fun v hv => Multiset.map_congr rfl fun z hz => Complex.inv_eq_conj (hv.2 z hz))
  · obtain ⟨χ, hχ⟩ := (chr K).idele e he
    refine F.congrK K _ _ (htn _ _ a (F.character K χ)) (.of_forall fun v => ?_)
    simp [ProductsFromTransfers.tn, ten, tw, hχ, Multiset.bind_singleton]
  · refine (F.repQ _).1 (F.induce K α _ a ((d.evP _ (im K α α (tm α a)).2.2).mono fun p hp w hw => ⟨fun h0 => by simpa using hp w hw 0 h0, fun T hT x => ?_⟩))
    have : {v : Pl K | v.under (𝓞 ℚ) = w} = T := Set.ext fun v => ((hT v).trans (d.mem p w hw v)).symm
    rw [inductionToRat, WhittakerExponentBound.ind, this, finsum_mem_coe_finset, ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Multiset.coe_mapAddMonoidHom, Multiset.map_bind, Multiset.prod_bind, ← (d.deg v).1]
    refine congrArg _ (Multiset.map_congr rfl fun z _ => prod_nthRoots ?_ z x)
    rw [primeDegreeK, ArithmeticFunction.cardFactors_pos_iff_one_lt]
    exact NumberField.HeightOneSpectrum.one_lt_absNorm v
  · refine F.restrict K _ γ ((F.repQ _).2 h) (.of_forall fun p w hw v hv => ?_)
    rw [res, (d.mem p w hw v).1 hv, (d.deg v).1]

theorem den : Den := by
  intro F r d ρ e σ m hm h ζ
  have := fun n => ArtinRepresentations₂.compactSpace (d := n)
  let γ : F.Z →ₜ* (∀ i, unitaryGroup (Fin (d i)) ℂ) × unitaryGroup (Fin e) ℂ :=
    ⟨(Pi.monoidHom fun i => (ρ i).toMonoidHom).prod σ.toMonoidHom, (continuous_pi fun i => (ρ i).continuous).prodMk σ.continuous⟩
  have all := F.dense _ γ {x | (x.2 ^ m).val.trace = ∑ i, (x.1 i ^ m).val.trace} (isClosed_eq (by fun_prop) (by fun_prop)) h (F.w (ζ / m))
  have e : F.w ζ = F.w (ζ / m) ^ m := by
    rw [← w_pow, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm.ne')]
  simp only [e, map_pow]
  exact all

variable [RamH]

open Uniq in
theorem weaklyAutomorphic_ind_rat {K : Type} [Field K] [NumberField K] (wi : WeakInduction ℚ K) (γ : Sys K) (hγ : IsWeaklyAutomorphic γ) : IsWeaklyAutomorphic (inductionToRat γ) := by
    have dg := degs
    have wa := was
    have im := indM
    have fl := fl ℚ
    obtain ⟨S, m, hm, hS⟩ := hγ
    have all : ∀ m : Multiset (Sys K), (∀ c ∈ m, IsUnimodularCuspidalOff S c) → IsWeaklyAutomorphic (inductionToRat fun v => m.bind (· v)) := fun m => by
      induction m using Multiset.induction_on with
      | empty => exact fun _ => ⟨∅, 0, by simp, fun v _ => by simp [inductionToRat, WhittakerExponentBound.ind]⟩
      | cons c m ih =>
        intro h
        have hc := h c (Multiset.mem_cons_self _ _)
        have : (fun v => (c ::ₘ m).bind (· v)) = c + fun v => m.bind (· v) := by
          funext v; simp
        rw [this, ind_add (dg K)]
        refine isWeaklyAutomorphic_add (wa ℚ) ?_ (ih fun c hc => h c (Multiset.mem_cons_of_mem hc))
        obtain ⟨f, hf⟩ := hc.1
        obtain ⟨Y, hY⟩ := wi f S c hf
        exact (wa ℚ).ofI fl Y _ hY (((dg ℚ).inf.and_eventually (im K c c ((wa K).tm c ((wa K).cuspCondition₂ S c hc).1)).2.2).mono fun _ h => h.2)
    exact (wa ℚ).congr _ _ (all m hm) (ind_congr (dg K) (S.eventually_cofinite_notMem.mono fun v hv => (hS v hv).symm))

omit [RamH] in
open Uniq GeneralLinearForms.ProductsFromTransfers in
theorem pairing_trace_nat_of_ring {K : Type} [Field K] [NumberField K] (R : Sys K → Prop) (hR : LanglandsGroupStatements.Ring R) (α) (hα : R α) : In α ∧ ∀ β, R β → ∃ n : ℕ, HasMeanInnerProduct (tr α) (tr β) n := by
  have cr := s_chr
  have wa := was
  have im := indM
  have wp := waP
  refine ⟨⟨hR.tm α hα, fun e he => hR.ind _ (hR.tw α e hα he)⟩, fun β hβ => ?_⟩
  · have h := hR.tn _ _ hα (hR.cj β hβ)
    have one : IsWeaklyAutomorphic (ch fun _ : Pl ℚ => (1 : ℂ)) := ((wa ℚ).cuspCondition₂ ∅ _ ⟨(cr ℚ).one, fun v _ z hz => by simp [Multiset.mem_singleton.1 hz]⟩).1
    obtain ⟨n, hn⟩ := (wp ℚ _ _ (hR.ind _ h) one).1
    have e1 : (fun v => tr (inductionToRat (tn α (cj β))) v * conj (tr (ch fun _ : Pl ℚ => (1 : ℂ)) v)) = tr (inductionToRat (tn α (cj β))) := by
      funext v; simp [tr, ch]
    rw [HasMeanInnerProduct, e1] at hn
    have := (im K _ α (hR.tm _ h)).1 n hn
    rw [funext (trace_tensor_conj α β)] at this
    exact ⟨n, this⟩

open Pair in
theorem ring_of_cus_of_induction_baseChange (K : Type) [Field K] [NumberField K] (R : Sys K → Prop) (hR : LanglandsGroupStatements.Ring R) (i : WeakInduction ℚ K) (b : WeakBaseChange ℚ K) :
    ∀ S c, IsUnimodularCuspidalOff S c → R c := by
  have mn := auxiliary_parameter_step_holds
  have cr := s_chr
  have wa := was
  have wp := waP
  have avg := s_avg mn
  have f := separatingFamilyImplication_holds s_fg
  have u3 := uniquenessAllFieldsImplication_holds cr indM wp (separationAllFieldsImplication_holds degs cr f)
  have rest := s_rest mn degs cr wa (s_seq cr f) (s_mem mn) (s_rem mn degs cr wa (s_rec mn degs wa wp) (s_mem mn)) (s_loc degs)
  have fl := fl K
  have M := mn K
  have W := wa K
  replace u3 := u3 K
  have bt : ∀ γ : Sys K, IsWeaklyAutomorphic γ → Bd (tr γ) := fun γ h => M.tm γ (W.tm γ h)
  have ta : ∀ {α β γ : Sys K}, α =ᶠ[cofinite] β + γ → tr α =ᶠ[cofinite] tr β + tr γ := fun h => h.mono fun v hv => by
    simp only [tr, hv, Pi.add_apply, Multiset.sum_add]
  have mt : ∀ S c, IsUnimodularCuspidalOff S c → R c := fun S c hc => by
    have wc := hc.wa
    have ic : In c := ⟨W.tm c wc, fun e he => weaklyAutomorphic_ind_rat i _ ((W.tw ∅ c e he).1 wc)⟩
    obtain ⟨χ, E, C, h, fin⟩ := rest K S c fl b hc ic
    have wE := fun j => (h j).2.1
    have rs : ∀ j, R (sX c (χ j)) := fun j => hR.tw _ _ (hR.res _ (ic.2 _ (h j).1)) ((cr K).inv _ (h j).1)
    have es := fun j => ta (h j).2.2.1
    obtain ⟨r, ρ, hρ, hsum⟩ := hR.split _ (rs 0)
    have bρ : ∀ t, Bd (tr (ρ t)) := fun t => M.tm _ (hR.tm _ (hρ t).1)
    obtain ⟨t, ht⟩ := avg K (tr c) (fun j => tr (E j)) r (fun t => tr (ρ t)) C (bt c wc) (fun j => (h j).2.2.2)
      (W.cuspCondition₂ S c hc).2 (fun j => (wp K _ _ wc (wE j)).1) (fun i j => (wp K _ _ (wE i) (wE j)).1) (fin c wc) (fun i => fin _ (wE i))
      ((es 0).symm.trans hsum) fun t => ⟨bρ t, (hρ t).2, fun j => by
        obtain ⟨n, hn⟩ := (pairing_trace_nat_of_ring R hR _ (hρ t).1).2 _ (rs j)
        exact ⟨n, congr M (bρ t) (M.tm _ (hR.tm _ (rs j))) EventuallyEq.rfl (es j) hn⟩⟩
    exact hR.congr _ _ (hρ t).1 (u3 _ _ (pairing_trace_nat_of_ring R hR _ (hρ t).1).1 ic ht)
  exact mt

theorem exists_parameter_frobenius_charpoly_roots (F : Frame4) {f : Form ℚ} {S a} (hf : Par f S a) : ∃ (d : ℕ) (ρ : Param F.Z d), ∀ᶠ p : Nat.Primes in cofinite, ∀ θ, F.IsFrobenius p θ →
    ∀ v : Pl ℚ, ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal → (ρ θ).val.charpoly.roots = a v := by
  obtain ⟨d, ρ, hρ⟩ := (F.repIff ℚ a).1 ((F.repQ a).2 (IsUnimodularCuspidalOff.wa ⟨⟨f, hf⟩, fun v hv => unr ℚ f v _ (hf v hv)⟩))
  obtain ⟨e, he⟩ := rational_places_aux_one
  have one : ∀ (p : Nat.Primes) (v : Pl ℚ), ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal → v = e p := fun p v h => by
    obtain ⟨p', rfl⟩ := e.surjective v
    have := (Nat.prime_dvd_prime_iff_eq p'.2 p.2).1 (((he p').2 p).1.1 h)
    rw [Subtype.ext this]
  have top : ∀ z, z ∈ F.sub ℚ := fun z => by
    rw [Subgroup.index_eq_one.1 ((F.indexK ℚ).trans (Module.finrank_self ℚ))]; trivial
  let j : F.Z →ₜ* F.sub ℚ := ⟨(MonoidHom.id F.Z).codRestrict (F.sub ℚ) top, continuous_id.subtype_mk top⟩
  refine ⟨d, ρ.comp j, (F.prime.and (e.injective.tendsto_cofinite.eventually hρ)).mono fun p ⟨h1, h2⟩ θ hθ v hv => ?_⟩
  obtain ⟨w, hw, u, hu, hF⟩ := h1 θ hθ
  rw [one p w hw] at hu hF
  rw [primeDegree, (he p).1, ArithmeticFunction.cardFactors_apply_prime p.2, pow_one] at hu
  rw [one p v hv, ← h2 u hF, show u = j θ from Subtype.ext hu]
  rfl

theorem exists_parameter_trace_on_complex_units (F : Frame4) {f : Form ℚ} {S a τ l} (hf : Par f S a) (hu : ∀ v ∉ S, ∀ z ∈ a v, ‖z‖ = 1) (hl : HasInfinitesimalCharacter τ f.φ l) :
    ∃ (d : ℕ) (ρ : Param F.Z d), (∀ᶠ p : Nat.Primes in cofinite, ∀ θ, F.IsFrobenius p θ → ∀ v : Pl ℚ, ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal → (ρ θ).val.charpoly.roots = a v) ∧
      ∀ ζ, (ρ (F.w ζ)).val.trace = tx l ζ := by
  obtain ⟨d, ρ, hρ⟩ := exists_parameter_frobenius_charpoly_roots F hf
  obtain ⟨t, T, e, m, hm, he, ht, key⟩ := ArtinRepresentations₂.exists_twist hf hu hl
  obtain ⟨d', σ, hσ⟩ := exists_parameter_frobenius_charpoly_roots F ht
  obtain ⟨μ, hμ, hC⟩ := F.completes σ
  have mt := key μ hμ.half ⟨_, fun p => s_uni _ _, hC, hσ.mono fun p h => h _ (F.frob p)⟩
  refine ⟨d, ρ, hρ, fun ζ => ?_⟩
  rw [← s_sh _ μ l hμ mt ζ, den F 1 (fun _ => d') (fun _ => σ) _ ρ m hm ?_ ζ, Fin.sum_univ_one]
  · rfl
  filter_upwards [hρ, hσ, (degs ℚ).evP _ (ev_notMem T)] with p h1 h2 h3 θ hθ
  obtain ⟨v, hv⟩ := exists_rat_place_over_prime p
  rw [Fin.sum_univ_one, ← uni_pow, ← uni_pow, h1 θ hθ v hv, h2 θ hθ v hv, Multiset.map_map]
  simp only [Function.comp_def, mul_pow, he v (h3 v hv), mul_one]

theorem rationalParameterArchimedeanTrace_holds : RationalParameterArchimedeanTrace := by
  intro F e σ γ L τ w hL h ζ
  obtain ⟨u, -, -, ex, sum, -⟩ := exact_transfers_aux_one ℚ
  obtain ⟨S, r, c, hc, eq⟩ := w.fam
  have mem : ∀ i, ∃ (d : ℕ) (ρ : Param F.Z d) (L' : (ℚ →+* ℂ) → Multiset ℂ), ExactTransfers.HasIsobaricInfinitesimalCharacter₂ (c i) L' ∧
      (∀ᶠ p : Nat.Primes in cofinite, ∀ θ, F.IsFrobenius p θ → ∀ v : Pl ℚ, ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal → (ρ θ).val.charpoly.roots = c i v) ∧
      ∀ ζ, (ρ (F.w ζ)).val.trace = tx (L' τ) ζ := fun i => by
    obtain ⟨⟨f, hf⟩, hu⟩ := hc i
    obtain ⟨g, -, -, h2, h3⟩ := s_ExactTransfers_St_rep ℚ f
    obtain ⟨l, hl⟩ := (h3 τ).1
    have hg : Par g S (c i) := fun v hv => h2 v _ (hf v hv)
    obtain ⟨L', h4, h5⟩ := ex g (c i) ((ev_notMem S).mono hg)
    obtain ⟨_, ρ, h6⟩ := exists_parameter_trace_on_complex_units F hg hu hl
    exact ⟨_, ρ, L', h4, h5 τ l hl ▸ h6⟩
  choose d ρ L' h1 h2 h3 using mem
  have hs := sum (Fin r) c L' (fun _ => 0) h1
  simp only [neg_zero, Real.rpow_zero, ofReal_one, mul_one, ofReal_zero, add_zero, Multiset.map_id'] at hs
  rw [u _ _ _ _ hL hs ((ev_notMem S).mono eq), den F r d ρ e σ 1 one_pos ?_ ζ]
  · simp only [h3, tx]
    exact (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun z : ℂ => LanglandsGroupStatements.ex z ζ)) _ _).symm
  filter_upwards [h, eventually_all.2 h2, (degs ℚ).evP _ (ev_notMem S)] with p k1 k2 k3 θ hθ
  obtain ⟨v, hv⟩ := exists_rat_place_over_prime p
  simp only [pow_one]
  rw [k1 θ hθ v hv, tr, eq v (k3 v hv), Multiset.sum_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [trace_eq_sum_roots_charpoly, k2 i θ hθ v hv]

theorem inducedParameterArchimedeanTrace_holds : InducedParameterArchimedeanTrace := by
  intro F K _ _ i d ρ α L hρ hL ζ
  have D := degs K
  have rg := ring F K
  obtain ⟨e, σ, h1, h2⟩ := F.induced K d ρ α hρ
  simp only [← trace_eq_sum_roots_charpoly] at h1
  rw [← h1, rationalParameterArchimedeanTrace_holds F e σ _ _ (algebraMap ℚ ℂ) (rg.ind α ((F.repIff K α).2 ⟨d, ρ, hρ⟩)) (s_ExactTransfers_St_hlI ℚ K i α L hL) ?_ ζ]
  · simp only [eq_iff_true_of_subsingleton, Finset.filter_true]
    exact map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun z : ℂ => ex z ζ)) _ _
  refine h2.mono fun p hp θ hθ w hw => ?_
  choose T _ hT using D.fib
  rw [trace_eq_sum_roots_charpoly]
  refine sum_eq_of_eulerFactor_eq fun x => ?_
  rw [hp θ hθ (T w) (fun v => (hT w v).trans (D.mem p w hw v).symm) x, inductionToRat_eq_sum_nthRoots hT, ← Multiset.coe_mapAddMonoidHom (fun z : ℂ => 1 - z * x), map_sum, Multiset.prod_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Multiset.coe_mapAddMonoidHom, Multiset.map_bind, Multiset.prod_bind, (D.deg v).1]
  exact congrArg _ (Multiset.map_congr rfl fun z _ => (prod_nthRoots ((numberFieldPlaces_aux_holds ℚ K).2.2 v).1 z x).symm)

theorem name (F : Frame4) (K : Type) [Field K] [NumberField K] (i : WeakInduction ℚ K) : AtInfinity F K := by
  have := F.tg
  have := (numberFieldPlaces_residueCard_holds K).2.1
  have hl := exact_transfers_aux_one K
  obtain ⟨σ, hσ, hκ⟩ := s_ExactTransfers_St_hkA K K
  obtain ⟨κ, hκ, -⟩ := hκ 1
  simp only [Nat.cast_one, one_mul] at hκ
  obtain ⟨θ, -, h1, h2⟩ := id hκ
  have cκ : Chr κ := ⟨θ, fun v _ => h1 v⟩
  have lκ : HasIsobaricInfinitesimalCharacter₂ (ch κ) fun τ => {σ τ} := by
    obtain ⟨L, a, e⟩ := hl.2.2.2.1 θ (ch κ) (.of_forall h1)
    rwa [funext fun τ => e τ _ (h2 τ)]
  obtain ⟨d, δ, hδ⟩ := (F.repIff K (ch κ)).1 (by
    obtain ⟨χ, hχ⟩ := (s_chr K).idele κ cκ
    exact F.congrK K _ _ (F.character K χ) (.of_forall fun v => by rw [hχ]; rfl))
  obtain rfl : d = 1 := by
    obtain ⟨v, ⟨u, hu⟩, e⟩ := ((F.exK K).and hδ).exists
    rw [← uni_card (δ u), e u hu]; rfl
  have : Finite (F.Z ⧸ F.sub K) := Nat.finite_of_card_ne_zero ((F.indexK K).trans_ne Module.finrank_pos.ne')
  have := Fintype.ofFinite (F.Z ⧸ F.sub K)
  have mem : ∀ g ζ, g⁻¹ * F.w ζ * g ∈ F.sub K := fun g ζ => by simpa only [inv_inv, Frame4.w] using F.conj_mem K g⁻¹ (expUnit₃ ζ)
  let wH : F.Z ⧸ F.sub K → ℂ → F.sub K := fun x ζ => ⟨_, mem x.out ζ⟩
  have tot' : ∀ d (ρ : Param (F.sub K) d) α L, HasEig (F.Frob K) ρ α → HasIsobaricInfinitesimalCharacter₂ α L → ∀ ζ, ∑ x, (ρ (wH x ζ)).val.trace = ∑ τ, tx (L τ) ζ := fun d ρ α L a c ζ => by
    rw [← inducedParameterArchimedeanTrace_holds F K i d ρ α L a c ζ, inducedClassFunction, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun x _ => by rw [dif_pos (mem _ _)]
  have wm : ∀ x ζ ζ', wH x (ζ + ζ') = wH x ζ * wH x ζ' := fun x ζ ζ' => Subtype.ext (by
    simp only [wH, w_add, Subgroup.coe_mul]; group)
  have w0 : ∀ x, wH x 0 = 1 := fun x => by simpa using wm x 0 0
  have e := ex_chars (Finset.univ.val.map fun x ζ => (δ (wH x ζ)).val.det) (Finset.univ.val.map fun τ => ex (σ τ)) (fun χ m => by
      rcases Multiset.mem_add.1 m with m | m <;> obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 m
      · exact ⟨by simp only [w0, map_one]; exact det_one, fun ζ ζ' => by simp only [wm, map_mul]; exact det_mul _ _⟩
      · exact ⟨by simp [ex], ex_add_r _⟩) (funext fun ζ => by
      have := tot' 1 δ _ _ hδ lκ ζ
      simpa [tx, trace_fin_one] using this)
  have inj := ex_inj.comp hσ
  choose c _ hc using fun x => Multiset.mem_map.1 (e ▸ Multiset.mem_map_of_mem (fun x ζ => (δ (wH x ζ)).val.det) (Finset.mem_univ_val x))
  have bij : Function.Bijective c := ⟨fun x y h => Multiset.inj_on_of_nodup_map (e ▸ Finset.univ.nodup.map inj) x (Finset.mem_univ_val x) y (Finset.mem_univ_val y)
      ((hc x).symm.trans (h ▸ hc y)), fun τ => by
    obtain ⟨x, -, h⟩ := Multiset.mem_map.1 (e ▸ Multiset.mem_map_of_mem (fun τ => ex (σ τ)) (Finset.mem_univ_val τ))
    exact ⟨x, inj ((hc x).trans h)⟩⟩
  refine ⟨Equiv.ofBijective c bij, fun d ρ α L hρ hL => ?_⟩
  have tws : ∀ j : ℕ, ∃ (ρ' : Param (F.sub K) d) (α' : Sys K) (L' : _), HasEig (F.Frob K) ρ' α' ∧ HasIsobaricInfinitesimalCharacter₂ α' L' ∧ (∀ τ ζ, tx (L' τ) ζ = ex (σ τ) ζ ^ j * tx (L τ) ζ) ∧
      ∀ u, (ρ' u).val.trace = (δ u).val.det ^ j * (ρ u).val.trace := fun j => by
    induction j with
    | zero => exact ⟨ρ, α, L, hρ, hL, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨ρ', α', L', a1, a2, a3, a4⟩ := ih
      obtain ⟨ρ'', h⟩ := name_twist ρ' δ
      refine ⟨ρ'', tw α' κ, _, (a1.and hδ).mono fun v ⟨p, r⟩ u hu => ?_, hl.2.2.2.2.2 _ _ _ _ a2 hκ, fun τ ζ => ?_, fun u => ?_⟩
      · rw [h, name_roots, p u hu, det_eq_prod_roots_charpoly, r u hu, ch, Multiset.prod_singleton, tw]
      · rw [pow_succ', mul_assoc, ← a3, tx, tx, Multiset.map_map, mul_comm, ← Multiset.sum_map_mul_right]
        simp only [Function.comp_def, ex_add_l]
      · rw [h, trace_smul, a4, smul_eq_mul, pow_succ', mul_assoc]
  have key : ∀ x, (fun ζ => (ρ (wH x ζ)).val.trace) = tx (L (c x)) := fun x => by
    refine Continuous.ext_on (ex_dense' _ (σ ∘ c) (hσ.comp bij.1)) ?_ (continuous_multiset_sum _ fun z _ => ex_cont z) fun ζ hζ => ?_
    · exact (continuous_subtype_val.comp (ρ.continuous.comp
        (((continuous_const.mul (w_cont F)).mul continuous_const).subtype_mk _))).matrix_trace
    refine sub_eq_zero.1 (vandermonde_moment_uniqueness.1 _ Finset.univ (fun x => ex (σ (c x)) ζ) (fun x => (ρ (wH x ζ)).val.trace - tx (L (c x)) ζ)
      (Function.Injective.injOn hζ) (fun j => ?_) x (Finset.mem_univ x))
    obtain ⟨ρ', α', L', a1, a2, a3, a4⟩ := tws j
    have := tot' d ρ' α' L' a1 a2 ζ
    rw [← bij.sum_comp] at this
    simp only [a3, a4, ← congrFun (hc _) ζ] at this
    simp only [mul_sub, Finset.sum_sub_distrib, this, sub_self]
  have tr1 : ∀ (g : F.Z) ζ (x : F.sub K), x.val = g⁻¹ * F.w ζ * g → (ρ x).val.trace = tx (L (c g)) ζ := fun g ζ x hx => by
    obtain ⟨h, eh⟩ := QuotientGroup.mk_out_eq_mul (F.sub K) g
    have : wH g ζ = h⁻¹ * (x * h) := Subtype.ext (by
      simp only [wH, eh, Subgroup.coe_mul, Subgroup.coe_inv, hx]; group)
    rw [← congrFun (key g) ζ, this, map_mul, Submonoid.coe_mul, trace_mul_comm, ← Submonoid.coe_mul, ← map_mul, mul_inv_cancel_right]
  intro g ζ x hx
  refine vandermonde_moment_uniqueness.2 _ _ (fun z => ?_) fun j _ => ?_
  · rcases Multiset.mem_add.1 z with z | z
    · simpa using s_uni _ _ 0 z
    · obtain ⟨y, -, h⟩ := Multiset.mem_map.1 z
      exact exp_ne_zero _ h
  · rw [uni_pow, ← map_pow, tr1 g (j * ζ) (x ^ j) (by
      rw [Subgroup.coe_pow, hx, w_pow]; simpa only [inv_inv, Frame4.w] using conj_pow (a := g⁻¹) (b := F.w ζ) (i := j)), tx, Multiset.map_map]
    simp only [ex_pow]
    rfl

omit [RamH] in
theorem weight {F : Frame4} {K : Type} [Field K] [NumberField K] (hA : AtInfinity F K) {d a : ℕ} {ρ : Param (F.sub K) d} {α L}
    (hρ : HasEig (F.Frob K) ρ α) (hL : HasIsobaricInfinitesimalCharacter₂ α L) (H : ∀ τ, OfWeight a (L τ)) : HasWeight F.ι ρ a := by
  obtain ⟨b, hb⟩ := hA
  have rt : ∀ (g : F.Z) ζ (x : F.sub K), x.val = g * F.ι (toWeil (expUnit₃ ζ)) * g⁻¹ → (ρ x).val.charpoly.roots = (L (b (g⁻¹ : F.Z))).map (ex · ζ) :=
    fun g ζ x hx => hb d ρ α L hρ hL g⁻¹ ζ x (by rwa [inv_inv])
  intro g
  · have c := congrArg Multiset.card (rt g 0 ⟨_, F.conj_mem K g _⟩ rfl)
    rw [uni_card, Multiset.card_map] at c
    obtain ⟨h, le, e⟩ := wt_list c.symm (H _)
    refine ⟨h, le, fun u => ⟨⟨_, F.conj_mem K g u⟩, rfl, ?_⟩⟩
    obtain ⟨ζ, rfl⟩ : ∃ ζ, u = expUnit₃ ζ := ⟨log u.val, Units.ext (exp_log u.ne_zero).symm⟩
    rw [wt_sum le, trace_eq_sum_roots_charpoly, rt g ζ _ rfl, ← e, tx]

omit [RamH] in
theorem half {F : Frame4} {K : Type} [Field K] [NumberField K] (hA : AtInfinity F K) {d : ℕ} {ρ : Param (F.sub K) d} {α L}
    (hρ : HasEig (F.Frob K) ρ α) (hL : HasIsobaricInfinitesimalCharacter₂ α L) (τ) (z) (hz : z ∈ L τ) : ∃ j : ℤ, 2 * z.re = j := by
  obtain ⟨b, hb⟩ := hA
  obtain ⟨c, rfl⟩ := b.surjective τ
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  have h := hb d ρ α L hρ hL g (2 * Real.pi * I) 1 (by
    rw [show expUnit₃ (2 * Real.pi * I) = 1 from Units.ext exp_two_pi_mul_I]; simp)
  have m := (ArtinRepresentations₂.pow_eq_one_iff (ρ 1) one_pos).1 (by simp) _ (h ▸ Multiset.mem_map_of_mem _ hz)
  rw [pow_one, ex, exp_eq_one_iff] at m
  obtain ⟨j, hj⟩ := m
  have := congrArg im hj
  simp at this
  exact ⟨j, mul_right_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)⟩

theorem cover (F : Frame4) {K : Type} [Field K] [NumberField K] (wi : WeakInduction ℚ K) (wb : WeakBaseChange ℚ K) (f : Form K) (x : ℝ) {α : Sys K}
    (s : ∀ᶠ v in cofinite, Sat v f.φ (α v)) (h : ∀ τ : K →+* ℂ, ∃ l, HasInfinitesimalCharacter τ f.φ l ∧ ∀ z ∈ l, ∃ a : ℤ, z + x = a) :
    ∃ (a : ℕ) (ρ : Param (F.sub K) f.n), HasWeight F.ι ρ a ∧ HasEig (F.Frob K) ρ α := by
  have hA := name F K wi
  have inf := (numberFieldPlaces_residueCard_holds K).2.1
  obtain ⟨S, -, cu⟩ := exists_par_cus_of_eventually_sat (f := f) (c := α) (s.mono fun v h => ⟨h, unr K f v _ h⟩)
  obtain ⟨d, ρ, hρ⟩ := (F.repIff K α).1 (ring_of_cus_of_induction_baseChange K _ (ring F K) wi wb S α cu)
  obtain rfl : d = f.n := by
    obtain ⟨v, ⟨u, hu⟩, h, k⟩ := ((F.exK K).and (hρ.and s)).exists
    rw [← uni_card (ρ u), h u hu, k.1]
  choose l i h using h
  have hL : HasIsobaricInfinitesimalCharacter₂ α l := ⟨⟨1, fun _ => f, fun _ => 0⟩, s.mono fun v s => ⟨fun _ => α v, fun _ => s, by simp⟩, fun τ => ⟨fun _ => l τ, fun _ => i τ, by simp⟩⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, 2 * x = n := by
    obtain ⟨τ⟩ : Nonempty (K →+* ℂ) := inferInstance
    obtain ⟨z, m⟩ := Multiset.card_pos_iff_exists_mem.1 ((Proofs₂.InfinitesimalCharacterCardinality.card_inf τ _ _ (i τ)).symm ▸ f.pos)
    obtain ⟨a, ha⟩ := h τ z m
    obtain ⟨b, hb⟩ := half hA hρ hL τ z m
    have := congrArg Complex.re ha
    simp at this
    exact ⟨2 * a - b, by push_cast; linarith⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ τ, ∀ z ∈ l τ, |z.re| + |x| ≤ B := by
    obtain ⟨B, hB⟩ := ((∑ τ, l τ).toFinset.finite_toSet.image fun z : ℂ => |z.re| + |x|).bddAbove
    exact ⟨⌈B⌉₊, fun τ z m => (hB ⟨z, by simpa [Multiset.mem_sum] using ⟨τ, m⟩, rfl⟩).trans (Nat.le_ceil B)⟩
  obtain ⟨C, hC⟩ := exists_nat_ge |x|
  have x1 := le_abs_self x
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (a := 2 * (B + C) - n) (by
    have : (0 : ℝ) ≤ 2 * (B + C) - n := by have := Nat.cast_nonneg (α := ℝ) B; linarith
    exact_mod_cast this)
  have ha' : (a : ℝ) = 2 * (B + C) - 2 * x := by rw [hn]; exact_mod_cast ha.symm
  refine ⟨a, ρ, weight hA hρ hL fun τ z m => ?_, hρ⟩
  obtain ⟨k, hk⟩ := h τ z m
  have re : z.re + x = k := by simpa using congrArg Complex.re hk
  have b := hB τ z m
  have z1 := le_abs_self z.re
  have z2 := neg_abs_le z.re
  have c0 := Nat.cast_nonneg (α := ℝ) C
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (a := k + (B + C) - n) (by
    have : (0 : ℝ) ≤ k + (B + C) - n := by linarith
    exact_mod_cast this)
  have hc' : (c : ℝ) = k + (B + C) - 2 * x := by rw [hn]; exact_mod_cast hc.symm
  refine ⟨c, ?_, ?_⟩
  · have : (c : ℝ) ≤ a := by linarith
    exact_mod_cast this
  · have e : (c : ℝ) - a / 2 = k - x := by linarith
    have e' := congrArg (fun r : ℝ => (r : ℂ)) e
    push_cast at e'
    rw [e', ← hk]; ring

end GeneralLinearForms.UnderRamanujan
