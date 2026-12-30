import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.GoodFieldRules
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.GoodFieldModel (GoodField IsGoodFieldOrRankOne)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu)

namespace ArtinMapAndLocalConstantLaws
open GeneralLinearForms.GoodFieldModel GeneralLinearForms.Twisted GeneralLinearForms.Main.Top
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {χ : (Ad K)ˣ →* ℂ} {v : Pl K}

theorem api (K : Type) [Field K] [NumberField K] : LocalRootRules K := s_lr K (Descent.unr K)

theorem characterValueAt_unique {e e' : ℂ} (h : IsUnramifiedWithValueAt χ v e) (h' : IsUnramifiedWithValueAt χ v e') : e = e' := by
  obtain ⟨ϖ, hϖ⟩ := Proofs₂.RecurrencesAndSeparation_Lib_loc.unif_ex v
  simpa using (h ϖ 1 hϖ).symm.trans (h' ϖ 1 hϖ)

theorem system_eq {e : ℂ} (h : IsUnramifiedWithValueAt χ v e) : system χ v = {e} := congrArg _ (characterValueAt_unique (Classical.epsilon_spec ⟨e, h⟩) h)

theorem eventually_exists_chAt (h : IsChar χ) : ∀ᶠ u in cofinite, ∃ e, IsUnramifiedWithValueAt χ u e ∧ ‖e‖ = 1 := (s_IwahoriForms_St_chU K χ h).1

theorem has_system (h : IsChar χ) : ∃ Y : RealIsobaricSum K, Has Y (system χ) ∧ Y.rank = 1 ∧ ∀ u e, IsUnramifiedWithValueAt χ u e → Y.HasIsobaricSatakeParameters u {e} := by
  obtain ⟨c, s⟩ := ideleClassCharacterIsCuspForm_holds K χ h
  have : ∀ u e, IsUnramifiedWithValueAt χ u e → (⟨1, fun _ => ⟨1, one_pos, _, c⟩, 0⟩ : RealIsobaricSum K).HasIsobaricSatakeParameters u {e} := fun u e he => ⟨fun _ => {e}, fun _ => s u e he, by simp⟩
  exact ⟨_, ⟨fun _ => rfl, (eventually_exists_chAt h).mono fun u ⟨e, he, _⟩ => system_eq he ▸ this u e he⟩, by simp [RealIsobaricSum.rank], this⟩

theorem weaklyAutomorphic_system_of_isChar (h : IsChar χ) : IsWeaklyAutomorphic (system χ) := have ⟨Y, y, _⟩ := has_system h; ((api K).sat Y _ y).1

theorem has_sat {f : Form K} (hf : Eigen f) : Has ⟨1, fun _ => f, 0⟩ (FunctorialLifts₂.sat f) :=
  ⟨fun _ => rfl, hf.mono fun v h => ⟨fun _ => FunctorialLifts₂.sat f v, fun _ => FunctorialLifts₂.HasSatakeParameterAt.sat h, by simp⟩⟩

theorem weaklyAutomorphic_satake_of_eigen {f : Form K} (hf : Eigen f) : IsWeaklyAutomorphic (FunctorialLifts₂.sat f) := ((api K).sat _ _ (has_sat hf)).1

theorem members {Y : RealIsobaricSum K} {γ : Sys K} (h : Has Y γ) : (∀ i, Eigen (Y.f i)) ∧ γ =ᶠ[cofinite] ∑ i, FunctorialLifts₂.sat (Y.f i) :=
  ⟨fun i => h.2.mono fun _ ⟨b, hb, _⟩ => ⟨b i, hb i⟩, h.2.mono fun u ⟨b, hb, e⟩ => by simp [e, h.1 _, fun i => FunctorialLifts₂.sat_eq (hb i)]⟩

variable {M : GoodFieldModel.Model} (fd : GoodFieldModelHypotheses M)
include fd

theorem tr_sum (k : GoodField K) {ι : Type} (s : Finset ι) (φ : ι → C(M.H K, ℂ)) (γ : ι → Sys K) (h : ∀ i, M.Tr (φ i) (γ i)) : M.Tr (∑ i ∈ s, φ i) (∑ i ∈ s, γ i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨0, by convert Automorphic.isChar_const (G := M.H K) 0; simp⟩, .of_forall fun _ _ _ _ => by simp [FunctorialLifts₂.ps], .inl k⟩
  | insert i s n ih =>
    rw [Finset.sum_insert n, Finset.sum_insert n]
    exact ⟨⟨_, (h i).1.choose_spec.add ih.1.choose_spec⟩, ((h i).2.1.and ih.2.1).mono fun u a w hw j => by
      rw [ContinuousMap.add_apply, a.1 w hw, a.2 w hw]; simp [FunctorialLifts₂.ps], .inl k⟩

theorem galois (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (l : Gal(N/K) →* ℂ) : ∃ χ, Corresponds l χ ∧
    ∀ (p : Nat.Primes) (e : N →+* PadicAlgCl p) g (σ : Gal(N/K)), ActsAs₂ e g σ → M.fam (e.comp (algebraMap K N)) (system χ) g = l σ := by
  have := (numberFieldPlaces_residueCard_holds K).2.1
  obtain ⟨s, hs⟩ := Par.exists_gal (K := K) (N := N) M
  set y₀ := LLifts.y M ((M.ε N).comp (algebraMap K N))
  have lc : IsLocallyConstant s := IsLocallyConstant.iff_isOpen_fiber.2 fun τ => by
    convert (LLifts.isOpen M ((M.ε N).comp (τ : N →+* N)) (M.ε N)).preimage (f := fun u : M.H K => y₀ * u * y₀⁻¹) (by fun_prop) using 1
    exact Set.ext fun u => AlgEquiv.ext_iff.trans (forall_congr' fun a => by rw [← hs]; exact (M.ε N).injective.eq_iff.symm)
  let φ : C(M.H K, ℂ) := ⟨fun u => l (s u), (lc.comp l).continuous⟩
  have c : Automorphic.IsChar 1 φ := Automorphic.isChar_one_iff.2 ⟨φ.continuous, fun u => (l.isOfFinOrder (isOfFinOrder_of_finite _)).norm_eq_one, fun u w => by simp [φ]⟩
  obtain ⟨γ, tφ⟩ := M.sys K φ 1 c (.inr rfl)
  have r : RankOne γ := ((M.ex K).and tφ.2.1).mono fun u ⟨⟨w, hw⟩, e⟩ => by simpa [φ, FunctorialLifts₂.ps, eq_comm] using e w hw 0
  obtain ⟨f, hf⟩ := GoodFieldModel.Hecke.form GoodFieldModel.s_member ((M.aut K γ).2 ⟨φ, tφ⟩).1 r
  obtain ⟨η, a, -, b⟩ := (adelic_analysis_character_statement K).1 f
  replace tφ : M.Tr φ (system η) := ((fd.rules K).2.2.1.congr _ _ _ tφ).2 ((hf.and r).mono fun u ⟨x, y⟩ => by
    obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 y
    rw [system_eq (b u _ x).1, hz, Multiset.prod_singleton])
  have val : ∀ (p : Nat.Primes) (e : N →+* PadicAlgCl p) g (σ : Gal(N/K)), ActsAs₂ e g σ → M.fam (e.comp (algebraMap K N)) (system η) g = l σ := fun p e g σ h => by
    obtain ⟨z, hz⟩ := Rules.ex M N p e
    have a₀ : M.GivesPadicEmbedding (z * y₀) (e.comp (algebraMap K N)) := fun a => by rw [map_mul, AlgEquiv.mul_apply, GoodFieldModel.LLifts.gal_y]; exact hz _
    have m := (Rules.mem a₀ g).2 (AsaiFrobeniusLemmas.lies_mem h)
    rw [fd.well _ _ _ tφ, Rules.eq a₀ c.map_conj, AsaiFrobeniusLemmas.lies_eq h (σ' := s ⟨_, m⟩) fun b => by
      rw [← hz, ← hz, ← M.usual, hs, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, ← map_mul]; simp [mul_assoc]]
    exact dite_eq_left m
  refine ⟨η, ⟨a, ?_⟩, val⟩
  obtain ⟨Y, hY, -, sat⟩ := has_system a
  filter_upwards [(Proofs₂.ExactTransfers_hlI.und (k := K) (K := N) numberFieldPlaces_aux_holds).eventually (eventually_exists_chAt a)] with Q ⟨e, he, _⟩ σ hσ
  obtain ⟨p, t, ht⟩ := (fd.named N).1 Q
  obtain ⟨g, d, h⟩ := (AsaiFrobeniusLemmas.fr_iff s_dec ht σ 1).1 (by rwa [pow_one])
  have := fd.good K Y _ hY (.ch _) p _ _ _ (s_dec K N p t Q ht).1 (sat _ e he) g (AsaiFrobeniusLemmas.lies_mem h) 1 d
  rw [val p t g σ h] at this
  simpa [this, FunctorialLifts₂.ps] using he

theorem lawsAt (t : K →+* PadicAlgCl p) : LawsAt M.fam t := by
  obtain ⟨-, -, T, L⟩ := fd.rules K
  replace L := (L p).1
  obtain ⟨J, hJ⟩ := L.hom t
  have tr : ∀ {γ : Sys K}, IsWeaklyAutomorphic γ → IsGoodFieldOrRankOne γ → ∃ φ, M.Tr φ γ := fun w o => (M.aut K _).1 ⟨w, o⟩
  have ext : ∀ {F F' : LG p → ℂ}, (∀ g : CompletionLanglandsSubgroup t, F g = F' g) → (∀ g ∉ CompletionLanglandsSubgroup t, F g = F' g) → F = F' := fun a b => funext fun g => if h : g ∈ CompletionLanglandsSubgroup t then a ⟨g, h⟩ else b g h
  refine ⟨fun v h => (((fd.named K).2 p t).2 v h).1, fun _ => weaklyAutomorphic_system_of_isChar, fun γ δ w o e => ?_, fun Y γ v a h o => fd.good K Y γ h o p t v a,
    fun γ δ w w' o o' => ?_, fun γ w o => ?_, fun γ h g w o => ?_, fun Y γ k h => ?_, fun N _ _ _ _ l => ?_⟩
  · obtain ⟨φ, h⟩ := tr w o
    rw [fd.well _ _ _ h, fd.well _ _ _ ((T.congr _ _ _ h).2 e)]
  · obtain ⟨φ, h⟩ := tr w o
    obtain ⟨ψ, h'⟩ := tr w' o'
    rw [fd.well _ _ _ h, fd.well _ _ _ h', fd.well _ _ _ (T.mul _ _ _ _ h h')]
    exact ext (fun g => by simp [hJ]) fun g m => by simp [L.off t _ g m]
  · obtain ⟨φ, h⟩ := tr w o
    refine ⟨((M.aut K _).2 ⟨_, T.star _ _ h⟩).1, ?_⟩
    rw [fd.well _ _ _ h, fd.well _ _ _ (T.star _ _ h)]
    exact ext (fun g => by simp [hJ]) fun g m => by simp [L.off t _ g m]
  · obtain ⟨φ, a⟩ := tr w o
    rw [fd.well _ _ _ a, fd.well _ _ _ a, L.conj t φ h g a.1.choose_spec.map_conj]
  · choose φ a using fun i => tr (weaklyAutomorphic_satake_of_eigen ((members h).1 i)) (.inl k)
    rw [fd.well _ _ _ ((T.congr _ _ _ (tr_sum fd k .univ φ _ a)).2 (members h).2.symm)]
    simp only [fun i => fd.well _ _ _ (a i) p t]
    exact ext (fun g => by simp [hJ]) fun g m => by simp [L.off t _ g m]
  · obtain ⟨χ, a, b⟩ := galois fd N l
    exact ⟨χ, a, fun e g σ h => h ▸ b p e g σ⟩

end ArtinMapAndLocalConstantLaws
open ArtinMapAndLocalConstantLaws

theorem s_laws [Footing] : St_laws := by
  obtain ⟨M, A, fd, eQ, h⟩ := model
  exact ⟨M.fam, (h ℚ GoodFieldModel.goodField_rat).sources.1, A, fun K _ _ => ⟨fun k => ⟨h K k, constants eQ K k⟩, (fd.named K).1, fun _ => lawsAt fd⟩⟩

end GeneralLinearForms.Deligne
