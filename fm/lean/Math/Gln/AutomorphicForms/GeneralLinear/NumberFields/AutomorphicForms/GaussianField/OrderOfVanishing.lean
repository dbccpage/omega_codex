import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.InducedSystems
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.Descent
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.ChoiceOfPlaces

open NumberField Filter Complex RamanujanSelberg MeasureTheory Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.Descent (IR auxiliary_assembly_step_holds degs allFieldsUnramifiedCharacterRules_holds was waP unr fl)
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker LocalInverseRoots
open GeneralLinearForms.ConverseTheoremPreliminaries (tR Same)
variable {k : Type} [Field k] [NumberField k]

theorem order_prod {ι : Type} (t : Finset ι) {H : ι → ℂ → ℂ} {s : ℂ} (h : ∀ i, AnalyticAt ℂ (H i) s) :
    analyticOrderAt (fun s => ∏ i ∈ t, H i s) s = ∑ i ∈ t, analyticOrderAt (H i) s := by
  induction t using Finset.induction_on with
  | empty => simp [analyticOrderAt_eq_zero]
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi, ← ih]
    exact analyticOrderAt_mul (h i) (t.analyticAt_fun_prod fun i _ => h i)
theorem tR_sum {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Multiset CharacterEntry) (b : κ → Multiset CharacterEntry) : tR (∑ i, a i) (∑ j, b j) = ∑ p : ι × κ, tR (a p.1) (b p.2) := by
  rw [Fintype.sum_prod_type]
  refine (map_sum (⟨⟨(tR · (∑ j, b j)), Multiset.zero_bind _⟩, fun _ _ => Multiset.add_bind ..⟩ : Multiset CharacterEntry →+ Multiset CharacterEntry) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact map_sum (⟨⟨tR (a i), by simp [tR]⟩, fun _ _ => by simp [tR, Multiset.bind_add]⟩ : Multiset CharacterEntry →+ Multiset CharacterEntry) _ _
theorem conj_inv {a : Multiset ℂ} (h : ∀ z ∈ a, ‖z‖ = 1) : a.map conj = a.map (·⁻¹) := Multiset.map_congr rfl fun z hz => (Complex.inv_eq_conj (h z hz)).symm
theorem baseChange_tensorSystem (γ δ : Sys ℚ) : res k (tn γ δ) = tn (res k γ) (res k δ) := funext fun w => by
  simp [res, tn, ten, Multiset.map_bind, Multiset.bind_map, mul_pow]
theorem has_of {Y : RealIsobaricSum k} {γ δ : Sys k} (h : Has Y γ) (g : Fin Y.r → Form k) (F : ℂ → ℂ) (e : ∀ v, δ v = (γ v).map F)
    (hg : ∀ i, ∀ᶠ v in cofinite, ∀ a, Sat v (Y.f i).φ a → Sat v (g i).φ (a.map F)) : Has ⟨Y.r, g, 0⟩ δ :=
  ⟨fun _ => rfl, (h.2.and (eventually_all.2 hg)).mono fun v ⟨s, t⟩ => by
    obtain ⟨b, hb, e'⟩ := (sat_iff h.1).1 s
    exact (sat_iff fun _ => rfl).2 ⟨_, fun i => t i _ (hb i), by rw [e, e']; exact map_sum (Multiset.mapAddMonoidHom F) _ _⟩⟩

variable [AdeleTopologyProperties k] {ι : Type} [Fintype ι] {A : UniformInfinitePlaces k ℂ ι} {μ : Measure ℂ} {Φ : Form k → ι → Multiset CharacterEntry} (hμ : IsSelfDualMeasure μ) (hΦ : ComplexPlaceParameterProperties A μ Φ)
include hΦ
theorem phi_eq {Y Z : RealIsobaricSum k} {γ} (h : Has Y γ) (h' : Has Z γ) : ∑ i, Φ (Y.f i) = ∑ i, Φ (Z.f i) := by
  have a : ∀ g ∈ Finset.univ.val.map Y.f, Eigen g := by simpa using eigen h
  have b : ∀ g ∈ Finset.univ.val.map Z.f, Eigen g := by simpa using eigen h'
  have r := (FunctorialLifts₂.cancel (auxiliary_assembly_step_holds k) (unr k) _ _ a b ((h.2.and h'.2).mono fun v hv => (FunctorialLifts₂.members h.1 hv.1).2.trans (FunctorialLifts₂.members h'.1 hv.2).2.symm)).mono
    fun f hf g hg s => hΦ.same f g (((a f hf).and ((b g hg).and s)).mono fun v ⟨x, y, z⟩ => ⟨_, FunctorialLifts₂.HasSatakeParameterAt.sat x, z ▸ FunctorialLifts₂.HasSatakeParameterAt.sat y⟩)
  have := congrArg Multiset.sum (Multiset.rel_eq.1 (Multiset.rel_map.2 r))
  rwa [Multiset.map_map, Multiset.map_map] at this
include hμ
theorem phi_inf {f : Form k} (e : Eigen f) : ∃ g, Same f g ∧ ∀ i, InfAt (jA A i) g.φ ((Φ f i).map (rA ℂ)) := by
  obtain ⟨S, a, hf, -⟩ := (was k).eig (fl k) f e
  obtain ⟨M, 𝒰, -, cs, ne, -⟩ := s_ArchimedeanParameters_St_cs k f S a hf
  obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff _).1 ne
  obtain ⟨g, hg⟩ := DFunLike.ne_iff.1 v0
  have p : 0 < ‖v g‖ := norm_pos_iff.2 hg
  obtain ⟨β, hβ, ap⟩ := archimedeanModels_apx_holds k ℂ μ ι A f M 𝒰 hμ.1 cs v hv _ (half_pos p)
  obtain ⟨u, hu, e1, -, sm⟩ := s_ArchimedeanModels_St_cjS k ℂ μ ι A f M 𝒰 hμ.1 cs β hβ v hv
  have cl := (cs.2 u hu).1.resolve_left fun z => by
    have := ap g
    rw [← e1, z] at this
    simp at this
    linarith
  refine ⟨_, cl.choose_spec.1, fun i => ?_⟩
  simpa using (((hΦ.mdl f (fun w => (Φ f w).toList) e fun w => Multiset.coe_toList _).1.2 u cl i).2 sm).1
theorem phi_zero {f g : Form k} {S : Finset (Pl k)} {a b} (u : WhittakerRays.IsUnramifiedCharacterOff (1 : k) S) (hf : Par f S a) (hg : Par g S b) (w : ι) : ∃ H U, HasMeromorphicFactorization S (tn a b) H U ∧
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → (((tR (Φ f w) (Φ g w)).count (0, -s) : ℕ) : ℕ∞) ≤ analyticOrderAt H s := by
  obtain ⟨g', hg'⟩ := twists_and_conjugates_conjugation k g
  obtain ⟨H, d, -, h⟩ := s_RankinSelbergIntegrals_St_G3 k f g' S a (cj b) hf fun v hv => hg' v _ (hg v hv)
  have c := euler_congr (S := S) (α := fun v => ten (a v) ((cj b v).map (·⁻¹))) (β := tn a b) fun v hv => by
    simp [tn, cj, conj_inv (unr k g v _ (hg v hv))]
  obtain ⟨H, t, d, e⟩ : ∃ (H : ℂ → ℂ) (t : ℝ), DifferentiableOn ℂ H {s | 0 < s.re} ∧ IsEuler S (fun v => eulerFactorPolynomial (tn a b v)) fun s => H s / (s - 1 - t * I) := by
    rcases h with ⟨t, -, e⟩ | ⟨-, e⟩
    · exact ⟨H, t, d, (c _).1 e⟩
    · refine ⟨fun s => H s * (s - 1), 0, d.mul (by fun_prop), fun s hs => ?_⟩
      have : s - 1 ≠ 0 := fun z => by rw [sub_eq_zero.1 z] at hs; norm_num at hs
      simpa [this] using (c _).1 e s hs
  refine ⟨H, {t}, ⟨⟨_, (IsCuspidalSystemOfRank.flat ⟨f, rfl, hf⟩).tn (IsCuspidalSystemOfRank.flat ⟨g, rfl, hg⟩)⟩, d, by simpa using e⟩, fun s s1 s2 => le_trans ?_
    (rankin_selberg_order_of_vanishing k ι A μ Φ hμ hΦ f g S a b H t s u hf hg d e s1 s2)⟩
  exact_mod_cast Finset.single_le_sum (f := fun w => (tR (Φ f w) (Φ g w)).count (0, -s)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
omit hΦ hμ

theorem s_phi : St_phi := by
  intro eu mv
  have := s_Ra_adelesLocallyCompact GaussianRationalField
  have cy := FormsAsCovers.Close.cyclotomic
  have : IsTotallyComplex GaussianRationalField := IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) GaussianRationalField (by norm_num)
  obtain ⟨A, hA⟩ := s_ArchimedeanParameters_St_arC GaussianRationalField
  obtain ⟨μ, hμ⟩ := s_ArchimedeanParameters_St_sd.2
  obtain ⟨Φ, hΦ⟩ := s_ArchimedeanParameters_St_phC GaussianRationalField _ A μ hμ
  obtain ⟨τ, hτ⟩ : ∃ τ : GaussianRationalField →+* ℂ, (InfinitePlace.mk τ).embedding = τ := ⟨(Classical.arbitrary (InfinitePlace GaussianRationalField)).embedding, by rw [InfinitePlace.mk_embedding]⟩
  obtain ⟨F, hF⟩ : ∃ F : Sys ℚ → Multiset CharacterEntry, ∀ γ Y, Has Y (res GaussianRationalField γ) → F γ = ∑ i, Φ (Y.f i) (.mk τ) :=
    ⟨fun γ => if h : ∃ Y, Has Y (res GaussianRationalField γ) then (∑ i, Φ (h.choose.f i)) (.mk τ) else 0, fun γ Y h => by
      have e : ∃ Y, Has Y (res GaussianRationalField γ) := ⟨Y, h⟩
      beta_reduce
      rw [dite_eq_left e, phi_eq hΦ e.choose_spec h, Finset.sum_apply]⟩
  have ex := fun γ h => has (mv.ir.up γ h)
  refine ⟨F, fun γ h => ?_, fun γ h => ?_, fun γ h => ?_, fun γ δ h h' => ?_⟩ <;> obtain ⟨Y, hY⟩ := ex γ h <;> rw [hF γ Y hY]
  · refine ⟨(map_sum (Multiset.mapAddMonoidHom _) _ _).trans (Finset.sum_congr rfl fun i _ => hΦ.mir _ _), fun x hx => ?_⟩
    obtain ⟨i, -, hx⟩ := Multiset.mem_sum.1 hx
    exact hΦ.ht _ _ x hx
  · choose g hg using fun i => twists_and_conjugates_conjugation GaussianRationalField (Y.f i)
    rw [hF _ _ (has_of hY g conj (fun v => by simp [res, cj]) fun i => .of_forall (hg i))]
    exact (Finset.sum_congr rfl fun i _ => hΦ.dual _ _ _ ((eigen hY i).mono fun v ⟨a, s⟩ => ⟨a, s, conj_inv (unr GaussianRationalField _ v a s) ▸ hg i v a s⟩)).trans
      (map_sum (Multiset.mapAddMonoidHom _) _ _).symm
  · choose g sg hg using fun i => phi_inf hμ hΦ (eigen hY i)
    have hZ := has_of hY g id (fun v => (Multiset.map_id _).symm) fun i => (sg i).mono fun v ⟨b, x, y⟩ a s => by
      rwa [Multiset.map_id, ← FunctorialLifts₂.sat_eq s, FunctorialLifts₂.sat_eq x]
    obtain ⟨L'', l2, e2⟩ := (exact_transfers_aux_one GaussianRationalField).2.2.1 _ _ hZ.2
    obtain ⟨W, hW⟩ := has h
    obtain ⟨L, l, -⟩ := (exact_transfers_aux_one ℚ).2.2.1 _ _ hW.2
    obtain ⟨L', l1, e1⟩ := s_ExactTransfers_St_hlR ℚ GaussianRationalField mv.1 γ L l
    obtain rfl := (exact_transfers_aux_one GaussianRationalField).1 _ _ _ _ l1 l2 .rfl
    convert l with σ
    rw [Subsingleton.elim σ (τ.comp (algebraMap ℚ GaussianRationalField)), ← e1 mv.2.2 addI mv.2.1 τ]
    refine e2 τ _ ⟨fun i => (Φ (Y.f i) (.mk τ)).map (rA ℂ), fun i => ⟨fun e => ?_, fun e c x => hA _ _ e c (hτ.symm ▸ x) ▸ hg i _⟩, by
      simp only [Pi.zero_apply, ofReal_zero, add_zero, Multiset.map_id']
      exact map_sum (Multiset.mapAddMonoidHom (rA ℂ)) _ _⟩
    have z := ((IsCyclotomicExtension.zeta_spec 4 ℚ GaussianRationalField).pow (by norm_num) (show 4 = 2 * 2 from rfl)).eq_neg_one_of_two_right
    have := congrArg (fun x => e (algebraMap GaussianRationalField _ x)) z
    simp only [map_pow, map_neg, map_one] at this
    exact absurd (this ▸ sq_nonneg _ : (0 : ℝ) ≤ -1) (by norm_num)
  · obtain ⟨Z, hZ⟩ := ex δ h'
    obtain ⟨S₁, un⟩ := Steinberg.Places.additiveCharacter_unramified_off_finite (k := GaussianRationalField)
    obtain ⟨P₀, hP⟩ := ind_card GaussianRationalField
    obtain ⟨P, off⟩ : ∃ P : Finset (Pl ℚ), ∀ p ∉ P, p ∉ P₀ ∧ ∀ w : Pl GaussianRationalField, w.under (𝓞 ℚ) = p → w ∉ S₁ ∧ Y.HasIsobaricSatakeParameters w (res GaussianRationalField γ w) ∧ Z.HasIsobaricSatakeParameters w (res GaussianRationalField δ w) :=
      ⟨(eventually_cofinite.1 ((ev_notMem P₀).and ((degs GaussianRationalField).down _ ((ev_notMem S₁).and (hY.2.and hZ.2))))).toFinset, fun p hp => by simpa using hp⟩
    obtain ⟨S, o⟩ := (numberFieldPlaces_aux_holds ℚ GaussianRationalField).1 P
    have of := fun w (hw : w ∉ S) => (off _ fun c => hw ((o w).2 c)).2 w rfl
    have par {Y : RealIsobaricSum GaussianRationalField} {γ} (h : Has Y γ) (s : ∀ w ∉ S, Y.HasIsobaricSatakeParameters w (γ w)) : Fam S γ (fun i => FunctorialLifts₂.sat (Y.f i)) (fun i => (Y.f i).n) ∧ ∀ i, Par (Y.f i) S (FunctorialLifts₂.sat (Y.f i)) :=
      have p : ∀ i, Par (Y.f i) S (FunctorialLifts₂.sat (Y.f i)) := fun i w hw => ((FunctorialLifts₂.members h.1 (s w hw)).1 _ (Multiset.mem_map_of_mem _ (Finset.mem_univ i))).sat
      ⟨⟨fun i => ⟨_, rfl, p i⟩, fun w hw => by rw [← (FunctorialLifts₂.members h.1 (s w hw)).2, FunctorialLifts₂.sy_map_univ_eq_sum_sat]⟩, p⟩
    obtain ⟨f1, p1⟩ := par hY fun w hw => (of w hw).2.1
    obtain ⟨f2, p2⟩ := par hZ fun w hw => (of w hw).2.2
    choose H U m ord using fun p : Fin Y.r × Fin Z.r => phi_zero hμ hΦ (un S fun w hw => by_contra fun c => (of w c).1 hw) (p1 p.1) (p2 p.2) (.mk τ)
    have cd : ∀ w ∉ S, (res GaussianRationalField (tn γ δ) w).card = Y.rank * Z.rank ∧ ∀ z ∈ res GaussianRationalField (tn γ δ) w, ‖z‖ = 1 := fun w hw => by
      rw [baseChange_tensorSystem, tn, card_tensorMultiset, (f1.card w hw).1, (f2.card w hw).1]
      exact ⟨rfl, norm_eq_one_of_mem_ten (f1.card w hw).2 (f2.card w hw).2⟩
    have fl : Flat S _ _ := fun w hw => ⟨(cd w hw).1.le, (cd w hw).2⟩
    have M := HasMeromorphicFactorization.prod Finset.univ m fl fun w hw => by
      rw [baseChange_tensorSystem, tn, f1.2 w hw, f2.2 w hw, finsetSum_tensorMultiset, Fintype.sum_prod_type]
      simp only [tn, tensor_comm₃ (FunctorialLifts₂.sat (Y.f _) w), finsetSum_tensorMultiset]
    refine ⟨P, _, _, ⟨⟨_, fun p hp => (hP p (off p hp).1 _ _ fun w hw => cd w fun c => hp (hw ▸ (o w).1 c)).imp_left Eq.le⟩, M.2.1, (eu GaussianRationalField P S _ _ o fl _).1 M.2.2⟩,
      fun s s1 s2 => ?_⟩
    rw [order_prod _ fun p => (m p).2.1.analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds (show 0 < s.re by linarith)), hF δ Z hZ, tR_sum,
      Multiset.count_sum', Nat.cast_sum]
    exact Finset.sum_le_sum fun p _ => ord p s s1 s2

end GeneralLinearForms.NoTransfers
