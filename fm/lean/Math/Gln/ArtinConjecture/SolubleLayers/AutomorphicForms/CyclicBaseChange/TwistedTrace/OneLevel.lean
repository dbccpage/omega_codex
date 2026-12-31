import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.TwistedTrace.TermsOfBothSides
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.TwistedTrace.TwistedCharacter
noncomputable section
open MeasureTheory Filter Matrix NumberField Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes)
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison
open scoped Classical
namespace ArtinSoluble.X.CyclicBaseChange₂.Tr
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {m n d : ℕ} {u : Pl F} {w : Pl L}

theorem isTw_zero (e : SimpleTraceFormula.LocalCyclicExtension u w d) (P : Rp (GLv (Fin n) w)) : IsTw e P 0 := by constructor <;> simp

open scoped ComplexOrder in
theorem level [IsTotallyComplex F] [Algebra F L] [IsGalois F L] {σ : L ≃ₐ[F] L} (pr : (m + 1).Prime) (fr : Module.finrank F L = m + 1) (ord : orderOf σ = m + 1)
    (hn : 0 < n) {e : SimpleTraceFormula.LocalCyclicExtension u w (m + 1)} (ex : IsExt e.ι) (nu : ¬ SimpleTraceFormula.Splits L u) (gen : ∀ g, e.θ n g = cp w (AutomorphicRepresentationsGL.cjE σ.toRingEquiv (finitePlaceEmbeddingGL w g)).2)
    {τ : Cusp F (Fin n)} (un : τ.Unitary) (sph : ∀ᶠ u in cofinite, (τ.loc u).Sph) {v} (sv : SimpleTraceFormula.Splits L v) {t : SimpleSupercuspidalType v n} {l} (hl : t.In (τ.loc v) l)
    {Q : Cusp L (Fin n)} {O : Set (GLv (Fin n) u)} (hO : O ∈ 𝓝 1)
    (up : ∀ P : Cusp L (Fin n), P.Unitary → (∀ᶠ u in cofinite, ∀ w (ι : Fv F u ≃+* Fv L w), IsExt ι.toRingHom → IsIsomorphicRep (τ.loc u) (pb (P.loc w) ι)) → P = Q)
    (down : ∀ π : Cusp F (Fin n), π.Unitary → (∀ᶠ u in cofinite, SimpleTraceFormula.Splits L u → IsIsomorphicRep (τ.loc u) (π.loc u)) → t.In (π.loc v) l ∧
      ∀ f, IsLocallyConstantCompactSupport₂ f → (∀ g, f g ≠ 0 → g ∈ O) → trR (mv n u) (π.loc u) f = trR (mv n u) (τ.loc u) f)
    (U₀ : OpenSubgroup (GLv (Fin n) u)) (V₀ : OpenSubgroup (GLv (Fin n) w)) :
    ∃ Λ, IsTw e (Q.loc w) Λ ∧ ∀ φ f, Matches e φ f → (∀ g, f g ≠ 0 → g ∈ O) → BiInv U₀.1 f → BiInv V₀.1 φ → Λ φ = trR (mv n u) (τ.loc u) f := by
  obtain ⟨c, hc, hτ⟩ := BaseChangeLocalConclusion.exists_triv un (d := (m : ℝ) + 1) (by positivity)
  have hc' : 0 < ((m : ℝ) + 1) * c := by positivity
  obtain ⟨sF⟩ := ex_sd F hn hc'
  obtain ⟨sL⟩ := ex_sd L hn hc
  obtain ⟨I, hI, -⟩ := twistedKernelTraceFormula_of_traceCalculus traceCalculus_holds _ _ sL.μ sL.D (AdelicUnipotentRadicals L n) sL.hD (((soft L n).fd hn c hc sL.μ inferInstance).2 _ sL.hD)
    ((soft L n).disc hn c hc) _ ((soft L n).aut hn c hc sL.μ inferInstance σ.toRingEquiv)
  obtain ⟨l1, l2, l3, l4, -, l6⟩ := local_field_facts_hold F L σ m n pr fr ord hn
  obtain ⟨h, lam, hh, l0, eg, pos⟩ := SpectralComparison.pos F n _ sF hn hc' τ hτ
  obtain ⟨S, uS, vS, hS⟩ : ∃ S : Finset (Pl F), u ∈ S ∧ v ∈ S ∧ ∀ x ∉ S, (τ.loc x).Sph ∧ SimpleTraceFormula.Unram L x :=
    ⟨{u, v} ∪ (eventually_cofinite.1 (sph.and l4)).toFinset, by simp +contextual⟩
  obtain ⟨J, Φ, V, lv⟩ := lev desc1 loct_holds₂ hn σ l1 l2 l3 l6 τ.loc (good sF hn hc' hτ) t hl S vS fun u x => (hS u x).1
  obtain ⟨a1, a2⟩ := arch F L σ m n pr fr ord hn h hh
  obtain ⟨J', Jle, Jco, Jeq, Jin⟩ := exists_deeper lv.co (inter_mem hO U₀.mem_nhds_one)
  obtain ⟨V', Vle, Vco, Veq, Vin⟩ := exists_deeper lv.coV V₀.mem_nhds_one
  have fin := auxiliaryStatement_holds F n _ sF hn hc' h lam J' hh l0 Jco (by
    filter_upwards [S.eventually_cofinite_notMem, eventually_cofinite_ne u] with x a b using (Jeq x b).trans (lv.K x a))
  obtain ⟨W, tF⟩ := exists_test fin fun π u => u ≠ v → SimpleTraceFormula.Splits L u → IsIsomorphicRep (τ.loc u) (π.loc u)
  obtain ⟨W', tL⟩ := exists_test (upperField_spectral_finiteness F L σ m n pr fr ord hn c sF sL I hc hI h lam V' hh l0 Vco (by
    filter_upwards [lv.ae, eventually_cofinite_ne w] with x a b using (Veq x b).trans a))
    fun P u => u ≠ v → ∀ w (ι : Fv F u ≃+* Fv L w), IsExt ι.toRingHom → IsIsomorphicRep (τ.loc u) (pb (P.loc w) ι)
  obtain ⟨T, N, sub, sp, ns, NS, vT, uN, WT, WT'⟩ : ∃ T N : Finset (Pl F), S ⊆ T ∪ N ∧ (∀ u ∈ T, SimpleTraceFormula.Splits L u) ∧ (∀ u ∈ N, ¬ SimpleTraceFormula.Splits L u) ∧ N ⊆ S ∧ v ∈ T ∧ u ∈ N ∧
      (∀ u ∈ W, SimpleTraceFormula.Splits L u → u ∈ T) ∧ ∀ u ∈ W', SimpleTraceFormula.Splits L u → u ∈ T :=
    ⟨(S ∪ W ∪ W').filter (SimpleTraceFormula.Splits L), S.filter (¬ SimpleTraceFormula.Splits L ·), by simp +contextual [Finset.subset_iff, uS, vS, sv, nu, em]⟩
  obtain ⟨b⟩ := l6 T N sp ns
  obtain ⟨u, rfl⟩ : ∃ x : N, x.1 = u := ⟨⟨u, uN⟩, rfl⟩
  obtain ⟨v, rfl⟩ : ∃ x : T, x.1 = v := ⟨⟨v, vT⟩, rfl⟩
  obtain rfl := b.w_uniq u w _ ex
  have ok : Ok L T N := ⟨sp, ns, fun u x => (hS u fun y => x (sub y)).2⟩
  have dj : Disjoint T N := Finset.disjoint_left.2 fun u x y => ns u y (sp u x)
  have D := dict local_field_facts_hold Elem_holds
  obtain ⟨hw, rg, hθ, -⟩ := D F L σ m n pr fr ord hn c sF sL I hc hI T N b ok
  obtain ⟨HF, HL, H0, H1, H2, H3⟩ := separationAndCuspidalExpansion_of_places D F L σ m n pr fr ord hn c sF sL I hc hI T N b v τ ok hτ
  obtain ⟨C, C0, tri⟩ := tri geometricComparison_holds loct_holds₂ D side F L σ m n pr fr ord hn c sF sL I hc hI T N b v t J h ok lv.co hh
  have ih : Integrable h (mI F n) := (hh.cc (soft F n)).1.integrable_of_hasCompactSupport (hh.cc (soft F n)).2
  have ej : (b.le u).j n = e.j n := congrArg _ (l3 _ _ _ _ (b.le_ext u) ex)
  have eθ : (b.le u).θ n = e.θ n := MonoidHom.ext fun g => (hθ u g).trans (gen g).symm
  obtain ⟨gF, mF⟩ := (fin.subset (t := {π | Triv ((m + 1) * c) π ∧ HF π ∧ ∀ u, Fixes (π.loc u) (J' u)})
    fun π x => ⟨x.1, (H1 π x.1 x.2.1).2 h lam ih eg, x.2.2⟩).exists_finset
  have (π) (x : π ∈ gF) : ∃ a : ℂ, ∀ z f, IsAdmissibleLocalChoice {u} (fun u : N => J' u.1) (fun u => doubleCosetIndicator₄ (J u.1) 1) f → (∀ g, f u g ≠ 0 → g ∈ O) →
      HasTr (sF.p π * sF.R (ProductTestFunction₃ (wF T N) (cvF (mI F n) m fun _ => h) (fF J v t z f)) * sF.p π) (l ^ z * (a * trR (mv n _) (τ.loc u.1) (f u))) := by
    obtain ⟨x, y, z⟩ := (mF π).1 x
    obtain ⟨iso, tr⟩ := down π (BaseChangeLocalConclusion.unit_of_triv hc'.ne' x) ((eventually_cofinite_ne v.1).mono
      (tF π ⟨x, (H1 π x y).2 h lam ih eg, z⟩ fun u a n s => (H1 π x y).1 ⟨u, WT u a s⟩ (ne_of_apply_ne Subtype.val n)))
    exact (hasTrace_term_baseField sF hn hc' dj lv.co Jco a1 u x iso).imp fun a k z f cf o => tr _ (cf.1 u) o ▸ k z f cf
  choose! a term using this
  have a0 : ∑ π ∈ gF, a π ≠ 0 := fun z => by
    have fix (x) := fix_le (Jle x) (lv.fix x)
    have k (π x) := pos m T N v t J J' dj (fun u => ⟨lv.co u, Jco u⟩) π _ ((mF π).1 x).1 (term π x 0 (fun u => doubleCosetIndicator₄ (J' u.1) 1)
      ⟨fun _ => doubleCoset_locConstCompact (Jco _) _, fun x n => congrArg (doubleCosetIndicator₄ · 1) (Jeq _ (by simpa using n)), fun _ _ => doubleCosetIndicator_biInvariant _⟩ fun g n => by
        obtain ⟨x, mx, y, my, rfl⟩ := (ite_ne_right_iff.1 n).1
        exact (Jin _ (mul_mem (mul_mem mx (one_mem _)) my)).1)
    have mem := (mF τ).2 ⟨hτ, H0, fix⟩
    exact (k τ mem).2.2 rfl ⟨l, hl⟩ (fun _ _ _ => lv.fix _) (fun _ _ => fix _) (fun u x => (hS u fun y => x (sub y)).1)
      ((Finset.sum_eq_zero_iff_of_nonneg fun π x => Complex.nonneg_iff.2 ⟨(k π x).1, (k π x).2.1.symm⟩).1 (by simp [← Finset.sum_mul, z]) τ mem)
  obtain ⟨gL, Λ, tw, mL, left⟩ : ∃ (gL : Finset _) (Λ : _), IsTw (b.le u) (Q.loc (b.w u)) Λ ∧ (Triv c Q → HL Q → Q ∈ gL) ∧
      ∀ φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ, IsLocallyConstantCompactSupport₂ (φ u) → (∀ x ≠ u, φ x = Φ x.1 _) → ∑ _ ∈ gL, Λ (φ u) = Λ (φ u) ∧ ∀ P ∈ gL, Triv c P ∧ HL P ∧
        HasTr (sL.p P * (cl I * sL.R (ProductTestFunction₃ (placesAboveIndexed b) (ArchimedeanTensorPower b h) (fL b J v t (Pi.single 0 1) φ))) * sL.p P) (Λ (φ u)) := by
    by_cases x : Triv c Q ∧ HL Q
    · obtain ⟨Λ, tw, k⟩ := exists_tw pr fr ord hn hc hI b ok (a2 T N b) lv.co v t (Pi.single 0 1) (fun u => lv.lcc u.1 _) u x.1
      exact ⟨{Q}, Λ, tw, by simp, fun φ l e => ⟨Finset.sum_singleton .., fun P m => Finset.mem_singleton.1 m ▸ ⟨x.1, x.2, k φ l e⟩⟩⟩
    · exact ⟨∅, 0, isTw_zero .., fun a b => (x ⟨a, b⟩).elim, fun _ _ _ => ⟨rfl, nofun⟩⟩
  refine ⟨fun φ => Λ φ / (C * (l * ∑ π ∈ gF, a π)), ⟨fun _ _ a b => by rw [tw.add _ _ a b, add_div], fun _ _ a => by rw [tw.smul _ _ a, mul_div_assoc],
    fun _ a b => by rw [tw.zero _ a b, zero_div], fun _ _ a => by rw [← eθ, tw.inv _ _ a]⟩, fun φ f M o bf bφ => ?_⟩
  obtain ⟨f, rfl, ef⟩ : ∃ f' : ∀ u : N, GLv (Fin n) u.1 → ℂ, f' u = f ∧ ∀ x ≠ u, f' x = doubleCosetIndicator₄ (J x.1) 1 :=
    ⟨Function.update (fun x => doubleCosetIndicator₄ (J x.1) 1) u f, Function.update_self .., fun _ n => Function.update_of_ne n ..⟩
  obtain ⟨φ, rfl, eφ⟩ : ∃ φ' : ∀ u : N, GLv (Fin n) (b.w u) → ℂ, φ' u = φ ∧ ∀ x ≠ u, φ' x = Φ x.1 _ :=
    ⟨Function.update (fun x => Φ x.1 _) u φ, Function.update_self .., fun _ n => Function.update_of_ne n ..⟩
  have k (x : N) : Matches (b.le x) (φ x) (f x) ∧ BiInv (J' x.1) (f x) ∧ BiInv (V' (b.w x)) (φ x) := by
    obtain rfl | n := eq_or_ne x u
    · exact ⟨⟨M.1, M.2, by rw [ej, eθ]; exact M.3⟩, fun g m => bf g (Jin g m).2, fun g m => bφ g (Vin g m)⟩
    rw [ef x n, eφ x n]
    exact ⟨⟨lv.lcc _ _, doubleCoset_locConstCompact (lv.co _) _, lv.mt _ (NS x.2) (ns _ x.2) _ _ (b.le_ext x) (hθ x)⟩, fun g m => doubleCosetIndicator_biInvariant _ g (Jle _ m),
      fun g m => lv.bi _ (NS x.2) (ns _ x.2) _ _ (b.le_ext x) g (Vle _ m)⟩
  have id := H3 _ _ _ gF gL _ _ (tri (Pi.single 0 1) φ f 1 (by simpa using isCoprime_one_left) fun x => ⟨(k x).1.1, (k x).1.2, (k x).1.3⟩)
    (fun π x => ⟨((mF π).1 x).1, ((mF π).1 x).2.1, term π x _ f ⟨fun x => (k x).1.2, fun x n => ef x (by simpa using n), fun x _ => (k x).2.1⟩ o⟩)
    (fun π n x y => operator_vanishes_baseField sF hn hc' dj sub lv Jle a1 x (H1 π x y).1 (fun z => n ((mF π).2 ⟨x, y, z⟩)) _ (fun x => (k x).1.2) fun x => (k x).2.1)
    (left φ M.1 eφ).2 fun P n x y => operator_vanishes_extensionField sL hn hc b sub lv Vle l1 hw rg (a2 T N b) x (fun k => (H2 P x y k).1) (fun z => ?_) _ (fun x => (k x).1.1) fun x => (k x).2.2
  · rw [(left φ M.1 eφ).1, ← Finset.mul_sum, ← Finset.sum_mul, Fintype.sum_pi_single', zpow_one] at id
    exact div_eq_of_eq_mul (mul_ne_zero C0 (mul_ne_zero ((((simpleSupercuspidal_types F _ n (mv n _) hn).2 t).2.2 _ (good sF hn hc' hτ _)).2 l hl).1 a0)) (id.trans (by
      simp only [Pi.one_apply, Finset.prod_const_one]; ring))
  suffices P = Q by subst this; exact n (mL x y)
  refine up P (BaseChangeLocalConclusion.unit_of_triv hc.ne' x) ((eventually_cofinite_ne v.1).mono (tL P ⟨x, ⟨T, N, b, fun k => (H2 P x y k).2 h lam ih eg⟩, z⟩ fun u a n w ι ex => ?_))
  have hu := WT' u a ⟨w, _, ex, ι.surjective⟩
  obtain ⟨k, rfl, -⟩ := b.wT_all ⟨u, hu⟩ w _ ex
  obtain rfl := RingEquiv.toRingHom_injective (l3 _ u _ _ ex (b.ιT_ext ⟨u, hu⟩ k).1)
  exact (H2 P x y k).1 ⟨u, hu⟩ (ne_of_apply_ne Subtype.val n)

end ArtinSoluble.X.CyclicBaseChange₂.Tr
