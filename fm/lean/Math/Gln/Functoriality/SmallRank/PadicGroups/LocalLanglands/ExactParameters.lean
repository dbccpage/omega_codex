import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.AutomorphicForms.CMFields.GlobalInduction
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.TraceNormFormulas
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.GaloisConjugates
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
def SmP {x : Pt} (φ : Par x) : Prop := ∀ a ∈ φ, |a.2| < 1 / 2
def ExP : Prop := ∀ (x : Pt) (φ φ' : Par x), SmP φ → SmP φ' → sup φ = sup φ' → φ = φ'
def UnitaryCuspidalParameters : Prop := SupercuspidalCorrespondenceExists → ∀ (k : Fld) [NumberField k] (π : CF k) (v : AutomorphicTensorProduct.Pl k), π.f.Unitary → SmP (π.f.par (ptV k v)) ∧
  (TensorProductLocalParameters.TpF π v ↔ ∀ a ∈ π.f.par (ptV k v), a.2 = 0) ∧
  ((∀ c ∈ supp (localComponentClass π.f v), Ex c 0) ↔ ∀ a ∈ sup (π.f.par (ptV k v)), a.2 = 0) ∧
  ((π.f.loc v).Sph → (TensorProductLocalParameters.TpS π v ↔ ∀ a ∈ π.f.par (ptV k v), a.2 = 0))
def ParameterRestrictionInduction : Prop := ∀ (x y : Pt) (s : G), x.k ≤ y.k → s ∈ Gal x.k → y.P = s • x.P →
  (∀ φ, chP y (resP x y s φ) = restrictConjCharacter y.W s (chP x φ) ∧ (SmP φ → SmP (resP x y s φ))) ∧
  ∀ φ, chP x (indP x y s φ) = restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W (chP y φ)) ∧ (SmP φ → SmP (indP x y s φ))
section
variable {k k' : Fld} [NumberField k] [NumberField k']
abbrev isobaricParamAtPlace (A : Isob k) (v : AutomorphicTensorProduct.Pl k) : Par (ptV k v) := parI (ptV k v) A
def IsResF (h : k ≤ k') (A : Isob k) (A' : Isob k') : Prop := ∀ v w, PlaceLiesOver₆ h v w →
  isobaricParamAtPlace A' w = resP (ptV k v) (ptV k' w) (mv (ptV k v) (ptV k' w)) (isobaricParamAtPlace A v)
def IsIndF (h : k ≤ k') (B : Isob k') (A : Isob k) : Prop := ∀ v, isobaricParamAtPlace A v = indFin h (isobaricParamAtPlace B) v
end
def T3x : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (X Z B : Isob k) (v : AutomorphicTensorProduct.Pl k), AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → AutomorphicTensorProduct.Unit B → IsWeakTensorProduct₂ X Z B →
  (∀ a ∈ isobaricParamAtPlace X v, a.2 = 0) → isobaricParamAtPlace B v = tenP (isobaricParamAtPlace X v) (isobaricParamAtPlace Z v)
def BcX : Prop := ForallCyclicUnramifiedCM fun k k' _ _ _ _ _ _ _ _ C => Base k → ∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' →
  (WBC C.le A A' → IsResF C.le A A') ∧ (IsWeakAutomorphicInduction C.le A' A → IsIndF C.le A' A)
def BcG : Prop := TensorProductLocalParameters.CMInductionBaseChangeExist → TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (K : Fld) [NumberField K] [IsCMField K] (h : k ≤ K), IsUnramifiedCMField K →
  ∀ (A : Isob k) (A' : Isob K), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → (WBC h A A' → IsResF h A A') ∧ (IsWeakAutomorphicInduction h A' A → IsIndF h A' A)
def VirtualInductionSum : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (A : Isob k) (F F' : Multiset (UnitaryHeckeCharacterOver k)), Real A (fun P => RR F P - RR F' P) →
  ∀ P hP, wI (PolarisedDeformation.pt k P hP) A + RR F' P = RR F P
def ArtinFinitePlaces : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (N : ℕ) (ρ : Gal k →* Mat N ℂ) (A : Isob k), Continuous ρ →
  Real A (fun P => restrictConjCharacter (WW k P) 1 (WeilDeligneTheory.ch ρ)) → ∀ v, ∃ V : WeilDeligneRep₂ k (ptV k v).P ℂ N, V.N = 0 ∧
    (∀ w (g : Gal k), (g : G) = w.1 → V.ρ w = ρ g) ∧ isobaricParamAtPlace A v = V.par
def ExX : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (h : k ≤ k') (A : Isob k) (A' : Isob k') v w, AutomorphicTensorProduct.Unit A →
  AutomorphicTensorProduct.Unit A' → IsExactAtSplitPlaces h A A' → PlaceLiesOver₆ h v w → (∃ e, IsSplitCompletionIso (incl h) v w e) →
  isobaricParamAtPlace A' w = resP (ptV k v) (ptV k' w) (mv (ptV k v) (ptV k' w)) (isobaricParamAtPlace A v)
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
namespace exp
variable {x : Pt}
theorem mem_sup {φ : Par x} {c : (locOf x).Irr × ℝ} : c ∈ sup φ ↔
    ∃ a ∈ φ, ∃ j : ℕ, j ≤ a.1.2 ∧ c = ((a.1.1, 0), a.2 + ((a.1.2 : ℝ) / 2 - j)) := by
  simp only [sup, Multiset.mem_bind, Multiset.mem_map, Multiset.mem_range]
  constructor
  · rintro ⟨a, ha, j, hj, rfl⟩
    refine ⟨a, ha, j, Nat.lt_succ_iff.1 hj, ?_⟩
    show ((a.1.1, 0), a.2 + ((((a.1.2 + 1 : ℕ) : ℝ) - 1) / 2 - j)) = _
    push_cast; ring_nf
  · rintro ⟨a, ha, j, hj, rfl⟩
    refine ⟨a, ha, j, Nat.lt_succ_iff.2 hj, ?_⟩
    show ((a.1.1, 0), a.2 + ((((a.1.2 + 1 : ℕ) : ℝ) - 1) / 2 - j)) = _
    push_cast; ring_nf
theorem sup_cons (p : (locOf x).Irr × ℝ) (φ : Par x) : sup (p ::ₘ φ) = sup {p} + sup φ := by
  simp [sup, Multiset.cons_bind]
theorem key {φ' : Par x} (h : SmP φ') {p : (locOf x).Irr × ℝ} (hm : ∀ q ∈ φ', q.1.2 ≤ p.1.2)
    (hs : ∀ c ∈ sup ({p} : Par x), c ∈ sup φ') : p ∈ φ' := by
  obtain ⟨⟨a, n⟩, t⟩ := p
  have top := hs _ (mem_sup.2 ⟨_, Multiset.mem_singleton_self _, 0, Nat.zero_le _, rfl⟩)
  have bot := hs _ (mem_sup.2 ⟨_, Multiset.mem_singleton_self _, n, le_rfl, rfl⟩)
  obtain ⟨⟨⟨b, m⟩, r⟩, hq, i, hi, e⟩ := mem_sup.1 top
  obtain ⟨⟨⟨b', m'⟩, r'⟩, hq', i', hi', e'⟩ := mem_sup.1 bot
  have g : b = a := congrArg (fun c : (locOf x).Irr × ℝ => (c.1 : IrrF x).1) e.symm
  have g' : b' = a := congrArg (fun c : (locOf x).Irr × ℝ => (c.1 : IrrF x).1) e'.symm
  subst g
  subst g'
  replace e := congrArg Prod.snd e
  replace e' := congrArg Prod.snd e'
  simp only at e e'
  have l := abs_lt.1 (h _ hq)
  have l' := abs_lt.1 (h _ hq')
  have mm := hm _ hq
  have mm' := hm _ hq'
  simp only at l l' mm mm' hi hi'
  have D : (((2 * n - m + m' + 2 * i - 2 * i' : ℤ)) : ℝ) = 2 * (r - r') := by
    push_cast; push_cast at e e'; linarith
  have D1 : (2 * n - m + m' + 2 * i - 2 * i' : ℤ) < 2 := by
    have : (((2 * n - m + m' + 2 * i - 2 * i' : ℤ)) : ℝ) < ((2 : ℤ) : ℝ) := by rw [D]; push_cast; linarith
    exact_mod_cast this
  have c : (i = 0 ∧ m = n) ∨ (i' = n ∧ m' = n) := by omega
  rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have : r = t := by push_cast at e; linarith
    exact this ▸ hq
  · have : r' = t := by linarith
    exact this ▸ hq'
theorem aux : ∀ (N : ℕ) (φ φ' : Par x), φ.card = N → SmP φ → SmP φ' → sup φ = sup φ' → φ = φ' := by
  intro N
  induction N with
  | zero =>
    intro φ φ' c _ _ e
    obtain rfl := Multiset.card_eq_zero.1 c
    refine (Multiset.eq_zero_of_forall_notMem fun a ha => ?_).symm
    have : _ ∈ sup φ' := mem_sup.2 ⟨a, ha, 0, Nat.zero_le _, rfl⟩
    rw [← e] at this
    simp [sup] at this
    exact (Multiset.notMem_zero _ this)
  | succ N ih =>
    intro φ φ' c s s' e
    have ne : φ + φ' ≠ 0 := fun z => by
      have := congrArg Multiset.card z
      simp [c] at this
    obtain ⟨p, hp, hm⟩ := Multiset.exists_max_image (fun a : (locOf x).Irr × ℝ => (a.1 : IrrF x).2) ne
    have sub : ∀ {ψ : Par x}, p ∈ ψ → ∀ c ∈ sup ({p} : Par x), c ∈ sup ψ := fun {ψ} m c hc => by
      obtain ⟨ψ', rfl⟩ := Multiset.exists_cons_of_mem m
      rw [sup_cons]; exact Multiset.mem_add.2 (Or.inl hc)
    have h1 : p ∈ φ ∧ p ∈ φ' := by
      rcases Multiset.mem_add.1 hp with m | m
      · exact ⟨m, key s' (fun q hq => hm q (Multiset.mem_add.2 (Or.inr hq))) (e ▸ sub m)⟩
      · exact ⟨key s (fun q hq => hm q (Multiset.mem_add.2 (Or.inl hq))) (e ▸ sub m), m⟩
    obtain ⟨ψ, rfl⟩ := Multiset.exists_cons_of_mem h1.1
    obtain ⟨ψ', rfl⟩ := Multiset.exists_cons_of_mem h1.2
    rw [sup_cons, sup_cons] at e
    rw [ih ψ ψ' (by simpa using c) (fun a m => s a (Multiset.mem_cons_of_mem m))
      (fun a m => s' a (Multiset.mem_cons_of_mem m)) (add_left_cancel e)]
end exp
theorem exP : ExP := fun _ φ φ' s s' e => exp.aux _ φ φ' rfl s s' e
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
namespace ParameterRestrictionInduction₂
variable {x y : Pt} {s : G}
theorem tau_eq_tau_conj_of_over (o : WeilDeligneTheory.Ov x y s) {g : G} (hg : g ∈ y.W) : WeilDeligneTheory.tau weil y g = WeilDeligneTheory.tau weil x (s⁻¹ * g * s) :=
  Units.ext (by simpa [WeilDeligneTheory.tau] using o.nrm weil (1 / 2) hg)
theorem paramChar_restrict_of_over (o : WeilDeligneTheory.Ov x y s) (φ : Par x) : chP y (resP x y s φ) = restrictConjCharacter y.W s (chP x φ) := funext fun g => by
  by_cases hg : g ∈ y.W
  · rw [parameterCharacter_eq_invariant weil y]
    refine (Z_res weil o φ _ g).trans ?_
    rw [restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem hg, parameterCharacter_eq_invariant weil x, tau_eq_tau_conj_of_over o hg]
  · rw [parameterCharacter_eq_invariant weil y]
    exact (Z_not y _ _ hg).trans (restrictConjCharacter_of_not_mem hg).symm
theorem paramChar_induced (o : WeilDeligneTheory.Ov x y s) (φ : Par y) :
    chP x (indP x y s φ) = restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W (chP y φ)) := funext fun g => by
  obtain ⟨T, _, r, hr⟩ := o.reps weil
  have hb := isWeilCharacter_iff.1 (recs.isWeilChar_paramChar φ)
  rw [parameterCharacter_eq_invariant weil x, o.ind_eq weil hr hb]
  refine (Z_ind weil o hr φ _ g).trans (Finset.sum_congr rfl fun τ _ => ?_)
  by_cases e : (s⁻¹ * r τ)⁻¹ * g * (s⁻¹ * r τ) ∈ y.W
  · have a := o.nrm weil (1 / 2) e
    have m : s⁻¹ * r τ * s ∈ x.W := (o.memW weil).1 (hr.mem τ)
    have c := nrm_conj weil (x := x) (1 / 2 : ℂ) ((weil.le x).2 m) g
    have e2 : WeilDeligneTheory.tau weil x g = WeilDeligneTheory.tau weil y ((s⁻¹ * r τ)⁻¹ * g * (s⁻¹ * r τ)) := Units.ext (by
      simp only [WeilDeligneTheory.tau, Units.val_mk0, a, ← c]
      simp only [mul_inv_rev, inv_inv, mul_assoc])
    rw [parameterCharacter_eq_invariant weil y, e2]
  · rw [parameterCharacter_eq_invariant weil y]
    exact (Z_not y φ _ e).trans (Z_not y φ _ e).symm
theorem smooth_parameter_restrict {φ : Par x} (h : SmP φ) : SmP (resP x y s φ) := fun a ha => by
  obtain ⟨b, hb, hc⟩ := Multiset.mem_bind.1 ha
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hc
  exact h b hb
theorem smooth_parameter_induce {φ : Par y} (h : SmP φ) : SmP (indP x y s φ) := fun a ha => by
  obtain ⟨b, hb, hc⟩ := Multiset.mem_bind.1 ha
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hc
  exact h b hb
end ParameterRestrictionInduction₂
theorem parameterRestrictionInduction_holds : ParameterRestrictionInduction := fun _ _ _ l m e =>
  have o : WeilDeligneTheory.Ov _ _ _ := ⟨l, m, e⟩
  ⟨fun _ => ⟨ParameterRestrictionInduction₂.paramChar_restrict_of_over o _, ParameterRestrictionInduction₂.smooth_parameter_restrict⟩, fun _ => ⟨ParameterRestrictionInduction₂.paramChar_induced o _, ParameterRestrictionInduction₂.smooth_parameter_induce⟩⟩
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
namespace ParameterRestrictionInduction₂
theorem smooth_parI (U : UnitaryCuspidalParameters) (S : SupercuspidalCorrespondenceExists) {k : Fld} [NumberField k] {A : Isob k} (u : AutomorphicTensorProduct.Unit A) (v : AutomorphicTensorProduct.Pl k) :
    SmP (isobaricParamAtPlace A v) := fun a ha => by
  obtain ⟨π, hπ, h⟩ := Multiset.mem_bind.1 ha
  exact (U S k π v (u π hπ)).1 a h
theorem par_eq (E : ExP) {x : Pt} {φ φ' : Par x} (h : SmP φ) (h' : SmP φ') (e : chP x φ = chP x φ') : φ = φ' :=
  E x φ φ' h h' ((recs.paramChar_eq_iff_support_eq φ φ').1 e)
theorem smP_tenP {x : Pt} {φ φ' : Par x} (h0 : ∀ a ∈ φ, a.2 = 0) (h : SmP φ') : SmP (tenP φ φ') := fun a ha => by
  obtain ⟨b, hb, h1⟩ := Multiset.mem_bind.1 ha
  obtain ⟨c, hc, h2⟩ := Multiset.mem_bind.1 h1
  obtain ⟨d, -, rfl⟩ := Multiset.mem_map.1 h2
  simpa [h0 b hb] using h c hc
theorem isobaricChar_smul_prime (S : SupercuspidalCorrespondenceExists) (T : ReciprocityTransport) (x : Pt) {s : G} {P' : Ideal Zb} (e : P' = s • x.P) (hP : P'.IsMaximal) (ho)
    (hs : s ∈ Gal x.k) (A : Isob x.k) :
    wI ⟨x.k, x.fd, x.v, P', hP, ho⟩ A = restrictConjCharacter (WW x.k P') s (wI x A) := by
  subst e; exact (T S).2 x s hP ho A hs
theorem wI_mid_eq_resC (S : SupercuspidalCorrespondenceExists) (T : ReciprocityTransport) {x y : Pt} {s : G} (o : WeilDeligneTheory.Ov x y s) (A : Isob x.k) :
    wI o.mid A = restrictConjCharacter (WW x.k y.P) s (wI x A) :=
  isobaricChar_smul_prime S T x o.eq y.max _ o.mem A
theorem pt_eq (x : Pt) : PolarisedDeformation.pt x.k x.P x.max = x := by
  obtain ⟨k, fd, v, P, m, ov⟩ := x
  have e : (WeilDeligneTheory.ptP k fd P m).v = v := IsDedekindDomain.HeightOneSpectrum.ext ov
  show Pt.mk k fd (WeilDeligneTheory.ptP k fd P m).v P m _ = _
  congr
theorem d_eq {x y : Pt} (l : x.IsLocalExtension y) {e : x.K ≃+* y.K} (he : WeilDeligneTheory.F.Ex (WeilDeligneTheory.F.inc l.1) e.toRingHom) : x.D = y.D := by
  have d := WeilDeligneTheory.locDeg l ((WeilDeligneTheory.F.isExt_iff l.1).2 he)
  have f : (letI := e.toRingHom.toAlgebra; Module.finrank x.K y.K) = 1 := by
    let _ := e.toRingHom.toAlgebra
    have b : Function.Bijective (algebraMap x.K y.K) := e.bijective
    rw [← (AlgEquiv.ofBijective (Algebra.ofId x.K y.K) b).toLinearEquiv.finrank_eq, Module.finrank_self]
  rw [f] at d
  exact le_antisymm (Subgroup.relIndex_eq_one.1 d.symm) ((WeilDeligneTheory.F.ab_D l).le.trans inf_le_left)
theorem w_eq {x y : Pt} (l : x.IsLocalExtension y) (hD : x.D = y.D) : x.W = y.W := by
  rw [(weil.sub x y l).1]
  exact (inf_eq_left.2 fun g hg => by
    have : g ∈ y.D := hD ▸ (weil.le x).2 hg
    exact this.2).symm
end ParameterRestrictionInduction₂
open ParameterRestrictionInduction₂ in
theorem t3x (S : SupercuspidalCorrespondenceExists) (T : T3) (E : ExP) (U : UnitaryCuspidalParameters) : T3x := fun k _ _ hb X Z B v uX uZ uB W h0 =>
  E _ _ _ (smooth_parI U S uB v) (smP_tenP h0 (smooth_parI U S uZ v)) (@T (ptV k v) ‹IsCMField k› X Z B hb uX uZ W).2
namespace ParameterRestrictionInduction₂
variable {k k' : Fld} [NumberField k] [NumberField k'] {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {s : G}
theorem d_mid (o : WeilDeligneTheory.Ov (ptV k v) (ptV k' w) s) {e : (ptV k v).K ≃+* (ptV k' w).K} (he : BaseChangeAndInduction.IsSplitCompletionIso (incl h) v w e) :
    o.mid.D = (ptV k' w).D := d_eq o.mid_le (e := e) he
theorem isobaricChar_mid_eq_paramChar_restrict (S : SupercuspidalCorrespondenceExists) (T : ReciprocityTransport) {x y : Pt} (o : WeilDeligneTheory.Ov x y s) (hD : o.mid.D = y.D) (A : Isob x.k) :
    wI o.mid A = chP y (resP x y s (parI x A)) := by
  have hW : WW x.k y.P = y.W := w_eq (x := o.mid) (y := y) o.mid_le hD
  refine (wI_mid_eq_resC S T o A).trans ?_
  rw [paramChar_restrict_of_over o]
  exact congrArg (fun H => restrictConjCharacter H _ _) hW
end ParameterRestrictionInduction₂
open ParameterRestrictionInduction₂ in
theorem exX (S : SupercuspidalCorrespondenceExists) (eT : ExT) (T : ReciprocityTransport) (E : ExP) (U : UnitaryCuspidalParameters) : ExX := by
  intro k k' _ _ h A A' v w uA uA' B ow he
  obtain ⟨e, he⟩ := he
  have o := AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver ow
  have hD := d_mid o he
  have h1 : wI (ptV k' w) A' = wI o.mid A := eT o.mid _ o.mid_le A A' hD B
  exact par_eq E (smooth_parI U S uA' w) (smooth_parameter_restrict (smooth_parI U S uA v)) (h1.trans (isobaricChar_mid_eq_paramChar_restrict S T o hD A))
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
namespace ParameterRestrictionInduction₂
variable {x y y' : Pt} {a b c s s' : G}
theorem paramChar_eq_zero_of_not_mem (φ : Par x) {g : G} (h : g ∉ x.W) : chP x φ g = 0 := by
  rw [parameterCharacter_eq_invariant weil x]; exact Z_not x φ _ h
theorem paramChar_conj (φ : Par x) {d : G} (hd : d ∈ x.D) (g : G) : chP x φ (d⁻¹ * g * d) = chP x φ g := by
  have e : WeilDeligneTheory.tau weil x (d⁻¹ * g * d) = WeilDeligneTheory.tau weil x g := Units.ext (by
    simp only [WeilDeligneTheory.tau, Units.val_mk0]; exact nrm_conj weil _ hd g)
  rw [parameterCharacter_eq_invariant weil x, parameterCharacter_eq_invariant weil x, e]
  exact Z_cls weil φ _ hd g
theorem res_all (e : y'.P = c • y.P) (h : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr c y.k y'.k) (φ : Par y) (u : G) :
    restrictConjCharacter y'.W c (chP y φ) u = chP y φ (c⁻¹ * u * c) := by
  by_cases hu : u ∈ y'.W
  · exact restrictConjCharacter_of_mem hu
  · rw [restrictConjCharacter_of_not_mem hu, paramChar_eq_zero_of_not_mem φ fun m => hu ((AutomorphicRepresentationsGL.GaloisRepresentationBasics.trW e h).2 m)]
theorem paramChar_transport (e : y'.P = c • y.P) (h : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr c y.k y'.k) (φ : Par y) :
    chP y' (resP y y' c φ) = restrictConjCharacter y'.W c (chP y φ) := funext fun g => by
  by_cases hg : g ∈ y'.W
  · have t : WeilDeligneTheory.tau weil y' g = WeilDeligneTheory.tau weil y (c⁻¹ * g * c) := Units.ext (by
      simp only [WeilDeligneTheory.tau, Units.val_mk0, nrm, AutomorphicRepresentationsGL.GaloisRepresentationBasics.trd e h g]
      rw [show GaloisComparison.qq y'.k y'.P = GaloisComparison.qq y.k y.P from AutomorphicRepresentationsGL.GaloisRepresentationBasics.residue_card_eq e h])
    rw [parameterCharacter_eq_invariant weil y', AutomorphicRepresentationsGL.GaloisRepresentationBasics.Z_tr e h φ _ hg, restrictConjCharacter_of_mem hg, parameterCharacter_eq_invariant weil y, t]
  · rw [parameterCharacter_eq_invariant weil y']
    exact (Z_not y' _ _ hg).trans (restrictConjCharacter_of_not_mem hg).symm
theorem ind_s (oa : WeilDeligneTheory.Ov x y a) (ob : WeilDeligneTheory.Ov x y b) (φ : Par y) :
    chP x (indP x y a φ) = chP x (indP x y b φ) := funext fun g => by
  have hd : (a⁻¹ * b)⁻¹ ∈ x.D := inv_mem (show a⁻¹ * b ∈ AutomorphyLiftingStatement.loc x.k x.P from
    ⟨mem_Dec.2 (by rw [mul_smul, ← ob.eq, oa.eq, inv_smul_smul]), (Gal x.k).mul_mem ((Gal x.k).inv_mem oa.mem) ob.mem⟩)
  by_cases hg : g ∈ x.W
  · have o' : WeilDeligneTheory.Ov x x (a⁻¹ * b)⁻¹ := ⟨le_rfl, hd.2, (mem_Dec.1 hd.1).symm⟩
    have m : ((a⁻¹ * b)⁻¹)⁻¹ * g * (a⁻¹ * b)⁻¹ ∈ x.W := (o'.memW weil).1 hg
    rw [← paramChar_conj (indP x y a φ) hd g, paramChar_induced oa, paramChar_induced ob, restrictConjCharacter_of_mem m, restrictConjCharacter_of_mem hg]
    congr 1
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  · rw [paramChar_eq_zero_of_not_mem _ hg, paramChar_eq_zero_of_not_mem _ hg]
theorem reps_conj {S U S' U' : Subgroup G} {T : Type} {r' : T → G} (c : G) (hS : ∀ g, g ∈ S' ↔ c⁻¹ * g * c ∈ S)
    (hU : ∀ g, g ∈ U' ↔ c⁻¹ * g * c ∈ U) (h : Reps S' U' r') : Reps S U fun t => c⁻¹ * r' t * c where
  mem t := (hS _).1 (h.mem t)
  ex u hu := by
    obtain ⟨t, ht⟩ := h.ex (c * u * c⁻¹) ((hS _).2 (by simpa [mul_assoc] using hu))
    exact ⟨t, by simpa [mul_assoc] using (hU _).1 ht⟩
  inj t t' e := h.inj t t' ((hU _).2 (by simpa [mul_assoc] using e))
theorem paramChar_induced_conj (oy : WeilDeligneTheory.Ov x y s) (oy' : WeilDeligneTheory.Ov x y' s') (e : y'.P = c • y.P) (h : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr c y.k y'.k)
    (hc : c ∈ Gal x.k) (φ : Par y) (φ' : Par y') (hφ : chP y' φ' = restrictConjCharacter y'.W c (chP y φ)) :
    chP x (indP x y' s' φ') = chP x (indP x y s φ) := by
  have o2 : WeilDeligneTheory.Ov x y' (c * s) := ⟨oy'.le, mul_mem hc oy.mem, by rw [e, mul_smul, ← oy.eq]⟩
  rw [ind_s oy' o2]
  obtain ⟨T, _, r', hr'⟩ := o2.reps weil
  have om : WeilDeligneTheory.Ov oy.mid y' c := ⟨oy'.le, hc, e⟩
  have hr : Reps (WW x.k y.P) y.W fun t => c⁻¹ * r' t * c :=
    reps_conj c (fun g => om.memW weil) (fun g => AutomorphicRepresentationsGL.GaloisRepresentationBasics.trW e h) hr'
  funext g
  rw [paramChar_induced o2, paramChar_induced oy, o2.ind_eq weil hr' (isWeilCharacter_iff.1 (recs.isWeilChar_paramChar φ')),
    oy.ind_eq weil hr (isWeilCharacter_iff.1 (recs.isWeilChar_paramChar φ))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hφ, res_all e h]
  congr 1
theorem isobaricChar_point (x : Pt) (A : Isob x.k) : wI (PolarisedDeformation.pt x.k x.P x.max) A = wI x A := by
  obtain ⟨k, fd, v, P, m, ov⟩ := x
  have e : (WeilDeligneTheory.ptP k fd P m).v = v := IsDedekindDomain.HeightOneSpectrum.ext ov
  subst e
  rfl
theorem res_comp (o : WeilDeligneTheory.Ov x y s) (θ : G → ℂ) : restrictConjCharacter y.W 1 (restrictConjCharacter (WW x.k y.P) s θ) = restrictConjCharacter y.W s θ := funext fun g => by
  by_cases hg : g ∈ y.W
  · rw [restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem hg, inv_one, one_mul, mul_one, restrictConjCharacter_of_mem (o.leW weil hg)]
  · rw [restrictConjCharacter_of_not_mem hg, restrictConjCharacter_of_not_mem hg]
end ParameterRestrictionInduction₂
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace ParameterRestrictionInduction₂
variable {K : Fld} [NumberField K] {t : G}
theorem param_conj (S : SupercuspidalCorrespondenceExists) (gl : BaseChangeAndInduction.Glob) (τ : K ≃+* K) (ht : ∀ a : K, ((τ a : K) : Qb) = t a) (v : AutomorphicTensorProduct.Pl K)
    (P Q : Ideal Zb) (hP : P.IsMaximal) (hQ : Q.IsMaximal) (ou : P.under (𝓞 K) = (below τ.toRingHom v).asIdeal)
    (ov : Q.under (𝓞 K) = v.asIdeal) (e : Q = t • P) (π : AutomorphicTensorProduct.CF K) :
    π.f.par (⟨K, inferInstance, v, Q, hQ, ov⟩ : Pt) = resP ⟨K, inferInstance, below τ.toRingHom v, P, hP, ou⟩
      ⟨K, inferInstance, v, Q, hQ, ov⟩ t ((π.f.cj τ).par (⟨K, inferInstance, below τ.toRingHom v, P, hP, ou⟩ : Pt)) := by
  have G := (gl K π.rk π.f v π.2).2.2.2.2.2.2.2.2.1 τ
  obtain ⟨c, hc⟩ := G.1
  have cls := G.2 _ c hc
  have gd := (gl K π.rk (π.f.cj τ) (below τ.toRingHom v) π.2).1
  let x : Pt := ⟨K, inferInstance, below τ.toRingHom v, P, hP, ou⟩
  let y : Pt := ⟨K, inferInstance, v, Q, hQ, ov⟩
  have b1 : ∀ a : x.k, ∃ b : y.k, (b : CharactersWithLocalConditions.Qb) = t a ∧ c (algebraMap x.k x.K a) = algebraMap y.k y.K b := fun a => ⟨τ a, ht a, hc.2 a⟩
  have b2 : ∀ b : y.k, ∃ a : x.k, (b : CharactersWithLocalConditions.Qb) = t a := fun b => ⟨τ.symm b, by rw [← ht, τ.apply_symm_apply]⟩
  have b3 : Continuous c := hc.1
  have g0 : Rp.Good (π.f.loc v) := BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π.f v
  have R : rec' y (Fin π.rk) (π.f.loc v) = resP x y t (rec' x (Fin π.rk) (BaseChangeAndInduction.CuspFormLocalComponents₂.pullR (x := y) (y := x) c.toRingHom (π.f.loc v))) :=
    (LocalCoefficients.recs S).2 x y t c e b3 b1 b2 (Fin π.rk) (π.f.loc v) g0
  have h2 := cls.trans (BaseChangeAndInduction.CuspFormLocalComponents₂.pull_cl (x := ptV K v) (y := ptV K (below τ.toRingHom v)) c.toRingHom (π.f.loc v))
  obtain ⟨e', hI⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_eq.1 h2
  have h3 : rec' x (Fin π.rk) ((π.f.cj τ).loc (below τ.toRingHom v)) = rec' x (Fin π.rk) (BaseChangeAndInduction.CuspFormLocalComponents₂.pullR (x := y) (y := x) c.toRingHom (π.f.loc v)) :=
    ((LocalCoefficients.recs S).1 x).iso (Fin π.rk) (Fin π.rk) e' _ _ gd hI
  exact R.trans (congrArg (resP x y t) h3.symm)
theorem isobaricChar_conj (S : SupercuspidalCorrespondenceExists) (gl : BaseChangeAndInduction.Glob) (τ : K ≃+* K) (ht : ∀ a : K, ((τ a : K) : Qb) = t a) {P : Ideal Zb}
    (hP : P.IsMaximal) (hQ : (t • P).IsMaximal) (A : Isob K) :
    wI (PolarisedDeformation.pt K (t • P) hQ) A = restrictConjCharacter (PolarisedDeformation.pt K (t • P) hQ).W t (wI (PolarisedDeformation.pt K P hP) (BaseChangeAndInduction.cjI τ A)) := by
  let y : Pt := PolarisedDeformation.pt K (t • P) hQ
  have ou : P.under (𝓞 K) = (below τ.toRingHom y.v).asIdeal := by
    refine Eq.trans ?_ (BaseChangeAndInduction.below_spec (k := K) (k' := K) τ.toRingHom y.v).symm
    ext a
    exact AutomorphicRepresentationsGL.GaloisRepresentationBasics.under_tr τ ht a
  let x : Pt := ⟨K, inferInstance, below τ.toRingHom y.v, P, hP, ou⟩
  have tr : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr t K K := AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.of τ ht
  have e1 : parI y A = resP x y t (parI x (BaseChangeAndInduction.cjI τ A)) := by
    simp only [parI, resP, BaseChangeAndInduction.cjI, Multiset.bind_map, Multiset.bind_assoc]
    exact Multiset.bind_congr fun π _ => param_conj S gl τ ht y.v P (t • P) hP hQ ou y.ov rfl π
  have e2 : wI (PolarisedDeformation.pt K P hP) (BaseChangeAndInduction.cjI τ A) = wI x (BaseChangeAndInduction.cjI τ A) := isobaricChar_point x _
  rw [e2]
  show chP y (parI y A) = _
  rw [e1]
  exact paramChar_transport (y := x) (y' := y) rfl tr _
end ParameterRestrictionInduction₂
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
namespace ParameterRestrictionInduction₂
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem tr_gal (C : CycExt k k' d s σ η) {u : G} (hu : u ∈ Gal k) : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr u k' k' := by
  obtain ⟨ξ, h, -⟩ := C.hom
  have n : ∀ a b (ha : a ∈ Gal k) (hb : b ∈ Gal k), a ∈ Gal k' → b * a * b⁻¹ ∈ Gal k' := fun a b ha hb m => by
    have := (h (⟨b, hb⟩ * ⟨a, ha⟩ * ⟨b, hb⟩⁻¹)).1 (by
      rw [map_mul, map_mul, (h ⟨a, ha⟩).2 m, map_inv]; simp)
    simpa using this
  refine fun g => ⟨fun m => n g u (Gal_anti C.le m) hu m, fun m => ?_⟩
  have := n _ u⁻¹ (Gal_anti C.le m) ((Gal k).inv_mem hu) m
  simpa [mul_assoc] using this
theorem rep (C : CycExt k k' d s σ η) (hd : d.Prime) {δ u : G} (hδ : δ ∈ Gal k) (hn : δ ∉ Gal k') (hu : u ∈ Gal k) :
    ∃ m < d, u * (δ ^ m)⁻¹ ∈ Gal k' := by
  obtain ⟨ξ, h, -⟩ := C.hom
  haveI : Fact d.Prime := ⟨hd⟩
  have a0 : Multiplicative.toAdd (ξ ⟨δ, hδ⟩) ≠ 0 := fun e => hn ((h ⟨δ, hδ⟩).1 e)
  let m := (Multiplicative.toAdd (ξ ⟨u, hu⟩) * (Multiplicative.toAdd (ξ ⟨δ, hδ⟩))⁻¹).val
  have e : ξ (⟨δ, hδ⟩ ^ m) = ξ ⟨u, hu⟩ := by
    apply Multiplicative.toAdd.injective
    rw [map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_val, ZMod.cast_id', id, mul_assoc, inv_mul_cancel₀ a0, mul_one]
  refine ⟨m, ZMod.val_lt _, ?_⟩
  have := (h (⟨u, hu⟩ * (⟨δ, hδ⟩ ^ m)⁻¹)).1 (by rw [map_mul, map_inv, e, mul_inv_cancel])
  simpa using this
theorem s_not (C : CycExt k k' d s σ η) (hd : d.Prime) : s ∉ Gal k' := fun m => by
  obtain ⟨ξ, h, h1⟩ := C.hom
  haveI : Fact d.Prime := ⟨hd⟩
  have := (h ⟨s, C.mem⟩).2 m
  rw [h1] at this
  exact one_ne_zero (Multiplicative.ofAdd.injective this)
theorem pow_inj (C : CycExt k k' d s σ η) (hd : d.Prime) {i j : ℕ} (hi : i < d) (hj : j < d) {e c : G}
    (hc : c ∈ Gal k') (he : (s ^ j)⁻¹ * c * s ^ i = e) (m : e ∈ Gal k') : i = j := by
  obtain ⟨ξ, h, h1⟩ := C.hom
  have hck : c ∈ Gal k := Gal_anti C.le hc
  let z : Gal k := ⟨s, C.mem⟩
  have e1 : ((z ^ j)⁻¹ * ⟨c, hck⟩ * z ^ i : Gal k) = e := by
    rw [← he]; simp [z]
  have e2 : ξ ((z ^ j)⁻¹ * ⟨c, hck⟩ * z ^ i) = 1 := (h _).2 (by rw [e1]; exact m)
  rw [map_mul, map_mul, (h ⟨c, hck⟩).2 hc, mul_one, map_inv, map_pow, map_pow, h1, inv_mul_eq_one] at e2
  have e3 : (j : ZMod d) = i := by simpa using congrArg Multiplicative.toAdd e2
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e3
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  exact this.symm
end ParameterRestrictionInduction₂
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
namespace ParameterRestrictionInduction₂
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem tr_gal' {K : Fld} {u : G} (hu : u ∈ Gal K) : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr u K K := fun g =>
  ⟨fun h => mul_mem (mul_mem hu h) (inv_mem hu), fun h => by
    have := mul_mem (mul_mem (inv_mem hu) h) hu
    simpa [mul_assoc] using this⟩
theorem sum_one {M α : Type} [AddCommMonoid M] (F : Finset α) (w0 : α) (hF : ∀ w, w ∈ F ↔ w = w0) (f : α → M) :
    ∑ w ∈ F, f w = f w0 := by
  have : F = {w0} := Finset.ext (by simpa using hF)
  rw [this, Finset.sum_singleton]
theorem paramChar_finset_sum {x : Pt} {ι : Type} (F : Finset ι) (f : ι → Par x) : chP x (∑ i ∈ F, f i) = ∑ i ∈ F, chP x (f i) :=
  map_sum (⟨⟨chP x, by simp [chP]⟩, recs.paramChar_add⟩ : Par x →+ (G → ℂ)) f F
theorem smooth_indFin (h : k ≤ k') {φ : ∀ w, Par (ptV k' w)} (H : ∀ w, SmP (φ w)) (v : AutomorphicTensorProduct.Pl k) : SmP (indFin h φ v) := fun a ha => by
  obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 ha
  exact smooth_parameter_induce (H w) a hw
theorem restrictChar_inducedChar (H U : Subgroup G) (θ : G → ℂ) : restrictConjCharacter H 1⁻¹ (induceCharacter H U θ) = induceCharacter H U θ := funext fun g => by
  by_cases hg : g ∈ H
  · rw [restrictConjCharacter_of_mem hg]; simp
  · rw [restrictConjCharacter_of_not_mem hg]; exact (subgroupExtendByZero_of_not_mem _ hg).symm
theorem ind_move (S : SupercuspidalCorrespondenceExists) (T : ReciprocityTransport) (C : CycExt k k' d s σ η) (v : AutomorphicTensorProduct.Pl k) {t : G} (ht : t ∈ Gal k) {Q : Ideal Zb}
    (hQ : Q.IsMaximal) (e : Q = t • (ptV k v).P) (A' : Isob k') (ow : PlaceLiesOver₆ C.le v (PolarisedDeformation.pt k' Q hQ).v) :
    chP (ptV k v) (indP (ptV k v) (ptV k' (PolarisedDeformation.pt k' Q hQ).v) (mv (ptV k v) (ptV k' (PolarisedDeformation.pt k' Q hQ).v)) (isobaricParamAtPlace A' (PolarisedDeformation.pt k' Q hQ).v)) =
      chP (ptV k v) (indP (ptV k v) (PolarisedDeformation.pt k' Q hQ) t (parI (PolarisedDeformation.pt k' Q hQ) A')) := by
  have oy : WeilDeligneTheory.Ov (ptV k v) (PolarisedDeformation.pt k' Q hQ) t := ⟨C.le, ht, e⟩
  have := (ptV k' (PolarisedDeformation.pt k' Q hQ).v).max
  have := (PolarisedDeformation.pt k' Q hQ).max
  obtain ⟨c, hc, ec⟩ := trans_primes k' (PolarisedDeformation.pt k' Q hQ).P (ptV k' (PolarisedDeformation.pt k' Q hQ).v).P
    ((PolarisedDeformation.pt k' Q hQ).ov.trans (ptV k' (PolarisedDeformation.pt k' Q hQ).v).ov.symm)
  exact paramChar_induced_conj oy (AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver ow) ec (tr_gal' hc) (Gal_anti C.le hc) _ _
    (isobaricChar_smul_prime S T (PolarisedDeformation.pt k' Q hQ) ec (ptV k' (PolarisedDeformation.pt k' Q hQ).v).max (ptV k' (PolarisedDeformation.pt k' Q hQ).v).ov hc A')
theorem over_pt (C : CycExt k k' d s σ η) (v : AutomorphicTensorProduct.Pl k) {t : G} (ht : t ∈ Gal k) {Q : Ideal Zb} (hQ : Q.IsMaximal)
    (e : Q = t • (ptV k v).P) : PlaceLiesOver₆ C.le v (PolarisedDeformation.pt k' Q hQ).v :=
  (AutomorphicRepresentationsGL.CM.over_iff C.le v _ (PolarisedDeformation.pt k' Q hQ).ov).2 ((Same.under ⟨t, ht, e⟩).symm.trans (ptV k v).ov)
theorem wI_eq_chP_indFin_of_nonsplit (S : SupercuspidalCorrespondenceExists) (T : ReciprocityTransport) (C : CycExt k k' d s σ η) (hd : d.Prime) (v : AutomorphicTensorProduct.Pl k) (A : Isob k) (A' : Isob k')
    (hn : ¬ AutomorphyLiftingStatement.loc k (ptV k v).P ≤ Gal k')
    (H : wI (ptV k v) A = induceCharacter (ptV k v).W (PolarisedDeformation.pt k' (ptV k v).P (ptV k v).max).W (wI (PolarisedDeformation.pt k' (ptV k v).P (ptV k v).max) A')) :
    wI (ptV k v) A = chP (ptV k v) (indFin C.le (isobaricParamAtPlace A') v) := by
  have hm := (ptV k v).max
  obtain ⟨δ, hδ, hδ'⟩ := SetLike.not_le_iff_exists.1 hn
  have hδk : δ ∈ Gal k := hδ.2
  have e1 : (ptV k v).P = (1 : G) • (ptV k v).P := (one_smul _ _).symm
  have ow := over_pt C v (one_mem _) hm e1
  have F : ∀ w : AdelicSymplecticBasics.Pl k', w ∈ (AutomorphicRepresentationsGL.finite_placeLiesOver C.le v).toFinset ↔ w = (PolarisedDeformation.pt k' (ptV k v).P hm).v := by
    intro w
    rw [Set.Finite.mem_toFinset]
    refine ⟨fun h => ?_, fun h => by subst h; exact ow⟩
    have o := AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver h
    obtain ⟨m, -, hc⟩ := rep C hd hδk hδ' o.mem
    refine IsDedekindDomain.HeightOneSpectrum.ext ?_
    refine (ptV k' w).ov.symm.trans (Eq.trans ?_ (PolarisedDeformation.pt k' (ptV k v).P hm).ov)
    refine (Same.under ⟨_, hc, ?_⟩).symm
    have hf : (δ ^ m) • (ptV k v).P = (ptV k v).P := mem_Dec.1 (pow_mem (show δ ∈ Dec _ from hδ.1) m)
    rw [mul_smul]
    show (ptV k' w).P = mv (ptV k v) (ptV k' w) • (δ ^ m)⁻¹ • (ptV k v).P
    rw [inv_smul_eq_iff.2 hf.symm, ← o.eq]
  have hs : indFin C.le (isobaricParamAtPlace A') v = indP (ptV k v) (ptV k' (PolarisedDeformation.pt k' (ptV k v).P hm).v)
      (mv (ptV k v) (ptV k' (PolarisedDeformation.pt k' (ptV k v).P hm).v)) (isobaricParamAtPlace A' (PolarisedDeformation.pt k' (ptV k v).P hm).v) := sum_one _ _ F _
  have oy : WeilDeligneTheory.Ov (ptV k v) (PolarisedDeformation.pt k' (ptV k v).P hm) 1 := ⟨C.le, one_mem _, e1⟩
  rw [hs, ind_move S T C v (one_mem _) hm e1 A' ow, paramChar_induced oy, H]
  exact (restrictChar_inducedChar _ _ _).symm
end ParameterRestrictionInduction₂
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
namespace ParameterRestrictionInduction₂
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem pow_res (C : CycExt k k' d s σ η) (j : ℕ) (a : k') : (((σ ^ j) a : k') : Qb) = (s ^ j) a := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact (ih (σ a)).trans (congrArg (s ^ j) (C.res a))
theorem term (S : SupercuspidalCorrespondenceExists) (gl : BaseChangeAndInduction.Glob) (C : CycExt k k' d s σ η) (v : AutomorphicTensorProduct.Pl k) (j : ℕ)
    (hs : AutomorphyLiftingStatement.loc k (ptV k v).P ≤ Gal k') (hQ : ((s ^ j) • (ptV k v).P).IsMaximal) (A' : Isob k') :
    chP (ptV k v) (indP (ptV k v) (PolarisedDeformation.pt k' ((s ^ j) • (ptV k v).P) hQ) (s ^ j) (parI (PolarisedDeformation.pt k' ((s ^ j) • (ptV k v).P) hQ) A')) =
      wI (PolarisedDeformation.pt k' (ptV k v).P (ptV k v).max) (BaseChangeAndInduction.cjI (σ ^ j) A') := by
  have ht : s ^ j ∈ Gal k := pow_mem C.mem j
  have tr : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr (s ^ j) k' k' := tr_gal C ht
  have oy : WeilDeligneTheory.Ov (ptV k v) (PolarisedDeformation.pt k' ((s ^ j) • (ptV k v).P) hQ) (s ^ j) := ⟨C.le, ht, rfl⟩
  have hW : WW k ((s ^ j) • (ptV k v).P) = (PolarisedDeformation.pt k' ((s ^ j) • (ptV k v).P) hQ).W := by
    refine ((weil.sub oy.mid _ oy.mid_le).1.trans (inf_eq_left.2 fun g hg => ?_)).symm
    have h1 : (s ^ j)⁻¹ * g * s ^ j ∈ (ptV k v).W := (oy.memW weil).1 hg
    have h2 := (tr _).1 (hs ((weil.le _).2 h1))
    have h3 : g ∈ Gal k' := by simpa [mul_assoc] using h2
    exact h3
  have hr : Reps (WW k ((s ^ j) • (ptV k v).P)) (PolarisedDeformation.pt k' ((s ^ j) • (ptV k v).P) hQ).W fun _ : Unit => (1 : G) := by
    rw [hW]
    exact ⟨fun _ => one_mem _, fun u hu => ⟨(), by simpa using hu⟩, fun _ _ _ => rfl⟩
  funext g
  rw [paramChar_induced oy]
  refine (oy.ind_eq weil hr (isWeilCharacter_iff.1 (recs.isWeilChar_paramChar _)) g).trans ?_
  rw [Fintype.sum_unique]
  refine (congrFun (isobaricChar_conj S gl (σ ^ j) (pow_res C j) (ptV k v).max hQ A') _).trans ?_
  refine (res_all (y := PolarisedDeformation.pt k' (ptV k v).P (ptV k v).max) (y' := PolarisedDeformation.pt k' ((s ^ j) • (ptV k v).P) hQ) rfl tr _ _).trans ?_
  show wI (PolarisedDeformation.pt k' (ptV k v).P (ptV k v).max) (BaseChangeAndInduction.cjI (σ ^ j) A') _ = _
  congr 1
  simp [mul_assoc]
theorem isobaricChar_eq_paramChar_indFin (S : SupercuspidalCorrespondenceExists) (gl : BaseChangeAndInduction.Glob) (T : ReciprocityTransport) (C : CycExt k k' d s σ η) (hd : d.Prime) (v : AutomorphicTensorProduct.Pl k) (A : Isob k)
    (A' : Isob k') (hs : AutomorphyLiftingStatement.loc k (ptV k v).P ≤ Gal k')
    (H : wI (ptV k v) A = ∑ j ∈ Finset.range d, wI (PolarisedDeformation.pt k' (ptV k v).P (ptV k v).max) (BaseChangeAndInduction.cjI (σ ^ j) A')) :
    wI (ptV k v) A = chP (ptV k v) (indFin C.le (isobaricParamAtPlace A') v) := by
  have hm := (ptV k v).max
  have hQ : ∀ j : ℕ, ((s ^ j) • (ptV k v).P).IsMaximal := fun j => WeilDeligneTheory.max_smul _ hm
  let w : ℕ → AdelicSymplecticBasics.Pl k' := fun j => (PolarisedDeformation.pt k' _ (hQ j)).v
  have ov : ∀ j, PlaceLiesOver₆ C.le v (w j) := fun j => over_pt C v (pow_mem C.mem j) (hQ j) rfl
  have F : (AutomorphicRepresentationsGL.finite_placeLiesOver C.le v).toFinset = (Finset.range d).image w := by
    ext u
    rw [Set.Finite.mem_toFinset, Finset.mem_image]
    refine ⟨fun h => ?_, fun ⟨j, _, e⟩ => by subst e; exact ov j⟩
    have o := AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver h
    obtain ⟨j, hj, hc⟩ := rep C hd C.mem (s_not C hd) o.mem
    refine ⟨j, Finset.mem_range.2 hj, IsDedekindDomain.HeightOneSpectrum.ext ?_⟩
    refine (PolarisedDeformation.pt k' _ (hQ j)).ov.symm.trans (Eq.trans ?_ (ptV k' u).ov)
    refine Same.under ⟨_, hc, ?_⟩
    show (ptV k' u).P = (mv (ptV k v) (ptV k' u) * (s ^ j)⁻¹) • (s ^ j) • (ptV k v).P
    rw [mul_smul, inv_smul_smul, ← o.eq]
  have I : Set.InjOn w (Finset.range d : Finset ℕ) := fun i hi j hj e => by
    have hu : ((s ^ i) • (ptV k v).P).under (𝓞 k') = ((s ^ j) • (ptV k v).P).under (𝓞 k') :=
      (PolarisedDeformation.pt k' _ (hQ i)).ov.trans ((congrArg (·.asIdeal) e).trans (PolarisedDeformation.pt k' _ (hQ j)).ov.symm)
    have := (hQ i).isPrime
    have := (hQ j).isPrime
    obtain ⟨c, hc, ec⟩ := trans_primes k' _ _ hu
    have m : (s ^ j)⁻¹ * c * s ^ i ∈ AutomorphyLiftingStatement.loc k (ptV k v).P :=
      ⟨mem_Dec.2 (by rw [mul_smul, mul_smul, ← ec, inv_smul_smul]),
        (Gal k).mul_mem ((Gal k).mul_mem ((Gal k).inv_mem (pow_mem C.mem j)) (Gal_anti C.le hc)) (pow_mem C.mem i)⟩
    exact pow_inj C hd (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hc rfl (hs m)
  rw [indFin, F, Finset.sum_image I, paramChar_finset_sum, H]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact ((ind_move S T C v (pow_mem C.mem j) (hQ j) rfl A' (ov j)).trans (term S gl C v j hs (hQ j) A')).symm
end ParameterRestrictionInduction₂
open ParameterRestrictionInduction₂ in
theorem bcX (S : SupercuspidalCorrespondenceExists) (gl : BaseChangeAndInduction.Glob) (B : CyclicBaseChangeOnSupports) (T : ReciprocityTransport) (E : ExP) (U : UnitaryCuspidalParameters) : BcX := by
  intro k k' _ _ d s σ η C hd _ _ u u' hb A A' uA uA'
  refine ⟨fun W v w ow => ?_, fun W v => ?_⟩
  · have o := AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver ow
    have H := (B k k' d s σ η C hd u u' hb (ptV k' w).P (ptV k' w).max A A' uA uA').1 W
    refine par_eq E (smooth_parI U S uA' w) (smooth_parameter_restrict (smooth_parI U S uA v)) ?_
    refine (isobaricChar_point (ptV k' w) A').symm.trans (H.trans ?_)
    rw [paramChar_restrict_of_over o]
    exact (congrArg (restrictConjCharacter _ 1) ((isobaricChar_point o.mid A).trans (wI_mid_eq_resC S T o A))).trans (res_comp o _)
  · have H := (B k k' d s σ η C hd u u' hb (ptV k v).P (ptV k v).max A A' uA uA').2 W
    refine par_eq E (smooth_parI U S uA v) (smooth_indFin C.le (fun w => smooth_parI U S uA' w) v) ?_
    by_cases hs : AutomorphyLiftingStatement.loc k (ptV k v).P ≤ Gal k'
    · rw [if_pos hs] at H
      exact isobaricChar_eq_paramChar_indFin S gl T C hd v A A' hs ((isobaricChar_point (ptV k v) A).symm.trans H)
    · rw [if_neg hs] at H
      exact wI_eq_chP_indFin_of_nonsplit S T C hd v A A' hs ((isobaricChar_point (ptV k v) A).symm.trans H)
end LocalLanglandsCorrespondence
end
end
