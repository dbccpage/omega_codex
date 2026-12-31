import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.Lemmas
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.UnramifiedMatching
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.CyclicBaseChange
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.RootPowers
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ramification.Frobenius
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
noncomputable section
namespace ThetaMeasures.Desc.One
open DworkFamily.St ArtinGalois.Aut ArtinGalois.Data NumberField Polynomial Filter

variable {p n : ℕ} [Fact p.Prime]

theorem charpoly_pow {N : Type} [Fintype N] [DecidableEq N] (M : Matrix N N ℂ) (f : ℕ) :
    (M ^ f).charpoly = ((M.charpoly.roots.map (· ^ f)).map fun z => X - C z).prod := Polynomial.funext fun t => by
  rw [eval_multiset_prod, Multiset.map_map, Multiset.map_map, Matrix.eval_charpoly]
  have e := ArtinSoluble.Z.det_aeval M (C t - X ^ f)
  simpa [Algebra.algebraMap_eq_smul_one, Matrix.smul_one_eq_diagonal] using e

theorem gal_anti {F K : Fld} (h : F ≤ K) : DworkFamily.St.Gal K ≤ DworkFamily.St.Gal F := IntermediateField.fixingSubgroup_le h

theorem isRep_up {F K : Fld} (h : F ≤ K) {ρ : Rep p n} (hr : IsRep F ρ) : IsRep K ρ :=
  ⟨fun a ha b hb => hr.1 a (gal_anti h ha) b (gal_anti h hb), hr.2.mono (gal_anti h)⟩

theorem rep_one {F : Fld} {ρ : Rep p n} (hr : IsRep F ρ) : ρ 1 = 1 :=
  mul_left_cancel (a := ρ 1) (by rw [← hr.1 1 (one_mem _) 1 (one_mem _), mul_one, mul_one])

theorem rep_pow {F : Fld} {ρ : Rep p n} (hr : IsRep F ρ) {g : AbsGaloisRat} (hg : g ∈ DworkFamily.St.Gal F) :
    ∀ k : ℕ, ρ (g ^ k) = ρ g ^ k
  | 0 => by rw [pow_zero, pow_zero, rep_one hr]
  | k + 1 => by rw [pow_succ, pow_succ, hr.1 _ (pow_mem hg k) _ hg, rep_pow hr hg k]

theorem exists_frob (K : Fld) [NumberField K] (Q : Ideal Zb) [Q.IsMaximal] : ∃ g, IsFrob K Q g :=
  ArtinSoluble.FrobeniusInertiaGalois₂.exists_frob K Q

theorem exists_above (K : Fld) [NumberField K] (v : RamanujanSelberg.Pl K) : ∃ Q : Ideal Zb, Q.IsMaximal ∧ v.asIdeal = Q.under (𝓞 K) := by
  obtain ⟨Q, h1, h2⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := Zb) v.asIdeal
  exact ⟨Q, h1, h2.over⟩

theorem qN_eq_absNorm {K : Fld} [NumberField K] {Q : Ideal Zb} {v : RamanujanSelberg.Pl K} (e : v.asIdeal = Q.under (𝓞 K)) :
    qN K Q = Ideal.absNorm v.asIdeal := by
  rw [e, Ideal.absNorm_apply]; rfl

theorem frob_up {F K : Fld} [NumberField F] (h : F ≤ K) {ρ : Rep p n} (hr : IsRep F ρ) {Q : Ideal Zb} [Q.IsMaximal]
    (hu : RegularReciprocity.St.UnrAt F Q ρ) {f : ℕ} (hq : qN K Q = qN F Q ^ f) {g0 g : AbsGaloisRat} (h0 : IsFrob F Q g0) (hg : IsFrob K Q g) :
    ρ g⁻¹ = ρ g0⁻¹ ^ f := by
  have d0 : WeilDeligneTheory.IsDeg F Q g0 1 := ⟨h0.1, 1, 0, by norm_num, fun y => by rw [pow_zero, pow_one, pow_one]; exact h0.2 y⟩
  have dp : ∀ k : ℕ, WeilDeligneTheory.IsDeg F Q (g0 ^ k) k := by
    intro k
    induction k with
    | zero => exact ⟨one_mem _, 0, 0, by norm_num, fun y => by simp⟩
    | succ k ih => rw [pow_succ]; exact_mod_cast ih.mul d0
  have dg : WeilDeligneTheory.IsDeg F Q g f := ⟨gal_anti h hg.1, f, 0, by simp, fun y => by
    rw [pow_zero, pow_one, show GaloisComparison.qq F Q ^ f = qN K Q from hq.symm]; exact hg.2 y⟩
  have z : WeilDeligneTheory.IsDeg F Q (g⁻¹ * g0 ^ f) 0 := by simpa using dg.inv.mul (dp f)
  have e : g⁻¹ = g⁻¹ * g0 ^ f * g0⁻¹ ^ f := by rw [inv_pow, mul_inv_cancel_right]
  rw [e, hr.1 _ z.1 _ (pow_mem (inv_mem h0.1) f), hu _ (WeilDeligneTheory.isDeg_zero.1 z), one_mul,
    rep_pow hr (inv_mem h0.1)]

theorem charpoly_eq_iff (ι : Ql p ≃+* ℂ) {A : Matrix (Fin n) (Fin n) (Ql p)} {P : ℂ[X]} :
    A.charpoly = P.map ι.symm.toRingHom ↔ (A.map ι.toRingHom).charpoly = P := by
  have l : ∀ B : (Ql p)[X], (B.map ι.toRingHom).map ι.symm.toRingHom = B := fun B => by
    rw [Polynomial.map_map]; simp
  have r : (P.map ι.symm.toRingHom).map ι.toRingHom = P := by rw [Polynomial.map_map]; simp
  rw [Matrix.charpoly_map]
  exact ⟨fun e => by rw [e, r], fun e => by rw [← e, l]⟩

theorem frobAt_up {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K) (ι : Ql p ≃+* ℂ) {ρ : Rep p n}
    (hr : IsRep F ρ) (w : RamanujanSelberg.Pl K) :
    letI := ArtinGalois.alg h
    (∀ Q : Ideal Zb, Q.IsMaximal → (w.under (𝓞 F)).asIdeal = Q.under (𝓞 F) → RegularReciprocity.St.UnrAt F Q ρ) →
    ∀ a, FrobAt ι F ρ (w.under (𝓞 F)) a → FrobAt ι K ρ w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F))) := by
  letI := ArtinGalois.alg h
  intro hu a ha Q hQ eQ g hg
  haveI := hQ
  haveI : IsScalarTower F K Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ev : (w.under (𝓞 F)).asIdeal = Q.under (𝓞 F) := by
    show w.asIdeal.under (𝓞 F) = _
    rw [eQ, Ideal.under_under]
  haveI : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  have hq : qN K Q = qN F Q ^ w.asIdeal.inertiaDeg (𝓞 F) := by
    rw [qN_eq_absNorm eQ, qN_eq_absNorm ev, Ideal.absNorm_pow_inertiaDeg (w.under (𝓞 F)).asIdeal w.asIdeal]
  obtain ⟨g0, h0⟩ := exists_frob F Q
  have e0 := (charpoly_eq_iff ι).1 (ha Q hQ ev g0 h0)
  have ee : (ρ g⁻¹).val.map ι.toRingHom = ((ρ g0⁻¹).val.map ι.toRingHom) ^ w.asIdeal.inertiaDeg (𝓞 F) := by
    rw [frob_up h hr (hu Q hQ ev) hq h0 hg, Units.val_pow_eq_pow_val, Matrix.map_pow]
  rw [charpoly_eq_iff, ee, charpoly_pow, e0, roots_multiset_prod_X_sub_C]

theorem frobAt_unique {K : Fld} [NumberField K] {ι : Ql p ≃+* ℂ} {ρ : Rep p n} {v : RamanujanSelberg.Pl K} {a b : Multiset ℂ}
    (ha : FrobAt ι K ρ v a) (hb : FrobAt ι K ρ v b) : a = b := by
  obtain ⟨Q, hQ, e⟩ := exists_above K v
  haveI := hQ
  obtain ⟨g, hg⟩ := exists_frob K Q
  have k := (ha Q hQ e g hg).symm.trans (hb Q hQ e g hg)
  have := congrArg Polynomial.roots (Polynomial.map_injective _ ι.symm.toRingHom.injective k)
  rwa [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this

theorem satake_parameter_unique₂ {K : Fld} [NumberField K] {S : RamanujanSelberg.RealIsobaricSum K} (hs : ∀ j, Sph (S.f j).φ) {v : RamanujanSelberg.Pl K}
    {a b : Multiset ℂ} (ha : IsobaricHasSatakeParameter S v a) (hb : IsobaricHasSatakeParameter S v b) : a = b := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨ψ, h1, h2, h3⟩ := hx i
  obtain ⟨ψ', h4, h5, h6⟩ := hy i
  rw [BCStep.satAt_unique (S.f i).pos (S.f i).cusp (hs i) h1 h2 h3 h4 h5 h6]

theorem off_cofinite (K : Fld) [NumberField K] (S0 : Finset ℕ) :
    ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, ∀ l ∈ S0, l.Prime → (l : 𝓞 K) ∉ v.asIdeal := by
  rw [S0.eventually_all]
  intro l _
  by_cases hl : l.Prime
  · have fin := Ideal.finite_factors (R := 𝓞 K) (I := Ideal.span {(l : 𝓞 K)}) (by simpa using hl.ne_zero)
    refine eventually_cofinite.2 (fin.subset fun v hv => ?_)
    show v.asIdeal ∣ Ideal.span {(l : 𝓞 K)}
    rw [Ideal.dvd_span_singleton]
    exact not_not.1 fun e => hv fun _ => e
  · exact .of_forall fun v h => absurd h hl

theorem agree (ι : Ql p ≃+* ℂ) (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K) (S0 : Finset ℕ) (ρ : Rep p n)
    (Sd : RamanujanSelberg.RealIsobaricSum F) (S S' : RamanujanSelberg.RealIsobaricSum K) (hr : IsRep F ρ) (hp : p ∈ S0)
    (hF : ∀ Q : Ideal Zb, Q.IsMaximal → Off S0 Q → RegularReciprocity.St.UnrAt F Q ρ) (hM : MatchOff ι F S0 ρ Sd) (hB : IsBaseChangeOfSum h Sd S)
    (hK : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∉ Q → RegularReciprocity.St.UnrAt K Q ρ) (h1 : IsOne S')
    (hfull : ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ u : RamanujanSelberg.Pl K, FullAt ι r S' ρ u) :
    ∀ᶠ w in cofinite, ∃ b, IsobaricHasSatakeParameter S w b ∧ IsobaricHasSatakeParameter S' w b ∧ FrobAt ι K ρ w b := by
  letI := ArtinGalois.alg h
  obtain ⟨-, -, ⟨ar, ε, r, L⟩, -⟩ := LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  filter_upwards [hB.2.2.2.2.1, (BCStep.tendsto_under (E := F) (L := K)).eventually (off_cofinite F S0),
    off_cofinite K {p}] with w hw hv hwp
  obtain ⟨a, sa, fa⟩ := hM.2.2 _ hv
  have up := frobAt_up h ι hr w (fun Q hQ e => hF Q hQ fun l hl pl hlQ => hv l hl pl (by
    rw [e]; simpa using hlQ)) a fa
  obtain ⟨Q, hQ, eQ⟩ := exists_above K w
  have pQ : (p : Zb) ∉ Q := fun hpQ => hwp p (by simp) (Fact.out : p.Prime) (by rw [eQ]; simpa using hpQ)
  obtain ⟨b, sb, fb⟩ := ThetaMeasures.Desc.match_holds ι K S' ρ ar ε r Q w L h1 (isRep_up h hr) hQ eQ pQ (hK Q hQ pQ)
    (hfull ar ε r L w)
  cases frobAt_unique up fb
  exact ⟨_, hw a sa, sb, up⟩

theorem satake_parameter_eventually_iff (ι : Ql p ≃+* ℂ) (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K) (S0 : Finset ℕ) (ρ : Rep p n)
    (Sd : RamanujanSelberg.RealIsobaricSum F) (S S' : RamanujanSelberg.RealIsobaricSum K) (hr : IsRep F ρ) (hp : p ∈ S0)
    (hF : ∀ Q : Ideal Zb, Q.IsMaximal → Off S0 Q → RegularReciprocity.St.UnrAt F Q ρ) (hM : MatchOff ι F S0 ρ Sd) (hB : IsBaseChangeOfSum h Sd S)
    (hK : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∉ Q → RegularReciprocity.St.UnrAt K Q ρ) (h1 : IsOne S')
    (hfull : ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ u : RamanujanSelberg.Pl K, FullAt ι r S' ρ u) :
    ∀ᶠ w in cofinite, ∀ a, IsobaricHasSatakeParameter S w a ↔ IsobaricHasSatakeParameter S' w a := by
  filter_upwards [agree ι F K h S0 ρ Sd S S' hr hp hF hM hB hK h1 hfull] with w hw a
  obtain ⟨b, sb, sb', -⟩ := hw
  exact ⟨fun ha => satake_parameter_unique₂ hB.2.1 ha sb ▸ sb', fun ha => satake_parameter_unique₂ h1.2 ha sb' ▸ sb⟩

theorem same_base (ι : Ql p ≃+* ℂ) (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K) (S0 : Finset ℕ) (ρ : Rep p n)
    (Sd : RamanujanSelberg.RealIsobaricSum F) (S S' : RamanujanSelberg.RealIsobaricSum K) (hr : IsRep F ρ) (hp : p ∈ S0)
    (hF : ∀ Q : Ideal Zb, Q.IsMaximal → Off S0 Q → RegularReciprocity.St.UnrAt F Q ρ) (hM : MatchOff ι F S0 ρ Sd) (hB : IsBaseChangeOfSum h Sd S)
    (hK : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∉ Q → RegularReciprocity.St.UnrAt K Q ρ) (h1 : IsOne S')
    (hfull : ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ u : RamanujanSelberg.Pl K, FullAt ι r S' ρ u) :
    ∃ x x', Shift S x ∧ Shift S' x' ∧ (∀ j, Sph (S.f j).φ) ∧ (∀ j, Sph (S'.f j).φ) ∧
      ∀ᶠ w in cofinite, ∀ a, IsobaricHasSatakeParameter S w a ↔ IsobaricHasSatakeParameter S' w a := by
  obtain ⟨x, hx⟩ := hM.1
  have x' : ∃ x', Shift S' x' :=
    ⟨S'.x (Fin.cast h1.1.symm 0), fun i => congrArg S'.x (Fin.ext (by have := i.2; simp [h1.1] at this ⊢; omega))⟩
  exact ⟨x, x'.choose, hB.1 x hx, x'.choose_spec, hB.2.1, h1.2, satake_parameter_eventually_iff ι F K h S0 ρ Sd S S' hr hp hF hM hB hK h1 hfull⟩

end ThetaMeasures.Desc.One
