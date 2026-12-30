import Gln.Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.QuadraticStep
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.NumberFields.Towers.SplittingPrescribedPlaces
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CharacterLPolynomials
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Existence
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.b6b
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct mm2
open AutomorphicRepresentationsGL (Cusp Fixes Hecke incl CycExt)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

theorem residueCard_eq_pow_fd {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') {P : Ideal Zb} (hP : P.IsMaximal) :
    GaloisComparison.qq k' P = GaloisComparison.qq k P ^ fd h (pt k' P hP).v := by
  have := (AutomorphicTensorProduct.absNorm_eq_absNorm_placeUnder_pow h (pt k' P hP).v).1
  rw [ke.under_place_point_of_le k k' P hP h] at this
  have a1 := TameTaylorWilesSystems.UnitaryFormTowers.absNorm_pt (K := k') hP
  have a2 := TameTaylorWilesSystems.UnitaryFormTowers.absNorm_pt (K := k) hP
  exact a1.symm.trans (this.trans (congrArg (· ^ fd h (pt k' P hP).v) a2))

theorem qv_eq_qv_und_pow_fd {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') (w : AutomorphicTensorProduct.Pl k') :
    SymplecticTransfer.qv w = SymplecticTransfer.qv (und h w) ^ fd h w := by
  have := (AutomorphicTensorProduct.absNorm_eq_absNorm_placeUnder_pow h w).1
  simp only [SymplecticTransfer.qv]
  exact_mod_cast this

theorem exact_sat (I : In) {k k₁ K : Fld} [NumberField k] [NumberField k₁] [NumberField (k₁ ⊔ K : Fld)] {m u : ℕ}
    {τ : Cusp k (Fin m)} {D : Set (Ideal Zb)} {t : Cusp k₁ (Fin m)} {A : Cusp (k₁ ⊔ K : Fld) (Fin m)}
    (st : QuadraticStepOutput K u τ D t A) {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (hm : 0 < m) (lD : ∀ P ∈ D, (l : Zb) ∉ P) {P : Ideal Zb}
    (hP : P.IsMaximal) (a : P ∉ D) (nl : (l : Zb) ∉ P) (s : Sph t P) :
    AutomorphicTensorProduct.sat (A.loc (pt (k₁ ⊔ K : Fld) P hP).v) =
      (AutomorphicTensorProduct.sat (t.loc (pt k₁ P hP).v)).map (· ^ fd (le_sup_left : k₁ ≤ (k₁ ⊔ K : Fld)) (pt (k₁ ⊔ K : Fld) P hP).v) := by
  have le : k₁ ≤ (k₁ ⊔ K : Fld) := le_sup_left
  obtain ⟨Q₀, q0, Q₁, q1, far, -, -⟩ := st.two
  obtain ⟨e, ϑ, -, -, -, ty⟩ := st.ty Q₁ q1
  have g2 := I.gal2 l m k₁ ι t Q₀ st.rg (st.dg.spl _ q0) (st.section_or_supercuspidal _ q0) (lD _ q0)
  obtain ⟨R, att, irr⟩ := g2.2 Q₁ e ϑ far (st.dg.spl _ q1) (lD _ q1) ty
  have ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k₁) (gen R) := hu.semisimple_of_irreducible₁₀ (hu.irr_mono inf_le_right irr)
  have attA : IsAttachedIntegerExponent A ι (hf m) R := ((I.at' l m k₁ ι t (hf m) R hm st.ut att).1 _ A le).1 st.ba.2.1
  obtain ⟨P', hP', -, f⟩ := mh1.two_far st.two hP
  have cmt : UnramifiedWithFrobeniusCharpoly ι k₁ P R (hp t (hf m) P hP) :=
    (((g2.1 R att ss).2 P hP ⟨P', st.dg.spl _ hP', st.section_or_supercuspidal _ hP', lD _ hP', f⟩).1 nl).1 s
  have g3 := I.gal2 l m (k₁ ⊔ K : Fld) ι A Q₀ st.inDefiniteUnitaryRange₂ (st.spl _ q0) (st.sc _ q0) (lD _ q0)
  have ssA : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal (k₁ ⊔ K : Fld)) (gen R) := hu.semisimple_of_irreducible₁₀ (hu.irr_mono (st.lq _ q1) irr)
  have cmA : UnramifiedWithFrobeniusCharpoly ι (k₁ ⊔ K : Fld) P R (hp A (hf m) P hP) :=
    (((g3.1 R attA ssA).2 P hP ⟨P', st.spl _ hP', st.sc _ hP', lD _ hP', f⟩).1 nl).1 (st.sph P a s)
  exact sat_pow le (hu.hom_gen att.1.1) hP cmt cmA (residueCard_eq_pow_fd le hP)

section
theorem map_of_map {g : ℂ → ℂ} {γ : Type*} {f : ℂ → γ} (hfg : ∀ a b, g a = g b → f a = f b) {s t : Multiset ℂ}
    (e : s.map g = t.map g) : s.map f = t.map f := by
  let Φ : ℂ → γ := fun c => if h : ∃ z, g z = c then f h.choose else f 0
  have hΦ : ∀ z, Φ (g z) = f z := fun z => by
    have h : ∃ y, g y = g z := ⟨z, rfl⟩
    simp only [Φ, dif_pos h]
    exact hfg _ _ h.choose_spec
  have key : ∀ u : Multiset ℂ, u.map f = (u.map g).map Φ := fun u => by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => (hΦ z).symm
  rw [key s, key t, e]

theorem nu_eq (x : WeilDeligneTheory.Pt) {z z' : ℂ} (e : ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z) = ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z')) :
    nu x z = nu x z' :=
  MonoidHom.ext fun a => Units.ext (by rw [BaseChangeAndInduction.QuadraticCharacterInduction.nu_apply, BaseChangeAndInduction.QuadraticCharacterInduction.nu_apply, e])

theorem cpow_fd {a b : ℝ} {f : ℕ} (ha : 0 < a) (e : b = a ^ f) (z : ℂ) : ((a : ℂ) ^ (-z)) ^ f = (b : ℂ) ^ (-z) := by
  have hb : 0 < b := e ▸ pow_pos ha f
  have a0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have b0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [Complex.cpow_def_of_ne_zero a0, Complex.cpow_def_of_ne_zero b0, ← Complex.exp_nat_mul]
  congr 1
  rw [← Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le, e, Real.log_pow]
  push_cast
  ring

variable {K : Fld} [NumberField K] {n : ℕ}

theorem supp_of_sat (gl : BaseChangeAndInduction.Glob) (π : Cusp K (Fin n)) (hn : 0 < n) {v : AutomorphicTensorProduct.Pl K} (s : (π.loc v).Sph) {Z : Multiset ℂ}
    (e : AutomorphicTensorProduct.sat (π.loc v) = Z.map fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) :
    supp (localComponentClass π v) = Z.map fun z => ch (nu (ptV K v) z) := by
  obtain ⟨Z', e1, e2⟩ := sph_Z gl π hn s
  rw [e2]
  have hfg : ∀ a b : ℂ, (SymplecticTransfer.qv v : ℂ) ^ (-a) = (SymplecticTransfer.qv v : ℂ) ^ (-b) → ch (nu (ptV K v) a) = ch (nu (ptV K v) b) := fun a b c => by
    rw [nu_eq (ptV K v) (z := a) (z' := b) c]
  exact map_of_map hfg (e1.symm.trans e)

theorem not_sph_of_cu (gl : BaseChangeAndInduction.Glob) (π : Cusp K (Fin n)) (hn : 0 < n) (h1 : 1 < n) {v : AutomorphicTensorProduct.Pl K} (c : Cu (localComponentClass π v))
    (s : (π.loc v).Sph) : False := by
  obtain ⟨Z, -, e⟩ := sph_Z gl π hn s
  rw [c.supp] at e
  obtain ⟨z, -, ez⟩ := Multiset.mem_map.1 (e ▸ Multiset.mem_singleton_self _ : localComponentClass π v ∈ Z.map fun z => ch (nu _ z))
  have d := BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent π v
  rw [← ez, dim_charClass (nu_cont z)] at d
  omega

theorem isUnitaryConjSelfDual_of_weakBaseChange (wo : BaseChangeAndInduction.WeakLiftFormalProperties) (sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) {k : Fld} [NumberField k] [IsCMField k] [IsCMField K] (h : k ≤ K) (hn : 0 < n)
    {τ : Cusp k (Fin n)} {σ : Cusp K (Fin n)} (c : IsUnitaryConjSelfDual τ) (uσ : σ.Unitary) (wbc : WBC h {cf τ hn} {cf σ hn}) : IsUnitaryConjSelfDual σ := by
  obtain ⟨uτ, _, hc⟩ := c
  refine ⟨uσ, inferInstance, ?_⟩
  have W := (wo k K h {cf τ hn} {cf τ hn} {cf σ hn} {cf σ hn}).2 wbc
  have w1 := W.2.2.2.2.1 (IsCMField.complexConj k).toRingEquiv (IsCMField.complexConj K).toRingEquiv
    fun a => AutomorphicTensorProduct.conj_incl h a
  have w2 := W.2.2.1
  have e1 : cjI (IsCMField.complexConj k).toRingEquiv {cf τ hn} = AutomorphicTensorProduct.dualI {cf τ hn} := by
    simp only [cjI, AutomorphicTensorProduct.dualI, Multiset.map_singleton, hc]
  rw [e1] at w1
  have u1 : AutomorphicTensorProduct.Unit (cjI (IsCMField.complexConj K).toRingEquiv {cf σ hn}) := da.unitary_isobaricConj _ (kb2.unitary_isobaric_singleton₂ hn uσ)
  have u2 : AutomorphicTensorProduct.Unit (AutomorphicTensorProduct.dualI {cf σ hn}) := by
    simp only [AutomorphicTensorProduct.dualI, Multiset.map_singleton]; exact kb2.unitary_isobaric_singleton₂ hn uσ.dual
  have := BaseChangeAndInduction.TwistActionPoleCount.weakBaseChange_unique₄ sm h u1 u2 w1 w2
  simp only [cjI, AutomorphicTensorProduct.dualI, Multiset.map_singleton] at this
  exact kb2.cusp_injective_isobaric_singleton this
end

end PolarisedDeformation.b6b
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.b6b
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct mm2
open AutomorphicRepresentationsGL (Cusp Fixes Hecke incl CycExt)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

theorem exact_w (I : In) {k k₁ K : Fld} [NumberField k] [IsCMField k] [NumberField k₁] [IsCMField k₁]
    [NumberField (k₁ ⊔ K : Fld)] {m u : ℕ} {s₁ σ₁ η₁} (C : CycExt k k₁ 2 s₁ σ₁ η₁) (uk : IsUnramifiedCMField k) (u₁ : IsUnramifiedCMField k₁)
    {τ : Cusp k (Fin m)} (uτ : τ.Unitary) {D : Set (Ideal Zb)} {S : Finset (AutomorphicTensorProduct.Pl k)} (hD : DD k m S D)
    {t : Cusp k₁ (Fin m)} {A : Cusp (k₁ ⊔ K : Fld) (Fin m)} (st : QuadraticStepOutput K u τ D t A)
    (lex : ∀ P : Ideal Zb, P.IsMaximal → ∃ l : ℕ, l.Prime ∧ (l : Zb) ∉ P ∧ ∀ Q ∈ D, (l : Zb) ∉ Q)
    (hm : 0 < m) (h' : k ≤ (k₁ ⊔ K : Fld)) {w : AutomorphicTensorProduct.Pl (k₁ ⊔ K : Fld)}
    (a2 : und h' w ∉ S) (a3 : (τ.loc (und h' w)).Sph) :
    (A.loc w).Sph ∧ AutomorphicTensorProduct.sat (A.loc w) = (SphericalExponents (cf τ hm) (und h' w)).map fun z => (SymplecticTransfer.qv w : ℂ) ^ (-z) := by
  obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over (k₁ ⊔ K : Fld) w
  obtain rfl : (pt (k₁ ⊔ K : Fld) P hP).v = w := HeightOneSpectrum.ext e
  have le : k₁ ≤ (k₁ ⊔ K : Fld) := le_sup_left
  have eu : und h' (pt (k₁ ⊔ K : Fld) P hP).v = (pt k P hP).v := ke.under_place_point_of_le k _ P hP h'
  rw [eu] at a2 a3
  rw [eu]
  have a : P ∉ D := fun c => a2 ((hD.iff P hP).1 c)
  obtain ⟨l, lp, nl, lD⟩ := lex P hP
  have := Fact.mk lp
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨h1, n1, b1⟩ := st.bt
  have e₁ : und C.le (pt k₁ P hP).v = (pt k P hP).v := ke.under_place_point_of_le k k₁ P hP C.le
  have L := (((I.ls k k₁ 2 s₁ σ₁ η₁ C Nat.prime_two uk u₁ {cf τ n1} {cf t n1} (unit_one.2 uτ) (unit_one.2 st.ut)).2 b1).2
    (pt k₁ P hP).v).1 (by rw [e₁]; simpa [SphI] using a3)
  have st1 : (t.loc (pt k₁ P hP).v).Sph := by simpa [SphI] using L.1
  have L2 : AutomorphicTensorProduct.sat (t.loc (pt k₁ P hP).v) = (AutomorphicTensorProduct.sat (τ.loc (pt k P hP).v)).map (· ^ fd C.le (pt k₁ P hP).v) := by
    have := L.2
    rw [e₁] at this
    simpa [satI] using this
  have sA := st.sph P a ⟨hP, st1⟩
  refine ⟨(sph_iff hP).1 sA, ?_⟩
  rw [exact_sat I st ι hm lD hP a nl ⟨hP, st1⟩, L2, show AutomorphicTensorProduct.sat (τ.loc (pt k P hP).v) = _ from (satake_and_supp_eq_map_Zx I.gl (cf τ hm) a3).1]
  simp only [Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  have e₂ : und le (pt (k₁ ⊔ K : Fld) P hP).v = (pt k₁ P hP).v := ke.under_place_point_of_le k₁ _ P hP le
  have f := AutomorphicTensorProduct.fd_trans C.le le (pt (k₁ ⊔ K : Fld) P hP).v
  rw [e₂] at f
  simp only [Function.comp_apply]
  rw [← pow_mul, ← f]
  have q : SymplecticTransfer.qv (pt (k₁ ⊔ K : Fld) P hP).v = SymplecticTransfer.qv (pt k P hP).v ^ fd (C.le.trans le) (pt (k₁ ⊔ K : Fld) P hP).v := by
    have := qv_eq_qv_und_pow_fd (C.le.trans le) (pt (k₁ ⊔ K : Fld) P hP).v
    rwa [ke.under_place_point_of_le k _ P hP] at this
  exact cpow_fd (SymplecticTransfer.residueCard_pos₃ _) q z

theorem singleton_of' (bw : BaseChangeAndInduction.BCw) (wo : BaseChangeAndInduction.WeakLiftFormalProperties) (sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) {k : Fld} [NumberField k] [IsCMField k] (uk : IsUnramifiedCMField k)
    {A : Isob k} (uA : AutomorphicTensorProduct.Unit A) {k₁ : Fld} [NumberField k₁] [IsCMField k₁]
    {s₁ σ₁ η₁} (C : CycExt k k₁ 2 s₁ σ₁ η₁) (u₁ : IsUnramifiedCMField k₁) {Sg : CF k₁} (uS : Sg.f.Unitary) (h : WBC C.le A {Sg}) :
    ∃ a : CF k, A = {a} := by
  have rk0 : rank A = Sg.rk := by
    have := ((wo k k₁ C.le A A {Sg} {Sg}).2 h).2.1
    rw [← this]; simp [rank]
  induction A using Multiset.induction_on with
  | empty =>
    have h0 : 0 < Sg.rk := Sg.2
    rw [show rank (0 : Isob k) = 0 by simp [rank]] at rk0
    exact absurd rk0 h0.ne
  | cons a A₂ _ =>
    have u1 : AutomorphicTensorProduct.Unit {a} := fun π m => uA π (by rw [Multiset.mem_singleton.1 m]; exact Multiset.mem_cons_self _ _)
    have u2 : AutomorphicTensorProduct.Unit A₂ := fun π m => uA π (Multiset.mem_cons_of_mem m)
    obtain ⟨X₁, x1, b1, -⟩ := bw k k₁ 2 s₁ σ₁ η₁ C Nat.prime_two uk u₁ {a} u1
    obtain ⟨X₂, x2, b2, -⟩ := bw k k₁ 2 s₁ σ₁ η₁ C Nat.prime_two uk u₁ A₂ u2
    have b3 : WBC C.le (a ::ₘ A₂) (X₁ + X₂) := by
      have := ((wo k k₁ C.le {a} A₂ X₁ X₂).2 b1).1 b2
      simpa using this
    have e : X₁ + X₂ = {Sg} := BaseChangeAndInduction.TwistActionPoleCount.weakBaseChange_unique₄ sm C.le (BaseChangeAndInduction.TwistActionPoleCount.unit_add x1 x2) (unit_one.2 uS) b3 h
    have r1 : rank X₁ = a.rk := by
      rw [((wo k k₁ C.le {a} {a} X₁ X₁).2 b1).2.1]; simp [rank]
    have n1 : X₁ ≠ 0 := fun z => by
      have h0 : 0 < a.rk := a.2
      rw [z, show rank (0 : Isob k₁) = 0 by simp [rank]] at r1
      exact h0.ne r1
    have c := congrArg Multiset.card e
    simp only [Multiset.card_add, Multiset.card_singleton] at c
    have c1 : 0 < Multiset.card X₁ := Multiset.card_pos.2 n1
    have z2 : X₂ = 0 := Multiset.card_eq_zero.1 (by omega)
    have r2 : rank A₂ = 0 := by
      rw [← ((wo k k₁ C.le A₂ A₂ X₂ X₂).2 b2).2.1, z2]; simp [rank]
    have z3 : A₂ = 0 := by
      by_contra hn; have := rank_pos hn; omega
    exact ⟨a, by simp [z3]⟩

section
variable {k K : Fld} [NumberField k] [IsCMField k] [NumberField K] [IsCMField K]

def DL (h : k ≤ K) (τ : CF k) (v : AutomorphicTensorProduct.Pl K) : Multiset (Cl (ptV K v)) := (SphericalExponents τ (und h v)).map fun z => ch (nu (ptV K v) z)
def BaseChangeSatakeParameter (h : k ≤ K) (τ : CF k) (v : AutomorphicTensorProduct.Pl K) : Multiset ℂ := (satI {τ} (und h v)).map (· ^ fd h v)

theorem patch (I : In) (uK : IsUnramifiedCMField K) (h : k ≤ K) (τ : CF k) (G₀ : Set (AutomorphicTensorProduct.Pl k)) (hG : ∀ᶠ u in cofinite, u ∈ G₀)
    (hs : ∀ u ∈ G₀, (τ.f.loc u).Sph)
    (hL : ∀ B : Finset (AutomorphicTensorProduct.Pl K), ∃ (K₁ : Fld) (_ : NumberField K₁) (_ : IsCMField K₁) (s σ η : _) (C₁ : CycExt K K₁ 2 s σ η)
      (A₁ : CF K₁), IsUnramifiedCMField K₁ ∧ A₁.f.Unitary ∧ WBC (h.trans C₁.le) {τ} {A₁} ∧ (∀ v ∈ B, und h v ∈ G₀ → SplitIn C₁.le v) ∧
      ∀ w, und (h.trans C₁.le) w ∈ G₀ → (A₁.f.loc w).Sph ∧
        AutomorphicTensorProduct.sat (A₁.f.loc w) = (SphericalExponents τ (und (h.trans C₁.le) w)).map fun z => (SymplecticTransfer.qv w : ℂ) ^ (-z)) :
    ∃ σ : CF K, σ.f.Unitary ∧ WBC h {τ} {σ} ∧ (∀ (K₁ : Fld) [NumberField K₁] (h₁ : K ≤ K₁) (A₁ : Isob K₁),
      WBC (h.trans h₁) {τ} A₁ → WBC h₁ {σ} A₁) ∧ ∀ v, und h v ∈ G₀ → (σ.f.loc v).Sph ∧
        AutomorphicTensorProduct.sat (σ.f.loc v) = (AutomorphicTensorProduct.sat (τ.f.loc (und h v))).map (· ^ fd h v) := by
  have tr : ∀ (K₁ : Fld) [NumberField K₁] (h₁ : K ≤ K₁) (A₁ : Isob K₁), WBC (h.trans h₁) {τ} A₁ →
      ∀ᶠ w in cofinite, satI A₁ w = (BaseChangeSatakeParameter h τ (und h₁ w)).map (· ^ fd h₁ w) := fun K₁ _ h₁ A₁ b => by
    filter_upwards [b] with w a
    rw [a, BaseChangeSatakeParameter, Multiset.map_map, AutomorphicTensorProduct.fd_trans h h₁ w, BaseChangeAndInduction.placeUnder_trans₂ h h₁ w]
    exact Multiset.map_congr rfl fun z _ => pow_mul _ _ _
  obtain ⟨A, uA, hA⟩ := I.pi K {v | und h v ∈ G₀} (DL h τ) (BaseChangeSatakeParameter h τ) fun B => by
    obtain ⟨K₁, _, _, s, σ, η, C₁, A₁, u₁, uA₁, wb, sp, ex⟩ := hL B
    refine ⟨K₁, inferInstance, s, σ, η, C₁, {A₁}, I.ds K K₁ 2 s σ η C₁ Nat.prime_two uK u₁,
      I.bw K K₁ 2 s σ η C₁ Nat.prime_two uK u₁, unit_one.2 uA₁, tr K₁ C₁.le _ wb, fun v hv hg => ⟨sp v hv hg, fun w e hsp => ?_⟩⟩
    have hf := BaseChangeAndInduction.SupportCharacterSeparation.residueDegree_of_localIso hsp
    obtain rfl := placeUnder_eq_of_splE hsp
    have hg' : und (h.trans C₁.le) w ∈ G₀ := by rw [BaseChangeAndInduction.placeUnder_trans₂ h C₁.le w]; exact hg
    obtain ⟨s1, s2⟩ := ex w hg'
    rw [supI_singleton₂, supp_of_sat I.gl A₁.f A₁.2 s1 s2, DL, Multiset.map_map, BaseChangeAndInduction.placeUnder_trans₂ h C₁.le w]
    exact Multiset.map_congr rfl fun z _ => (BaseChangeAndInduction.QuadraticBaseChangeDatum.pullNu hsp hf z).symm
  have key : ∀ v, und h v ∈ G₀ → SphI A v → satI A v = BaseChangeSatakeParameter h τ v := fun v h1 h3 => by
    rw [satI_eq_map_supI I.gl A v h3, hA v h1, DL, Multiset.map_map, BaseChangeSatakeParameter, satI_singleton₃, (satake_and_supp_eq_map_Zx I.gl τ (hs _ h1)).1, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp_apply]
    rw [TensorLocalData.gv_ptV_ch_nu_eq_qv_cpow]
    exact (cpow_fd (SymplecticTransfer.residueCard_pos₃ _) (qv_eq_qv_und_pow_fd h v) z).symm
  have ae : ∀ᶠ v in cofinite, satI A v = BaseChangeSatakeParameter h τ v := by
    filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := h) hG, sph_ae' A] with v h1 h3
    exact key v h1 h3
  obtain ⟨K₁, _, _, s, σ, η, C₁, A₁, u₁, uA₁, wb, -, -⟩ := hL ∅
  obtain ⟨σ', rfl⟩ := singleton_of' I.bw I.wo I.sm uK uA C₁ u₁ uA₁ (weakBaseChange_of_satake ae (tr K₁ C₁.le _ wb))
  refine ⟨σ', unit_one.1 uA, ae, fun K₂ _ h₁ A₂ b => weakBaseChange_of_satake ae (tr K₂ h₁ _ b), fun v hv => ?_⟩
  obtain ⟨K₂, _, _, s₂, σ₂, η₂, C₂, A₂, u₂, uA₂, wb₂, sp₂, ex₂⟩ := hL {v}
  obtain ⟨w, rfl⟩ := mm2.exists_place_above₄ (k' := K₂) C₂.le v
  have hB := sp₂ _ (Finset.mem_singleton_self _) hv
  have hw : und (h.trans C₂.le) w ∈ G₀ := by rw [BaseChangeAndInduction.placeUnder_trans₂ h C₂.le w]; exact hv
  have ηu : η₂.Unr (und C₂.le w) := fun u _ => by
    rw [((I.pl K K₂ 2 s₂ σ₂ η₂ C₂ Nat.prime_two _).2.1.1 hB)]; rfl
  have sσ := (((I.ls K K₂ 2 s₂ σ₂ η₂ C₂ Nat.prime_two uK u₂ {σ'} {A₂} uA (unit_one.2 uA₂)).2
    (weakBaseChange_of_satake ae (tr K₂ C₂.le _ wb₂))).2 w).2.1 ηu (by simpa [SphI] using (ex₂ w hw).1)
  have e := key _ hv sσ
  refine ⟨by simpa [SphI] using sσ, ?_⟩
  rw [BaseChangeSatakeParameter, satI_singleton₃, satI_singleton₃] at e
  exact e
end

end PolarisedDeformation.b6b
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.b6b
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct mm2
open AutomorphicRepresentationsGL (Cusp Fixes Hecke incl CycExt)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

def G0 {k : Fld} [NumberField k] {m : ℕ} (S : Finset (AutomorphicTensorProduct.Pl k)) (τ : Cusp k (Fin m)) : Set (AutomorphicTensorProduct.Pl k) :=
  {u | u ∉ S ∧ (τ.loc u).Sph}

theorem G0_ae {k : Fld} [NumberField k] {m : ℕ} (S : Finset (AutomorphicTensorProduct.Pl k)) (τ : Cusp k (Fin m)) :
    ∀ᶠ u in cofinite, u ∈ G0 S τ := by
  have a2 : ∀ᶠ u in cofinite, u ∉ S := S.finite_toSet.compl_mem_cofinite
  filter_upwards [a2, BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae τ] with u b2 b3
  exact ⟨b2, b3⟩

theorem fam (I : In) {k K X : Fld} [NumberField k] [IsCMField k] [NumberField K] [IsCMField K] {m kk : ℕ} {D : Set (Ideal Zb)}
    (hp : Pk m kk) (hk : Fd k) (uk : IsUnramifiedCMField k) (hkK : k ≤ K) (fdK : Fd K) (uK : IsUnramifiedCMField K) (hKX : K ≤ X)
    (fX : FiniteDimensional ℚ X) (gX : GalOver k X)
    (hkD : ∀ P ∈ D, (kk : Zb) ∉ P) {S : Finset (AutomorphicTensorProduct.Pl k)} (hD : DD k m S D) (lKD : ∀ P ∈ D, loc k P ≤ Gal K)
    {P₀ P₁ : Ideal Zb} (h0 : P₀ ∈ D) (h1 : P₁ ∈ D)
    (far : Far P₀ P₁) {π₀ : Cusp k (Fin m)} (w0 : W0 π₀) (t0 : ∀ P ∈ D, HasLargePrimeOrderType π₀ 1 P) (seed : PolarisedDeformation.BSeed π₀ D)
    (pot : IsPotentiallySphericalOutside π₀ D) {τ : Cusp k (Fin m)} (hm : 0 < m) (fτ : TypedForm (m * kk) τ D) (same : ∃ P ∈ D, HaveTypesOfSameOrder π₀ τ P)
    (hH : HilbertNinetyTowerProperty S {cf τ hm}) (lex : ∀ P : Ideal Zb, P.IsMaximal → ∃ l : ℕ, l.Prime ∧ (l : Zb) ∉ P ∧ ∀ Q ∈ D, (l : Zb) ∉ Q)
    (B : Finset (AutomorphicTensorProduct.Pl K)) :
    ∃ (K₁ : Fld) (_ : NumberField K₁) (_ : IsCMField K₁) (s σ η : _) (C₁ : CycExt K K₁ 2 s σ η)
      (A₁ : Cusp K₁ (Fin m)), IsUnramifiedCMField K₁ ∧ A₁.Unitary ∧ WBC (hkK.trans C₁.le) {cf τ hm} {cf A₁ hm} ∧ (∀ v ∈ B, SplitIn C₁.le v) ∧
      (∀ w, und (hkK.trans C₁.le) w ∈ G0 S τ → (A₁.loc w).Sph ∧
        AutomorphicTensorProduct.sat (A₁.loc w) = (SphericalExponents (cf τ hm) (und (hkK.trans C₁.le) w)).map fun z => (SymplecticTransfer.qv w : ℂ) ^ (-z)) ∧
      FieldTower₃ K K₁ ∧ (∀ φ, A₁.inf (rsC K₁ φ) = τ.inf (rsC k φ)) ∧
      ∀ P ∈ D, loc K P ≤ Gal K₁ ∧ IsSupercuspidalAt₂ A₁ P ∧ ∀ e ϑ, IsDepthZeroSupercuspidalType τ P e ϑ → IsDepthZeroSupercuspidalType A₁ P e ϑ := by
  obtain ⟨k₁, _, _, s₁, σ₁, η₁, C, nF₁, t, A, ok, dj, hB, st⟩ := stage I hp hk uk hkK fdK fX gX hkD hD lKD h0 h1 far w0 t0 seed
    pot hm fτ same hH (B.image (und hkK))
  have iCM : IsCMField (k₁ ⊔ K : Fld) := isCMField_sup k₁ K
  have uF : IsUnramifiedCMField (k₁ ⊔ K : Fld) := isUnramifiedCMField_mono le_sup_right uK
  obtain ⟨t', τ', C₁⟩ := cyc_disj C hkK hKX dj (Gal_sup k₁ K) le_sup_right
  obtain ⟨h1', n1, b1⟩ := st.bt
  obtain ⟨h2, n2, b2⟩ := st.ba.2.1
  have uτ := fτ.conjSelfDual₂.1
  refine ⟨(k₁ ⊔ K : Fld), nF₁, iCM, t', τ', _, C₁, A, uF, st.ba.1.1, weakBaseChange_trans₂ I.wo b1 b2, fun v hv => ?_, fun w hw =>
    exact_w I C uk ok.1 uτ hD st lex hm _ hw.1 hw.2, (I.tw k k₁ K hk fdK hkK st.tw1).1, fun φ => ?_, fun P m =>
      ⟨fun x hx => ?_, st.sc P m, fun e ϑ y => st.tyA P m e ϑ (isDepthZeroSupercuspidalType_of_loc_le I.up hk st.tw1 uτ st.ut ⟨h1', n1, b1⟩ (hD.max P m) (st.l1 P m) y)⟩⟩
  · obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over K v
    obtain rfl : (pt K P hP).v = v := HeightOneSpectrum.ext e
    have a := hB _ (Finset.mem_image_of_mem _ hv)
    rw [ke.under_place_point_of_le k K P hP hkK] at a
    have a' := (ke.splitIn_iff k k₁ P hP C.le).1 a
    refine (ke.splitIn_iff K _ P hP C₁.le).2 fun g hg x hx => ?_
    rw [Gal_sup]
    exact ⟨a' g (Gal_anti hkK hg) ⟨hx.1, Gal_anti hkK hx.2⟩, hx.2⟩
  · have e1 := st.ba.2.2 φ
    have e2 := (I.up m k k₁ τ t hk st.tw1 uτ st.ut ⟨h1', n1, b1⟩).2.2.1 φ
    exact e1.trans e2
  · rw [Gal_sup]
    exact ⟨st.l1 P m ⟨hx.1, Gal_anti hkK hx.2⟩, hx.2⟩

theorem place_L (hc : Chebotarev) {k L : Fld} [NumberField k] [NumberField L] (hkL : k ≤ L) {m : ℕ} (hm : m.Prime)
    (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) : ∃ (P : Ideal Zb) (p : ℕ), P.IsMaximal ∧ p.Prime ∧ (p : Zb) ∈ P ∧ p ∉ B ∧
      (∀ P' : Ideal Zb, P'.IsMaximal → (p : Zb) ∈ P' → Dec P' ≤ Gal L ∧ GaloisComparison.qq k P' ≡ 1 [MOD 4 * m ^ 2]) ∧ TyD m k P := by
  have pos : 0 < 4 * m ^ 2 * (m ^ 2 * (PrimeOrderBound m).factorial) := by
    have := hm.pos; have := (PrimeOrderBound m).factorial_pos; positivity
  obtain ⟨P, p, hP, pp, pP, pB, h⟩ := split_prime hc L inferInstance pos B hB
  have qq' : ∀ P' : Ideal Zb, P'.IsMaximal → (p : Zb) ∈ P' → GaloisComparison.qq k P' ≡ 1 [MOD 4 * m ^ 2 * (m ^ 2 * (PrimeOrderBound m).factorial)] := fun P' a b => by
    have e := placeNorm_eq_of_loc_le a (inf_le_left.trans (h P' a b).1) hkL
    rw [← e]; exact (h P' a b).2
  exact ⟨P, p, hP, pp, pP, pB, fun P' a b => ⟨(h P' a b).1, (qq' P' a b).of_mul_right _⟩,
    typeDatum_of_modEq hm inferInstance hP pp pP ((h P hP pP).1.trans (Gal_anti hkL)) ((qq' P hP pP).of_mul_left _)⟩

section
variable {k : Fld} [NumberField k] {m r : ℕ} {P₀ P₁ : Ideal Zb} {p₀ p₁ : ℕ}

theorem seed_two' (I : In) (hr : r.Prime) (r2 : r ≠ 2) (hk : Fd k) (h : DegreeOnePlacePair k m P₀ P₁ p₀ p₁) (t0 : TyD r k P₀)
    (t1 : TyD r k P₁) : ∃ π₀ : Cusp k (Fin r), W0 π₀ ∧
      (∃ (e : ℕ) (ϑ : G → ℂˣ), e.Prime ∧ PrimeOrderBound r < e ∧ IsDepthZeroSupercuspidalType π₀ P₀ e ϑ) ∧
      (∃ (e : ℕ) (ϑ : G → ℂˣ), e.Prime ∧ PrimeOrderBound r < e ∧ IsDepthZeroSupercuspidalType π₀ P₁ e ϑ) ∧ PolarisedDeformation.BSeed π₀ (PlacesOverPair k P₀ P₁) ∧ IsPotentiallySphericalOutside π₀ (PlacesOverPair k P₀ P₁) := by
  obtain ⟨s₀, θ₀, a0, b0, c0, d0, e0⟩ := t0
  obtain ⟨s₁, θ₁, a1, b1, c1, d1, e1⟩ := t1
  have ne : P₀ ≠ P₁ := fun e => h.ne (prime_uniq h.h0 h.q0 h.q1 h.m0 (e ▸ h.m1))
  obtain ⟨s, i0, i1⟩ : ∃ s : Ideal Zb → ℕ, s P₀ = s₀ ∧ s P₁ = s₁ :=
    ⟨fun P => if P = P₀ then s₀ else s₁, if_pos rfl, if_neg ne.symm⟩
  obtain ⟨θ, j0, j1⟩ : ∃ θ : Ideal Zb → G → ℂˣ, θ P₀ = θ₀ ∧ θ P₁ = θ₁ :=
    ⟨fun P => if P = P₀ then θ₀ else θ₁, if_pos rfl, if_neg ne.symm⟩
  obtain ⟨π₀, w, hy, bs, pot⟩ := I.seed r k (PlacePair P₀ P₁) s θ hr r2 hk h.reps ⟨P₀, by simp [PlacePair]⟩ fun P m => by
    simp only [PlacePair, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with rfl | rfl
    · rw [i0, j0]; exact ⟨(h.d0 _ h.h0 h.m0).1, a0, c0, d0, e0⟩
    · rw [i1, j1]; exact ⟨(h.d1 _ h.h1 h.m1).1, a1, c1, d1, e1⟩
  have y0 := hy P₀ (by simp [PlacePair])
  have y1 := hy P₁ (by simp [PlacePair])
  rw [i0, j0] at y0
  rw [i1, j1] at y1
  exact ⟨π₀, w, ⟨s₀, θ₀, a0, b0, y0⟩, ⟨s₁, θ₁, a1, b1, y1⟩, bs, pot⟩
end

end PolarisedDeformation.b6b
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.b6b
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct mm2
open AutomorphicRepresentationsGL (Cusp Fixes Hecke incl CycExt)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

theorem core (I : In) : PolarisedDeformation.B.Out := by
  intro k _ _ hB L _ hkL n bad hn pm
  have hc : Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  have hk : Fd k := ke.isUnramifiedCMField_of_base k hB
  have uk : IsUnramifiedCMField k := hB.1
  have m2 : 2 * n + 1 ≠ 2 := by omega
  have hm : 0 < 2 * n + 1 := Nat.succ_pos _
  have hpv : ∀ v : AutomorphicTensorProduct.Pl k, ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal := fun v => by
    obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k v
    have := hP
    obtain ⟨p, hp, hpP⟩ := exists_prime_under P
    exact ⟨p, hp, e ▸ (nat_mem_under k P p).2 hpP⟩
  choose pv' pv1 pv2 using hpv
  have hB₀ : ∀ p ∈ bad.image pv', p.Prime := fun p m => by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 m; exact pv1 v
  obtain ⟨P₀, p₀, a0, b0, c0, d0, e0, f0⟩ := place_L hc hkL pm (bad.image pv') hB₀
  obtain ⟨P₁, p₁, a1, b1, c1, d1, e1, f1⟩ := place_L hc hkL pm (insert p₀ (bad.image pv')) fun p m => by
    rcases Finset.mem_insert.1 m with rfl | m
    · exact b0
    · exact hB₀ p m
  have h : DegreeOnePlacePair k (2 * n + 1) P₀ P₁ p₀ p₁ := ⟨a0, a1, b0, b1, c0, c1, fun e => d1 (e ▸ Finset.mem_insert_self _ _),
    fun P' a b => ⟨(e0 P' a b).1.trans (Gal_anti hkL), (e0 P' a b).2⟩, fun P' a b => ⟨(e1 P' a b).1.trans (Gal_anti hkL), (e1 P' a b).2⟩⟩
  obtain ⟨π₀, w0, y0, y1, bs, pot⟩ := seed_two' I pm m2 hk h f0 f1
  have t0 := ty1_of_mem_Dz I.lo hk hm w0.1 (ty1_of y0) (ty1_of y1)
  have sc : ∀ {P : Ideal Zb} (hP : P.IsMaximal), (∃ (e : ℕ) (ϑ : G → ℂˣ), e.Prime ∧ PrimeOrderBound (2 * n + 1) < e ∧ IsDepthZeroSupercuspidalType π₀ P e ϑ) →
      Cu (localComponentClass π₀ (pv k P hP)) ∧ dm (localComponentClass π₀ (pv k P hP)) = 2 * n + 1 := fun {P} hP ⟨e, ϑ, _, _, ty⟩ => by
    obtain ⟨_, c⟩ := (I.lo _ k π₀ P hm hk w0.1.1).2.2.2.2.2.2.2.2.1 e ϑ ty
    exact ⟨c, BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent π₀ _⟩
  obtain ⟨T, hT1, hT2⟩ : ∃ T : Types k (2 * n + 1), T.S1 = S1z k h.h0 h.h1 ∧ ∀ w, T.τ0 w = localComponentClass π₀ w := by
    refine ⟨⟨S1z k h.h0 h.h1, ⟨pv k P₀ h.h0, mem_S1z_iff.2 (.inl rfl)⟩, h.sp, fun w => localComponentClass π₀ w, fun w hw => ?_⟩, rfl, fun _ => rfl⟩
    rcases mem_S1z_iff.1 hw with rfl | rfl
    · exact sc h.h0 y0
    · exact sc h.h1 y1
  have hS : T.S = S1z k h.h0 h.h1 ∪ (S1z k h.h0 h.h1).image cv := by rw [Types.S, hT1]
  have hD : DD k (2 * n + 1) T.S (PlacesOverPair k P₀ P₁) := hS ▸ h.dd
  have lLD : ∀ P ∈ PlacesOverPair k P₀ P₁, Dec P ≤ Gal L := fun P a => by
    rcases h.mem a with c | c
    · exact (e0 P (h.isMaximal_of_mem_primeSet a) c).1
    · exact (e1 P (h.isMaximal_of_mem_primeSet a) c).1
  refine ⟨T, ?_, fun v hv => ?_, fun κ => ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv hb
    obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k v
    have ev : pv k P hP = v := HeightOneSpectrum.ext e
    have hv' : pv k P hP ∈ T.S := by rw [ev]; exact hv
    have a : P ∈ PlacesOverPair k P₀ P₁ := (hD.iff P hP).2 hv'
    have q : (pv' v : Zb) ∈ P := (nat_mem_under k P _).1 (e ▸ pv2 v)
    rcases h.mem a with c | c
    · have := prime_uniq hP (pv1 v) b0 q c
      exact d0 (this ▸ Finset.mem_image_of_mem _ hb)
    · have := prime_uniq hP (pv1 v) b1 q c
      exact d1 (this ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb))
  · obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k v
    obtain rfl : pv k P hP = v := HeightOneSpectrum.ext e
    have a : P ∈ PlacesOverPair k P₀ P₁ := (hD.iff P hP).2 hv
    exact (ke.splitIn_iff k L P hP hkL).2 fun g hg => inf_le_left.trans (lLD _ (hD.inv P a g (mem_gal_kp_of_mem_gal g hg)))
  obtain ⟨kk, kg, kq⟩ := Nat.exists_infinite_primes (κ + (2 * n + 1) + p₀ + p₁ + 3)
  have hp : Pk (2 * n + 1) kk := ⟨pm, kq, m2, by omega, by omega⟩
  have hkD : ∀ P ∈ PlacesOverPair k P₀ P₁, (kk : Zb) ∉ P := fun P a c => by
    rcases h.mem a with x | x
    · have := prime_uniq (h.isMaximal_of_mem_primeSet a) kq b0 c x; omega
    · have := prime_uniq (h.isMaximal_of_mem_primeSet a) kq b1 c x; omega
  have lex : ∀ P : Ideal Zb, P.IsMaximal → ∃ l : ℕ, l.Prime ∧ (l : Zb) ∉ P ∧ ∀ Q ∈ PlacesOverPair k P₀ P₁, (l : Zb) ∉ Q := fun P hP => by
    have := hP
    obtain ⟨p, hp', hpP⟩ := exists_prime_under P
    obtain ⟨l, lg, lq⟩ := Nat.exists_infinite_primes (p₀ + p₁ + p + 1)
    refine ⟨l, lq, fun c => ?_, fun Q a c => ?_⟩
    · have := prime_uniq hP lq hp' c hpP; omega
    · rcases h.mem a with x | x
      · have := prime_uniq (h.isMaximal_of_mem_primeSet a) lq b0 c x; omega
      · have := prime_uniq (h.isMaximal_of_mem_primeSet a) lq b1 c x; omega
  refine ⟨⟨fun _ => 0, fun _ => (2 * n + 1) * kk, by simp, fun _ => rfl⟩, fun φ => ⟨rfl, ?_⟩, fun τ hτ K _ _ hkK hKL => ?_⟩
  · show κ ≤ (2 * n + 1) * kk
    nlinarith
  obtain ⟨z, uτ, cjτ, wτ, clτ⟩ := hτ
  have cτ : IsUnitaryConjSelfDual τ := ⟨uτ, inferInstance, cjτ⟩
  have s0 : pv k P₀ h.h0 ∈ T.S1 := hT1 ▸ mem_S1z_iff.2 (.inl rfl)
  have s1 : pv k P₁ h.h1 ∈ T.S1 := hT1 ▸ mem_S1z_iff.2 (.inr rfl)
  have ty0 : ∀ {e ϑ}, IsDepthZeroSupercuspidalType π₀ P₀ e ϑ → IsDepthZeroSupercuspidalType τ P₀ e ϑ := fun y =>
    isDepthZeroSupercuspidalType_twist I.lo hk hm uτ w0.1.1 h.h0 ((clτ _ s0).trans (by rw [hT2])) y
  have ty1 : ∀ {e ϑ}, IsDepthZeroSupercuspidalType π₀ P₁ e ϑ → IsDepthZeroSupercuspidalType τ P₁ e ϑ := fun y =>
    isDepthZeroSupercuspidalType_twist I.lo hk hm uτ w0.1.1 h.h1 ((clτ _ s1).trans (by rw [hT2])) y
  have up1 : ∀ {a b : Cusp k (Fin (2 * n + 1))} {P : Ideal Zb}, (∀ {e ϑ}, IsDepthZeroSupercuspidalType a P e ϑ → IsDepthZeroSupercuspidalType b P e ϑ) →
      (∃ (e : ℕ) (ϑ : G → ℂˣ), e.Prime ∧ PrimeOrderBound (2 * n + 1) < e ∧ IsDepthZeroSupercuspidalType a P e ϑ) → HasLargePrimeOrderType b 1 P := fun f ⟨e, ϑ, x, y, w⟩ =>
    ⟨e, ϑ, x, y, x.one_lt.ne', f w⟩
  have fτ : TypedForm ((2 * n + 1) * kk) τ (PlacesOverPair k P₀ P₁) := ⟨cτ, ap_of_wt _ (fun _ => rfl) (fun _ => rfl) wτ,
    ty1_of_mem_Dz I.lo hk hm cτ (up1 ty0 y0) (up1 ty1 y1)⟩
  have same : ∃ P ∈ PlacesOverPair k P₀ P₁, HaveTypesOfSameOrder π₀ τ P := by
    obtain ⟨e, ϑ, x, y, w⟩ := y0
    exact ⟨P₀, left_mem_placesOverPair h, e, ϑ, ϑ, x, y, w, ty0 w⟩
  have cst : CSt T.S := fun v hv => by
    rcases Finset.mem_union.1 hv with a | a
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ a)
    · obtain ⟨w, wm, rfl⟩ := Finset.mem_image.1 a
      rw [AutomorphicTensorProduct.conjPlace_conjPlace₂]
      exact Finset.mem_union_left _ wm
  have scs : ScS T.S {cf τ hm} := fun π m => by
    obtain rfl := Multiset.mem_singleton.1 m
    obtain ⟨e, ϑ, -, -, -, ty⟩ := fτ.ty P₀ (left_mem_placesOverPair h)
    obtain ⟨_, c⟩ := (I.lo _ k τ P₀ hm hk uτ).2.2.2.2.2.2.2.2.1 e ϑ ty
    exact ⟨pv k P₀ h.h0, Finset.mem_union_left _ s0, c⟩
  have hH : HilbertNinetyTowerProperty T.S {cf τ hm} := I.hf k hB T.S {cf τ hm} cst (unit_one.2 uτ) scs
  have uK : IsUnramifiedCMField K := isUnramifiedCMField_mono hkK uk
  have fdK : Fd K := by
    obtain ⟨-, E₀, hE, hle, ⟨a, x, b, c, d⟩, hd⟩ := hB
    exact ke.isUnramifiedCMField_of_base K ⟨uK, E₀, hE, hle.trans hkK, ⟨a, x, b, hkK c, d⟩, hd⟩
  obtain ⟨X, fX, hKX, nX, -⟩ := exists_normal' (inferInstance : FiniteDimensional ℚ K)
  have lKD : ∀ P ∈ PlacesOverPair k P₀ P₁, loc k P ≤ Gal K := fun P a =>
    inf_le_left.trans ((lLD P a).trans (Gal_anti hKL))
  have Fm := fam I hp hk uk hkK fdK uK hKX fX (nX.over (hkK.trans hKX)) hkD hD lKD (left_mem_placesOverPair h) (mem1 h) h.far w0 t0 bs pot hm fτ
    same hH lex
  obtain ⟨σ, uσ, wb, ext, sph⟩ := patch I uK hkK (cf τ hm) (G0 T.S τ) (G0_ae T.S τ) (fun u hu => hu.2) fun B => by
    obtain ⟨K₁, _, _, s, σ, η, C₁, A₁, u₁, uA₁, wbA, sp, ex, -, -, -⟩ := Fm B
    exact ⟨K₁, inferInstance, inferInstance, s, σ, η, C₁, cf A₁ hm, u₁, uA₁, wbA, fun v hv _ => sp v hv, ex⟩
  have rk : σ.rk = 2 * n + 1 := by
    have := ((I.wo k K hkK {cf τ hm} {cf τ hm} {σ} {σ}).2 wb).2.1
    have e : (cf τ hm).rk = σ.rk := by simpa [rank] using this.symm
    exact e.symm
  obtain ⟨σ', rfl⟩ := AutomorphicTensorProduct.exists_cusp_cast_cf_eq σ hm rk
  obtain ⟨K₁, _, _, s, σ, η, C₁, A₁, u₁, uA₁, wbA, -, -, tw, inf, ins⟩ := Fm ∅
  have bc : IsWeakBaseChangeOf σ' A₁ := ⟨C₁.le, hm, ext K₁ C₁.le _ wbA⟩
  obtain ⟨-, -, hinf, -, -, -, X⟩ := I.up _ K K₁ σ' A₁ fdK tw uσ uA₁ bc
  have hle : K ≤ K₁ := C₁.le
  refine ⟨σ', ⟨uσ, wb⟩, isUnitaryConjSelfDual_of_weakBaseChange I.wo I.sm hkK hm cτ uσ wb, fun φ => (hinf φ).symm.trans (inf φ), fun P hP s => ?_, fun P hP hv => ?_⟩
  · have nS : (pt k P hP).v ∉ T.S := fun c => by
      obtain ⟨e, ϑ, -, -, -, ty⟩ := fτ.ty P ((hD.iff P hP).2 c)
      obtain ⟨_, cu⟩ := (I.lo _ k τ P hm hk uτ).2.2.2.2.2.2.2.2.1 e ϑ ty
      exact not_sph_of_cu I.gl τ hm (by omega) cu s.2
    have eu : und hkK (pt K P hP).v = (pt k P hP).v := ke.under_place_point_of_le k K P hP hkK
    have hv : und hkK (pt K P hP).v ∈ G0 T.S τ := by rw [eu]; exact ⟨nS, s.2⟩
    obtain ⟨a, b⟩ := sph _ hv
    rw [eu] at b
    exact ⟨⟨hP, a⟩, b⟩
  · have a : P ∈ PlacesOverPair k P₀ P₁ := (hD.iff P hP).2 hv
    obtain ⟨lq, scA, tyA⟩ := ins P a
    obtain ⟨-, -, -, -, -, scd, potd, -, -⟩ := X P
    have ie := inertia_inf_eq_of_loc_le lq hle
    have qe := placeNorm_eq_of_loc_le hP lq hle
    refine ⟨scd scA, fun e ϑ y => ?_⟩
    obtain ⟨y1, y2, y3, y4⟩ := tyA e ϑ (y)
    rw [qe] at y2 y3 y4
    exact ⟨by unfold Tm at y1 ⊢; rwa [ie] at y1, y2, y3, potd _ (fun g hg => lq ⟨Ine_le_Dec P hg.1, hg.2⟩) y4⟩

end PolarisedDeformation.b6b
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicRepresentationsGL (Cusp)

theorem B.out (seed : B.Seed) (main : B.Main) (de : B.TowerDescent₃) (dn : B.Dn) (tw : B.Tw) (ty : B.TypesTransfer) (hf : AutomorphicTensorProduct.HilbertNinetyBaseFields) (quad : AutomorphicTensorProduct.Quad)
    (up : K.Up) (lo : K.Lo) (at' : K.At) (bc : K.BaseChangeSupercuspidalSplit) (gal2 : K.GaloisCompatibilityAwayFromEll) (pi : BaseChangeAndInduction.PatchI) (ds : BaseChangeAndInduction.Desc) (bw : BaseChangeAndInduction.BCw)
    (ls : BaseChangeAndInduction.WeakLiftSplitExactness) (wo : BaseChangeAndInduction.WeakLiftFormalProperties) (sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (gl : BaseChangeAndInduction.Glob) (pl : AutomorphicTensorProduct.Places) : B.Out :=
  b6b.core ⟨seed, main, de, dn, tw, ty, hf, quad, up, lo, at', bc, gal2, pi, ds, bw, ls, wo, sm, gl, pl⟩

theorem baseChangeForTwistsUniform_of_out (out : B.Out) : CMBaseChange.BaseChangeForTwistsUniform := by
  intro k _ _ hB L _ _ h n bad _ hn pm
  obtain ⟨T, a, b, c⟩ := out k hB L h n bad hn pm
  refine ⟨T, a, b, fun κ => ?_⟩
  obtain ⟨l, e, f⟩ := c κ
  refine ⟨l, e, fun τ hτ K _ _ h₁ hKL => ?_⟩
  obtain ⟨τK, cb, -, inf, -⟩ := f τ hτ K h₁ hKL
  refine ⟨τK, cb, fun φ => ?_⟩
  obtain ⟨ψ, hψ⟩ := AutomorphicRepresentationsGL.La.ext_emb φ
  have e : φ = rsC K ψ := RingHom.ext fun a => (hψ a).symm
  subst e
  exact inf ψ

theorem baseChangeForTwists_of_out (out : B.Out) : TensorProductLocalParameters.BaseChangeForTwists := by
  intro k _ _ hB K _ _ h n bad _ hn pm κ
  obtain ⟨T, a, b, c⟩ := out k hB K h n bad hn pm
  obtain ⟨l, e, f⟩ := c κ
  exact ⟨T, l, a, b, e, fun τ hτ => (f τ hτ K h le_rfl).imp fun _ x => x.1⟩

end PolarisedDeformation
end
end
