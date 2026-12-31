import Gln.Functoriality.SmallRank.Algebra.FiniteAlgebras.IdealsProductZero
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Defs
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace GLTwoDatum
section lin
variable {V : Type} [AddCommGroup V] [Module ℂ V] (Z B : Submodule ℂ V)
abbrev Quo : Type := Z ⧸ B.comap Z.subtype
def InducesOnQuotient (T : Module.End ℂ V) (t : Module.End ℂ (Quo Z B)) : Prop :=
  ∀ c : Z, ∃ h : T c ∈ Z, t (Submodule.Quotient.mk c) = Submodule.Quotient.mk ⟨T c, h⟩
variable {Z B}
theorem InducesOnQuotient.mul {T T' t t'} (h : InducesOnQuotient Z B T t) (h' : InducesOnQuotient Z B T' t') : InducesOnQuotient Z B (T * T') (t * t') := fun c => by
  obtain ⟨a, e⟩ := h' c
  obtain ⟨a', e'⟩ := h ⟨_, a⟩
  exact ⟨a', by rw [Module.End.mul_apply, e, e']; rfl⟩
theorem InducesOnQuotient.add {T T' t t'} (h : InducesOnQuotient Z B T t) (h' : InducesOnQuotient Z B T' t') : InducesOnQuotient Z B (T + T') (t + t') := fun c => by
  obtain ⟨a, e⟩ := h' c
  obtain ⟨a', e'⟩ := h c
  exact ⟨Z.add_mem a' a, by rw [LinearMap.add_apply, e, e']; rfl⟩
theorem InducesOnQuotient.sub {T T' t t'} (h : InducesOnQuotient Z B T t) (h' : InducesOnQuotient Z B T' t') : InducesOnQuotient Z B (T - T') (t - t') := fun c => by
  obtain ⟨a, e⟩ := h' c
  obtain ⟨a', e'⟩ := h c
  exact ⟨Z.sub_mem a' a, by rw [LinearMap.sub_apply, e, e']; rfl⟩
theorem InducesOnQuotient.smul {T t} (s : ℂ) (h : InducesOnQuotient Z B T t) : InducesOnQuotient Z B (s • T) (s • t) := fun c => by
  obtain ⟨a', e'⟩ := h c
  exact ⟨Z.smul_mem s a', by rw [LinearMap.smul_apply, e']; rfl⟩
theorem inducesOnQuotient_one : InducesOnQuotient Z B 1 1 := fun c => ⟨c.2, rfl⟩
theorem inducesOnQuotient_algebraMap (s : ℂ) : InducesOnQuotient Z B (algebraMap ℂ _ s) (algebraMap ℂ _ s) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; exact inducesOnQuotient_one.smul s
theorem InducesOnQuotient.congr {T T' t} (h : InducesOnQuotient Z B T t) (e : ∀ c ∈ Z, T' c = T c) : InducesOnQuotient Z B T' t := fun c => by
  obtain ⟨a', e'⟩ := h c
  exact ⟨by rw [e c c.2]; exact a', by rw [e']; congr 2; exact (e c c.2).symm⟩
theorem inducesOnQuotient_prod {n : ℕ} {T : Fin n → Module.End ℂ V} {t} (h : ∀ j, InducesOnQuotient Z B (T j) (t j)) :
    InducesOnQuotient Z B (List.ofFn T).prod (List.ofFn t).prod := by
  induction n with
  | zero => simpa using inducesOnQuotient_one
  | succ n ih => rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]; exact (h 0).mul (ih fun j => h j.succ)
theorem InducesOnQuotient.uniq {T t t'} (h : InducesOnQuotient Z B T t) (h' : InducesOnQuotient Z B T t') : t = t' := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨a, e⟩ := h c
  obtain ⟨a', e'⟩ := h' c
  rw [e, e']
theorem InducesOnQuotient.zero_iff {T t} (h : InducesOnQuotient Z B T t) : t = 0 ↔ ∀ c ∈ Z, T c ∈ B := by
  refine ⟨fun e c hc => ?_, fun e => LinearMap.ext fun w => ?_⟩
  · obtain ⟨a, e'⟩ := h ⟨c, hc⟩
    rw [e, LinearMap.zero_apply, eq_comm, Submodule.Quotient.mk_eq_zero] at e'
    exact e'
  · obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    obtain ⟨a, e'⟩ := h c
    rw [e', LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    exact e c c.2
theorem exists_inducesOnQuotient {T : Module.End ℂ V} (hZ : ∀ c ∈ Z, T c ∈ Z) (hB : ∀ c ∈ B, T c ∈ B) : ∃ t, InducesOnQuotient Z B T t :=
  ⟨Submodule.mapQ _ _ (T.restrict hZ) fun c hc => hB _ hc, fun c => ⟨hZ _ c.2, rfl⟩⟩
theorem exists_monoidHom_inducesOnQuotient {I : Type} [Monoid I] (l : I →* Module.End ℂ V) (hZ : ∀ s, ∀ c ∈ Z, l s c ∈ Z) (hB : ∀ s, ∀ c ∈ B, l s c ∈ B) :
    ∃ ρ : I →* Module.End ℂ (Quo Z B), ∀ s, InducesOnQuotient Z B (l s) (ρ s) := by
  choose r hr using fun s => exists_inducesOnQuotient (hZ s) (hB s)
  exact ⟨⟨⟨r, (hr 1).uniq (by rw [map_one]; exact inducesOnQuotient_one)⟩, fun a b => (hr (a * b)).uniq (by
    rw [map_mul]; exact (hr a).mul (hr b))⟩, hr⟩
end lin
section frm
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {b : G × Gf → ℝ}
  {Γ Γ' : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf}
theorem near_comb {c c' e e' : Frm G Gf ι} (s : ℂ) (h : Near b c c') (h' : Near b e e') : Near b (s • c + e) (s • c' + e') := by
  obtain ⟨T, h⟩ := h
  obtain ⟨T', h'⟩ := h'
  exact ⟨max T T', fun x hx => by simp [h x (lt_of_le_of_lt (le_max_left _ _) hx), h' x (lt_of_le_of_lt (le_max_right _ _) hx)]⟩
theorem form_zero : Form S Γ L (0 : Frm G Gf ι) := ⟨⟨by simp, by simp, by simp⟩, fun y => smooth_const_lieGroup 0⟩
theorem dExt_zero : dExt S (0 : Frm G Gf ι) = 0 := by
  funext x; simp [dExt, dRight]
theorem Form.mono {c : Frm G Gf ι} (h : Form S Γ L c) (le : Γ' ≤ Γ) : Form S Γ' L c :=
  ⟨⟨h.1.eqK, fun γ hγ => h.1.inv γ (le hγ), h.1.lev⟩, h.2⟩
theorem IsExactNearCusp.mono {c : Frm G Gf ι} (h : IsExactNearCusp S Γ L b c) (le : Γ' ≤ Γ) : IsExactNearCusp S Γ' L b c :=
  let ⟨γ, h1, h2⟩ := h; ⟨γ, Form.mono h1 le, h2⟩
variable (S Γ L) in
def Lin : Prop := ∀ c c' (s : ℂ), Form S Γ L c → Form S Γ L c' → Form S Γ L (s • c + c') ∧ dExt S (s • c + c') = s • dExt S c + dExt S c'
theorem exN_comb (H : Lin S Γ L) {c c' : Frm G Gf ι} (s : ℂ) (h : IsExactNearCusp S Γ L b c) (h' : IsExactNearCusp S Γ L b c') : IsExactNearCusp S Γ L b (s • c + c') := by
  obtain ⟨γ, h1, h2⟩ := h
  obtain ⟨γ', h3, h4⟩ := h'
  exact ⟨_, (H γ γ' s h1 h3).1, by rw [(H γ γ' s h1 h3).2]; exact near_comb s h2 h4⟩
def formSubmoduleOfPred (p : Frm G Gf ι → Prop) (h0 : p 0) (h : ∀ c c' (s : ℂ), p c → p c' → p (s • c + c')) : Submodule ℂ (Frm G Gf ι) where
  carrier := {c | p c}
  zero_mem' := h0
  add_mem' {a b} ha hb := by simpa using h a b 1 ha hb
  smul_mem' s a ha := by simpa using h a 0 s ha h0
variable (b) in
def ClosedNearCuspForms (H : Lin S Γ L) : Submodule ℂ (Frm G Gf ι) := formSubmoduleOfPred (fun c => Form S Γ L c ∧ ClN S b c)
  ⟨form_zero, 0, fun x _ => by rw [dExt_zero]⟩ fun c c' s h h' => ⟨(H c c' s h.1 h'.1).1, by
    have := near_comb s h.2 h'.2
    rw [← (H c c' s h.1 h'.1).2] at this
    simpa [ClN] using this⟩
variable (b) in
def BB (H : Lin S Γ L) : Submodule ℂ (Frm G Gf ι) := formSubmoduleOfPred (IsExactNearCusp S Γ L b)
  ⟨0, form_zero, 0, fun x _ => by rw [dExt_zero]⟩ fun c c' s h h' => exN_comb H s h h'
theorem dExt_leftTranslate₂ (g : G × Gf) (c : Frm G Gf ι) : dExt S (formLeftTranslation g c) = formLeftTranslation g (dExt S c) := by
  funext x
  simp only [dExt, dRight, formLeftTranslation, LinearMap.funLeft_apply, Prod.fst_mul, Prod.snd_mul, mul_assoc]
  rfl
theorem near_leftTranslate {g : G × Gf} {c₀ : ℝ} (hg : ∀ x, b (g * x) = b x + c₀) {c c' : Frm G Gf ι} (h : Near b c c') :
    Near b (formLeftTranslation g c) (formLeftTranslation g c') := by
  obtain ⟨T, h⟩ := h
  exact ⟨T - c₀, fun x hx => h _ (by rw [hg]; linarith)⟩
def hkM : MonoidAlgebra ℂ Gf →* Module.End ℂ (Frm G Gf ι) where
  toFun t :=
    { toFun := heckeAction₂ t
      map_add' := fun c c' => funext fun x => congrFun ((ArithmeticGroupCohomology.transl _ t).map_add (fun y => c (x.1, y)) fun y => c' (x.1, y)) x.2
      map_smul' := fun s c => funext fun x => congrFun ((ArithmeticGroupCohomology.transl _ t).map_smul s (fun y => c (x.1, y))) x.2 }
  map_one' := LinearMap.ext fun c => funext fun x => by simp [heckeAction₂]
  map_mul' t t' := LinearMap.ext fun c => funext fun x => by
    show heckeAction₂ _ _ _ = heckeAction₂ t (heckeAction₂ t' c) x
    simp only [heckeAction₂, map_mul]; rfl
theorem heckeActionHom_apply (t : MonoidAlgebra ℂ Gf) (c : Frm G Gf ι) : hkM t c = heckeAction₂ t c := rfl
theorem hecke_sub_algebraMap (t : MonoidAlgebra ℂ Gf) (s : ℂ) (c : Frm G Gf ι) : heckeAction₂ (t - algebraMap ℂ _ s) c = heckeAction₂ t c - s • c := by
  funext x
  simp only [heckeAction₂, map_sub, AlgHom.commutes]
  rfl
theorem near_hecke_of_near (hb : Lip b) (t : MonoidAlgebra ℂ Gf) {c c' : Frm G Gf ι} (h : Near b c c') : Near b (heckeAction₂ t c) (heckeAction₂ t c') := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, fun x _ => by simp [heckeAction₂]⟩
  | add s t hs ht =>
    have e : ∀ c : Frm G Gf ι, heckeAction₂ (s + t) c = (1 : ℂ) • heckeAction₂ s c + heckeAction₂ t c := fun c => funext fun x => by simp [heckeAction₂]
    rw [e, e]; exact near_comb 1 hs ht
  | single g s =>
    obtain ⟨T, h⟩ := h
    obtain ⟨C, hC⟩ := hb {(1, g)} isCompact_singleton
    refine ⟨T + C, fun x hx => ?_⟩
    have := abs_le.1 (hC x (1, g) rfl)
    have e : x * (1, g) = (x.1, x.2 * g) := by ext <;> simp
    rw [e] at this
    simp only [heckeAction₂, ArithmeticGroupCohomology.transl_single]
    rw [h _ (by linarith [this.1])]
end frm
end GLTwoDatum
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace GLTwoDatum
set_option maxHeartbeats 1000000 in
theorem eisenstein_gl2_of_reduction (hL : LeftFlowCartanFormula) (hH : PeriodAverageHomotopy) (hQ : CuspClosedFormCohomologousInvariant) (hC : Cut) (hB : HeightUnderBorel) (hN : NEx) (hP : UnipotentPartitionOfUnity) (hA : Arch) (hK : TorusHeckeOnInvariantForms)
    (hG : FiniteAlgebraicHeckeCharacters) : EisensteinAnnihilatorExactNearCusps := by
  intro cal flo _ _ E _ _ _ _ u C hu J hJ
  obtain ⟨bN, bT⟩ := hB E u C hu
  obtain ⟨sec, exN, hN'⟩ := hN E u C hu
  obtain ⟨nd, ⟨opn, lK⟩, den⟩ := hN' J hJ
  obtain ⟨f, hf⟩ := hP E u
  obtain ⟨n, m, m', ha⟩ := hA cal flo hB E u C hu
  obtain ⟨pres, sgI, ⟨U, hUo, hU, hUv⟩, hT⟩ := hK E u C hu J hJ
  have ca := cal _ _ _ _ _ u.S u.glTwoFiniteAdelicGroupProperty
  have lin : ∀ Γ, Lin u.S Γ (levelWithCentre J) := fun Γ c c' s h h' => ⟨((ca Γ _).1 c c' s h h').1, ((ca Γ _).1 c c' s h h').2.1⟩
  have lip : Lip (C.b 0) := fun Q hQ => let ⟨c, h⟩ := C.lip Q hQ; ⟨c, h 0⟩
  let l : AutomorphicRepresentationsGL.IdeleGroup₃ E →* Module.End ℂ (Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) :=
    { toFun := fun s => formLeftTranslation (aH E s)
      map_one' := LinearMap.ext fun c => funext fun x => by simp [formLeftTranslation]
      map_mul' := fun s t => LinearMap.ext fun c => funext fun x => by
        show c (aH E (s * t) * x) = c (aH E t * (aH E s * x))
        rw [mul_comm s t, map_mul, mul_assoc] }
  obtain ⟨ρ, hρ⟩ := exists_monoidHom_inducesOnQuotient (Z := ClosedNearCuspForms (C.b 0) (lin (RationalBorelAdelicUnipotent u C))) (B := BB (C.b 0) (lin (RationalBorelAdelicUnipotent u C))) l
    (fun s c hc => ⟨pres s c hc.1, by
      obtain ⟨c₀, h⟩ := bT s
      show Near _ (dExt u.S (formLeftTranslation _ c)) 0
      rw [dExt_leftTranslate₂]; exact near_leftTranslate h hc.2⟩)
    (fun s c ⟨γ, h1, h2⟩ => ⟨_, pres s γ h1, by
      obtain ⟨c₀, h⟩ := bT s
      rw [dExt_leftTranslate₂]; exact near_leftTranslate h h2⟩)
  obtain ⟨k, χ, hχ, hz⟩ := hG E _ ρ U n m m' hUo
    (fun t => (hρ _).uniq (inducesOnQuotient_one.congr fun c hc => funext fun x => hc.1.1.inv _ (sgI t) x))
    (fun s hs => (hρ _).uniq (inducesOnQuotient_one.congr fun c hc => hU s hs c hc.1))
    (fun z => (inducesOnQuotient_prod fun j => (hρ ((1, z j), 1)).sub (inducesOnQuotient_algebraMap _)).zero_iff.2 fun c hc => ha _ pres z c hc.1 hc.2)
  refine ⟨k, χ, fun j => ⟨(hχ j).1, fun v hv x hx => ?_⟩, fun v hv β hβ _ hc => ?_⟩
  · rw [(hχ j).2.2]; exact (hχ j).2.1 _ (hUv v hv x hx)
  set τ := (List.ofFn fun j => heckeT (v j) - algebraMap ℂ (MonoidAlgebra ℂ (GLTwoFiniteAdelic E)) (eisEv (χ j) (v j))).prod with hτ
  have τh : τ ∈ (levelWithCentre J).hecke := list_prod_mem fun t ht => by
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 ht
    exact sub_mem (hT _ (hv j)).1 (Subalgebra.algebraMap_mem _ _)
  have kill : ∀ c ∈ ClosedNearCuspForms (C.b 0) (lin (RationalBorelAdelicUnipotent u C)), IsExactNearCusp u.S (RationalBorelAdelicUnipotent u C) (levelWithCentre J) (C.b 0) (heckeAction₂ τ c) := by
    have r := inducesOnQuotient_prod (T := fun j => hkM (G := GiTwo E) (ι := u.ι) (heckeT (v j) - algebraMap ℂ _ (eisEv (χ j) (v j)))) fun j =>
      ((((hρ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ (v j) (SymplecticTransfer.unif (v j)))).smul (SymplecticTransfer.qv (v j) : ℂ)).add (hρ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ (v j) (SymplecticTransfer.unif (v j)))⁻¹)).sub
        (inducesOnQuotient_algebraMap (((χ j).χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ (v j) (SymplecticTransfer.unif (v j))) : ℂ) + (SymplecticTransfer.qv (v j) : ℂ) / (χ j).χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ (v j) (SymplecticTransfer.unif (v j)))))).congr
        fun c hc => by
          rw [heckeActionHom_apply, hecke_sub_algebraMap, (hT _ (hv j)).2 c hc.1, eisEv, (hχ j).2.2]; rfl
    intro c hc
    have := r.zero_iff.1 (hz _ _) c hc
    rw [hτ, ← heckeActionHom_apply, map_list_prod, List.map_ofFn]
    exact this
  have hβB : Form u.S (RationalBorelSubgroup₂ u C) (levelWithCentre J) β := Form.mono hβ inf_le_left
  obtain ⟨P, h, hty, hPi⟩ := hH cal hL _ _ _ _ _ u.S u.glTwoFiniteAdelicGroupProperty _ _ _ nd
  have iN : ∀ {V : Type} (g : ArchimedeanTimesFiniteGL2 E → V), (∀ n ∈ AdelicUnipotentSubgroup E, ∀ x, g (n * x) = g x) → IsLeftExpInvariant u.S (nLie E) g := fun g hg Z hZ s x => by
    have := hg _ (exN Z hZ s) x
    rwa [show ((u.S.ex Z s, 1) : ArchimedeanTimesFiniteGL2 E) * x = (u.S.ex Z s * x.1, x.2) from Prod.ext rfl (one_mul _)] at this
  obtain ⟨c', f', cl', inv', ex'⟩ := hQ cal _ _ _ _ _ u.S u.glTwoFiniteAdelicGroupProperty _ _ (levelWithCentre J) _ _ _ f (C.b 0) P h sec
    ⟨hf.sm, fun k hk y hy => hf.right k hk y (lK hy), fun γ hγ => hf.left γ (Subgroup.mem_sup_left hγ), hf.fin, hf.sum⟩
    (iN f fun n hn => hf.left n (Subgroup.mem_sup_right hn)) hty hPi lip (iN _ bN) (fun γ hγ => C.inv 0 γ hγ.1 hγ.2) β hβB
    (CuspHeightOrbitBound.exists_height_vanishing_of_hasCompactSupportMod C 0 _ hc)
  have e1 := (kill c' ⟨den c' f' inv', cl'⟩).mono (le_sup_left : RationalBorelSubgroup₂ u C ≤ RationalBorelAdelicUnipotent u C)
  have e2 : IsExactNearCusp u.S (RationalBorelSubgroup₂ u C) (levelWithCentre J) (C.b 0) (heckeAction₂ τ (β - c')) := by
    obtain ⟨γ, h1, h2⟩ := ex'
    have := ((ca (RationalBorelSubgroup₂ u C) _).2.1 γ h1).2.2.2.2.2.2.2.1 τ τh
    exact ⟨_, this.1, by rw [this.2.1]; exact near_hecke_of_near lip τ h2⟩
  have e3 := exN_comb (lin _) 1 e2 e1
  rw [one_smul, ← heckeActionHom_apply, ← heckeActionHom_apply, ← map_add, sub_add_cancel, heckeActionHom_apply] at e3
  exact hC cal _ _ _ _ _ u.S u.glTwoFiniteAdelicGroupProperty _ _ _ C lK opn _ (((ca u.Γ _).2.1 β hβ).2.2.2.2.2.2.2.1 τ τh).1 e3
end GLTwoDatum
end LocallySymmetricDeRham
end
end
