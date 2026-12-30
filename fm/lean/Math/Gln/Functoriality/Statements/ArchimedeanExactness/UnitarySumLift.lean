import Gln.Functoriality.Statements.ArchimedeanExactness.TransportStatement
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.StandardParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
open NumberField Matrix Complex Filter Representation
open scoped Classical DirectSum
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWeilGroup.WeakRelationFormalLift
open ArchimedeanLanglandsParameter (W Rec IsParameterOfIsobaricSum IsOrderedWeightBasis tw FormTemperedAtEmbedding WellDef UnitaryCuspidalSum)
open RamanujanSelberg (Form RealIsobaricSum)
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem sat_uniq {v : RamanujanSelberg.Pl F} {φ : RamanujanSelberg.G F n → ℂ} (h0 : φ ≠ 0) {a b : Multiset ℂ} (ha : RamanujanSelberg.Sat v φ a) (hb : RamanujanSelberg.Sat v φ b) :
    a = b := by
  obtain ⟨-, -, ⟨ϖ, hϖ⟩, -⟩ := RamanujanSelberg.hkL F n v
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ 0 := Function.ne_iff.1 h0
  refine RamanujanSelberg.HeckeCosetSatake.vieta (ha.1.trans hb.1.symm) fun i hi => ?_
  have hi' : i ≤ n := ha.1 ▸ hi
  have e := (ha.2.2 ϖ hϖ i hi' g).symm.trans (hb.2.2 ϖ hϖ i hi' g)
  have q : (√(RamanujanSelberg.q v) : ℂ) ≠ 0 := by
    have h1 : (0 : ℝ) < RamanujanSelberg.q v := by
      have := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)
      unfold RamanujanSelberg.q
      exact_mod_cast this
    exact_mod_cast (Real.sqrt_pos.2 h1).ne'
  exact mul_left_cancel₀ (pow_ne_zero _ q) (mul_right_cancel₀ hg e)

variable {Γ : Subgroup (Quaternion ℝ)ˣ} {V V' : Type} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid V'] [Module ℂ V']

theorem tw_zero (ρ : Representation ℂ Γ V) : tw 0 ρ = ρ := by
  refine MonoidHom.ext fun x => ?_
  show ((‖x.1.val‖ ^ (2 * (0 : ℝ)) : ℝ) : ℂ) • ρ x = ρ x
  simp

theorem wt_tr {ρ : Representation ℂ Γ V} {ρ' : Representation ℂ Γ V'} (e : ρ.Equiv ρ') {b : Module.Basis (Fin n) ℂ V} {l u}
    (h : IsOrderedWeightBasis ρ b l u) : IsOrderedWeightBasis ρ' (b.map e.toLinearEquiv) l u := by
  have c (x : Γ) (v : V) : ρ' x (e.toLinearEquiv v) = e.toLinearEquiv (ρ x v) :=
    (LinearMap.congr_fun (e.isIntertwining' x) v).symm
  refine ⟨fun y z i hy => ?_, h.2⟩
  simp only [Module.Basis.map_apply, c, h.1 y z i hy, map_smul]

theorem recC_tr {ρ : Representation ℂ Γ V} {ρ' : Representation ℂ Γ V'} (e : ρ.Equiv ρ') {R : Set (GL (Fin n) ℂ → ℂ) → Prop}
    (h : ArchimedeanLanglandsParameter.IsComplexParameterOf R ρ) : ArchimedeanLanglandsParameter.IsComplexParameterOf R ρ' := by
  obtain ⟨b, l, u, hw, hR⟩ := h
  exact ⟨_, l, u, wt_tr e hw, hR⟩

theorem rec_tr {τ : F →+* ℂ} {φ : RamanujanSelberg.G F n → ℂ} {ρ : Representation ℂ (W τ) V} {ρ' : Representation ℂ (W τ) V'}
    (e : ρ.Equiv ρ') (h : Rec τ φ ρ) : Rec τ φ ρ' :=
  ⟨fun e' => ArchimedeanWeilGroup.StandardParameterSorting.realReciprocity_of_equiv e (h.1 e'), fun e' h1 h2 => recC_tr e (h.2 e' h1 h2)⟩

theorem pure_of (hw : WellDef) (f : Form F) {τ : F →+* ℂ} {ρ : ArchimedeanLanglandsParameter.Par τ f.n} (hρ : Rec τ f.φ ρ) (hb : FormTemperedAtEmbedding f τ) :
    AutomorphicRepresentation.HasExponentRealPart (n := f.n) ρ 0 := by
  obtain ⟨ρ0, b, l, u, h0, hW, hu⟩ := hb
  obtain ⟨e⟩ := (((hw F f τ).2 ρ0 h0).1 ρ).1 hρ
  exact ⟨_, l, u, wt_tr e hW, hu⟩

theorem form_rep (hv : CuspFormParameterEqRepParameter) (f : Form F) (hu : SolubleTowers.IsAlmostEverywhereUnramifiedForm f) : ∃ π : AutomorphicRepresentation.Rep F f.n, π.Cuspidal ∧ π.Unitary ∧
    (∀ᶠ v in cofinite, ∀ c, RamanujanSelberg.Sat v f.φ c → π.HasSatakeParameters v c) ∧ ∀ (τ : F →+* ℂ) (a : ArchimedeanLanglandsParameter.Par τ f.n), Rec τ f.φ a ↔ π.RecAt τ a := by
  obtain ⟨π, h1, h2, h3⟩ := (hv F f).1 hu
  refine ⟨π, h1, h2, ?_, (hv F f).2.2 π h1 h2 h3⟩
  filter_upwards [h3] with v hc' c hc
  obtain ⟨c', s, t⟩ := hc'
  rwa [sat_uniq f.cusp.ne hc s]

theorem lift (hv : CuspFormParameterEqRepParameter) (S : RealIsobaricSum F) (hs : S.Unitary) (hu : ∀ᶠ v in cofinite, ∃ c, S.HasIsobaricSatakeParameters v c) :
    ∃ T : UnitaryCuspidalSum F, (∀ᶠ v in cofinite, ∀ c, S.HasIsobaricSatakeParameters v c → T.HasSumSatakeParameters v c) ∧
      ∀ (τ : F →+* ℂ) {V : Type} [AddCommMonoid V] [Module ℂ V] (R : Representation ℂ (W τ) V), T.Rec τ R → IsParameterOfIsobaricSum S τ R := by
  have hU : ∀ i, SolubleTowers.IsAlmostEverywhereUnramifiedForm (S.f i) := fun i => by
    filter_upwards [hu] with v hc
    obtain ⟨c, b, h, e⟩ := hc
    exact ⟨_, h i⟩
  choose π h1 h2 h3 h4 using fun i => form_rep hv (S.f i) (hU i)
  refine ⟨⟨S.r, fun i => (S.f i).n, π, fun i => ⟨h1 i, h2 i⟩⟩, ?_, ?_⟩
  · filter_upwards [Filter.eventually_all.2 h3] with v hv' c hc
    obtain ⟨b, hb, e⟩ := hc
    refine ⟨b, fun i => hv' i _ (hb i), ?_⟩
    rw [e]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hs i]
  · rintro τ V _ _ R ⟨a, ha, ⟨e⟩⟩
    refine ⟨a, fun i => (h4 i τ (a i)).2 (ha i), ?_⟩
    have : (fun i => tw (S.x i) (a i)) = a := funext fun i => by rw [hs i, tw_zero]
    rw [this]
    exact ⟨e⟩

def oneEquiv {G : Type} [Group G] {U : Type} [AddCommMonoid U] [Module ℂ U] (a : Fin 1 → Representation ℂ G U) :
    (directSum (V := fun _ => U) a).Equiv (a 0) :=
  Representation.Equiv.mk (LinearEquiv.ofLinearMap (DirectSum.component ℂ (Fin 1) (fun _ => U) 0) (DirectSum.lof ℂ (Fin 1) (fun _ => U) 0)
    (by ext x; simp) (by
      ext i x
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp [DirectSum.component.lof_self])) (fun g => by
    ext i x
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [DirectSum.component.lof_self])
end ArchimedeanWeilGroup.WeakRelationFormalLift
end
