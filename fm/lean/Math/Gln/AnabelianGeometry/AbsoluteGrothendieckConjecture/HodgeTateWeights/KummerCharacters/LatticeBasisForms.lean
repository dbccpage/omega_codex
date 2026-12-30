import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.ImageCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedInvariants

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup Topology Filter
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def cyclotomicCharacterPadic : padicInertiaSubgroup p →* ℚ_[p]ˣ :=
  (Units.map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]).toMonoidHom).comp (inertiaCyclotomicChar p)

def cyclotomicValuePadic (σ : padicInertiaSubgroup p) : ℚ_[p] := ((cyclotomicCharacterPadic σ : ℚ_[p]ˣ) : ℚ_[p])

theorem cyclotomicValuePadic_val (σ : padicInertiaSubgroup p) : cyclotomicValuePadic σ = PadicInt.Coe.ringHom (inertiaCyclotomicCharVal p σ) := rfl

def cyclotomicScalarMul (n : ℕ) : padicInertiaSubgroup p →* (padicRationalSpace p n ≃ₗ[ℚ_[p]] padicRationalSpace p n) where
  toFun σ := LinearEquiv.smulOfUnit (cyclotomicCharacterPadic σ)
  map_one' := by
    ext a i
    change (((cyclotomicCharacterPadic 1 : ℚ_[p]ˣ)) • a) i = a i
    rw [map_one, one_smul]
  map_mul' σ τ := by
    ext a i
    change (((cyclotomicCharacterPadic (σ * τ) : ℚ_[p]ˣ)) • a) i = ((cyclotomicCharacterPadic σ : ℚ_[p]ˣ) • ((cyclotomicCharacterPadic τ : ℚ_[p]ˣ) • a)) i
    rw [map_mul, mul_smul]

def cyclotomicAction (n : ℕ) (G : Subgroup (padicInertiaSubgroup p)) (hG : IsOpen (G : Set (padicInertiaSubgroup p))) : OpenInertiaAction p n where
  G := G
  G_open := hG
  hom := (cyclotomicScalarMul n).comp G.subtype

theorem cyclotomicAction_in {n : ℕ} {G : Subgroup (padicInertiaSubgroup p)} (hG : IsOpen (G : Set (padicInertiaSubgroup p))) {σ : padicInertiaSubgroup p}
    (hσ : σ ∈ G) (a : padicRationalSpace p n) : cyclotomicAction n G hG σ a = cyclotomicValuePadic σ • a := by
  show OpenInertiaAction.fn _ σ a = _
  unfold OpenInertiaAction.fn
  rw [dif_pos (show σ ∈ (cyclotomicAction n G hG).G from hσ)]
  rfl

theorem cyclotomicAction_out {n : ℕ} {G : Subgroup (padicInertiaSubgroup p)} (hG : IsOpen (G : Set (padicInertiaSubgroup p))) {σ : padicInertiaSubgroup p}
    (hσ : σ ∉ G) (a : padicRationalSpace p n) : cyclotomicAction n G hG σ a = a := by
  show OpenInertiaAction.fn _ σ a = _
  unfold OpenInertiaAction.fn
  rw [dif_neg (show σ ∉ (cyclotomicAction n G hG).G from hσ)]
  rfl

theorem cyclotomicAction_int {n : ℕ} {G : Subgroup (padicInertiaSubgroup p)} (hG : IsOpen (G : Set (padicInertiaSubgroup p))) (σ : padicInertiaSubgroup p)
    (a : padicRationalSpace p n) (ha : ∀ i, ‖a i‖ ≤ 1) (i : Fin n) : ‖cyclotomicAction n G hG σ a i‖ ≤ 1 := by
  by_cases hσ : σ ∈ G
  · rw [cyclotomicAction_in hG hσ, Pi.smul_apply, smul_eq_mul, norm_mul, cyclotomicValuePadic_val]
    exact mul_le_one₀ (PadicInt.norm_le_one _) (norm_nonneg _) (ha i)
  · rw [cyclotomicAction_out hG hσ]
    exact ha i

theorem cyclotomicAction_cont {n : ℕ} {G : Subgroup (padicInertiaSubgroup p)} (hG : IsOpen (G : Set (padicInertiaSubgroup p))) (a : padicRationalSpace p n) :
    Continuous fun σ => cyclotomicAction n G hG σ a := by
  have hχ : Continuous fun σ : padicInertiaSubgroup p => cyclotomicValuePadic σ • a :=
    (continuous_subtype_val.comp (padicCyclotomicChar_cont.comp continuous_subtype_val)).smul continuous_const
  rw [continuous_iff_continuousAt]
  intro σ0
  by_cases h0 : σ0 ∈ G
  · refine hχ.continuousAt.congr ?_
    filter_upwards [hG.mem_nhds h0] with σ hσ
    rw [cyclotomicAction_in hG hσ]
  · have hc : IsOpen ((G : Set (padicInertiaSubgroup p))ᶜ) := (G.isClosed_of_isOpen hG).isOpen_compl
    refine (continuous_const (y := a)).continuousAt.congr ?_
    filter_upwards [hc.mem_nhds h0] with σ hσ
    rw [cyclotomicAction_out hG hσ]

def latticeBasisForm {n : ℕ} (w : Fin n → Fin n → ℤ_[p]) (j : Fin n) : padicRationalSpace p n →+ ℂ_[p] :=
  AddMonoidHom.mk' (fun a => algebraMap ℚ_[p] ℂ_[p] (∑ i, a i * (w i j : ℚ_[p]))) fun a b => by
    simp [add_mul, Finset.sum_add_distrib]

theorem eq_zero_of_padicInt_linearIndependent_sum_eq_zero {n : ℕ} (w : Fin n → Fin n → ℤ_[p]) (hw : LinearIndependent ℤ_[p] w) (a : Fin n → ℚ_[p])
    (h : ∀ j, ∑ i, a i * (w i j : ℚ_[p]) = 0) : a = 0 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  choose N hN using fun i => pow_unbounded_of_one_lt ‖a i‖ hp1
  let M := ∑ i, N i
  have hb : ∀ i, ‖(p : ℚ_[p]) ^ M * a i‖ ≤ 1 := fun i => by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
    have h1 : (p : ℝ) ^ N i ≤ (p : ℝ) ^ M :=
      pow_le_pow_right₀ hp1.le (Finset.single_le_sum (fun j _ => Nat.zero_le (N j)) (Finset.mem_univ i))
    have h2 : 0 < (p : ℝ) ^ M := pow_pos (by linarith) M
    rw [inv_mul_le_iff₀ h2, mul_one]
    exact ((hN i).le).trans h1
  let b : Fin n → ℤ_[p] := fun i => ⟨(p : ℚ_[p]) ^ M * a i, hb i⟩
  have hsum : ∑ i, b i • w i = 0 := by
    funext j
    apply Subtype.ext
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hbx : ∀ x, ((b x : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ M * a x := fun x => rfl
    simp only [PadicInt.coe_sum, PadicInt.coe_mul, hbx, PadicInt.coe_zero]
    rw [show (∑ i, (p : ℚ_[p]) ^ M * a i * (w i j : ℚ_[p])) = (p : ℚ_[p]) ^ M * ∑ i, a i * (w i j : ℚ_[p]) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, h j, mul_zero]
  have hb0 := Fintype.linearIndependent_iff.1 hw b hsum
  funext i
  have := congrArg Subtype.val (hb0 i)
  simp only [b, PadicInt.coe_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))

theorem exists_sum_mul_eq_ite_of_padicInt_linearIndependent {n : ℕ} (w : Fin n → Fin n → ℤ_[p]) (hw : LinearIndependent ℤ_[p] w) (k : Fin n) :
    ∃ a : Fin n → ℚ_[p], ∀ j, ∑ i, a i * (w i j : ℚ_[p]) = if j = k then 1 else 0 := by
  let W : (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] (Fin n → ℚ_[p]) :=
    { toFun := fun a j => ∑ i, a i * (w i j : ℚ_[p])
      map_add' := fun a b => by funext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by funext j; simp [Finset.mul_sum, mul_assoc] }
  have hinj : Function.Injective W := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    refine eq_zero_of_padicInt_linearIndependent_sum_eq_zero w hw a fun j => ?_
    have := congrFun ha j
    simpa [W] using this
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective.1 hinj) (fun j => if j = k then 1 else 0)
  refine ⟨a, fun j => ?_⟩
  have := congrFun ha j
  simpa [W] using this

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
