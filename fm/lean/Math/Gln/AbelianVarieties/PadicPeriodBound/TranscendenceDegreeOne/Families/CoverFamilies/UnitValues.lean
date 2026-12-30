import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.FamiliesAndPlaces
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.MapsInto
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.Barycentres

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.UltrafilterModuleSystem Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open PP ValLat PeriodBoundGradedLattices.Gd
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι : ExponentialSizeIndexSets b}
theorem val_unit {j} (u : (Matrix (ι.ι j) (ι.ι j) (R j))ˣ) (z : S.T ι j) : val (S.mp u.1 z) = val z := by
  have := length_map_le₆ (M := S.M j) u⁻¹.1 ((S.e z).map u.1)
  rw [Sub.map_map, u.inv_mul, Sub.map_one] at this
  rw [S.val_e, S.val_e, S.e_mp, this.antisymm (length_map_le₆ _ _)]
variable (S) in
def mvV {j} (γ : G j × (Matrix (ι.ι j) (ι.ι j) (R j))ˣ) : LengthPreservingMonotoneMap (S.T ι j) (S.T ι j) :=
  LengthPreservingMonotoneMap.comp ⟨S.mp γ.2.1, val_unit _, RkLat.eq_top_of_val (val_unit _ _).ge⟩ (S.rnV ι j γ.1)
theorem move_unit_eq_map_rename {j} (γ : G j × (Matrix (ι.ι j) (ι.ι j) (R j))ˣ) (z) : S.e ((mvV S γ).f z) = (rnR (S.a j) γ.1 (S.e z)).map γ.2.1 :=
  (S.e_mp _ _).trans (by rw [S.e_rn])
theorem near_ind {p : ∀ j, Fil (S.T ι j)} {s} (nr : ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), dist (p j) (.ind (s j)) ≤ ε) {c : ℝ} (h : 0 < c) (h' : c < 1) :
    (S.U ι).cls (fun j => (p j).step c) = (S.U ι).cls s := by
  have i := (S.U ι).lim_ind s
  have u : Fil.UniformlySquareIntegrable b.U p := .of_near fun ε e => ⟨_, i.1, nr ε e⟩
  have e : (S.U ι).lim p = .ind ((S.U ι).cls s) := (eq_of_forall_dist_le fun ε e => le_of_tendsto ((S.U ι).tendsto_dist u i.1) (nr ε e)).trans i.2
  refine le_antisymm ?_ ?_
  · have := (S.U ι).lim_step u c
    rw [e, Fil.ind_step, if_neg h.not_ge, if_pos h'.le] at this
    exact this ▸ le_iInf₂ fun a l => lim_anti _ p (le_of_lt l)
  · have := (S.U ι).lim_step u 1
    rw [e, Fil.ind_step, if_neg (by norm_num), if_pos le_rfl] at this
    exact this ▸ iInf₂_le c h'
theorem into_self_of_fixed_by_units {σ : Type} [Fintype σ] {n n' : ℕ → ℕ} {x : S.X ι} (u : ∀ j, Multiplicative (σ → ℤ) →* G j × (Matrix (ι.ι j) (ι.ι j) (R j))ˣ)
    (l : Lil b (n' ·) (n · + 1)) (h : ∀ a : ℕ → σ → ℤ, (∀ j s, |a j s| ≤ n j) →
      S.op (fun j => (u j (.ofAdd (a j))).2.1) (S.ren (fun j => (u j (.ofAdd (a j))).1) x) = x) :
    S.Into (fun j => {p | ∃ a : σ → ℤ, (∀ s, |a s| ≤ n' j) ∧ p = ((u j (.ofAdd a)).1, (u j (.ofAdd a)).2.1)}) x x := into_iff.2 fun c => by
  obtain ⟨s, e⟩ := (S.U ι).surj (x.step c)
  let V := fun j (a : Fin (card σ) → ℤ) => mvV S (u j (.ofAdd (a ∘ equivFin σ)))
  choose p hd hp using fun j => folner_ord (V j) (fun a y z => (congrArg (S.mp _) (S.rn_inf _ y z)).trans
      (inf_of_sup (e := ⟨S.mp _, val_unit _, RkLat.eq_top_of_val (val_unit _ _).ge⟩) (S.mp_sup _) _ _))
    (fun a a' z => S.ext' (by
      rw [move_unit_eq_map_rename, move_unit_eq_map_rename, move_unit_eq_map_rename, show Multiplicative.ofAdd ((a + a') ∘ equivFin σ) = .ofAdd (a ∘ equivFin σ) * .ofAdd (a' ∘ equivFin σ) from rfl, map_mul]
      simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, Hom.app_map, Sub.map_map, (S.a j).mul]))
    (fun z => S.ext' (by
      rw [move_unit_eq_map_rename, show Multiplicative.ofAdd ((0 : Fin (card σ) → ℤ) ∘ equivFin σ) = 1 from rfl, map_one]
      exact (Sub.map_one _).trans ((S.a j).one _ _))) (A := 1) (p := Fil.ind (s j)) (Fil.ext (funext fun r => by
    rw [Fil.step_clip_eq_ite, NNReal.coe_one]; split_ifs with u v
    exacts [(Fil.ind_step_of_nonpos _ (u.trans (by norm_num))).symm, rfl, (Fil.ind_step_of_one_lt _ (not_le.1 v)).symm])) (n j) (n' j)
  have i := (S.U ι).lim_ind s
  haveI : ∀ j, Nonempty {a : Fin (card σ) → ℤ // ∀ i, |a i| ≤ n j} := fun j => ⟨⟨0, fun _ => by simp⟩⟩
  have nr : ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), dist (p j) (.ind (s j)) ≤ ε := fun ε o =>
    (worst (Q := fun j (g : {a : Fin (card σ) → ℤ // ∀ i, |a i| ≤ n j}) => dist ((V j g).fil (.ind (s j))) (.ind (s j)) < ε) fun g => by
      have a := ultraproductMap_lim (S.U ι) (S.U ι) (fun j => V j (g j)) i.1
      refine ((S.U ι).tendsto_dist a.1 i.1).eventually_lt_const ?_
      rw [← a.2, i.2, show LengthPreservingMonotoneMap.fil _ (Fil.ind ((S.U ι).cls s)) = .ind ((S.U ι).cls s) from Fil.ext (funext fun a => ?_), dist_self]
      · exact o
      rw [LengthPreservingMonotoneMap.fil_step, Fil.ind_step]; split_ifs
      exacts [LengthPreservingMonotoneMap.ht _, (ultraproductMap_class _ _ _ _).trans ((S.op_step (AsymptoticMatrixCondition.left (.refl _) (.of_forall fun j => ⟨_, Units.inv_mul _⟩)) _ (S.step_rename_eq_class _ x e).symm).symm.trans
        ((congrArg (Fil.step · c) (h (fun j => (g j).1 ∘ equivFin σ) fun j _ => (g j).2 _)).trans e.symm)),
        RkLat.eq_bot_of_val ((LengthPreservingMonotoneMap.hv _ _).trans RkLat.val_bot).le]).mono fun j a => hd j ε fun g k => (a ⟨g, k⟩).le
  refine ⟨_, _, ((near_ind nr (c := 2 / 3) (by norm_num) (by norm_num)).trans e).ge, ((near_ind nr (c := 1 / 3) (by norm_num) (by norm_num)).trans e).le,
    ((l.const_mul (2 * card σ : ℝ)).eventually_lt_const (show _ < (1 / 3 : ℝ) by norm_num)).mono fun j f _ ⟨a, k, m⟩ => ?_⟩
  have := hp j (a ∘ (equivFin σ).symm) (fun _ => k _) (2 / 3)
  rw [LengthPreservingMonotoneMap.fil_step, Fil.addConst_step] at this
  have := S.e.monotone (this.trans ((p j).anti (a := 1 / 3) (by
    rw [NNReal.coe_one, show (card σ : ℝ) * (n' j * (2 * 1 / (n j + 1))) = 2 * card σ * (n' j / (n j + 1)) by ring]; linarith)))
  rw [move_unit_eq_map_rename, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at this
  exact m ▸ this
theorem unitValuesStatement_holds : UnitValuesStatement := fun _ _ _ _ _ _ _ _ _ _ _ _ u => into_self_of_fixed_by_units u

end TranscendenceDegreeOne.E
