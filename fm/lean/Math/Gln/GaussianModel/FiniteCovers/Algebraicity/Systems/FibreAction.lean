import Gln.GaussianModel.FiniteCovers.Algebraicity.Systems.GenericPointFibres
import Gln.GaussianModel.FiniteCovers.Algebraicity.NeutralBundle.Reductions
import Gln.GaussianModel.Foundations.Motives.Reductions.ConstantMaps

noncomputable section
namespace FiniteCoverTheory.Systems
open GaussianFoundations GaussianFoundations.Motives Lin.Sub Lin.Map DivisibilityMarkings.Host

theorem rk_graph_inf {K : Lin} [Ranked K] (f : K.Map Unit Unit) (X : K.Sub Unit) : rk (f.graph ⊓ X.comap .fst) = rk X := by
  rw [← rk_map_eq (f := .fst), map_inf_comap, graph_total, top_inf_eq]
  intro z m e
  have := mem_graph.1 m.1
  replace e : (fun i => z (.inl i)) = 0 := by simpa using e
  rw [e, map_zero] at this
  exact funext (Sum.rec (congrFun e) (congrFun this.symm))

variable {L : Lin} [World L] (R : Reduced L) (σ τ : Aut L) (Z : R.L)

def fibreAct : R.L := (R.const.onMap τ.1.1).image Z

theorem fibreAct_one : fibreAct R 1 Z = Z := show (R.const.onMap 1).image Z = Z by rw [PHom.onMap_one, image_one]

theorem fibreAct_mul : fibreAct R (σ * τ) Z = fibreAct R σ (fibreAct R τ Z) :=
  show (R.const.onMap (σ.1.1.comp τ.1.1)).image Z = _ by rw [PHom.onMap_comp _ σ.2.1 τ.2.1, image_comp]; rfl

def fibreIso : R.L ≃o R.L := Equiv.toOrderIso ⟨fibreAct R τ, fibreAct R τ⁻¹, fun _ => by simp [← fibreAct_mul, fibreAct_one],
  fun _ => by simp [← fibreAct_mul, fibreAct_one]⟩ (fun _ _ => image_mono _) fun _ _ => image_mono _

theorem rk_fibreAct : rk (fibreAct R τ Z) = rk Z :=
  (rk_image_le ..).antisymm ((congrArg rk ((fibreIso R τ).symm_apply_apply Z)).ge.trans (rk_image_le ..))

theorem fibreAct_red (X : L.Sub Unit) : fibreAct R τ (R.spec X) = R.spec (τ • X) := by
  have g : (R.const.onMap τ.1.1).graph = R.spec τ.1.1.graph := PHom.graph_onMap _ τ.2.1
  have e : R.spec (τ.1.1.graph ⊓ X.comap .fst) = (R.const.onMap τ.1.1).graph ⊓ (R.spec X).comap .fst :=
    eq_of_le_of_rk_le ((Lax.inf_le ..).trans (inf_le_inf g.ge (Lax.comap_le ..))) (by simp only [R.spec.rk_eq, rk_graph_inf, le_rfl])
  refine eq_of_le_of_rk_le (Local.image_le R.spec.toLax (e.trans_le inf_le_left) ?_ (Local.graph_inf_le _ X)) (by simp [rk_fibreAct])
  rw [e, map_inf_comap, graph_total, top_inf_eq]

def Frame.ofRed (h : ∀ {S} {X Y : R.L}, On S X → On Sᶜ Y → rk (X ⊓ Y) = rk X * rk Y) : Frame L R.lin where
  act τ := .ofRk (fibreAct R τ) (fibreIso R τ).monotone (fibreIso R τ).map_top (rk_fibreAct R τ)
  isEmb τ := ⟨⟨rk_fibreAct R τ⟩, (fibreIso R τ).map_inf⟩
  act_one := fibreAct_one R
  act_mul := fibreAct_mul R
  rk_inf := h
  red := .ofSpec R.spec
  isSpec := Flag.Map.isSpec_ofSpec _
  act_red := fibreAct_red R
  on_red := R.on_spec
  red_inf := R.spec_inf

def Frame.fibre [Sheaves L] [Places L] (v : L.Place) : Frame L (fibreAt v).lin :=
  .ofRed _ fun a b => by simpa using (On.indep a b disjoint_compl_right).rk_inf

end FiniteCoverTheory.Systems
