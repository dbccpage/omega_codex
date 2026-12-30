import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Continuity

open Filter Topology Set ValuedModule MetricLattice

structure PlaceModule (O : Type) [CommRing O] extends ValuedModule O where
  [completeSpace : ∀ ι [Fintype ι], CompleteSpace (toValuedModule.Sub ι)]
  base : toValuedModule.Sub Unit
  uniformizer : toValuedModule.Action (Multiplicative ℝ)
  uniformizer_le : ∀ s, 0 ≤ s → ∀ {ι} [Fintype ι] (S : toValuedModule.Sub ι),
    (uniformizer (.ofAdd s)).app S ≤ S
  val_base_pow : ∀ s ι [Fintype ι],
    val ((uniformizer (.ofAdd s)).app (base.pow ι)) = -(s * Fintype.card ι)

attribute [instance] PlaceModule.completeSpace

namespace PlaceModule

variable {O : Type} [CommRing O] (P : PlaceModule O) {ι κ : Type} [Fintype ι] [Fintype κ]

def twistHom (s : ℝ) : P.toValuedModule.Hom P.toValuedModule := P.uniformizer (.ofAdd s)

variable {P} in
def twist (s : ℝ) (S : P.Sub ι) : P.Sub ι := (P.twistHom s).app S

noncomputable def ball (φ : ℝ) (ι : Type) [Fintype ι] : P.Sub ι := twist φ (P.base.pow ι)

variable {P} {φ : ℝ}

@[simp] theorem twist_zero (S : P.Sub ι) : twist 0 S = S := by simp [twist, twistHom]

theorem twist_add (s t : ℝ) (S : P.Sub ι) : twist (s + t) S = twist s (twist t S) := by
  simp [twist, twistHom, ofAdd_add]

theorem val_ball (φ : ℝ) : val (P.ball φ ι) = -(φ * Fintype.card ι) := P.val_base_pow φ ι

theorem val_twist (s : ℝ) (S : P.Sub ι) : val (twist s S) = val S - s * Fintype.card ι := by
  have shift : val (twist s S) - val (P.ball s ι) = val S - val (P.ball 0 ι) := by
    simpa [ball] using! (P.twistHom s).val_sub S _
  simpa [val_ball, eq_sub_iff_add_eq] using shift

theorem twist_sup (s : ℝ) (S T : P.Sub ι) : twist s (S ⊔ T) = twist s S ⊔ twist s T :=
  (P.twistHom s).app_sup S T

theorem twist_inf (s : ℝ) (S T : P.Sub ι) : twist s (S ⊓ T) = twist s S ⊓ twist s T :=
  (P.twistHom s).app_inf S T

theorem twist_antitone (S : P.Sub ι) : Antitone fun s => twist s S := fun s t hst =>
  calc twist t S = twist (t - s) (twist s S) := by rw [← twist_add, sub_add_cancel]
    _ ≤ twist s S := P.uniformizer_le _ (sub_nonneg.mpr hst) _

theorem twist_infComap (s : ℝ) (S : P.Sub ι) (g : Matrix κ ι O) (T : P.Sub κ) :
    twist s (S.infComap g T : P.Sub ι) = (twist s S).infComap g (twist s T) :=
  (P.twistHom s).app_infComap S g T

theorem continuous_twist_left (S : P.Sub ι) : Continuous fun s => twist s S := by
  rw [continuous_iff_continuous_dist]
  simp only [MetricLattice.dist_eq, ← (twist_antitone S).map_inf,
    ← (twist_antitone S).map_sup, val_twist]
  fun_prop

theorem twist_ball (s φ : ℝ) : twist s (P.ball φ ι) = P.ball (s + φ) ι := (twist_add _ _ _).symm

theorem ball_antitone : Antitone fun φ => P.ball φ ι := twist_antitone _

theorem ball_eq_box (φ : ℝ) : P.ball φ ι = Sub.box fun _ => P.ball φ Unit := by
  rw [ball, ball, Sub.pow_unit]
  exact (P.twistHom φ).app_pow P.base

theorem mem_ball_hom_ball (g : Matrix κ ι O) (φ : ℝ) : g ∈ (P.ball φ ι).hom (P.ball φ κ) := by
  rw [ball_eq_box (ι := ι), ball_eq_box (ι := κ)]
  exact Sub.mem_pow_hom_pow g _

theorem sup_ball_mapSup (S : P.Sub ι) (g : Matrix κ ι O) {T : P.Sub κ} (le : P.ball φ κ ≤ T) :
    (S ⊔ P.ball φ ι).mapSup g T = S.mapSup g T := by
  classical simpa using Sub.mapSup_mapSup (Sub.hom_mono le_rfl le (mem_ball_hom_ball g φ)) 1 S

theorem ball_inf_infComap (X : P.Sub ι) (g : Matrix κ ι O) (Y : P.Sub κ) (φ : ℝ) :
    (P.ball φ ι ⊓ X).infComap g (P.ball φ κ ⊓ Y) = P.ball φ ι ⊓ X.infComap g Y := by
  simp +contextual [Sub.ext_iff, iff_def, Sub.mem_hom.1 (mem_ball_hom_ball g φ)]

theorem ball_le_infComap (t : Matrix κ ι O) {X Y} (hX : P.ball φ ι ≤ X) (hY : P.ball φ κ ≤ Y) :
    P.ball φ ι ≤ X.infComap t Y :=
  Sub.le_infComap_iff.2 ⟨hX, Sub.hom_mono le_rfl hY (mem_ball_hom_ball t φ)⟩

theorem val_ball_inf_twist (X : P.Sub ι) (s : ℝ) :
    val (P.ball 0 ι ⊓ twist (-s) X) = val X - val (X ⊔ P.ball s ι) := by
  have join : P.ball 0 ι ⊔ twist (-s) X = twist (-s) (X ⊔ P.ball s ι) := by
    rw [twist_sup, twist_ball, neg_add_cancel, sup_comm]
  have modular := val_sup_add_val_inf (P.ball 0 ι) (twist (-s) X)
  rw [join, val_twist, val_twist, val_ball] at modular
  linarith

section Layer

variable (s n : ℕ) (X : P.Sub ι)

noncomputable def layer : P.Sub ι := P.ball 0 ι ⊓ twist (-s) X ⊔ P.ball n ι

theorem layer_eq : layer s n X = P.ball 0 ι ⊓ twist (-s) (X ⊔ P.ball (s + n : ℕ) ι) := by
  simp [layer, twist_sup, twist_ball, inf_sup_assoc_of_le _ (ball_antitone n.cast_nonneg)]

theorem layer_mem_Icc : layer s n X ∈ Icc (P.ball n ι) (P.ball 0 ι) :=
  ⟨le_sup_right, (layer_eq ..).trans_le inf_le_left⟩

theorem isLax_layer : IsLax (.id O) (.id O) (layer (P := P) s n) := .of_le_infComap fun X t Y => by
  rw [layer, twist_infComap, ← ball_inf_infComap]
  exact sup_le (Sub.infComap_mono le_sup_left le_sup_left)
    (ball_le_infComap _ le_sup_right le_sup_right)

@[fun_prop] theorem continuous_layer : Continuous (layer s n : P.Sub ι → _) :=
  (continuous_const.inf (P.twistHom _).continuous_app).sup continuous_const

theorem val_layer : val (layer s n X) = val (X ⊔ P.ball (s + n : ℕ) ι) - val (X ⊔ P.ball s ι) := by
  rw [layer_eq, val_ball_inf_twist, sup_assoc, sup_of_le_right (ball_antitone (by simp))]

variable {s n} in
theorem layer_layer {m} (le : s + n ≤ m) (k : ℕ) : layer s n (layer k m X) = layer (k + s) n X :=
  calc _ = P.ball 0 ι ⊓ twist (-s) (layer k (s + n) X) := by
        rw [layer_eq, layer, sup_assoc, sup_of_le_right (ball_antitone (mod_cast le)), layer]
    _ = P.ball 0 ι ⊓ P.ball (-s) ι ⊓ twist (-(k + s : ℕ)) (X ⊔ P.ball (k + s + n : ℕ) ι) := by
        simp [layer_eq, twist_inf, twist_ball, ← twist_add, inf_assoc, add_assoc]
    _ = _ := by rw [inf_of_le_left (ball_antitone (by simp)), layer_eq]

end Layer

structure Action (G : Type) [Monoid G] (P : PlaceModule O) where
  hom : P.toValuedModule.Action G
  app_base : ∀ g, (hom g).app P.base = P.base
  app_twist : ∀ {ι} [Fintype ι] g s (S : P.Sub ι),
    (hom g).app (twist s S) = twist s ((hom g).app S)

variable {G : Type} [Monoid G] (a : P.Action G) (g : G)

theorem Action.app_ball (φ : ℝ) : (a.hom g).app (P.ball φ ι) = P.ball φ ι := by
  rw [ball, a.app_twist, Reduction.app_pow, a.app_base]

theorem Action.app_layer (s n : ℕ) (S : P.Sub ι) :
    (a.hom g).app (layer s n S) = layer s n ((a.hom g).app S) := by
  simp only [layer, Hom.app_sup, Hom.app_inf, a.app_ball, a.app_twist]

theorem Action.val_app (S : P.Sub ι) : val ((a.hom g).app S) = val S := by
  simpa [a.app_ball] using (a.hom g).val_sub S (P.ball 0 ι)

end PlaceModule
