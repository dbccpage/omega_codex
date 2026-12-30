import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.Basic

open Matrix Filter Topology
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem Fintype NumberField Classical
variable {A : Arith} {G G' J J' : Type} [Fintype G] [Fintype G'] [Fintype J] [Fintype J']

theorem pi_map_le (φ : Matrix (G' × J') (G × J) ℚ) (S : J → A.M.Sub G) (S' : J' → A.M.Sub G')
    (h : ∀ j' j, (S j).map (Matrix.of fun g' g => φ (g', j') (g, j)) ≤ S' j') :
    (PP.Sub.pi S).map φ ≤ PP.Sub.pi S' := by
  rintro _ ⟨x, hx, rfl⟩
  refine PP.Sub.mem_pi.2 fun j' => ?_
  have e : (fun g' => act A.M.W φ x (g', j')) =
      ∑ j, act A.M.W (Matrix.of fun g' g => φ (g', j') (g, j)) fun g => x (g, j) := by
    funext g'
    simp only [act_apply, Finset.sum_apply, Matrix.of_apply]
    rw [Fintype.sum_prod_type_right]
  rw [e]
  exact Submodule.sum_mem _ fun j _ => h j' j ⟨_, PP.Sub.mem_pi.1 hx j, rfl⟩
theorem map_sum_le (c : J → ℚ) (u : J → Matrix G' G ℚ) (S : A.M.Sub G) (S' : A.M.Sub G')
    (h : ∀ n, S.map (u n) ≤ S') : S.map (∑ n, c n • u n) ≤ S' := by
  rintro _ ⟨x, hx, rfl⟩
  have e : act A.M.W (∑ n, c n • u n) x = ∑ n, c n • act A.M.W (u n) x := by
    funext g'
    simp only [act_apply, Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, Pi.smul_apply, Finset.sum_smul,
      Finset.smul_sum, smul_assoc]
    exact Finset.sum_comm
  rw [e]
  exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (h n ⟨x, hx, rfl⟩)
theorem map_diag_le (c : ℚ) (S : A.M.Sub G) : S.map (Matrix.of fun g' g => if g' = g then c else 0) ≤ S := by
  have e : (Matrix.of fun g' g : G => if g' = g then c else 0) = c • (1 : Matrix G G ℚ) := by
    ext; simp [Matrix.one_apply]
  rw [e]
  exact (PP.Sub.map_smul_le _ _ _).trans (PP.Sub.map_one S).le

variable {L : Type} [Field L] [NumberField L]

theorem field_ext_stable (_F : FormLaws) (_K : ChartLaws L) :
    ∀ G [Fintype G] (S : A.M.Sub G), Stable (ext L S) := by
  intro G _ S α
  refine pi_map_le _ _ _ fun b' b => ?_
  refine le_trans (le_of_eq ?_) (map_diag_le ((integralBasis L).repr (α * integralBasis L b) b') S)
  congr 1
  ext g' g
  by_cases h : g' = g <;> simp [ratM, h]

theorem field_ext_map (_F : FormLaws) (_K : ChartLaws L) :
    ∀ {G G'} [Fintype G] [Fintype G'] (u : Matrix G' G ℚ) (S : A.M.Sub G),
    (ext L S).map (ratM (u.map fun q => (q : L))) = ext L (S.map u : A.M.Sub G') := by
  intro G G' _ _ u S
  have e : ∀ x b, (fun g' => act A.M.W (ratM (u.map fun q => (q : L))) x (g', b)) =
      act A.M.W u fun g => x (g, b) := by
    intro x b
    funext g'
    simp only [act_apply, Fintype.sum_prod_type, ratM, Matrix.map_apply, ← Rat.smul_def, map_smul,
      Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    simp
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact PP.Sub.mem_pi.2 fun b => ⟨_, PP.Sub.mem_pi.1 hx b, (e x b).symm⟩
  · choose x hx hx' using fun b => PP.Sub.mem_map.1 (PP.Sub.mem_pi.1 hy b)
    refine ⟨fun p => x p.2 p.1, PP.Sub.mem_pi.2 hx, funext fun p => ?_⟩
    exact (congrFun (e _ p.2) p.1).trans (congrFun (hx' p.2) p.1)

theorem field_stable_map (_F : FormLaws) (K : ChartLaws L) :
    ∀ {G G'} [Fintype G] [Fintype G'] (θ : Matrix G' G L) (S : A.M.Sub (G × B L)) (S' : A.M.Sub (G' × B L)),
    (Stable S → Stable (A := A) (S.map (ratM θ))) ∧ (Stable S' → Stable (A := A) (S'.comap (ratM θ))) := by
  intro G G' _ _ θ S S'
  have e : ∀ α : L, ratM (diagonal fun _ : G' => α) * ratM θ = ratM θ * ratM (diagonal fun _ : G => α) := by
    intro α
    rw [← K.rat_mul, ← K.rat_mul]
    congr 1
    ext; simp [mul_comm]
  refine ⟨fun h α => ?_, fun h α => ?_⟩
  · rw [PP.Sub.map_map, e, ← PP.Sub.map_map]
    exact PP.Sub.map_mono _ (h α)
  · rw [← PP.Sub.map_le_iff, PP.Sub.map_map, ← e, ← PP.Sub.map_map]
    exact (PP.Sub.map_mono _ (PP.Sub.map_comap_le _ _)).trans (h α)

omit [Fintype G] in
theorem rat_diag (α : L) : ratM (diagonal fun _ : G => α) =
    ∑ b, (integralBasis L).repr α b • ratM (diagonal fun _ : G => integralBasis L b) := by
  ext p q
  simp only [ratM, Matrix.sum_apply, Matrix.smul_apply]
  by_cases h : p.1 = q.1
  · simp only [h, diagonal_apply_eq]
    conv_lhs => rw [← (integralBasis L).sum_repr α]
    simp [Finset.sum_mul]
  · simp [h]

def hull (S : A.M.Sub (G × B L)) : A.M.Sub (G × B L) :=
  Finset.univ.sup fun b => S.map (ratM (diagonal fun _ : G => integralBasis L b))
theorem map_le_hull (S : A.M.Sub (G × B L)) (α : L) : S.map (ratM (diagonal fun _ : G => α)) ≤ hull S := by
  rw [rat_diag]
  exact map_sum_le _ _ _ _ fun b => Finset.le_sup
    (f := fun b => S.map (ratM (diagonal fun _ : G => integralBasis L b))) (Finset.mem_univ b)
theorem stable_hull (K : ChartLaws L) (S : A.M.Sub (G × B L)) : Stable (hull S) := fun α => by
  rw [PP.Sub.map_le_iff]
  refine Finset.sup_le fun b _ => ?_
  rw [← PP.Sub.map_le_iff, PP.Sub.map_map, ← K.rat_mul, diagonal_mul_diagonal]
  exact map_le_hull S _
theorem hull_eq (K : ChartLaws L) {S : A.M.Sub (G × B L)} (h : Stable S) : hull S = S := by
  refine le_antisymm (Finset.sup_le fun b _ => h _) ?_
  have := map_le_hull S 1
  rw [diagonal_one, K.rat_one] at this
  simpa using this
theorem valDist_finset_sup_le {T : Type} [RkLat T] {J : Type} (s : Finset J) (a b : J → T) (ε : ℝ)
    (h : ∀ j, ValLat.d1 (a j) (b j) ≤ ε) : ValLat.d1 (s.sup a) (s.sup b) ≤ s.card * ε := by
  induction s using Finset.induction_on with
  | empty => simp [ValLat.d1_self]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.card_insert_of_notMem hj]
    have h1 := ValLat.d1_triangle (a j ⊔ s.sup a) (b j ⊔ s.sup a) (b j ⊔ s.sup b)
    have h2 := ValLat.d1_sup_le (a j) (b j) (s.sup a)
    have h3 := ValLat.d1_sup_le (s.sup a) (s.sup b) (b j)
    rw [sup_comm (s.sup a), sup_comm (s.sup b)] at h3
    push_cast
    linarith [h j]

theorem field_lat (_F : FormLaws) (K : ChartLaws L) : ∀ G [Fintype G] (c : ℝ), 0 < c →
    ∃ (T : Type) (_ : RkLat T) (e : BoundedLatticeHom T (A.M.Sub (G × B L))),
    (∀ x, val x = c * lg (e x)) ∧ Set.range e = {S | Stable S} ∧ ValLat.cl {x | A.Word (e x)} = Set.univ := by
  intro G _ c hc
  let T := {S : A.M.Sub (G × B L) // Stable S}
  letI i : Lattice T := Subtype.lattice
    (fun _ _ h h' α => by rw [PP.Sub.map_sup]; exact sup_le_sup (h α) (h' α))
    (fun _ _ h h' α => (PP.Sub.map_inf_le _ _ _).trans (inf_le_inf (h α) (h' α)))
  letI j : BoundedOrder T :=
    { top := ⟨⊤, fun _ => le_top⟩, le_top := fun a => (le_top : a.1 ≤ ⊤)
      bot := ⟨⊥, fun _ => (PP.Sub.map_bot _).le⟩, bot_le := fun a => (bot_le : ⊥ ≤ a.1) }
  letI v : ValLat T :=
    { val := fun a => c * lg a.1
      modular := fun a b => by
        have := length_modular₂ a.1 b.1
        change c * lg (a.1 ⊔ b.1) + c * lg (a.1 ⊓ b.1) = _
        rw [← mul_add, this, mul_add]
      strict := fun a b h => mul_lt_mul_of_pos_left (length_strictMono h) hc
      up := fun a h _ => ⟨⟨⨆ n, (a n).1, fun α => PP.Sub.map_le_iff.2 (iSup_le fun n => PP.Sub.map_le_iff.1
          (((a n).2 α).trans (le_iSup (fun n => (a n).1) n)))⟩, le_iSup fun n => (a n).1,
        (RkLat.tendsto_val_iSup (a := fun n => (a n).1) h).const_mul c⟩
      down := fun a h _ => ⟨⟨⨅ n, (a n).1, fun α => le_iInf fun n =>
          (PP.Sub.map_mono _ (iInf_le (fun n => (a n).1) n)).trans ((a n).2 α)⟩, iInf_le fun n => (a n).1,
        (RkLat.tendsto_val_iInf (a := fun n => (a n).1) h).const_mul c⟩ }
  refine ⟨T, RkLat.ofValLat T (by change c * lg ⊥ = 0; rw [length_bot₂, mul_zero]),
    ⟨⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, rfl⟩, fun _ => rfl, Subtype.range_val, ?_⟩
  refine Set.eq_univ_of_forall fun a ε hε => ?_
  have hn : (0 : ℝ) ≤ card (B L) := Nat.cast_nonneg _
  obtain ⟨S, hS, hd⟩ := A.dense _ a.1 (ε / (c * (card (B L) + 1))) (by positivity)
  refine ⟨⟨hull S, stable_hull K S⟩, PP.Word.finsetSup _ fun b _ => Arith.word_map _ hS, ?_⟩
  have h1 : ValLat.d1 (hull a.1) (hull S) ≤ card (B L) * ValLat.d1 a.1 S :=
    valDist_finset_sup_le (T := A.M.Sub (G × B L)) _ _ _ _ fun b => d1_map _ _ _
  rw [hull_eq K a.2] at h1
  rw [lt_div_iff₀ (by positivity)] at hd
  have h0 := ValLat.d1_nonneg a.1 S
  change c * lg (a.1 ⊔ hull S) - c * lg (a.1 ⊓ hull S) < ε
  change lg (a.1 ⊔ hull S) - lg (a.1 ⊓ hull S) ≤ _ at h1
  nlinarith [mul_le_mul_of_nonneg_left h1 hc.le, mul_nonneg hc.le h0]

end HeightLimitLattices
