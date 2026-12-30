import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Seesaw.LayerDegreeBound
import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Seesaw.ShearGates
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Seesaw
open Shtuka₂ FiniteCoverTheory.Flags Filter Av Fibre

variable {I : Index} {G : Type} [Group G] [Finite G] {W : Ground G} {R A : FinAb I} (B : Marks W R) (C : Marks W A)
  (f : ∀ i, ℕ → R i →+ A i) {ξ : I → ℝ}

theorem tiny_sq_le {x y : I → ℝ} (c : ℝ) (h : I.Tiny fun i => y i ^ 2 / I.U i) (pos : ∀ i, 0 ≤ x i)
    (le : ∀ᶠ i in I.𝒰, x i ≤ c * y i) : I.Tiny fun i => x i ^ 2 / I.U i :=
  ((I.tame_const (c ^ 2)).mul_tiny h).of_le <| le.mono fun i le => by
    have := I.U_pos i; have := pos i
    rw [abs_of_nonneg (by positivity), ← mul_div_assoc, ← mul_pow]; gcongr

@[simps] def extend : Marks W (R.prod A) where
  flag i v := W.move (gate (f i v.1)) (W.oplus (B.flag i v) (C.flag i v))
  weight := B.weight + C.weight
  isMarking i := isMarking_move ((B.prod C).isMarking i) fun q => gate (f i q)
  neutral := (B.prod C).neutral.mono fun _ h v => W.neutral_move _ (h v)
  state v := by
    obtain ⟨Y, y, le, is, e⟩ := (B.prod C).state v
    have is := is.move (Ω' := R.prod A) fun i => gate (f i (v i).1)
    rw [← State.flag_shear] at is
    exact ⟨_, _, by simpa using State.map_le_smul_one (b := 1) (by simpa using le) _, is,
      e.mono fun i e => (congrArg _ e).trans (W.move_dil ..)⟩

@[simp] theorem twist_flag (d : Weights W I) (i v) : (d.twist R).flag i v = W.whole _ (-d.val i v) :=
  (W.dil_whole _ (d.nonneg i v)).trans (by simp)

theorem loc_congr {C C' : Marks W A} (h : ∀ᶠ i in I.𝒰, ∀ v, C.flag i v = C'.flag i v) (Y) : C.loc ξ Y = C'.loc ξ Y :=
  (C.is_loc ξ Y.flag.is_out).unique (C'.is_loc ξ Y.flag.is_out) (h.mono fun _ h => by simp only [h])

theorem tiny_nonneg : I.Tiny fun i => (mass fun v => W.sheared (fun x => x) 0 (C.flag i v)) ^ 2 / I.U i :=
  by simpa [Heights.Maps] using! C.maps_zero

theorem maps_fst : (extend B C f).Maps B (.fst R A) := by
  have e (i v) : W.sheared (FinAb.Hom.fst R A i) ((extend B C f).flag i v) (B.flag i v) =
      W.sheared (FinAb.Hom.id R i) (B.flag i v) (B.flag i v) :=
    (W.sheared_move ..).trans (W.sheared_fst (fun x => x) _ _ W.exact _)
  simpa only [Marks.Maps, Heights.Maps, e] using B.maps_self

theorem maps_extend {B B' : Marks W R} (h : B.Maps B' (.id R)) : (extend B C f).Maps (extend B' C f) (.id _) := by
  have s := (B.isMarking · |>.toSupp.map₂ (B'.isMarking _).toSupp (fun _ => W.sheared fun x => x) fun _ => sheared_zero_zero _ _)
  have s' := (C.isMarking · |>.toSupp.map (fun _ y => W.sheared (fun x => x) y y) fun _ => sheared_zero_zero _ _)
  refine Heights.tiny_root.2 (((Heights.tiny_root.1 h).add (Heights.tiny_root.1 C.maps_self)).of_le <| .of_forall fun i =>
    Heights.abs_root_le ((abs_mass_le ((s i).map₂ (s' i) fun _ => (· + ·)) fun v => ?_).trans (mass_add (s i) (s' i)).le) i)
  rw [abs_of_nonneg (W.sheared_nonneg ..)]
  refine ((W.sheared_move ..).trans (W.sheared_move_right (fun x => x) _ _ (addGate (f i v.1)))).trans_le ?_
  have := W.sheared_add_le (fun x : R i × A i => (x.1, (0 : A i))) (fun x => (0, x.2)) (W.oplus (B.flag i v) (C.flag i v))
    (W.oplus (B'.flag i v) (C.flag i v))
  rw [W.sheared_inl _ _ _ W.exact, W.sheared_inr _ _ _ W.exact, W.sheared_fst (fun x => x) _ _ W.exact,
    W.sheared_snd (fun x => x) _ _ W.exact] at this
  simpa using this

theorem loc_extend_bot (Y : (W.generic I).State A) : (extend B C f).loc 0 (.prod ⊥ Y) = C.loc 0 Y := by
  have is := Flag.RepresentsFlag.oplus (Flag.is_zero (Ω := R)) Y.flag.is_out
  have z : B.loc 0 ⊥ = 0 := (is_loc B (Y := ⊥) Flag.is_zero).unique I.is_zero (by simp)
  have t := Heights.tiny_mul ((Flag.is_zero.mor_iff Y.flag.is_out).1 Y.nonneg) (extend B C f).isTame.size
  rw [← zero_add (C.loc 0 Y), ← z, ← Marks.loc_prod]
  refine (is_loc _ is).unique ((is_loc (B.prod C) is).of_near ((I.tame_const 2).mul_tiny t) (.of_forall fun i => ?_))
    (.of_forall fun _ => rfl)
  rw [← sub_div, abs_div, abs_of_pos (I.U_pos i), ← mul_div_assoc, ← mul_assoc, ← mass_const_mul, loc, loc,
    ← mass_sub (((extend B C f).isMarking i).supp_J _) (((B.prod C).isMarking i).supp_J _)]
  refine div_le_div_of_nonneg_right (abs_mass_le (((extend B C f).isMarking i).toSupp.map fun _ y => _ * ‖(y : GaussianFoundations.Flag _)‖) fun v => ?_)
    (I.U_pos i).le
  rw [← W.J_move v (gate (f i v.1)) _ ((B.prod C).flag i v), abs_sub_comm]
  refine (abs_J_sub_left _ _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (GaussianFoundations.Flag.norm_nonneg _))
  simpa [System.sheared] using sheared_whole_le W.exact (f i v.1) 0 (Y.flag.out i)

theorem ht_snd {Y : (W.generic I).State R} {Z : (W.generic I).State A} {H} (h : (Y.prod Z).StateTrueHeightLE ξ H) : Z.StateTrueHeightLE ξ H := by
  simpa using h.map (.snd R A)

theorem above_extend_le {u : I.K} (pos : 0 < u) : (((extend B C f).av 0).above u).dim ≤ (((B.prod C).av 0).above u).dim := by
  obtain ⟨N, hN, -⟩ := (extend B C f).exists_piece_is 0 (Index.K.is_out _) le_rfl u.is_out pos
  obtain ⟨H₁, H₂, h₁, h₂, le⟩ := (maps_fst B C f).split hN.ht State.ht_bot
  have z : B.loc 0 ⊥ = 0 := (is_loc B (Y := ⊥) Flag.is_zero).unique I.is_zero (by simp)
  obtain ⟨Z, hZ, e⟩ : ∃ Z : (W.generic I).State A, Z.IsSelfPairedStateNoise ∧ N.pull (.fst R A) ⊥ = .prod ⊥ Z :=
    ⟨_, (hN.isSelfPairedNoise.pull (.fst R A) State.isSelfPairedNoise_bot).map (.snd R A), by
      rw [← State.map_inr, State.map_map]
      exact State.map_id.symm.trans (State.map_congr fun x h => by ext <;> simp_all)⟩
  have d := N.dim_map_add_ker (.fst R A)
  simp only [e, sup_bot_eq, State.dim_prod, State.dim_bot, zero_add] at h₁ h₂ le d
  have := (B.prod C).deg_le_above (h₂.prod (ht_snd h₁)) ((hN.isSelfPairedNoise.map _).prod hZ).le_one pos.le
  rw [loc_extend_bot] at le
  rw [Marks.loc_prod, State.dim_prod, d] at this
  linarith

theorem ht_raised {N V : (W.generic I).State A} {a D e : I.K} (hN : N.IsSelfPairedStateNoise) (le : N ≤ V) (hV : (C.av 0).IsLayer a V)
    (zero : V.StateTrueHeightLE 0 0) (ha : a ∈ Set.Icc 1 D) (he : 0 ≤ e)
    (exact : C.loc 0 V + D * R.size ≤ (extend B C f).loc 0 (.prod 1 V))
    (h : ∀ u ∈ Set.Icc a D, ∃ P H, (C.av 0).IsLayer u P ∧ (P ⊔ N).StateTrueHeightLE 0 H ∧
      (C.av 0).pair (P ⊔ N) + D * R.size ≤ (extend B C f).loc 0 (.prod 1 (P ⊔ N)) - H + e) :
    let Z := C.av 0 ⊔ D • N
    Z.StateTrueHeightLE 0 ((extend B C f).loc 0 (.prod (D • 1) Z) - D * (D * R.size) - Z.pair (C.av 0) + (D - (a - 1)) * e) := by
  have hD := hV.pos.le.trans ha.2
  refine (ht_snd (ht_of_layers (extend B C f) (Y := .prod (D • 1) (C.av 0 ⊔ D • N)) (e := e) (.prod (D • 1) (C.av 0))
    (sub_nonneg.2 ha.1) (show a - 1 ≤ D by linarith [ha.2]) fun u pos => ?_)).mono
    (by simp [State.smul_pair hD, State.dim_smul hD, sub_sub])
  obtain ⟨P, hP, -⟩ := C.exists_piece_is 0 (Index.K.is_out _) le_rfl u.is_out pos
  have tight := ((State.isLayer_iff pos).1 hP.isLayer).2
  have low := (State.ht_bot (A := R)).prod hP.ht
  rcases lt_or_ge D u with lt | hu
  · have := State.Seesaw.isLayer_sup hP.isLayer (State.Seesaw.isLayer_bot hN.le_one pos lt.le)
    rw [sup_bot_eq] at this
    exact ⟨_, (State.Seesaw.isLayer_bot le_rfl pos lt.le).prod this, low.mono (by
      simp [loc_extend_bot, lt.not_ge, P.pair_comm, tight, sub_sub])⟩
  have layer {P} (l : (C.av 0).IsLayer u P) :=
    ((State.isSelfPairedNoise_one (A := R)).isLayer pos hu).prod (State.Seesaw.isLayer_sup l (hN.isLayer pos hu))
  rcases le_or_gt a u with lt | hu'
  · obtain ⟨P, H, l, ht, k⟩ := h u ⟨lt, hu⟩
    refine ⟨_, layer l, (State.ht_one.prod ht).mono ?_⟩
    simp only [State.pair_prod, State.one_pair, State.dim_smul hD, State.dim_one, Set.mem_Ioc, hu, and_self, ite_true,
      show a - 1 < u by linarith, (P ⊔ N).pair_comm]
    linarith
  have sub : V ≤ P := by simpa using hP.isLayer.map_le (f := .id A) hV.isSelfPairedNoise (by simpa using hV.smul_le) hu'
  obtain ⟨H₁, H₂, h₁, h₂, k⟩ := Marks.Maps.split (extend B C f).maps_self low (State.ht_one.prod zero)
  have e₁ : (State.prod ⊥ P).pull (.id (R.prod A)) (.prod 1 V) = .prod ⊥ V := State.ext_mem fun x => by
    simp only [State.mem_pull, State.mem_prod, FinAb.Hom.id_app, State.mem_bot]
    exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, sub h.2⟩, h.1 ▸ zero_mem _, h.2⟩⟩
  have e₂ : (State.prod ⊥ P).map (.id (R.prod A)) ⊔ .prod 1 V = .prod 1 P := by
    rw [State.map_id]
    refine le_antisymm (sup_le (State.prod_mono bot_le le_rfl) (State.prod_mono le_rfl sub)) (State.le_iff.2 fun x h => ?_)
    obtain ⟨x, y, rfl⟩ := FinElements.exists_pair x
    simp only [State.mem_prod, FinElements.fst_pair, FinElements.snd_pair] at h
    exact State.mem_sup.2 ⟨FinElements.pair 0 y, by simp [State.mem_prod, h], FinElements.pair x 0, by simp [State.mem_prod, h]⟩
  simp only [e₁, e₂, loc_extend_bot] at h₂ k
  refine ⟨_, sup_of_le_left (le.trans sub) ▸ layer hP.isLayer, h₂.mono ?_⟩
  simp only [State.pair_prod, State.one_pair, State.dim_smul hD, State.dim_one, P.pair_comm]
  split_ifs <;> linarith [h₁.nonneg]

end FiniteCoverTheory.DivisibilityMarkings.Seesaw
