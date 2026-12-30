import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.SmallIndexReductions.GradedParts
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.TwistedProducts

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx Tri)
open PP
theorem gr_least {R G ι ν : Type} [CommRing R] [Group G] [Fintype ι] [Fintype ν] {M : FiniteLengthSystem.{0} R} {α : FiniteLengthSystem.Act G M} [Nonempty ι] {d : ν → ℕ}
    (i : Function.Injective d) {q : ν} (h : d q = 0) (S : M.Sub (ι × ν)) :
    (gradedTranslateSubmodule α (fun a => d a.2) (fun _ => 1) S).comap (inB R ι q) = S.map (sel R fun a => (a, q)) := by
  refine le_antisymm (fun y hy => ?_) fun y hy => ?_
  · have k : gradedTranslateSubmodule α (fun a : ι × ν => d a.2) (fun _ => 1) S ≤ Sub.comap (sel R fun a => (a, q)) (S.map (sel R fun a => (a, q)) : M.Sub ι) := iSup_le fun a => by
      rw [α.one, ← Sub.map_le_iff]
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Sub.mem_map_selection_iff.1 hv
      obtain ⟨x, hx, z, e⟩ := mem_gradedPiece_iff.1 hw
      refine Sub.mem_map_selection_iff.2 ⟨x, hx, funext fun c => ?_⟩
      show x (c, q) = w (c, q)
      rw [e]; split_ifs with l
      exacts [rfl, z _ (by dsimp only at l ⊢; omega)]
    have := Sub.map_le_iff.2 k (Sub.mem_map_selection_iff.2 ⟨_, hy, rfl⟩)
    convert this using 1
    exact funext fun c => ((act_blockInclusion_apply q y (c, q)).trans (if_pos rfl)).symm
  · obtain ⟨x, hx, rfl⟩ := Sub.mem_map_selection_iff.1 hy
    have k := le_grR (α := α) (d := fun a : ι × ν => d a.2) (ρ := fun _ => 1) (S := S) (Classical.arbitrary ι, q)
    rw [rnR, α.one] at k
    refine k (mem_gradedPiece_iff.2 ⟨x, hx, fun a l => absurd l (by dsimp only; omega), fun a => (act_blockInclusion_apply q _ a).trans ?_⟩)
    by_cases l : a.2 = q
    · rw [if_pos l, if_pos (congrArg d l), ← l]; rfl
    · rw [if_neg l, if_neg fun e => l (i e)]
theorem select_mul_apply {R ι κ ν : Type} [CommRing R] [Fintype ι] (e : κ → ι) (T : Matrix ι ν R) (w a) : (HMul.hMul (γ := Matrix κ ν R) (sel R e : Matrix κ ι R) T) w a = T (e w) a := by
  simp [sel, Matrix.mul_apply]
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι κ μ ν Ω : ExponentialSizeIndexSets b} {C : ℝ}
  {m m' : Mat R κ ι} {x : S.X ι} {y y' : S.X κ}
variable (S) in
def Img (m : Mat R κ ι) (x : S.X ι) (y : S.X κ) : Prop := ∀ c' c, c' < c → ∀ s,
  ((S.U ι).cls s ≤ x.step c → ((S.U κ).cls fun j => S.mp (m j) (s j)) ≤ y.step c') ∧ (x.step c' ≤ (S.U ι).cls s → y.step c ≤ (S.U κ).cls fun j => S.mp (m j) (s j))
theorem mp_mono (l : ∀ᶠ j in (b.U : Filter ℕ), (card (ι.ι j) : ℝ) ≤ C * card (κ.ι j)) {s s'} (h : (S.U ι).cls s ≤ (S.U ι).cls s') :
    ((S.U κ).cls fun j => S.mp (m j) (s j)) ≤ (S.U κ).cls fun j => S.mp (m j) (s' j) := le_rel ((rel_cls l m s s').trans (by rw [ValLat.rel_of_le h, mul_zero]))
theorem Img.of (l : ∀ᶠ j in (b.U : Filter ℕ), (card (ι.ι j) : ℝ) ≤ C * card (κ.ι j)) (h : ∀ c' c, c' < c →
    (∃ s, x.step c ≤ (S.U ι).cls s ∧ ((S.U κ).cls fun j => S.mp (m j) (s j)) ≤ y.step c') ∧
    ∃ s, (S.U ι).cls s ≤ x.step c' ∧ y.step c ≤ (S.U κ).cls fun j => S.mp (m j) (s j)) : Img S m x y := fun c' c k _ =>
  let ⟨⟨_, a, a'⟩, _, e, e'⟩ := h c' c k; ⟨fun f => (mp_mono l (f.trans a)).trans a', fun f => e'.trans (mp_mono l (e.trans f))⟩
theorem Img.of_eq (l : ∀ᶠ j in (b.U : Filter ℕ), (card (ι.ι j) : ℝ) ≤ C * card (κ.ι j))
    (h : ∀ c s, (S.U ι).cls s = x.step c → y.step c = (S.U κ).cls fun j => S.mp (m j) (s j)) : Img S m x y := .of l fun c' c k =>
  ⟨let ⟨s, e⟩ := (S.U ι).surj (x.step c); ⟨s, e.ge, (h c s e).ge.trans (y.anti k.le)⟩, let ⟨s, e⟩ := (S.U ι).surj (x.step c'); ⟨s, e.le, (y.anti k.le).trans (h c' s e).le⟩⟩
theorem Img.le (h : Img S m x y) (h' : Img S m' x y') (e : ∀ᶠ j in (b.U : Filter ℕ), m j = m' j) : y ≤ y' := fun c => y'.left c ▸ le_iInf₂ fun c' l =>
  let ⟨a, l₁, l₂⟩ := exists_between l; let ⟨s, k⟩ := (S.U ι).surj (x.step a)
  ((h a c l₂ s).2 k.ge).trans ((S.cls_le (e.mono fun j e => by rw [e])).trans ((h' c' a l₁ s).1 k.le))
theorem Img.comp {t : Mat R μ κ} {z} (h' : Img S t y z) (h : Img S m x y) : Img S (fun j => t j * m j) x z := fun c' c l s => by
  obtain ⟨a, l₁, l₂⟩ := exists_between l
  rw [show (fun j => S.mp (t j * m j) (s j)) = fun j => S.mp (t j) (S.mp (m j) (s j)) from funext fun j => S.ext' (by simp only [S.e_mp, Sub.map_map])]
  exact ⟨fun f => (h' c' a l₁ _).1 ((h a c l₂ s).1 f), fun f => (h' a c l₂ _).2 ((h c' a l₁ s).2 f)⟩
theorem Img.op (q : S.AsymptoticMatrixCondition m) (x) : Img S m x (S.op m x) := .of_eq (q.sim.le.mono fun _ a => a.2) fun _ _ => S.op_step q x
theorem Img.cp (l : ∀ᶠ j in (b.U : Filter ℕ), (card (ι.ι j) : ℝ) ≤ C * card (κ.ι j)) (h : Img S m x y) :
    Img S (ι := ι.mul ν) (κ := κ.mul ν) (blockDiagonalFamily fun j _ => m j) (S.cp 1 x) (S.cp 1 y) := by
  have k : ∀ s : ∀ j, S.T ι j, ((S.U (κ.mul ν)).cls fun j => S.mp (ι := ι.mul ν) (blockDiagonalFamily (fun j _ => m j) j) ((S.cpV ι ν j ((1 : Rg G ν) j)).f (s j))) =
      (um (S.U κ) (S.U _) fun j => S.cpV κ ν j ((1 : Rg G ν) j)).f ((S.U κ).cls fun j => S.mp (m j) (s j)) := fun s =>
    (congrArg _ (funext fun j => S.ext' (by rw [S.e_mp, S.embed_copies_one_eq_pi, S.embed_copies_one_eq_pi, S.e_mp]; exact map_blockDiagonal_pi _ _))).trans (ultraproductMap_class _ _ _ _).symm
  refine .of (C := C) (l.mono fun j a => by simp only [card_prod, Nat.cast_mul, ← mul_assoc]; gcongr) fun c' c f => ⟨?_, ?_⟩
  · obtain ⟨s, e⟩ := (S.U ι).surj (x.step c)
    exact ⟨_, (S.step_copies_eq_class 1 x e).le, (k s).le.trans ((LengthPreservingMonotoneMap.f _).monotone ((h c' c f s).1 e.le))⟩
  · obtain ⟨s, e⟩ := (S.U ι).surj (x.step c')
    exact ⟨_, (S.step_copies_eq_class 1 x e).ge, le_trans ((LengthPreservingMonotoneMap.f _).monotone ((h c' c f s).2 e.ge)) (k s).ge⟩
theorem Img.pc (c : ∀ j, (card (ν.ι j) : ℝ) ≤ C) {q : ∀ j, ν.ι j} (h : ∀ j, (equivFin _ (q j) : ℕ) = 0) (x : S.X ((ι.mul ν).mul Ω)) :
    Img S (κ := ι.mul Ω) (fun j => sel (R j) (jn (q j))) x (componentAtIndex S ι ν Ω q x) :=
  .of_eq (C := C) (.of_forall fun j => by
    simp only [card_prod, Nat.cast_mul]; nlinarith [mul_le_mul_of_nonneg_right (c j) (mul_pos (ι.pos j) (Ω.pos j)).le]) fun a s e =>
    (componentAtIndex_step S c q x e).trans (congrArg _ (funext fun j => S.ext' (by rw [equiv_levelComponent_eq_comap, gr_least (indexMap_injective₂ j) (h j), S.e_mp]; exact (Sub.map_map _ _ _).trans (congrArg (fun t : Matrix ((ι.mul Ω).ι j) _ _ => Sub.map t (S.e (s j))) (Matrix.ext fun y z =>
      (select_mul_apply (fun a => (a, q j)) (mx (R j) swapLastFactors) y z).trans (by simp only [mx, sel, of_apply, Prod.ext_iff]; congr 1; exact propext (by tauto)))))))
theorem operator_indexMatrix (e : ∀ j, ι.ι j ≃ κ.ι j) (e' : ∀ j, κ.ι j ≃ μ.ι j) (x : S.X ι) :
    S.op (fun j => mx _ (e' j)) (S.op (fun j => mx _ (e j)) x) = S.op (fun j => mx _ ((e j).trans (e' j))) x := by
  rw [← (moduleSystemLawsStatement_holds _ _ _ S).op_mul _ _ (.equiv e') (.equiv e)]; simp only [MumfordTateTateForms.N.functionMatrix_mul_functionMatrix]; rfl
theorem copy_op_reindex (e : ∀ j, ι.ι j ≃ κ.ι j) (x : S.X ι) : S.cp (ν := ν) 1 (S.op (fun j => mx _ (e j)) x) =
    S.op (ι := ι.mul ν) (κ := κ.mul ν) (fun j => mx _ ((e j).prodCongr (.refl _))) (S.cp 1 x) := by
  rw [← (moduleSystemLawsStatement_holds _ _ _ S).copies_operator_compat 1 1 _ _ (.equiv e) (.equiv fun _ => .refl _) (.of_forall fun _ _ _ _ => rfl)]; simp only [MumfordTateTateForms.N.functionMatrix_kronecker]; rfl
theorem copies_assoc (x : S.X ι) : S.cp (ν := ν.mul μ) 1 x = S.op (ι := (ι.mul ν).mul μ) (fun _ => mx _ (Equiv.prodAssoc _ _ _)) (S.cp 1 (S.cp 1 x)) :=
  (((moduleSystemLawsStatement_holds _ _ _ S).cp_cp 1 1 x).trans (congrArg (S.cp · x) (funext₂ fun _ _ => mul_one _))).symm
theorem core {E I I' W Γ t : ExponentialSizeIndexSets b} {m : Mat R I' E} {T : Mat R ((W.mul ν).mul Ω) ((E.mul Γ).mul Ω)}
    {θ : Mat R ((I'.mul Γ).mul Ω) (W.mul Ω)} {q : ∀ j, ν.ι j} {C' : ℝ} (r : ∀ j, I'.ι j ≃ (I.mul t).ι j) (P : ∀ j, I.ι j ≃ I.ι j) {d : ∀ j, t.ι j → ℕ} {d' : ∀ j, W.ι j → ℕ}
    (c : ∀ j, (card (ν.ι j) : ℝ) ≤ C) (h : ∀ j, (equivFin _ (q j) : ℕ) = 0) (l : ∀ᶠ j in (b.U : Filter ℕ), (card (E.ι j) : ℝ) ≤ C' * card (I'.ι j))
    (qT : S.AsymptoticMatrixCondition T) (qθ : S.AsymptoticMatrixCondition θ)
    (e : ∀ᶠ j in (b.U : Filter ℕ), (∀ y w, θ j y w ≠ 0 → d j (r j y.1.1).2 = d' j w.1) ∧
      ∀ y a, ∑ w, θ j y w * T j ((w.1, q j), w.2) a = if y.2 = a.2 then if y.1.2 = a.1.2 then m j y.1.1 a.1.1 else 0 else 0) :
    ∃ ρ : ∀ j, ((I'.mul Γ).mul Ω).ι j ≃ (I.mul (t.mul (Γ.mul Ω))).ι j, (∀ j y, (ρ j y).1 = P j (r j y.1.1).1) ∧ ∀ x z' z, Img S m x z' →
      S.gr (ι := I.mul t) (fun j a => d j a.2) 1 (S.op (fun j => mx _ (r j)) z') = S.cp 1 z →
      S.op (fun j => mx _ (ρ j) * θ j) (S.gr (ι := W.mul Ω) (fun j a => d' j a.1) 1 (componentAtIndex S W ν Ω q (S.op T (S.cp 1 (S.cp 1 x))))) =
        S.cp 1 (S.op (fun j => mx _ (P j)) z) := by
  have L := moduleSystemLawsStatement_holds _ _ _ S
  refine ⟨fun j => (Equiv.prodAssoc _ _ _).trans ((((r j).trans ((P j).prodCongr (.refl _))).prodCongr (.refl _)).trans (Equiv.prodAssoc _ _ _)), fun _ _ => rfl, fun x z' z i g => ?_⟩
  have a := (Img.op qθ _).comp ((Img.pc c h _).comp (Img.op qT (S.cp 1 (S.cp 1 x))))
  have a' := Img.cp (ν := Ω) (C := C') (l.mono fun j a => by simp only [card_prod, Nat.cast_mul, ← mul_assoc]; gcongr) (Img.cp (ν := Γ) l i)
  have k : ∀ᶠ j in (b.U : Filter ℕ), θ j * (HMul.hMul (γ := Matrix ((W.mul Ω).ι j) _ _) (sel (R j) (jn (q j)) : Matrix ((W.mul Ω).ι j) _ _) (T j)) = blockDiagonal fun _ => blockDiagonal fun _ => m j :=
    e.mono fun j e => Matrix.ext fun y a => (Finset.sum_congr rfl fun w _ => congrArg (θ j y w * ·) (select_mul_apply _ _ _ _)).trans (e.2 y a)
  have f : ∀ {ι : ExponentialSizeIndexSets b} (d : ∀ j, ι.ι j → ℕ), IsConstantOnFibres d (1 : Rg G ι) := fun _ _ _ _ _ => rfl
  have o : ∀ {ι κ : ExponentialSizeIndexSets b} {d d'} {θ : Mat R κ ι}, S.AsymptoticMatrixCondition θ → (∀ᶠ j in (b.U : Filter ℕ), ∀ y w, θ j y w ≠ 0 → d' j y = d j w) → ∀ x, S.gr d' 1 (S.op θ x) = S.op θ (S.gr d 1 x) :=
    fun q e => L.gr_op _ _ _ _ _ _ (f _) (f _) q (e.mono fun j e => ⟨fun y w => ⟨fun l => by_contra fun n => l.ne (e y w n),
      by split_ifs with l; exacts [rfl, by_contra fun n => l (e y w n)]⟩, fun _ _ _ => rfl⟩)
  rw [o (d := fun j a => d j (r j a).2) (.equiv r) (.of_forall fun j y w n => by rw [show y = r j w from by_contra fun l => n (if_neg l)])] at g
  refine (L.op_mul _ _ (.equiv _) qθ _).trans ?_
  rw [← o (ι := W.mul Ω) (κ := (I'.mul Γ).mul Ω) (d := fun j a => d' j a.1) (d' := fun j a => d j (r j a.1.1).2) qθ (e.mono fun _ e => e.1), (a.le a' k).antisymm (a'.le a (k.mono fun _ => .symm)),
      L.grading_copies_compat (ι := I'.mul Γ) (fun j a => d j (r j a.1).2) _ 1 1 1 1 (f _) (f _) (fun _ _ _ _ => .rfl) fun _ _ _ => rfl,
      L.grading_copies_compat (fun j a => d j (r j a).2) _ 1 1 1 1 (f _) (f _) (fun _ _ _ _ => .rfl) fun _ _ _ => rfl, copies_assoc, copy_op_reindex P, ← g, operator_indexMatrix, copy_op_reindex, copies_assoc, operator_indexMatrix, operator_indexMatrix]

end TranscendenceDegreeOne.E
