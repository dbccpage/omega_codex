import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.GeneralTransferDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Integration
noncomputable section
open scoped Classical
open Matrix Module
namespace ArtinAllFields.Cx.Tr
open Ch Lc
variable {p N N₁ N₂ : ℕ} {K R W J : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] (X : Side p K)

theorem mem_testsOn_iff_isSch {Y Z : Type} [TopologicalSpace Y] [T2Space Y] {O : Set Y} {𝒮 : Submodule R (Z → W)} {h : Z × Y → W} :
    h ∈ schwartzTensorOn O 𝒮 ↔ (IsSch O fun y z => h (z, y)) ∧ ∀ y, (fun z => h (z, y)) ∈ 𝒮 := by
  refine ⟨fun m => ?_, fun ⟨s, m⟩ => ?_⟩
  · induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨f, hf, U, t, rfl⟩ := m
      have e (y : Y) : (fun z : Z => if y ∈ U then f z else 0) = if y ∈ U then f else 0 := by split_ifs <;> rfl
      dsimp +instances only
      simp only [e]
      exact ⟨by convert IsSch.ite t f using 2; exact e _, fun y => by split_ifs <;> simp [hf]⟩
    | zero => exact ⟨.zero, fun _ => 𝒮.zero_mem⟩
    | add _ _ _ _ a b => exact ⟨a.1.add b.1, fun y => 𝒮.add_mem (a.2 y) (b.2 y)⟩
    | smul r _ _ a => exact ⟨a.1.const_smul r, fun y => 𝒮.smul_mem r (a.2 y)⟩
  · exact s.induction (P := fun F => (fun z : Z × Y => F z.2 z.1) ∈ schwartzTensorOn O 𝒮) (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
      fun U x t => Submodule.subset_span ⟨_, m x, U, t, by simp [ite_apply]⟩

theorem move_inv (γ : GeneralLinearOver K N) (F) : CoordSubspace.move γ⁻¹ (CoordSubspace.move γ F) = F := by
  simp only [CoordSubspace.move_coe, ← Submodule.map_comp, ← mulVecLin_mul, Units.inv_mul, mulVecLin_one, Submodule.map_id]

def moveIso (γ : GeneralLinearOver K N) : CoordSubspace K N ≃o CoordSubspace K N := Submodule.orderIsoMapComap γ.toLin.toLinearEquiv
theorem move_eq (γ : GeneralLinearOver K N) : ⇑(CoordSubspace.move γ) = moveIso γ := rfl
theorem finrank_move (γ : GeneralLinearOver K N) (F) : finrank K (moveIso γ F) = finrank K F := γ.toLin.toLinearEquiv.finrank_map_eq F

def movePairVertex (γ : GeneralLinearOver K N₁ × GeneralLinearOver K N₂) : Kx N₁ N₂ K → Kx N₁ N₂ K := Vx.map (γ * ·) ((CoordSubspace.move γ.1).prodMap (CoordSubspace.move γ.2))

theorem pairUp_act (γ : GeneralLinearOver K N₁ × GeneralLinearOver K N₂) (a b) : pairUp (γ.1 • a, γ.2 • b) = movePairVertex γ (pairUp (a, b)) := by
  refine Vx.ext rfl (Set.ext fun ⟨F, G⟩ => ?_)
  obtain ⟨F, rfl⟩ := (moveIso γ.1).surjective F
  obtain ⟨G, rfl⟩ := (moveIso γ.2).surjective G
  change (moveIso γ.1 F, finrank K (moveIso γ.2 G)) ∈ Prod.map (moveIso γ.1) id '' a.fl ∧ (_ ∨ _ ∨ _ ∈ moveIso γ.2 '' b.fl) ↔
    _ ∈ Prod.map (moveIso γ.1) (moveIso γ.2) '' (pairUp (a, b)).fl
  rw [finrank_move]
  simp [pairUp]

theorem forget_act (γ : GeneralLinearOver K N₁) (a : FibreVertex₂ K N₁) (j j' : J) : forget (γ • a, j') = γ • forget (a, j) :=
  Vx.ext rfl ((Set.image_image _ _ a.fl).trans (Set.image_image (CoordSubspace.move γ) Prod.fst a.fl).symm)

@[simp] theorem mvMat_one (y : Mat K N₁ N₂) : X.mvMat 1 y = y := by simp [Side.mvMat]
theorem mvMat_mul (γ γ') (y : Mat K N₁ N₂) : X.mvMat (γ * γ') y = X.mvMat γ (X.mvMat γ' y) := by
  simp [Side.mvMat, -coe_units_inv, Matrix.mul_assoc]
theorem mv_one (z : Pt N₁ N₂ K) : X.mv 1 z = z := by simp [Side.mv]
theorem mv_mul (γ γ') (z : Pt N₁ N₂ K) : X.mv (γ * γ') z = X.mv γ (X.mv γ' z) := by simp [Side.mv, mvMat_mul, mul_assoc]

def mvHomeo (γ : GeneralLinearOver K N₁ × GeneralLinearOver K N₂) : Mat K N₁ N₂ ≃ₜ Mat K N₁ N₂ :=
  ⟨⟨X.mvMat γ, X.mvMat γ⁻¹, fun _ => by simp [← mvMat_mul], fun _ => by simp [← mvMat_mul]⟩,
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const, (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const⟩

theorem loc_move (γ : GeneralLinearOver K N) {F v x} (h : x ∈ X.loc F v) : (X.emb γ).val.map (ev v) *ᵥ x ∈ X.loc (CoordSubspace.move γ F) v := by
  refine (Submodule.span_le (p := (X.loc (CoordSubspace.move γ F) v).comap ((X.emb γ).val.map (ev v)).mulVecLin)).2 ?_ h
  rintro _ ⟨ξ, h, rfl⟩
  refine Submodule.mem_comap.2 (Submodule.subset_span ⟨(if v ∈ X.P then γ⁻¹.valᵀ else γ.val) *ᵥ ξ, ?_, ?_⟩)
  · split_ifs at h ⊢
    · rintro _ ⟨x, hx, rfl⟩
      rw [mulVec_transpose, ← dotProduct_mulVec, mulVecLin_apply, mulVec_mulVec, Units.inv_mul, one_mulVec, h x hx]
    · exact ⟨ξ, h, rfl⟩
  · rw [map_emb]; exact funext (RingHom.map_mulVec _ _ _)

theorem stable_move {T} (γ : GeneralLinearOver K N₁ × GeneralLinearOver K N₂) (F y) (h : X.Stable T F y) : X.Stable T (CoordSubspace.move γ.1 F.1, CoordSubspace.move γ.2 F.2) (X.mvMat γ y) := by
  intro v hv x hx
  have := loc_move X γ.1⁻¹ hx
  rw [move_inv, map_inv] at this
  simpa only [Side.mvMat, Matrix.map_mul, ← mulVec_mulVec] using loc_move X γ.2 (h v hv _ this)

theorem span_rat (L : Type) [Field L] [Algebra K L] : Submodule.span L (Set.range fun x : Fin N → K => algebraMap K L ∘ x) = ⊤ := by
  refine top_unique ((Pi.basisFun L (Fin N)).span_eq.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨i, rfl⟩
  exact ⟨Pi.single i 1, by ext; simp [Pi.single_apply]⟩

theorem loc_bot (v) : X.loc (⊥ : CoordSubspace K N) v = if v ∈ X.P then ⊤ else ⊥ := by
  unfold Side.loc; split_ifs <;> simp [span_rat]
theorem loc_top (v) : X.loc (⊤ : CoordSubspace K N) v = if v ∈ X.P then ⊥ else ⊤ := by
  unfold Side.loc; split_ifs <;> simp [span_rat, dotProduct_eq_zero_iff]

theorem stable_bot (T) (y : Mat K N₁ N₂) : X.Stable T (⊥, ⊥) y := fun v _ => by simp only [loc_bot]; split_ifs <;> simp
theorem stable_top (T) (y : Mat K N₁ N₂) : X.Stable T (⊤, ⊤) y := fun v _ => by simp only [loc_top]; split_ifs <;> simp

theorem isShape [Fact p.Prime] [Algebra ℤ_[p] R] : X.IsShape (X.shape N₁ N₂ R) :=
  ⟨fun _ _ h => h, stable_move X, stable_bot X _, stable_top X _, by simp [Side.shape, Side.orientationGenerator], fun _ _ => by
    simp only [Side.shape, Side.orientationGenerator, Prod.fst_mul, Prod.snd_mul, map_mul, mul_pow, mul_div_mul_comm, Units.val_mul]⟩

theorem isShape_z [Fact p.Prime] [Algebra ℤ_[p] R] (S T) (χ : Kˣ →* R) : X.IsShape (X.zetaShape N S T χ) where
  dom γ y h v hv := by
    rw [Side.mvMat, det_mul, det_mul, map_mul, map_mul]
    exact mul_ne_zero (mul_ne_zero ((isUnits_det_units _).map _).ne_zero (h v hv)) ((isUnits_det_units _).map _).ne_zero
  st γ F y h := ⟨(finrank_move γ.1 F.1).trans (h.1.trans (finrank_move γ.2 F.2).symm), stable_move X γ F y h.2⟩
  bot y := ⟨rfl, stable_bot X T y⟩
  top y := ⟨rfl, stable_top X T y⟩
  one := by simp [Side.zetaShape, Side.orientationGenerator]
  mul _ _ := by
    simp only [Side.zetaShape, Side.orientationGenerator, Prod.fst_mul, Prod.snd_mul, map_mul, mul_pow, mul_div_mul_comm, Units.val_mul]; ring

variable {X} {σ : Shape N₁ N₂ K R} {c : Ker N₁ N₂ K R} {π : J → SubspaceFlagVertex K N₂} {r t : List (FibreVertex₂ K N₁ × J)} {A : Set (Pos K)} {y : Mat K N₁ N₂} {a : GA K N₁}

variable (X σ π r) in
abbrev supp : Set (Mat K N₁ N₂) := (X.site' σ).supp ((r.map (Prod.map id π)).map pairUp)

theorem supp_mono (le : t ⊆ r) : supp X σ π t ⊆ supp X σ π r := fun _ h F sh => h F fun v m => sh v (List.map_subset _ (List.map_subset _ le) m)

theorem of_shares (ha : a ∈ X.alive A (r.map forget)) (hy : y ∈ supp X σ π r) {F} {G : CoordSubspace K N₂} (sh : Shares (r.map Prod.fst) (F, finrank K G))
    (h : G = ⊥ ∨ G = ⊤ ∨ ∀ v ∈ r, G ∈ (π v.2).fl) : X.Allows A F a ∧ σ.St (F, G) y :=
  ⟨ha F (List.forall_mem_map.2 fun _ m => ⟨_, sh _ (List.mem_map_of_mem m), rfl⟩),
    hy _ (List.forall_mem_map.2 <| List.forall_mem_map.2 fun v m => ⟨sh _ (List.mem_map_of_mem m), h.imp_right (.imp_right (· v m))⟩)⟩

theorem partner (ha : a ∈ X.alive A (r.map forget)) (hy : y ∈ supp X σ π r) (ok : (fib K N₁ N₂).ok (r.map Prod.fst)) {s} (le : r.map Prod.snd ⊆ s)
    (G) (sh : Shares (s.map π) G) (h : X.IsShape σ) : ∃ F, X.Allows A F a ∧ σ.St (F, G) y := by
  obtain rfl | b := eq_or_ne G ⊥
  · exact ⟨⊥, .inl rfl, h.bot y⟩
  obtain rfl | t := eq_or_ne G ⊤
  · exact ⟨⊤, .inr (.inl rfl), h.top y⟩
  obtain ⟨F, hF⟩ := ok (finrank K G) (Submodule.one_le_finrank_iff.2 b) (by simpa using Submodule.finrank_lt t)
  exact ⟨F, of_shares ha hy hF (.inr (.inr fun v m => sh _ (List.mem_map_of_mem (le (List.mem_map_of_mem m)))))⟩

variable (hc : (X.site' σ).IsCochain c) {h : Pt N₁ N₂ K → W}
include hc

theorem integ_mem_of_supp {F : Mat K N₁ N₂ → W} (s : IsSch σ.dom F) {M : Submodule R W} {t} (m : ∀ y ∈ (X.site' σ).supp t, F y ∈ M) :
    integ (c t) F ∈ M := finsum_induction (· ∈ M) M.zero_mem (fun _ _ => M.add_mem) fun w => by
  by_cases hw : w ∈ M
  · exact M.smul_mem _ hw
  · rw [hc.supp t _ trivial (s.fibre (w := w) fun e => hw (e ▸ M.zero_mem)) (Set.disjoint_left.2 fun y (e : F y = w) k => hw (e ▸ m y k)), zero_smul]
    exact M.zero_mem

variable (s : IsSch σ.dom fun y a => h (a, y))
include s

theorem push_eq (r) : push c r h = integ (c (r.map pairUp)) fun y a => h (a, y) :=
  funext fun a => integ_map (hc.dist _ trivial) s (LinearMap.proj (φ := fun _ => W) a)

theorem push_mem {M : Submodule R (GA K N₁ → W)} (le : t ⊆ r) (m : h ∈ slices (supp X σ π r) M) : push c (t.map (Prod.map id π)) h ∈ M := by
  rw [push_eq hc s]
  exact integ_mem_of_supp hc s fun y hy => m y (supp_mono le hy)

theorem cob_push : cob (fun t => push c (t.map (Prod.map id π)) h) t =
    integ (fun U => cob (c · U) ((t.map (Prod.map id π)).map pairUp)) fun y a => h (a, y) := by
  rw [integ_cob (fun t _ => hc.dist t trivial) s, ArtinSoluble.Z.K.cob_map, ArtinSoluble.Z.K.cob_map]
  simp only [push_eq hc s]
end ArtinAllFields.Cx.Tr
