import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Linear.EquivariantCocycles
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasureDefs
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFields.Kron.Lin
open ArtinSoluble.Z.K (Af Pl idem cob prism)
open Set Matrix Filter

section
variable {V X A L I Γ M : Type} [TopologicalSpace X] [CommRing A] [CompleteLattice L] [Group Γ] [AddCommGroup M] {S : Site V X A} {ker : I → L} {n : ℕ}

theorem lattice_cube_ofFn_eq_kuhn (c : List L → M) (ξ : Fin n → I) : kernelCubeValue ker c (.ofFn ξ) = kuhn c fun T => ⨅ i ∉ T, ker (ξ i) := by
  induction n generalizing c with
  | zero => simp [kernelCubeValue, kuhn_point, iInf_of_empty]
  | succ n ih =>
    rw [List.ofFn_succ, kernelCubeValue, ih]
    refine (kuhn_succ c _ _ _ (fun T => ?_) fun T => ?_).symm <;> exact eq_of_forall_le_iff (by simp [Fin.forall_fin_succ])

structure Compat (g : Geom S ker n) (α : Action Γ S) where
  e : Γ → L ≃o L
  a : Γ → I → I
  sub : ∀ γ u, g.sub (α.v γ u) = e γ (g.sub u)
  ker_a : ∀ γ ξ, ker (a γ ξ) = e γ (ker ξ)
  ok : ∀ γ y ξ, (g.pos y).ok ξ → (g.pos (α.x γ y)).ok (a γ ξ)
  core : ∀ γ y F, (g.pos (α.x γ y)).core (e γ F) = e γ ((g.pos y).core F)

variable {g : Geom S ker n} {α : Action Γ S} (k : Compat g α) (γ : Γ) {t : List I} {U : Set X}

theorem Compat.gen (h : U ⊆ g.gen t) : α.x γ '' U ⊆ g.gen (t.map (k.a γ)) := by
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨List.forall_mem_map.2 fun ξ m => k.ok γ y ξ ((h hy).1 ξ m), fun T hT => ?_⟩
  obtain ⟨T, sub, rfl⟩ := subset_image_iff.1 (show T ⊆ k.a γ '' {ξ | ξ ∈ t} from fun ξ m => List.mem_map.1 (hT m))
  simp only [iInf_image, k.ker_a, ← OrderIso.map_iInf, k.core, (h hy).2 T sub]

theorem Compat.cube_twist [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X] {c} (raw : Raw S c) (l : t.length = n) (u : IsTest S.dom U)
    (h : U ⊆ g.gen t) : g.cu (α.tw γ c) t U = α.χ γ * g.cu c (t.map (k.a γ)) (α.x γ '' U) := by
  rw [← g.geom_cube_comp_map_eq_map raw (α.v γ) (k.e γ) (k.a γ) (k.sub γ) (k.ker_a γ) l (α.test γ u) (k.gen γ h), g.geom_cube_apply, g.geom_cube_apply]
  exact (g.map_cube₂ (.mulLeft (α.χ γ)) _ t).symm
end

variable {E J A : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J] [CommRing A] {n : ℕ}

def kr (ξ : J → E) : Submodule E (J → E) := LinearMap.ker (dotProductBilin E E ξ)
@[simp] theorem mem_kernel_iff_dotProduct {ξ f : J → E} : f ∈ kr ξ ↔ ξ ⬝ᵥ f = 0 := Iff.rfl

theorem kr_ne_top_of_ne_zero {ξ : J → E} (h : ξ ≠ 0) : kr ξ ≠ ⊤ := fun e =>
  h (funext fun i => by simpa using Submodule.eq_top_iff'.1 e (Pi.single i 1))

theorem exists_generic : ∃ 𝓕 : Filter (J → E), 𝓕.NeBot ∧ ∀ Z : Submodule E (J → E), Z ≠ ⊤ → ∀ᶠ ξ in 𝓕, ξ ∉ Z := by
  refine ⟨⨅ Z : {Z : Submodule E (J → E) // Z ≠ ⊤}, 𝓟 {ξ | ξ ∉ Z.1}, (hasBasis_iInf_principal_finite _).neBot_iff.2 fun {T} fin => ?_,
    fun Z h => mem_iInf_of_mem ⟨Z, h⟩ (mem_principal_self _)⟩
  have := fin.to_subtype
  obtain ⟨ξ, h⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun Z : T => Z.1.1) fun Z => Z.1.2
  exact ⟨ξ, mem_iInter₂.2 fun Z m => h ⟨Z, m⟩⟩

def pos (X Y : Submodule E (J → E)) : Pos (kr (J := J) (E := E)) where
  core F := if F ≤ X then ⊥ else F
  ok ξ := ξ ∉ Y
  mono F G h := by dsimp only; split_ifs with a b b; exacts [le_rfl, bot_le, (a (h.trans b)).elim, h]
  le F := by split_ifs <;> simp
  idem F := by split_ifs <;> simp
  proper ξ h := kr_ne_top_of_ne_zero fun e => h (e ▸ Y.zero_mem)
  cone W η good ok le := by
    simp only [ite_eq_right_iff] at good ⊢
    by_cases h : W ≤ X
    swap
    · exact ⟨pure η, inferInstance, ⟨ok, le⟩, fun F _ l k => (h ((le_inf le l).trans k)).elim⟩
    obtain rfl := good h
    obtain ⟨𝓕, ne, gen⟩ := exists_generic (E := E) (J := J)
    refine ⟨𝓕, ne, (gen Y fun e => ok (by simp [e])).mono fun _ h => ⟨h, bot_le⟩, fun F good _ => ?_⟩
    by_cases z : F ⊓ X = ⊥
    · exact .of_forall fun ξ h => (bot_unique ((le_inf inf_le_right h).trans z.le)).symm
    obtain ⟨g, hg, g0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
    refine (gen _ (kr_ne_top_of_ne_zero g0)).mono fun ξ hξ h => ?_
    rw [mem_kernel_iff_dotProduct, dotProduct_comm] at hξ
    rw [← good fun f hf => (X.sub_mem_iff_left (X.smul_mem (ξ ⬝ᵥ f / ξ ⬝ᵥ g) hg.2)).1
      (h ⟨by simp [hξ], F.sub_mem hf (F.smul_mem _ hg.1)⟩), inf_bot_eq]

theorem pos_good {X Y F : Submodule E (J → E)} : (pos X Y).core F = F ↔ (F ≤ X → F = ⊥) := by simp [pos, eq_comm (a := (⊥ : Submodule E _))]
theorem pos_bot {X Y F : Submodule E (J → E)} : (pos X Y).core F = ⊥ ↔ F ≤ X := by
  by_cases h : F ≤ X <;> simp [pos, h]
  rintro rfl; exact h bot_le

theorem iInf_kr_ofFn_eq_bot_iff {ξ : Fin n → J → E} : ⨅ η ∈ List.ofFn ξ, kr η = ⊥ ↔ ∀ f, (∀ i, ξ i ⬝ᵥ f = 0) → f = 0 := by simp [Submodule.eq_bot_iff]

variable (J) (P : Set (Pl E)) (χ : Eˣ →* A)

def geom : Geom (lin J P χ) (kr (J := J) (E := E)) (Fintype.card J) where
  sub := Prod.snd
  vx F := (1, F)
  pos y := pos (killed P y) (killed Pᶜ y)
  sub_vertex _ := rfl
  rank t h := by
    rw [← List.ofFn_get t, iInf_kr_ofFn_eq_bot_iff] at h
    simpa using LinearMap.finrank_le_finrank_of_injective (f := (Matrix.of t.get).mulVecLin)
      ((injective_iff_map_eq_zero _).2 fun f e => h f (congrFun e))
  allowed _ := trivial
  isOpen := isOpen_punct P
  isClosed _ := isClosed_stable P _
  punct y h := by
    obtain ⟨a, b⟩ := (mem_punct_iff P y).1 h
    exact ⟨pos_good.2 fun h => (a (top_unique h)).elim, not_forall.1 (mt Submodule.eq_top_iff'.2 b)⟩
  null y s := by
    change _ ↔ y ∉ stable P _
    generalize s.map Prod.snd = s
    refine .trans (or_congr (not_congr (pos_bot.trans ?_)) ?_) not_and_or.symm
    · simp [SetLike.le_def, mem_killed]
    · simp [Pos.Low, pos, SetLike.le_def, mem_killed, and_comm]
  isOpen_admissible ξ := (isClosed_killed Pᶜ ξ).isOpen_compl
  open_good F := by
    simp only [pos_good, imp_iff_not_or]
    refine (IsClosed.not ?_).union isOpen_const
    simp only [SetLike.le_def, setOf_forall]
    exact isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_killed P f

def action : Action (GL J E) (lin J P χ) where
  v := actVx
  x := act P
  χ := χ.comp GeneralLinearGroup.det
  v_one := actVx_one
  v_mul := actVx_mul
  x_one := act_one P
  x_mul := act_mul P
  free := actVx_free
  cont := continuous_act P
  dom γ y := (act_mem_punct P γ y).2
  supp γ s y := act_mem_stable_vertex P γ y s
  sub _ h := h
  gen γ := ⟨γ, 1, (mul_one γ).symm, ⟨γ, rfl⟩, ⟨1, rfl⟩⟩

variable {J} in
def latIso (γ : GL J E) : Submodule E (J → E) ≃o Submodule E (J → E) := Submodule.orderIsoMapComap (GeneralLinearGroup.toLin γ).toLinearEquiv

def compat : Compat (geom J P χ) (action J P χ) where
  e := latIso
  a γ ξ := ξ ᵥ* γ⁻¹.val
  sub _ _ := rfl
  ker_a γ ξ := Submodule.ext fun f => .trans (by simp [dotProduct_mulVec]) (mem_map_gl γ f (kr ξ)).symm
  ok γ y ξ h := by
    change idem Pᶜ * pair _ (act P γ y) ≠ 0
    rw [pair_act_l, vecMul_vecMul, Units.inv_mul, vecMul_one]; exact h
  core γ y F := by
    have : latIso γ F ≤ killed P (act P γ y) ↔ F ≤ killed P y := by
      change F.map γ.val.mulVecLin ≤ _ ↔ _
      simp [SetLike.le_def, mem_killed, pair_act_x, -coe_units_inv]
    change (if latIso γ F ≤ killed P (act P γ y) then _ else _) = latIso γ (if F ≤ killed P y then _ else _)
    rw [apply_ite (latIso γ), OrderIso.map_bot]
    exact if_congr this rfl rfl

variable {J} (o : Fin n ≃ J)

theorem gen_eq (t : List (J → E)) : (geom J P χ).gen t = general P {ξ | ξ ∈ t} := by
  refine Set.ext fun y => and_congr Iff.rfl (forall₂_congr fun T _ => pos_good.trans (not_imp_not.symm.trans ?_))
  simp [Submodule.eq_bot_iff, SetLike.le_def, mem_killed]
  exact forall_congr' fun _ => imp.swap

def rows (γ : GL J E) : List (J → E) := .ofFn fun i => γ.val (o i)

theorem length_rows (γ : GL J E) : (rows o γ).length = Fintype.card J := by simpa [rows] using Fintype.card_congr o
theorem map_rows (γ δ : GL J E) : (rows o δ).map ((compat J P χ).a γ) = rows o (δ * γ⁻¹) := List.map_ofFn
theorem iInf_kr_rows_eq_bot (γ : GL J E) : ⨅ ξ ∈ rows o γ, kr ξ = ⊥ := iInf_kr_ofFn_eq_bot_iff.2 fun f h =>
  mulVec_injective_of_isUnit γ.isUnit (by rw [mulVec_zero]; exact funext (o.surjective.forall.2 h))

theorem exists_rows {t : List (J → E)} (l : t.length = Fintype.card J) (h : ⨅ ξ ∈ t, kr ξ = ⊥) : ∃ γ, t = rows o γ := by
  obtain ⟨ξ, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn (d := n) (l.trans (by simpa using Fintype.card_congr o.symm))
  have : IsUnit (Matrix.of fun j => ξ (o.symm j)) := mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero (Matrix.of fun j => ξ (o.symm j)).mulVecLin).2 fun f e => iInf_kr_ofFn_eq_bot_iff.1 h f (o.symm.surjective.forall.2 (congrFun e)))
  exact ⟨this.unit, congrArg _ (funext fun i => congrArg ξ (o.symm_apply_apply i).symm)⟩

theorem rows_one : rows o (1 : GL J E) = .ofFn fun i => Pi.single (o i) 1 :=
  congrArg _ (funext₂ fun _ _ => one_eq_pi_single)

theorem gen_one : (geom J P χ).gen (rows o 1) = univ.pi fun _ => punct P := by
  have : {ξ | ξ ∈ rows o (1 : GL J E)} = range fun j => Pi.single j 1 := by ext; simp [rows_one, o.surjective.exists]
  rw [gen_eq, this]
  refine Set.ext fun y => ⟨fun h i _ => ⟨?_, by simpa using h.1 _ ⟨i, rfl⟩⟩, fun h => ⟨?_, ?_⟩⟩
  · obtain ⟨f, a, b⟩ := h.2 ((fun j => Pi.single j 1) '' {i}ᶜ) (image_subset_range _ _) ⟨Pi.single i 1, by simp, by
      rintro _ ⟨j, hj, rfl⟩; simp [Ne.symm hj]⟩
    rw [pair, Fintype.sum_eq_single i fun j hj => by rw [show f j = 0 by simpa using a _ ⟨j, hj, rfl⟩]; simp, mul_left_comm] at b
    exact right_ne_zero_of_mul b
  · rintro _ ⟨i, rfl⟩; simpa using (h i trivial).2
  · rintro T sub ⟨f, f0, a⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 f0
    refine ⟨Pi.single i 1, fun ξ m => ?_, by simpa using (h i trivial).1⟩
    obtain ⟨j, rfl⟩ := sub m
    have : i ≠ j := by rintro rfl; exact hi (by simpa using a _ m)
    simp [this]

theorem pi_punct [h : Nonempty J] : (univ.pi fun _ : J => (punct P : Set (Af E))) ⊆ punct P := fun _ hy =>
  h.elim fun i => ⟨fun e => (hy i trivial).1 (congrFun e i), fun e => (hy i trivial).2 (congrFun e i)⟩

theorem act_gen (γ : GL J E) {U} (h : U ⊆ (geom J P χ).gen (rows o γ)) : act P γ '' U ⊆ univ.pi fun _ => punct P := by
  have := (compat J P χ).gen γ h
  rwa [map_rows, mul_inv_cancel, gen_one] at this

theorem mem_coord (T : Finset (Fin n)) (f : J → E) :
    f ∈ Submodule.span E ((fun i => (Pi.single (o i) 1 : J → E)) '' T) ↔ ∀ i ∉ T, f (o i) = 0 := by
  simpa [Set.subset_def, not_imp_comm (a := _ = (0 : E))] using ((Pi.basisFun E J).reindex o.symm).mem_span_image (m := f) (s := T)

theorem coord_eq (T : Finset (Fin n)) : ⨅ i ∉ T, kr (Pi.single (o i) (1 : E)) = Submodule.span E ((fun i => Pi.single (o i) 1) '' T) := by
  ext f; rw [mem_coord]; simp

theorem cube_rows_one (c : List (LVx E J) → Set (J → Af E) → A) (U) : (geom J P χ).cu c (rows o 1) U = cube o c U := by
  rw [Geom.geom_cube_apply, rows_one, Geom.cu, lattice_cube_ofFn_eq_kuhn, kuhn_map (c := (c · U))]
  simp only [coord_eq]; rfl

variable {P χ} {c : List (LVx E J) → Set (J → Af E) → A}

theorem isDist_cube (h : (lin J P χ).IsCochain c) : IsDist (punct P) (cube o c) := .kuhn fun s _ => h.dist s trivial

theorem cube_cob [Nonempty J] (h : (lin J P χ).IsCochain c) {U} (u : IsTest (univ.pi fun _ => punct P) U) :
    cube o (fun s U => cob (c · U) s) U = 0 := by
  simp only [← ArtinSoluble.Z.K.cob_apply, ← cube_rows_one P χ]
  exact (geom J P χ).hasSym_cob ((geom J P χ).mem h) _ U (length_rows o 1) (iInf_kr_rows_eq_bot o 1) (u.mono (pi_punct P)) (gen_one P χ o ▸ u.3)

theorem geom_cube_rows_eq_det_mul_cube {k} (h : (lin J P χ).IsCocycle k c) (γ : GL J E) {U} (u : IsTest (punct P) U) (s : U ⊆ (geom J P χ).gen (rows o γ)) :
    (geom J P χ).cu c (rows o γ) U = χ γ.det * cube o c (act P γ '' U) := by
  have := (compat J P χ).cube_twist γ ((geom J P χ).raw h) (length_rows o γ) u s
  rw [map_rows, mul_inv_cancel, cube_rows_one] at this
  refine .trans ?_ this
  rw [Geom.geom_cube_apply, Geom.geom_cube_apply]
  exact Geom.cube_congr₂ _ fun r _ => (h.sym _ ⟨γ, rfl⟩ r U trivial u).symm

end ArtinAllFields.Kron.Lin
