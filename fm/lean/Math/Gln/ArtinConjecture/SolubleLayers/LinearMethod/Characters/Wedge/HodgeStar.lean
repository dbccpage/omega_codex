import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms
noncomputable section
open Matrix Function
namespace ArtinSoluble.L.CharacterCase.CocycleWedge
variable {F R α β G : Type} [Field F] [CommRing R] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem star [Nonempty β] (E : Matrix (α ⊕ β) α F) : ∃ C : Matrix β (α ⊕ β) F, C * E = 0 ∧
    (∀ (R : Type) [Field R] (f : F →+* R) H, (fromCols (E.map f) H).det = (C.map f * H).det) ∧
    ∀ (R : Type) [Field R] (f : F →+* R) L, (fromRows L (C.map f)).det = (L * E.map f).det := by
  by_cases inj : Injective E.mulVecLin
  · obtain ⟨P, Q, PQ, rfl⟩ : ∃ P Q : Matrix (α ⊕ β) (α ⊕ β) F, Q * P = 1 ∧ P * fromRows (1 : Matrix α α F) (0 : Matrix β α F) = E := by
      have i : Injective (fromRows (1 : Matrix α α F) (0 : Matrix β α F)).mulVecLin := fun x y h => funext fun i => by
        simpa using congrFun h (.inl i)
      obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq ((LinearEquiv.ofInjective _ i).symm ≪≫ₗ .ofInjective _ inj)
      refine ⟨g.toLinearMap.toMatrix', g.symm.toLinearMap.toMatrix', by simp [← LinearMap.toMatrix'_comp], ext_iff_mulVec.2 fun x => ?_⟩
      have := hg (LinearEquiv.ofInjective _ i x)
      rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at this
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]; exact this.symm
    obtain ⟨T, hT⟩ : ∃ T : Matrix β β F, T.det = P.det := ⟨diagonal (Pi.mulSingle (Classical.arbitrary β) P.det), by simp⟩
    have c (X : Matrix (α ⊕ β) α F) : Q * (P * X) = X := by rw [← Matrix.mul_assoc, PQ, Matrix.one_mul]
    refine ⟨fromCols (0 : Matrix β α F) T * Q, by simp [Matrix.mul_assoc, c, fromCols_mul_fromRows], fun R _ f H => ?_, fun R _ f L => ?_⟩
    · have : f P.det * (Q.map f).det = 1 := by rw [← f.mapMatrix_apply, ← f.map_det, ← _root_.map_mul, mul_comm, ← det_mul, PQ]; simp
      rw [← _root_.one_mul (det _), ← this, _root_.mul_assoc, ← det_mul, mul_fromCols, ← Matrix.map_mul, c, Matrix.map_mul, Matrix.mul_assoc,
        ← fromRows_toRows (Q.map f * H), fromRows_map, fromCols_map, fromCols_mul_fromRows, fromCols_fromRows_eq_fromBlocks, ← hT, f.map_det]
      simp
    · refine mul_right_cancel₀ ((map_ne_zero f).2 (det_ne_zero_of_left_inverse PQ)) ?_
      conv_lhs => rw [f.map_det, ← det_mul, f.mapMatrix_apply, fromRows_mul, ← Matrix.map_mul, Matrix.mul_assoc, PQ, Matrix.mul_one]
      rw [Matrix.map_mul, ← Matrix.mul_assoc, ← fromCols_toCols (L * P.map f), fromRows_map, fromCols_mul_fromRows, fromCols_map,
        fromRows_fromCols_eq_fromBlocks, ← hT, f.map_det]
      simp
  obtain ⟨v, hv, v0⟩ : ∃ v, E *ᵥ v = 0 ∧ v ≠ 0 := by simpa using mt (injective_iff_map_eq_zero _).2 inj
  refine ⟨0, by simp, fun R _ f H => ?_, fun R _ f L => ?_⟩
  · rw [det_eq_zero_of_row_eq_zero (Classical.arbitrary β) (by simp)]
    have : E.map f *ᵥ f ∘ v = 0 := funext fun i => by rw [← f.map_mulVec, hv]; simp
    exact exists_mulVec_eq_zero_iff.1 ⟨Sum.elim (f ∘ v) 0, fun h => v0 (funext fun i => by simpa using congrFun h (.inl i)), by simp [this]⟩
  · rw [det_eq_zero_of_row_eq_zero (.inr (Classical.arbitrary β) : α ⊕ β) (by simp)]
    have : E.map f *ᵥ f ∘ v = 0 := funext fun i => by rw [← f.map_mulVec, hv]; simp
    exact (exists_mulVec_eq_zero_iff.1 ⟨f ∘ v, fun h => v0 (funext fun i => by simpa using congrFun h i), by
      rw [← mulVec_mulVec, this, mulVec_zero]⟩).symm

structure IsStar (L : Matrix α (α ⊕ β) F) (H : Matrix (α ⊕ β) β F) : Prop where
  zero : L * H = 0
  cols : ∀ E, (L * E).det = (fromCols E H).det
  rows : ∀ (R : Type) [Field R] (f : F →+* R) C, (fromRows (L.map f) C).det = (C * H.map f).det

theorem star_rows [Nonempty β] (L : Matrix α (α ⊕ β) F) : ∃ H, IsStar L H := by
  obtain ⟨C, a, b, c⟩ := star Lᵀ
  refine ⟨Cᵀ, by simpa using congrArg transpose a, fun E => ?_, fun R _ f X => ?_⟩
  · rw [← det_transpose, transpose_mul, ← det_transpose (fromCols _ _), transpose_fromCols]; exact (c F (.id F) Eᵀ).symm
  · rw [← det_transpose, transpose_fromRows, ← det_transpose (X * _), transpose_mul]; exact b R f Xᵀ

theorem star_cols [Nonempty α] (H : Matrix (α ⊕ β) β F) : ∃ L, IsStar L H := by
  obtain ⟨C, a, b, c⟩ := star (H.submatrix Sum.swap id)
  refine ⟨C.submatrix id Sum.swap, ?_, fun E => ?_, fun R _ f X => ?_⟩
  · rw [← a]; ext; simp [mul_apply, add_comm]
  · rw [← det_submatrix_equiv_self (Equiv.sumComm β α)]
    convert (b F (.id F) (E.submatrix Sum.swap id)).symm using 2
    · ext; simp [mul_apply, add_comm]
    · ext i (j | j) <;> rfl
  · rw [← det_submatrix_equiv_self (Equiv.sumComm β α)]
    convert c R f (X.submatrix id Sum.swap) using 2
    · ext (i | i) (j | j) <;> rfl
    · ext; simp [mul_apply, add_comm]

variable (α β) in
@[simps] def ix : Option α ⊕ β ≃ Option (α ⊕ β) :=
  ⟨Sum.elim (Option.map .inl) (some ∘ .inr), Option.elim' (.inl none) (Sum.map some id), by rintro ((_ | _) | _) <;> rfl, by rintro (_ | _ | _) <;> rfl⟩

abbrev cat {X : Type} (g : Option α → X) (c : β → X) : Option (α ⊕ β) → X := Option.elim' (g none) (Sum.elim (fun j => g (some j)) c)

abbrev mn (h : α → G → R) (g : α → G) : R := (Matrix.of fun i j => h j (g i)).det

open C.Gal in
abbrev pl (c : α → G →₀ R) (h : α → G → R) : R := (Matrix.of fun i j => val (c i) (h j)).det

structure Vol (Z : (G → F) → Prop) (d : (Option (α ⊕ β) → G) → F) where
  U : G → Option α ⊕ β → F
  mem : ∀ h, Z h ↔ ∃ v, ∀ g, h g = U g ⬝ᵥ v
  surj : Surjective (Finsupp.linearCombination F U)
  det : ∀ g, d g = (Matrix.of fun i => U (g (ix α β i))).det

theorem vol_of_pres {Z : (G → F) → Prop} {d : (Option (α ⊕ β) → G) → F} (x : Unit ⊕ (Option α ⊕ β) → G) (r : Unit ⊕ (Option α ⊕ β) → F)
    (u : G → Unit ⊕ (Option α ⊕ β) → F) (r0 : ∃ i, r i ≠ 0) (one : ∀ i, u (x i) = Pi.single i 1)
    (hZ : ∀ h, Z h ↔ r ⬝ᵥ h ∘ x = 0 ∧ ∀ g, h g = u g ⬝ᵥ h ∘ x)
    (hd : ∀ g, d g = (fromRows (.of fun _ => r) (.of fun i => u (g (ix α β i)))).det) : Nonempty (Vol Z d) := by
  obtain ⟨H, S⟩ := star_rows (Matrix.of fun _ : Unit => r)
  obtain ⟨i, hi⟩ := r0
  let E : Matrix (Unit ⊕ (Option α ⊕ β)) Unit F := .of fun j _ => if j = i then 1 else 0
  have un : IsUnit (fromCols E H) := by rw [isUnit_iff_isUnit_det, ← S.cols]; simpa [E, mul_apply] using hi
  have z (v) : r ⬝ᵥ H *ᵥ v = 0 := by rw [dotProduct_mulVec, show r ᵥ* H = 0 from congrFun S.zero (), zero_dotProduct]
  refine ⟨fun g => u g ᵥ* H, fun h => (hZ h).trans ⟨fun ⟨a, b⟩ => ?_, fun ⟨v, e⟩ => ?_⟩, fun v => ?_, fun g => (hd g).trans (S.rows F (.id F) _)⟩
  · obtain ⟨v, e⟩ := mulVec_surjective_iff_isUnit.2 un (h ∘ x)
    rw [fromCols_mulVec] at e
    rw [← e, dotProduct_add, z] at a
    have : v ∘ Sum.inl = 0 := funext fun _ => by simpa [E, dotProduct, mulVec, hi] using a
    exact ⟨v ∘ .inr, fun g => by rw [b, ← e, this, mulVec_zero, zero_add, dotProduct_mulVec]⟩
  · simp only [← dotProduct_mulVec] at e
    rw [show h ∘ x = H *ᵥ v from funext fun i => by simp [e, one]]; exact ⟨z v, e⟩
  · obtain ⟨c, e⟩ := vecMul_surjective_iff_isUnit.2 un (Sum.elim 0 v)
    refine ⟨∑ i, .single (x i) (c i), funext fun j => Eq.trans ?_ (congrFun e (.inr j))⟩
    simp [one]; simp [vecMul, dotProduct]

namespace Vol
open C.Gal
variable {R : Type} [Field R] {Z : (G → F) → Prop} {d : (Option (α ⊕ β) → G) → F} (V : Vol Z d) (f : F →+* R)
  {γ : Type} [Fintype γ] [DecidableEq γ] {e : Option α → G → F} {h : β → G → F}

def fn (H : Matrix (Option α ⊕ β) γ F) (j : γ) (g : G) : F := V.U g ⬝ᵥ (H · j)

def co (c : γ → G →₀ R) : Matrix γ (Option α ⊕ β) R := .of fun i => Finsupp.linearCombination R (fun g => f ∘ V.U g) (c i)

theorem fn_mem (H : Matrix _ γ F) (j) : Z (V.fn H j) := (V.mem _).2 ⟨_, fun _ => rfl⟩

theorem exists_fn {h : γ → G → F} (hh : ∀ j, Z (h j)) : ∃ H, h = V.fn H := by
  choose v e using fun j => (V.mem _).1 (hh j)
  exact ⟨.of fun i j => v j i, funext₂ e⟩

theorem exists_co (X : Matrix γ _ F) : ∃ c, V.co (.id F) c = X := V.surj.comp_left X

theorem val_fn {δ : Type} (c : δ → G →₀ R) (H : Matrix _ γ F) (i j) : val (c i) (fun g => f (V.fn H j g)) = (V.co f c * H.map f) i j := by
  simp only [val, co, fn, Finsupp.linearCombination_apply, Finsupp.sum, mul_apply, of_apply, Finset.sum_apply, Finset.sum_mul, dotProduct, map_sum, Finset.smul_sum]
  rw [Finset.sum_comm]; simp [_root_.mul_assoc]

theorem pl_fn_eq_det (c) (H : Matrix _ γ F) : pl c (fun j g => f (V.fn H j g)) = (V.co f c * H.map f).det :=
  congrArg Matrix.det (Matrix.ext (V.val_fn f c H))

theorem app_eq (l : Option α → G →₀ R) (c) : app (fun g => f (d g)) (cat l c) = (fromRows (V.co f l) (V.co f c)).det := by
  simp only [V.det, f.map_det]
  have e : fromRows (V.co f l) (V.co f c) = V.co f fun i => cat l c (ix α β i) := by ext ((_ | _) | _) j <;> rfl
  rw [e]
  exact app_multilinear ((detRowAlternating (n := Option α ⊕ β) (R := R)).toMultilinearMap.domDomCongr (ix α β)) (fun g => f ∘ V.U g) (cat l c)

theorem app_pt (g : Option α → G) (c) :
    app (fun g => f (d g)) (cat (fun i => .single (g i) 1) c) = (fromRows ((Matrix.of (V.U ∘ g)).map f) (V.co f c)).det := by
  rw [V.app_eq]; congr 2; ext; simp [co]

theorem wedge_fn (E H g) : mn (cat (V.fn E) (V.fn H)) g = (fromCols E H).det * d g := by
  rw [V.det, mul_comm, ← det_mul, mn, ← det_submatrix_equiv_self (ix α β)]
  congr 1; ext i ((_ | _) | _) <;> rfl

theorem ext_pt (Φ Ψ : MultilinearMap R (fun _ : γ => Option α ⊕ β → R) R) (H : ∀ g : γ → G, (Φ fun i => f ∘ V.U (g i)) = Ψ fun i => f ∘ V.U (g i))
    (L : γ → _ → F) : (Φ fun i => f ∘ L i) = Ψ fun i => f ∘ L i := by
  obtain ⟨c, rfl⟩ := V.surj.comp_left L
  have := congrArg (app · fun i => (c i).mapRange f f.map_zero) (funext H)
  simp only [app_multilinear _ fun g => f ∘ V.U g] at this
  have e (c : G →₀ F) : Finsupp.linearCombination R (fun g => f ∘ V.U g) (c.mapRange f f.map_zero) = f ∘ Finsupp.linearCombination F V.U c := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    ext; simp [Finsupp.linearCombination_apply, Finsupp.sum]
  simpa only [e, Function.comp_apply] using this

include V

theorem exists_ne : ∃ g, d g ≠ 0 := by
  by_contra! H
  have : (1 : Matrix (Option α ⊕ β) (Option α ⊕ β) F).det = 0 :=
    V.ext_pt (.id F) detRowAlternating.toMultilinearMap 0 (fun g => by
      have := H (g ∘ (ix α β).symm)
      simp only [V.det, Function.comp_apply, Equiv.symm_apply_apply] at this
      exact this) (1 : Matrix (Option α ⊕ β) (Option α ⊕ β) F)
  simp at this

theorem wedge_iff (E H x) : (∀ g, mn (cat (V.fn E) (V.fn H)) g = x * d g) ↔ x = (fromCols E H).det := by
  obtain ⟨g, hg⟩ := V.exists_ne
  simp only [V.wedge_fn]
  exact ⟨fun h => (mul_right_cancel₀ hg (h g)).symm, fun h _ => h ▸ rfl⟩

theorem existsUnique (he : ∀ j, Z (e j)) (hh : ∀ j, Z (h j)) : ∃! x, ∀ g, mn (cat e h) g = x * d g := by
  obtain ⟨E, rfl⟩ := V.exists_fn he
  obtain ⟨H, rfl⟩ := V.exists_fn hh
  simp only [V.wedge_iff]; exact existsUnique_eq

variable [Nonempty β]

theorem dagger_iff (he : ∀ j, Z (e j)) (w v : R) (c : β → G →₀ R) :
    (∀ g : Option α → G, w * app (fun g => f (d g)) (cat (fun i => .single (g i) 1) c) = v * f (mn e g)) ↔
      ∀ (h : β → G → F) x, (∀ j, Z (h j)) → (∀ g, mn (cat e h) g = x * d g) → w * pl c (fun j g => f (h j g)) = v * f x := by
  obtain ⟨E, rfl⟩ := V.exists_fn he
  simp only [V.app_pt]
  refine ⟨fun K h x hh hx => ?_, fun K g => ?_⟩
  · obtain ⟨H, rfl⟩ := V.exists_fn hh
    obtain ⟨L, S⟩ := star_cols H
    rw [(V.wedge_iff _ _ _).1 hx, V.pl_fn_eq_det, ← S.cols, ← S.rows, f.map_det, f.mapMatrix_apply, Matrix.map_mul]
    let ev : MultilinearMap R (fun _ : β => Option α ⊕ β → R) R →ₗ[R] R := ⟨⟨fun Φ => Φ (V.co f c), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    exact V.ext_pt f (w • ev.compMultilinearMap (detRowAlternating (n := Option α ⊕ β) (R := R)).toMultilinearMap.currySum)
      (v • (detRowAlternating.compLinearMap (E.map f).vecMulLinear).toMultilinearMap) (fun g => (K g).trans (by
        change v * f (Matrix.of (V.U ∘ g) * E).det = _
        rw [f.map_det, f.mapMatrix_apply, Matrix.map_mul]; rfl)) L
  · obtain ⟨H, S⟩ := star_rows (Matrix.of (V.U ∘ g))
    rw [S.rows, ← V.pl_fn_eq_det, K _ _ (V.fn_mem H) (V.wedge_fn E H), ← S.cols]; rfl

theorem exists_dagger (he : ∀ j, Z (e j)) : ∃ c : β → G →₀ F, (∀ i j, val (c i) (e j) = 0) ∧
    ∀ (h : β → G → F) x, (∀ j, Z (h j)) → (∀ g, mn (cat e h) g = x * d g) → pl c h = x := by
  obtain ⟨E, rfl⟩ := V.exists_fn he
  obtain ⟨X, a, b, -⟩ := star E
  obtain ⟨c, rfl⟩ := V.exists_co X
  refine ⟨c, fun i j => (V.val_fn (.id F) c E i j).trans (congrFun₂ a i j), fun h x hh hx => ?_⟩
  obtain ⟨H, rfl⟩ := V.exists_fn hh
  exact (V.pl_fn_eq_det (.id F) c H).trans (((V.wedge_iff _ _ _).1 hx).trans (b F (.id F) H)).symm

theorem of_kills (he : ∀ j, Z (e j)) {c : β → G →₀ F} (hc : ∀ i j, val (c i) (e j) = 0) (hh : ∀ j, Z (h j)) {x}
    (hx : ∀ g, mn (cat e h) g = x * d g) (g) : mn e g * pl c h = app d (cat (fun i => .single (g i) 1) c) * x := by
  obtain ⟨E, rfl⟩ := V.exists_fn he
  obtain ⟨H, rfl⟩ := V.exists_fn hh
  have : V.co (.id F) c * E = 0 := Matrix.ext fun i j => (V.val_fn (.id F) c E i j).symm.trans (hc i j)
  rw [(V.wedge_iff _ _ _).1 hx, show app d _ = _ from V.app_pt (.id F) g c, ← det_mul, fromRows_mul_fromCols, this, det_fromBlocks_zero₂₁,
    show pl c (V.fn H) = _ from V.pl_fn_eq_det (.id F) c H]
  rfl

theorem exists_contr (g : Option α → G) : ∃ h : β → G → F, (∀ j, Z (h j)) ∧ ∀ c, app d (cat (fun i => .single (g i) 1) c) = pl c h := by
  obtain ⟨H, S⟩ := star_rows (Matrix.of (V.U ∘ g))
  exact ⟨_, V.fn_mem H, fun c => (V.app_pt (.id F) g c).trans ((S.rows _ _ _).trans (V.pl_fn_eq_det (.id F) c H).symm)⟩

theorem exists_contr' (c : β → G →₀ F) : ∃ e : Option α → G → F, (∀ j, Z (e j)) ∧ ∀ g, app d (cat (fun i => .single (g i) 1) c) = mn e g := by
  obtain ⟨L, S⟩ := star_cols (V.co (.id F) c)ᵀ
  refine ⟨_, V.fn_mem Lᵀ, fun g => (V.app_pt (.id F) g c).trans ?_⟩
  rw [← det_transpose, transpose_fromRows, ← S.cols, ← det_transpose, transpose_mul]; rfl

theorem app_eq_zero {b : G → F} (hb : Z b) (b0 : b ≠ 0) {g : Option α → G} (hg : ∀ i, b (g i) = 0) {c : β → G →₀ F}
    (hc : ∀ i, val (c i) b = 0) : app d (cat (fun i => .single (g i) 1) c) = 0 := by
  obtain ⟨v, e⟩ := (V.mem _).1 hb
  obtain rfl := funext e
  refine (V.app_pt (.id F) g c).trans (exists_mulVec_eq_zero_iff.1 ⟨v, fun h => b0 (by ext; simp [h]), funext (Sum.rec hg fun i => ?_)⟩)
  exact (V.val_fn (.id F) c (.of fun i (_ : Unit) => v i) i ()).symm.trans (hc i)

end Vol
end ArtinSoluble.L.CharacterCase.CocycleWedge
