import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Presentations
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Gal.Mx
open ArtinSoluble IsLocalRing Matrix
variable {A R M I I' ι l m n m' n' : Type} [CommRing A] [CommRing R] [Algebra A R] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [AddCommGroup M] [Module R M] {F : Families A R I ι} {F' : Families A R I' ι}

theorem unit_regular {k : Type} [Field k] (φ : Matrix n n k) : ∃ w : (Matrix n n k)ˣ, φ * w * φ = φ := by
  classical
  obtain ⟨L, L', D, rfl⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec φ
  have K (L : List (TransvectionStruct n k)) : IsUnit (L.map TransvectionStruct.toMatrix).prod := by simp [isUnit_iff_isUnit_det]
  obtain ⟨a, ha⟩ := K L
  obtain ⟨b, hb⟩ := K L'
  obtain ⟨w, hw⟩ : IsUnit (diagonal fun i => if D i = 0 then 1 else (D i)⁻¹) :=
    isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => by split_ifs <;> simp [*])
  have : diagonal D * w * diagonal D = diagonal D := by
    rw [hw, diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp [*]
  refine ⟨b⁻¹ * w * a⁻¹, ?_⟩
  conv_rhs => rw [← this]
  simp only [← ha, ← hb, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, Units.inv_mul_cancel_left]

theorem stable_range [IsLocalRing R] (φ ψ : Matrix n n R) : ∃ T, IsUnit (φ + T * (1 - ψ * φ)) := by
  have K {X : Type} [Ring X] (φ ψ : X) (h : ∃ w : Xˣ, φ * w * φ = φ) : ∃ T, IsUnit (φ + T * (1 - ψ * φ)) := by
    obtain ⟨w, h⟩ := h
    have nil : IsNilpotent ((1 - w * φ) * ψ * φ) := ⟨2, by
      trans (1 - w * φ) * ψ * (φ - φ * w * φ) * ψ * φ
      · noncomm_ring
      · simp [h]⟩
    refine ⟨↑w⁻¹ * (1 - w * φ), (Units.isUnit_units_mul w _).1 ?_⟩
    rw [mul_add, mul_assoc, Units.mul_inv_cancel_left]
    convert nil.isUnit_one_sub using 1; noncomm_ring
  let f := (residue R).mapMatrix (m := n)
  obtain ⟨T, h⟩ := K (f φ) (f ψ) (unit_regular _)
  obtain ⟨T, rfl⟩ : ∃ T', f T' = T := ⟨T.map (Function.surjInv residue_surjective), by ext; exact Function.surjInv_eq residue_surjective _⟩
  refine ⟨T, ?_⟩
  rwa [isUnit_iff_isUnit_det, ← isUnit_map_iff (residue R), RingHom.map_det, ← isUnit_iff_isUnit_det, _root_.map_add, _root_.map_mul,
    _root_.map_sub, _root_.map_one, _root_.map_mul]

theorem moduleMulVec_zero₂ (D : Matrix l n R) : mvec D (0 : n → M) = 0 := (matVecLin M D).map_zero
theorem add_moduleMulVec₂ (B D : Matrix l n R) (x : n → M) : mvec (B + D) x = mvec B x + mvec D x := by
  ext; simp [mvec, add_smul, Finset.sum_add_distrib]
theorem mvec_sub_matrix (B D : Matrix l n R) (x : n → M) : mvec (B - D) x = mvec B x - mvec D x := by ext; simp [mvec, sub_smul]
theorem mvec_bijective_of_isUnit {V : Matrix n n R} (h : IsUnit V) : Function.Bijective (mvec (M := M) V) := by
  obtain ⟨V, rfl⟩ := h
  exact Function.bijective_iff_has_inverse.2 ⟨mvec V⁻¹.val, fun x => by rw [← matVec_mul, Units.inv_mul, matVec_one],
    fun x => by rw [← matVec_mul, Units.mul_inv, matVec_one]⟩

theorem transfer {B : Matrix m' m R} {D : Matrix n' n R} (P : Matrix n m R) (h : ∃ u, Presents F D u)
    (H : ∀ (M : Type) [AddCommGroup M] [Module R M], Set.BijOn (mvec P) {x : m → M | mvec B x = 0} {x | mvec D x = 0}) :
    ∃ u, Presents F B u :=
  let ⟨u, h⟩ := h; ⟨fun t => u t * P, fun M _ _ _ _ => by simp only [matVec_mul]; exact (h M).comp (H M)⟩

variable (n) in
theorem pad {B : Matrix m m R} : (∃ u, Presents F (fromBlocks B 0 0 (1 : Matrix n n R)) u) ↔ ∃ u, Presents F B u := by
  have K (M : Type) [AddCommGroup M] [Module R M] (x : m ⊕ n → M) :
      mvec (fromBlocks B 0 0 (1 : Matrix n n R)) x = 0 ↔ mvec B (x ∘ .inl) = 0 ∧ x ∘ .inr = 0 := by
    simp [funext_iff, mvec, one_apply]
  refine ⟨fun h => transfer (fromRows 1 0) h fun M _ _ => ?_, fun h => transfer (fromCols 1 0) h fun M _ _ => ?_⟩
  · rw [show mvec (M := M) (fromRows 1 0 : Matrix (m ⊕ n) m R) = fun x : m → M => Sum.elim x (0 : n → M) by ext x (i | i) <;> simp [mvec, one_apply]]
    simp only [K]
    exact ⟨fun x h => ⟨h, rfl⟩, fun x _ y _ e => congrArg (· ∘ Sum.inl) e, fun x h => ⟨_, h.1, by simp [← h.2]⟩⟩
  · rw [show mvec (M := M) (fromCols 1 0 : Matrix m (m ⊕ n) R) = (· ∘ .inl) by ext x i; simp [mvec, one_apply]]
    simp only [K]
    exact ⟨fun x h => h.1, fun x a y b e => funext (Sum.rec (congrFun e) (congrFun (a.2.trans b.2.symm))),
      fun x h => ⟨Sum.elim x 0, ⟨h, rfl⟩, rfl⟩⟩

theorem yoneda {B D : Matrix n n R} {u u'} (h : Presents F B u) (h' : Presents F D u') : ∃ φ : Matrix n n R,
    ∀ {M : Type} [AddCommGroup M] [Module R M] {z : n → M}, mvec B z = 0 →
      mvec D (mvec φ z) = 0 ∧ (fun t => mvec (u' t) (mvec φ z)) = fun t => mvec (u t) z := by
  obtain ⟨x, a, b⟩ := (h' (RowCoker B)).surjOn ((h _).mapsTo (RowCoker.rel B))
  obtain ⟨φ, rfl⟩ : ∃ φ : Matrix n n R, mvec φ (RowCoker.gen B) = x := by
    choose φ e using fun i => Submodule.mkQ_surjective _ (x i)
    exact ⟨.of φ, funext fun i => (RowCoker.matVec_gen ..).trans (e i)⟩
  refine ⟨φ, fun {M} _ _ z hz => ?_⟩
  obtain ⟨f, -, rfl⟩ := (RowCoker.bijOn M B).surjOn hz
  exact ⟨funext fun i => by simpa [map_matVec] using congrArg f (congrFun a i),
    funext₂ fun t i => by simpa [map_matVec] using congrArg f (congrFun₂ b t i)⟩

theorem exists_mul {B C : Matrix n n R} (h : mvec C (RowCoker.gen B) = 0) : ∃ φ : Matrix n n R, φ * B = C := by
  choose φ e using fun i => (Submodule.mem_span_range_iff_exists_fun R).1
    ((Submodule.Quotient.mk_eq_zero _).1 ((RowCoker.matVec_gen B C i).symm.trans (congrFun h i)))
  exact ⟨.of φ, by ext i j; simpa [mul_apply] using congrFun (e i) j⟩

variable [IsLocalRing R]

theorem equivalent {B D : Matrix n n R} {u u'} (h : Presents F B u) (h' : Presents F D u') :
    ∃ U V, IsUnit U ∧ IsUnit V ∧ B = U * (D * V) := by
  obtain ⟨φ, a⟩ := yoneda h h'
  obtain ⟨ψ, b⟩ := yoneda h' h
  obtain ⟨T, hV⟩ := stable_range φ ψ
  have K (M : Type) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M] {z : n → M} (hz : mvec B z = 0) :
      mvec (φ + T * (1 - ψ * φ)) z = mvec φ z := by
    simp [add_moduleMulVec₂, matVec_mul, mvec_sub_matrix, moduleMulVec_zero₂, (h M).injOn (b (a hz).1).1 hz ((b (a hz).1).2.trans (a hz).2)]
  generalize φ + T * (1 - ψ * φ) = V at hV K
  obtain ⟨X, hX⟩ := exists_mul (B := B) (C := D * V) (by rw [matVec_mul, K _ (RowCoker.rel B), (a (RowCoker.rel B)).1])
  obtain ⟨Y, hY⟩ := exists_mul (B := D * V) (C := B) (by
    have hz := RowCoker.rel (D * V)
    rw [matVec_mul] at hz
    have := (mvec_bijective_of_isUnit hV).1 ((K _ (b hz).1).trans ((h' _).injOn (a (b hz).1).1 hz ((a (b hz).1).2.trans (b hz).2)))
    rw [← this, (b hz).1])
  obtain ⟨T, hU⟩ := stable_range Y X
  exact ⟨_, V, hU, hV, by simp [add_mul, mul_assoc, sub_mul, hX, hY]⟩

theorem presents_transpose {B : Matrix m m R} {D : Matrix n n R} {u u₁ u'} (h : Presents F B u) (h₁ : Presents F D u₁)
    (h' : Presents F' Dᵀ u') : ∃ u, Presents F' Bᵀ u := by
  obtain ⟨u, h⟩ := (pad n).2 ⟨_, h⟩
  obtain ⟨u₁, h₁⟩ := (pad m).2 ⟨_, h₁⟩
  obtain ⟨u', h'⟩ := (pad m).2 ⟨_, h'⟩
  obtain ⟨U, V, hU, hV, e⟩ := equivalent h (h₁.reindex (.sumComm m n) (.sumComm m n))
  refine (pad n).1 (transfer Uᵀ ⟨_, h'.reindex (.sumComm m n) (.sumComm m n)⟩ fun M _ _ => ?_)
  replace e := congrArg transpose e
  simp only [transpose_mul, transpose_submatrix, fromBlocks_transpose, transpose_zero, transpose_one] at e
  simp only [e, matVec_mul, (mvec_bijective_of_isUnit (M := M) ((isUnit_transpose _).2 hV)).1.eq_iff' (moduleMulVec_zero₂ _)]
  exact (Equiv.ofBijective _ (mvec_bijective_of_isUnit (M := M) ((isUnit_transpose _).2 hU))).bijOn fun _ => .rfl

end ArtinAllFields.Gal.Mx
