import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.ProductModel.CurveFunctions
import Gln.GaussianModel.Ramanujan.Variety.Dimension.TensorPrimes

namespace ArthurParameters.Spectator.Curve

open Function Filter Round Module
open scoped nonZeroDivisors TensorProduct

noncomputable section

variable {k : Type} [Field k] {p q κ r : ℕ} (C : Curve k p q κ r) {j m : ℤ} {W : Submodule k C.O}

def A : Type := C.O ⊗[k] Herm k q

instance : CommRing C.A := inferInstanceAs (CommRing (C.O ⊗[k] Herm k q))
instance : Algebra k C.A := inferInstanceAs (Algebra k (C.O ⊗[k] Herm k q))

def equiv : C.O ⊗[k] Herm k q ≃ₐ[k] C.A := .refl

def fst : C.O →ₐ[k] C.A := C.equiv.toAlgHom.comp Algebra.TensorProduct.includeLeft
def snd : Herm k q →ₐ[k] C.A := C.equiv.toAlgHom.comp Algebra.TensorProduct.includeRight

@[simp] theorem equiv_tmul (f g) : C.equiv (f ⊗ₜ g) = C.fst f * C.snd g := by simp [fst, snd, ← map_mul]

@[elab_as_elim] theorem induction {P : C.A → Prop} (x) (mul : ∀ f g, P (C.fst f * C.snd g)) (add : ∀ x z, P x → P z → P (x + z)) : P x := by
  obtain ⟨x, rfl⟩ := C.equiv.surjective x
  induction x using TensorProduct.inductionOn <;> simp [*]

def coeffs : C.A ≃ₗ[k] (ℕ × Fin (q + 1) →₀ C.O) := C.equiv.symm.toLinearEquiv ≪≫ₗ ((Herm.basis k q).baseChange C.O).repr.restrictScalars k

@[simp] theorem coeffs_mul (f g i) : C.coeffs (C.fst f * C.snd g) i = (Herm.basis k q).repr g i • f := by
  rw [← equiv_tmul]; simp [coeffs, -equiv_tmul]

theorem coeffs_fst (f x i) : C.coeffs (C.fst f * x) i = f * C.coeffs x i :=
  C.induction x (fun _ _ => by rw [← mul_assoc, ← map_mul, coeffs_mul]; simp) (by simp +contextual [mul_add])

theorem coeffs_y (x) (i : ℕ × Fin (q + 1)) : C.coeffs (C.snd (Herm.y k q) * x) (i.1 + 1, i.2) = C.coeffs x i :=
  C.induction x (fun _ _ => by rw [mul_left_comm, ← map_mul, coeffs_mul, coeffs_mul, Herm.repr_y_mul]) (by simp +contextual [mul_add])

theorem eq_zero_iff {x : C.A} : x = 0 ↔ ∀ i, C.coeffs x i = 0 := C.coeffs.map_eq_zero_iff.symm.trans Finsupp.ext_iff

def box (W : Submodule k C.O) (m : ℤ) : Submodule k C.A := (Submodule.map₂ (TensorProduct.mk k _ _) W (Herm.F k q m)).map C.equiv.toLinearEquiv.toLinearMap

variable {C}

theorem mul_box {f g} (a : f ∈ W) (b : g ∈ Herm.F k q m) : C.fst f * C.snd g ∈ C.box W m := ⟨_, Submodule.apply_mem_map₂ _ a b, C.equiv_tmul f g⟩

@[elab_as_elim] theorem box_induction {P : C.A → Prop} {x} (h : x ∈ C.box W m) (mul : ∀ f ∈ W, ∀ g ∈ Herm.F k q m, P (C.fst f * C.snd g))
    (add : ∀ x z, P x → P z → P (x + z)) : P x := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨x, rfl⟩ := (TensorProduct.range_mapIncl ..).ge hx
  clear hx
  induction x using TensorProduct.inductionOn <;> simp_all

theorem box_large [NeZero q] (l : q ≤ m) {x} (h : x ∈ C.box W (m + 1)) : ∃ z ∈ C.box W m, x - C.snd (Herm.y k q) * z ∈ C.box W m :=
  box_induction h (fun f hf _ h => let ⟨_, a, b⟩ := Herm.large l h; ⟨_, mul_box hf a, by simpa [mul_sub, mul_left_comm] using mul_box hf b⟩)
    fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, add_mem a c, by convert add_mem b d using 1; ring⟩

theorem finrank_box : finrank k (C.box W m) = finrank k W * finrank k (Herm.F k q m) := by
  rw [box, LinearEquiv.finrank_map_eq, ← finrank_tensorProduct (S := k), ← LinearMap.finrank_range_of_inj (Flat.tensorProduct_mapIncl_injective_of_left W _),
    TensorProduct.range_mapIncl]

theorem box_zero : C.box W 0 = W.map C.fst.toLinearMap := by
  refine le_antisymm (fun x h => box_induction h (fun f hf _ hg => ?_) fun _ _ => add_mem) fun _ ⟨f, h, e⟩ => by simpa [← e] using mul_box h (Herm.one_mem le_rfl)
  exact Herm.F_le (W := (W.map C.fst.toLinearMap).comap (.mulLeft k (C.fst f) ∘ₗ C.snd.toLinearMap))
    (fun a b l => ⟨f, hf, by simp [show a = 0 ∧ b = 0 by omega]⟩) hg

theorem mem_box [NeZero q] {x} : x ∈ C.box W m ↔ ∀ i, C.coeffs x i ∈ W ∧ (m < i.2.1 + i.1 → C.coeffs x i = 0) := by
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · refine box_induction h (fun f a g b => ?_) (by simp +contextual [add_mem])
    rw [coeffs_mul]
    exact ⟨W.smul_mem _ a, fun l => smul_eq_zero_of_left (not_not.1 (mt (Herm.mem_F.1 b i) l.not_ge)) f⟩
  rw [show x = (C.coeffs x).sum fun i f => C.fst f * C.snd (Herm.basis k q i) from C.coeffs.injective (by ext; simp +contextual [map_finsuppSum, Finsupp.single_apply])]
  exact sum_mem fun i n => mul_box (h i).1 (Herm.basis_apply (k := k) i ▸ Herm.monomial_mem (not_lt.1 (mt (h i).2 (by simpa using n))))

theorem part_domain [IsAlgClosed k] (l : 2 ≤ q) {s} {x z : C.A} (e : C.fst (C.ε s) * (x * z) = 0) : C.fst (C.ε s) * x = 0 ∨ C.fst (C.ε s) * z = 0 := by
  have := Herm.isDomain (k := k) l
  have := RamanujanBound.Dim.isDomain_tensor k (C.O ⧸ C.ideal s) (Herm k q)
  obtain ⟨ψ, h⟩ : ∃ ψ : C.A →ₐ[k] (C.O ⧸ C.ideal s) ⊗[k] Herm k q, ∀ f g, ψ (C.equiv (f ⊗ₜ g)) = Ideal.Quotient.mk _ f ⊗ₜ g :=
    ⟨(Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k _) (.id k _)).comp C.equiv.symm.toAlgHom, fun _ _ => rfl⟩
  simp only [equiv_tmul] at h
  have c (x i) : ((Herm.basis k q).baseChange (C.O ⧸ C.ideal s)).repr (ψ x) i = Ideal.Quotient.mkₐ k _ (C.coeffs x i) :=
    C.induction x (fun f g => by rw [h, coeffs_mul, map_smul]; simp) (by simp +contextual)
  have zero (x) : C.fst (C.ε s) * x = 0 ↔ ψ x = 0 := by
    simp [eq_zero_iff, coeffs_fst, ((Herm.basis k q).baseChange (C.O ⧸ C.ideal s)).ext_elem_iff, c, mk_eq_zero]
  simpa [zero] using e

variable (C)

def K : Type := FractionRing C.A

instance : CommRing C.K := inferInstanceAs (CommRing (FractionRing C.A))
instance : Algebra k C.K := inferInstanceAs (Algebra k (FractionRing C.A))

def emb : C.A →ₐ[k] C.K := IsScalarTower.toAlgHom k C.A (FractionRing C.A)

theorem emb_injective : Injective C.emb := IsFractionRing.injective C.A (FractionRing C.A)

theorem isUnit_emb {s : C.A} (h : ∀ x, s * x = 0 → x = 0) : IsUnit (C.emb s) :=
  IsLocalization.map_units (M := C.A⁰) (FractionRing C.A) ⟨s, mem_nonZeroDivisors_iff_left.2 h⟩

theorem exists_frac (x : C.K) : ∃ a s, IsUnit (C.emb s) ∧ x * C.emb s = C.emb a :=
  let ⟨a, e⟩ := IsLocalization.surj C.A⁰ (S := FractionRing C.A) x; ⟨_, _, IsLocalization.map_units (FractionRing C.A) a.2, e⟩

theorem exists_extend (f : C.A →+* C.K) (h : ∀ s, IsUnit (C.emb s) → IsUnit (f s)) : ∃ F : C.K →+* C.K, ∀ a, F (C.emb a) = f a :=
  ⟨IsLocalization.lift (M := C.A⁰) (S := FractionRing C.A) fun s => h s (IsLocalization.map_units (FractionRing C.A) s), IsLocalization.lift_eq (S := FractionRing C.A) _⟩

theorem hom_ext {F G : C.K →+* C.K} (h : ∀ a, F (C.emb a) = G (C.emb a)) : F = G := IsLocalization.ringHom_ext C.A⁰ (S := FractionRing C.A) (RingHom.ext h)

attribute [irreducible] emb

@[simp] theorem emb_eq_zero {x} : C.emb x = 0 ↔ x = 0 := map_eq_zero_iff _ C.emb_injective

@[simp] theorem emb_mem {V : Submodule k C.A} {x} : C.emb x ∈ V.map C.emb.toLinearMap ↔ x ∈ V := C.emb_injective.mem_set_image

theorem isUnit_fst {f} (h : f ∈ C.O⁰) : IsUnit (C.emb (C.fst f)) := C.isUnit_emb (by simp +contextual [eq_zero_iff, coeffs_fst, mul_left_mem_nonZeroDivisors_eq_zero_iff h])

variable [NeZero q]

def plane : Plane k C.K q where
  S j m := (C.box (C.F j) m).map C.emb.toLinearMap
  w := (C.isUnit_fst (f := C.w) (mem_nonZeroDivisors_iff_left.2 fun _ e => C.aeval_w Polynomial.X_ne_zero (by simpa))).unit
  y := (C.isUnit_emb (s := C.snd (Herm.y k q)) fun x e => C.eq_zero_iff.2 fun i => by rw [← coeffs_y, e]; simp).unit
  mul := by
    rintro i j m n _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a * b, ?_, map_mul C.emb a b⟩
    refine box_induction ha (fun f hf g hg => ?_) (by simp +contextual [add_mul, add_mem])
    refine box_induction hb (fun f' hf' g' hg' => ?_) (by simp +contextual [mul_add, add_mem])
    simpa [mul_mul_mul_comm] using mul_box (SetLike.mul_mem_graded hf hf') (SetLike.mul_mem_graded hg hg')
  one a b := ⟨_, mul_box (C.mono (SetLike.one_mem_graded C.F) a) (Herm.one_mem b), by simp⟩
  w_mem := ⟨_, mul_box C.w_mem (Herm.one_mem le_rfl), by simp⟩
  y_mem := ⟨_, mul_box (SetLike.one_mem_graded C.F) Herm.y_mem, by simp⟩
  fg j m := (((C.finite j).map₂ _ (Herm.fg m)).map _).map _
  neg l := by simp [box, Herm.neg l]
  sat_w := by
    rintro i j m _ ⟨x, h, rfl⟩ e
    replace e := mem_box.1 (C.emb_mem.1 (Set.mem_of_eq_of_mem (map_mul C.emb (C.fst C.w) x) e))
    exact C.emb_mem.2 (mem_box.2 fun i => ⟨by simpa [coeffs_fst, C.saturated] using (e i).1, (mem_box.1 h i).2⟩)
  sat_y := by
    rintro j m n _ ⟨x, h, rfl⟩ e
    replace e := mem_box.1 (C.emb_mem.1 (Set.mem_of_eq_of_mem (map_mul C.emb (C.snd (Herm.y k q)) x) e))
    exact C.emb_mem.2 (mem_box.2 fun i => ⟨(mem_box.1 h i).1, fun l => C.coeffs_y x i ▸ (e _).2 (by push_cast; omega)⟩)
  large_w := C.large.mono fun j large m => by
    rintro _ ⟨x, h, rfl⟩
    obtain ⟨z, a, b⟩ : ∃ z ∈ C.box (C.F j) m, x - C.fst C.w * z ∈ C.box (C.F j) m :=
      box_induction h (fun f hf _ h => let ⟨_, a, b⟩ := large f hf; ⟨_, mul_box a h, by simpa [sub_mul, mul_assoc] using mul_box b h⟩)
        fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, add_mem a c, by convert add_mem b d using 1; ring⟩
    exact ⟨_, C.emb_mem.2 a, _, b, by simp [Units.smul_def]⟩
  large_y j m l := by
    rintro _ ⟨x, h, rfl⟩
    obtain ⟨z, a, b⟩ := box_large l h
    exact ⟨_, C.emb_mem.2 a, _, b, by simp [Units.smul_def]⟩

theorem plane_w : C.plane.w = C.emb (C.fst C.w) := rfl
theorem plane_y : C.plane.y = C.emb (C.snd (Herm.y k q)) := rfl

theorem mem_plane {x} : x ∈ C.plane.S j 0 ↔ ∃ f ∈ C.F j, C.emb (C.fst f) = x := by simp [plane, box_zero]

theorem snd_mem {g} (h : g ∈ Herm.F k q m) : C.emb (C.snd g) ∈ C.plane.S 0 m := ⟨_, mul_box (SetLike.one_mem_graded C.F) h, by simp⟩

theorem plane_inf (s) : C.plane.S j m ⊓ part k (C.emb (C.fst (C.ε s))) = (C.box (C.F j ⊓ part k (C.ε s)) m).map C.emb.toLinearMap := by
  have H {R : Type} [CommRing R] [Algebra k R] {ε x : R} (h : IsIdempotentElem ε) : x ∈ part k ε ↔ ε * x = x :=
    Ideal.mem_span_singleton.trans ⟨by rintro ⟨x, rfl⟩; rw [← mul_assoc, h], fun e => ⟨x, e.symm⟩⟩
  have E (x) : C.emb x ∈ part k (C.emb (C.fst (C.ε s))) ↔ ∀ i, C.coeffs x i ∈ part k (C.ε s) := by
    rw [H (((C.complete.idem s).map C.fst).map C.emb), ← map_mul, C.emb_injective.eq_iff, ← C.coeffs.injective.eq_iff]
    simp only [Finsupp.ext_iff, coeffs_fst, H (C.complete.idem s)]
  refine Submodule.map_inf_eq_map_inf_comap.trans (congrArg _ (Submodule.ext fun x => ?_))
  simp only [Submodule.mem_inf, Submodule.mem_comap, AlgHom.toLinearMap_apply, E, mem_box, forall_and, and_right_comm]

def component [IsAlgClosed k] (l : 2 ≤ q) (s : C.S) : C.plane.Part :=
  have rank (j m) : finrank k ↥(C.plane.S j m ⊓ part k (C.emb (C.fst (C.ε s)))) = finrank k ↥(C.F j ⊓ part k (C.ε s)) * finrank k (Herm.F k q m) := by
    rw [plane_inf, ← (Submodule.equivMapOfInjective C.emb.toLinearMap C.emb_injective _).finrank_eq, finrank_box]
  have one : finrank k (Herm.F k q 0) = 1 := le_antisymm ((Submodule.finrank_mono (t := k ∙ 1) (Herm.F_le fun a b l => by
    simp [show a = 0 ∧ b = 0 by omega])).trans (by simpa using finrank_span_le_card (R := k) {(1 : Herm k q)})) (Herm.lt_finrank 0)
  { ε := C.emb (C.fst (C.ε s))
    idem := ((C.complete.idem s).map _).map _
    pole := (C.exhaustive (C.ε s)).choose.toNat
    mem := C.mem_plane.2 ⟨_, C.mono (C.exhaustive _).choose_spec (Int.self_le_toNat _), rfl⟩
    unit {x} n := by
      obtain ⟨a, t, u, e⟩ := C.exists_frac x
      have i := ((C.complete.idem s).map C.fst).eq
      have := C.isUnit_emb (s := C.fst (C.ε s) * a + (1 - C.fst (C.ε s)) * t) fun z h => by
        have E := (part_domain (s := s) (x := a) (z := z) l (by linear_combination C.fst (C.ε s) * h + (t - a) * z * i)).resolve_left fun h =>
          n (u.mul_left_eq_zero.1 (by rw [mul_assoc, e, ← map_mul, h, map_zero]))
        exact C.emb_eq_zero.1 (u.mul_right_eq_zero.1 (by rw [← map_mul, emb_eq_zero]; linear_combination h + (t - a) * E))
      exact isUnit_of_mul_isUnit_left (y := C.emb t) (by simpa only [map_add, map_mul, map_sub, map_one, ← e, add_mul, mul_assoc] using this)
    large j m l x a b := by
      obtain ⟨x, h, rfl⟩ := (C.plane_inf s).le ⟨a, b⟩
      obtain ⟨z, a, b⟩ := box_large l h
      have a := (C.plane_inf s).ge (C.emb_mem.2 a)
      exact ⟨_, a.1, a.2, by simpa [Units.smul_def, plane_y] using ((C.plane_inf s).ge (C.emb_mem.2 b)).1⟩
    div h n := by
      obtain ⟨f, -, rfl⟩ := C.mem_plane.1 h
      obtain ⟨g, monic, z, e⟩ := C.exists_monic (s := s) (f := f) fun z => n (by simp [← map_mul, z])
      obtain ⟨j, h⟩ := C.exhaustive z
      exact ⟨g, monic, j, _, C.mem_plane.2 ⟨z, h, rfl⟩, by simp only [plane_w, Polynomial.aeval_algHom_apply, ← map_mul, e]⟩
    grows := by simpa only [rank, one, mul_one] using C.grows s
    product j m := by
      simp only [rank, one, mul_one]
      exact ⟨Nat.mul_le_mul_left _ (Herm.lt_finrank m), Nat.mul_le_mul_left _ (Herm.finrank_le m)⟩ }

def rees {ℜ : (base k 5).Alg} (R : Rees ℜ (segre q C.F) (segreCoord k q C.w 0)) : Rees ℜ (fun j => C.plane.S j j) C.plane.coords :=
  ⟨C.emb.comp (C.equiv.toAlgHom.comp R.hom), fun j => C.emb_injective.injOn.bijOn_image.comp (C.equiv.injective.injOn.bijOn_image.comp (R.bijOn j)),
    fun i => by fin_cases i <;> simp [R.hom_coord, segreCoord, Plane.coords, plane_w, plane_y]⟩

end

end ArthurParameters.Spectator.Curve
