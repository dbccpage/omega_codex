import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Multiplicative
section
variable {D : Type} [Group D] {g n : ℕ}
theorem prod_ofFn_conj (x : D) (w : Fin n → D) : (List.ofFn fun j => x * w j * x⁻¹).prod = x * (List.ofFn w).prod * x⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.ofFn_succ, List.prod_cons, ih]; group
theorem rel_snoc_rotate (u v : Fin g → D) (w : Fin (n + 1) → D) : CuspidalExtension.rel u v (Fin.snoc (α := fun _ => D) (fun j => w 0 * w j.succ * (w 0)⁻¹) (w 0)) = CuspidalExtension.rel u v w := by
  unfold CuspidalExtension.rel
  congr 1
  rw [List.ofFn_succ', List.ofFn_succ (f := w)]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append, List.prod_append, List.prod_cons, List.prod_nil, prod_ofFn_conj]
  group
theorem rel_conj₂ (x : D) (u v : Fin g → D) (w : Fin n → D) : CuspidalExtension.rel (fun i => x * u i * x⁻¹) (fun i => x * v i * x⁻¹) (fun i => x * w i * x⁻¹) = x * CuspidalExtension.rel u v w * x⁻¹ := by
  unfold CuspidalExtension.rel
  rw [show (fun i => x * u i * x⁻¹ * (x * v i * x⁻¹) * (x * u i * x⁻¹)⁻¹ * (x * v i * x⁻¹)⁻¹) = fun i => x * (u i * v i * (u i)⁻¹ * (v i)⁻¹) * x⁻¹ from funext fun i => by group, prod_ofFn_conj, prod_ofFn_conj]
  group
end
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
def conjPadicHom (q : Q) (c : Multiplicative ℤ_[p] →ₜ* Q) : Multiplicative ℤ_[p] →ₜ* Q :=
  { toMonoidHom := (MulAut.conj q).toMonoidHom.comp c.toMonoidHom
    continuous_toFun := show Continuous fun t => q * c t * q⁻¹ from (continuous_const.mul c.continuous).mul continuous_const }
theorem conjPadicHom_ap (q : Q) (c : Multiplicative ℤ_[p] →ₜ* Q) (t) : conjPadicHom q c t = q * c t * q⁻¹ := rfl
theorem conjPadicHom_mul (q x : Q) (c : Multiplicative ℤ_[p] →ₜ* Q) : conjPadicHom q (conjPadicHom x c) = conjPadicHom (q * x) c := ContinuousMonoidHom.ext fun t => by simp only [conjPadicHom_ap, mul_inv_rev, mul_assoc]
theorem conjPadicHom_one (c : Multiplicative ℤ_[p] →ₜ* Q) : conjPadicHom 1 c = c := ContinuousMonoidHom.ext fun t => by simp [conjPadicHom_ap]
theorem range_conjPadicHom (x : Q) (c : Multiplicative ℤ_[p] →ₜ* Q) : Set.range (conjPadicHom x c) = MulAut.conj x '' Set.range c := Set.range_comp (MulAut.conj x) c
theorem conjPadicHom_im (q x : Q) (c : Multiplicative ℤ_[p] →ₜ* Q) : MulAut.conj q '' Set.range (conjPadicHom x c) = MulAut.conj (q * x) '' Set.range c := by
  rw [← range_conjPadicHom, ← range_conjPadicHom, conjPadicHom_mul]
def surfaceCuspClasses (S : CuspidalExtension.ProPSurfaceGroup p g n Q) : Set (Set Q) := {H | ∃ i q, H = MulAut.conj q '' Set.range (S.c i)}
def rotateSurfaceWord (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) Q) : CuspidalExtension.ProPSurfaceGroup p g (n + 1) Q where
  a := S.a
  b := S.b
  c := Fin.cons (S.c (Fin.last n)) fun j => conjPadicHom (S.c (Fin.last n) (ofAdd 1))⁻¹ (S.c j.castSucc)
  pro := S.pro
  one := by
    rw [← S.one, ← rel_snoc_rotate S.a S.b]
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp [conjPadicHom_ap, mul_assoc]
  univ := fun D _ _ hD u v w hw => by
    refine (existsUnique_congr fun t => ?_).1 (S.univ D hD u v (Fin.snoc (α := fun _ => D) (fun j => w 0 * w j.succ * (w 0)⁻¹) (w 0)) ((rel_snoc_rotate u v w).trans hw))
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ⟨fun o i => ?_, fun o i => ?_⟩
    · have a := o (Fin.last n)
      rw [Fin.snoc_last] at a
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using a
      · have b := o j.castSucc
        rw [Fin.snoc_castSucc] at b
        simp only [Fin.cons_succ, conjPadicHom_ap, map_mul, map_inv, a, b]
        group
    · have a := o 0
      rw [Fin.cons_zero] at a
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using a
      · have b := o j.succ
        simp only [Fin.cons_succ, conjPadicHom_ap, map_mul, map_inv, a, inv_inv] at b
        rw [Fin.snoc_castSucc, ← b]
        group
theorem rotateSurfaceWord_hasClassOfRelativeSize (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) Q) : surfaceCuspClasses (rotateSurfaceWord S) = surfaceCuspClasses S := by
  ext H
  constructor
  · rintro ⟨i, q, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨Fin.last n, q, rfl⟩
    · exact ⟨j.castSucc, _, conjPadicHom_im q _ _⟩
  · rintro ⟨i, q, rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact ⟨0, q, rfl⟩
    · exact ⟨j.succ, q * S.c (Fin.last n) (ofAdd 1), ((conjPadicHom_im _ _ _).trans (by rw [mul_assoc, mul_inv_cancel, mul_one])).symm⟩
def conjSurfaceWord (S : CuspidalExtension.ProPSurfaceGroup p g n Q) (q : Q) : CuspidalExtension.ProPSurfaceGroup p g n Q where
  a i := q * S.a i * q⁻¹
  b i := q * S.b i * q⁻¹
  c i := conjPadicHom q (S.c i)
  pro := S.pro
  one := (rel_conj₂ q S.a S.b fun i => S.c i (ofAdd 1)).trans (by rw [S.one, mul_one, mul_inv_cancel])
  univ := fun D _ _ hD u v w hw => by
    obtain ⟨t, ⟨t1, t2, t3, t4⟩, tu⟩ := S.univ D hD u v w hw
    have cc : ∀ x : Q, Continuous (MulAut.conj x) := fun x => show Continuous fun y => x * y * x⁻¹ from (continuous_const.mul continuous_id).mul continuous_const
    refine ⟨t.comp (MulAut.conj q⁻¹).toMonoidHom, ⟨t1.comp_continuous (cc _), fun i => ?_, fun i => ?_, fun i => ?_⟩, fun s ⟨s1, s2, s3, s4⟩ => ?_⟩
    · rw [← t2]; simp [mul_assoc]
    · rw [← t3]; simp [mul_assoc]
    · rw [← t4]; simp [conjPadicHom_ap, mul_assoc]
    · rw [← tu (s.comp (MulAut.conj q).toMonoidHom) ⟨s1.comp_continuous (cc _), s2, s3, s4⟩]
      ext y
      simp [mul_assoc]
theorem conjSurfaceWord_hasClassOfRelativeSize (S : CuspidalExtension.ProPSurfaceGroup p g n Q) (x : Q) : surfaceCuspClasses (conjSurfaceWord S x) = surfaceCuspClasses S := by
  ext H
  constructor
  · rintro ⟨i, q, rfl⟩
    exact ⟨i, _, conjPadicHom_im q x _⟩
  · rintro ⟨i, q, rfl⟩
    exact ⟨i, q * x⁻¹, ((conjPadicHom_im _ _ _).trans (by rw [mul_assoc, inv_mul_cancel, mul_one])).symm⟩
theorem exists_Sf_cusp_zero_eq_conjPadicHom (k : ℕ) : ∀ (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) Q) (i : Fin (n + 1)), i.val + k = n → ∃ (S' : CuspidalExtension.ProPSurfaceGroup p g (n + 1) Q) (q : Q), S'.c 0 = conjPadicHom q (S.c i) ∧ surfaceCuspClasses S' = surfaceCuspClasses S := by
  induction k with
  | zero =>
    intro S i e
    obtain rfl : i = Fin.last n := Fin.ext e
    exact ⟨rotateSurfaceWord S, 1, (conjPadicHom_one _).symm, rotateSurfaceWord_hasClassOfRelativeSize S⟩
  | succ k ih =>
    intro S i e
    obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = j.castSucc := ⟨⟨i.val, by omega⟩, rfl⟩
    obtain ⟨S', q, a, b⟩ := ih (rotateSurfaceWord S) j.succ (by simp at e ⊢; omega)
    exact ⟨S', _, a.trans (conjPadicHom_mul q _ _), b.trans (rotateSurfaceWord_hasClassOfRelativeSize S)⟩
theorem exists_Sf_first_cusp_range_eq_conj (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) Q) (i : Fin (n + 1)) (q : Q) : ∃ S' : CuspidalExtension.ProPSurfaceGroup p g (n + 1) Q, Set.range (S'.c 0) = MulAut.conj q '' Set.range (S.c i) ∧ surfaceCuspClasses S' = surfaceCuspClasses S := by
  obtain ⟨S', x, a, b⟩ := exists_Sf_cusp_zero_eq_conjPadicHom (n - i.val) S i (by omega)
  refine ⟨conjSurfaceWord S' (q * x⁻¹), ?_, (conjSurfaceWord_hasClassOfRelativeSize _ _).trans b⟩
  rw [← range_conjPadicHom, show (conjSurfaceWord S' (q * x⁻¹)).c 0 = conjPadicHom (q * x⁻¹) (S'.c 0) from rfl, a, conjPadicHom_mul, mul_assoc, inv_mul_cancel, mul_one]
end ProPGrothendieck.CurveTowers.W
