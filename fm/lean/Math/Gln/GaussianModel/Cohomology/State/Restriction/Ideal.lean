import Gln.GaussianModel.Cohomology.State.Restriction.Chart
import Gln.GaussianModel.Cohomology.State.Restriction.Action

noncomputable section
namespace GaussianCohomology.State.Restrict
open RamanujanBound Variety GaussianFoundations.Laurent Formula Angles Window Finset TensorProduct
open Submodule (mem_span_singleton)
variable {k R B : Type} [Field k] [OpField R] [Algebra k R] [Ring B] [Algebra k B] {r L n s i j a d : ℕ} {X T : Variety k} {S : X.System (Fin (r + 1))}
  {K : GenericBundleRepresentationTester k R r L} {C : Complexes k r} {f z : R} {p p' : Poly k r}

theorem cuts_ideal {c : Chart T B} [Fintype c.idx] (o : Over r c) (m : f ∈ ends K) (idem : f * f = f) (le : r ≤ s) {ρ : B →ₐ[k] R} {t : R} (comm : ∀ b, Commute t (ρ b))
    (u : c.idx → R) (mem : ∀ i, u i ∈ R ∙ t) (ker : ∀ i z, z * K.v (s + o.deg i + C.F.twist C.b) = z → z * f = z → (z * u i = 0 ↔ z ∈ rels K C))
    (range : ∀ i, R ∙ (K.v (s + o.deg i + C.F.twist C.b) * f * u i) = R ∙ (t * ρ (c.e i)))
    (act : ∀ i j (a : c.Arrow i j) z, z * K.v (s + o.deg i + C.F.twist C.b) = z → z * f = z → z * u i * ρ (c.op a) = z * K.poly (o.poly a) * u j) :
    ∃ F, Cuts o C s (part m) (.ideal ρ t comm) F := by
  refine ⟨fun i => LinearMap.toSpanSingleton R (R ∙ t) ⟨u i, mem i⟩, fun {i z} h => ?_, fun i => Submodule.map_injective_of_injective (R ∙ t).injective_subtype ?_,
    fun a h => Subtype.ext ((absorb m idem h rfl).elim (act _ _ a _))⟩
  · exact Subtype.ext_iff.trans (((absorb m idem h rfl).elim (ker i z)).trans (bounds_iff C m idem (t := s + o.deg i) (by omega) h).symm)
  · rw [deg_part m (T := s + o.deg i + C.F.twist C.b) (t := s + o.deg i + C.F.twist C.b) rfl (by omega), ← Submodule.map_comp, ← LinearMap.range_comp]
    refine img_span.trans ((range i).trans (img_span.symm.trans ?_))
    exact ((LinearMap.range_comp (R ∙ t).subtype (.toSpanSingleton R R _)).trans (congrArg _ (Submodule.range_subtype _))).symm

theorem Acts.apply {q H e φ} {ρ : Ray.Alg S n →ₐ[k] R} (h : Acts q H e φ ρ) (l : 0 < i) (l' : i + j ≤ n) (m : p.IsHomogeneous j) (a : z * e i = z) :
    z * q * ρ ((Ray.univ S n).x p) = z * φ p * q := by simpa only [← mul_assoc, a] using congrArg (z * ·) (h.map_x l l' m)

namespace Corner
variable (D : Corner n s S K C)

theorem keep_ends (m : f ∈ ends K) : D.q * f * D.q = f * D.q := (mul_assoc ..).trans (D.keep ((definable_cut ..).keeps m))

theorem sum_v : (∑ i ∈ Ioc 0 n, K.v (s + i + C.F.twist C.b)) * D.q = D.q := by
  rw [← sub_eq_zero, ← sub_one_mul, D.ker]
  exact mem_cut.2 fun i m => by simp only [sub_mul, sum_mul, (ortho_v K s _).mul_eq, sum_ite_eq', m]; simp

theorem commute_left (m : f ∈ ends K) : ∀ b, Commute (f * D.q) (D.ρ₁ b) := D.left.commute fun a h => by
  rw [Commute, SemiconjBy, mul_assoc, D.keep h.2, mul_assoc, ← mul_assoc D.q, D.keep_ends m, ← mul_assoc, ← m a h.1, mul_assoc]

def ρ : Ray.Alg S n ⊗[k] Ray.Alg S n →ₐ[k] R := Algebra.TensorProduct.lift D.ρ₁ D.ρ₂ fun a => D.right.commute fun _ m => (D.commute_left m.1 a).symm

@[simp] theorem ρ_tmul (a b) : D.ρ (a ⊗ₜ b) = D.ρ₁ a * D.ρ₂ b := rfl

theorem commute (b) : Commute ((∑ a ∈ Ioc 0 n, K.e a) * D.q) (D.ρ b) :=
  have m : ∑ a ∈ Ioc 0 n, K.e a ∈ ends K := sum_mem fun a _ => e_mem K a
  b.inductionOn (fun a b => (D.commute_left m a).mul_right (D.right.commute (fun a h => by
    rw [Commute, SemiconjBy, mul_assoc, mul_assoc, ← mul_assoc D.q, ← mul_assoc D.q, D.keep_ends m, D.keep_ends h.1, ← mul_assoc, h.2 _ rfl, mul_assoc]) b))
    fun _ _ a b => by rw [map_add]; exact a.add_right b

theorem left_e (m : i ∈ Ioc 0 n) : D.q * D.ρ₁ ((Ray.univ S n).e i) = K.v (s + i + C.F.twist C.b) * D.q := by rw [← D.left.map_e m, D.sum_v]

theorem cuts_left (m : f ∈ ends K) (idem : f * f = f) : ∃ F, Cuts (ray n S) C s (part m) (.ideal D.ρ₁ _ (D.commute_left m)) F := by
  refine cuts_ideal _ m idem D.le _ (fun _ => f * D.q) (fun _ => Submodule.mem_span_singleton_self _) (fun ⟨i, l, l'⟩ z v e => ?_) (fun ⟨i, l, l'⟩ => ?_)
    fun ⟨i, l, _⟩ ⟨j, _, l'⟩ ⟨p, d, h, q⟩ z v e => ?_
  · rw [← mul_assoc, e, D.ker, mem_cut_part v]; simp [l, l']
  · lift i to ℕ using l.le
    rw [mul_assoc f, D.left_e (by grind), ← mul_assoc, mul_assoc _ f f, idem, m _ (v_mem K _), mul_assoc]; rfl
  · rw [← mul_assoc, e, D.left.apply (by grind) (by grind) h v, ← mul_assoc, mul_assoc z _ f, m _ (poly_mem K _), ← mul_assoc, e]

def lift (_ : Corner n s S K C) (i a : ℕ) : R := K.up a * K.v (s + i + C.F.twist C.b) * K.e a

theorem lift_v : z * D.lift i a * K.v (s + i + C.F.twist C.b) = z * D.lift i a := by
  simp only [lift, mul_assoc, ← e_mem K a _ (v_mem K _)]; rw [← mul_assoc (K.v _), K.arrows.idem.idem _]

theorem lift_e : z * D.lift i a * K.e a = z * D.lift i a := by simp only [lift, mul_assoc, (K.homs.idem.idem a).eq]

theorem bound (D : Corner n s S K C) (l : i + a ≤ 2 * n + 1) : s + i + C.F.twist C.b + a ≤ L := by have := D.top; have := C.F.twist_le C.b; omega

theorem lift_down (l : i + a ≤ 2 * n + 1) (v : z * K.v (s + (i + a) + C.F.twist C.b) = z) (e : z * K.e 0 = z) : z * D.lift i a * K.down a = z := by
  rw [mul_assoc, lift, mul_assoc, K.e_down, K.up_down (D.bound l), add_right_comm, add_assoc s, ← mul_assoc, v, e]

theorem down_lift (l : i + a ≤ 2 * n + 1) (v : z * K.v (s + i + C.F.twist C.b) = z) (e : z * K.e a = z) : z * K.down a * D.lift i a = z := by
  have := congrArg (z * ·) (K.down_up (D.bound l))
  simp only [lift, ← mul_assoc, v, e] at this ⊢
  rw [this, v, e]

theorem exists_lift (l : i + a ≤ 2 * n + 1) : ∃ y, y * (K.v (s + (i + a) + C.F.twist C.b) * K.e 0) * D.lift i a = K.v (s + i + C.F.twist C.b) * K.e a := by
  refine ⟨K.down a, .trans (congrArg (· * _) ?_) (D.down_lift l ?_ (by rw [mul_assoc, K.homs.idem.idem a]))⟩
  · rw [← mul_assoc, ← add_assoc, add_right_comm, ← K.v_down, mul_assoc, mul_assoc, K.e_down, K.down_e]
  · rw [e_mem K a _ (v_mem K _), mul_assoc, K.arrows.idem.idem _]

theorem lift_poly (l : i + j + (a + d) ≤ 2 * n + 1) (v : z * K.v (s + (i + a) + C.F.twist C.b) = z) (e : z * K.e 0 = z) (h : p.IsHomogeneous j) (h' : p'.IsHomogeneous d) :
    z * K.poly (p * p') * D.lift (i + j) (a + d) = z * D.lift i a * K.poly p * D.φ p' := by
  refine .trans (congrArg (· * _) ?_) (D.down_lift l ?_ ?_)
  · rw [mul_assoc _ (D.φ p'), ← down_hom D.hom h', ← mul_assoc, mul_assoc _ (K.poly p), poly_down, ← mul_assoc, D.lift_down (by omega) v e, map_mul, mul_assoc]
  · rw [mul_assoc, ← hom_mem D.hom p' _ (v_mem K _), ← mul_assoc, mul_assoc _ (K.poly p), ← add_assoc, add_right_comm, ← mul_poly K.arrows.next h, ← mul_assoc, D.lift_v]
  · rw [mul_assoc, ← e_hom D.hom h', ← mul_assoc, mul_assoc _ (K.poly p), e_mem K a _ (poly_mem K p), ← mul_assoc, D.lift_e]

theorem cuts_prod : ∃ F, Cuts ((ray n S).prod (ray n S)) C s (part (e_mem K 0)) (.ideal D.ρ _ D.commute) F := by
  refine cuts_ideal _ _ (K.homs.idem.idem 0) D.le _ (fun i => D.lift i.1.1.toNat i.2.1.toNat * D.q) (fun ⟨i, a, l, l'⟩ => mem_span_singleton.2 ⟨D.lift i.1.toNat a.toNat, ?_⟩)
    (fun ⟨⟨i, l, l'⟩, a, _, _⟩ z v e => ?_) (fun ⟨⟨i, l, _⟩, a, l', _⟩ => ?_) fun ⟨⟨i, _, _⟩, a, _, _⟩ ⟨⟨i', _, _⟩, a', _, _⟩ ⟨⟨p, j, h, q⟩, p', d, h', q'⟩ z v e => ?_
  · dsimp only; rw [smul_eq_mul, ← mul_assoc, lift, mul_assoc _ (K.e _)]; simp [mul_sum, K.homs.idem.mul_eq, l, l']
  · have b : i.toNat + a.toNat ≤ 2 * n + 1 := by omega
    rw [← mul_assoc, D.ker, mem_cut_part D.lift_v, ← down_mem K C (D.bound b) D.lift_v D.lift_e, D.lift_down b v e]; simp [l, l']
  · lift i to ℕ using l.le; lift a to ℕ using l'.le
    obtain ⟨y, e⟩ := D.exists_lift (i := i) (a := a) (by omega)
    rw [D.ρ_tmul, mul_assoc _ D.q, ← mul_assoc D.q, D.left_e (by grind), mul_assoc _ D.q, ← mul_assoc (∑ _ ∈ _, _), ← sum_mem (fun a _ => e_mem K a) _ (v_mem K _),
      mul_assoc _ (∑ _ ∈ _, _), ← mul_assoc (∑ _ ∈ _, _), D.right.map_e (by grind)]
    refine le_antisymm ?_ ?_ <;> rw [Submodule.span_singleton_le_iff_mem, mem_span_singleton]
    · exact ⟨K.v (s + (i + a) + C.F.twist C.b) * K.e 0 * K.up a, by simp [lift, mul_assoc]⟩
    · exact ⟨y, by simpa [mul_assoc] using congrArg (· * D.q) e⟩
  · dsimp only at q q' v ⊢
    rw [show i'.toNat = i.toNat + j by omega, show a'.toNat = a.toNat + d by omega, D.ρ_tmul]
    simp only [← mul_assoc]
    rw [D.lift_poly (by omega) v e h h', D.left.apply (by omega) (by omega) h D.lift_v, D.right.apply (i := a.toNat) (by omega) (by omega) h']
    rw [mul_assoc, e_mem K _ _ (poly_mem K p), ← mul_assoc, D.lift_e]

theorem onto (l : a ≤ n) : ∃ y : Fin (r + 1) → R, ∑ x, y x * (K.e a * K.x x * D.q) = K.e (a + 1) * D.q := by
  refine (Submodule.mem_span_range_iff_exists_fun R).1 ?_
  rw [← congrArg (K.e (a + 1) * ·) D.sum_v, sum_mul, mul_sum]
  refine sum_mem fun i m => ?_
  have b : i + (a + 1) ≤ 2 * n + 1 := by grind
  obtain ⟨y, e⟩ := D.exists_lift b
  have := D.le; have := D.bound b
  rw [← mul_assoc, ← e_mem K _ _ (v_mem K _), ← e, mul_assoc, ← mem_pre]
  refine (nice_part C (e_mem K 0) (K.homs.idem.idem 0) D.le).generated (t := (s + (i + a) + C.F.twist C.b : ℕ)) (U := pre _ _) (by omega) (by omega) (fun z m x => ?_)
    (mem_part (K := K) (t := s + (i + (a + 1)) + C.F.twist C.b) _ y (by omega) (by omega))
  have := (absorb _ (K.homs.idem.idem 0) m rfl).elim (D.lift_poly (j := 0) b · · (MvPolynomial.isHomogeneous_one ..) (MvPolynomial.isHomogeneous_X k x))
  rw [one_mul, map_one, mul_one, add_zero, D.hom, ← D.lift_e (a := a)] at this
  rw [mem_pre, WindowAlgebraModule.actSelf_apply, ← mul_assoc, this, mul_assoc _ (K.e a), mul_assoc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

end Corner
end GaussianCohomology.State.Restrict
