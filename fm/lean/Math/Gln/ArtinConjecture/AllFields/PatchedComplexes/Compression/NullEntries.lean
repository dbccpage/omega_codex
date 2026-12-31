import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMapCalculus
import Gln.ArtinConjecture.AllFields.RigidSpaces.Riesz.RankModuloIdeal
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.Compression₂
open CategoryTheory IsLocalRing Filter
variable {A : Type} [CommRing A] {X Y Z T U : Cx A} {𝔟 𝔠 J : Ideal A} {n i j k l : ℤ}

theorem mem_eq {M : Type} [AddCommGroup M] [Module A M] {N : Submodule A M} {m m' : M} (h : m ∈ N) (e : m' = m) : m' ∈ N := e ▸ h

scoped macro "ent " t:term " with " "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  refine mem_eq $t ?_
  try refine LinearMap.ext fun _ => ?_
  try simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, LinearMap.map_zero,
    LinearMap.map_smul, Pi.sub_apply, mat_same, HomologicalComplex.comp_f, HomologicalComplex.id_f, HomologicalComplex.sub_f_apply,
    ModuleCat.hom_comp, ModuleCat.hom_id, ModuleCat.hom_sub, dif_dif, $l,*]
  try module))
scoped macro "ent " t:term : tactic => `(tactic| ent $t with [sub_zero])

section
variable {φ : X.X i →ₗ[A] Y.X j}

theorem mem_nulls_of_le (h : φ ∈ nulls X Y 𝔟 i j) (le : 𝔟 ≤ 𝔠) : φ ∈ nulls X Y 𝔠 i j := let ⟨a, b, h⟩ := h; ⟨a, b, small_mono le h⟩

theorem post (f : Y ⟶ Z) (h : φ ∈ nulls X Y 𝔟 i j) : (f.f j).hom ∘ₗ φ ∈ nulls X Z 𝔟 i j := by
  simpa using (isCh_zero_mat f).post_nulls h j

theorem pre (f : Z ⟶ X) (h : φ ∈ nulls X Y 𝔟 i j) : φ ∘ₗ (f.f i).hom ∈ nulls Z Y 𝔟 i j := by
  simpa using (isCh_zero_mat f).pre_nulls h i

theorem map_cyc (h : φ ∈ nulls X Y 𝔟 i j) {x} (c : x ∈ cyc X 𝔟 i) : φ x ∈ boundary₂ Y 𝔟 j := by
  obtain ⟨a, b, h⟩ := h
  exact (mem_boundaries_iff_sub_mem_smul_top (sub_add_cancel j 1)).2 ⟨a x, by ent add_mem (small_apply h x) (small_map b ((mem_cyc_iff rfl).1 c))⟩

theorem krull [IsLocalRing A] [IsNoetherianRing A] {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M] {N : Submodule A M}
    (le : 𝔟 • ⊤ ≤ N) {x} (h : ∀ k : ℕ, ∃ y ∈ N, x - y ∈ (𝔟 ⊔ maximalIdeal A ^ k) • (⊤ : Submodule A M)) : x ∈ N := by
  refine (Submodule.Quotient.mk_eq_zero N).1 (IsHausdorff.haus' (I := maximalIdeal A) _ fun k => SModEq.zero.2 ?_)
  obtain ⟨y, hy, m⟩ := h k
  rw [Submodule.sup_smul] at m
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 m
  exact mem_eq (small_map N.mkQ hb) ((Submodule.Quotient.eq N).2 (mem_eq (add_mem hy (le ha)) (by linear_combination (norm := module) -e)))

theorem closed [IsLocalRing A] [IsNoetherianRing A] [Module.Finite A (X.X i)] [Module.Finite A (Y.X j)]
    (h : ∀ k : ℕ, φ ∈ nulls X Y (𝔟 ⊔ maximalIdeal A ^ k) i j) : φ ∈ nulls X Y 𝔟 i j := by
  refine krull (𝔟 := 𝔟) (N := nulls X Y 𝔟 i j) (fun f h => ⟨0, 0, by simpa⟩) fun k => ?_
  obtain ⟨a, b, h⟩ := h k
  exact ⟨dif Y _ _ ∘ₗ a + b ∘ₗ dif X _ _, ⟨a, b, by simp⟩, by rwa [← sub_sub]⟩

end

open ArtinAllFields.OperatorCalculus.RieszCalculus in
theorem vanishesMod_iff_exists_sub_mem_nulls {f : X ⟶ Y} {r} : HasRankModIdealHomotopy 𝔟 r f i ↔ ∃ F : X.X i ⟶ Y.X i, HasRankModuloIdeal ⊥ r F ∧ (f.f i).hom - F.hom ∈ nulls X Y 𝔟 i i := by
  let E : (X.X i ⟶ Y.X i) ≃ₗ[A] X.X i →ₗ[A] Y.X i := ModuleCat.homLinearEquiv
  rw [hasRankModIdealHomotopy_iff rfl rfl]
  constructor
  · rintro ⟨a, b, s, t, h⟩
    exact ⟨s ≫ t, ⟨s, t, by simp⟩, a.hom, b.hom, mem_eq (small_map E.toLinearMap h) (by simp [E, dif]; abel)⟩
  · rintro ⟨F, k, a, b, h⟩
    exact ⟨ModuleCat.ofHom a, ModuleCat.ofHom b, ((k.le bot_le).add (HasRankModuloIdeal.of_mem (r := 0) (small_map E.symm.toLinearMap h))).of_eq
      (by ext; simp [E, dif]; abel)⟩

theorem vanishesMod_zero_iff_mem_nulls {f : X ⟶ Y} : OperatorCalculus.RieszCalculus.HasRankModIdealHomotopy 𝔟 0 f i ↔ (f.f i).hom ∈ nulls X Y 𝔟 i i := by
  refine vanishesMod_iff_exists_sub_mem_nulls.trans ⟨fun ⟨F, ⟨s, t, e⟩, h⟩ => ?_, fun h => ⟨0, .zero, by simpa⟩⟩
  obtain rfl : s = 0 := ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun i => i.elim0)
  obtain rfl : F = 0 := by simpa using e
  simpa using h

theorem htpy {f g : X ⟶ Y} (h : OperatorCalculus.Htpy f g) (𝔟 : Ideal A) (i) : (f.f i).hom - (g.f i).hom ∈ nulls X Y 𝔟 i i :=
  vanishesMod_zero_iff_mem_nulls.1 (OperatorCalculus.RieszCalculus.HasRankModIdealHomotopy.of_htpy h)

theorem split {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSplit f g) : ∃ (r : ∀ i, Y.X i →ₗ[A] X.X i) (s : ∀ i, Z.X i →ₗ[A] Y.X i),
    (∀ i x, r i (f.f i x) = x) ∧ (∀ i z, g.f i (s i z) = z) ∧ (∀ i y, f.f i (r i y) = y - s i (g.f i y)) ∧ ∀ i x, g.f i (f.f i x) = 0 := by
  choose r s a b c using h.2
  exact ⟨fun i => (r i).hom, fun i => (s i).hom, fun i x => congr($(a i) x), fun i x => congr($(b i) x),
    fun i x => eq_sub_of_add_eq congr($(c i) x), fun i x => congr($(h.1).f i x)⟩

theorem middle {f : X ⟶ Y} {g : Y ⟶ Z} (sp : IsSplit f g) {φ : Mat T Y} {ψ : Mat Y U} (hφ : IsChainMapMod 𝔟 n φ) (hψ : IsChainMapMod 𝔟 k ψ) (e : i + n = j)
    (e' : j + k = l) (h : (g.f j).hom ∘ₗ φ i j ∈ nulls T Z 𝔟 i j) (h' : ψ j l ∘ₗ (f.f j).hom ∈ nulls X U 𝔟 j l) :
    ψ j l ∘ₗ φ i j ∈ nulls T U 𝔟 i l := by
  obtain ⟨r, s, rf, gs, fr, -⟩ := split sp
  obtain ⟨t, ht⟩ : ∃ t : T.X i →ₗ[A] X.X j, φ i j - (f.f j).hom ∘ₗ t ∈ nulls T Y 𝔟 i j := by
    obtain ⟨a, b, h⟩ := h
    exact ⟨r j ∘ₗ (φ i j - dif Y _ _ ∘ₗ s _ ∘ₗ a), s _ ∘ₗ a, s _ ∘ₗ b, by ent small_post h (s j) with [fr, hom_dif, gs]⟩
  obtain ⟨c, hc⟩ : ∃ c : T.X (i + 1) →ₗ[A] X.X (j + 1), dif X _ _ ∘ₗ t - c ∘ₗ dif T _ _ ∈ 𝔟 • (⊤ : Submodule A (T.X i →ₗ[A] X.X (j + 1))) := by
    obtain ⟨a, b, h⟩ := ht
    have c := Submodule.smul_of_tower_mem _ n.negOnePow (hφ.entry i (i + 1) j (j + 1))
    rw [smul_sub, smul_smul, Int.units_mul_self, one_smul, ← LinearMap.smul_comp] at c
    generalize n.negOnePow • φ (i + 1) (j + 1) = χ at c
    exact ⟨r _ ∘ₗ (χ - dif Y _ _ ∘ₗ b), by ent neg_mem (small_post (add_mem c (small_post h (dif Y j (j + 1)))) (r _)) with [← hom_dif, rf]⟩
  obtain ⟨a, b, h⟩ := h'
  have : ψ j l ∘ₗ (f.f j).hom ∘ₗ t ∈ nulls T U 𝔟 i l := ⟨a ∘ₗ t, b ∘ₗ c, by ent add_mem (small_pre h t) (small_post hc b)⟩
  ent add_mem this (hψ.post_nulls ht l)

theorem inter_pow {f : Mat X Y} {a : End X} {b : End Y} (h : Inter 𝔟 n f a b) : ∀ k : ℕ, Inter 𝔟 n f (a ^ k : End X) (b ^ k : End Y)
  | 0 => .one
  | k + 1 => by rw [pow_succ, pow_succ]; exact h.mul (inter_pow h k)

open Polynomial in
theorem inter_aeval {f : Mat Y Z} {a : End Y} {b : End Z} (h : Inter 𝔟 n f a b) (P : A[X]) :
    Inter 𝔟 n f (aeval a P : End Y) (aeval b P : End Z) := by
  induction P using Polynomial.induction_on' with
  | add P Q p q => rw [map_add, map_add]; exact p.add q
  | monomial k c => simp only [aeval_monomial, ← Algebra.smul_def]; exact (inter_pow h k).smul c

theorem comm_pow {f : X ⟶ Y} {a : End X} {b : End Y} (h : a ≫ f = f ≫ b) : ∀ k : ℕ, (a ^ k : End X) ≫ f = f ≫ (b ^ k : End Y)
  | 0 => rfl
  | k + 1 => by rw [pow_succ, pow_succ, End.mul_def, End.mul_def, Category.assoc, comm_pow h k, reassoc_of% h]

open Polynomial in
theorem comm_aeval {f : Y ⟶ Z} {a : End Y} {b : End Z} (h : a ≫ f = f ≫ b) (P : A[X]) : (aeval a P : End Y) ≫ f = f ≫ (aeval b P : End Z) := by
  induction P using Polynomial.induction_on' with
  | add P Q p q =>
    rw [map_add, map_add]
    exact (Preadditive.add_comp _ _ _ _ _ _).trans ((congrArg₂ _ p q).trans (Preadditive.comp_add _ _ _ _ _ _).symm)
  | monomial k c =>
    simp only [aeval_monomial, ← Algebra.smul_def]
    exact (Linear.smul_comp _ _ _ c _ _).trans ((congrArg _ (comm_pow h k)).trans (Linear.comp_smul _ _ _ _ c _).symm)

theorem drazin {Q : Type} [Ring Q] {z w e : Q} (i : IsIdempotentElem e) (a : z * w = e) (b : w * z = e) (h : IsNilpotent (z - e * z)) :
    ∀ᶠ n : ℕ in atTop, z ^ n * w ^ n = e ∧ w ^ n * z ^ n = e ∧ z ^ n * e = z ^ n ∧ e * z ^ n = z ^ n := by
  have c : Commute z w := a.trans b.symm
  have d : Commute z e := a ▸ (Commute.refl z).mul_right c
  obtain ⟨N, h⟩ := h
  filter_upwards [eventually_ge_atTop N, eventually_ne_atTop 0] with n l ne
  have := pow_eq_zero_of_le l h
  rw [← one_sub_mul, ((Commute.one_left z).sub_left d.symm).mul_pow, i.one_sub.pow_eq ne, one_sub_mul, sub_eq_zero] at this
  exact ⟨by rw [← c.mul_pow, a, i.pow_eq ne], by rw [← c.symm.mul_pow, b, i.pow_eq ne], (d.pow_left n).eq.trans this.symm, this.symm⟩

def Fit (𝔟 : Ideal A) (i : ℤ) (e a : X ⟶ X) : Prop := ∃ b : X ⟶ X, ((b ≫ a - e).f i).hom ∈ nulls X X 𝔟 i i ∧
  ((a ≫ b - e).f i).hom ∈ nulls X X 𝔟 i i ∧ ((e ≫ a - a).f i).hom ∈ nulls X X 𝔟 i i ∧ ((a ≫ e - a).f i).hom ∈ nulls X X 𝔟 i i

theorem exists_quot (X : Cx A) (𝔟 : Ideal A) (i : ℤ) : ∃ (Q : Type) (_ : Ring Q) (_ : Algebra A Q) (q : End X →ₐ[A] Q),
    ∀ f, q f = 0 ↔ (f.f i).hom ∈ nulls X X 𝔟 i i := by
  let I : Ideal (End X) :=
    { carrier := {f | (f.f i).hom ∈ nulls X X 𝔟 i i}, zero_mem' := (nulls X X 𝔟 i i).zero_mem
      add_mem' := (nulls X X 𝔟 i i).add_mem, smul_mem' := fun f _ h => post f h }
  have : I.IsTwoSided := ⟨fun f h => pre f h⟩
  exact ⟨_, _, _, Ideal.Quotient.mkₐ A I, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

theorem eventually_fit_pow {z : X ⟶ X} (m : OperatorCalculus.Model J z) {c : A} (u : IsUnit c) {k : ℕ} (le : J ^ k ≤ 𝔟) (i : ℤ) :
    ∀ᶠ n : ℕ in atTop, Fit 𝔟 i (m.π ≫ m.ι) ((c • End.of z) ^ n : End X) := by
  obtain ⟨Q, _, _, q, hq⟩ := exists_quot X 𝔟 i
  have eq (f g : End X) : q f = q g ↔ ((f - g : End X).f i).hom ∈ nulls X X 𝔟 i i := by rw [← hq, map_sub, sub_eq_zero]
  have ht (f g : End X) (h : OperatorCalculus.Htpy f g) : q f = q g := (eq f g).2 (htpy h 𝔟 i)
  obtain ⟨H, hH⟩ := m.inv
  let e : End X := m.π ≫ m.ι
  let w : End X := m.π ≫ H.inv ≫ m.ι
  have ee : q (e * e) = q e := congrArg q (by simp [e, reassoc_of% m.ι_π])
  have ew : q (e * w) = q w := congrArg q (by simp [e, w, reassoc_of% m.ι_π])
  have we : q (w * e) = q w := congrArg q (by simp [e, w, reassoc_of% m.ι_π])
  have ez := ht (e * End.of z) (End.of z * e) m.comm
  have a := ht (e * End.of z * w) e ⟨by have := (H.homotopyInvHomId.compRight m.ι).compLeft m.π; rw [hH] at this; exact this⟩
  have b := ht (w * (End.of z * e)) e ⟨by have := (H.homotopyHomInvId.compRight m.ι).compLeft m.π; rw [hH] at this; exact this⟩
  have nil : IsNilpotent (q (End.of z - e * End.of z)) := by
    obtain ⟨n, h⟩ : ∃ n : ℕ, OperatorCalculus.RankAt (Ideal.Quotient.mk J) ((End.of z - e * End.of z) ^ n : End X) i 0 := by
      rw [show End.of z - e * End.of z = End.of (z - z ≫ m.π ≫ m.ι) from rfl]
      exact m.nil i
    refine ⟨n * k, ?_⟩
    rw [← map_pow, pow_mul]
    generalize ((End.of z - e * End.of z) ^ n : End X) = f at h
    obtain ⟨s, hs, h⟩ := OperatorCalculus.RieszCalculus.rankAt_iff.1 h
    obtain ⟨t, ht⟩ := hs.exists_left_inv
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    rw [Ideal.mk_ker] at h
    have h : s • (f.f i).hom ∈ nulls X X J i i := vanishesMod_zero_iff_mem_nulls.1 h
    have h' : (t * s - 1) • (f.f i).hom ∈ nulls X X J i i :=
      ⟨0, 0, by simpa using Submodule.smul_mem_smul (Ideal.Quotient.eq.1 ht) (Submodule.mem_top (R := A) (x := (f.f i).hom))⟩
    have := OperatorCalculus.RieszCalculus.HasRankModIdealHomotopy.pow (z := f) (vanishesMod_zero_iff_mem_nulls.2 (mem_eq (sub_mem (Submodule.smul_mem _ t h) h') (by module))) k
    rw [zero_mul] at this
    exact (hq _).2 (mem_nulls_of_le (vanishesMod_zero_iff_mem_nulls.1 this) le)
  simp only [map_mul, map_sub] at ee ew we ez a b nil
  rw [ez, mul_assoc, ew] at a
  rw [← ez, ← mul_assoc, we] at b
  obtain ⟨d, hd⟩ := u.exists_right_inv
  filter_upwards [drazin (z := c • q (End.of z)) (w := d • q w) ee (by rw [smul_mul_smul_comm, hd, one_smul, a])
    (by rw [smul_mul_smul_comm, mul_comm d, hd, one_smul, b]) (by rw [mul_smul_comm, ← smul_sub]; exact nil.smul c)] with n h
  simp only [← map_smul, ← map_pow, ← map_mul, eq] at h
  exact ⟨((d • w) ^ n : End X), h⟩

theorem Fit.natural {e a : X ⟶ X} {e' a' : Y ⟶ Y} (h : Fit 𝔟 i e a) (h' : Fit 𝔟 j e' a') {f : Mat X Y} (ch : IsChainMapMod 𝔟 n f)
    (c : Inter 𝔟 n f a a') (l : i + n = j) : f i j ∘ₗ (e.f i).hom - (e'.f j).hom ∘ₗ f i j ∈ nulls X Y 𝔟 i j := by
  obtain ⟨b, ab, -, ae, -⟩ := h
  obtain ⟨b', -, ba, -, ea⟩ := h'
  have c := c.entry i j
  have x := sub_mem (post (𝟙 _ - e') (sub_mem (pre b c) (ch.post_nulls ab j))) (pre b (ch.pre_nulls ea i))
  have y := add_mem (pre (𝟙 _ - e) (add_mem (post b' c) (ch.pre_nulls ba i))) (post b' (ch.post_nulls ae j))
  ent add_mem x y

end ArtinAllFields.CyclicPatchedModules.Compression₂
