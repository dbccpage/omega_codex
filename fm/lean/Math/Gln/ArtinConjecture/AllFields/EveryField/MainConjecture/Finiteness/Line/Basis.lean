import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Patching
noncomputable section
namespace ArtinAllFields.EF.MC.TupleFiniteness.FinitenessOnLine
open CategoryTheory HomologicalComplex Sh.PatchedBaseChange Function
open scoped Matrix
variable {A A' M N P : Type} [CommRing A] [CommRing A'] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
  {r : ℕ} {Y Z : ArtinAllFields.OperatorCalculus.Cx A} {Y' : ArtinAllFields.OperatorCalculus.Cx A'} {d : ℤ} {w : A} {φ : A →+* A'}

variable (r Y d w) in
structure Bas where
  v : Fin r → Y.X d
  ℓ : Fin r → Y.X d →ₗ[A] A
  cyc : ∀ i, (Y.d d (d + 1)).hom (v i) = 0
  cocyc : ∀ i y, ℓ i ((Y.d (d - 1) d).hom y) = 0
  dual : ∀ i k, ℓ i (v k) = if i = k then 1 else 0
  a : Y.X d →ₗ[A] Y.X (d - 1)
  b : Y.X (d + 1) →ₗ[A] Y.X d
  eq : ∀ y, (Y.d (d - 1) d).hom (a y) + b ((Y.d d (d + 1)).hom y) = w • (y - ∑ i, ℓ i y • v i)

theorem d_map (f : Y ⟶ Z) (i j y) : (Z.d i j).hom ((f.f i).hom y) = (f.f j).hom ((Y.d i j).hom y) := congr($(f.comm i j).hom y)

theorem htpy_apply {f g : Y ⟶ Z} (h : Homotopy f g) (y) :
    (f.f d).hom y = (h.hom _ _).hom ((Y.d d (d + 1)).hom y) + (Z.d (d - 1) d).hom ((h.hom _ _).hom y) + (g.f d).hom y := by
  rw [h.comm, dNext_eq (i' := d + 1) _ rfl, prevD_eq (j' := d - 1) _ (by simp)]; rfl

theorem lift_range [Module.Projective A P] (g : M →ₗ[A] N) (f : P →ₗ[A] N) (h : ∀ x, f x ∈ g.range) : ∃ a : P →ₗ[A] M, ∀ x, g (a x) = f x :=
  (Module.projective_lifting_property g.rangeRestrict (f.codRestrict _ h) g.surjective_rangeRestrict).imp fun _ e x => congrArg Subtype.val (LinearMap.congr_fun e x)

theorem exists_sat [IsDomain A] [IsPrincipalIdealRing A] [Module.Finite A M] (N : Submodule A M) : ∃ (r : ℕ) (q : M →ₗ[A] Fin r → A) (s : _ →ₗ[A] M) (w : A),
    w ≠ 0 ∧ (∀ x, q (s x) = x) ∧ (∀ x ∈ N, q x = 0) ∧ ∀ x, w • (x - s (q x)) ∈ N := by
  obtain ⟨r, q, sur, k⟩ : ∃ (r : ℕ) (q : M →ₗ[A] Fin r → A), Surjective q ∧ ∀ x, q x = 0 ↔ N.mkQ x ∈ Submodule.torsion A _ := by
    let T := Submodule.torsion A (M ⧸ N)
    have e := (Module.finBasis A (_ ⧸ T)).equivFun
    exact ⟨_, e.toLinearMap ∘ₗ T.mkQ ∘ₗ N.mkQ, e.surjective.comp (T.mkQ_surjective.comp N.mkQ_surjective), fun x => e.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero _)⟩
  obtain ⟨s, hs⟩ := lift_range q .id sur
  obtain ⟨w, h, ne⟩ := Submodule.annihilator_top_inter_nonZeroDivisors (Submodule.torsion_isTorsion (R := A) (M := M ⧸ N))
  refine ⟨r, q, s, w, nonZeroDivisors.ne_zero ne, hs, fun x m => ?_, fun x => (Submodule.Quotient.mk_eq_zero _).1 ?_⟩
  · rw [k, N.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 m]; exact zero_mem _
  exact congrArg Subtype.val (Submodule.mem_annihilator.1 h ⟨_, (k (x - s (q x))).1 (by simp [hs])⟩ trivial)

variable (Y d) in
theorem exists_bas [IsDomain A] [IsPrincipalIdealRing A] [∀ i, Module.Free A (Y.X i)] [∀ i, Module.Finite A (Y.X i)] : ∃ r, ∃ w ≠ 0, Nonempty (Bas r Y d w) := by
  obtain ⟨ρ, z, fix⟩ : ∃ ρ : Y.X d →ₗ[A] Y.X d, (∀ y, (Y.d d (d + 1)).hom (ρ y) = 0) ∧ ∀ y, (Y.d d (d + 1)).hom y = 0 → ρ y = y := by
    obtain ⟨_, q, s, w, ne, -, a, b⟩ := exists_sat (Y.d d (d + 1)).hom.ker
    exact ⟨.id - s ∘ₗ q, fun y => by simpa [ne] using b y, fun y h => by simp [a y h]⟩
  obtain ⟨_, q, s, u, u0, -, k, h⟩ := exists_sat (Y.d d (d + 1)).hom.range
  obtain ⟨b, hb⟩ := lift_range _ (u • (.id - s ∘ₗ q)) h
  replace hb (y) := fix (b ((Y.d d (d + 1)).hom y) - u • y) (by simp [hb, k _ ⟨y, rfl⟩])
  obtain ⟨r, q, s, w, w0, qs, k, h⟩ := exists_sat ((Y.d (d - 1) d).hom.range.comap ρ)
  obtain ⟨a, ha⟩ := lift_range (Y.d (d - 1) d).hom (ρ ∘ₗ (w • (.id - s ∘ₗ q))) h
  have qρ (y) : q (ρ y) = q y := by simpa [sub_eq_zero] using k (ρ y - y) ⟨0, by simp [fix _ (z y)]⟩
  refine ⟨r, _, mul_ne_zero u0 w0, ⟨fun i => ρ (s (Pi.single i 1)), fun i => .proj i ∘ₗ q, fun _ => z _,
    fun i y => congrFun (k _ ⟨y, (fix _ congr($(Y.d_comp_d _ d (d + 1)).hom y)).symm⟩) i, by simp [qρ, qs, Pi.single_apply], u • a, w • (b - ρ ∘ₗ b), fun y => ?_⟩⟩
  have e := congr(ρ (s $((Pi.basisFun A _).sum_repr (q y))))
  simp [ha] at e hb ⊢
  rw [e]; linear_combination (norm := module) -w • hb y

namespace Bas
variable (β : Bas r Y d w)

def mat : (Y ⟶ Y) →+ Matrix (Fin r) (Fin r) A := .mk' (fun T => .of fun i k => β.ℓ i ((T.f d).hom (β.v k))) fun _ _ => Matrix.ext fun i _ => (β.ℓ i).map_add _ _
theorem mat_apply (T i k) : β.mat T i k = β.ℓ i ((T.f d).hom (β.v k)) := rfl
theorem mat_id : β.mat (𝟙 _) = 1 := Matrix.ext β.dual
theorem mat_null {T} (h : ArtinAllFields.OperatorCalculus.Htpy T 0) : β.mat T = 0 := by ext; simp [mat_apply, htpy_apply h.some, β.cyc, β.cocyc]

theorem on_cycle (T : Y ⟶ Y) {y} (h : (Y.d d (d + 1)).hom y = 0) (i) : w * β.ℓ i ((T.f d).hom y) = w * ∑ k, β.mat T i k * β.ℓ k y := by
  have := congr(β.ℓ i ((T.f d).hom $((β.eq y).symm)))
  rw [h, map_zero, add_zero, ← d_map, β.cocyc] at this
  simpa [mul_sub, sub_eq_zero, mat_apply, mul_comm (β.ℓ _ y)] using this

theorem mat_comp (T U : Y ⟶ Y) : w • β.mat (U ≫ T) = w • (β.mat T * β.mat U) :=
  Matrix.ext fun i k => β.on_cycle T (y := (U.f d).hom (β.v k)) (by rw [d_map, β.cyc, map_zero]) i

include β in
theorem retract {ι : Y ⟶ Z} {π} (e : ι ≫ π = 𝟙 _) (h : Homotopy (π ≫ ι) (𝟙 _)) : Nonempty (Bas r Z d w) := by
  refine ⟨fun i => (ι.f d).hom (β.v i), fun i => β.ℓ i ∘ₗ (π.f d).hom, fun i => by rw [d_map, β.cyc, map_zero], fun i y => by rw [LinearMap.comp_apply, ← d_map, β.cocyc],
    fun i k => congr(β.mat $e i k).trans (β.dual i k), (ι.f _).hom ∘ₗ β.a ∘ₗ (π.f _).hom - w • (h.hom _ _).hom, (ι.f _).hom ∘ₗ β.b ∘ₗ (π.f _).hom - w • (h.hom _ _).hom, fun y => ?_⟩
  have a := congr((ι.f d).hom $(β.eq ((π.f d).hom y)))
  have b := htpy_apply h y
  simp [d_map] at a b ⊢
  linear_combination (norm := module) a + w • b

def Over (m : SemilinearChainMap₂ φ Y Y') {w'} (γ : Bas r Y' d w') : Prop := (∀ i, γ.v i = m.f d (β.v i)) ∧ ∀ i y, γ.ℓ i (m.f d y) = φ (β.ℓ i y)

theorem exists_over {m : SemilinearChainMap₂ φ Y Y'} (h : ∀ n, Univ (m.f n)) : ∃ γ : Bas r Y' d (φ w), β.Over m γ := by
  obtain ⟨a, ha⟩ := (h _).lift ((m.f _).comp β.a)
  obtain ⟨b, hb⟩ := (h _).lift ((m.f _).comp β.b)
  choose s hs using fun l => (h d).lift (φ.toSemilinearMap.comp (β.ℓ l))
  refine ⟨⟨fun l => m.f d (β.v l), s, by simp [m.d, β.cyc], fun i => (h _).ext (s i ∘ₗ _) 0 (by simp [m.d, hs, β.cocyc]), by simp [hs, β.dual], a, b, fun y => ?_⟩, fun _ => rfl, hs⟩
  simpa using (h d).ext ((Y'.d _ d).hom ∘ₗ a + b ∘ₗ (Y'.d d _).hom) (φ w • (.id - ∑ l, (s l).smulRight (m.f d (β.v l))))
    (fun v => by simpa [ha, hb, hs, m.d] using congrArg (m.f d) (β.eq v)) y

variable {β} in
theorem Over.mat {m : SemilinearChainMap₂ φ Y Y'} {w'} {γ : Bas r Y' d w'} (h : β.Over m γ) {T T'} (s : m.IsCommutingSemilinearSquare m T T') : γ.mat T' = (β.mat T).map φ := by
  ext; rw [mat_apply, h.1, s, h.2]; rfl

def pi {I : Type} {B : I → Type} [∀ i, CommRing (B i)] {Y : ∀ i, ArtinAllFields.OperatorCalculus.Cx (B i)} {w : ∀ i, B i} (β : ∀ n, Bas r (Y n) d (w n)) : Bas r (ArtinAllFields.OperatorCalculus.pi Y) d w where
  v i n := (β n).v i
  ℓ i := piLin fun n => (β n).ℓ i
  cyc i := funext fun n => (β n).cyc i
  cocyc i y := funext fun n => (β n).cocyc i (y n)
  dual i k := funext fun n => ((β n).dual i k).trans (by split_ifs <;> rfl)
  a := piLin fun n => (β n).a
  b := piLin fun n => (β n).b
  eq y := funext fun n => ((β n).eq (y n)).trans (congrArg (fun z => w n • (y n - z)) (Finset.sum_apply n .univ fun i n => (β n).ℓ i (y n) • (β n).v i).symm)

end ArtinAllFields.EF.MC.TupleFiniteness.FinitenessOnLine.Bas
