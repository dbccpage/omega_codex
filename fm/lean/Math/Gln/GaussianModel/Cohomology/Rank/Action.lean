import Gln.GaussianModel.Cohomology.Rank.GenericOperator
import Gln.GaussianModel.Cohomology.Rank.Ultraproduct
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.CategoryTheory.Functor.OfSequence

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianCohomology
open CategoryTheory RamanujanBound FormsAsCovers.Hall Filter
variable {k : Type} [Field k] {C : Type*} [Category C] [Abelian C] [SemiLength C] [Linear k C] {X : C} {A B R N : Type} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring R] [Norm R] [Neumann R] [Algebra k R] [Ring N] [Norm N] [Neumann N] [Algebra k N]

namespace Splitting

theorem exists_union {A : ℕ → Type} [∀ n, Ring (A n)] [∀ n, Algebra k (A n)] (φ : ∀ n, A n →ₐ[k] A (n + 1)) (i : ∀ n, (⇑(φ n)).Injective) :
    ∃ (U : Type) (_ : Ring U) (_ : Algebra k U) (ψ : ∀ n, A n →ₐ[k] U), (∀ n x, ψ (n + 1) (φ n x) = ψ n x) ∧ (∀ n, (⇑(ψ n)).Injective) ∧
      ∀ u, ∀ᶠ n in atTop, ∃ x, ψ n x = u := by
  obtain ⟨f, d, s⟩ : ∃ f : ∀ i j, i ≤ j → A i →ₐ[k] A j, DirectedSystem A (f · · ·) ∧ ∀ n, f n (n + 1) n.le_succ = φ n :=
    let F := Functor.ofSequence fun n => AlgCat.ofHom (φ n)
    ⟨fun _ _ h => (F.map (homOfLE h)).hom, ⟨fun i x => congr($(F.map_id i).hom x), fun _ _ _ a b x => congr($(F.map_comp (homOfLE a) (homOfLE b)).hom x).symm⟩,
      fun n => congr($(Functor.ofSequence_map_homOfLE_succ (fun n => AlgCat.ofHom (φ n)) n).hom)⟩
  refine ⟨DirectLimit A f, inferInstance, inferInstance, DirectLimit.Algebra.of A f, fun n x => s n ▸ (DirectLimit.eq_of_le (f := f) ⟨n, x⟩ _ _).symm,
    DirectLimit.mk_injective f fun m n l => ?_, DirectLimit.induction f fun m x => (eventually_ge_atTop m).mono fun n l => ⟨_, (DirectLimit.eq_of_le (f := f) ⟨m, x⟩ n l).symm⟩⟩
  induction n, l using Nat.le_induction with
  | base => exact fun x y e => (d.map_self x).symm.trans (e.trans (d.map_self y))
  | succ n l h => exact fun x y e => h (i n (s n ▸ (d.map_map l n.le_succ x).trans (e.trans (d.map_map l n.le_succ y).symm)))

theorem exists_glued {T : ℕ → Type} {S : Type} (φ : ∀ n, T n → T (n + 1)) (ψ : ∀ n, T n → S) (w : ∀ n x, ψ (n + 1) (φ n x) = ψ n x) (i : ∀ n, (ψ n).Injective)
    (r : ∀ n, T n → ℝ) (h : ∀ n x, r (n + 1) (φ n x) = r n x) : ∃ f : S → ℝ, ∀ n x, f (ψ n x) = r n x := by
  have key (m x) : ∀ n ≥ m, ∃ y, ψ n y = ψ m x ∧ r n y = r m x := Nat.le_induction ⟨x, rfl, rfl⟩ fun n _ ⟨y, e⟩ => ⟨φ n y, by rwa [w, h]⟩
  refine ⟨_, fun n x => Function.FactorsThrough.extend_apply (f := fun p : Sigma T => ψ p.1 p.2) (g := fun p => r p.1 p.2) (fun p q e => ?_) 0 ⟨n, x⟩⟩
  obtain ⟨y, a, b⟩ := key p.1 p.2 _ (le_max_left _ q.1)
  obtain ⟨z, c, d⟩ := key q.1 q.2 _ (le_max_right p.1 _)
  exact b.symm.trans (i _ (a.trans (e.trans c.symm)) ▸ d)

theorem exists_regular {C : LenCat k} {X : C} (σ : R →ₐ[k] End X) : ∃ (U : Type) (_ : Ring U) (_ : Algebra k U) (ψ : End X →ₐ[k] U) (r : _) (ν : U → ℝ),
    IsMatrixRank (A := U) r ∧ (∀ b, r Unit Unit b = ν (b () ())) ∧ (∀ (ι κ : Type) [Fintype ι] [Fintype κ] (b : Matrix κ ι (End X)), r _ _ (b.map ψ) = rank (mat (.id _) b)) ∧
    ν 0 = 0 ∧ ν 1 = len X ∧ ∀ f g, (ν (f + g) ≤ ν f + ν g ∧ ν (f * g) ≤ ν f ∧ ν (f * g) ≤ ν g) ∧ (∀ h, ν (f * g) + ν (g * h) ≤ ν g + ν (f * g * h)) ∧
      ∃ y θ, f * y * f = f ∧ min (ν g) (ν f) ≤ ν (f * θ * g) ∧
        ((∀ x, Commute (ψ (σ x)) f) → (∀ x, Commute (ψ (σ x)) g) → ∀ x, Commute (ψ (σ x)) y ∧ Commute (ψ (σ x)) θ) := by
  choose D Y φ keeps step using fun s : Σ (C : LenCat k) (X : C), R →ₐ[k] End X => exists_step s.2.2
  let s (n : ℕ) : Σ (C : LenCat k) (X : C), R →ₐ[k] End X := n.rec ⟨C, X, σ⟩ fun _ s => ⟨D s, Y s, (φ s).comp s.2.2⟩
  obtain ⟨U, _, _, ψ, w, i, late⟩ := exists_union (A := fun n => End (s n).2.1) (fun n => φ (s n)) fun n => (injective_iff_map_eq_zero _).2 fun f z =>
    rank_eq_zero_iff.1 ((Keeps.rank_eq (keeps (s n)) f).symm.trans (rank_eq_zero_iff.2 z))
  choose r e using fun (κ ι : Type) [Fintype κ] [Fintype ι] => exists_glued (T := fun n => Matrix κ ι (End (s n).2.1)) (fun n b => b.map (φ (s n))) (fun n b => b.map (ψ n))
    (fun n _ => Matrix.ext fun _ _ => w n _) (fun n => Matrix.map_injective (i n)) (fun _ b => rank (mat (.id _) b)) fun n b => keeps (s n) b
  obtain ⟨ν, hν⟩ : ∃ ν : U → ℝ, ∀ b, r Unit Unit b = ν (b () ()) := ⟨fun u => r Unit Unit (.of fun _ _ => u), fun _ => rfl⟩
  have v (n f) : ν (ψ n f) = rank f.asHom := (hν _).symm.trans ((e Unit Unit n (.of fun _ _ => f)).trans (rank_mat_unit ..))
  have c (n x f) : Commute (ψ 0 (σ x)) (ψ n f) ↔ Commute ((s n).2.2 x) f := by
    rw [← show ψ n ((s n).2.2 x) = ψ 0 (σ x) from n.rec rfl fun n h => (w n _).trans h]; exact commute_map_iff (i n)
  have all {ι κ : Type} [Fintype ι] [Fintype κ] (b : Matrix κ ι U) : ∀ᶠ n in atTop, ∃ a : Matrix κ ι _, a.map (ψ n) = b :=
    (eventually_all.2 fun i => eventually_all.2 fun j => late (b i j)).mono fun n h => by choose a h using h; exact ⟨a, Matrix.ext h⟩
  refine ⟨U, _, _, ψ 0, r, ν, ⟨fun a b d => ?_, fun a b => ?_⟩, hν, fun _ _ _ _ => e _ _ 0, by rw [← map_zero (ψ 0), v]; exact rank_zero,
    by rw [← map_one (ψ 0), v]; exact rank_id _, fun f g => ⟨?_, fun h => ?_, ?_⟩⟩
  · obtain ⟨n, ⟨a, rfl⟩, ⟨b, rfl⟩, d, rfl⟩ := ((all a).and ((all b).and (all d))).exists
    rw [← Matrix.map_mul, ← Matrix.map_mul, e, e]; exact rank_mat_le ..
  · obtain ⟨n, ⟨a, rfl⟩, b, rfl⟩ := ((all a).and (all b)).exists
    rw [e, e, ← (isMatrixRank_mat _).blocks, ← e]; simp [Matrix.fromBlocks_map]
  · obtain ⟨n, ⟨f, rfl⟩, g, rfl⟩ := ((late f).and (late g)).exists
    simp only [← map_add, ← map_mul, v]; exact ⟨rank_add_le .., rank_comp_le_right .., rank_comp_le_left ..⟩
  · obtain ⟨n, ⟨f, rfl⟩, ⟨g, rfl⟩, h, rfl⟩ := ((late f).and ((late g).and (late h))).exists
    simp only [← map_mul, v]; exact (add_comm ..).trans_le (RamanujanBound.rank_frobenius h g f)
  · obtain ⟨n, ⟨f, rfl⟩, g, rfl⟩ := ((late f).and (late g)).exists
    obtain ⟨y, θ, h⟩ := step (s n) f g
    refine ⟨ψ (n + 1) y, ψ (n + 1) θ, ?_, ?_, fun a b x =>
      (h.2.2 (fun x => (c n x f).1 (a x)) (fun x => (c n x g).1 (b x)) x).imp (c (n + 1) x y).2 (c (n + 1) x θ).2⟩
    · rw [← w n f, ← map_mul, ← map_mul]; exact congrArg _ h.1
    · rw [v, v, ← w n f, ← w n g, ← map_mul, ← map_mul, v]; exact h.2.1

end Splitting

theorem exists_wild (P : Pairing k R B A) (ρ : A →ₐ[k] End X) (pos : 0 < len X) : ∃ (W : Wild k R) (φ : A →ₐ[k] W.Joint) (ψ : B →ₐ[k] W),
    (∀ x, φ (P.left x) = W.pair.left x) ∧ (∀ b, φ (P.right b) = W.pair.right (ψ b)) ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : Matrix κ ι A), rank (mat ρ.toRingHom b) = len X * mrank (b.map φ) := by
  obtain ⟨D, Y, σ, same⟩ := exists_lenCat_action ρ
  obtain ⟨U, _, _, ψ, r, ν, m, hν, e, zero, one, h⟩ := Splitting.exists_regular (σ.comp P.left)
  rw [show len Y = len X by simpa [rank_mat_unit] using same (1 : Matrix Unit Unit A)] at one
  choose le frob y θ reg mix comm using h
  have : RegularRing U := ⟨fun f => ⟨_, reg f f⟩⟩
  have d {a b : ℝ} (h : a ≤ b) := div_le_div_of_nonneg_right h pos.le
  have prime (f g) (ε) (p : 0 < ε) : ν f / len X * (ν g / len X) ≤ ν (f * θ f g * g) / len X + ε := by
    have b (f) : 0 ≤ ν f / len X ∧ ν f / len X ≤ 1 := ⟨by simpa [zero] using d (le f 0).2.1, by simpa [one, pos.ne'] using d (le 1 f).2.1⟩
    rcases min_le_iff.1 (mix f g) with l | l <;> nlinarith [d l, b f, b g]
  let Q : PreNeumann U := ⟨(ν · / len X), by simp [zero], by simp [one, pos.ne'], fun f g => (d (le f g).1).trans (add_div ..).le, fun f g => d (le f g).2.1,
    fun f g => d (le f g).2.2, fun f g h => by simpa only [add_div] using d (frob f g h), fun f _ p => ⟨y f f, by simpa [reg, zero]⟩, fun f g ε p => ⟨_, prime f g ε p⟩⟩
  let Z := Subalgebra.centralizer k (.range fun x => ψ (σ.comp P.left x))
  have z {f} : f ∈ Z ↔ ∀ x, Commute (ψ (σ.comp P.left x)) f := Set.forall_mem_range
  replace comm (f g : Z) := forall_and.1 (comm f g (z.1 f.2) (z.1 g.2))
  let L : PreNeumann Z := ⟨(Q.rank ·), Q.zero, Q.one, (Q.add_le · ·), (Q.mul_le_left · ·), (Q.mul_le_right · ·), (Q.frobenius · · ·),
    fun f _ p => ⟨⟨_, z.2 (comm f f).1⟩, by simpa [reg, Q.zero]⟩, fun f g ε p => ⟨⟨_, z.2 (comm f g).2⟩, prime f g ε p⟩⟩
  obtain ⟨j, w⟩ := L.exists_algLift ((Q.alg k).comp Z.val) fun f => (Q.norm_of f).le
  refine ⟨⟨.of L.Completion, .of Q.Completion, (Q.alg k).comp (ψ.comp (σ.comp P.left)), j,
      fun x => L.commute_of j.toRingHom (Neumann.norm_map _) fun f => show Commute _ (j _) from w f ▸ (z.1 f.2 x).map Q.of⟩,
    (Q.alg k).comp (ψ.comp σ), (L.alg k).comp ((ψ.comp (σ.comp P.right)).codRestrict Z fun b => z.2 fun x => (P.commute x b).map (ψ.comp σ)),
    fun _ => rfl, fun _ => Eq.symm (w _), fun b => (same b).symm.trans ((e _ _ (b.map σ)).symm.trans ?_)⟩
  have n := isMatrixRank_mrank.comap Q.of
  exact IsMatrixRank.eq_of_regular m (r' := fun _ _ _ _ b => len X * mrank (b.map Q.of)) ⟨fun a b c => mul_le_mul_of_nonneg_left (n.mul_le a b c) pos.le,
    fun a b => by rw [n.blocks, mul_add]⟩ (fun b => by rw [hν, mrank_unique, Matrix.map_apply, Q.norm_of]; exact (mul_div_cancel₀ _ pos.ne').symm) _

theorem exists_neumann (ρ : A →ₐ[k] End X) (pos : 0 < len X) : ∃ (N : NeumannAlg k) (φ : A →ₐ[k] N),
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : Matrix κ ι A), rank (mat ρ.toRingHom b) = len X * mrank (b.map φ) := by
  let _ := Neumann.trivialNorm k; have := Neumann.of_divisionRing k
  obtain ⟨W, φ, -, -, -, h⟩ := exists_wild (Pairing.unit k A).symm ρ pos
  exact ⟨_, φ, h⟩

open scoped ModuleCat.Algebra in
variable (k N) in
theorem Neumann.exists_action : ∃ (C : LenCat k) (X : C) (_ : N →ₐ[k] End X), len X = 1 := by
  let ρ : N →ₐ[k] End (Spaces.of Nᵐᵒᵖ Nᵐᵒᵖ) := .ofLinearMap ⟨⟨fun x => ObjectProperty.homMk (ModuleCat.ofHom (.toSpanSingleton _ _ (.op x))),
    fun _ _ => ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun v : Nᵐᵒᵖ => mul_add v _ _))⟩,
    fun c x => ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun v : Nᵐᵒᵖ => (mul_smul_comm c v (.op x)).trans (Algebra.smul_def ..)))⟩
    (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun v : Nᵐᵒᵖ => mul_one v)))
    fun x y => ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun v : Nᵐᵒᵖ => (mul_assoc v (.op y) (.op x)).symm))
  obtain ⟨D, Y, σ, h⟩ := exists_lenCat_action ρ
  exact ⟨D, Y, σ, by simpa [rank_mat_unit, Spaces.len_eq] using h (1 : Matrix Unit Unit N)⟩

theorem Pairing.exists_wild (P : Pairing k R B N) : ∃ (W : Wild k R) (φ : N →ₐ[k] W.Joint) (ψ : B →ₐ[k] W),
    (∀ x, φ (P.left x) = W.pair.left x) ∧ ∀ b, φ (P.right b) = W.pair.right (ψ b) := by
  obtain ⟨C, X, ρ, e⟩ := Neumann.exists_action k N
  obtain ⟨W, φ, ψ, a, b, -⟩ := GaussianCohomology.exists_wild P ρ (e ▸ one_pos)
  exact ⟨W, φ, ψ, a, b⟩

theorem Neumann.exists_amalgam₂ (φ : A →ₐ[k] R) (ψ : A →ₐ[k] N) (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : Matrix κ ι A), mrank (b.map φ) = mrank (b.map ψ)) :
    ∃ (M : NeumannAlg k) (f : R →ₐ[k] M) (g : N →ₐ[k] M), ∀ a, f (φ a) = g (ψ a) := by
  obtain ⟨C, X, ρ, a⟩ := exists_action k R
  obtain ⟨D, Y, σ, b⟩ := exists_action k N
  obtain ⟨g, τ, t⟩ := exists_genericMap (ρ.comp φ).toRingHom (σ.comp ψ).toRingHom k (ρ.comp φ).commutes (σ.comp ψ).commutes
  have := t.isIso fun m => (rank_mat_neumann ρ.toRingHom (m.map φ)).trans (by rw [a, h, ← b]; exact (rank_mat_neumann σ.toRingHom _).symm)
  let c : End (g.J.obj X) →ₐ[k] End (g.J'.obj Y) := .ofLinearMap (Linear.homCongr k (asIso τ) (asIso τ)).toLinearMap 
    (show (inv τ ≫ 𝟙 _) ≫ τ = 𝟙 _ by simp) fun (x y : _ ⟶ _) => show (inv τ ≫ y ≫ x) ≫ τ = ((inv τ ≫ y) ≫ τ) ≫ (inv τ ≫ x) ≫ τ by simp
  let u := c.comp ((mapEndAlg k g.J.toFunctor X).comp ρ)
  let v := (mapEndAlg k g.J'.toFunctor Y).comp σ
  let π := FreeAlgebra.lift k (Sum.elim u v)
  have : Small.{0} π.range := small_of_surjective π.rangeRestrict_surjective
  have m (o) : Sum.elim u v o ∈ π.range := ⟨FreeAlgebra.ι k o, FreeAlgebra.lift_ι_apply ..⟩
  obtain ⟨M, χ, -⟩ := exists_neumann (π.range.val.comp (Shrink.algEquiv.{0} k π.range).toAlgHom) (by simp [len_obj g.J'.toFunctor, b])
  let χ := χ.comp (Shrink.algEquiv.{0} k π.range).symm.toAlgHom
  exact ⟨M, χ.comp (u.codRestrict _ fun x => m (.inl x)), χ.comp (v.codRestrict _ fun x => m (.inr x)), fun x => congrArg χ (Subtype.ext
    ((Category.assoc ..).trans ((IsIso.inv_comp_eq τ).2 (t.comm x))))⟩

theorem Neumann.exists_amalgam {I : Type} (N : I → NeumannAlg k) (φ : ∀ i, A →ₐ[k] N i)
    (h : ∀ (i j) {ι κ : Type} [Fintype ι] [Fintype κ] (b : Matrix κ ι A), mrank (b.map (φ i)) = mrank (b.map (φ j))) :
    ∃ (M : NeumannAlg k) (ψ : ∀ i, N i →ₐ[k] M), ∀ i j a, ψ i (φ i a) = ψ j (φ j a) := by
  classical
  rcases isEmpty_or_nonempty I with _ | ⟨⟨o⟩⟩
  · let _ := trivialNorm k; have := of_divisionRing k; exact ⟨.of k, isEmptyElim, isEmptyElim⟩
  have stage (s : Finset I) : ∃ (M : NeumannAlg k) (f : N o →ₐ[k] M), ∀ i ∈ s, ∃ g : N i →ₐ[k] M, ∀ a, g (φ i a) = f (φ o a) := by
    induction s using Finset.induction with
    | empty => exact ⟨N o, .id .., by simp⟩
    | insert i s _ ih =>
      obtain ⟨M, f, ih⟩ := ih
      obtain ⟨E, u, v, e⟩ := exists_amalgam₂ (φ i) (f.comp (φ o)) fun b => (h i o b).trans (mrank_map _ f).symm
      exact ⟨E, v.comp f, (Finset.forall_mem_insert ..).2 ⟨⟨u, e⟩, fun j m => let ⟨g, e⟩ := ih j m; ⟨v.comp g, fun a => congrArg v (e a)⟩⟩⟩
  choose M f g e using stage
  let U : Ultrafilter (Finset I) := .of atTop
  have key (i) {x y : ∀ s, M s} (h : ∀ s, i ∈ s → x s = y s) : Ultra.mk U x = Ultra.mk U y :=
    Ultra.mk_congr U (Ultrafilter.of_le _ ((eventually_ge_atTop {i}).mono (by simpa using h)))
  refine ⟨.of (Ultra U fun s => M s), fun i => .ofLinearMap ((Ultra.alg U k).toLinearMap ∘ₗ .pi fun s => if m : i ∈ s then (g s i m).toLinearMap else 0)
    ((key i ?_).trans (map_one _)) fun x y => (key i ?_).trans (map_mul ..), fun i j a => (key i (y := fun s => f s (φ o a)) ?_).trans (key j ?_)⟩ <;> simp +contextual [e]

end GaussianCohomology
