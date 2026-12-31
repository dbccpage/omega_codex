import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.GaloisForms.ModelDeterminants
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.StrictConditions

namespace ArtinSoluble.Lines
open Matrix

variable {p : ℕ} {A R N ι ι' ν m n m' n' : Type} [CommRing A] [CommRing R] [Algebra A R] [AddCommGroup N] [Module R N]
  [Fintype ν] [DecidableEq ν] [Fintype n] [Fintype n'] {E : ImagQuad p} {K : LimitField p} {ρ : MatRep K.toSubgroup ν R}
  {S T Z : Set (Place p)} {Q : ι → Marked p} {ℓ : ι → ν → R} {z z' : Place p}

theorem presents_of_rel {I : Type} {F : Families A R I ν} {D : Matrix m n R}
    (r : ∀ (N : Type) [AddCommGroup N] [Module R N], (n → N) → (I → ν → N) → Prop)
    (hF : ∀ (N N' : Type) [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower A R N] [AddCommGroup N'] [Module R N']
      [Module A N'] [IsScalarTower A R N'] (f : N →ₗ[R] N') x, ∀ b ∈ F N, r N x b →
        (fun t i => f (b t i)) ∈ F N' ∧ r N' (fun j => f (x j)) fun t i => f (b t i))
    (h : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower A R N],
      (∀ x, mvec D x = 0 → ∃ b ∈ F N, r N x b) ∧ (∀ b ∈ F N, ∃ x, mvec D x = 0 ∧ r N x b) ∧
        ∀ x x', mvec D x = 0 → mvec D x' = 0 → ∀ b ∈ F N, ∀ b' ∈ F N, r N x b → r N x' b' → (x = x' ↔ b = b')) :
    ∃ u, Presents F D u ∧ ∀ (N : Type) [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower A R N] x,
      mvec D x = 0 → r N x fun t => mvec (u t) x := by
  classical
  obtain ⟨b, hb, hr⟩ := (h _).1 _ (RowCoker.rel D)
  choose u hu using fun t => DetForm.exists_act_univ D (b t)
  obtain rfl : (fun t => mvec (u t) (RowCoker.gen D)) = b := funext hu
  have key : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower A R N] x,
      mvec D x = 0 → (fun t => mvec (u t) x) ∈ F N ∧ r N x fun t => mvec (u t) x := fun N _ _ _ _ x hx => by
    obtain ⟨f, -, rfl⟩ := (RowCoker.bijOn N D).surjOn hx
    simpa only [map_matVec] using hF _ N f _ _ hb hr
  refine ⟨u, fun N _ _ _ _ => ⟨fun x hx => (key N x hx).1, fun x hx y hy =>
    ((h N).2.2 x y hx hy _ (key N x hx).1 _ (key N y hy).1 (key N x hx).2 (key N y hy).2).2, fun b hb => ?_⟩,
    fun N _ _ _ _ x hx => (key N x hx).2⟩
  obtain ⟨x, hx, hr⟩ := (h N).2.1 b hb
  exact ⟨x, hx, ((h N).2.2 x x hx hx _ (key N x hx).1 b hb (key N x hx).2 hr).1 rfl⟩

variable [Fact p.Prime] [IsNoetherianRing A]

theorem bijOn_strict {R : Type} [CommRing R] [Module R N] [Module A N] {π : Representation R K.toSubgroup N} {J}
    (hπ : ∀ x, IsContCocycle A π J (cobd π x)) (hZ : IsStable K Z) (hz : z ∈ Z) (hQ : IsNew K Z Q) :
    Set.BijOn (fun b : Place p × Place p → N => ((Z ×ˢ Z).indicator b, fun i => b ((Q i).w, z)))
      {b | IsSymbol A π J (Z ∪ primes K Q) b}
      {x | IsSymbol A π J Z x.1 ∧ ∀ i, x.1 (z, inK K (Q i).τ • z) = π (inK K (Q i).τ) (x.2 i) - x.2 i ∧
        x.1 (z, inK K (Q i).φ • z) = π (inK K (Q i).φ) (x.2 i) - x.2 i} := by
  convert SymbolUnion.bijOn hπ (stable hZ) hz (Z' := Z ∪ primes K Q) (fun _ => or_congr_right mem_primes) hQ.not_mem
    (fun i j g => hQ.inj i j g g.2) using 1
  exact Set.ext fun x => and_congr_right fun a => forall_congr' fun i =>
    (trivial_iff (a.cocycle (stable hZ) hz) (hπ _) (hQ.deep i)).symm

variable [Fintype ι] [DecidableEq ι] {M : GalMat R ι} {X Y : ι → R}

theorem matVec_strict (x : _ → N) : mvec (M.strict X Y) x = 0 ↔ mvec (fromRows M.B (M.rows X Y)) (x ∘ .inl) = 0 ∧
    ∀ i, mvec M.C (x ∘ .inl) (.inl i) = X i • x (.inr i) ∧ mvec M.C (x ∘ .inl) (.inr i) = -(Y i • x (.inr i)) := by
  have : mvec (M.strict X Y) x = Sum.elim (Sum.elim (mvec M.B (x ∘ .inl))
      fun i => mvec M.C (x ∘ .inl) (.inr i) + Y i • x (.inr i)) fun i => -mvec M.C (x ∘ .inl) (.inl i) + X i • x (.inr i) := by
    ext ((i | i) | i) <;> rw [mvec, Fintype.sum_sum_type] <;> simp [GalMat.strict, diagonal_apply, mvec, -Fintype.sum_sum_type]
  rw [this, rows_eq_zero]
  simp only [funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, neg_add_eq_zero, mvec_rows_apply]
  simp only [add_eq_zero_iff_eq_neg]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, fun i => by rw [b, c]; module⟩, fun i => ⟨c i, b i⟩⟩,
    fun ⟨⟨a, _⟩, c⟩ => ⟨⟨a, fun i => (c i).2⟩, fun i => (c i).1⟩⟩

theorem presents_strict (hM : ρ.IsGalMat A S Z Q ℓ X Y M) (hZ : IsStable K Z) (hρ : ρ.IsRep A (S ∪ primes K Q))
    (hQ : IsNew K Z Q) (hℓ : ∀ i, IsLineMat (ρ (inK K (Q i).τ)) (ρ (inK K (Q i).φ)) (ℓ i) (X i) (Y i)) :
    ∃ u, Presents (ρ.H1 A (S ∪ primes K Q) (Z ∪ primes K Q)) (M.strict X Y) u := by
  obtain ⟨z, hz, u, P, hC⟩ := isGalMat_iff.1 hM
  refine (presents_of_rel (fun N _ _ x b => (Z ×ˢ Z).indicator b = (fun t => mvec (u t) (x ∘ .inl)) ∧
    ∀ i, dot (ℓ i) (b ((Q i).w, z)) = x (.inr i)) ?_ ?_).imp fun _ h => h.1
  · intro N N' _ _ _ _ _ _ _ _ f x b hb hr
    refine ⟨IsSymbol.map hb ((f.compLeft ν).restrictScalars A) fun g x => funext (map_matVec f _ x), ?_, fun i => ?_⟩
    · ext t i
      refine Eq.trans ?_ ((congrArg (fun c => f (c t i)) hr.1).trans (map_matVec f _ _ _))
      by_cases h : t ∈ Z ×ˢ Z <;> simp [h]
    · simp [← hr.2, dot_apply]
  intro N _ _ _ _
  have bij := bijOn_strict (hρ.cobd (M := N)) hZ hz hQ
  have bl := fun i => isBlock_tensor (N := N) (hℓ i)
  simp only [matVec_strict]
  refine ⟨fun x ⟨hx, e⟩ => ?_, fun b hb => ?_, fun x x' hx hx' b hb b' hb' r r' => ⟨?_, ?_⟩⟩
  · have a : IsSymbol A (ρ.tensor N) _ Z _ := (P N).mapsTo hx
    rw [hC N _ hx] at e
    choose v h1 h2 h3 using fun i => (bl i).exists_coboundary ((commute (hQ.deep i)).map (ρ.tensor N))
      (rel (a.cocycle (stable hZ) hz) (hQ.deep i)) _ (e i).1 (e i).2
    obtain ⟨b, hb, e⟩ := bij.surjOn (a := (_, v)) ⟨a, fun i => ⟨(h2 i).symm, (h3 i).symm⟩⟩
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    exact ⟨b, hb, e1, h1⟩
  · obtain ⟨a, e⟩ := bij.mapsTo hb
    obtain ⟨x, hx, e1⟩ := (P N).surjOn a
    dsimp only at e e1
    refine ⟨Sum.elim x fun i => dot (ℓ i) (b ((Q i).w, z)), ⟨hx, fun i => ?_⟩, e1.symm, fun _ => rfl⟩
    rw [Sum.elim_comp_inl, hC N x hx, e1]
    simp only [coords, Sum.elim_inl, Sum.elim_inr, e, map_sub, MatRep.tensor_apply, dot_matVec, (hℓ i).vecMul_τ,
      (hℓ i).vecMul_φ, map_smul, LinearMap.smul_apply]
    constructor <;> module
  · rintro rfl
    have e := r.1.trans r'.1.symm
    refine bij.injOn hb hb' (Prod.ext e (funext fun i => sub_eq_zero.1 ((bl i).ker_inj _ (by simp [r.2, r'.2]) ?_)))
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub]
    exact ((bij.mapsTo hb).2 i).2.symm.trans ((congrFun e _).trans ((bij.mapsTo hb').2 i).2)
  · rintro rfl
    ext (j | i)
    · exact congrFun ((P N).injOn hx.1 hx'.1 (r.1.symm.trans r'.1)) j
    · rw [← r.2, ← r'.2]

end ArtinSoluble.Lines
