import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplex
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FiniteFreeModel
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedBaseChange
open CategoryTheory
section
variable {A B B' M M' ι : Type} [CommRing A] [CommRing B] [CommRing B'] {φ : B →+* B'} [AddCommGroup M] [Module B M] [AddCommGroup M'] [Module B' M']
  [Fintype ι] {i j k : ℤ}

structure Univ (f : M →ₛₗ[φ] M') : Prop where
  lift : ∀ {N : Type} [AddCommGroup N] [Module B' N] (g : M →ₛₗ[φ] N), ∃ g' : M' →ₗ[B'] N, ∀ v, g' (f v) = g v
  ext : ∀ {N : Type} [AddCommGroup N] [Module B' N] (g g' : M' →ₗ[B'] N), (∀ v, g (f v) = g' (f v)) → ∀ v, g v = g' v

theorem Univ.mem {f : M →ₛₗ[φ] M'} (h : Univ f) (P : Submodule B' M') (m : ∀ v, f v ∈ P) (v) : v ∈ P := by
  simpa using h.ext P.mkQ 0 (by simpa using m) v

theorem univ_of_tensor [Algebra B B'] {f : M →ₛₗ[algebraMap B B'] M'} (E : TensorProduct B B' M ≃ₗ[B'] M') (e : ∀ v, E (1 ⊗ₜ v) = f v) : Univ f := by
  refine ⟨fun {N} _ _ g => ?_, fun g g' h => E.surjective.forall.2 fun v => ?_⟩
  · let _ := Module.compHom N (algebraMap B B')
    have : IsScalarTower B B' N := .of_algebraMap_smul fun _ _ => rfl
    exact ⟨LinearMap.liftBaseChange B' (⟨g.1, g.2⟩ : M →ₗ[B] N) ∘ₗ E.symm.toLinearMap, fun v => by simp [← e]⟩
  induction v with
  | zero => simp
  | add _ _ a b => simp [a, b]
  | tmul r v => rw [TensorProduct.tmul_eq_smul_one_tmul]; simp [e, h]

variable (φ) in
structure SemilinearChainMap₂ (Y : ArtinAllFields.OperatorCalculus.Cx B) (Y' : ArtinAllFields.OperatorCalculus.Cx B') where
  f : ∀ n, Y.X n →ₛₗ[φ] Y'.X n
  d : ∀ i j v, (Y'.d i j).hom (f i v) = f j ((Y.d i j).hom v)

variable {Y Z : ArtinAllFields.OperatorCalculus.Cx B} {Y' Z' : ArtinAllFields.OperatorCalculus.Cx B'}

def SemilinearChainMap₂.IsCommutingSemilinearSquare (m : SemilinearChainMap₂ φ Y Y') (m' : SemilinearChainMap₂ φ Z Z') (t : Y ⟶ Z) (t' : Y' ⟶ Z') : Prop := ∀ n v, (t'.f n).hom (m.f n v) = m'.f n ((t.f n).hom v)

instance : Nonempty (SemilinearChainMap₂ φ Y Y') := ⟨0, by simp⟩

variable (φ Y) in
theorem exists_tens : ∃ m : SemilinearChainMap₂ φ Y ((ArtinAllFields.OperatorCalculus.tens φ).cx.obj Y), (∀ n, Univ (m.f n)) ∧ ∀ t, m.IsCommutingSemilinearSquare m t ((ArtinAllFields.OperatorCalculus.tens φ).cx.map t) := by
  let _ := φ.toAlgebra
  let f (n) : Y.X n →ₛₗ[algebraMap B B'] TensorProduct B B' (Y.X n) := ⟨⟨(1 ⊗ₜ ·), TensorProduct.tmul_add _⟩, by simp⟩
  exact ⟨⟨f, fun _ _ _ => rfl⟩, fun n => univ_of_tensor (f := f n) (.refl _ _) fun _ => rfl, fun _ _ _ => rfl⟩

theorem isHomotopyEquivalence_of_cycles (c : Y ⟶ Z) (h : ∀ i j k, i + 1 = j → j + 1 = k → ∃ σ : Y.X k × Z.X j →ₗ[B] Y.X j × Z.X i, ∀ y z, (Y.d k (k + 1)).hom y = 0 →
    (c.f k).hom y = (Z.d j k).hom z → (Y.d j k).hom (σ (y, z)).1 = y ∧ (c.f j).hom (σ (y, z)).1 - (Z.d i j).hom (σ (y, z)).2 = z) : IsHomotopyEquivalence c := by
  choose! σ hσ using h
  obtain ⟨D, hD⟩ : ∃ D : ∀ i j k, Y.X j × Z.X i →ₗ[B] Y.X k × Z.X j, ∀ i j k v, D i j k v = ((Y.d j k).hom v.1, (c.f j).hom v.1 - (Z.d i j).hom v.2) :=
    ⟨fun i j k => .prod ((Y.d j k).hom ∘ₗ .fst ..) ((c.f j).hom ∘ₗ .fst .. - (Z.d i j).hom ∘ₗ .snd ..), fun _ _ _ _ => rfl⟩
  have DD (i j k l v) : D j k l (D i j k v) = 0 := by
    simp only [hD, map_sub, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d, c.comm]; simp
  replace hσ (i j k) (a : i + 1 = j) (b : j + 1 = k) (v) (z : D j k (k + 1) v = 0) : D i j k (σ i j k v) = v := by
    rw [hD, Prod.ext_iff] at z ⊢; exact hσ i j k a b v.1 v.2 z.1 (sub_eq_zero.1 z.2)
  obtain ⟨H, hH⟩ : ∃ H : ∀ i j k, Y.X k × Z.X j →ₗ[B] Y.X j × Z.X i, ∀ i j k l, i + 1 = j → j + 1 = k → k + 1 = l → ∀ v,
      D i j k (H i j k v) + H j k l (D j k l v) = v := by
    refine ⟨fun i j k => σ i j k ∘ₗ (.id - σ j k (k + 1) ∘ₗ D j k (k + 1)), ?_⟩
    rintro i j k _ a b rfl v
    rw [LinearMap.comp_apply, hσ i j k a b _ (by simp [hσ j k _ b rfl _ (DD ..)])]; simp [DD]
  choose P G Q T e using fun i j k => FiniteFreeModel.parts (H i j k)
  have k₁ (i j k l a b c y) := hH i j k l a b c (y, 0)
  have k₂ (i j k l a b c z) := hH i j k l a b c (0, z)
  simp only [hD, e, map_zero, add_zero, zero_add, sub_zero, zero_sub, map_neg, Prod.mk_add_mk, Prod.mk.injEq] at k₁ k₂
  refine ⟨⟨c, ⟨fun j => ModuleCat.ofHom (G (j - 1) j (j + 1)), ?_⟩, FiniteFreeModel.htpy (fun j k => -P (j - 1) j k) ?_, FiniteFreeModel.htpy (fun i j => -T i j (j + 1)) ?_⟩, rfl⟩
  · rintro j _ rfl; ext z
    simpa [add_neg_eq_zero] using (k₂ (j - 1) j _ _ (by simp) rfl rfl z).1
  · rintro j _ _ rfl rfl y
    have := (k₁ (j - 1) j _ _ (by simp) rfl rfl y).1
    simp; linear_combination (norm := abel) this
  · rintro j _ _ rfl rfl z
    have := (k₂ j _ _ _ rfl rfl rfl z).2
    simp; linear_combination (norm := abel) this

theorem isHomotopyEquivalence_of_split (c : Y ⟶ Z) (h : ∀ i j k, i + 1 = j → j + 1 = k → ∃ (w : Bˣ) (a : Y.X j →ₗ[B] Y.X i) (b : Y.X k →ₗ[B] Y.X j) (a' : Z.X j →ₗ[B] Z.X i)
    (b' : Z.X k →ₗ[B] Z.X j) (θ : Z.X j →ₗ[B] Y.X j), (∀ y, (c.f i).hom (a y) = a' ((c.f j).hom y)) ∧ (∀ y, (c.f j).hom (b y) = b' ((c.f k).hom y)) ∧
      (∀ y, (Y.d i j).hom (a y) + b ((Y.d j k).hom y) + θ ((c.f j).hom y) = w.val • y) ∧
      ∀ z, (Z.d i j).hom (a' z) + b' ((Z.d j k).hom z) + (c.f j).hom (θ z) = w.val • z) : IsHomotopyEquivalence c := by
  refine isHomotopyEquivalence_of_cycles c fun i j k hi hk => ?_
  obtain ⟨w, -, b, a', b', θ, -, hb, -, e'⟩ := h i j k hi hk
  obtain ⟨u, a, _, _, -, _, ha, -, e, -⟩ := h j k _ hk rfl
  have dd (Y : ArtinAllFields.OperatorCalculus.Cx B) (i j k y) : (Y.d j k).hom ((Y.d i j).hom y) = 0 := congr($(Y.d_comp_d i j k).hom y)
  have cd (y) : (c.f k).hom ((Y.d j k).hom y) = (Z.d j k).hom ((c.f j).hom y) := congr($((c.comm j k).symm).hom y)
  let x := w⁻¹.val • b.coprod θ
  refine ⟨.prod (x + u⁻¹.val • a ∘ₗ (.fst .. - (Y.d j k).hom ∘ₗ x)) (-(w⁻¹.val • a' ∘ₗ .snd ..)), fun y z dy cy => ?_⟩
  have hx : (c.f j).hom (x (y, z)) = z - w⁻¹.val • (Z.d i j).hom (a' z) := by
    have := congrArg (w⁻¹.val • ·) (e' z)
    simp [x, hb, cy, smul_smul] at this ⊢; linear_combination (norm := abel) this
  clear_value x
  have c0 : (c.f k).hom (y - (Y.d j k).hom (x (y, z))) = 0 := by simp only [map_sub, cy, cd, hx, map_smul, dd]; simp
  have := e (y - (Y.d j k).hom (x (y, z)))
  rw [c0, (Y.d k _).hom.map_sub, dy, dd, sub_zero, map_zero, map_zero, add_zero, add_zero] at this
  simp [-map_sub, this, ha, c0, hx, smul_smul]

variable (Y ι i j k) in
structure FiniteRankHomotopy (w : B) where
  a : Y.X j →ₗ[B] Y.X i
  b : Y.X k →ₗ[B] Y.X j
  s : ι → Y.X j →ₗ[B] B
  t : ι → Y.X j
  eq : ∀ y, (Y.d i j).hom (a y) + b ((Y.d j k).hom y) + ∑ l, s l y • t l = w • y

def FiniteRankHomotopy.Over {w w'} (r : FiniteRankHomotopy ι i j k Y w) (r' : FiniteRankHomotopy ι i j k Y' w') (m : SemilinearChainMap₂ φ Y Y') : Prop :=
  (∀ y, r'.a (m.f j y) = m.f i (r.a y)) ∧ (∀ y, r'.b (m.f k y) = m.f j (r.b y)) ∧ (∀ l y, r'.s l (m.f j y) = φ (r.s l y)) ∧ ∀ l, r'.t l = m.f j (r.t l)

theorem FiniteRankHomotopy.exists_over {w} (r : FiniteRankHomotopy ι i j k Y w) {m : SemilinearChainMap₂ φ Y Y'} (h : ∀ n, Univ (m.f n)) : ∃ r' : FiniteRankHomotopy ι i j k Y' (φ w), r.Over r' m := by
  obtain ⟨a, ha⟩ := (h j).lift ((m.f i).comp r.a)
  obtain ⟨b, hb⟩ := (h k).lift ((m.f j).comp r.b)
  choose s hs using fun l => (h j).lift (φ.toSemilinearMap.comp (r.s l))
  refine ⟨⟨a, b, s, fun l => m.f j (r.t l), fun y => ?_⟩, ha, hb, hs, fun _ => rfl⟩
  simpa using (h j).ext ((Y'.d i j).hom ∘ₗ a + b ∘ₗ (Y'.d j k).hom + ∑ l, (s l).smulRight (m.f j (r.t l))) (φ w • .id)
    (fun v => by simpa [ha, hb, hs, m.d] using congrArg (m.f j) (r.eq v)) y

theorem exists_isHomotopyEquivalence (x : B' →+* A) (m : SemilinearChainMap₂ φ Y Y') {P P' : ArtinAllFields.OperatorCalculus.Cx A} {q : SemilinearChainMap₂ (x.comp φ) Y P} {q' : SemilinearChainMap₂ x Y' P'} (U : ∀ n, Univ (q.f n)) (U' : ∀ n, Univ (q'.f n))
    (h : ∀ i j k, i + 1 = j → j + 1 = k → ∃ (ι : Type) (_ : Fintype ι) (w : B) (r : FiniteRankHomotopy ι i j k Y w) (r' : FiniteRankHomotopy ι i j k Y' (φ w)), IsUnit (x (φ w)) ∧ r.Over r' m) :
    ∃ c : P ⟶ P', IsHomotopyEquivalence c ∧ ∀ t t' τ τ', m.IsCommutingSemilinearSquare m t t' → q.IsCommutingSemilinearSquare q t τ → q'.IsCommutingSemilinearSquare q' t' τ' → τ ≫ c = c ≫ τ' := by
  obtain ⟨c, hc⟩ : ∃ c : P ⟶ P', ∀ n v, (c.f n).hom (q.f n v) = q'.f n (m.f n v) := by
    have : RingHomCompTriple φ x (x.comp φ) := ⟨rfl⟩
    choose c hc using fun n => (U n).lift ((q'.f n).comp (m.f n))
    exact ⟨⟨fun n => ModuleCat.ofHom (c n), fun i j _ => ModuleCat.hom_ext (LinearMap.ext ((U i).ext _ _ (by simp [hc, q.d, q'.d, m.d])))⟩, hc⟩
  refine ⟨c, isHomotopyEquivalence_of_split c fun i j k hi hk => ?_, fun t t' τ τ' a b e => HomologicalComplex.hom_ext _ _ fun n =>
    ModuleCat.hom_ext (LinearMap.ext ((U n).ext _ _ (by simp [hc, a n, b n, e n])))⟩
  obtain ⟨ι, _, w, r, r', u, a, b, s, t⟩ := h i j k hi hk
  obtain ⟨ρ, a₁, b₁, s₁, t₁⟩ := r.exists_over U
  obtain ⟨ρ', a₂, b₂, s₂, t₂⟩ := r'.exists_over U'
  have es (l) : ∀ y, ρ'.s l ((c.f j).hom y) = ρ.s l y := (U j).ext (ρ'.s l ∘ₗ (c.f j).hom) (ρ.s l) (by simp [hc, s, s₁, s₂])
  exact ⟨u.unit, ρ.a, ρ.b, ρ'.a, ρ'.b, ∑ l, (ρ'.s l).smulRight (ρ.t l), (U j).ext ((c.f i).hom ∘ₗ ρ.a) (ρ'.a ∘ₗ (c.f j).hom) (by simp [hc, a, a₁, a₂]),
    (U k).ext ((c.f j).hom ∘ₗ ρ.b) (ρ'.b ∘ₗ (c.f k).hom) (by simp [hc, b, b₁, b₂]), fun y => by simpa [es] using ρ.eq y,
    fun z => by simpa [t, t₁, t₂, hc] using ρ'.eq z⟩

theorem nonempty_rk [Module.Projective B (Y.X j)] {w : B} (b : Y.X k →ₗ[B] Y.X j) (t : ι → Y.X j)
    (h : ∀ y, ∃ (a : _) (s : ι → B), (Y.d i j).hom a + ∑ l, s l • t l = w • y - b ((Y.d j k).hom y)) : Nonempty (FiniteRankHomotopy ι i j k Y w) := by
  let F := (Y.d i j).hom.coprod (Fintype.linearCombination B t)
  obtain ⟨g, e⟩ := Module.projective_lifting_property F.rangeRestrict
    (LinearMap.codRestrict _ (w • LinearMap.id - b ∘ₗ (Y.d j k).hom) fun y => let ⟨a, s, e⟩ := h y; ⟨(a, s), by exact e⟩) F.surjective_rangeRestrict
  exact ⟨.fst .. ∘ₗ g, b, fun l => .proj l ∘ₗ .snd .. ∘ₗ g, t, fun y => by rw [add_right_comm]; exact add_eq_of_eq_sub congr(($e y).1)⟩

theorem nonempty_rk_ite {w : B} : Nonempty (FiniteRankHomotopy ι i j k Y (if Nonempty (FiniteRankHomotopy ι i j k Y w) then w else 0)) := by
  split_ifs with h; exacts [h, ⟨0, 0, 0, 0, by simp⟩]

theorem FiniteRankHomotopy.down [RingHomSurjective φ] {w v : B} {l n} (r : FiniteRankHomotopy ι j k l Y w) {q : SemilinearChainMap₂ φ Y Y'} (U : ∀ n, Univ (q.f n)) (hi : i + 1 = j) (hk : j + 1 = k)
    (h : ArtinAllFields.OperatorCalculus.RankAt (.id _) (φ v • 𝟙 Y') j n) : ∃ t : ι ⊕ Fin n → Y.X j, ∀ y, ∃ (a : _) (s : _ → B),
      q.f j ((Y.d i j).hom a + ∑ l, s l • t l) = q.f j ((v * w) • y - v • r.a ((Y.d j k).hom y)) := by
  obtain rfl : i = j - 1 := by omega
  subst hk
  obtain ⟨s, t, a, b, e⟩ := FiniteFreeModel.rank_id h
  choose L hL using fun n v => LinearMap.mem_range.1 ((U n).mem _ (LinearMap.mem_range_self (q.f n)) v)
  choose ℓ hℓ using φ.surjective
  refine ⟨Sum.elim (fun l => L _ (b.hom (q.f _ (r.t l)))) fun l => L _ (t.hom fun m => if l = m then 1 else 0), fun y => ?_⟩
  have dz : (Y.d j (j + 1)).hom (w • y - r.a ((Y.d j _).hom y)) = ∑ l, r.s l ((Y.d j _).hom y) • r.t l := by
    rw [map_sub, map_smul, ← r.eq, show (Y.d (j + 1) l).hom ((Y.d j _).hom y) = 0 from congr($(Y.d_comp_d j (j + 1) l).hom y)]; simp
  rw [mul_smul, ← smul_sub]
  generalize w • y - _ = z at dz
  refine ⟨L _ (a.hom (q.f j z)), Sum.elim (fun l => r.s l ((Y.d j _).hom y)) fun l => ℓ (s.hom (q.f j z) l), ?_⟩
  have := congr($(e).hom (q.f j z))
  simp [q.d, dz] at this
  simp only [map_add, ← q.d, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_sum, map_smulₛₗ, hL, hℓ, ← LinearMap.pi_apply_eq_sum_univ]
  linear_combination (norm := abel) -this
end

section
variable {I ι : Type} [Fintype ι] {B B' : I → Type} [∀ i, CommRing (B i)] [∀ i, CommRing (B' i)] {Y : ∀ i, ArtinAllFields.OperatorCalculus.Cx (B i)} {Y' : ∀ i, ArtinAllFields.OperatorCalculus.Cx (B' i)} {i j k : ℤ}

def piLin {M N : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module (B i) (M i)] [∀ i, AddCommGroup (N i)] [∀ i, Module (B i) (N i)] (f : ∀ i, M i →ₗ[B i] N i) :
    (∀ i, M i) →ₗ[∀ i, B i] ∀ i, N i :=
  ⟨⟨fun v i => f i (v i), fun _ _ => funext fun i => (f i).map_add _ _⟩, fun _ _ => funext fun i => (f i).map_smul _ _⟩

theorem sum_pi (a : (ArtinAllFields.OperatorCalculus.pi Y).X j) (s : ι → ∀ i, B i) (t : ι → (ArtinAllFields.OperatorCalculus.pi Y).X j) (n) : (a + ∑ l, s l • t l) n = a n + ∑ l, s l n • t l n :=
  congrArg (a n + ·) (Finset.sum_apply (M := fun i => (Y i).X j) n _ fun l => s l • t l)

def FiniteRankHomotopy.pi {w : ∀ i, B i} (r : ∀ n, FiniteRankHomotopy ι i j k (Y n) (w n)) : FiniteRankHomotopy ι i j k (ArtinAllFields.OperatorCalculus.pi Y) w :=
  ⟨piLin fun n => (r n).a, piLin fun n => (r n).b, fun l => piLin fun n => (r n).s l, fun l n => (r n).t l,
    fun y => funext fun n => by refine (sum_pi (ι := ι) _ _ _ n).trans ?_; exact (r n).eq (y n)⟩

variable (B) in
def aeIdeal (𝓕 : Filter I) : Ideal (∀ i, B i) where
  carrier := {a | ∀ᶠ i in 𝓕, a i = 0}
  zero_mem' := .of_forall fun _ => rfl
  add_mem' a b := (Filter.Eventually.and a b).mono (by simp +contextual)
  smul_mem' r _ a := Filter.Eventually.mono a (by simp +contextual)

theorem exists_rk {𝓕 : Filter I} {u : ∀ i, B i} {top : ℤ} {ρ} (h : ∀ᶠ n in 𝓕, (∀ j, Module.Projective (B n) ((Y n).X j)) ∧ ∀ j > top, Subsingleton ((Y n).X j))
    (be : Betti (Ideal.Quotient.mk (aeIdeal B 𝓕) u) ((ArtinAllFields.OperatorCalculus.tens (Ideal.Quotient.mk (aeIdeal B 𝓕))).cx.obj (ArtinAllFields.OperatorCalculus.pi Y)) ρ) (hi : i + 1 = j) (hk : j + 1 = k) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ℕ), ∀ᶠ n in 𝓕, Nonempty (FiniteRankHomotopy ι i j k (Y n) (u n ^ e)) := by
  obtain ⟨d, hd⟩ := exists_nat_gt (top - j)
  induction d generalizing i j k with
  | zero => exact ⟨Empty, inferInstance, 0, h.mono fun n h => ⟨0, 0, 0, 0, fun _ => (h.2 j (by omega)).elim _ _⟩⟩
  | succ d ih => ?_
  obtain ⟨ι, _, e, ex⟩ := ih hk rfl (by omega)
  obtain ⟨w, hw, r⟩ : ∃ w : ∀ i, B i, (∀ᶠ n in 𝓕, w n = u n ^ e) ∧ ∀ n, Nonempty (FiniteRankHomotopy ι j k (k + 1) (Y n) (w n)) :=
    ⟨_, ex.mono fun n h => if_pos h, fun n => nonempty_rk_ite (w := u n ^ e)⟩
  replace r (n) := (r n).some
  obtain ⟨q, U, -⟩ := exists_tens (Ideal.Quotient.mk (aeIdeal B 𝓕)) (ArtinAllFields.OperatorCalculus.pi Y)
  obtain ⟨c, rk⟩ := be j
  obtain ⟨t, ht⟩ := (FiniteRankHomotopy.pi r).down (v := u ^ c) U hi hk rk
  have ae (a b) (e : q.f j a = q.f j b) : ∀ᶠ n in 𝓕, a n = b n := by
    obtain ⟨g, hg⟩ := (U j).lift (N := (ArtinAllFields.OperatorCalculus.pi Y).X j ⧸ aeIdeal B 𝓕 • (⊤ : Submodule (∀ i, B i) ((ArtinAllFields.OperatorCalculus.pi Y).X j)))
      ⟨⟨Submodule.Quotient.mk, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    refine Filter.Eventually.mono (p := fun n => (a - b) n = 0) ?_ fun n => eq_of_sub_eq_zero
    refine Submodule.smul_induction_on (p := fun z : (ArtinAllFields.OperatorCalculus.pi Y).X j => ∀ᶠ n in 𝓕, z n = 0)
      ((Submodule.Quotient.eq _).1 ((hg a).symm.trans ((congrArg g e).trans (hg b)))) (fun r m z _ => ?_) fun x y a b => ?_
    · exact Filter.Eventually.mono m fun n h => smul_eq_zero_of_left h (z n)
    · exact (a.and b).mono fun n h => (congrArg₂ (· + ·) h.1 h.2).trans (add_zero _)
  have worst {α : Type} [Nonempty α] (P : α → Prop) : ∃ y, P y → ∀ y, P y :=
    ⟨Classical.epsilon (¬ P ·), fun h y => by_contra fun n => Classical.epsilon_spec (p := (¬ P ·)) ⟨y, n⟩ h⟩
  choose y hy using fun n => worst fun y : (Y n).X j => ∃ (a : _) (s : _ → B n),
    ((Y n).d i j).hom a + ∑ l, s l • t l n = (u n ^ c * w n) • y - (u n ^ c • (r n).a) (((Y n).d j k).hom y)
  obtain ⟨a, s, eq⟩ := ht y
  refine ⟨ι ⊕ Fin (ρ j), inferInstance, c + e, ?_⟩
  filter_upwards [ae _ _ eq, hw, h] with n eq hw h
  have := h.1 j
  rw [pow_add, ← hw]
  exact nonempty_rk (u n ^ c • (r n).a) (t · n) (hy n ⟨a n, (s · n), by have := (sum_pi _ s t n).symm.trans eq; exact this⟩)

def IsOver {B B' : Type} [CommRing B] [CommRing B'] {κ : Type 1} (φ : B →+* B') (top : ℤ) (Y : ArtinAllFields.OperatorCalculus.Cx B) (Y' : ArtinAllFields.OperatorCalculus.Cx B') (t : κ → (Y ⟶ Y))
    (t' : κ → (Y' ⟶ Y')) : Prop :=
  ((∀ j, Module.Projective B (Y.X j)) ∧ ∀ j > top, Subsingleton (Y.X j)) ∧ ∃ m : SemilinearChainMap₂ φ Y Y', (∀ n, Univ (m.f n)) ∧ ∀ T, m.IsCommutingSemilinearSquare m (t T) (t' T)

open ArtinAllFields.OperatorCalculus (tens piMap) in
theorem change_pi {A : Type} [CommRing A] {κ : I → Type 1} (φ : ∀ i, B i →+* B' i) (x : (∀ i, B' i) →+* A) {𝓕 : Filter I} {u : ∀ i, B i} {top : ℤ} {ρ}
    {t : ∀ n, κ n → (Y n ⟶ Y n)} {t' : ∀ n, κ n → (Y' n ⟶ Y' n)} (h : ∀ᶠ n in 𝓕, IsOver (φ n) top (Y n) (Y' n) (t n) (t' n))
    (be : Betti (Ideal.Quotient.mk (aeIdeal B 𝓕) u) ((tens (Ideal.Quotient.mk (aeIdeal B 𝓕))).cx.obj (ArtinAllFields.OperatorCalculus.pi Y)) ρ)
    (ae : ∀ a, (∀ᶠ n in 𝓕, a n = 0) → x a = 0) (hu : IsUnit (x fun n => φ n (u n))) :
    ∃ c : (tens (x.comp (RingHom.pi fun i => (φ i).comp (Pi.evalRingHom _ i)))).cx.obj (ArtinAllFields.OperatorCalculus.pi Y) ⟶ (tens x).cx.obj (ArtinAllFields.OperatorCalculus.pi Y'), IsHomotopyEquivalence c ∧
      ∀ T : ∀ n, κ n, (tens _).cx.map (piMap fun n => t n (T n)) ≫ c = c ≫ (tens x).cx.map (piMap fun n => t' n (T n)) := by
  have (n : I) : ∃ m : SemilinearChainMap₂ (φ n) (Y n) (Y' n), (IsOver (φ n) top (Y n) (Y' n) (t n) (t' n) → ∀ j, Univ (m.f j)) ∧ ∀ T, m.IsCommutingSemilinearSquare m (t n T) (t' n T) := by
    by_cases k : IsOver (φ n) top (Y n) (Y' n) (t n) (t' n)
    exacts [k.2.imp fun _ => And.imp_left fun h _ => h, ⟨⟨0, by simp⟩, k.elim, by simp [SemilinearChainMap₂.IsCommutingSemilinearSquare]⟩]
  choose m hm sq using this
  let ψ := RingHom.pi fun i => (φ i).comp (Pi.evalRingHom B i)
  let M : SemilinearChainMap₂ ψ (ArtinAllFields.OperatorCalculus.pi Y) (ArtinAllFields.OperatorCalculus.pi Y') := ⟨fun j => ⟨⟨fun v n => (m n).f j (v n), fun _ _ => funext fun n => ((m n).f j).map_add _ _⟩,
    fun r v => funext fun n => ((m n).f j).map_smulₛₗ (r n) (v n)⟩, fun i j v => funext fun n => (m n).d i j (v n)⟩
  obtain ⟨q, U, s⟩ := exists_tens (x.comp ψ) (ArtinAllFields.OperatorCalculus.pi Y)
  obtain ⟨q', U', s'⟩ := exists_tens x (ArtinAllFields.OperatorCalculus.pi Y')
  refine (exists_isHomotopyEquivalence x M U U' fun i j k hi hk => ?_).imp fun c => And.imp_right fun e T =>
    e (piMap fun n => t n (T n)) (piMap fun n => t' n (T n)) _ _ (fun j v => funext fun n => sq n (T n) j (v n)) (s _) (s' _)
  obtain ⟨ι, _, e, ex⟩ := exists_rk (h.mono fun _ => And.left) be hi hk
  have (n : I) : ∃ (w : _) (r : FiniteRankHomotopy ι i j k (Y n) w) (r' : FiniteRankHomotopy ι i j k (Y' n) (φ n w)),
      (Nonempty (FiniteRankHomotopy ι i j k (Y n) (u n ^ e)) ∧ (∀ j, Univ ((m n).f j)) → w = u n ^ e) ∧ r.Over r' (m n) := by
    by_cases c : Nonempty (FiniteRankHomotopy ι i j k (Y n) (u n ^ e)) ∧ ∀ j, Univ ((m n).f j)
    · exact ⟨_, c.1.some, (c.1.some.exists_over c.2).imp fun _ h => ⟨fun _ => rfl, h⟩⟩
    · exact ⟨0, ⟨0, 0, 0, 0, by simp⟩, ⟨0, 0, 0, 0, by simp⟩, c.elim, by simp [FiniteRankHomotopy.Over]⟩
  choose w r r' hw a b s t using this
  refine ⟨ι, inferInstance, w, .pi r, .pi r', ?_, fun y => funext fun n => a n (y n), fun y => funext fun n => b n (y n),
    fun l y => funext fun n => s n l (y n), fun l => funext fun n => t n l⟩
  convert hu.pow e using 1
  rw [← map_pow, ← sub_eq_zero, ← map_sub]
  exact ae _ ((ex.and h).mono fun n h => by simp [ψ, hw n (h.imp_right (hm n))])
end

end ArtinAllFields.EF.Sh.PatchedBaseChange
