import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Representability.Devissage
namespace ArtinSoluble.R.Lift
open Function

variable {C : Type} [CommRing C] {ι : Type} [Fintype ι] {J J' 𝔫 : Ideal C}
  {E E' : Type} [AddCommGroup E] [Module C E] [AddCommGroup E'] [Module C E']

namespace Fn

@[reducible] def pow (C : Type) [CommRing C] (ι : Type) : Fn C where
  obj E _ _ := ModuleCat.of C (ι → E)
  map := { toFun := fun f => f.compLeft ι, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_id _ := rfl
  map_map _ _ _ := rfl

theorem pow_isExact : (pow C ι).IsExact J 𝔫 where
  half f g _ _ _ h x hx := by
    choose y hy using fun i => (h (x i)).1 (congrFun hx i)
    exact ⟨y, funext hy⟩
  epi f _ hf := hf.comp_left
  mono f _ hf := hf.comp_left
  finitary κ x := by
    classical
    refine ⟨Finset.univ.biUnion fun i => (x i).support, ?_⟩
    change ∑ a ∈ _, (fun i => Finsupp.single a (x i a) : ι → κ →₀ C ⧸ 𝔫) = x
    ext i a
    simp +contextual [Finsupp.single_apply]

variable (F : Fn C)

def comb (e : ι → F.obj (C ⧸ J)) (k : Kills J E) : (ι → E) →ₗ[C] F.obj E where
  toFun x := ∑ i, F.map (k.point (x i)) (e i)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum]

theorem comb_apply (e : ι → F.obj (C ⧸ J)) (k : Kills J E) (x : ι → E) :
    F.comb e k x = ∑ i, F.map (k.point (x i)) (e i) := rfl

theorem map_comb (e : ι → F.obj (C ⧸ J)) (k : Kills J E) (k' : Kills J E') (f : E →ₗ[C] E')
    (x : ι → E) : F.map f (F.comb e k x) = F.comb e k' (f ∘ x) := by
  simp only [comb_apply, map_sum, F.map_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2; ext; simp

theorem comb_factor (e : ι → F.obj (C ⧸ J)) (l : J ≤ J') (k : Kills J' E) :
    F.comb (fun i => F.map (Submodule.factor l) (e i)) k = F.comb e (k.anti l) := by
  refine LinearMap.ext fun x => ?_
  simp only [comb_apply, F.map_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2; ext; rfl

theorem comb_single [DecidableEq ι] (e : ι → F.obj (C ⧸ J)) (i : ι) :
    F.comb e (kills_quot J) (Pi.single i 1) = e i := by
  rw [comb_apply, Finset.sum_eq_single i (by simp +contextual) (by simp)]
  convert F.map_id (e i); ext; simp

end Fn

def Nil (𝔫 : Ideal C) (E : Type) [AddCommGroup E] [Module C E] : Prop := ∃ n : ℕ, Kills (𝔫 ^ n) E

theorem nil_pow (𝔫 : Ideal C) (n : ℕ) : Nil 𝔫 (C ⧸ 𝔫 ^ n) := ⟨n, kills_quot _⟩
theorem nil_one (𝔫 : Ideal C) : Nil 𝔫 (C ⧸ 𝔫) := ⟨1, (kills_quot _).anti (by simp)⟩

structure Fn.Frame (F : Fn C) (𝔫 : Ideal C) (ι : Type) where
  iso {E : Type} [AddCommGroup E] [Module C E] : Nil 𝔫 E → (ι → E) ≃ₗ[C] F.obj E
  nat {E E' : Type} [AddCommGroup E] [Module C E] [AddCommGroup E'] [Module C E']
    (k : Nil 𝔫 E) (k' : Nil 𝔫 E') (f : E →ₗ[C] E') (x : ι → E) : F.map f (iso k x) = iso k' (f ∘ x)

namespace Fn
variable {F : Fn C}

theorem exists_frame (hF : ∀ n, F.IsExact (𝔫 ^ (n + 1)) 𝔫) (b : (ι → C ⧸ 𝔫) ≃ₗ[C] F.obj (C ⧸ 𝔫)) :
    ∃ Φ : F.Frame 𝔫 ι, Φ.iso (nil_one 𝔫) = b := by
  classical
  have le : ∀ n, 𝔫 ^ (n + 1) ≤ 𝔫 ^ n := fun n => Ideal.pow_le_pow_right (by omega)
  have le₁ : ∀ n, 𝔫 ^ (n + 1) ≤ 𝔫 := fun n => Ideal.pow_le_self (by omega)
  obtain ⟨e, e0, es⟩ : ∃ e : ∀ n, ι → F.obj (C ⧸ 𝔫 ^ (n + 1)),
      (∀ i, F.map (Submodule.factor (le₁ 0)) (e 0 i) = b (Pi.single i 1)) ∧
      ∀ n i, F.map (Submodule.factor (le (n + 1))) (e (n + 1) i) = e n i := by
    choose s hs using fun n => (hF (n + 1)).epi (Submodule.factor (le (n + 1))) (kills_quot _)
      (Submodule.factor_surjective _)
    choose t ht using (hF 0).epi (Submodule.factor (le₁ 0)) (kills_quot _)
      (Submodule.factor_surjective _)
    exact ⟨fun n i => Nat.rec (motive := fun n => F.obj (C ⧸ 𝔫 ^ (n + 1)))
      (t (b (Pi.single i 1))) s n, fun i => ht _, fun n i => hs _ _⟩
  have up : ∀ {E : Type} [AddCommGroup E] [Module C E] (n m) (_ : n ≤ m) (k : Kills _ E)
      (k' : Kills _ E), F.comb (e n) k = F.comb (e m) k' := by
    intro E _ _ n m h k
    induction m, h using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ m h ih =>
      have k'' : Kills (𝔫 ^ (m + 1)) E := k.anti (Ideal.pow_le_pow_right (by omega))
      intro k'; rw [ih k'', ← F.comb_factor (e (m + 1)) (le (m + 1)) k'']; simp only [es]
  have ind : ∀ {E : Type} [AddCommGroup E] [Module C E] (n m) (k : Kills _ E)
      (k' : Kills _ E), F.comb (e n) k = F.comb (e m) k' := fun n m k k' =>
    (le_total n m).elim (fun h => up n m h k k') fun h => (up m n h k' k).symm
  have one : ∀ n k, F.comb (e n) k = b.toLinearMap := fun n k => by
    rw [ind n 0 k ((kills_quot 𝔫).anti (le₁ 0)), ← F.comb_factor (e 0) (le₁ 0) (kills_quot 𝔫)]
    ext i
    exact (F.comb_single _ i).trans (e0 i)
  have bij : ∀ {E : Type} [AddCommGroup E] [Module C E] (n) (k : Kills _ E),
      Bijective (F.comb (e n) k) := fun n k =>
    bijective (F := pow C ι) le_rfl (le₁ n) pow_isExact (hF n) (fun k => F.comb (e n) k)
      (fun k k' f x => (F.map_comb _ k k' f x).symm) (by rw [one]; exact b.bijective) k
  refine ⟨⟨fun k => .ofBijective _ (bij k.choose (k.choose_spec.anti (le _))), fun k k' f x => ?_⟩,
    LinearEquiv.ext fun x => ?_⟩
  · simp only [LinearEquiv.ofBijective_apply]
    rw [ind k.choose (k.choose + k'.choose) _ (k.choose_spec.anti (Ideal.pow_le_pow_right (by omega))),
      ind k'.choose (k.choose + k'.choose) _ (k'.choose_spec.anti (Ideal.pow_le_pow_right (by omega))),
      map_comb]
  · simp only [LinearEquiv.ofBijective_apply, one]; rfl

end Fn

def matAct (M : Matrix ι ι C) (x : ι → E) : ι → E := fun i => ∑ j, M i j • x j

theorem matAct_mul (M N : Matrix ι ι C) (x : ι → E) : matAct (M * N) x = matAct M (matAct N x) := by
  funext i
  simp only [matAct, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

variable [DecidableEq ι]

theorem matAct_one (x : ι → E) : matAct (1 : Matrix ι ι C) x = x := by
  funext i; simp [matAct, Matrix.one_apply]

theorem matAct_single (M : Matrix ι ι C) (i j : ι) :
    matAct M (Pi.single j (1 : C ⧸ J)) i = Ideal.Quotient.mk J (M i j) := by
  simp [matAct, Pi.single_apply, Algebra.smul_def]

theorem matrix_ext [IsHausdorff 𝔫 C] {M N : Matrix ι ι C}
    (h : ∀ (n : ℕ) (x : ι → C ⧸ 𝔫 ^ n), matAct M x = matAct N x) : M = N := by
  ext i j
  refine (IsHausdorff.eq_iff_smodEq (I := 𝔫)).2 fun n => ?_
  have := congrFun (h n (Pi.single j 1)) i
  rw [matAct_single, matAct_single] at this
  simpa [SModEq.sub_mem] using Ideal.Quotient.eq.1 this

namespace Fn.Frame
variable {F : Fn C} (Φ : F.Frame 𝔫 ι)

theorem exists_matrix [IsPrecomplete 𝔫 C] (α : F.Hom F) : ∃ M : Matrix ι ι C,
    ∀ (E : Type) [AddCommGroup E] [Module C E] (k : Nil 𝔫 E) (x : ι → E),
      α.app E (Φ.iso k x) = Φ.iso k (matAct M x) := by
  choose M hM using fun n i j => Ideal.Quotient.mk_surjective
    ((Φ.iso (nil_pow 𝔫 n)).symm (α.app _ (Φ.iso (nil_pow 𝔫 n) (Pi.single j 1))) i)
  have key : ∀ n (E : Type) [AddCommGroup E] [Module C E] (k : Kills (𝔫 ^ n) E) (x : ι → E),
      α.app E (Φ.iso ⟨n, k⟩ x) = Φ.iso ⟨n, k⟩ (matAct (Matrix.of (M n)) x) := by
    intro n E _ _ k x
    have a : x = ∑ j, k.point (x j) ∘ (Pi.single j 1) := by
      funext i; simp [Pi.single_apply, apply_ite]
    have b : matAct (Matrix.of (M n)) x =
        ∑ j, k.point (x j) ∘ fun i => Ideal.Quotient.mk _ (M n i j) := by
      funext i; simp [matAct]
    rw [b]; conv_lhs => rw [a]
    simp only [map_sum, ← Φ.nat (nil_pow 𝔫 n) ⟨n, k⟩, α.nat, hM, LinearEquiv.apply_symm_apply]
  choose N hN using fun i j => IsPrecomplete.prec' (I := 𝔫) (fun n => M n i j) fun {m n} h => by
    have := congrFun ((Φ.iso _).injective ((key m _ (kills_quot _) (Pi.single j 1)).symm.trans
      (key n _ ((kills_quot _).anti (Ideal.pow_le_pow_right h)) _))) i
    rw [matAct_single, matAct_single] at this
    simpa [SModEq.sub_mem] using Ideal.Quotient.eq.1 this
  refine ⟨Matrix.of N, fun E _ _ ⟨n, k⟩ x => ?_⟩
  rw [key n E k]; congr 1; funext i
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sub_eq_zero, ← sub_smul]
  exact k _ (by simpa [SModEq.sub_mem] using hN i j n) _

theorem exists_rep [IsAdicComplete 𝔫 C] {G : Type} [Group G] (α : G → F.Hom F)
    (one : ∀ (E : Type) [AddCommGroup E] [Module C E] x, (α 1).app E x = x)
    (mul : ∀ (E : Type) [AddCommGroup E] [Module C E] g h x,
      (α (g * h)).app E x = (α g).app E ((α h).app E x)) :
    ∃ ρ : G →* Matrix ι ι C, ∀ g (E : Type) [AddCommGroup E] [Module C E] (k : Nil 𝔫 E) (x : ι → E),
      (α g).app E (Φ.iso k x) = Φ.iso k (matAct (ρ g) x) := by
  choose M hM using fun g => Φ.exists_matrix (α g)
  refine ⟨⟨⟨M, ?_⟩, fun g h => ?_⟩, hM⟩ <;>
    refine matrix_ext (𝔫 := 𝔫) fun n x => (Φ.iso (nil_pow 𝔫 n)).injective ?_
  · rw [← hM, one, matAct_one]
  · simp only [matAct_mul, ← hM, mul]

end Fn.Frame
end ArtinSoluble.R.Lift
