import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FaceDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.PrincipalSeries
noncomputable section
open scoped Classical Pointwise TensorProduct
open Matrix Function Topology Filter
namespace ArtinAllFields.EF.Sh.Face
open Ch _root_.ArtinAllFields.Cx Lc
variable {p n n' : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)} {b : Bool} {E E' : Set Bool} {π : Submodule R (GA K (n + n') → W)} {σ : Submodule R (LeviGroup n n' (Af K) → W)}
variable {W₁ W₂ : Type} [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂] {μ : W₁ →ₗ[R] W₂ →ₗ[R] W}
  {π₁ : Submodule R (GA K n → W₁)} {π₂ : Submodule R (GA K n' → W₂)}

theorem isProd_iff : IsProd p S σ μ π₁ π₂ ↔ ∃ e : coef S (cong p K n) π₁ ⊗[R] coef S (cong p K n') π₂ →ₗ[R] LeviGroup n n' (Af K) → W,
    Injective e ∧ (∀ h, (∃ z, e z = h) ↔ h ∈ lcoef p S σ) ∧ ∀ f g, e (f ⊗ₜ g) = box μ f.1 g.1 :=
  ⟨fun ⟨e, he⟩ => ⟨Submodule.subtype _ ∘ₗ e.toLinearMap, Subtype.val_injective.comp e.injective,
      fun h => ⟨fun ⟨z, k⟩ => k ▸ (e z).2, fun m => ⟨e.symm ⟨h, m⟩, by simp⟩⟩, he⟩,
    fun ⟨e, i, r, he⟩ => ⟨.ofInjective e i ≪≫ₗ .ofEq _ _ (Submodule.ext r), he⟩⟩

theorem swap_mem {π₁ π₂} {h : LeviGroup n n' (Af K) → W} (m : h ∈ lcoef (R := R) p S (pair π₁ π₂)) : h ∘ Prod.swap ∈ lcoef p S (pair π₂ π₁) := by
  obtain ⟨mem, inv, sm, C, c, z⟩ := m
  exact ⟨fun x => And.symm (mem x.swap), fun u k a => inv u.swap (And.symm k) a.swap,
    ((continuous_swap.tendsto' (1 : LeviGroup n' n (Af K)) 1 rfl).eventually sm).mono fun _ k a => k a.swap, _, c.image continuous_swap,
    fun a k => z a.swap fun m => k ⟨_, m, rfl⟩⟩

theorem IsProd.swap {τ₁ τ₂} (k : IsProd p S (pair τ₁ τ₂) μ π₁ π₂) : IsProd p S (pair τ₂ τ₁) μ.flip π₂ π₁ := by
  obtain ⟨e, i, r, he⟩ := isProd_iff.1 k
  refine isProd_iff.2 ⟨.funLeft R W Prod.swap ∘ₗ e ∘ₗ (TensorProduct.comm R _ _).toLinearMap,
    (LinearMap.funLeft_injective_of_surjective R W _ Prod.swap_surjective).comp (i.comp (LinearEquiv.injective _)),
    fun h => ⟨by rintro ⟨z, rfl⟩; exact swap_mem ((r _).1 ⟨_, rfl⟩), fun m => ?_⟩, fun f g => congrArg (· ∘ Prod.swap) (he g f)⟩
  obtain ⟨z, k⟩ := (r _).2 (swap_mem m)
  exact ⟨(TensorProduct.comm R _ _).symm z, by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, k]; rfl⟩

theorem exists_tensor (X : Side p K) {δ : Fin n → (Af K)ˣ →* Rˣ} (c : IsChar p S δ) (M : Type) [AddCommGroup M] [Module R M] :
    ∃ T : M ⊗[R] X.ps R S δ →ₗ[R] GA K n → M, Injective T ∧ (∀ h ∈ X.ps M S δ, ∃ z, T z = h) ∧ ∀ f g y, T (f ⊗ₜ g) y = g.1 y • f := by
  obtain ⟨ι, e, mem, b₀, b₁⟩ := BorelIwasawa.bas_sys M X c (δ' := δ) (fun _ _ => rfl) .univ
  generalize X.ps R S δ = P at *
  obtain ⟨T, hT⟩ : ∃ T : M ⊗[R] P →ₗ[R] GA K n → M, ∀ f g y, T (f ⊗ₜ g) y = g.1 y • f :=
    ⟨.pi fun y => TensorProduct.lift ((LinearMap.lsmul R M).flip.compl₂ (.proj y ∘ₗ P.subtype)), fun _ _ _ => rfl⟩
  let F : (ι →₀ M) →ₗ[R] M ⊗[R] P := Finsupp.lsum R fun k => (TensorProduct.mk R M P).flip ⟨_, mem k⟩
  have TF (w) : T (F w) = Ind.comb e w := (map_sum T _ _).trans (Finset.sum_congr rfl fun k _ => funext (hT _ _))
  have su (z) : z ∈ F.range := z.induction_on (zero_mem _) (fun f g => by
    obtain ⟨w, k⟩ := b₀.surj _ g.2
    obtain rfl : ∑ k ∈ w.support, w k • (⟨_, mem k⟩ : P) = g := Subtype.ext <| by
      rw [← show Ind.comb e w = g.1 from funext fun y => sub_eq_zero.1 (k y trivial), Submodule.coe_sum]
      exact Finset.sum_congr rfl fun k _ => funext fun y => mul_comm _ _
    rw [TensorProduct.tmul_sum]
    exact sum_mem fun k _ => ⟨.single k (w k • f), (Finsupp.lsum_single ..).trans (TensorProduct.smul_tmul ..)⟩) fun _ _ => add_mem
  refine ⟨T, (injective_iff_map_eq_zero T).2 fun z k => ?_, fun h m => ?_, hT⟩
  · obtain ⟨w, rfl⟩ := su z
    rw [b₁.inj w (by rw [← TF, k]; exact zero_mem _), map_zero]
  · obtain ⟨w, k⟩ := b₁.surj h m
    exact ⟨F w, (TF w).trans (funext fun y => sub_eq_zero.1 (k y trivial))⟩

theorem slice_mem {π₁ π₂} {h : LeviGroup n n' (Af K) → W} (m : h ∈ lcoef (R := R) p S (pair π₁ π₂)) (y) : (fun x => h (x, y)) ∈ coef S (cong p K n) π₁ := by
  obtain ⟨mem, inv, sm, C, c, z⟩ := m
  exact ⟨fun x => by simpa [pm] using (mem (x, y)).1 1, fun u k a => by simpa [pm] using inv (u, 1) ⟨k, one_mem _⟩ (a, y),
    (((Continuous.prodMk_left (1 : GA K n')).tendsto' (1 : GA K n) 1 rfl).eventually sm).mono fun _ k a => by simpa using k (a, y), _, c.image continuous_fst,
    fun a k => z (a, y) fun m => k ⟨_, m, rfl⟩⟩

theorem box_mem {π₁ : Submodule R (GA K n → W)} {δ : Fin n' → (Af K)ˣ →* Rˣ} {f g} (hf : f ∈ coef S (cong p K n) π₁) (hg : g ∈ X.ps R S δ) :
    (fun a => g a.2 • f a.1) ∈ lcoef p S (pair π₁ (X.principalSeriesAt W S δ)) := by
  obtain ⟨mem, inv, sm, C, c, z⟩ := hf
  obtain ⟨mem', inv', sm', C', c', z'⟩ := hg
  refine ⟨fun x => ⟨fun y => π₁.smul_mem (g (x.2 * part S y)) (mem x.1), fun y u t k a => ?_⟩, fun u k a => congrArg₂ (· • ·) (inv' _ k.2 a.2) (inv _ k.1 a.1),
    (sm.prod_nhds sm').mono fun _ k a => congrArg₂ (· • ·) (k.2 a.2) (k.1 a.1), _, c.prod c', fun a k => ?_⟩
  · exact (congrArg (· • f (x.1 * part S y)) (mem' x.2 u t k a)).trans (smul_assoc ..)
  · obtain k | k := not_and_or.1 k
    exacts [smul_eq_zero_of_right _ (z _ k), smul_eq_zero_of_left (z' _ k) _]

theorem isProd_left (π₁ : Submodule R (GA K n → W)) {δ : Fin n' → (Af K)ˣ →* Rˣ} (c : IsChar p S δ) :
    IsProd p S (pair π₁ (X.principalSeriesAt W S δ)) (LinearMap.lsmul R W).flip π₁ (X.principalSeriesAt R S δ) := by
  obtain ⟨T, inj, su, hT⟩ := exists_tensor X c (coef S (cong p K n) π₁)
  obtain ⟨e, he⟩ : ∃ e : coef S (cong p K n) π₁ ⊗[R] X.ps R S δ →ₗ[R] LeviGroup n n' (Af K) → W, ∀ z a, e z a = (T z a.2).1 a.1 :=
    ⟨.pi fun a => .proj a.1 ∘ₗ (coef S (cong p K n) π₁).subtype ∘ₗ .proj a.2 ∘ₗ T, fun _ _ => rfl⟩
  have tm (f g) : e (f ⊗ₜ g) = fun a => g.1 a.2 • f.1 a.1 := funext fun a => by rw [he, hT]; rfl
  refine isProd_iff.2 ⟨e, fun z z' k => inj (by ext y x; simpa only [he] using congrFun k (x, y)), fun h => ⟨?_, fun m => ?_⟩, tm⟩
  · rintro ⟨z, rfl⟩
    exact z.inductionOn (fun f g => by rw [tm]; exact box_mem f.2 g.2) fun _ _ => by rw [map_add]; exact add_mem
  refine (su (fun y => ⟨_, slice_mem m y⟩) ?_).imp fun z k => funext fun a => by rw [he, k]
  have s := slice_mem (swap_mem m)
  obtain ⟨-, -, sm, C, c, z⟩ := id m
  refine ⟨fun y u t k a => ?_, fun u k a => ?_, (((Continuous.prodMk_right (1 : GA K n)).tendsto' (1 : GA K n') 1 rfl).eventually sm).mono fun _ k a => ?_, _,
    c.image continuous_snd, fun a k => ?_⟩ <;> refine Subtype.ext (funext fun x => ?_)
  exacts [(s x).1 y u t k a, (s x).2.1 u k a, by simpa using k (x, a), z (x, a) fun m => k ⟨_, m, rfl⟩]

theorem isProd_right {δ : Fin n → (Af K)ˣ →* Rˣ} (c : IsChar p S δ) (π₂ : Submodule R (GA K n' → W)) :
    IsProd p S (pair (X.principalSeriesAt W S δ) π₂) (LinearMap.lsmul R W) (X.principalSeriesAt R S δ) π₂ := (isProd_left (X := X) π₂ c).swap

end ArtinAllFields.EF.Sh.Face
