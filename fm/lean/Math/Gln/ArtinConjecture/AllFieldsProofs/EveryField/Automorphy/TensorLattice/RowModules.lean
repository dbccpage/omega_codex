import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.TensorLattice.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Existence
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFieldsProofs.EfAuto.S1OffLatP
open ArtinAllFields.EF ArtinAllFields.EF.An ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology

section rows
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {L : PField p} [FiniteDimensional ℚ_[p] L] {R R' : Type} [CommRing R] [CommRing R']

def rho' (𝒲 : Emb p L → Weight N) (x : GL (Fin N) L) : Matrix (∀ σ, (𝒲 σ).d) (∀ σ, (𝒲 σ).d) (NormalClosureIntegers L) :=
  .of fun u v => ∏ σ, (𝒲 σ).ρ (x.val.map (integralEmbedding σ)) (u σ) (v σ)

theorem kron_mul {S : Type} [Fintype S] {d : S → Type} [∀ s, Fintype (d s)] {A : Type} [CommRing A]
    (X Y : ∀ s, Matrix (d s) (d s) A) :
    (Matrix.of fun u v : (∀ s, d s) => ∏ s, (X s * Y s) (u s) (v s)) =
      (Matrix.of fun u v : (∀ s, d s) => ∏ s, X s (u s) (v s)) * (Matrix.of fun u v : (∀ s, d s) => ∏ s, Y s (u s) (v s)) := by
  ext u w
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]

theorem kron_one {S : Type} [Fintype S] {d : S → Type} [∀ s, Fintype (d s)] {A : Type} [CommRing A] :
    (Matrix.of fun u v : (∀ s, d s) => ∏ s, (1 : Matrix (d s) (d s) A) (u s) (v s)) = 1 := by
  ext u v
  simp [Matrix.one_apply, Finset.prod_boole, funext_iff]

theorem map_integralEmbedding_mul₂ (σ : Emb p L) {x y : GL (Fin N) L} (hx : x ∈ intg L N) (hy : y ∈ intg L N) :
    (x * y).val.map (integralEmbedding σ) = x.val.map (integralEmbedding σ) * y.val.map (integralEmbedding σ) := by
  have key {x : GL (Fin N) L} (h : x ∈ intg L N) : (NormalClosureIntegers L).subtype.mapMatrix (x.val.map (integralEmbedding σ)) = σ.toRingHom.mapMatrix x.val :=
    Matrix.ext fun i j => coe_integralEmbedding σ (mem_integral_iff_norm_le_one.1 h i j)
  have inj : Function.Injective ((NormalClosureIntegers L).subtype.mapMatrix (m := Fin N)) := Matrix.map_injective Subtype.val_injective
  exact inj (by rw [key (mul_mem hx hy), Units.val_mul, map_mul, map_mul, key hx, key hy])

theorem map_integralEmbedding_one₂ (σ : Emb p L) : (1 : GL (Fin N) L).val.map (integralEmbedding σ) = 1 := by
  have key : (NormalClosureIntegers L).subtype.mapMatrix ((1 : GL (Fin N) L).val.map (integralEmbedding σ)) = σ.toRingHom.mapMatrix (1 : GL (Fin N) L).val :=
    Matrix.ext fun i j => coe_integralEmbedding σ (mem_integral_iff_norm_le_one.1 (one_mem (intg L N)) i j)
  have inj : Function.Injective ((NormalClosureIntegers L).subtype.mapMatrix (m := Fin N)) := Matrix.map_injective Subtype.val_injective
  exact inj (by rw [key, Units.val_one, map_one, map_one])

theorem rho'_one (𝒲 : Emb p L → Weight N) : rho' 𝒲 (1 : GL (Fin N) L) = 1 := by
  have e (σ : Emb p L) : (𝒲 σ).ρ ((1 : GL (Fin N) L).val.map (integralEmbedding σ)) = 1 := by rw [map_integralEmbedding_one₂, map_one]
  unfold rho'
  simp only [e]
  convert kron_one (S := Emb p L) (d := fun σ => (𝒲 σ).d) (A := NormalClosureIntegers L) <;> rfl

theorem rho'_mul (𝒲 : Emb p L → Weight N) {x y : GL (Fin N) L} (hx : x ∈ intg L N) (hy : y ∈ intg L N) :
    rho' 𝒲 (x * y) = rho' 𝒲 x * rho' 𝒲 y := by
  unfold rho'
  simp only [map_integralEmbedding_mul₂ _ hx hy, map_mul]
  exact kron_mul (S := Emb p L) (d := fun σ => (𝒲 σ).d) (A := NormalClosureIntegers L) _ _

theorem isAct_rho' (𝒲 : Emb p L → Weight N) (j : NormalClosureIntegers L →+* R) :
    IsAct (intg L N) fun x (r : (∀ σ, (𝒲 σ).d) → R) => Matrix.vecMul r ((rho' 𝒲 x).map j) := by
  refine ⟨iwahori_le_monoid.trans mon_le, fun _ _ _ => Matrix.add_vecMul .., fun m => ?_, fun x hx y hy m => ?_⟩
  · simp only [rho'_one, Matrix.map_one _ (map_zero j) (map_one j), Matrix.vecMul_one]
  · rw [Matrix.vecMul_vecMul, rho'_mul 𝒲 hx hy, Matrix.map_mul]

theorem isAct_rows' (𝒲 : Emb p L → Weight N) (k : ℤ) (j : NormalClosureIntegers L →+* R) :
    IsAct (intg L N) fun g => (LocalMonoidModule.rows' 𝒲 k j).A g :=
  IsAct.eps k j (A := fun g => ((rho' 𝒲 g).map j).vecMulLinear) (isAct_rho' 𝒲 j)

theorem smooth_rows' (𝒲 : Emb p L → Weight N) (k : ℤ) (j : NormalClosureIntegers L →+* R) (nil : IsNilpotent (p : R)) :
    ∀ᶠ g in 𝓝 1, (LocalMonoidModule.rows' 𝒲 k j).A g = 1 := by
  have (σ : Emb p L) (a b : Fin N) := LocalMonoidModule.near_eq j nil (f := fun g : GL (Fin N) L => integralEmbedding σ (g a b))
    (σ.toLinearMap.continuous_of_finiteDimensional.comp (Units.continuous_val.matrix_elem a b))
    fun g m => coe_integralEmbedding σ ((mem_iwahori_iff₆.1 m).1.1 a b)
  simp only [← eventually_all] at this
  filter_upwards [LocalMonoidModule.near_eps (N := N) k j nil, this] with g a b
  have e (σ : Emb p L) : ((𝒲 σ).ρ (g.val.map (integralEmbedding σ))).map j = ((𝒲 σ).ρ ((1 : GL (Fin N) L).val.map (integralEmbedding σ))).map j := by
    rw [Weight.map_ρ, Weight.map_ρ]; exact congrArg _ (Matrix.ext (b σ))
  have : (rho' 𝒲 g).map j = (rho' 𝒲 1).map j := Matrix.ext fun u v =>
    (map_prod j _ _).trans (.trans (Finset.prod_congr rfl fun σ _ => congrFun₂ (e σ) (u σ) (v σ)) (map_prod j _ _).symm)
  change j _ • ((rho' 𝒲 g).map j).vecMulLinear = 1
  rw [a, this, rho'_one]; exact LinearMap.ext (by simp)

def baseChangeRowVectors (𝒲 : Emb p L → Weight N) (k : ℤ) (j : NormalClosureIntegers L →+* R) (f : R →+* R') :
    LocalMonoidModule.LocalModuleBaseChange f (LocalMonoidModule.rows' 𝒲 k j) (LocalMonoidModule.rows' 𝒲 k (f.comp j)) where
  η := ⟨⟨(f ∘ ·), fun _ _ => funext fun _ => map_add f _ _⟩, fun _ _ => funext fun _ => map_mul f _ _⟩
  bc := ⟨_, Pi.basisFun R (∀ σ, (𝒲 σ).d), Pi.basisFun R' _, fun u => funext fun v => by
    change f (Pi.basisFun R _ u v) = Pi.basisFun R' _ u v
    by_cases v = u <;> simp [*]⟩
  act _ x := funext fun u => (map_mul f _ _).trans (congrArg _ (RingHom.map_vecMul f _ x u))
end rows

section places
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K] {R : Type} [CommRing R]

theorem good_rows' (V : Places p K) (𝒲 : ∀ u, Emb p (V.𝒦 u) → Weight N) (k : V.ι → ℤ) (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R)
    (nil : IsNilpotent (p : R)) : V.Good fun u => LocalMonoidModule.rows' (𝒲 u) (k u) (j u) :=
  ⟨fun u => have h := isAct_rows' (𝒲 u) (k u) (j u); ⟨iwahori_le_monoid, h.add, h.one, fun x a y b => h.mul x (mon_le a) y (mon_le b)⟩,
    fun u => basis_lev.mem_iff.1 (smooth_rows' (𝒲 u) (k u) (j u) nil)⟩

theorem act_rows' (V : Places p K) (𝒲 : ∀ u, Emb p (V.𝒦 u) → Weight N) (k : V.ι → ℤ) (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) (u : V.ι) :
    IsAct (mon _ N) fun g => (LocalMonoidModule.rows' (𝒲 u) (k u) (j u)).A g :=
  have h := isAct_rows' (𝒲 u) (k u) (j u); ⟨iwahori_le_monoid, h.add, h.one, fun x a y b => h.mul x (mon_le a) y (mon_le b)⟩

theorem act_alg (V : Places p K) (𝒱 : Weight N) (k : V.ι → ℤ) (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) (u : V.ι) :
    IsAct (mon _ N) fun g => (V.alg 𝒱 k j u).A g :=
  have h := V.isAct_alg 𝒱 k j u; ⟨iwahori_le_monoid, h.add, h.one, fun x a y b => h.mul x (mon_le a) y (mon_le b)⟩

theorem rep_apply_of {V : Places p K} {M : ∀ u, LocalMonoidModule N R (V.𝒦 u)} (act : ∀ u, IsAct (mon _ N) fun g => (M u).A g)
    (g : V.J N) : (V.rep M).ρ g = PiTensorProduct.map fun u => (M u).A (V.loc u g.1⁻¹) := by
  have A1 (u : V.ι) : (M u).A 1 = 1 := LinearMap.ext (act u).one
  refine Classical.epsilon_spec (p := fun ρ : Representation R _ _ => ∀ g : V.J N, ρ g = PiTensorProduct.map fun u => (M u).A (V.loc u g.1⁻¹))
    ⟨⟨⟨fun g => PiTensorProduct.map fun u => (M u).A (V.loc u g.1⁻¹), by simp [A1]⟩, fun a b => ?_⟩, fun _ => rfl⟩ g
  simp only [← PiTensorProduct.map_mul, Subgroup.coe_mul, mul_inv_rev, map_mul]
  exact congrArg _ (funext fun u => LinearMap.ext ((act u).mul _ (iwahori_le_monoid (V.loc_J b⁻¹ u)) _ (iwahori_le_monoid (V.loc_J a⁻¹ u))))
end places

end ArtinAllFieldsProofs.EfAuto.S1OffLatP
