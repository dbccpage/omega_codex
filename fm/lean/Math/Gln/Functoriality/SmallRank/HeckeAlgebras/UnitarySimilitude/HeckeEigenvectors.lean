import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.CentralOperators
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeIsomorphisms
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeEigenvectors
open Hk LocalHeckeLift
section
variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {V V' : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V'] {ρ : Γ →* Module.End ℂ V} {ρ' : Γ →* Module.End ℂ V'}

theorem hecke_map_of_additive_intertwiner (A : V →+ V') (hA : ∀ g v, A (ρ g v) = ρ' g (A v)) {φ : Γ → ℤ} (hφ : HFn K φ) (v : V) :
    A (hk K ρ φ v) = hk K ρ' φ (A v) := by
  rw [hk_eq hφ, hk_eq hφ, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, hA]

theorem joint_eig (n : ℕ) : ∀ (W : Submodule ℂ V) [FiniteDimensional ℂ W] (_ : W ≠ ⊥)
    (T : ℕ → Module.End ℂ V) (_ : ∀ j, ∀ x ∈ W, T j x ∈ W)
    (_ : ∀ i j, ∀ x ∈ W, T i (T j x) = T j (T i x)),
    ∃ y ∈ W, y ≠ 0 ∧ ∃ t : ℕ → ℂ, ∀ j < n, T j y = t j • y := by
  induction n with
  | zero =>
    intro W _ hW T _ _
    obtain ⟨y, hy, h0⟩ := (Submodule.ne_bot_iff W).1 hW
    exact ⟨y, hy, h0, 0, fun j hj => absurd hj (by omega)⟩
  | succ n ih =>
    intro W _ hW T hs hc
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((T n).restrict (hs n))
    obtain ⟨z, hz⟩ := hμ.exists_hasEigenvector
    have hz1 := hz.apply_eq_smul
    have hz1' : T n (z : V) = μ • (z : V) := congrArg Subtype.val hz1
    let W' : Submodule ℂ V := W ⊓ LinearMap.ker (T n - μ • LinearMap.id)
    have hW' : W' ≠ ⊥ := by
      refine (Submodule.ne_bot_iff _).2 ⟨z, ⟨z.2, ?_⟩, fun h => hz.2 (Subtype.ext h)⟩
      simp [hz1']
    have : FiniteDimensional ℂ W' := Submodule.finiteDimensional_inf_left _ _
    have mem' : ∀ x, x ∈ W' ↔ x ∈ W ∧ T n x = μ • x := fun x => by
      simp [W', Submodule.mem_inf, sub_eq_zero]
    obtain ⟨y, hy, h0, t, ht⟩ := ih W' hW' T (fun j x hx => by
        obtain ⟨a, b⟩ := (mem' x).1 hx
        exact (mem' _).2 ⟨hs j x a, by rw [hc n j x a, b, map_smul]⟩)
      (fun i j x hx => hc i j x ((mem' x).1 hx).1)
    refine ⟨y, ((mem' y).1 hy).1, h0, Function.update t n μ, fun j hj => ?_⟩
    by_cases e : j = n
    · subst e; rw [Function.update_self]; exact ((mem' y).1 hy).2
    · rw [Function.update_of_ne e]; exact ht j (by omega)
end

section
variable {Γ : Type} [Group Γ]

theorem rightTranslation_apply₈ (g : Γ) (f : Γ → ℂ) (x : Γ) : rt Γ g f x = f (x * g) := rfl

theorem mem_doubleCosetFunctions₂ {K Δ : Subgroup Γ} {f : Γ → ℂ} : f ∈ DoubleCosetFunctions K Δ ↔
    (∀ a ∈ K, ∀ x, f (x * a) = f x) ∧ ∀ γ ∈ Δ, ∀ x, f (γ * x) = f x := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun a ha x => congrFun (mem_subgroupFixedVectors₂.1 h1 a ha) x, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨mem_subgroupFixedVectors₂.2 fun a ha => funext fun x => h1 a ha x, h2⟩

theorem automorphicForm_fd {K Δ : Subgroup Γ} (X : Finset Γ) (hX : ∀ x, ∃ γ ∈ Δ, ∃ a ∈ X, ∃ b ∈ K, x = γ * a * b) :
    FiniteDimensional ℂ (DoubleCosetFunctions K Δ) := by
  let L : DoubleCosetFunctions K Δ →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun f a => (f : Γ → ℂ) a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective L fun f f' h => Subtype.ext (funext fun x => ?_)
  obtain ⟨γ, hγ, a, ha, b, hb, rfl⟩ := hX x
  have h1 := mem_doubleCosetFunctions₂.1 f.2
  have h2 := mem_doubleCosetFunctions₂.1 f'.2
  rw [h1.1 b hb, h1.2 γ hγ, h2.1 b hb, h2.2 γ hγ]
  exact congrFun h ⟨a, ha⟩

theorem hecke_rightTranslation_eq_finsum {K : Subgroup Γ} {φ : Γ → ℤ} (hφ : HFn K φ) {x : Γ → ℂ} (hx : x ∈ subgroupFixedVectors K (rt Γ)) (g : Γ) :
    hk K (rt Γ) φ x g = ∑ᶠ y : Γ ⧸ K, (φ (g⁻¹ * y.out) : ℂ) * x y.out := by
  have hA : ∀ δ ∉ sup hφ, φ δ.out = 0 := fun δ h => by by_contra h'; exact h ((mem_sup hφ).2 h')
  have hxf : ∀ a ∈ K, ∀ u, x (u * a) = x u := fun a ha u => congrFun (mem_subgroupFixedVectors₂.1 hx a ha) u
  have e := fs_left (U := K) (M := ℂ) g (f := fun u => (φ (g⁻¹ * u) : ℂ) * x u) (fun u a ha => by
    rw [← mul_assoc, (hφ.1 a ha _).2, hxf a ha])
  rw [← e, hk_apply_eq_sum_of_support_subset φ _ hA, Finset.sum_apply, finsum_eq_sum_of_support_subset (s := sup hφ)]
  · refine Finset.sum_congr rfl fun δ _ => ?_
    simp [rightTranslation_apply₈]
  · intro δ h
    by_contra h'
    exact h (by simp [hA δ h'])
end

section
variable {Γ H : Type} [Group Γ] [Group H] [TopologicalSpace Γ] [TopologicalSpace H]
  [IsTopologicalGroup Γ] [IsTopologicalGroup H] [T2Space H]

theorem lp (p : Γ →* H) (a : H →* Γ) (pa : ∀ g, p (a g) = g) (g : Γ) : p ((a (p g))⁻¹ * g) = 1 := by
  rw [map_mul, map_inv, pa, inv_mul_cancel]

theorem aux1 {G : Type} [Group G] {A A' g g' : G} (c : Commute A' (A⁻¹ * g)) :
    (A * A')⁻¹ * (g * g') = (A⁻¹ * g) * (A'⁻¹ * g') := by
  have c' := c.inv_left.eq
  calc (A * A')⁻¹ * (g * g') = (A'⁻¹ * (A⁻¹ * g)) * g' := by group
    _ = _ := by rw [c']; group

theorem aux2 {G : Type} [Group G] {A g : G} (c : Commute A (A⁻¹ * g)) : A * g⁻¹ = (A⁻¹ * g)⁻¹ := by
  have := c.inv_right.eq
  rw [mul_inv_rev, inv_inv] at this ⊢
  exact mul_right_cancel (b := A) (by rw [mul_assoc, this, mul_assoc])

def lev (p : Γ →* H) (a : H →* Γ) (pa : ∀ g, p (a g) = g) (comm : ∀ g δ, p δ = 1 → Commute (a g) δ)
    (K₀ : Subgroup H) (V : Subgroup Γ) : Subgroup Γ where
  carrier := {g | p g ∈ K₀ ∧ (a (p g))⁻¹ * g ∈ V}
  one_mem' := by simp [one_mem]
  mul_mem' := by
    rintro g g' ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨by rw [map_mul]; exact mul_mem h1 h3, ?_⟩
    rw [map_mul, map_mul, aux1 (comm (p g') _ (lp p a pa g))]
    exact mul_mem h2 h4
  inv_mem' := by
    rintro g ⟨h1, h2⟩
    refine ⟨by rw [map_inv]; exact inv_mem h1, ?_⟩
    rw [map_inv, map_inv, inv_inv, aux2 (comm (p g) _ (lp p a pa g))]
    exact inv_mem h2

variable {p : Γ →* H} {a : H →* Γ} {pa : ∀ g, p (a g) = g} {comm : ∀ g δ, p δ = 1 → Commute (a g) δ}
  {K₀ : Subgroup H} {V : Subgroup Γ}

theorem mem_lev {g : Γ} : g ∈ lev p a pa comm K₀ V ↔ p g ∈ K₀ ∧ (a (p g))⁻¹ * g ∈ V := Iff.rfl

theorem level_isLevelSplitting : LocalHeckeLift.Sp p a (lev p a pa comm K₀ V) K₀ where
  pa := pa
  comm := comm
  aK g hg := ⟨by rwa [pa], by rw [pa]; simp [one_mem]⟩
  pK _ h := h.1

theorem lev_open (hp : Continuous p) (ha : Continuous a) (h0 : IsOpen (K₀ : Set H))
    (hV : IsOpen (V : Set Γ)) : IsOpen (lev p a pa comm K₀ V : Set Γ) :=
  (h0.preimage hp).inter (hV.preimage ((ha.comp hp).inv.mul continuous_id))

theorem lev_cpt (hp : Continuous p) (ha : Continuous a) (h0 : IsCompact (K₀ : Set H))
    (hV : IsCompact (V : Set Γ)) : IsCompact (lev p a pa comm K₀ V : Set Γ) := by
  have h1 : IsCompact ((V : Set Γ) ∩ {l | p l = 1}) :=
    hV.inter_right (isClosed_eq hp continuous_const)
  have h2 := (h0.prod h1).image (f := fun q : H × Γ => a q.1 * q.2)
    ((ha.comp continuous_fst).mul continuous_snd)
  convert h2 using 1
  ext g
  constructor
  · intro hg
    exact ⟨(p g, (a (p g))⁻¹ * g), ⟨hg.1, hg.2, lp p a pa g⟩, by simp⟩
  · rintro ⟨⟨h, l⟩, ⟨e1, e2, e3⟩, rfl⟩
    have e3' : p l = 1 := e3
    refine ⟨?_, ?_⟩
    · simpa [pa, e3'] using e1
    · simpa [pa, e3'] using e2

theorem fix_lev {W : Type} [AddCommGroup W] [Module ℂ W] {ρ : Γ →* Module.End ℂ W} {x : W}
    (h1 : ∀ g ∈ K₀, ρ (a g) x = x) (h2 : x ∈ subgroupFixedVectors V ρ) : x ∈ subgroupFixedVectors (lev p a pa comm K₀ V) ρ := by
  refine mem_subgroupFixedVectors₂.2 fun g hg => ?_
  have : g = a (p g) * ((a (p g))⁻¹ * g) := by group
  rw [this, map_mul, Module.End.mul_apply, mem_subgroupFixedVectors₂.1 h2 _ hg.2, h1 _ hg.1]
end
end HeckeEigenvectors
end UnitarySimilitudeShimura
end
end
section
open scoped Classical Matrix NumberField
open Matrix IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeEigenvectors
open Hk LocalHeckeLift
section abs
variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : Γ →* Module.End ℂ V}

theorem hecke_of_support_single_coset {D : Γ → ℤ} (hD : HFn K D) {g₀ : Γ} (hs : ∀ g, D g ≠ 0 → ∃ c ∈ K, g = g₀ * c)
    (h1 : D g₀ = 1) {y : V} (hy : y ∈ subgroupFixedVectors K ρ) : hk K ρ D y = ρ g₀ y := by
  have hA : ∀ δ ∉ ({(g₀ : Γ ⧸ K)} : Finset (Γ ⧸ K)), D δ.out = 0 := fun δ h => by
    by_contra h'
    obtain ⟨c, hc, e⟩ := hs _ h'
    refine h (Finset.mem_singleton.2 ?_)
    rw [← QuotientGroup.out_eq' δ, e]
    exact QuotientGroup.eq.2 (by simpa using hc)
  rw [hk_apply_eq_sum_of_support_subset D _ hA, Finset.sum_singleton]
  have := term hD hy 1 g₀
  rw [one_mul, one_mul] at this
  rw [this, h1, one_smul]

theorem hecke_eq_finsum_smul {D : Γ → ℤ} (hD : HFn K D) (y : V) :
    hk K ρ D y = ∑ᶠ δ : Γ ⧸ K, D δ.out • ρ δ.out y := by
  have hA : ∀ δ ∉ sup hD, D δ.out = 0 := fun δ h => by by_contra h'; exact h ((mem_sup hD).2 h')
  rw [hk_apply_eq_sum_of_support_subset D _ hA, finsum_eq_sum_of_support_subset]
  intro δ h
  by_contra h'
  exact h (by simp [hA δ h'])

theorem hecke_translate_central₂ {D D' : Γ → ℤ} (hD : HFn K D) {z : Γ} (hz : ∀ g, z * g = g * z) (e : ∀ g, D' g = D (z * g)) :
    HFn K D' ∧ ∀ y ∈ subgroupFixedVectors K ρ, hk K ρ D' y = ρ z⁻¹ (hk K ρ D y) := by
  have hD' : HFn K D' := by
    refine ⟨fun a ha g => ⟨?_, ?_⟩, ?_⟩
    · rw [e, e, ← mul_assoc, hz, mul_assoc, (hD.1 a ha _).1]
    · rw [e, e, ← mul_assoc, (hD.1 a ha _).2]
    · refine ((sup hD).image (z⁻¹ • ·)).finite_toSet.subset fun δ h => ?_
      refine mem_img hD z⁻¹ δ ?_
      rw [inv_inv, ← e]; exact h
  refine ⟨hD', fun y hy => ?_⟩
  have hA : ∀ δ ∉ sup hD', D' δ.out = 0 := fun δ h => by by_contra h'; exact h ((mem_sup hD').2 h')
  have e1 := fs_left (U := K) (M := V) z (f := fun u => D u • ρ u y) (fun g a ha => by
    rw [(hD.1 a ha _).2, fix_mul hy _ ha])
  have e2 : ρ z (hk K ρ D' y) = hk K ρ D y := by
    rw [hecke_eq_finsum_smul hD, ← e1, hk_apply_eq_sum_of_support_subset D' _ hA, map_sum, finsum_eq_sum_of_support_subset (s := sup hD')]
    · refine Finset.sum_congr rfl fun δ _ => ?_
      rw [map_zsmul, e, map_mul, Module.End.mul_apply]
    · intro δ h
      by_contra h'
      exact h (by simp [← e, hA δ h'])
  rw [← e2, ← Module.End.mul_apply, ← map_mul]
  simp
end abs
section loc
variable {E : Type} [Field E] [NumberField E] (w : Pl E) (N : ℕ)

theorem ex_pi : ∃ ϖ : (Ew E w)ˣ, Valued.v (ϖ : Ew E w) = WithZero.exp (-1 : ℤ) := by
  obtain ⟨x, hx⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective E w (WithZero.exp (-1 : ℤ))
  have h0 : x ≠ 0 := fun e => by rw [e, map_zero] at hx; exact WithZero.zero_ne_coe hx
  exact ⟨Units.mk0 x h0, hx⟩

variable {N}
def pm (σ : Equiv.Perm (Fin N)) : GLw w N :=
  ⟨σ.symm.toPEquiv.toMatrix, σ.toPEquiv.toMatrix, by simp [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans],
    by simp [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]⟩

theorem permMatrix_mem_integral (σ : Equiv.Perm (Fin N)) : pm w σ ∈ KOs w N := by
  rw [mem_kos]
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · change Valued.v ((σ.symm.toPEquiv.toMatrix : Matrix _ _ (Ew E w)) i j) ≤ 1
    rw [PEquiv.toMatrix_apply]; split_ifs <;> simp
  · change Valued.v ((σ.toPEquiv.toMatrix : Matrix _ _ (Ew E w)) i j) ≤ 1
    rw [PEquiv.toMatrix_apply]; split_ifs <;> simp

theorem permMatrix_conj_diagonal (σ : Equiv.Perm (Fin N)) (d : Fin N → Ew E w) :
    (pm w σ).val * diagonal d * ((pm w σ)⁻¹).val = diagonal (d ∘ σ.symm) := by
  change (σ.symm.toPEquiv.toMatrix * diagonal d * σ.toPEquiv.toMatrix : Matrix _ _ (Ew E w)) = _
  ext i j
  simp [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, diagonal_apply]

theorem v_ne {ϖ : (Ew E w)ˣ} : Valued.v (ϖ : Ew E w) ≠ 0 := by simp

theorem dj_top_mul_comm (x : (Ew E w)ˣ) (g : GLw w N) : dj N x * g = g * dj N x := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, partialDiagonal_val]
  have : (fun i : Fin N => if i.val < N then x.val else 1) = fun _ => x.val := funext fun i => by simp
  rw [this]
  ext i j
  simp [mul_comm]

theorem one_mem_integralGLSet : (1 : GLw w N) ∈ IntegralGLSet w N := (mem_kos _).1 (one_mem _)

theorem dj_mem_Tset (j : ℕ) {x : (Ew E w)ˣ} (hx : Valued.v (x : Ew E w) = WithZero.exp (-1 : ℤ)) :
    (dj j x : GLw w N) ∈ HeckeDoubleCoset₂ w N j :=
  ⟨1, one_mem_integralGLSet w, 1, one_mem_integralGLSet w, x, hx, by simp [partialDiagonal_val]⟩

theorem exists_eq_mul_dj_mul_of_mem_Tset {j : ℕ} {g : GLw w N} (h : g ∈ HeckeDoubleCoset₂ w N j) : ∃ a ∈ KOs w N, ∃ b ∈ KOs w N, ∃ x : (Ew E w)ˣ,
    Valued.v (x : Ew E w) = WithZero.exp (-1 : ℤ) ∧ g = a * dj j x * b := by
  obtain ⟨a, ha, b, hb, x, hx, e⟩ := h
  have h0 : x ≠ 0 := fun e => by rw [e, map_zero] at hx; exact WithZero.zero_ne_coe hx
  refine ⟨a, (mem_kos _).2 ha, b, (mem_kos _).2 hb, Units.mk0 x h0, hx, Units.ext ?_⟩
  rw [e, Units.val_mul, Units.val_mul, partialDiagonal_val]; rfl

theorem unit_quot {x y : (Ew E w)ˣ} (hx : Valued.v (x : Ew E w) = WithZero.exp (-1 : ℤ))
    (hy : Valued.v (y : Ew E w) = WithZero.exp (-1 : ℤ)) : Valued.v ((x * y⁻¹ : (Ew E w)ˣ) : Ew E w) = 1 := by
  have hy0 : Valued.v (y : Ew E w) ≠ 0 := by simp
  rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hx, ← hy, mul_inv_cancel₀ hy0]

theorem t0_set {g : GLw w N} (h : g ∈ HeckeDoubleCoset₂ w N 0) : g ∈ KOs w N := by
  obtain ⟨a, ha, b, hb, x, hx, e⟩ := exists_eq_mul_dj_mul_of_mem_Tset w h
  have : (dj 0 x : GLw w N) = 1 := Units.ext (by rw [partialDiagonal_val]; simp)
  rw [e, this, mul_one]; exact mul_mem ha hb

theorem exists_eq_scalar_mul_of_mem_heckeDoubleCoset {g : GLw w N} {z : (Ew E w)ˣ} (hz : Valued.v (z : Ew E w) = WithZero.exp (-1 : ℤ))
    (h : g ∈ HeckeDoubleCoset₂ w N N) : ∃ c ∈ KOs w N, g = dj N z * c := by
  obtain ⟨a, ha, b, hb, x, hx, e⟩ := exists_eq_mul_dj_mul_of_mem_Tset w h
  refine ⟨a * dj N (x * z⁻¹) * b, mul_mem (mul_mem ha (partialDiagonal_mem_integral N (unit_quot w hx hz))) hb, ?_⟩
  have : (dj N x : GLw w N) = dj N z * dj N (x * z⁻¹) := by rw [← dj_map_mul]; simp
  rw [e, this]
  calc a * (dj N z * dj N (x * z⁻¹)) * b = (a * dj N z) * dj N (x * z⁻¹) * b := by group
    _ = (dj N z * a) * dj N (x * z⁻¹) * b := by rw [dj_top_mul_comm w z a]
    _ = _ := by group

theorem hk_Tj_zero_eq_self {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : GLw w N →* Module.End ℂ V} {y : V}
    (hy : y ∈ subgroupFixedVectors (KOs w N) ρ) : hk (KOs w N) ρ (HeckeIndicator₂ w N 0) y = y := by
  have h1 : (1 : GLw w N) ∈ HeckeDoubleCoset₂ w N 0 := by
    obtain ⟨x, hx⟩ := ex_pi w
    have := dj_mem_Tset w (N := N) 0 hx
    rwa [show (dj 0 x : GLw w N) = 1 from Units.ext (by rw [partialDiagonal_val]; simp)] at this
  rw [hecke_of_support_single_coset (g₀ := 1) (heckeFunction_heckeIndicator 0) (fun g hg => ⟨g, t0_set w (by
    by_contra h; exact hg (Set.indicator_of_notMem h _)), by simp⟩) (by simp [HeckeIndicator₂, h1]) hy]
  simp

theorem hk_Tj_top_eq_rep_dj {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : GLw w N →* Module.End ℂ V} {y : V}
    (hy : y ∈ subgroupFixedVectors (KOs w N) ρ) {z : (Ew E w)ˣ} (hz : Valued.v (z : Ew E w) = WithZero.exp (-1 : ℤ)) :
    hk (KOs w N) ρ (HeckeIndicator₂ w N N) y = ρ (dj N z) y :=
  hecke_of_support_single_coset (heckeFunction_heckeIndicator N) (fun g hg => exists_eq_scalar_mul_of_mem_heckeDoubleCoset w hz (by
    by_contra h; exact hg (Set.indicator_of_notMem h _))) (by simp [HeckeIndicator₂, dj_mem_Tset w N hz]) hy

theorem scalar_mul_mem_heckeDoubleCoset_sub {j : ℕ} (hj : j ≤ N) {g : GLw w N} (h : g⁻¹ ∈ HeckeDoubleCoset₂ w N j) {z : (Ew E w)ˣ}
    (hz : Valued.v (z : Ew E w) = WithZero.exp (-1 : ℤ)) : dj N z * g ∈ HeckeDoubleCoset₂ w N (N - j) := by
  obtain ⟨a, ha, b, hb, x, hx, e⟩ := exists_eq_mul_dj_mul_of_mem_Tset w h
  have e' : g = b⁻¹ * dj j x⁻¹ * a⁻¹ := by
    rw [← inv_dj, ← inv_inv g, e]; group
  let σ : Equiv.Perm (Fin N) := Fin.revPerm
  have key : (dj N z : GLw w N) * dj j x⁻¹ = dj j (z * x⁻¹) * pm w σ * dj (N - j) z * (pm w σ)⁻¹ := by
    have c1 := permMatrix_conj_diagonal w σ fun i : Fin N => if i.val < N - j then z.val else 1
    rw [← partialDiagonal_val] at c1
    have c2 : dj j (z * x⁻¹) * pm w σ * dj (N - j) z * (pm w σ)⁻¹ =
      dj j (z * x⁻¹) * (pm w σ * dj (N - j) z * (pm w σ)⁻¹) := by group
    rw [c2]
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul (dj j (z * x⁻¹)), Units.val_mul (pm w σ * _), Units.val_mul (pm w σ), c1,
      partialDiagonal_val, partialDiagonal_val, partialDiagonal_val, diagonal_mul_diagonal, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i => ?_)
    have h1 : (Fin.rev i).val = N - (i.val + 1) := Fin.val_rev i
    have h2 := i.isLt
    have h3 : (σ.symm i).val = N - (i.val + 1) := h1
    simp only [Function.comp_apply, h3, if_pos h2]
    by_cases c : i.val < j
    · rw [if_pos c, if_pos c, if_neg (by omega)]; simp
    · rw [if_neg c, if_neg c, if_pos (by omega)]; simp
  rw [e', ← mul_assoc, ← mul_assoc, dj_top_mul_comm w z b⁻¹, mul_assoc b⁻¹, key]
  have m1 := mul_mem_Tset_right (inv_mem ha) (mul_mem_Tset_left (inv_mem hb) (mul_mem_Tset_right (inv_mem (permMatrix_mem_integral w σ))
    (mul_mem_Tset_left (mul_mem (partialDiagonal_mem_integral j (unit_quot w hz hx)) (permMatrix_mem_integral w σ)) (dj_mem_Tset w (N - j) hz))))
  simpa [mul_assoc] using m1

theorem heckeIndicator_inv {j : ℕ} (hj : j ≤ N) {z : (Ew E w)ˣ} (hz : Valued.v (z : Ew E w) = WithZero.exp (-1 : ℤ))
    (g : GLw w N) : HeckeIndicator₂ w N j g⁻¹ = HeckeIndicator₂ w N (N - j) (dj N z * g) := by
  have : g⁻¹ ∈ HeckeDoubleCoset₂ w N j ↔ dj N z * g ∈ HeckeDoubleCoset₂ w N (N - j) := by
    refine ⟨fun h => scalar_mul_mem_heckeDoubleCoset_sub w hj h hz, fun h => ?_⟩
    have h' := scalar_mul_mem_heckeDoubleCoset_sub w (Nat.sub_le N j) (g := (dj N z * g)⁻¹) (by simpa using h) hz
    rw [Nat.sub_sub_self hj] at h'
    have : dj N z * (dj N z * g)⁻¹ = g⁻¹ := by
      rw [_root_.mul_inv_rev, ← mul_assoc, dj_top_mul_comm w z g⁻¹]
      simp
    rwa [this] at h'
  simp only [HeckeIndicator₂, Set.indicator, this, Pi.one_apply]

def AdjointHeckeIndicator (N j : ℕ) (g : GLw w N) : ℤ := HeckeIndicator₂ w N j g⁻¹

theorem isHeckeFunction_adjointHeckeIndicator {j : ℕ} (hj : j ≤ N) : HFn (KOs w N) (AdjointHeckeIndicator w N j) := by
  obtain ⟨z, hz⟩ := ex_pi w
  exact (hecke_translate_central₂ (ρ := (1 : GLw w N →* Module.End ℂ ℂ)) (heckeFunction_heckeIndicator (N - j)) (dj_top_mul_comm w z) (heckeIndicator_inv w hj hz)).1

theorem hk_Tv_eigenvalue_div {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : GLw w N →* Module.End ℂ V} {y : V} {j : ℕ}
    (hj : j ≤ N) (hy : y ∈ subgroupFixedVectors (KOs w N) ρ) {s u : ℂ} (h1 : hk (KOs w N) ρ (HeckeIndicator₂ w N (N - j)) y = s • y)
    (h2 : hk (KOs w N) ρ (HeckeIndicator₂ w N N) y = u • y) (h0 : y ≠ 0) :
    u ≠ 0 ∧ hk (KOs w N) ρ (AdjointHeckeIndicator w N j) y = (s / u) • y := by
  obtain ⟨z, hz⟩ := ex_pi w
  have e := (hecke_translate_central₂ (ρ := ρ) (heckeFunction_heckeIndicator (N - j)) (dj_top_mul_comm w z) (heckeIndicator_inv w hj hz)).2 y hy
  rw [hk_Tj_top_eq_rep_dj w hy hz] at h2
  have hm : ρ (dj N z)⁻¹ (ρ (dj N z) y) = y := by
    rw [← Module.End.mul_apply, ← map_mul]; simp
  have hu : u ≠ 0 := fun h => by
    rw [h2, h, zero_smul, map_zero] at hm; exact h0 hm.symm
  refine ⟨hu, ?_⟩
  have : ρ (dj N z)⁻¹ y = u⁻¹ • y := by
    rw [h2, map_smul] at hm
    calc ρ (dj N z)⁻¹ y = u⁻¹ • (u • ρ (dj N z)⁻¹ y) := by rw [smul_smul, inv_mul_cancel₀ hu, one_smul]
      _ = u⁻¹ • y := by rw [hm]
  change hk (KOs w N) ρ (fun g => HeckeIndicator₂ w N j g⁻¹) y = _
  rw [e, h1, map_smul, this, smul_smul, div_eq_mul_inv]
end loc
end HeckeEigenvectors
end UnitarySimilitudeShimura
end
end
