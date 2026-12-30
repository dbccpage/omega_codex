import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part13
namespace ComplementsTheory
section
open scoped Classical
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
open GroupRingTracePairing
theorem GroupRingTracePairing.card_le_card_linearMap_mul_card_coboundary {Γ : Type} [Group Γ] {Kx M H Ω : Type} [AddCommGroup Kx] [Module (IntGroupRing Γ) Kx]
    [AddCommGroup M] [Module (IntGroupRing Γ) M] [Finite M] [Group H] [AddCommGroup Ω] [DistribMulAction H Ω]
    {p : H →* Γ} {κ : Kx →+ Ω} {l : ℕ} [Fact l.Prime] [Finite (M →ₗ[IntGroupRing Γ] Kx)]
    (hM : ∀ x : M, l • x = 0) (hp : Function.Surjective p) (hκ : Function.Injective κ)
    (hκe : ∀ g a, κ (o (p g) • a) = g • κ a)
    (hfix : ∀ ω : Ω, (∀ g, p g = 1 → g • ω = ω) → ω ∈ κ.range)
    (hc : Nat.card {ω : Ω // l • ω = 0} = l) : Finite (cob M Ω p).range ∧
      Nat.card M ≤ Nat.card (M →ₗ[IntGroupRing Γ] Kx) * Nat.card (cob M Ω p).range := by
  let K : AddSubgroup Ω := (nsmulAddMonoidHom l).ker
  have hK : Nat.card K = l := hc
  have : Finite K := Nat.finite_of_card_ne_zero (hK ▸ (Fact.out : l.Prime).ne_zero)
  have : Finite (M →+ K) := finHom
  have : Finite (M →+ Ω) := Finite.of_injective
    (fun μ : M →+ Ω => μ.codRestrict K fun x => by
      change l • μ x = 0
      rw [← map_nsmul, hM, map_zero])
    fun a b e => AddMonoidHom.ext fun x => congrArg Subtype.val (DFunLike.congr_fun e x)
  let e : ZMod l ≃+ K := addEquivOfPrimeCardEq (Nat.card_zmod l) hK
  have a1 : Nat.card (M →+ ZMod l) ≤ Nat.card (M →+ Ω) := Nat.card_le_card_of_injective
    (fun ξ => K.subtype.comp (e.toAddMonoidHom.comp ξ)) fun a b h => AddMonoidHom.ext fun x =>
      e.injective (Subtype.ext (DFunLike.congr_fun h x))
  choose b hb using fun μ : (cob M Ω p).ker => exists_linear_of_equivariant hp hκ hκe hfix μ.1 fun h x =>
    sub_eq_zero.1 (DFunLike.congr_fun (congrFun μ.2 h) x)
  refine ⟨Finite.of_surjective _ (cob M Ω p).rangeRestrict_surjective, ?_⟩
  rw [card_dual hM, card_eq_card_ker_mul_card_range (cob M Ω p)] at a1
  exact a1.trans (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective b fun x y h =>
    Subtype.ext (AddMonoidHom.ext fun g => by rw [← hb, ← hb, h])))
theorem GroupRingTracePairing.arith {S K U F L P₁ P₀ M a b i x B : ℕ} (c1 : F * L = K * U) (c2 : S ≤ K)
    (c3 : P₀ ≤ a * b * U) (c5 : a ≤ i) (c6 : P₁ = x * i) (hc : F * P₁ = P₀ * M) (cB : M ≤ x * B)
    (h1 : 0 < P₁) (h2 : 0 < U) : S ≤ L * (b * B) := by
  have key : F ≤ U * (b * B) := by
    refine Nat.le_of_mul_le_mul_right ?_ h1
    rw [hc, c6]
    calc _ ≤ _ := Nat.mul_le_mul (c3.trans (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ c5))) cB
      _ = _ := by ring
  refine c2.trans (Nat.le_of_mul_le_mul_right ?_ h2)
  rw [← c1]
  calc _ ≤ _ := Nat.mul_le_mul_right _ key
    _ = _ := by ring
theorem algebraicDualityBound_of_nakayamaRim_cartan_euler (h1 : T.NakayamaRimKernel) (h2 : T.Cartan) (h3 : T.Euler) : T.AlgebraicGreenbergWilesBound := by
  intro l Γ _ _ 𝔅 Cb Kx _ _ _ _ _ _ C d ι M _ _ _ H Ω I _ _ _ _ p κ ψ L hT hM hp hκ hκe hfix hdiv
    hcard _ Sel
  obtain ⟨m, n, A, _, _, φ₀, c, φ, π, h, hc⟩ := setup h1 h2 h3 hT M hM
  have := Fact.mk hT.prime
  have hl := hT.prime.ne_zero
  have := h.fin
  have := fin_Q (Γ := Γ) (X := Fin m → IntGroupRing Γ) hl
  have := fin_Q (Γ := Γ) (X := Fin n → IntGroupRing Γ) hl
  have : Finite (M →ₗ[IntGroupRing Γ] P1 l π) := finite_linearMap_intGroupRing
  have : Finite (P1 l π →ₗ[IntGroupRing Γ] M) := finite_linearMap_intGroupRing
  have : Finite (Q Γ l (Fin n → IntGroupRing Γ) →ₗ[IntGroupRing Γ] M) := finite_linearMap_intGroupRing
  have : Finite (M →ₗ[IntGroupRing Γ] Q Γ l (Fin n → IntGroupRing Γ)) := finite_linearMap_intGroupRing
  have : Finite (Q Γ l (Fin m → IntGroupRing Γ) →ₗ[IntGroupRing Γ] M) := finite_linearMap_intGroupRing
  obtain ⟨kq, fK⟩ := card_ker_postcomp_eq hT h hM
  have := fK inferInstance
  obtain ⟨fB, cB⟩ := card_le_card_linearMap_mul_card_coboundary hM hp hκ hκe hfix hcard
  have : Module.Finite (IntGroupRing Γ) M := Module.Finite.of_finite
  obtain ⟨s, ε, hε⟩ := Module.Finite.exists_fin' (IntGroupRing Γ) M
  obtain ⟨T, hT'⟩ := exT M hM
  obtain ⟨B0, hB0⟩ := exP hT' (higmanCondition_quotient_multiples (l := l) (higmanCondition_fin_pi_intGroupRing (Γ := Γ) n))
  obtain ⟨BF, hBF⟩ := exP hT' (higmanCondition_quotient_multiples (l := l) (higmanCondition_fin_pi_intGroupRing (Γ := Γ) m))
  choose ψb hψb using fun i => descQ (Γ := Γ) (l := l) (fun z : ZMod l => by simp)
    ((ψ i).comp (c ∘ₗ π).toAddMonoidHom)
  replace hψb : ∀ i q, ψb i (mq Γ l _ q) = ψ i (c (π q)) := hψb
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ((Q Γ l (Fin m → IntGroupRing Γ) →ₗ[IntGroupRing Γ] M) × ∀ i, L i) →+
      (Q Γ l (Fin n → IntGroupRing Γ) →ₗ[IntGroupRing Γ] M),
      ∀ x, Θ x = x.1 ∘ₗ qm l (φ ∘ₗ π) - ∑ i, NormOfAddHom Γ (rk hM (ψb i) (x.2 i)) :=
    ⟨AddMonoidHom.mk' (fun x => x.1 ∘ₗ qm l (φ ∘ₗ π) - ∑ i, NormOfAddHom Γ (rk hM (ψb i) (x.2 i)))
      fun a b => LinearMap.ext fun x => by
        simp [Nr_apply, rk, Finset.sum_add_distrib]; abel, fun _ => rfl⟩
  have c1 := card_eq_card_ker_mul_card_range Θ
  rw [Nat.card_prod, Nat.card_pi] at c1
  choose mm hmm1 hmm2 using fun x : Sel => x.2
  choose t ht using fun x : Sel => descQL hM (x.1 ∘ₗ φ₀)
  let J : Sel → Θ.ker := fun x => ⟨(t x, fun i => ⟨mm x i, hmm1 x i⟩), LinearMap.ext fun q => by
    obtain ⟨q, rfl⟩ := mkModMultiples_surjective q
    rw [hΘ, LinearMap.sub_apply, LinearMap.comp_apply, quotientMapModMultiples_mk, ht, LinearMap.comp_apply,
      LinearMap.comp_apply, ← h.sq, hmm2, LinearMap.zero_apply, sub_eq_zero, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun γ _ => ?_
    rw [← (mq Γ l _).map_smul, smul_comm]
    change _ = o γ • (ψb i _).val • mm x i
    rw [hψb, π.map_smul, c.map_smul]⟩
  have Ji : Function.Injective J := fun x y e => Subtype.ext (LinearMap.ext fun b => by
    obtain ⟨u, f, rfl⟩ := h.onto b
    have e1 : t x = t y := congrArg (fun z => z.1.1) e
    have e2 : mm x = mm y := funext fun i => congrArg (fun z => (z.1.2 i : M)) e
    have e3 : x.1 (φ₀ f) = y.1 (φ₀ f) := (ht x f).symm.trans (e1 ▸ ht y f)
    rw [map_sub, map_sub, hmm2, hmm2, e2, e3])
  have c2 : Sel.ncard ≤ Nat.card Θ.ker := Nat.card_le_card_of_injective J Ji
  refine ⟨Set.finite_coe_iff.1 (Finite.of_injective J Ji), ?_⟩
  let β := (B0.comp Θ.range.subtype).flip
  have c3 := perp (U := Θ.range) (fun u => Subtype.ext (by ext; simp [hM])) β
  have hβ : ∀ z : β.ker, ∀ x, B0 (Θ x) z = 0 := fun z x => DFunLike.congr_fun z.2 ⟨_, x, rfl⟩
  have z0 : ∀ i, NormOfAddHom Γ (rk hM (ψb i) 0) = 0 := fun i => LinearMap.ext fun x => by
    simp [Nr_apply, rk]
  have b1 : ∀ z : β.ker, ∀ x, qm l (φ ∘ₗ π) (z.1 x) = 0 := fun z => LinearMap.congr_fun
    (hBF.tracePairing_nondegenerate_right hT' hM Q_kill (qm l (φ ∘ₗ π) ∘ₗ z.1) fun η => by
      rw [← hB0.adj hBF, ← hβ z (η, 0), hΘ]; simp [z0])
  have b2 : ∀ z : β.ker, ∀ i, ∀ x ∈ L i, ψb i (z.1 x) = 0 := fun z i x hx => by
    have := hβ z (0, Pi.single i ⟨x, hx⟩)
    rw [hΘ, Finset.sum_eq_single i (fun j _ hj => by simp [hj, z0]) (by simp)] at this
    simpa [hB0.one hT' hM] using this
  let ρ := (QuotientAddGroup.mk' (post M (q1 l π)).range).comp β.ker.subtype
  have c4 := card_eq_card_ker_mul_card_range ρ
  have c5 : Nat.card ρ.ker ≤ Nat.card (post M (q1 l π)).range := Nat.card_le_card_of_injective
    (fun z => ⟨z.1.1, (QuotientAddGroup.eq_zero_iff _).1 z.2⟩)
    fun a b e => Subtype.ext (Subtype.ext (Subtype.mk.inj e))
  have c6 := card_eq_card_ker_mul_card_range (post M (q1 l π))
  choose zz hzz using fun x : ρ.range => x.2
  choose Φ hΦ using fun x : ρ.range => rel_ex hT h hM hε hκe hdiv (b1 (zz x))
  choose μ hμ using fun x : (cob M Ω p).range => x.2
  let K : ρ.range × (cob M Ω p).range → H → M →+ Ω := fun x => Φ x.1 + x.2
  have hK : ∀ x, Rel d ι φ₀ c φ π p κ ε (zz x.1).1 (K x) := fun x => by
    have := (hΦ x.1).cob (μ x.2)
    rwa [hμ] at this
  have Ki : Function.Injective K := fun x y e => by
    have r := (hK x).sub (hK y)
    rw [e, sub_self] at r
    have e1 : x.1 = y.1 := Subtype.ext (by
      rw [← hzz, ← hzz, ← sub_eq_zero, ← map_sub]
      exact (QuotientAddGroup.eq_zero_iff _).2 (r.zero hT h hM hε hp hκ hκe hfix))
    refine Prod.ext e1 (Subtype.ext ?_)
    simpa [K, e1] using e
  have := Fintype.ofFinite (ρ.range × (cob M Ω p).range)
  refine ⟨Finset.univ.image K, fun Ψ hΨ => ?_, ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hΨ
    obtain ⟨k1, k2, k3⟩ := (hK x).mem hl hM hε
    refine ⟨k1, k2, fun y => ?_⟩
    obtain ⟨α, a, q, w, e1, e2, e3, e4⟩ := k3 y
    exact ⟨α, a, c (π q), w, e1, e2, e3, fun i hi => by rw [← hψb, e4, b2 _ i y hi]⟩
  · rw [Finset.card_image_of_injective _ Ki, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_prod]
    rw [← card_flip hM P1_kill h.hig, kq] at c6
    rw [← card_flip hM Q_kill (higmanCondition_quotient_multiples (l := l) (higmanCondition_fin_pi_intGroupRing (Γ := Γ) n)), c4] at c3
    exact arith c1 c2 c3 c5 c6 hc cB Nat.card_pos Nat.card_pos
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Pointwise
open TB9 TC9 Module
namespace GaloisLiftingCohomology
namespace GaloisCohomology
def Conj (c : G) : Prop := ∃ φ : Qb →+* ℂ, ∀ x, φ (c x) = (starRingEnd ℂ) (φ x)
def Out (F : Fld) (T : Finset (Ideal AlgebraicIntegers₂)) (P : Ideal AlgebraicIntegers₂) : Prop := ∀ P' ∈ T, ¬ Same F P' P
def Reps (F : Fld) (T : Finset (Ideal AlgebraicIntegers₂)) : Prop :=
  (∀ P ∈ T, P.IsMaximal) ∧ ∀ P ∈ T, ∀ P' ∈ T, Same F P P' → P = P'
section
variable {k M : Type} [Field k] [AddCommGroup M] [Module k M]
def Z1 (F : Fld) (a : G → M ≃ₗ[k] M) : Set (Gal F → M) :=
  {c | (∀ g h : Gal F, c (g * h) = c g + a g (c h)) ∧
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal F, (g : G) ∈ Gal N → c g = 0}
def SelmerCocyclePairs₂ (F : Fld) (a : G → M ≃ₗ[k] M) (T Q : Finset (Ideal AlgebraicIntegers₂)) (e : Ideal AlgebraicIntegers₂ → M) :
    Set ((Gal F → M) × (T → M)) :=
  {x | x.1 ∈ Z1 F a ∧ (∀ (P : T) (g : Gal F), (g : G) ∈ Dec P.1 → x.1 g = a g (x.2 P) - x.2 P) ∧
    (∀ P : Ideal AlgebraicIntegers₂, P.IsMaximal → Out F T P → Out F Q P → ∀ g : Gal F, (g : G) ∈ Ine P → x.1 g = 0) ∧
    ∀ P ∈ Q, ∀ g : Gal F, (g : G) ∈ Ine P → ∃ t : k, x.1 g = t • e P}
def DualSelmerCocycles (F : Fld) (a : G → M ≃ₗ[k] M) (T Q : Finset (Ideal AlgebraicIntegers₂)) (u : Ideal AlgebraicIntegers₂ → M →ₗ[k] k) :
    Set (Gal F → M) :=
  {c | c ∈ Z1 F a ∧
    (∀ P : Ideal AlgebraicIntegers₂, P.IsMaximal → Out F T P → ∀ g : Gal F, (g : G) ∈ Ine P → c g = 0) ∧
    ∀ P ∈ Q, ∀ g : Gal F, IsFrob F P g → u P (c g) = 0}
noncomputable def rk (a : G → M ≃ₗ[k] M) (c : G) : ℕ :=
  finrank k (LinearMap.range ((LinearMap.id : M →ₗ[k] M) + (a c : M →ₗ[k] M)))
end
structure Setup (l : ℕ) (F : Fld) (k M M' : Type) [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup M'] [Module k M'] (a : G → M ≃ₗ[k] M) (a' : G → M' ≃ₗ[k] M')
    (B : M →ₗ[k] M' →ₗ[k] k) (T : Finset (Ideal AlgebraicIntegers₂)) : Prop where
  prime : l.Prime
  tr : IsTotallyRealNumberField₃ F
  fin : Finite k
  char : (l : k) = 0
  fd : Module.Finite k M
  fd' : Module.Finite k M'
  hom : IsHom (Gal F) a
  hom' : IsHom (Gal F) a'
  sm : InducedEmbeddings.IsFiniteLevelOn (Gal F) a
  left : ∀ m, (∀ m', B m m' = 0) → m = 0
  right : ∀ m', (∀ m, B m m' = 0) → m' = 0
  tw : ∀ g ∈ Gal F, ∀ n : ℕ, (∀ ζ : Qb, ζ ^ l = 1 → g ζ = ζ ^ n) →
    ∀ m m', B (a g m) (a' g m') = (n : k) * B m m'
  reps : Reps F T
  ne : T.Nonempty
  ell : ∀ P : Ideal AlgebraicIntegers₂, P.IsMaximal → Out F T P → (l : AlgebraicIntegers₂) ∉ P
  unr : ∀ P : Ideal AlgebraicIntegers₂, P.IsMaximal → Out F T P → ∀ g ∈ Ine P ⊓ Gal F, a g = 1
def GreenbergWilesFormula : Prop := ∀ (l : ℕ) (F : Fld) (k M M' : Type) [Field k] [AddCommGroup M] [Module k M]
  [AddCommGroup M'] [Module k M'] (a : G → M ≃ₗ[k] M) (a' : G → M' ≃ₗ[k] M')
  (B : M →ₗ[k] M' →ₗ[k] k) (T Q : Finset (Ideal AlgebraicIntegers₂)) (e : Ideal AlgebraicIntegers₂ → M) (ρ t : ℕ),
  Setup l F k M M' a a' B T → Reps F Q → (∀ P ∈ Q, Out F T P) →
  (∀ P ∈ Q, loc F P ≤ Gal (cyc (l ^ 2))) → (∀ P ∈ Q, ∀ g ∈ loc F P, a g (e P) = e P) →
  (∀ P ∈ Q, ∀ g ∈ loc F P, ∃ n : ℕ, ¬ l ∣ n ∧ a g ^ n = 1) →
  (∀ c ∈ Gal F, Conj c → ρ ≤ rk a c) →
  (t = 0 ∨ t = 1 ∧ ∃ τ : M →ₗ[k] k, (∀ g ∈ Gal F, ∀ m, τ (a g m) = τ m) ∧
    ∃ c ∈ Gal F, Conj c ∧ ∃ m, m + a c m = 0 ∧ τ m ≠ 0) →
  Module.Finite k (Submodule.span k (SelmerCocyclePairs₂ F a T Q e)) ∧
  Module.Finite k (Submodule.span k (DualSelmerCocycles F a' T Q fun P => B (e P))) ∧
  finrank k (Submodule.span k (SelmerCocyclePairs₂ F a T Q e)) + finrank ℚ F * ρ + t ≤
    finrank k (Submodule.span k (DualSelmerCocycles F a' T Q fun P => B (e P))) + Q.card
end GaloisCohomology
end GaloisLiftingCohomology
end
section
open scoped Classical
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
variable {Γ H : Type} [Group Γ] [Group H]
section
variable {J I : Type} [AddCommGroup J] [Module (IntGroupRing Γ) J] (p : H →* Γ) (D : I → Subgroup H) (ρ : I → H → J)
def SpR : Submodule (IntGroupRing Γ) (J × ((Σ i, D i) →₀ IntGroupRing Γ)) := Submodule.span _
  ({x | ∃ (i : I) (g h : D i), x = (0, Finsupp.single ⟨i, g * h⟩ 1 - Finsupp.single ⟨i, g⟩ 1 -
      Finsupp.single ⟨i, h⟩ (o (p g)))} ∪
    {x | ∃ (i : I) (n : D i), p n = 1 ∧ x = (ρ i n, -Finsupp.single ⟨i, n⟩ 1)})
abbrev Sp : Type := (J × ((Σ i, D i) →₀ IntGroupRing Γ)) ⧸ SpR p D ρ
def inJ : J →ₗ[IntGroupRing Γ] Sp p D ρ := (SpR p D ρ).mkQ ∘ₗ LinearMap.inl _ _ _
def dd (i : I) (g : D i) : Sp p D ρ := (SpR p D ρ).mkQ (0, Finsupp.single ⟨i, g⟩ 1)
def SpU (U : Submodule (IntGroupRing Γ) J) : Submodule (IntGroupRing Γ) (Sp p D ρ) := (U.prod ⊤).map (SpR p D ρ).mkQ
end
section
variable {X R : Type} [AddCommGroup X] [Module (IntGroupRing Γ) X] (p : H →* Γ) (r : H → X) (c : R → H) (T : Type)
abbrev SpG : Type := Sp p (fun _ : Unit => ⊤) fun _ => r
def dG (g : H) : SpG p r := dd p (fun _ : Unit => ⊤) (fun _ => r) () ⟨g, trivial⟩
def SplittingRelationSubmodule : Submodule (IntGroupRing Γ) (SpG p r × (T ⊕ R → IntGroupRing Γ)) := Submodule.span _
  {x | ∃ j, x = (dG p r (c j), -Pi.single (Sum.inr j) (o (p (c j)) - 1))}
abbrev BB : Type := (SpG p r × (T ⊕ R → IntGroupRing Γ)) ⧸ SplittingRelationSubmodule p r c T
def bX : X →ₗ[IntGroupRing Γ] BB p r c T := (SplittingRelationSubmodule p r c T).mkQ ∘ₗ LinearMap.inl _ _ _ ∘ₗ inJ p _ _
def bd (g : H) : BB p r c T := (SplittingRelationSubmodule p r c T).mkQ (dG p r g, 0)
def bb (s : T ⊕ R) : BB p r c T := (SplittingRelationSubmodule p r c T).mkQ (0, Pi.single s 1)
end
def Eqv {J : Type} [AddCommGroup J] [Module (IntGroupRing Γ) J] (p : H →* Γ) (D : Subgroup H) (r : H → J) : Prop :=
  (∀ n ∈ D, ∀ n' ∈ D, p n = 1 → p n' = 1 → r (n * n') = r n + r n') ∧
  ∀ g ∈ D, ∀ n ∈ D, p n = 1 → r (g * n * g⁻¹) = o (p g) • r n
def IsTransferImage [Fintype Γ] {J : Type} [AddCommGroup J] (p : H →* Γ) (r : H → J) (S : Subgroup H) (g : H)
    (x : J) : Prop := ∃ t : Γ → H, (∀ γ ∈ S.map p, t γ ∈ S ∧ p (t γ) = γ) ∧
  x = ∑ γ ∈ Finset.univ.filter (· ∈ S.map p), r (t γ * g * (t (γ * p g))⁻¹)
def CommutatorSet₂ (S : Subgroup H) : Set H := {x | ∃ a ∈ S, ∃ b ∈ S, x = a * b * a⁻¹ * b⁻¹}
abbrev PermutationModule (S : Subgroup Γ) : Type := IntGroupRing Γ ⧸ Submodule.span (IntGroupRing Γ) {x : IntGroupRing Γ | ∃ γ ∈ S, x = o γ - 1}
structure Form (l : ℕ) [Fintype Γ] (p : H →* Γ) {X J Kx Y T R : Type} [AddCommGroup X] [Module (IntGroupRing Γ) X]
    [AddCommGroup J] [Module (IntGroupRing Γ) J] [AddCommGroup Kx] [Module (IntGroupRing Γ) Kx] [MulAction Γ Y] [Fintype T]
    [Fintype R] (r : H → X) (Φ : J →ₗ[IntGroupRing Γ] X) (κ : Kx →ₗ[IntGroupRing Γ] J) (pr : Y → J →+ J)
    (U : Submodule (IntGroupRing Γ) J) (D : T → Subgroup H) (y : T → Y) (ρ : T → H → J) (c : R → H) : Prop where
  prime : l.Prime
  surj : Function.Surjective p
  eqv : Eqv p ⊤ r
  r_surj : ∀ x, ∃ n, p n = 1 ∧ r n = x
  Φ_surj : Function.Surjective Φ
  projectionSmul : ∀ (g : Γ) w a, o g • pr w a = pr (g • w) (o g • a)
  projectionIdempotent : ∀ w a, pr w (pr w a) = pr w a
  projectionOrthogonal : ∀ w w' a, w ≠ w' → pr w (pr w' a) = 0
  sep : ∀ a, (∀ w, pr w a = 0) → a = 0
  projection_on_subgroup : ∀ w, ∀ a ∈ U, pr w a ∈ U
  glue : ∀ f : Y → J, (∀ w, pr w (f w) = f w ∧ f w ∈ U) → ∃ a ∈ U, ∀ w, pr w a = f w
  full : ∀ i (γ : Γ) a, pr (γ • y i) a ∈ U
  y_inj : ∀ i i' (γ : Γ), γ • y i = y i' → i = i'
  stab : ∀ i, MulAction.stabilizer Γ (y i) = (D i).map p
  ρ_eqv : ∀ i, Eqv p (D i) (ρ i)
  ρ_range : ∀ i a, pr (y i) a = a ↔ ∃ n ∈ D i, p n = 1 ∧ ρ i n = a
  ρ_Φ : ∀ i, ∀ n ∈ D i, p n = 1 → Φ (ρ i n) = r n
  unr : ∀ w, (∀ i (γ : Γ), γ • y i ≠ w) → ∀ S ≤ MulAction.stabilizer Γ w,
    (∀ a ∈ U, pr w a = a → (∀ g ∈ S, o g • a = a) → ∃ b ∈ U, pr w b = b ∧ a = SubgroupNormElement S • b) ∧
    ∀ a ∈ U, pr w a = a → SubgroupNormElement S • a = 0 →
      a ∈ AddSubgroup.closure {x | ∃ g ∈ S, ∃ b ∈ U, pr w b = b ∧ x = o g • b - b}
  locS : ∀ i, ∀ S ≤ D i, D i ⊓ p.ker ≤ S → ∀ a, pr (y i) a = a → (∀ s ∈ S, o (p s) • a = a) →
    ∃ g ∈ S, IsTransferImage p (ρ i) S g a
  locI : ∀ i, ∀ S ≤ D i, D i ⊓ p.ker ≤ S → ∀ g ∈ S, IsTransferImage p (ρ i) S g 0 →
    g ∈ Subgroup.closure (CommutatorSet₂ S ∪ {n | n ∈ D i ∧ p n = 1 ∧ ρ i n = 0})
  globalRecSurjective : ∀ S : Subgroup H, p.ker ≤ S → IsPGroup l (S.map p) → ∀ x : X, (∀ s ∈ S, o (p s) • x = x) →
    ∃ g ∈ S, IsTransferImage p r S g x
  globalRecInjective : ∀ S : Subgroup H, p.ker ≤ S → IsPGroup l (S.map p) → ∀ g ∈ S, IsTransferImage p r S g 0 →
    g ∈ Subgroup.closure (CommutatorSet₂ S ∪ {n | p n = 1 ∧ r n = 0} ∪ {x | x ∈ S ∧ ∃ j h, x = h * c j * h⁻¹})
  c_sq : ∀ j, c j * c j = 1
  c_ne : ∀ j, p (c j) ≠ 1
  ind : ∀ j₀ h₀, ∃ χ : (Subgroup.zpowers (p (h₀ * c j₀ * h₀⁻¹))).comap p →* ℤˣ,
    (∀ n, p n.1 = 1 → r n.1 = 0 → χ n = 1) ∧ ∀ x j h, x.1 = h * c j * h⁻¹ →
      (χ x = 1 ↔ ¬ (j = j₀ ∧ (p h = p h₀ ∨ p h = p (h₀ * c j₀))))
  tfU : ∀ a, l • a ∈ U → a ∈ U
  fin : Finite (X ⧸ U.map Φ)
  inj : Function.Injective κ
  ker : ∀ a, Φ (κ a) = 0
  div : ∀ b, Φ b = 0 → ∃ a b', Φ b' = 0 ∧ b = κ a + l • b'
  tf : ∀ b a, Φ b = 0 → l • b = κ a → b ∈ LinearMap.range κ
  divE : ∀ b ∈ U, Φ b = 0 → ∃ a, ∃ b' ∈ U, Φ b' = 0 ∧ b = κ a + l • b'
  fgE : Module.Finite (IntGroupRing Γ) (U.comap κ)
  euler : ∀ h, Add (Γ := Γ) h → h (ModuleCat.of _ (U.comap κ)) + h (ModuleCat.of _ (PermutationModule (⊤ : Subgroup Γ))) =
    ∑ i, h (ModuleCat.of _ (PermutationModule ((D i).map p))) + ∑ j, h (ModuleCat.of _ (PermutationModule (Subgroup.zpowers (p (c j)))))
namespace T
def Build : Prop := ∀ (l : ℕ) (Γ H : Type) [Group Γ] [Group H] [Fintype Γ] (p : H →* Γ)
  (X J Kx Y T R : Type) [AddCommGroup X] [Module (IntGroupRing Γ) X] [AddCommGroup J] [Module (IntGroupRing Γ) J]
  [AddCommGroup Kx] [Module (IntGroupRing Γ) Kx] [MulAction Γ Y] [Fintype T] [Fintype R] (r : H → X)
  (Φ : J →ₗ[IntGroupRing Γ] X) (κ : Kx →ₗ[IntGroupRing Γ] J) (pr : Y → J →+ J) (U : Submodule (IntGroupRing Γ) J)
  (D : T → Subgroup H) (y : T → Y) (ρ : T → H → J) (c : R → H), Form l p r Φ κ pr U D y ρ c →
  ∀ d : Sp p D ρ →ₗ[IntGroupRing Γ] BB p r c T, (∀ a, d (inJ p D ρ a) = bX p r c T (Φ a)) →
    (∀ i g, d (dd p D ρ i g) = bd p r c T g - (o (p g) - 1) • bb p r c T (Sum.inl i)) →
    Tate l Γ (SpU p D ρ U) d (inJ p D ρ ∘ₗ κ)
def TransferComparison : Prop := ∀ (Γ H : Type) [Group Γ] [Group H] [Fintype Γ] (p : H →* Γ) (J A : Type)
  [AddCommGroup J] [CommGroup A] (r : H → J) (S : Subgroup H) (χ : Multiplicative J →* A)
  (χ' : p.ker.subgroupOf S →* A) [(p.ker.subgroupOf S).FiniteIndex],
  (∀ n, χ' n = χ (Multiplicative.ofAdd (r n.1.1))) → ∀ (g : S) x, IsTransferImage p r S g x →
  χ (Multiplicative.ofAdd x) = MonoidHom.transfer χ' g
def Closed : Prop := ∀ (S : Type) [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [CompactSpace S]
  [T2Space S] (N : Subgroup S) [N.Normal], IsOpen (N : Set S) →
  (commutator S).topologicalClosure ≤ commutator S ⊔ ⁅N, N⁆.topologicalClosure
end T
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField TensorProduct RestrictedProduct WithZeroTopology Topology
open IsDedekindDomain NumberField TC9 Filter
set_option linter.unusedSectionVars false
namespace AdeleTopology
section
variable {E : Type} [Field E] [NumberField E]
local instance adT2 : T2Space (FiniteAdelesOf E) := inferInstanceAs (T2Space
  (Πʳ v : Pl E, [v.adicCompletion E, v.adicCompletionIntegers E]))
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.AdeleTopology.adT2
end
end AdeleTopology
end
section
open scoped Classical Matrix
open Finset TB9 TC9 MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilGroupLocal
namespace E
variable {x y : Pt}
theorem memW (h : x.FieldWithPlaceLe y) {g} : g ∈ y.W ↔ g ∈ x.W ∧ g ∈ y.D := by
  rw [(weil.sub x y h).1]
  exact ⟨fun a => ⟨a.1, h.2 ▸ ((weil.le x).2 a.1).1, a.2⟩, fun a => ⟨a.1, a.2.2⟩⟩
end E
end WeilGroupLocal
end
end
section
open scoped Classical Matrix
open Finset hiding sup
open TB9 TC9 MeasureTheory TotallyRealFieldSetting.Loc
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilGroupLocal
namespace E
variable {x y : Pt} {s : G}
theorem prod_neg_mul_roots_eq_of_powerSums {f : ℕ} (hf : 0 < f) (α : ℂ) (m : Multiset ℂ)
    (h : ∀ k : ℕ, (m.map (· ^ k)).sum = if f ∣ k then f * α ^ (k / f) else 0) (z : ℂ) :
    (m.map fun β => -(β * z)).prod = -(α * z ^ f) := by
  obtain ⟨β, rfl⟩ := IsAlgClosed.exists_pow_nat_eq α hf
  have hω := Complex.isPrimitiveRoot_exp f hf.ne'
  generalize Complex.exp _ = ω at hω
  have li := (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp _ (powersHom ℂ).injective
  have : m = (Finset.range f).val.map fun i => ω ^ i * β := multiset_map_sum_injective_of_linearIndependent li (funext fun k => by
    refine (multiset_map_sum_apply₂ ..).trans (((h k.toAdd).trans ?_).trans (multiset_map_sum_apply₂ ..).symm)
    generalize hk : k.toAdd = j
    rw [Multiset.map_map]
    show _ = ∑ i ∈ Finset.range f, (ω ^ i * β) ^ k.toAdd
    simp only [hk, mul_pow, ← Finset.sum_mul, pow_right_comm ω _ j]
    split_ifs with e
    · rw [(hω.pow_eq_one_iff_dvd j).2 e, ← pow_mul, Nat.mul_div_cancel' e]; simp
    · have := mul_geom_sum (ω ^ j) f
      rw [pow_right_comm, hω.pow_eq_one, one_pow, sub_self, mul_eq_zero, sub_eq_zero] at this
      rw [this.resolve_left (mt (hω.pow_eq_one_iff_dvd j).1 e), zero_mul])
  have e := congrArg (Polynomial.eval 0) (X_pow_sub_C_eq_prod hω hf (rfl : β ^ f = _))
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod] at e
  rw [this, Multiset.map_map]
  show ∏ i ∈ Finset.range f, -(ω ^ i * β * z) = _
  rw [Finset.prod_congr rfl fun i _ => show -(ω ^ i * β * z) = z * (0 - ω ^ i * β) by ring,
    Finset.prod_mul_distrib, ← e]
  simp [hf.ne', mul_comm]
end E
end WeilGroupLocal
end
end
section
open scoped Classical
open WeilGroupLocal Finset MulAction Subgroup
noncomputable section
namespace IdelicClassFields
namespace D
def Eig (F : ℕ → ℂ) (p : ℂ) : Prop := ∃ M : Multiset ℂ, (∀ n, F n = (M.map (· ^ n)).sum) ∧ M.prod = p
lemma ps_inj {M M' : Multiset ℂ} (h : ∀ k : ℕ, (M.map (· ^ k)).sum = (M'.map (· ^ k)).sum) : M = M' :=
  multiset_map_sum_injective_of_linearIndependent ((linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp _ (powersHom ℂ).injective)
    (funext fun k => (multiset_map_sum_apply₂ ..).trans ((h k.toAdd).trans (multiset_map_sum_apply₂ ..).symm))
lemma Eig.uniq {F p p'} (h : Eig F p) (h' : Eig F p') : p = p' := by
  obtain ⟨M, a, rfl⟩ := h
  obtain ⟨M', a', rfl⟩ := h'
  rw [ps_inj fun k => (a k).symm.trans (a' k)]
lemma Eig.congr {F F' p} (h : Eig F p) (e : ∀ n, F' n = F n) : Eig F' p := (funext e : F' = F) ▸ h
lemma eig_cyc {f : ℕ} (hf : 0 < f) (α : ℂ) :
    Eig (fun k => if f ∣ k then f * α ^ (k / f) else 0) ((-1) ^ (f + 1) * α) := by
  have : ∃ m : Multiset ℂ, m.card = f ∧
      ∀ k, (m.map (· ^ k)).sum = if f ∣ k then f * α ^ (k / f) else 0 := by
    obtain ⟨β, rfl⟩ := IsAlgClosed.exists_pow_nat_eq α hf
    have hω := Complex.isPrimitiveRoot_exp f hf.ne'
    generalize Complex.exp _ = ω at hω
    refine ⟨(range f).val.map fun i => ω ^ i * β, by simp, fun j => Eq.symm ?_⟩
    rw [Multiset.map_map]
    show _ = ∑ i ∈ range f, (ω ^ i * β) ^ j
    simp only [mul_pow, ← sum_mul, pow_right_comm ω _ j]
    split_ifs with e
    · rw [(hω.pow_eq_one_iff_dvd j).2 e, ← pow_mul, Nat.mul_div_cancel' e]; simp
    · have := mul_geom_sum (ω ^ j) f
      rw [pow_right_comm, hω.pow_eq_one, one_pow, sub_self, mul_eq_zero, sub_eq_zero] at this
      rw [this.resolve_left (mt (hω.pow_eq_one_iff_dvd j).1 e), zero_mul]
  obtain ⟨m, c, h⟩ := this
  refine ⟨m, fun k => (h k).symm, ?_⟩
  have := E.prod_neg_mul_roots_eq_of_powerSums hf α m h 1
  simp only [mul_one, one_pow] at this
  rw [Multiset.prod_map_neg, c] at this
  have e : ((-1 : ℂ) ^ f) * (-1) ^ f = 1 := by rw [← mul_pow]; simp
  calc m.prod = (-1) ^ f * ((-1) ^ f * m.prod) := by rw [← mul_assoc, e, one_mul]
    _ = _ := by rw [this]; ring
lemma Eig.add {F F' p p'} (h : Eig F p) (h' : Eig F' p') : Eig (F + F') (p * p') := by
  obtain ⟨M, a, rfl⟩ := h
  obtain ⟨M', a', rfl⟩ := h'
  exact ⟨M + M', fun n => by simp [a, a'], by simp⟩
lemma eig_zero : Eig 0 1 := ⟨0, fun n => by simp, by simp⟩
lemma eig_sum {J : Type} (s : Finset J) {F : J → ℕ → ℂ} {p : J → ℂ} (h : ∀ j ∈ s, Eig (F j) (p j)) :
    Eig (fun n => ∑ j ∈ s, F j n) (∏ j ∈ s, p j) := by
  induction s using Finset.induction_on with
  | empty => exact eig_zero
  | insert a s ha ih =>
    simp only [sum_insert ha, prod_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))
lemma Eig.tw {F p} (h : Eig F p) {d : ℕ} (hd : F 0 = d) (c : ℂ) : Eig (fun n => F n * c ^ n) (p * c ^ d) := by
  obtain ⟨M, a, rfl⟩ := h
  have : M.card = d := by simpa [hd, eq_comm] using a 0
  refine ⟨M.map (· * c), fun n => ?_, by simp [Multiset.prod_map_mul, this]⟩
  simp [a, mul_pow, Multiset.sum_map_mul_right]
theorem exists_eigen_indChar_transfer {Γ : Type} [Group Γ] (H : Subgroup Γ) [H.FiniteIndex] (g : Γ) : ∃ c : ℂ, c ≠ 0 ∧
    ∀ χ : H →* ℂˣ, Eig (fun n => TotallyRealFieldSetting.indChar H χ (g ^ n)) (MonoidHom.transfer χ g * c) := by
  let := H.fintypeQuotientOfFiniteIndex
  let l := fun q : orbitRel.Quotient (zpowers g) (Γ ⧸ H) => Function.minimalPeriod (g • ·) q.out
  have l0 : ∀ q, 0 < l q := fun q => (minimalPeriod_pos g q.out).pos
  refine ⟨∏ q, (-1) ^ (l q + 1), prod_ne_zero_iff.2 fun _ _ => by simp, fun χ => ?_⟩
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot, Units.coe_prod, ← prod_mul_distrib]
  simp only [mul_comm _ ((-1 : ℂ) ^ _)]
  refine (eig_sum _ fun q _ => eig_cyc (l0 q) _).congr fun n => ?_
  let F := fun x : Γ => if h : x ∈ H then (χ ⟨x, h⟩ : ℂ) else 0
  have hF : ∀ (u : H) x, F ((u : Γ)⁻¹ * x * u) = F x := fun u x => by
    by_cases hx : x ∈ H
    · have h2 : (u : Γ)⁻¹ * x * u ∈ H := mul_mem (mul_mem (inv_mem u.2) hx) u.2
      simp only [F, dif_pos hx, dif_pos h2]
      rw [show (⟨_, h2⟩ : H) = u⁻¹ * ⟨x, hx⟩ * u from rfl, map_mul, map_mul, mul_right_comm]; simp
    · rw [show F x = 0 from dif_neg hx]
      exact dif_neg fun h => hx (by simpa [mul_assoc] using mul_mem (mul_mem u.2 h) (inv_mem u.2))
  show ∑ᶠ x : Γ ⧸ H, F (x.out⁻¹ * g ^ n * x.out) = _
  rw [finsum_eq_sum_of_fintype, ← (quotientEquivSigmaZMod H g).symm.sum_comp, Fintype.sum_sigma]
  refine sum_congr rfl fun q _ => ?_
  have : ∀ k : ZMod (l q), F (((quotientEquivSigmaZMod H g).symm ⟨q, k⟩).out⁻¹ * g ^ n *
      ((quotientEquivSigmaZMod H g).symm ⟨q, k⟩).out) = F (q.out.out⁻¹ * g ^ n * q.out.out) := fun k => by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul H (g ^ (k.cast : ℤ) * q.out.out)
    rw [quotientEquivSigmaZMod_symm_apply, ← Quotient.coe_smul_out, smul_eq_mul, hu,
      ← hF u (q.out.out⁻¹ * g ^ n * q.out.out)]
    congr 1; group
  simp only [this, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  split_ifs with e
  · obtain ⟨j, rfl⟩ := e
    have h1 := QuotientGroup.out_conj_pow_minimalPeriod_mem H g q.out
    have h2 : q.out.out⁻¹ * g ^ (l q * j) * q.out.out = (q.out.out⁻¹ * g ^ l q * q.out.out) ^ j := by
      rw [pow_mul]; simpa using (conj_pow (a := q.out.out⁻¹) (b := g ^ l q) (i := j)).symm
    rw [h2, Nat.mul_div_cancel_left _ (l0 q), ← Units.val_pow_eq_pow_val, ← map_pow]
    exact congrArg _ (dif_pos (pow_mem h1 j))
  · rw [show F _ = 0 from dif_neg fun h => e ?_, mul_zero]
    rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul, Quotient.mk_smul_out,
      eq_comm, pow_smul_eq_iff_minimalPeriod_dvd] at h
    exact h
end D
end IdelicClassFields
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField Finset
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace IdelicClassFields
namespace D
variable {k L : Fld} [NumberField k] [NumberField L]
def th {H : Subgroup G} (χ : H →* ℂˣ) : G → ℂ := extendByZero₄ fun g => (χ g : ℂ)
def HasFiniteLevel₃ {H : Subgroup G} (χ : H →* ℂˣ) : Prop :=
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : H, (g : G) ∈ Gal N → χ g = 1
lemma th_mem {H : Subgroup G} (χ : H →* ℂˣ) {g} (h : g ∈ H) : th χ g = χ ⟨g, h⟩ := extendByZero_of_mem₅ _ h
lemma th_not {H : Subgroup G} (χ : H →* ℂˣ) {g} (h : g ∉ H) : th χ g = 0 := extendByZero_of_not_mem₂ _ h
lemma th_conj {H : Subgroup G} (χ : H →* ℂˣ) {u} (hu : u ∈ H) (g) : th χ (u⁻¹ * g * u) = th χ g := by
  by_cases hg : g ∈ H
  · rw [th_mem χ hg, th_mem χ (mul_mem (mul_mem (inv_mem hu) hg) hu),
      show (⟨u⁻¹ * g * u, _⟩ : H) = (⟨u, hu⟩ : H)⁻¹ * ⟨g, hg⟩ * ⟨u, hu⟩ from rfl, map_mul, map_mul,
      mul_right_comm]; simp
  · rw [th_not χ hg, th_not χ fun h => hg (by simpa [mul_assoc] using mul_mem (mul_mem hu h) (inv_mem hu))]
lemma ind_th {S U : Subgroup G} (χ : U →* ℂˣ) {T} [Fintype T] {r : T → G} (h : Reps S U r) {g} (hg : g ∈ S) :
    inducedCharacter₂ S U (th χ) g = ∑ t, th χ ((r t)⁻¹ * g * r t) := inducedCharacter_eq_sum₂ h _ (fun _ _ hu g => th_conj χ hu g) hg
lemma ind_one {S U : Subgroup G} (χ : U →* ℂˣ) [hf : (U.subgroupOf S).FiniteIndex] :
    inducedCharacter₂ S U (th χ) 1 = U.relIndex S := by
  obtain ⟨T, _, r, h⟩ := exists_reps S U hf
  simp [ind_th χ h (one_mem _), th_mem χ (one_mem _), ← h.card, show (⟨1, one_mem U⟩ : U) = 1 from rfl]
lemma ind_char {S U : Subgroup G} (χ : U →* ℂˣ) (χ' : U.subgroupOf S →* ℂˣ)
    (e : ∀ (g : U.subgroupOf S) (g' : U), ((g : S) : G) = g' → χ' g = χ g') (g : S) :
    inducedCharacter₂ S U (th χ) g = TotallyRealFieldSetting.indChar _ χ' g := by
  rw [inducedCharacter₂, extendByZero_coe₃]
  refine finsum_congr fun x => ?_
  split_ifs with h
  · exact (th_mem χ h).trans (congrArg _ (e _ ⟨_, h⟩ rfl).symm)
  · exact th_not χ h
lemma HasFiniteLevel₃.open {H : Subgroup G} {χ : H →* ℂˣ} (h : HasFiniteLevel₃ χ) : IsOpen (χ.ker : Set H) := by
  obtain ⟨N, _, h⟩ := h
  exact Subgroup.isOpen_mono (H₁ := (Gal N).subgroupOf H) h ((isOpen_Gal N).preimage continuous_subtype_val)
lemma HasFiniteLevel₃.cont {H : Subgroup G} {χ : H →* ℂˣ} (h : HasFiniteLevel₃ χ) : Continuous χ :=
  cont_of_ker χ (h.open.mem_nhds (one_mem _)) fun _ h => h
lemma HasFiniteLevel₃.res {H H' : Subgroup G} {χ : H →* ℂˣ} (h : HasFiniteLevel₃ χ) (l : H' ≤ H) : HasFiniteLevel₃ (χ.comp (Subgroup.inclusion l)) :=
  h.imp fun _ h => ⟨h.1, fun _ hg => h.2 _ hg⟩
lemma isOpenKernelHeckeCharacter_hecke (hc : ClassFieldTheoryStatements) {A : Type} [CommGroup A] {χ : Gal k →* A} (h2 : IsOpen (χ.ker : Set (Gal k))) :
    IsOpenKernelHeckeCharacter (hecke k χ) := by
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have h3 : Continuous χ := cont_of_ker χ (h2.mem_nhds (one_mem _)) fun _ h => h
  obtain ⟨a, b, -⟩ := (hecke' hc weil).spec k A χ h3
  exact ⟨(isOpen_discrete {1}).preimage a, b⟩
lemma HasFiniteLevel₃.hk (hc : ClassFieldTheoryStatements) {χ : Gal k →* ℂˣ} (h : HasFiniteLevel₃ χ) : IsOpenKernelHeckeCharacter (hecke k χ) := isOpenKernelHeckeCharacter_hecke hc h.open
lemma weilGroup_le_gal₃ (x : Pt) : x.W ≤ Gal x.k := fun _ h => ((weil.le x).2 h).2
def lc (x : Pt) (χ : Gal x.k →* ℂˣ) : x.Kˣ →* ℂˣ := (hecke x.k χ).comp (atI x.v)
lemma lc_rec (hc : ClassFieldTheoryStatements) (x : Pt) {χ : Gal x.k →* ℂˣ} (h : HasFiniteLevel₃ χ) (w : x.W) :
    lc x χ (localWeilReciprocity x w) = χ ⟨w, weilGroup_le_gal₃ x w.2⟩ := hecke_loc hc h.cont x.v x.P x.max x.ov w _ _ rfl (isLocalIdeleAt_localIdele _ _)
lemma lc_cont (hc : ClassFieldTheoryStatements) (x : Pt) {χ : Gal x.k →* ℂˣ} (h : HasFiniteLevel₃ χ) : Continuous (lc x χ) := by
  obtain ⟨N, _, hN⟩ := id h
  obtain ⟨η, ⟨s, hs, a⟩, b⟩ := fac_rec hc (χ.comp (Subgroup.inclusion (weilGroup_le_gal₃ x))) N fun g _ hg => hN _ hg
  refine cont_of_ker _ hs fun z hz => ?_
  obtain ⟨w, rfl⟩ := rec_surj hc x z
  rw [lc_rec hc x h]; exact (b w).symm.trans (a _ hz)
lemma lc_unr (hc : ClassFieldTheoryStatements) (x : Pt) {χ : Gal x.k →* ℂˣ} (h : HasFiniteLevel₃ χ) :
    UnrAt (hecke x.k χ) x.v ↔ ∀ g : Gal x.k, (g : G) ∈ InertiaSubgroupOver x.k x.P → χ g = 1 := by
  refine ⟨fun H g hg => (lc_rec hc x h ⟨g, inertiaSubgroupOver_le_localWeilGroup hg⟩).symm.trans (H _ ?_), fun H u hu => ?_⟩
  · rw [mem_localUnitGroup_iff_ord, ord_localReciprocity_eq_neg_deg hc, deg_eq_zero_of_mem_inertiaSubgroupOver hg, neg_zero]
  · obtain ⟨w, rfl⟩ := rec_surj hc x u
    exact (lc_rec hc x h w).trans (H _ ((deg_eq_zero w.2).1 (neg_eq_zero.1 ((ord_localReciprocity_eq_neg_deg hc x w).symm.trans hu))))
lemma unr_val {A : Type} [CommGroup A] {K : Type} [Field K] [NumberField K] {v : Pl K} {η : (AdicCompletionAt v)ˣ →* A}
    (h : ∀ u ∈ LocalUnitGroup v, η u = 1) {π} (hπ : od π = 1) (a) : η a = η π ^ od a := by
  have := h _ (split hπ a)
  rwa [map_mul, map_zpow, zpow_neg, mul_inv_eq_one] at this
lemma phi_W (x : Pt) : Phi x.k x.P ∈ x.W := (weil.phi x).1
lemma ord_reciprocity_frobenius_eq_one (hc : ClassFieldTheoryStatements) (x : Pt) : od (localWeilReciprocity x ⟨_, phi_W x⟩) = 1 := by
  rw [ord_localReciprocity_eq_neg_deg hc]; exact neg_eq_iff_eq_neg.2 (weil.phi x).2.1
lemma isB_th (x : Pt) {χ : Gal x.k →* ℂˣ} (h : HasFiniteLevel₃ χ) :
    IsBoundedSmoothWeilCharacter True x.k x.P 1 (th (χ.comp (Subgroup.inclusion (weilGroup_le_gal₃ x)))) := by
  obtain ⟨N, fd, h⟩ := h
  let ψ : x.W →* ℂ := (Units.coeHom ℂ).comp (χ.comp (Subgroup.inclusion (weilGroup_le_gal₃ x)))
  have h1 : ∀ g : x.W, (g : G) ∈ Gal N → twR ψ (1 : x.W →* Mat 1 ℂ) g = 1 := fun g hg => by
    simp [twistRep_apply₃, show ψ g = 1 from congrArg Units.val (h ⟨g, _⟩ hg)]
  have := gal_finiteIndex_of_finiteDimensional fd
  refine ⟨twR ψ 1, ⟨N, fd, fun g _ => h1 g⟩, fun _ => bdd_fin ((Gal N).subgroupOf _) h1, ?_⟩
  unfold ch th; congr 1; funext g; simp [twistRep_apply₃, ψ]
def irr (x : Pt) {χ : Gal x.k →* ℂˣ} (h : HasFiniteLevel₃ χ) : IrreducibleWeilCharacter x.k x.P := ⟨_, (isB_th x h).isIrr⟩
lemma irr_unr (hc : ClassFieldTheoryStatements) (x : Pt) {χ : Gal x.k →* ℂˣ} (h : HasFiniteLevel₃ χ) : IsUnramifiedWeilCharacter (irr x h) ↔ UnrAt (hecke x.k χ) x.v := by
  rw [lc_unr hc x h]
  exact ⟨fun H g hg => Units.ext ((th_mem _ (inertiaSubgroupOver_le_localWeilGroup hg)).symm.trans (H g hg)),
    fun H g hg => (th_mem _ (inertiaSubgroupOver_le_localWeilGroup hg)).trans (congrArg Units.val (H ⟨g, hg.2⟩ hg))⟩
lemma irr_phi (hc' : ClassFieldTheoryStatements) (x : Pt) {χ : Gal x.k →* ℂˣ} (h : HasFiniteLevel₃ χ) (u : UnrAt (hecke x.k χ) x.v) :
    (irr x h).1 (Phi x.k x.P) = hc (hecke x.k χ) x.v := by
  rw [hc, if_pos u]
  refine (th_mem _ (phi_W x)).trans (congrArg Units.val ((lc_rec hc' x h ⟨_, phi_W x⟩).symm.trans ?_))
  rw [unr_val (η := lc x χ) u (ex_pi x.v).choose_spec, ord_reciprocity_frobenius_eq_one hc', zpow_one]; rfl
variable (h : k ≤ L)
lemma under_eq_asIdeal_of_mem_placesOver {v w} (hw : w ∈ placesOver₂ h v) : (ptV L w).P.under (𝓞 k) = v.asIdeal := by
  rw [← (mem_plOver h v).1 hw, ← show (ptV L w).P.under (𝓞 L) = w.asIdeal from (ptV L w).ov]; rfl
lemma liesOver_localPoint_of_mem_placesOver {v w} (hw : w ∈ placesOver₂ h v) : WeilGroupLocal.Ov (ptV k v) (ptV L w) (mv (ptV k v) (ptV L w)) :=
  have := weil.mv (ptV k v) (ptV L w) h (under_eq_asIdeal_of_mem_placesOver h hw); ⟨h, this.1, this.2⟩
lemma ex_V (L : Fld) [NumberField L] {Q : Ideal AlgebraicIntegers₂} (hQ : Q.IsMaximal) :
    ∃ w, ∃ u ∈ Gal L, Q = u • (ptV L w).P :=
  ⟨(ptP L inferInstance Q hQ).v, trans_primes L _ _ (ptV L _).ov⟩
lemma V_inj {w w' : Pl L} {u} (hu : u ∈ Gal L) (e : (ptV L w').P = u • (ptV L w).P) : w = w' :=
  HeightOneSpectrum.ext ((ptV L w).ov.symm.trans ((Same.under ⟨u, hu, e⟩).trans (ptV L w').ov))
lemma mem_over {v w} (e : (ptV L w).P.under (𝓞 k) = v.asIdeal) : w ∈ placesOver₂ h v :=
  mem_placesAboveAlong_iff.2 (F.liesOver_of_le (x := mvP (ptV k v) _ (ptV L w).max e) (y := ptV L w) ⟨h, rfl⟩)
lemma mackey (v : Pl k) : ∃ (S : placesOver₂ h v → Type) (_ : ∀ w, Fintype (S w)) (ρ : ∀ w, S w → G),
    (∀ w, Reps (WW k (ptV L w.1).P) (ptV L w.1).W (ρ w)) ∧
    Reps (Gal k) (Gal L) fun p : Σ w, S w => (mv (ptV k v) (ptV L p.1.1))⁻¹ * ρ p.1 p.2 := by
  have o := fun w : placesOver₂ h v => liesOver_localPoint_of_mem_placesOver h w.2
  choose S i ρ hρ using fun w => (o w).reps weil
  refine ⟨S, i, ρ, hρ, ?_⟩
  have hD : ∀ w τ, ρ w τ • (ptV L w.1).P = (ptV L w.1).P := fun w τ =>
    mem_Dec.1 ((weil.le (o w).mid).2 ((hρ w).mem τ)).1
  have e1 : ∀ (w : placesOver₂ h v) τ, (ptV L w.1).P = ((mv (ptV k v) (ptV L w.1))⁻¹ * ρ w τ)⁻¹ • (ptV k v).P :=
    fun w τ => by rw [mul_inv_rev, inv_inv, mul_smul, ← (o w).eq, eq_inv_smul_iff, hD]
  refine ⟨fun p => (Gal k).mul_mem (inv_mem (o p.1).mem) ((weil.le (o p.1).mid).2 ((hρ p.1).mem _)).2,
    fun γ hγ => ?_, ?_⟩
  · obtain ⟨w, u, hu, e⟩ := ex_V L (max_smul γ⁻¹ (ptV k v).max)
    have hw : w ∈ placesOver₂ h v := mem_over h ((Same.under ⟨γ * u, mul_mem hγ (Gal_anti h hu), by
          rw [mul_smul, ← e, smul_inv_smul]⟩).trans (ptV k v).ov)
    have o' := o ⟨w, hw⟩
    obtain ⟨ω, h1, h2⟩ := weil.dense o'.mid L inferInstance (mv (ptV k v) (ptV L w) * γ * u)
      ⟨mem_Dec.2 (by
        show _ • (ptV L w).P = (ptV L w).P
        rw [mul_smul, ← e, mul_smul, smul_inv_smul]; exact o'.eq.symm),
      (Gal k).mul_mem (mul_mem o'.mem hγ) (Gal_anti h hu)⟩
    obtain ⟨τ, hτ⟩ := (hρ ⟨w, hw⟩).ex ω h1
    refine ⟨⟨⟨w, hw⟩, τ⟩, ?_⟩
    have := (Gal L).mul_mem ((Gal L).mul_mem ((weil.le _).2 hτ).2 h2) (inv_mem hu)
    simpa [mul_assoc] using this
  · rintro ⟨w, τ⟩ ⟨w', τ'⟩ x
    obtain rfl : w' = w := Subtype.ext (V_inj x (by
      rw [mul_smul, eq_comm, ← eq_inv_smul_iff, inv_inv, e1 w' τ', smul_inv_smul, e1 w τ, smul_inv_smul]))
    congr 1
    refine (hρ w').inj _ _ ?_
    rw [(o w').eqW weil]
    exact ⟨Subgroup.mul_mem _ (inv_mem ((hρ w').mem _)) ((hρ w').mem _),
      show _ ∈ Gal L by simpa [mul_assoc] using x⟩
def pc (v : Pl k) (w : Pl L) {χ : Gal L →* ℂˣ} (hχ : HasFiniteLevel₃ χ) : G → ℂ :=
  conjRestrictCharacter (ptV k v).W (mv (ptV k v) (ptV L w))⁻¹ (inducedCharacter₂ (WW k (ptV L w).P) (ptV L w).W (irr (ptV L w) hχ).1)
include h in
lemma mackey_ind (v : Pl k) {χ : Gal L →* ℂˣ} (hχ : HasFiniteLevel₃ χ) {g} (hg : g ∈ (ptV k v).W) :
    inducedCharacter₂ (Gal k) (Gal L) (th χ) g = ∑ w ∈ placesOver₂ h v, pc v w hχ g := by
  obtain ⟨S, _, ρ, a, b⟩ := mackey h v
  rw [ind_th χ b (weilGroup_le_gal₃ (ptV k v) hg), Fintype.sum_sigma, ← sum_coe_sort (placesOver₂ h v)]
  refine sum_congr rfl fun w _ => ?_
  have o := liesOver_localPoint_of_mem_placesOver h w.2
  refine Eq.trans (sum_congr rfl fun τ _ => ?_) (o.ind_eq weil (a w) (isB_th (ptV L w.1) hχ) g).symm
  have hu := (weil.le (ptV k v)).2 ((o.memW weil).1 ((a w).mem τ))
  have k1 : ((mv (ptV k v) (ptV L w.1))⁻¹ * ρ w τ)⁻¹ * g * ((mv (ptV k v) (ptV L w.1))⁻¹ * ρ w τ) ∈
      WW k (ptV L w.1).P := (o.memW weil).2 (by simpa [mul_assoc] using (conj_D weil hu g).1.2 hg)
  generalize _ * g * _ = z at k1
  by_cases hz : z ∈ Gal L
  · rw [th_mem χ hz, th_mem _ ((o.eqW weil).ge ⟨k1, hz⟩)]; rfl
  · rw [th_not χ hz, th_not _ fun e => hz (weilGroup_le_gal₃ _ e)]
def ff (w : Pl L) : ℕ := (exists_residueCard_eq_pow h (ptV L w).P).choose
lemma residueDegree_pos₂ (w) : 0 < ff h w := (exists_residueCard_eq_pow h (ptV L w).P).choose_spec.1
lemma residueCard_eq_pow_residueDegree (w) : (ptV L w).q = ClassFieldAuxiliary.qq k (ptV L w).P ^ ff h w := (exists_residueCard_eq_pow h (ptV L w).P).choose_spec.2
def UnramifiedFrobeniusPowerSum (x : Pt) (θ : G → ℂ) (n : ℕ) : ℂ :=
  ((((irreducibleDecomposition x.k x.P θ).filter IsUnramifiedWeilCharacter).map fun c => c.1 (Phi x.k x.P)).map (· ^ n)).sum
lemma unramifiedFrobeniusPowerSum_eq_ite (hc' : ClassFieldTheoryStatements) {v w} (hw : w ∈ placesOver₂ h v) {χ : Gal L →* ℂˣ} (hχ : HasFiniteLevel₃ χ) (n) :
    UnramifiedFrobeniusPowerSum (ptV k v) (pc v w hχ) n = if UnrAt (hecke L χ) w ∧ ff h w ∣ n then
      ff h w * hc (hecke L χ) w ^ (n / ff h w) else 0 := by
  refine (unr_pow weil (liesOver_localPoint_of_mem_placesOver h hw) (residueDegree_pos₂ h w) (fun g hg => deg_sub h (residueCard_eq_pow_residueDegree h w) hg)
    (localWeilGroup_relIndex_eq_mul h (residueDegree_pos₂ h w) (residueCard_eq_pow_residueDegree h w)) (irr (ptV L w) hχ) n).trans ?_
  rw [irr_unr hc']
  split_ifs with e e' e'
  · rw [irr_phi hc' _ _ e.1]; rfl
  · exact (e' e).elim
  · exact (e e').elim
  · rfl
lemma apply_frobenius_pow_eq_frobeniusPowerSum (hc' : ClassFieldTheoryStatements) {v w} (hw : w ∈ placesOver₂ h v) {χ : Gal L →* ℂˣ} (hχ : HasFiniteLevel₃ χ) (u : UnrAt (hecke L χ) w)
    (e : InertiaSubgroupOver k (ptV L w).P ≤ Gal L) (n : ℕ) : pc v w hχ (Phi k (ptV k v).P ^ n) = UnramifiedFrobeniusPowerSum (ptV k v) (pc v w hχ) n := by
  have o := liesOver_localPoint_of_mem_placesOver h hw
  have a := (induced_unramified_and_trace_pow weil o (residueDegree_pos₂ h w) (fun g hg => deg_sub h (residueCard_eq_pow_residueDegree h w) hg)
    (localWeilGroup_relIndex_eq_mul h (residueDegree_pos₂ h w) (residueCard_eq_pow_residueDegree h w)) (Subgroup.relIndex_eq_one.2 fun g hg => ⟨hg.1, e hg⟩)
    (irr (ptV L w) hχ, 0) ⟨rfl, (irr_unr hc' _ hχ).2 u⟩).1
  have b : ∀ c ∈ irreducibleDecomposition (ptV k v).k (ptV k v).P (pc v w hχ), IsUnramifiedWeilCharacter c := fun c hc => (a (c, 0) (Multiset.mem_map_of_mem _ hc)).2
  have e0 := (o.ind weil (isB_th (ptV L w) hχ)).sum_constituents_eq_of_isBoundedSmoothWeilCharacter
  rw [UnramifiedFrobeniusPowerSum, Multiset.filter_eq_self.2 b, Multiset.map_map]
  refine (congrFun e0 _).symm.trans ((multiset_map_sum_apply₂ ..).trans (congrArg _ (Multiset.map_congr rfl fun c hc => ?_)))
  refine ((b c hc).val weil (ptV k v) (pow_mem (phi_W _) n)).trans ?_
  rw [← zpow_natCast, weil_deg_zpow₂ weil _ (phi_W _),
    (weil.phi _).2.1]
  simp
end D
end IdelicClassFields
end
end
section
open scoped Matrix Classical Pointwise
open AuxiliaryResultsFirst TB9 TC9 AuxiliaryResultsThird
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilGroupLocal
namespace A
variable {l : ℕ} [Fact l.Prime] {k k' : Fld} {P : Ideal AlgebraicIntegers₂} {H : Subgroup G}
theorem max_smul (h : P.IsMaximal) (s : G) : (s • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G AlgebraicIntegers₂ s)
end A
end WeilGroupLocal
end
end
section
open scoped NumberField Classical Pointwise
open TB9 TC9 IsDedekindDomain NumberField Filter Topology WeilGroupLocal.F WeilGroupLocal.R
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilGroupLocal
namespace A
variable {l : ℕ} [Fact l.Prime]
variable {K L : Fld} [NumberField K] [NumberField L]
structure IsQuadraticExtensionPair (K L : Fld) (le : K ≤ L) (σ : L ≃+* L) : Prop where
  two : (Gal L).relIndex (Gal K) = 2
  res : ∀ s ∈ Gal K, s ∉ Gal L → ∀ a, (σ a : Qb) = s a
  ex : ∃ s ∈ Gal K, s ∉ Gal L
lemma mul_iff (h : (Gal L).relIndex (Gal K) = 2) {a b : G} (ha : a ∈ Gal K) (hb : b ∈ Gal K) :
    a * b ∈ Gal L ↔ (a ∈ Gal L ↔ b ∈ Gal L) := Subgroup.mul_mem_iff_of_index_two h (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
lemma conj_mem_gal_of_relIndex_two (h : (Gal L).relIndex (Gal K) = 2) (le : K ≤ L) {s g : G} (hs : s ∈ Gal K) (hg : g ∈ Gal L) :
    s * g * s⁻¹ ∈ Gal L := by
  rw [mul_iff h (mul_mem hs (Gal_anti le hg)) (inv_mem hs), mul_mem_cancel_right hg, inv_mem_iff]
lemma exists_isQuadraticExtensionPair (le : K ≤ L) (h : (Gal L).relIndex (Gal K) = 2) : ∃ σ, IsQuadraticExtensionPair K L le σ := by
  obtain ⟨s, s1, s2⟩ : ∃ s ∈ Gal K, s ∉ Gal L := by
    by_contra! hn
    rw [Subgroup.relIndex_eq_one.2 hn] at h; omega
  let τ : L →+* L := (s.toRingEquiv.toRingHom.comp L.val.toRingHom).codRestrict L fun a =>
    mem_of_fixed fun t ht => by
      have := congrArg s (mem_Gal.1 (conj_mem_gal_of_relIndex_two h le (inv_mem s1) ht) a a.2)
      simpa using this
  refine ⟨RingEquiv.ofBijective τ (Algebra.IsAlgebraic.algHom_bijective τ.toRatAlgHom), h, fun s' a b x => ?_,
    s, s1, s2⟩
  have := congrArg s (mem_Gal.1 ((mul_iff h (inv_mem s1) a).2 (by simp [s2, b])) x x.2)
  exact Eq.symm (show s' x = s x by simpa using this)
abbrev ic (le : K ≤ L) : K →+* L := (IntermediateField.inclusion le).toRingHom
end A
end WeilGroupLocal
end
end
section
set_option autoImplicit false
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Finset Filter
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace IdelicClassFields
namespace D
variable {k L : Fld} [NumberField k] [NumberField L]
lemma eig_ind (S U : Subgroup G) [(U.subgroupOf S).FiniteIndex] (g : S) : ∃ c : ℂ, c ≠ 0 ∧
    ∀ (χ : U →* ℂˣ) (χ' : U.subgroupOf S →* ℂˣ),
    (∀ (g : U.subgroupOf S) (g' : U), ((g : S) : G) = g' → χ' g = χ g') →
    Eig (fun n => inducedCharacter₂ S U (th χ) (g ^ n)) (MonoidHom.transfer χ' g * c) := by
  obtain ⟨c, c0, h⟩ := exists_eigen_indChar_transfer (U.subgroupOf S) g
  exact ⟨c, c0, fun χ χ' e => (h χ').congr fun n => ind_char χ χ' e (g ^ n)⟩
lemma transfer_eq_one_of_trivial_on_normal {S U M : Subgroup G} [(U.subgroupOf S).FiniteIndex] [hM : M.Normal] {χ' : U.subgroupOf S →* ℂˣ}
    (h : ∀ g : U.subgroupOf S, ((g : S) : G) ∈ M → χ' g = 1) (g : S) (hg : (g : G) ∈ M) :
    MonoidHom.transfer χ' g = 1 := by
  let := (U.subgroupOf S).fintypeQuotientOfFiniteIndex
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  exact prod_eq_one fun q _ => h _ (hM.conj_mem' _ (pow_mem hg _) _)
lemma hasFiniteLevel_one {H : Subgroup G} : HasFiniteLevel₃ (1 : H →* ℂˣ) := ⟨⊥, inferInstance, fun _ _ => rfl⟩
lemma hecke_one : hecke k (1 : Gal k →* ℂˣ) = 1 := hecke_eq fun _ _ _ => rfl
lemma ae_unr (k : Fld) [NumberField k] (N : Fld) [FiniteDimensional ℚ N] : ∃ S : Finset (Pl k), ∀ v ∉ S,
    ∀ P : Ideal AlgebraicIntegers₂, P.under (𝓞 k) = v.asIdeal → Ine P ≤ Gal N := by
  obtain ⟨n, n0, h⟩ := ram_finite N
  have : {v : Pl k | (n : 𝓞 k) ∈ v.asIdeal}.Finite := (Ideal.finite_factors (I := Ideal.span {(n : 𝓞 k)})
    (by simpa using n0)).subset fun v hv => Ideal.dvd_span_singleton.2 hv
  exact ⟨this.toFinset, fun v hv P e => h P fun hn => hv (this.mem_toFinset.2
    (show _ ∈ v.asIdeal from e ▸ (nat_mem_under k P n).2 hn))⟩
variable (h : k ≤ L)
lemma transfer_frobenius_eq_prod_hecke (hc' : ClassFieldTheoryStatements) [((Gal L).subgroupOf (Gal k)).FiniteIndex] (v : Pl k)
    (e : ∀ w ∈ placesOver₂ h v, InertiaSubgroupOver k (ptV L w).P ≤ Gal L) {χ : Gal L →* ℂˣ} (hχ : HasFiniteLevel₃ χ)
    (χ' : (Gal L).subgroupOf (Gal k) →* ℂˣ)
    (e' : ∀ (g : (Gal L).subgroupOf (Gal k)) (g' : Gal L), ((g : Gal k) : G) = g' → χ' g = χ g')
    (u : ∀ w ∈ placesOver₂ h v, UnrAt (hecke L χ) w) :
    (MonoidHom.transfer χ' ⟨_, weilGroup_le_gal₃ (ptV k v) (phi_W _)⟩ : ℂ) = ∏ w ∈ placesOver₂ h v, hc (hecke L χ) w := by
  obtain ⟨c, c0, H⟩ := eig_ind (Gal k) (Gal L) ⟨_, weilGroup_le_gal₃ (ptV k v) (phi_W _)⟩
  have K : ∀ {χ : Gal L →* ℂˣ}, HasFiniteLevel₃ χ → (∀ w ∈ placesOver₂ h v, UnrAt (hecke L χ) w) →
      Eig (fun n => inducedCharacter₂ (Gal k) (Gal L) (th χ) (Phi k (ptV k v).P ^ n))
        (∏ w ∈ placesOver₂ h v, (-1) ^ (ff h w + 1) * hc (hecke L χ) w) := fun hχ u =>
    (eig_sum _ fun w _ => eig_cyc (residueDegree_pos₂ h w) _).congr fun n =>
      (mackey_ind h v hχ (pow_mem (phi_W (ptV k v)) n)).trans (sum_congr rfl fun w hw => by
        refine (apply_frobenius_pow_eq_frobeniusPowerSum h hc' hw hχ (u w hw) (e w hw) n).trans ?_
        rw [unramifiedFrobeniusPowerSum_eq_ite h hc' hw]; simp only [u w hw, true_and])
  have u1 : ∀ w, UnrAt (hecke L (1 : Gal L →* ℂˣ)) w := fun w _ _ => by rw [hecke_one]; rfl
  have a := (H χ χ' e').uniq (K hχ u)
  have b := (H 1 1 fun _ _ _ => rfl).uniq (K hasFiniteLevel_one fun w _ => u1 w)
  rw [transfer_eq_one_of_trivial_on_normal (M := ⊤) (fun _ _ => rfl) _ trivial] at b
  simp only [hc, if_pos (u1 _)] at b
  simp only [hecke_one, MonoidHom.one_apply, Units.val_one, mul_one, one_mul] at b
  rw [prod_mul_distrib, ← b, mul_comm c] at a
  exact mul_right_cancel₀ c0 a
def ioR : IdeleGroup₂ k →* IdeleGroup₂ L :=
  ((MonoidHom.pi fun w => (Pi.evalMonoidHom _ (reBelow h w)).comp ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _))).prod
    1).prod ((MonoidHom.snd _ _).comp (io (ic h)))
lemma finiteComponent_ideleInclusion (a w) : evI w (ioR h a) = evI w (io (ic h) a) := rfl
lemma ideleInclusion_realComponent (a w) : (ioR h a).1.1 w = a.1.1 (reBelow h w) := rfl
lemma exists_ideleInclusion_principal_mul_eq (u : kˣ) : ∃ z, ioR h (principalIdele₃ k u) * ((1, z), 1) = principalIdele₃ L (un (ic h) u) := by
  refine ⟨(principalIdele₃ L (un (ic h) u)).1.2, idele_ext₂ (Prod.ext (funext fun w => Units.ext ?_) (one_mul _)) fun w => ?_⟩
  · refine (mul_one _).trans (Complex.ofReal_injective ?_)
    refine (InfinitePlace.embedding_of_isReal_apply (reBelow h w).2 _).trans
      (Eq.trans ?_ (InfinitePlace.embedding_of_isReal_apply w.2 _).symm)
    exact congrArg (· (u : k)) (InfinitePlace.comap_embedding_of_isReal _ (reBelow h w).2)
  · rw [map_mul, ideleComponent_infinite_eq_one, mul_one, finiteComponent_ideleInclusion, ideleInclusion_principalIdele]
lemma finiteComponent_singleIdele {K : Type} [Field K] [NumberField K] (v w : Pl K) (a) :
    evI w (atI v a) = if e : v = w then e ▸ a else 1 := by
  split_ifs with e
  · subst e; exact (isLocalIdeleAt_localIdele v a).self
  · exact (isLocalIdeleAt_localIdele v a).ne (Ne.symm e)
lemma ideleInclusion_singleIdele_eq_prod (v) (a : (AdicCompletionAt v)ˣ) (b : ∀ w : Pl L, (AdicCompletionAt w)ˣ)
    (e : ∀ w ∈ placesOver₂ h v, Up (ptV k v) (ptV L w) a (b w)) :
    ioR h (atI v a) = ∏ w ∈ placesOver₂ h v, atI w (b w) := by
  refine idele_ext₂ ?_ fun u => ?_
  · rw [Prod.fst_prod, prod_eq_one fun w _ => (isLocalIdeleAt_localIdele w _).1]
    exact Prod.ext (funext fun w => by rw [ideleInclusion_realComponent, (isLocalIdeleAt_localIdele v a).1]; rfl) rfl
  · rw [map_prod, finiteComponent_ideleInclusion]
    by_cases hu : u ∈ placesOver₂ h v
    · rw [prod_eq_single_of_mem u hu fun w _ ne => (isLocalIdeleAt_localIdele w _).ne ne.symm, (isLocalIdeleAt_localIdele u _).self,
        ideleComponent_ideleInclusion (mem_placesAboveAlong_iff.1 hu) (isCompletionExtension_placesAboveAlong ⟨u, hu⟩), (isLocalIdeleAt_localIdele v a).self]
      exact Units.ext (e u hu _ ((isExt_iff (x := ptV k v) (y := ptV L u) h).2 (isCompletionExtension_placesAboveAlong ⟨u, hu⟩))).symm
    · rw [prod_eq_one fun w hw => (isLocalIdeleAt_localIdele w _).ne fun e : u = w => hu (e ▸ hw),
        ideleComponent_ideleInclusion (liesOver_placeUnder _ u) (liesOver_placeUnder _ u).ex.choose_spec,
        (isLocalIdeleAt_localIdele v _).ne fun e : und _ u = v => hu (mem_placesAboveAlong_iff.2 (e ▸ liesOver_placeUnder _ u)), map_one]
lemma ex_up (v) (a : (AdicCompletionAt v)ˣ) : ∃ b : ∀ w : Pl L, (AdicCompletionAt w)ˣ, ∀ w ∈ placesOver₂ h v, Up (ptV k v) (ptV L w) a (b w) :=
  ⟨fun w => if hw : w ∈ placesOver₂ h v then un (exT ⟨w, hw⟩) a else 1, fun w hw f hf => by
    simp only [dif_pos hw]
    rw [((isExt_iff (x := ptV k v) (y := ptV L w) h).1 hf).uniq (isCompletionExtension_placesAboveAlong ⟨w, hw⟩)]; rfl⟩
lemma isOpen_ker_comp_ideleInclusion (hO : T.OpenSub) {η : IdeleGroup₂ L →* ℂˣ} (h1 : IsOpen (η.ker : Set (IdeleGroup₂ L)))
    (h2 : ∀ w, IsOpen ((η.comp (atI w)).ker : Set (AdicCompletionAt w)ˣ)) : IsOpen ((η.comp (ioR h)).ker : Set (IdeleGroup₂ k)) := by
  obtain ⟨a1, ⟨S, a2⟩, -, a3⟩ := hO L _ h1
  have f := fun w : Pl L => (liesOver_placeUnder (ic h) w).ex.choose_spec
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [(isOpen_unitIdelesOutside ∅).mem_nhds (one_mem _), (eventually_all_finset S).2 fun w _ =>
    (((h2 w).preimage (Continuous.units_map _ (f w).1)).preimage (continuous_ideleComponent₂ _)).mem_nhds (x := 1)
      (by simp only [Set.mem_preimage, map_one]; exact one_mem _),
    eventually_all.2 fun v : RealInfinitePlace k => (isOpen_lt (continuous_const (y := (0 : ℝ))) (Units.continuous_val.comp ((continuous_apply v).comp
      (continuous_fst.comp continuous_fst)))).mem_nhds (x := (1 : IdeleGroup₂ k)) (by simp)] with a b1 b2 b3
  refine a3 _ (fun w => ?_) fun w => a1 ⟨rfl, fun w' => ?_⟩
  · rw [finiteComponent_ideleInclusion, ideleComponent_ideleInclusion (liesOver_placeUnder _ w) (f w)]
    by_cases hw : w ∈ S
    · exact b2 w hw
    · refine a2 _ (isLocalIdeleAt_localIdele ..).1 (fun u => ?_) fun u hu => (isLocalIdeleAt_localIdele ..).ne fun e => hw (e ▸ hu)
      rw [finiteComponent_singleIdele]; split_ifs with e
      · subst e
        obtain ⟨e, -, he⟩ := (f w).val (liesOver_placeUnder _ w)
        exact mem_localUnitGroup_iff_valued.2 ((he _).trans (by rw [mem_unitIdelesOutside_iff.1 b1 _ (by simp), one_pow]))
      · exact one_mem _
  · show 0 < ((Pi.mulSingle w _ : RealInfinitePlace L → ℝˣ) w' : ℝ)
    rw [Pi.mulSingle_apply]; split_ifs
    · exact b3 _
    · simp
abbrev mid {v w} (hw : w ∈ placesOver₂ h v) : Pt := mvP (ptV k v) _ (ptV L w).max (under_eq_asIdeal_of_mem_placesOver h hw)
lemma mid_le {v w} (hw : w ∈ placesOver₂ h v) : (mid h hw).FieldWithPlaceLe (ptV L w) := ⟨h, rfl⟩
omit h in
lemma ord_eq_ramificationIndex_mul_ord {x y : Pt} (l : x.FieldWithPlaceLe y) {a b} (e : Up x y a b) :
    od b = (InertiaSubgroupOver y.k x.P).relIndex (InertiaSubgroupOver x.k x.P) * od a := by
  obtain ⟨f, hf, -⟩ := F.ext x y l
  rw [localOrd_eq_iff, e f hf, L.ex_val ((isExt_iff l.1).1 hf) (L.val_e l), valued_eq_exp_neg_ord, ← WithZero.exp_nsmul]; simp
omit h in
lemma ord_eq_ord_of_unramified {x y : Pt} (l : x.FieldWithPlaceLe y) {a b} (e : Up x y a b) (u : InertiaSubgroupOver x.k x.P ≤ Gal y.k) : od b = od a := by
  rw [ord_eq_ramificationIndex_mul_ord l e, Subgroup.relIndex_eq_one.2 (show InertiaSubgroupOver x.k x.P ≤ InertiaSubgroupOver y.k x.P from fun g hg => ⟨hg.1, u hg⟩)]; simp
omit h in
lemma open_ker {x : Pt} {χ : x.Kˣ →* ℂˣ} (h : Continuous χ) : IsOpen (χ.ker ⊓ LocalUnitGroup x.v : Subgroup x.Kˣ).carrier := by
  obtain ⟨n, hn⟩ := exists_higherUnitGroup_le_ker χ h
  exact Subgroup.isOpen_mono (H₁ := HigherUnitGroup x.v n) (fun a ha => ⟨hn a ha, mem_localUnitGroup_iff_valued.2 ha.1⟩) (isOpen_higherUnitGroup _ _)
end D
end IdelicClassFields
namespace IdelicClassFields
open D
theorem globVer (hc' : ClassFieldTheoryStatements) (hA : T.WeakApproximation₂) (hO : T.OpenSub) : T.GlobalTransferIdeles := by
  intro k L _ _ h N₀ fd χ χ' _ h1 h2 v a b hb
  have hχ : HasFiniteLevel₃ χ := ⟨N₀, fd, h1⟩
  obtain ⟨N, _, _, n1, n2⟩ := exists_normal_gal_le_gal_both fd (inferInstance : FiniteDimensional ℚ L)
  have t1 := transfer_eq_one_of_trivial_on_normal (M := Gal N) (χ' := χ') fun g hg => (h2 g ⟨_, g.2⟩ rfl).trans (h1 _ (n1 hg))
  have hV : HasFiniteLevel₃ (MonoidHom.transfer χ') := ⟨N, inferInstance, t1⟩
  obtain ⟨S, hS⟩ := ae_unr k N
  have := hA k (hecke k (MonoidHom.transfer χ') / (hecke L χ).comp (ioR h)).ker S ?_ ?_ fun v hv a => ?_
  · have := div_eq_one.1 (MonoidHom.mem_ker.1 (this.ge (Subgroup.mem_top (atI v a))))
    rw [this, MonoidHom.comp_apply, ideleInclusion_singleIdele_eq_prod h v a b hb, map_prod]
  · refine Subgroup.isOpen_mono (H₁ := _ ⊓ _) (fun a ha => ?_) ((hV.hk hc').1.inter (isOpen_ker_comp_ideleInclusion h hO (hχ.hk hc').1
      fun w => Subgroup.isOpen_mono inf_le_left (open_ker (lc_cont hc' (ptV L w) hχ))))
    exact div_eq_one.2 (Eq.trans ha.1 (Eq.symm ha.2))
  · rintro _ ⟨u, rfl⟩
    obtain ⟨z, hz⟩ := exists_ideleInclusion_principal_mul_eq h u
    have := (hχ.hk hc').2 (un (ic h) u)
    rw [← hz, map_mul, (hecke_inf hc'.gr L hχ.cont).2, mul_one] at this
    exact div_eq_one.2 (((hV.hk hc').2 u).trans this.symm)
  have i1 : ∀ w ∈ placesOver₂ h v, Ine (ptV L w).P ≤ Gal N := fun w hw => hS v hv _ (under_eq_asIdeal_of_mem_placesOver h hw)
  have u : ∀ w ∈ placesOver₂ h v, UnrAt (hecke L χ) w := fun w hw =>
    (lc_unr hc' (ptV L w) hχ).2 fun g hg => h1 g (n1 (i1 w hw hg.1))
  have u' : UnrAt (hecke k (MonoidHom.transfer χ')) v :=
    (lc_unr hc' (ptV k v) hV).2 fun g hg => t1 g (hS v hv _ (ptV k v).ov hg.1)
  obtain ⟨b, hb⟩ := ex_up h v a
  refine div_eq_one.2 (Units.ext ?_)
  rw [MonoidHom.comp_apply, ideleInclusion_singleIdele_eq_prod h v a b hb, map_prod]
  refine (congrArg _ (unr_val (η := lc (ptV k v) _) u' (ord_reciprocity_frobenius_eq_one hc' (ptV k v)) a)).trans ?_
  rw [lc_rec hc' _ hV, Units.val_zpow_eq_zpow_val]
  refine (congrArg (· ^ od a) (transfer_frobenius_eq_prod_hecke h hc' v (fun w hw g hg => n2 (i1 w hw hg.1)) hχ χ' h2 u)).trans ?_
  rw [Units.coe_prod, ← prod_zpow]
  refine prod_congr rfl fun w hw => ?_
  rw [hc, if_pos (u w hw), ← Units.val_zpow_eq_zpow_val]
  refine congrArg _ (Eq.trans ?_ (unr_val (η := lc (ptV L w) χ) (u w hw) (ex_pi w).choose_spec (b w)).symm)
  rw [ord_eq_ord_of_unramified (mid_le h hw) (hb w hw) fun g hg => n2 (i1 w hw hg.1)]; rfl
end IdelicClassFields
end
end
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped NumberField Pointwise Classical Topology Valued
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Finset Filter MeasureTheory WithZero
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace IdelicClassFields
namespace D
variable {x y z : Pt}
structure IsLocalFieldEquiv (x y : Pt) (F : x.K ≃+* y.K) : Prop where
  val : ∀ a, Valued.v (F a) = Valued.v a
  q : y.q = x.q
  psi : ∀ a, psi y (F a) = psi x a
lemma isExt_comp (l : x.FieldWithPlaceLe y) {f g} (hf : x.IsExt y f) (hg : y.IsExt z g) : x.IsExt z (g.comp f) :=
  ⟨hg.1.comp hf.1, fun a b e => (congrArg g (hf.2 a ⟨a, l.1 a.2⟩ rfl)).trans (hg.2 _ b e)⟩
lemma rk1 {A B : Type} [Field A] [Field B] (f : A →+* B) (d : letI := f.toAlgebra; Module.finrank A B = 1) :
    letI := f.toAlgebra
    Function.Bijective f ∧ (∀ a, Algebra.trace A B (f a) = a) ∧ ∀ b, f (Algebra.norm A b) = b := by
  let _ := f.toAlgebra
  exact ⟨Algebra.finrank_eq_one_iff_bijective_algebraMap.1 d,
    fun a => (Algebra.trace_algebraMap a).trans (by rw [d, one_smul]), norm_one d⟩
lemma deg1 (hc : ClassFieldTheoryStatements) (l : x.FieldWithPlaceLe y) (e : y.D = x.D) : ∃ F : x.K ≃+* y.K, x.IsExt y F.toRingHom ∧ IsLocalFieldEquiv x y F ∧
    y.W = x.W ∧ ∀ (w : x.W) (w' : y.W), (w : G) = w' → localWeilReciprocity y w' = un F.toRingHom (localWeilReciprocity x w) := by
  obtain ⟨f, hf, -⟩ := F.ext x y l
  have d := locDeg l hf
  rw [e, Subgroup.relIndex_self] at d
  have hf' := (isExt_iff l.1).1 hf
  obtain ⟨b, b1, b2⟩ := rk1 f d
  obtain ⟨w1, j, -, w2, -, -, w3⟩ := weil.sub x y l
  have w4 : y.W = x.W := w1.trans (inf_eq_left.2 fun g hg => (e.ge ((weil.le x).2 hg)).2)
  rw [w4, Subgroup.relIndex_self] at w3
  refine ⟨RingEquiv.ofBijective f b, hf, ⟨val_eq hf' (F.liesOver_of_le l) b.2, ?_, fun a => ?_⟩, w4, fun w w' ew => ?_⟩
  · rw [w2, Nat.eq_one_of_mul_eq_one_left w3.symm, pow_one]
  · rw [psi_tr l, tr_eq l.1 hf']
    exact congrArg _ (b1 a)
  · refine Units.ext (Eq.trans (b2 _).symm (congrArg f ?_))
    rw [rec_norm hc x y l w w' ew, localNorm_eq_of_isCompletionExtension l.1 hf']
lemma le_of_Gal {a b : Fld} (h : Gal b ≤ Gal a) : a ≤ b :=
  fun _ hx => mem_of_fixed fun _ hg => mem_Gal.1 (h hg) _ hx
lemma glob (x : Pt) (N₀ : Fld) (fd : FiniteDimensional ℚ N₀) : ∃ N : Fld, FiniteDimensional ℚ N ∧ (Gal N).Normal ∧
    Gal N ≤ Gal N₀ ∧ Gal N ≤ Gal x.k ∧ ∀ k : Fld, Gal k = x.D ⊔ Gal N → IsTotallyComplex k := by
  obtain ⟨p, hp, pP⟩ := exists_prime_under x.P
  obtain ⟨a, ha⟩ : ∃ a : Qb, a ^ 2 - a + p = 0 := by
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 4 * p : Qb) two_pos
    exact ⟨(1 + d) / 2, by linear_combination hd / 4⟩
  have ia : IsIntegral ℤ a := ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (p : ℤ), by monicity!, by simpa using ha⟩
  let α : AlgebraicIntegers₂ := ⟨a, ia⟩
  have hα : α * (1 - α) = p := Subtype.ext (by
    show a * (1 - a) = p
    linear_combination -ha)
  have fx : ∀ g ∈ Dec x.P, g a = a := fun g hg => by
    have h1 : (g a - a) * (g a - (1 - a)) = 0 := by
      have := congrArg g ha
      simp only [map_add, map_sub, map_pow, map_natCast, map_zero] at this
      linear_combination this - ha
    refine (mul_eq_zero.1 h1).elim sub_eq_zero.1 fun h2 => (x.max.ne_top ((Ideal.eq_top_iff_one _).2 ?_)).elim
    have h3 : g • α = 1 - α := Subtype.ext (sub_eq_zero.1 h2)
    have h4 := smul_mem_iff_of_Dec hg α
    rw [h3] at h4
    have h5 := x.max.isPrime.mem_or_mem (hα ▸ pP)
    simpa using x.P.add_mem (h5.elim id h4.1) (h5.elim h4.2 id)
  obtain ⟨N₁, f1, -, a1, a2⟩ := exists_normal_gal_le_gal_both fd x.fd
  obtain ⟨N, f2, nN, a3, a4⟩ := exists_normal_gal_le_gal_both f1 (fd_adjoin a)
  refine ⟨N, f2, nN, a3.trans a1, a3.trans a2, fun k hk => ⟨fun v => ?_⟩⟩
  have ak : a ∈ k := mem_of_fixed fun g hg => (sup_le (fun g hg => mem_Gal_adjoin.2 (fx g hg.1)) a4 :
    x.D ⊔ Gal N ≤ Gal (IntermediateField.adjoin ℚ {a})) (hk.le hg) |> mem_Gal_adjoin.1
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  intro hv
  have h1 : (⟨a, ak⟩ : k) ^ 2 - ⟨a, ak⟩ + p = 0 := Subtype.ext ha
  have := congrArg (InfinitePlace.embedding_of_isReal hv) h1
  simp only [map_add, map_sub, map_pow, map_natCast, map_zero] at this
  have : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  nlinarith [sq_nonneg (InfinitePlace.embedding_of_isReal hv ⟨a, ak⟩ - 1 / 2)]
lemma ext_char {W U M : Subgroup G} [M.Normal] (l : W ≤ U) (d : ∀ u ∈ U, ∃ w ∈ W, w⁻¹ * u ∈ M) (η : W →* ℂˣ)
    (h : ∀ w : W, (w : G) ∈ M → η w = 1) :
    ∃ χ : U →* ℂˣ, (∀ g : U, (g : G) ∈ M → χ g = 1) ∧ ∀ w : W, χ ⟨w, l w.2⟩ = η w := by
  let φ := (QuotientGroup.mk' (M.subgroupOf U)).comp (Subgroup.inclusion l)
  have s : Function.Surjective φ := fun q => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨w, hw, e⟩ := d u u.2
    exact ⟨⟨w, hw⟩, QuotientGroup.eq.2 e⟩
  let χ := φ.liftOfSurjective s ⟨η, fun w hw => h w ((QuotientGroup.eq_one_iff (Subgroup.inclusion l w)).1 hw)⟩
  have hχ : ∀ w, χ (φ w) = η w := MonoidHom.liftOfRightInverse_comp_apply _ _ _ _
  refine ⟨χ.comp (QuotientGroup.mk' _), fun g hg => ?_, hχ⟩
  rw [MonoidHom.comp_apply, show QuotientGroup.mk' _ g = 1 from (QuotientGroup.eq_one_iff _).2 hg, map_one]
section
variable {N k L : Fld} [FiniteDimensional ℚ N] [(Gal N).Normal]
lemma dense_sup (e : Gal k = x.D ⊔ Gal N) : ∀ u ∈ Gal k, ∃ w ∈ x.W, w⁻¹ * u ∈ Gal N := fun u hu => by
  obtain ⟨a, ha, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (e.le hu)
  obtain ⟨w, hw, h⟩ := weil.dense x N inferInstance a ha
  exact ⟨w, hw, mul_assoc _ a n ▸ mul_mem h hn⟩
lemma D_sup (e : Gal k = x.D ⊔ Gal N) (h : Dec x.P ⊓ Gal N ≤ x.D) : TC9.loc k x.P = x.D := by
  refine le_antisymm (fun g hg => ?_) fun g hg => ⟨hg.1, e.ge (le_sup_left (b := Gal N) hg)⟩
  obtain ⟨a, ha, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (e.le hg.2)
  exact mul_mem ha (h ⟨((Dec x.P).mul_mem_cancel_left ha.1).1 hg.1, hn⟩)
lemma W_sup (l : x.FieldWithPlaceLe y) (e' : Gal L = y.D ⊔ Gal N) (h : Dec y.P ⊓ Gal N ≤ y.D) {g} (hg : g ∈ x.W) :
    g ∈ Gal L ↔ g ∈ y.W := by
  rw [E.memW l, ← D_sup e' h]
  exact ⟨fun a => ⟨hg, l.2 ▸ ((weil.le x).2 hg).1, a⟩, fun a => a.2.2⟩
lemma reps_glob (l : x.FieldWithPlaceLe y) (e : Gal k = x.D ⊔ Gal N) (e' : Gal L = y.D ⊔ Gal N) (h : Dec y.P ⊓ Gal N ≤ y.D)
    {T} {r : T → G} (H : Reps x.W y.W r) : Reps (Gal k) (Gal L) r := by
  refine ⟨fun t => e.ge (le_sup_left (b := Gal N) ((weil.le x).2 (H.mem t))), fun s hs => ?_, fun t t' a =>
    H.inj _ _ ((W_sup l e' h (mul_mem (inv_mem (H.mem t)) (H.mem t'))).1 a)⟩
  obtain ⟨w, hw, b⟩ := dense_sup e s hs
  obtain ⟨t, ht⟩ := H.ex w hw
  have := mul_mem ((W_sup l e' h (mul_mem (inv_mem (H.mem t)) hw)).2 ht) (e'.ge (le_sup_right (a := y.D) b))
  exact ⟨t, by simpa [mul_assoc] using this⟩
lemma finiteIndex_weilGroup_subgroupOf (l : x.FieldWithPlaceLe y) : (y.W.subgroupOf x.W).FiniteIndex := (weil.sub x y l).2.choose_spec.2.2.2.1
lemma ind_glob (l : x.FieldWithPlaceLe y) (e : Gal k = x.D ⊔ Gal N) (e' : Gal L = y.D ⊔ Gal N) (h : Dec y.P ⊓ Gal N ≤ y.D)
    {χ : Gal L →* ℂˣ} {η : y.W →* ℂˣ} (c : ∀ (w : y.W) hw, χ ⟨w, hw⟩ = η w) {g} (hg : g ∈ x.W) :
    inducedCharacter₂ x.W y.W (th η) g = inducedCharacter₂ (Gal k) (Gal L) (th χ) g := by
  obtain ⟨T, _, r, H⟩ := exists_reps _ _ (finiteIndex_weilGroup_subgroupOf l)
  rw [ind_th η H hg, ind_th χ (reps_glob l e e' h H) (e.ge (le_sup_left (b := Gal N) ((weil.le x).2 hg)))]
  refine sum_congr rfl fun t _ => ?_
  have := W_sup l e' h (mul_mem (mul_mem (inv_mem (H.mem t)) hg) (H.mem t))
  by_cases a : (r t)⁻¹ * g * r t ∈ y.W
  · rw [th_mem _ a, th_mem _ (this.2 a), ← c]
  · rw [th_not _ a, th_not _ (mt this.1 a)]
lemma over_one [NumberField k] [NumberField L] (hk : k ≤ L) (e : Gal k = x.D ⊔ Gal N) (n : Gal N ≤ Gal L) :
    placesOver₂ hk (ptP k inferInstance x.P x.max).v = {(ptP L inferInstance x.P x.max).v} := by
  refine eq_singleton_iff_unique_mem.2 ⟨mem_placesAboveAlong_iff.2 (F.liesOver_of_le (x := ptP k inferInstance x.P x.max)
    (y := ptP L inferInstance x.P x.max) ⟨hk, rfl⟩), fun w hw => HeightOneSpectrum.ext ?_⟩
  obtain ⟨s, hs, a⟩ := trans_primes k (ptV L w).P x.P (under_eq_asIdeal_of_mem_placesOver hk hw)
  obtain ⟨d, hd, b⟩ := dense_sup e s hs
  refine (ptV L w).ov.symm.trans (Same.under ⟨d⁻¹ * s, n b, ?_⟩)
  rw [mul_smul, ← a, eq_inv_smul_iff]; exact ((weil.le x).2 hd).1
end
end D
end IdelicClassFields
end
end
section
set_option autoImplicit false
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Finset Filter
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace IdelicClassFields
namespace D
variable {x y : Pt}
lemma coe_unramifiedCharacter_eq_cpow (s) (a : x.Kˣ) : (E.om x s a : ℂ) = (x.q : ℂ) ^ (-(od a : ℂ) * s) := rfl
lemma unramifiedCharacter_eq_pow_relIndex (l : x.FieldWithPlaceLe y) {a b} (e : Up x y a b) (s) : E.om y s b = E.om x s a ^ y.W.relIndex x.W := by
  obtain ⟨-, f, -, h1, -, -, h2⟩ := weil.sub x y l
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val, coe_unramifiedCharacter_eq_cpow, coe_unramifiedCharacter_eq_cpow, ord_eq_ramificationIndex_mul_ord l e, h1, h2, Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul, ← Complex.cpow_nat_mul, ← l.2]
  congr 1; push_cast; ring
lemma exists_unramifiedCharacter_eq_zpow_ord (x : Pt) (c : ℂˣ) : ∃ s, ∀ a, E.om x s a = c ^ od a := by
  have q : Complex.log x.q ≠ 0 := by
    have : (1 : ℝ) < x.q := by exact_mod_cast (weil.phi x).2.2.1
    rw [← Complex.natCast_log]; exact_mod_cast (Real.log_pos this).ne'
  refine ⟨-(Complex.log c / Complex.log x.q), fun a => Units.ext ?_⟩
  rw [coe_unramifiedCharacter_eq_cpow, neg_mul_neg, Complex.cpow_int_mul, Complex.cpow_def_of_ne_zero (q_ne weil x), mul_div_cancel₀ _ q,
    Complex.exp_log c.ne_zero, Units.val_zpow_eq_zpow_val]
lemma split_char (hc : ClassFieldTheoryStatements) {χ : x.Kˣ →* ℂˣ} (h : Continuous χ) : ∃ (s : ℂ) (χ₀ : x.Kˣ →* ℂˣ) (N : Fld),
    FiniteDimensional ℚ N ∧ χ = χ₀ * E.om x s ∧ ∀ w : x.W, (w : G) ∈ Gal N → χ₀ (localWeilReciprocity x w) = 1 := by
  obtain ⟨π, hπ⟩ := ex_pi x.v
  obtain ⟨s, hs⟩ := exists_unramifiedCharacter_eq_zpow_ord x (χ π)
  have o : IsOpen ((χ / E.om x s).ker : Set x.Kˣ) :=
    Subgroup.isOpen_mono inf_le_left (open_ker (h.div' (E.continuous_unramifiedQuasiCharacter s)))
  obtain ⟨z, hz, e⟩ := (hc.le x _).2 ⟨o, finiteIndex_of_isOpen_of_uniformizer_mem o hπ (show χ π / E.om x s π = 1 by simp [hs, hπ])⟩
  exact ⟨s, _, z.k, z.fd, MonoidHom.ext fun _ => (div_mul_cancel _ _).symm, fun w hw => e.ge ((((phi_spec hc.lr x).2 z hz).1 _ _
    (localArtinMap_reciprocity_eq_toAb_inv hc x w)).1 (inv_mem ((ab_D hz.1).ge ⟨localWeilGroup_le_decomposition w.2, hw⟩)))⟩
lemma cont_of_lev (hc : ClassFieldTheoryStatements) {χ : x.Kˣ →* ℂˣ} {N : Fld} [FiniteDimensional ℚ N]
    (h : ∀ w : x.W, (w : G) ∈ Gal N → χ (localWeilReciprocity x w) = 1) : Continuous χ := by
  obtain ⟨η, ⟨s, hs, a⟩, b⟩ := fac_rec hc (χ.comp (localWeilReciprocity x)) N fun g _ hg => h g hg
  refine cont_of_ker _ hs fun z hz => ?_
  obtain ⟨w, rfl⟩ := rec_surj hc x z
  exact (b w).symm.trans (a _ hz)
lemma inducedCharacter_one_eq_relIndex (l : x.FieldWithPlaceLe y) (χ : y.Kˣ →* ℂˣ) : inducedCharacter₂ x.W y.W (chQ y χ) 1 = y.W.relIndex x.W :=
  have := finiteIndex_weilGroup_subgroupOf l; ind_one (χ.comp (localWeilReciprocity y))
lemma eigen_inducedCharacter_of_trivial_on_gal (hc : ClassFieldTheoryStatements) (hV : T.GlobalTransferIdeles) (l : x.FieldWithPlaceLe y) (g : x.W) {c : ℂ}
    (H : Eig (fun n => inducedCharacter₂ x.W y.W (chQ y 1) (g ^ n)) c) {χ : y.Kˣ →* ℂˣ} {N₀ : Fld} (fd : FiniteDimensional ℚ N₀)
    (h : ∀ w : y.W, (w : G) ∈ Gal N₀ → χ (localWeilReciprocity y w) = 1) {b} (e : Up x y (localWeilReciprocity x g) b) :
    Eig (fun n => inducedCharacter₂ x.W y.W (chQ y χ) (g ^ n)) (χ b * c) := by
  obtain ⟨N, _, _, n1, n2, -⟩ := glob y N₀ fd
  obtain ⟨k, _, ek⟩ := fld_of_sub (x.D ⊔ Gal N) (N := N) inferInstance le_sup_right
  obtain ⟨L, _, eL⟩ := fld_of_sub (y.D ⊔ Gal N) (N := N) inferInstance le_sup_right
  have := nf k
  have := nf L
  have d2 : Dec y.P ⊓ Gal N ≤ y.D := inf_le_inf_left _ n2
  have d1 : Dec x.P ⊓ Gal N ≤ x.D := inf_le_inf_left _ (n2.trans (Gal_anti l.1))
  have hk : k ≤ L := le_of_Gal (by rw [ek, eL]; exact sup_le_sup_right ((ab_D l).le.trans inf_le_left) _)
  let x' := ptP k inferInstance x.P x.max
  let y' := ptP L inferInstance x.P x.max
  have lx : x.FieldWithPlaceLe x' := ⟨le_of_Gal (by rw [show x'.k = k from rfl, ek]; exact sup_le loc_le (n2.trans (Gal_anti l.1))), rfl⟩
  have ly : y.FieldWithPlaceLe y' := ⟨le_of_Gal (by rw [show y'.k = L from rfl, eL]; exact sup_le loc_le n2), l.2.symm⟩
  obtain ⟨Fx, x1, -, x2, x3⟩ := deg1 hc lx (D_sup ek d1)
  obtain ⟨Fy, y1, -, y2, y3⟩ := deg1 hc ly (by have := D_sup eL d2; rwa [← l.2] at this)
  have WL : y.W ≤ Gal L := y2.ge.trans (weilGroup_le_gal₃ y')
  obtain ⟨η, h1, h2⟩ := ext_char WL (dense_sup eL) (χ.comp (localWeilReciprocity y)) fun w hw => h w (n1 hw)
  have := gal_finiteIndex_of_finiteDimensional (inferInstance : FiniteDimensional ℚ L)
  obtain ⟨c', -, K⟩ := eig_ind (Gal k) (Gal L) ⟨g, weilGroup_le_gal₃ x' (x2.ge g.2)⟩
  have a := (K 1 1 fun _ _ _ => rfl).uniq (H.congr fun n =>
    (ind_glob l ek eL d2 (χ := 1) (η := (1 : y.Kˣ →* ℂˣ).comp (localWeilReciprocity y)) (fun _ _ => rfl) (pow_mem g.2 n)).symm)
  rw [transfer_eq_one_of_trivial_on_normal (M := ⊤) (fun _ _ => rfl) _ trivial, Units.val_one, one_mul] at a
  let η' : (Gal L).subgroupOf (Gal k) →* ℂˣ := η.comp (Subgroup.subgroupOfEquivOfLe (Gal_anti hk)).toMonoidHom
  have c1 : ∀ (g : (Gal L).subgroupOf (Gal k)) (g' : Gal L), ((g : Gal k) : G) = g' → η' g = η g' :=
    fun g g' e => congrArg η (Subtype.ext e)
  have hF : HasFiniteLevel₃ (MonoidHom.transfer η') := ⟨N, inferInstance, transfer_eq_one_of_trivial_on_normal fun g hg => h1 _ hg⟩
  have := hV k L hk N inferInstance η η' h1 c1 x'.v (localWeilReciprocity x' ⟨g, x2.ge g.2⟩)
    (fun w => if e : y'.v = w then e ▸ un Fy.toRingHom b else 1) fun w hw f hf => by
      obtain rfl : y'.v = w := (mem_singleton.1 ((over_one hk ek (eL ▸ le_sup_right)).le hw)).symm
      obtain ⟨f₀, hf₀, -⟩ := F.ext x y l
      have := (F.ext x y' ⟨l.1.trans ly.1, rfl⟩).unique (isExt_comp l hf₀ y1) (isExt_comp (z := y') lx x1 hf)
      rw [dif_pos rfl, x3 g _ rfl]
      exact (congrArg Fy (e f₀ hf₀)).trans (RingHom.congr_fun this _)
  rw [over_one hk ek (eL ▸ le_sup_right), prod_singleton, dif_pos rfl] at this
  obtain ⟨w, rfl⟩ := rec_surj hc y b
  have e2 := ((lc_rec hc x' hF _).symm.trans this).trans ((congrArg (lc y' η) (y3 w ⟨w, y2.ge w.2⟩ rfl).symm).trans
    ((lc_rec hc y' ⟨N, inferInstance, h1⟩ _).trans (h2 w)))
  have := K η η' c1
  rw [a, show MonoidHom.transfer η' _ = χ (localWeilReciprocity y w) from e2] at this
  exact this.congr fun n => ind_glob l ek eL d2 (fun w _ => h2 w) (pow_mem g.2 n)
lemma exists_eigen_inducedCharacter_local (hc : ClassFieldTheoryStatements) (hV : T.GlobalTransferIdeles) (l : x.FieldWithPlaceLe y) (g : x.W) : ∃ c : ℂ, c ≠ 0 ∧ ∀ χ : y.Kˣ →* ℂˣ,
    Continuous χ → ∀ b, Up x y (localWeilReciprocity x g) b → Eig (fun n => inducedCharacter₂ x.W y.W (chQ y χ) (g ^ n)) (χ b * c) := by
  have := finiteIndex_weilGroup_subgroupOf l
  obtain ⟨c, c0, H⟩ := eig_ind x.W y.W g
  have H := H ((1 : y.Kˣ →* ℂˣ).comp (localWeilReciprocity y)) 1 fun _ _ _ => rfl
  rw [transfer_eq_one_of_trivial_on_normal (M := ⊤) (fun _ _ => rfl) _ trivial, Units.val_one, one_mul] at H
  refine ⟨c, c0, fun χ hχ b e => ?_⟩
  obtain ⟨s, χ₀, N, fd, rfl, h⟩ := split_char hc hχ
  have := (eigen_inducedCharacter_of_trivial_on_gal hc hV l g H fd h e).tw (d := y.W.relIndex x.W) (by simpa using inducedCharacter_one_eq_relIndex l χ₀) (E.om x s (localWeilReciprocity x g))
  rw [MonoidHom.mul_apply, unramifiedCharacter_eq_pow_relIndex l e, Units.val_mul, Units.val_pow_eq_pow_val, mul_right_comm]
  refine this.congr fun n => ?_
  rw [E.weilCharacter_mul_unramifiedQuasiCharacter (rec' hc weil), E.inducedCharacter_mul_weilNorm l ((ch1 hc y _).2 ⟨χ₀, cont_of_lev hc h, rfl⟩), Pi.mul_apply]
  congr 1
  refine (map_pow (weilNormPowHom weil x s) g n).trans (congrArg (· ^ n) ?_)
  rw [coe_unramifiedCharacter_eq_cpow, ord_localReciprocity_eq_neg_deg hc]; simp [weilNormPowHom, nrm]
end D
end IdelicClassFields
end
end
section
open scoped NumberField Pointwise Classical
open TB9 TC9 IsDedekindDomain NumberField
noncomputable section
namespace WeilGroupLocal
open B
theorem chevalley' (hch : Cheb) : Chevalley := chevalley (chebotarev hch)
end WeilGroupLocal
end
end
section
open scoped NumberField Pointwise Classical
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
def ActionModule {Γ A : Type} [Group Γ] [CommGroup A] (_act : Γ →* MulAut A) : Type := Additive A
section
variable {Γ A : Type} [Group Γ] [CommGroup A] (act : Γ →* MulAut A)
local instance instAddCommGroupActionModule : AddCommGroup (ActionModule act) := inferInstanceAs (AddCommGroup (Additive A))
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.GaloisLiftingCohomology.GaloisCohomology.instAddCommGroupActionModule
def ActionModule.rep : Γ →* Module.End ℤ (Additive A) where
  toFun g := (MonoidHom.toAdditive (act g).toMonoidHom).toIntLinearMap
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp
local instance instModuleActionModule : Module (IntGroupRing Γ) (ActionModule act) :=
  Module.compHom (Additive A) (MonoidAlgebra.lift ℤ (Module.End ℤ (Additive A)) Γ (ActionModule.rep act)).toRingHom
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.GaloisLiftingCohomology.GaloisCohomology.instModuleActionModule
def ActionModule.mk (a : A) : ActionModule act := Additive.ofMul a
variable {act}
def ActionModule.val (x : ActionModule act) : A := Additive.toMul (α := A) x
theorem ActionModule.val_smul (g : Γ) (x : ActionModule act) : (o g • x).val = act g x.val := by
  change Additive.toMul (MonoidAlgebra.lift ℤ (Module.End ℤ (Additive A)) Γ (ActionModule.rep act) (MonoidAlgebra.of ℤ Γ g) x) = _
  rw [MonoidAlgebra.lift_of]; rfl
theorem ActionModule.val_add (x y : ActionModule act) : (x + y).val = x.val * y.val := rfl
theorem ActionModule.val_zero : (0 : ActionModule act).val = 1 := rfl
theorem ActionModule.val_neg (x : ActionModule act) : (-x).val = x.val⁻¹ := rfl
theorem ActionModule.val_nsmul (n : ℕ) (x : ActionModule act) : (n • x).val = x.val ^ n := rfl
theorem ActionModule.val_mk (a : A) : (ActionModule.mk act a).val = a := rfl
theorem ActionModule.ext {x y : ActionModule act} (h : x.val = y.val) : x = y := h
end
def mkLin {Γ A B : Type} [Group Γ] [AddCommGroup A] [Module (IntGroupRing Γ) A] [AddCommGroup B] [Module (IntGroupRing Γ) B]
    (f : A →+ B) (h : ∀ (g : Γ) a, f (o g • a) = o g • f a) : A →ₗ[IntGroupRing Γ] B where
  toFun := f
  map_add' := f.map_add
  map_smul' x a := by
    induction x using MonoidAlgebra.induction_on with
    | of g => exact h g a
    | add x y hx hy => simp only [add_smul, map_add, RingHom.id_apply] at *; rw [hx, hy]
    | smul n x hx => simp only [smul_assoc, map_zsmul, RingHom.id_apply] at *; rw [hx]
def mkSub {Γ A : Type} [Group Γ] [AddCommGroup A] [Module (IntGroupRing Γ) A] (S : AddSubgroup A)
    (h : ∀ (g : Γ), ∀ a ∈ S, o g • a ∈ S) : Submodule (IntGroupRing Γ) A where
  toAddSubmonoid := S.toAddSubmonoid
  smul_mem' x a ha := by
    change x • a ∈ S
    induction x using MonoidAlgebra.induction_on with
    | of g => exact h g a ha
    | add x y hx hy => rw [add_smul]; exact S.add_mem hx hy
    | smul n x hx => rw [smul_assoc]; exact S.zsmul_mem hx n
structure Dat (l : ℕ) where
  F : Fld
  K : Fld
  T : Finset (Ideal AlgebraicIntegers₂)
  prime : l.Prime
  tr : IsTotallyRealNumberField₃ F
  fd : FiniteDimensional ℚ K
  gal : GalOver F K
  mu : IdelicClassFields.ContainsRootsOfUnity K (l ^ 2)
  reps : Reps F T
  ell : ∀ P : Ideal AlgebraicIntegers₂, P.IsMaximal → Out F T P → (l : AlgebraicIntegers₂) ∉ P
  unr : ∀ P : Ideal AlgebraicIntegers₂, P.IsMaximal → Out F T P → InertiaSubgroupOver F P ≤ Gal K
  c : InfinitePlace F → Gal F
  hc : ∀ v, IsConjAt F v (c v)
namespace Dat
variable {l : ℕ} (E : Dat l)
local instance instNumberFieldExtensionField : NumberField E.K := { to_finiteDimensional := E.fd }
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.GaloisLiftingCohomology.GaloisCohomology.Dat.instNumberFieldExtensionField
local instance instNumberFieldBaseField : NumberField E.F := { to_finiteDimensional := E.tr.1 }
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.GaloisLiftingCohomology.GaloisCohomology.Dat.instNumberFieldBaseField
theorem mem (g : Gal E.F) (x : E.K) : (g : G) x ∈ E.K := IdelicClassFields.I.map_mem E.gal g x
def res : Gal E.F →* RingAut E.K where
  toFun g :=
    { toFun := fun x => ⟨(g : G) x, E.mem g x⟩
      invFun := fun x => ⟨((g⁻¹ : Gal E.F) : G) x, E.mem g⁻¹ x⟩
      left_inv := fun x => Subtype.ext ((g : G).symm_apply_apply x)
      right_inv := fun x => Subtype.ext ((g : G).apply_symm_apply x)
      map_mul' := fun _ _ => Subtype.ext (map_mul (g : G) _ _)
      map_add' := fun _ _ => Subtype.ext (map_add (g : G) _ _) }
  map_one' := rfl
  map_mul' _ _ := rfl
abbrev Γ : Type := E.res.range
def p : Gal E.F →* E.Γ := E.res.rangeRestrict
theorem p_surj : Function.Surjective E.p := E.res.rangeRestrict_surjective
theorem p_val (g : Gal E.F) (x : E.K) : (((E.p g).1 x : E.K) : Qb) = (g : G) x := rfl
theorem p_one {g : Gal E.F} : E.p g = 1 ↔ (g : G) ∈ Gal E.K :=
  ⟨fun h => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => by
      rw [← E.p_val g ⟨x, hx⟩, h]; rfl,
    fun h => Subtype.ext (RingEquiv.ext fun x => Subtype.ext
      ((IntermediateField.mem_fixingSubgroup_iff _ _).1 h x x.2))⟩
local instance instFiniteRingAutExtensionField : Finite (RingAut E.K) :=
  Finite.of_injective (fun σ : RingAut E.K => (σ.toRingHom.toRatAlgHom : E.K →ₐ[ℚ] E.K))
    fun _ _ h => RingEquiv.ext fun x => AlgHom.congr_fun h x
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.GaloisLiftingCohomology.GaloisCohomology.Dat.instFiniteRingAutExtensionField
local instance instFintypeGaloisGroup : Fintype E.Γ := Fintype.ofFinite _
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.GaloisLiftingCohomology.GaloisCohomology.Dat.instFintypeGaloisGroup
local instance instMulActionGaloisFinitePlace : MulAction E.Γ (IdelicClassFields.Pl E.K) where
  smul σ w := IdelicClassFields.I.cmp (σ⁻¹).1 w
  one_smul w := IdelicClassFields.I.place_ext_valuation fun a => (IdelicClassFields.I.val_cmp _ w a).trans (by rw [inv_one]; rfl)
  mul_smul σ τ w := IdelicClassFields.I.place_ext_valuation fun a => (IdelicClassFields.I.val_cmp _ w a).trans
    (((IdelicClassFields.I.val_cmp _ _ a).trans (IdelicClassFields.I.val_cmp _ w _)).trans (by rw [mul_inv_rev]; rfl)).symm
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.GaloisLiftingCohomology.GaloisCohomology.Dat.instMulActionGaloisFinitePlace
theorem val_smul (σ : E.Γ) (w : IdelicClassFields.Pl E.K) (a : E.K) :
    (σ • w).valuation E.K a = w.valuation E.K ((σ⁻¹).1 a) := IdelicClassFields.I.val_cmp _ w a
def aK : E.Γ →* MulAut E.Kˣ where
  toFun σ := Units.mapEquiv σ.1.toMulEquiv
  map_one' := rfl
  map_mul' _ _ := rfl
abbrev FiniteIdeles : Type := (FiniteAdeleRing (𝓞 E.K) E.K)ˣ
def x (P : E.T) : Pt := ptP E.K E.fd P.1 (E.reps.1 P.1 P.2)
def y (P : E.T) : IdelicClassFields.Pl E.K := (E.x P).v
def D (P : E.T) : Subgroup (Gal E.F) := (WW E.F P.1).subgroupOf (Gal E.F)
end Dat
structure Obj {l : ℕ} (E : Dat l) where
  aJ : E.Γ →* MulAut E.FiniteIdeles
  haJ : ∀ σ a, ((1, aJ σ a) : IdeleGroup₂ E.K) = io σ.1.toRingHom (1, a)
  aX : E.Γ →* MulAut (Ab (Gal E.K))
  haX : ∀ (h : Gal E.F) (n n' : Gal E.K), (n' : G) = h * n * h⁻¹ → aX (E.p h) (toAb n) = toAb n'
  Φ : ActionModule aJ →ₗ[IntGroupRing E.Γ] ActionModule aX
  hΦ : ∀ a, (Φ a).val = globalArtinMap E.K (1, a.val)
  κ : ActionModule E.aK →ₗ[IntGroupRing E.Γ] ActionModule aJ
  hκ : ∀ a, (κ a).val = (principalIdele₃ E.K a.val).2
  pr : IdelicClassFields.Pl E.K → ActionModule aJ →+ ActionModule aJ
  hpr : ∀ w a, (pr w a).val = (atI w (evI w (1, a.val))).2
  U : Submodule (IntGroupRing E.Γ) (ActionModule aJ)
  hU : ∀ a, a ∈ U ↔ ∀ w, (∀ P (γ : E.Γ), γ • E.y P ≠ w) → evI w (1, a.val) ∈ LocalUnitGroup w
namespace Obj
variable {l : ℕ} {E : Dat l} (O : Obj E)
def r (g : Gal E.F) : ActionModule O.aX := if h : (g : G) ∈ Gal E.K then ActionModule.mk _ (toAb ⟨g, h⟩) else 0
def ρ (P : E.T) (g : Gal E.F) : ActionModule O.aJ :=
  if h : (g : G) ∈ (E.x P).W then ActionModule.mk _ (atI (E.y P) (localWeilReciprocity (E.x P) ⟨g, h⟩)⁻¹).2 else 0
abbrev IsClassFormationData : Prop := Form l E.p O.r O.Φ O.κ O.pr O.U E.D E.y O.ρ E.c
end Obj
namespace T
def ObjEx : Prop := ∀ (l : ℕ) (E : Dat l), Nonempty (Obj E)
def FormAll : Prop := ∀ (l : ℕ) (E : Dat l) (O : Obj E), O.IsClassFormationData
end T
end GaloisCohomology
end GaloisLiftingCohomology
end
end
end ComplementsTheory
