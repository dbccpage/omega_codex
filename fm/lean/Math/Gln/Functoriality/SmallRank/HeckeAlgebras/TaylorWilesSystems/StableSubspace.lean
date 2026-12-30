import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems.CommonEigenvectors

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

theorem pow_coe {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {S : Submodule A M}
    (f : Module.End A S) (g : Module.End A M) (h : ∀ m, ((f m : S) : M) = g m) (N : ℕ) (m : S) :
    (((f ^ N) m : S) : M) = (g ^ N) m := by
  induction N generalizing m with
  | zero => simp
  | succ N ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]

section
variable {K₀ : Type} [Field K₀] [NumberField K₀] {v : HeightOneSpectrum (𝓞 K₀)} {a : ℕ}
  {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (ρ : Representation A (Gv v a) M)

def subRep (S : Submodule A M) (hS : ∀ h, ∀ m ∈ S, ρ h m ∈ S) : Representation A (Gv v a) S where
  toFun h := (ρ h).restrict (hS h)
  map_one' := by ext m; simp
  map_mul' g h := by ext m; simp [Module.End.mul_apply]

variable {ρ}

theorem subRep_doubleCoset_hecke {S : Submodule A M} (hS : ∀ h, ∀ m ∈ S, ρ h m ∈ S) (U V : Subgroup (Gv v a))
    (ψ : Gv v a → A) (g : Gv v a) (hfin : Finite (U ⧸ cap U V g)) (m : S) :
    ((hkR (subRep ρ S hS) U V ψ g m : S) : M) = hkR ρ U V ψ g m := by
  have := Fintype.ofFinite (U ⧸ cap U V g)
  simp only [hkR, finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.smul_apply,
    AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul]
  rfl

theorem mem_Iso_sub {S : Submodule A M} (hS : ∀ h, ∀ m ∈ S, ρ h m ∈ S) {P : Subgroup (Gv v a)}
    {ψ : Gv v a → A} (m : S) : m ∈ Iso (subRep ρ S hS) P ψ ↔ (m : M) ∈ Iso ρ P ψ := by
  rw [mem_Iso, mem_Iso]
  exact forall₂_congr fun u _ => Subtype.ext_iff

theorem iso_mono {U V : Subgroup (Gv v a)} (h : V ≤ U) {ψ : Gv v a → A} {ρ : Representation A (Gv v a) M} :
    Iso ρ U ψ ≤ Iso ρ V ψ :=
  fun _ hm => (mem_Iso _).2 fun u hu => (mem_Iso _).1 hm u (h hu)

theorem hecke_trace_mem_invariants {ρ : Representation A (Gv v a) M} {U V : Subgroup (Gv v a)} (hfin : Finite (U ⧸ cap U V 1))
    {m : M} (hm : m ∈ Iso ρ V 1) : hkR ρ U V 1 1 m ∈ Iso ρ U 1 := by
  have := Fintype.ofFinite (U ⧸ cap U V 1)
  let F : U → M := fun y => ρ y m
  have hF : ∀ y z : U, (QuotientGroup.mk y : U ⧸ cap U V 1) = QuotientGroup.mk z → F z = F y := by
    intro y z e
    have hk := (mem_cap).1 (QuotientGroup.eq.1 e)
    have hk' : ((y⁻¹ * z : U) : Gv v a) ∈ V := by simpa using hk
    have ez : (z : Gv v a) = y * ((y⁻¹ * z : U) : Gv v a) := by simp
    simp only [F]
    rw [ez, map_mul, Module.End.mul_apply, (mem_Iso ρ).1 hm _ hk']
    simp
  have hS : hkR ρ U V 1 1 m = ∑ c : U ⧸ cap U V 1, F c.out := by
    rw [hkR, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun c _ => by simp [F]
  rw [mem_Iso]; intro u hu
  rw [hS, map_sum]
  simp only [Pi.one_apply, one_smul]
  refine Fintype.sum_equiv (MulAction.toPerm (⟨u, hu⟩ : U)) _ _ fun c => ?_
  have e1 : F ((MulAction.toPerm (⟨u, hu⟩ : U) c).out) = F (⟨u, hu⟩ * c.out) := by
    apply hF
    rw [MulAction.toPerm_apply, QuotientGroup.out_eq']
    conv_rhs => rw [← QuotientGroup.out_eq' c]
    rfl
  rw [e1]
  simp [F, Module.End.mul_apply]
end

theorem iwahori_le_parahoric₅ {K₀ : Type} [Field K₀] [NumberField K₀] {v : HeightOneSpectrum (𝓞 K₀)} {a : ℕ} (n : ℕ) :
    IwahoriSubgroup₃ v a ≤ Par v (b2 a n) :=
  Subgroup.closure_mono fun g hg => ⟨hg.1, fun i j h => hg.2 i j (by
    simp only [b2] at h
    show j.val < i.val
    split_ifs at h <;> omega)⟩

def Vop {K₀ : Type} [Field K₀] [NumberField K₀] {v : HeightOneSpectrum (𝓞 K₀)} {a : ℕ} {k M : Type}
    [Field k] [AddCommGroup M] [Module k M] (ρ : Representation k (Gv v a) M) (n : ℕ) (c : ℕ → k)
    (ϖ : (Fv v)ˣ) : Module.End k M :=
  ∑ j ∈ Finset.range (n + 1),
    c j • hkR ρ (Par v (b2 a n)) (Par v (b2 a n)) 1 (diagonalPowerOnSet ϖ (lastIndices a j))

theorem tw_sub {K₀ : Type} [Field K₀] [NumberField K₀] {v : HeightOneSpectrum (𝓞 K₀)} {a n : ℕ}
    {k X : Type} [Field k] [AddCommGroup X] [Module k X] (hTW : TameTaylorWilesSystems.T.TaylorWilesLevelResidual)
    (ρ : Representation k (Gv v a) X) (S : Submodule k X) (hS : ∀ h, ∀ m ∈ S, ρ h m ∈ S)
    (fin : ∀ (c c' : Fin a → ℕ) g, Finite (Par v c ⧸ cap (Par v c) (Par v c') g))
    (ϖ : (Fv v)ˣ) (β : Multiset k) (α : k) (c : ℕ → k) (x : k)
    (hq : (Ideal.absNorm v.asIdeal : k) = 1) (hU : Unif ϖ) (hcard : β.card = a) (hcount : β.count α = n)
    (hfd : FiniteDimensional k ↥(S ⊓ Iso ρ (IwahoriSubgroup₃ v a) 1 : Submodule k X))
    (hEig : ∀ j ≤ a, ∃ N : ℕ, ∀ m ∈ S ⊓ Iso ρ (IwahoriSubgroup₃ v a) 1, ((∑ s ∈ Finset.univ.powersetCard j,
      hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (diagonalPowerOnSet ϖ s) - β.esymm j • 1 : Module.End k X) ^ N) m = 0)
    (hx : x = ∑ j ∈ Finset.range (n + 1), c j * (Multiset.replicate n α).esymm j)
    (hsep : ∀ γ ≤ β, γ.card = n → ∑ j ∈ Finset.range (n + 1), c j * γ.esymm j = x →
      γ = Multiset.replicate n α) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
      (∀ f ∈ S ⊓ Iso ρ (Kx v a) 1, ∀ y ∈ S ⊓ Iso ρ (Par v (b2 a n)) 1,
        f = ((Vop ρ n c ϖ - x • 1) ^ N) y → f = 0) ∧
      (∀ y ∈ S ⊓ Iso ρ (Par v (b2 a n)) 1, ((Vop ρ n c ϖ - x • 1) ^ N) y = 0 → ∀ i ∈ lastIndices a n,
        ((hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (diagonalPowerOnSet ϖ {i}) - α • 1) ^ N) y = 0) ∧
      Module.finrank k ↥(S ⊓ Iso ρ (Kx v a) 1 : Submodule k X) =
        Module.finrank k ↥((S ⊓ Iso ρ (Par v (b2 a n)) 1) ⊓
          LinearMap.ker ((Vop ρ n c ϖ - x • 1) ^ N) : Submodule k X) := by
  have hc : ∀ (c c' : Fin a → ℕ) g (m : S), ((hkR (subRep ρ S hS) (Par v c) (Par v c') 1 g m : S) : X) =
      hkR ρ (Par v c) (Par v c') 1 g m := fun c c' g m => subRep_doubleCoset_hecke hS _ _ _ _ (fin c c' g) m
  have key : ∀ P : Subgroup (Gv v a), S ⊓ Iso ρ P 1 = (Iso (subRep ρ S hS) P 1).map S.subtype := by
    intro P; ext f
    simp only [Submodule.mem_inf, Submodule.mem_map, Submodule.subtype_apply]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨f, h1⟩, (mem_Iso_sub hS _).2 h2, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨m.2, (mem_Iso_sub hS _).1 hm⟩
  have fr : ∀ B : Submodule k S, Module.finrank k ↥(B.map S.subtype) = Module.finrank k B := fun B =>
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective S.subtype S.injective_subtype B)).symm
  have hVc : ∀ m : S, ((Vop (subRep ρ S hS) n c ϖ - x • 1) m : S).1 = (Vop ρ n c ϖ - x • 1) m.1 := by
    intro m
    simp only [Vop, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.one_apply,
      Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, hc]
  have hfI : FiniteDimensional k (Iso (subRep ρ S hS) (IwahoriSubgroup₃ v a) 1) := by
    refine FiniteDimensional.of_injective (V₂ := ↥(S ⊓ Iso ρ (IwahoriSubgroup₃ v a) 1 : Submodule k X))
      (LinearMap.codRestrict _ (S.subtype ∘ₗ Submodule.subtype _) fun m =>
        ⟨m.1.2, (mem_Iso_sub hS _).1 m.2⟩) ?_
    intro m m' e
    have e' := congrArg Subtype.val e
    exact Subtype.ext (Subtype.ext e')
  have hfB : FiniteDimensional k (Iso (subRep ρ S hS) (Par v (b2 a n)) 1) :=
    Submodule.finiteDimensional_of_le (iso_mono (iwahori_le_parahoric₅ n))
  obtain ⟨D₀, hD⟩ := hTW K₀ v a n k S (subRep ρ S hS) ϖ β α c
    (fun i => hkR (subRep ρ S hS) (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (diagonalPowerOnSet ϖ {i})) (Vop (subRep ρ S hS) n c ϖ) x
    hq hU hcard hcount hfI (fun _ => rfl) (fun j hj => by
      obtain ⟨N, hN⟩ := hEig j hj
      refine ⟨N, fun m hm => Subtype.ext ?_⟩
      rw [pow_coe _ (∑ s ∈ Finset.univ.powersetCard j, hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (diagonalPowerOnSet ϖ s) -
        β.esymm j • 1 : Module.End k X) (fun m => by
          simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
            Module.End.one_apply, Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum,
            Submodule.coe_smul, hc]) N m]
      exact hN _ ⟨m.2, (mem_Iso_sub hS _).1 hm⟩) rfl hx hsep
  have hVB : ∀ y ∈ Iso (subRep ρ S hS) (Par v (b2 a n)) 1,
      (Vop (subRep ρ S hS) n c ϖ - x • 1) y ∈ Iso (subRep ρ S hS) (Par v (b2 a n)) 1 := by
    intro y hy
    refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ hy)
    simp only [Vop, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    have := fin (b2 a n) (b2 a n) (diagonalPowerOnSet ϖ (lastIndices a j))
    exact doubleCoset_hecke_mem_isotypic _ ⟨rfl, fun _ _ _ _ => by simp⟩ (fun _ _ _ => rfl) hy
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1
    (LinearMap.eventually_isCompl_ker_pow_range_pow ((Vop (subRep ρ S hS) n c ϖ - x • 1).restrict hVB))
  refine ⟨max D₀ N₁, fun N hN => ?_⟩
  have h0 := hD N (le_trans (le_max_left _ _) hN)
  have hC := hN₁ N (le_trans (le_max_right _ _) hN)
  refine ⟨?_, ?_, ?_⟩
  · intro f hf y hy e
    rw [key] at hf hy
    obtain ⟨m, hm, rfl⟩ := hf
    obtain ⟨y, hy, rfl⟩ := hy
    have := h0.1 m hm ⟨y, hy, Subtype.ext (e.trans (pow_coe _ _ hVc N y).symm)⟩
    simp [this]
  · intro y hy e i hi
    rw [key] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    have := (h0.2 y hy (Subtype.ext ((pow_coe _ _ hVc N y).trans e))).2 i hi
    rw [Submodule.subtype_apply, ← pow_coe (hkR (subRep ρ S hS) (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (diagonalPowerOnSet ϖ {i}) - α • 1)
      (hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (diagonalPowerOnSet ϖ {i}) - α • 1) (fun m => by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Submodule.coe_sub,
        Submodule.coe_smul, hc]) N y, this]
    rfl
  · have eK : (S ⊓ Iso ρ (Par v (b2 a n)) 1) ⊓ LinearMap.ker ((Vop ρ n c ϖ - x • 1) ^ N) =
        (Iso (subRep ρ S hS) (Par v (b2 a n)) 1 ⊓
          LinearMap.ker ((Vop (subRep ρ S hS) n c ϖ - x • 1) ^ N)).map S.subtype := by
      ext y
      rw [key]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hk⟩
        exact ⟨y, ⟨hy, LinearMap.mem_ker.2 (Subtype.ext ((pow_coe _ _ hVc N y).trans hk))⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hk⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, LinearMap.mem_ker.2 ((pow_coe _ _ hVc N y).symm.trans
          (congrArg Subtype.val (LinearMap.mem_ker.1 hk)))⟩
    rw [eK, key, fr, fr]
    refine dim_count _ _ _ (hkR (subRep ρ S hS) (Kx v a) (Par v (b2 a n)) 1 1)
      (iso_mono (parahoric_le_maximalCompact₂ _)) ?_ (fun y hy => hecke_trace_mem_invariants (fin _ _ 1) hy)
      (fun m hm y hy e => h0.1 m hm ⟨y, hy, e⟩) (fun y hy e => (h0.2 y hy e).1) ?_
    · intro y hy
      rw [← pow_coe ((Vop (subRep ρ S hS) n c ϖ - x • 1).restrict hVB)
        (Vop (subRep ρ S hS) n c ϖ - x • 1) (fun _ => rfl) N ⟨y, hy⟩]
      exact Subtype.property _
    · intro y hy e
      have ez := pow_coe ((Vop (subRep ρ S hS) n c ϖ - x • 1).restrict hVB)
        (Vop (subRep ρ S hS) n c ϖ - x • 1) (fun _ => rfl) N ⟨y, hy⟩
      have ez2 := pow_coe ((Vop (subRep ρ S hS) n c ϖ - x • 1).restrict hVB)
        (Vop (subRep ρ S hS) n c ϖ - x • 1) (fun _ => rfl) N
        ((((Vop (subRep ρ S hS) n c ϖ - x • 1).restrict hVB) ^ N) ⟨y, hy⟩)
      have hz := Submodule.disjoint_def.1 hC.disjoint _ (LinearMap.mem_ker.2 (Subtype.ext (by
        rw [ez2, ez]; exact e))) ⟨⟨y, hy⟩, rfl⟩
      rw [← ez, hz]; rfl
end
end TameTaylorWilesSystems.TaylorWilesLevels
