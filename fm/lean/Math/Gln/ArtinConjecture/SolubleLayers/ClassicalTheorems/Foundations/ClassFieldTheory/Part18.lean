import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part17
namespace ComplementsTheory
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace ProjectiveDimensionLeOneAt
variable {l : ℕ} {E : Dat l} (O : Obj E)
theorem singlePlaceElement_inv_eq_zero_of_eq_one (w : IdelicClassFields.Pl E.K) (c : (AdicCompletionAt w)ˣ) (h : c = 1) : atPlace₃ O w c⁻¹ = 0 := by
  rw [h, inv_one, atPlace_one]
def LocalReciprocityKernel (P : E.T) : Set (Gal E.F) := {n | n ∈ E.D P ∧ E.p n = 1 ∧ O.ρ P n = 0}
theorem Z_iff {P : E.T} {n : Gal E.F} (h1 : n ∈ E.D P) (h2 : E.p n = 1) :
    O.ρ P n = 0 ↔ localWeilReciprocity (E.x P) ⟨n, mem_weil_of_mem_decomposition h1 h2⟩ = 1 := by
  rw [ρ_of O P n (mem_weil_of_mem_decomposition h1 h2)]
  constructor
  · intro h
    have h' : atPlace₃ O (E.y P) (localWeilReciprocity (E.x P) ⟨n, mem_weil_of_mem_decomposition h1 h2⟩)⁻¹ = atPlace₃ O (E.y P) 1 := by rw [atPlace_one]; exact h
    exact inv_eq_one.1 (singleAtPlace_injective O _ h')
  · intro h
    exact singlePlaceElement_inv_eq_zero_of_eq_one O _ _ h
variable {P : E.T} {S : Subgroup (Gal E.F)} (hS1 : S ≤ E.D P) (hS2 : E.D P ⊓ E.p.ker ≤ S)
include hS2 in
theorem Z_sub : LocalReciprocityKernel O P ⊆ S := fun n hn => hS2 (Subgroup.mem_inf.2 ⟨hn.1, MonoidHom.mem_ker.2 hn.2.1⟩)
include hS1 in
theorem Z_conj : ∀ s ∈ S, ∀ z ∈ LocalReciprocityKernel O P, s * z * s⁻¹ ∈ LocalReciprocityKernel O P := fun s hs z hz =>
  ⟨(E.D P).mul_mem ((E.D P).mul_mem (hS1 hs) hz.1) ((E.D P).inv_mem (hS1 hs)), by simp [hz.2.1], by
    rw [(f_ρ_eqv E O P).2 s (hS1 hs) z hz.1 hz.2.1, hz.2.2, smul_zero]⟩
include hS1 hS2 in
theorem commutatorClosure_le_ker_localReciprocity : (NN S (LocalReciprocityKernel O P)).subgroupOf S ≤
    ((localWeilReciprocity (xS P S)).comp (eS hS1 hS2).toMonoidHom).ker := by
  intro s hs
  rw [Subgroup.mem_subgroupOf] at hs
  suffices H : ∀ x ∈ NN S (LocalReciprocityKernel O P), ∀ h : x ∈ S,
      (localWeilReciprocity (xS P S)).comp (eS hS1 hS2).toMonoidHom ⟨x, h⟩ = 1 from H _ hs s.2
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    intro h
    rcases hy with ⟨a, ha, b, hb, rfl⟩ | hy
    · have : (⟨a * b * a⁻¹ * b⁻¹, h⟩ : S) = ⟨a, ha⟩ * ⟨b, hb⟩ * ⟨a, ha⟩⁻¹ * ⟨b, hb⟩⁻¹ := rfl
      rw [this, map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, mul_inv_cancel]
    · have hr := (Z_iff O hy.1 hy.2.1).1 hy.2.2
      obtain ⟨f, hf⟩ := (WeilGroupLocal.F.ext (xS P S) (E.x P) (fixedFieldPoint_le_topPoint P S)).exists
      have e := (isExt_iff (fixedFieldPoint_le_topPoint P S).1).1 hf
      have hn := rec_norm IdelicClassFields.classFieldTheoryStatements_holds (xS P S) (E.x P) (fixedFieldPoint_le_topPoint P S) ((eS hS1 hS2) ⟨y, h⟩)
        ⟨y, mem_weil_of_mem_decomposition hy.1 hy.2.1⟩ rfl
      rw [hr, localNorm_eq_of_isCompletionExtension (fixedFieldPoint_le_topPoint P S).1 e, Units.val_one] at hn
      refine Units.ext ?_
      rw [MonoidHom.comp_apply]
      exact hn.trans (by let _ := f.toAlgebra; exact map_one _)
  | one => intro h; exact map_one _
  | mul a b ha hb iha ihb =>
    intro h
    have ha' := commutatorClosure_le_of_subset (Z_sub O hS2) ha
    have hb' := commutatorClosure_le_of_subset (Z_sub O hS2) hb
    have : (⟨a * b, h⟩ : S) = ⟨a, ha'⟩ * ⟨b, hb'⟩ := rfl
    rw [this, map_mul, iha ha', ihb hb', one_mul]
  | inv a ha iha =>
    intro h
    have ha' := commutatorClosure_le_of_subset (Z_sub O hS2) ha
    have : (⟨a⁻¹, h⟩ : S) = ⟨a, ha'⟩⁻¹ := rfl
    rw [this, map_inv, iha ha', inv_one]
end ProjectiveDimensionLeOneAt
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
open ProjectiveDimensionLeOneAt
variable {l : ℕ}
theorem mem_closure_commutators_of_local_transfer_zero (E : Dat l) (O : Obj E) : ∀ i, ∀ S ≤ E.D i, E.D i ⊓ E.p.ker ≤ S → ∀ g ∈ S,
    IsTransferImage E.p (O.ρ i) S g 0 →
      g ∈ Subgroup.closure (CommutatorSet₂ S ∪ {n | n ∈ E.D i ∧ E.p n = 1 ∧ O.ρ i n = 0}) := by
  intro P S hS1 hS2 g hg hx
  change g ∈ NN S (LocalReciprocityKernel O P)
  have hZc := Z_conj O hS1
  letI : CommGroup (S ⧸ (NN S (LocalReciprocityKernel O P)).subgroupOf S) := qComm hZc
  haveI := commutatorClosure_subgroupOf_normal hZc
  let π : S →* S ⧸ (NN S (LocalReciprocityKernel O P)).subgroupOf S := QuotientGroup.mk' _
  have πc : ∀ a b : S, π (a * b * a⁻¹) = π b := fun a b => by
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  let X := xS P S
  let Y := E.x P
  have le := fixedFieldPoint_le_topPoint P S
  obtain ⟨f, hf⟩ := (WeilGroupLocal.F.ext X Y le).exists
  obtain ⟨hG, r, rs, rk, rv, rc⟩ := IdelicClassFields.locGal X Y le (fixedFieldPoint_conj_mem_decomposition₂ P S) f hf
  let _ := f.toAlgebra
  have e := (isExt_iff le.1).1 hf
  have := e.smul
  have := e.fin
  let n := Fintype.card (Y.K ≃ₐ[X.K] Y.K)
  have hn : 0 < n := Fintype.card_pos
  obtain ⟨μ, hμ, hμ'⟩ := mu_exp X.v
  have hm : 0 < μ * n := Nat.mul_pos hμ hn
  obtain ⟨N', fdN', hN'⟩ := rec_small IdelicClassFields.classFieldTheoryStatements_holds (x := Y) (pow_open Y.v hm)
  haveI := fdN'
  haveI := E.fd
  have hYX : Y.W ≤ X.W := by rw [(weil.sub _ _ le).1]; exact inf_le_left
  let φY : Y.W →* S := (eS hS1 hS2).symm.toMonoidHom.comp (Subgroup.inclusion hYX)
  let θ := π.comp φY
  have θZ : ∀ u : Y.W, localWeilReciprocity Y u = 1 → θ u = 1 := fun u hu => by
    have hs := (memWy hS1 hS2 (φY u)).1 u.2
    refine (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2
      (Subgroup.subset_closure (Or.inr ⟨hS1 hs.1, hs.2, ?_⟩)))
    exact (Z_iff O (hS1 hs.1) hs.2).2 hu
  let WK : Subgroup S := E.p.ker.subgroupOf S
  let T : Subgroup (S ⧸ (NN S (LocalReciprocityKernel O P)).subgroupOf S) := (WK.map π).map (powMonoidHom (μ * n))
  let l' : X.W →* (S ⧸ (NN S (LocalReciprocityKernel O P)).subgroupOf S) ⧸ T :=
    (QuotientGroup.mk' T).comp (π.comp (eS hS1 hS2).symm.toMonoidHom)
  have hl : ∀ h : X.W, (h : G) ∈ InertiaSubgroupOver X.k X.P → (h : G) ∈ Gal (N' ⊔ E.K) → l' h = 1 := by
    intro h h1 h2
    have hK : (h : G) ∈ Gal E.K := Gal_anti le_sup_right h2
    have hN : (h : G) ∈ Gal N' := Gal_anti le_sup_left h2
    have hY : (h : G) ∈ Y.W := by rw [(weil.sub _ _ le).1]; exact ⟨h.2, hK⟩
    have hI : (h : G) ∈ InertiaSubgroupOver Y.k Y.P := ⟨h1.1, hK⟩
    obtain ⟨c, hc⟩ := hN' ⟨h, hY⟩ hI hN
    obtain ⟨w, hw⟩ := rec_surj IdelicClassFields.classFieldTheoryStatements_holds Y c
    have hu : localWeilReciprocity Y (⟨h, hY⟩ * (w ^ (μ * n))⁻¹) = 1 := by
      rw [map_mul, map_inv, map_pow, hw, ← hc, powMonoidHom_apply, mul_inv_cancel]
    have h3 := θZ _ hu
    rw [map_mul, map_inv, map_pow, mul_inv_eq_one] at h3
    refine (QuotientGroup.eq_one_iff _).2 ?_
    show π ((eS hS1 hS2).symm h) ∈ T
    have e1 : π ((eS hS1 hS2).symm h) = θ ⟨h, hY⟩ := rfl
    rw [e1, h3]
    exact ⟨θ w, ⟨φY w, Subgroup.mem_subgroupOf.2 (MonoidHom.mem_ker.2
      ((memWy hS1 hS2 _).1 w.2).2), rfl⟩, rfl⟩
  obtain ⟨η, -, hη⟩ := fac_rec IdelicClassFields.classFieldTheoryStatements_holds (x := X) l' (N' ⊔ E.K) hl
  have hg1 := rec_one O hS1 hS2 hg hx
  have hT : π ⟨g, hg⟩ ∈ T := by
    have h1 : l' ⟨g, (memW hS1 hS2 g).2 hg⟩ = 1 := by rw [← hη, hg1, map_one]
    exact (QuotientGroup.eq_one_iff _).1 h1
  obtain ⟨y0, hy0, hyg⟩ := Subgroup.mem_map.1 hT
  obtain ⟨w, hwK, rfl⟩ := Subgroup.mem_map.1 hy0
  have wp : E.p w = 1 := MonoidHom.mem_ker.1 (Subgroup.mem_subgroupOf.1 hwK)
  have wY : ((w : Gal E.F) : G) ∈ Y.W := (memWy hS1 hS2 w).2 ⟨w.2, wp⟩
  let W0 : Y.W := ⟨w, wY⟩
  have θW : θ W0 = π w := rfl
  let recE := (localWeilReciprocity X).comp (eS hS1 hS2).toMonoidHom
  let ρE := QuotientGroup.lift _ recE (commutatorClosure_le_ker_localReciprocity O hS1 hS2)
  have e1 : recE w ^ (μ * n) = 1 := by
    have h := congrArg ρE hyg
    rw [powMonoidHom_apply, map_pow] at h
    have ha : ρE (π w) = recE w := QuotientGroup.lift_mk _ _ _
    have hb : ρE (π ⟨g, hg⟩) = recE ⟨g, hg⟩ := QuotientGroup.lift_mk _ _ _
    rw [ha, hb] at h
    exact h.trans hg1
  have e2 : localWeilReciprocity X ((eS hS1 hS2) w) ^ μ = 1 := hμ' _ _ hm e1
  have hnm := rec_norm IdelicClassFields.classFieldTheoryStatements_holds X Y le ((eS hS1 hS2) w) W0 rfl
  rw [localNorm_eq_of_isCompletionExtension le.1 e] at hnm
  let U := W0 ^ μ
  have nz : Algebra.norm X.K ((localWeilReciprocity Y U : Y.Kˣ) : Y.K) = 1 := by
    rw [map_pow, Units.val_pow_eq_pow_val, map_pow, ← hnm, ← Units.val_pow_eq_pow_val, e2, Units.val_one]
  have prodτ : ∏ τ : (Y.K ≃ₐ[X.K] Y.K), un τ.toAlgHom.toRingHom (localWeilReciprocity Y U) = 1 := Units.ext (by
    rw [Units.coe_prod, Units.val_one]
    change ∏ τ : (Y.K ≃ₐ[X.K] Y.K), τ ((localWeilReciprocity Y U : Y.Kˣ) : Y.K) = 1
    rw [← Algebra.norm_eq_prod_automorphisms, nz, map_one])
  have hτ : ∀ τ : (Y.K ≃ₐ[X.K] Y.K), ∃ u' : Y.W, θ u' = θ U ∧
      un τ.toAlgHom.toRingHom (localWeilReciprocity Y U) = localWeilReciprocity Y u' := by
    intro τ
    obtain ⟨d, rfl⟩ := rs τ
    obtain ⟨s0, hs0, hd⟩ := weil.dense X E.K E.fd d d.2
    have hs0D := (weil.le X).2 hs0
    have hrd : r ⟨s0, hs0D⟩ = r d := by
      have : r (⟨s0, hs0D⟩⁻¹ * d) = 1 :=
        (rk _).2 ⟨(Dec _).mul_mem ((Dec _).inv_mem hs0D.1) d.2.1, hd⟩
      rw [map_mul, map_inv, inv_mul_eq_one] at this; exact this
    let s : S := (eS hS1 hS2).symm ⟨s0, hs0⟩
    have hP : Y.P = s0 • Y.P := hs0D.1.symm
    obtain ⟨F, t⟩ := exists_completion_transport (x := Y) (x' := Y) (σ := (E.p s).1) (s := s0) (fun a => E.p_val s a) hP
    obtain ⟨u', e1', e2'⟩ := t.rc IdelicClassFields.classFieldTheoryStatements_holds U
    refine ⟨u', ?_, ?_⟩
    · have : φY u' = s * φY U * s⁻¹ := Subtype.ext (Subtype.ext e1')
      show π (φY u') = π (φY U)
      rw [this, πc]
    · rw [e2', ← hrd]
      have hF : (r ⟨s0, hs0D⟩).toAlgHom.toRingHom = F.toRingHom :=
        IsCompletionExtension.uniq ⟨cont_iso (E := E) _ (rv _), fun a => rc _ a _ (E.p_val s a)⟩ t.ex
      rw [hF]
  choose u' hu' using hτ
  let V : Y.W := ((Finset.univ : Finset (Y.K ≃ₐ[X.K] Y.K)).toList.map fun τ => U * (u' τ)⁻¹).prod
  have hV : ∀ (B : Type) [CommGroup B] (φ : Y.W →* B), φ V = ∏ τ, φ (U * (u' τ)⁻¹) := by
    intro B _ φ
    rw [map_list_prod, List.map_map]
    exact Finset.prod_map_toList _ _
  have key : localWeilReciprocity Y (U ^ n * V⁻¹) = 1 := by
    rw [map_mul, map_inv, map_pow, hV _ (localWeilReciprocity Y)]
    simp only [map_mul, map_inv, ← (hu' _).2]
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, prodτ, inv_one, mul_one, Finset.prod_const,
      Finset.card_univ, mul_inv_cancel]
  have key2 := θZ _ key
  rw [map_mul, map_inv, map_pow, hV _ θ, mul_inv_eq_one] at key2
  have key3 : ∏ τ, θ (U * (u' τ)⁻¹) = 1 :=
    Finset.prod_eq_one fun τ _ => by rw [map_mul, map_inv, (hu' τ).1, mul_inv_cancel]
  rw [key3, map_pow, θW, ← pow_mul] at key2
  have h5 : π ⟨g, hg⟩ = 1 := by rw [← hyg, powMonoidHom_apply, key2]
  exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 h5)
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
variable {Γ H : Type} [Group Γ] [Group H]
def CoinducedModule₂ (Γ M : Type) : Type := Γ → M
section
variable {M : Type} [AddCommGroup M]
local instance addCommGroup_coinducedModule : AddCommGroup (CoinducedModule₂ Γ M) := inferInstanceAs (AddCommGroup (Γ → M))
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.GaloisLiftingCohomology.GaloisCohomology.addCommGroup_coinducedModule
def CoinducedModule₂.rep (Γ M : Type) [Group Γ] [AddCommGroup M] : Γ →* Module.End ℤ (Γ → M) where
  toFun g := LinearMap.funLeft ℤ M (· * g)
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp [mul_assoc]
local instance groupRingModule_coinducedModule : Module (IntGroupRing Γ) (CoinducedModule₂ Γ M) :=
  Module.compHom (Γ → M) (MonoidAlgebra.lift ℤ (Module.End ℤ (Γ → M)) Γ (CoinducedModule₂.rep Γ M)).toRingHom
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.GaloisLiftingCohomology.GaloisCohomology.groupRingModule_coinducedModule
theorem CoinducedModule₂.smul (g : Γ) (F : CoinducedModule₂ Γ M) (γ : Γ) : (o g • F) γ = F (γ * g) := by
  change (MonoidAlgebra.lift ℤ (Module.End ℤ (Γ → M)) Γ (CoinducedModule₂.rep Γ M) (MonoidAlgebra.of ℤ Γ g) F) γ = _
  rw [MonoidAlgebra.lift_of]; rfl
theorem CoinducedModule₂.add (F F' : CoinducedModule₂ Γ M) (γ : Γ) : (F + F') γ = F γ + F' γ := rfl
def CoinducedModule₂.of {A : Type} [AddCommGroup A] [Module (IntGroupRing Γ) A] (f : A →+ M) : A →ₗ[IntGroupRing Γ] CoinducedModule₂ Γ M :=
  mkLin (AddMonoidHom.mk' (fun a γ => f (o γ • a)) fun a b => funext fun γ => by
    change _ = f _ + f _
    rw [smul_add, map_add]) fun g a => funext fun γ =>
      (congrArg f (by rw [map_mul, mul_smul])).trans (CoinducedModule₂.smul g (fun γ => f (o γ • a)) γ).symm
def CoinducedModule₂.ev : CoinducedModule₂ Γ M →+ M := AddMonoidHom.mk' (fun F => F 1) fun _ _ => rfl
end
theorem o_smul_smul {A : Type} [AddCommGroup A] [Module (IntGroupRing Γ) A] (g h : Γ) (a : A) :
    o g • o h • a = o (g * h) • a := by rw [map_mul, mul_smul]
theorem o_one_smul {A : Type} [AddCommGroup A] [Module (IntGroupRing Γ) A] (a : A) : o (1 : Γ) • a = a := by
  rw [map_one, one_smul]
theorem IntGroupRing.ind {q : IntGroupRing Γ → Prop} (x : IntGroupRing Γ) (h1 : ∀ g, q (o g)) (h2 : ∀ a b, q a → q b → q (a + b))
    (h3 : ∀ (n : ℤ) a, q a → q (n • a)) : q x := MonoidAlgebra.induction_on x h1 h2 h3
section
variable {J I M : Type} [AddCommGroup J] [Module (IntGroupRing Γ) J] [AddCommGroup M] {p : H →* Γ}
  {D : I → Subgroup H} {ρ : I → H → J}
theorem localSplittingCocycle_mul (i : I) (g h : D i) : dd p D ρ i (g * h) = dd p D ρ i g + o (p g) • dd p D ρ i h := by
  unfold dd
  rw [← map_smul, ← map_add, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  refine Submodule.subset_span (Or.inl ⟨i, g, h, ?_⟩)
  simp [sub_sub]
theorem localSplittingCocycle_of_mem_ker (i : I) (n : D i) (h : p n = 1) : dd p D ρ i n = inJ p D ρ (ρ i n) := by
  symm
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inr ⟨i, n, h, ?_⟩))
  simp
theorem localSplittingCocycle_one (i : I) : dd p D ρ i 1 = 0 := by
  have := localSplittingCocycle_mul (p := p) (ρ := ρ) i (1 : D i) 1
  simpa using this
section
variable [Module (IntGroupRing Γ) M] (f : J →ₗ[IntGroupRing Γ] M) (x : ∀ i, D i → M)
  (hx : ∀ i g h, x i (g * h) = x i g + o (p g) • x i h) (hn : ∀ i (n : D i), p n = 1 → x i n = f (ρ i n))
def Sp.lift : Sp p D ρ →ₗ[IntGroupRing Γ] M :=
  (SpR p D ρ).liftQ (f.coprod (Finsupp.linearCombination (IntGroupRing Γ) fun s : Σ i, D i => x s.1 s.2))
    (Submodule.span_le.2 (by
      rintro _ (⟨i, g, h, rfl⟩ | ⟨i, n, h, rfl⟩)
      · simp [hx]
      · simp [hn i n h]))
theorem Sp.splittingLift_inclusion (a) : Sp.lift f x hx hn (inJ p D ρ a) = f a :=
  (Submodule.liftQ_apply _ _ _).trans (by simp)
theorem Sp.splittingLift_localCocycle (i g) : Sp.lift f x hx hn (dd p D ρ i g) = x i g :=
  (Submodule.liftQ_apply _ _ _).trans (by simp)
end
theorem Sp.top (V : Submodule (IntGroupRing Γ) (Sp p D ρ)) (h1 : ∀ a, inJ p D ρ a ∈ V) (h2 : ∀ i g, dd p D ρ i g ∈ V)
    (z) : z ∈ V := by
  obtain ⟨⟨a, u⟩, rfl⟩ := (SpR p D ρ).mkQ_surjective z
  rw [show (a, u) = (a, 0) + (0, u) by simp, map_add]
  refine V.add_mem (h1 a) ?_
  induction u using Finsupp.induction_linear with
  | zero => exact V.zero_mem
  | add u v hu hv => rw [show ((0 : J), u + v) = (0, u) + (0, v) by simp, map_add]; exact V.add_mem hu hv
  | single s c =>
    rw [show ((0 : J), Finsupp.single s c) = c • (0, Finsupp.single s 1) by simp, map_smul]
    exact V.smul_mem c (h2 s.1 s.2)
theorem Sp.topA (V : AddSubgroup (Sp p D ρ)) (h1 : ∀ a, inJ p D ρ a ∈ V)
    (h2 : ∀ (γ : Γ) i g, o γ • dd p D ρ i g ∈ V) (z) : z ∈ V := by
  let V' : Submodule (IntGroupRing Γ) (Sp p D ρ) := mkSub (⨅ γ : Γ, V.comap (DistribSMul.toAddMonoidHom _ (o γ)))
    fun g a ha => AddSubgroup.mem_iInf.2 fun γ => by
      have := AddSubgroup.mem_iInf.1 ha (γ * g)
      change o γ • o g • a ∈ V
      rwa [o_smul_smul]
  have : z ∈ V' := Sp.top V' (fun a => AddSubgroup.mem_iInf.2 fun γ => by
    change o γ • _ ∈ V
    rw [← map_smul]; exact h1 _) (fun i g => AddSubgroup.mem_iInf.2 fun γ => h2 γ i g) z
  have := AddSubgroup.mem_iInf.1 this 1
  change o (1 : Γ) • z ∈ V at this
  rwa [o_one_smul] at this
theorem Sp.ext [Module (IntGroupRing Γ) M] {f g : Sp p D ρ →ₗ[IntGroupRing Γ] M} (h1 : ∀ a, f (inJ p D ρ a) = g (inJ p D ρ a))
    (h2 : ∀ i s, f (dd p D ρ i s) = g (dd p D ρ i s)) : f = g :=
  LinearMap.ext fun z => Sp.top (LinearMap.eqLocus f g) h1 h2 z
theorem Sp.extA {f g : Sp p D ρ →+ M} (h1 : ∀ a, f (inJ p D ρ a) = g (inJ p D ρ a))
    (h2 : ∀ (γ : Γ) i s, f (o γ • dd p D ρ i s) = g (o γ • dd p D ρ i s)) (z) : f z = g z :=
  Sp.topA (f.eqLocus g) h1 h2 z
theorem Sp.exists_addHom_from_splittingModule (f : J →+ M) (x : Γ → ∀ i, D i → M)
    (hx : ∀ γ i g h, x γ i (g * h) = x γ i g + x (γ * p g) i h)
    (hn : ∀ γ i (n : D i), p n = 1 → x γ i n = f (o γ • ρ i n)) :
    ∃ F : Sp p D ρ →+ M, (∀ a, F (inJ p D ρ a) = f a) ∧ ∀ γ i g, F (o γ • dd p D ρ i g) = x γ i g := by
  let X : ∀ i, D i → CoinducedModule₂ Γ M := fun i g γ => x γ i g
  have h1 : ∀ i g h, X i (g * h) = X i g + o (p g) • X i h := fun i g h => funext fun γ => by
    rw [CoinducedModule₂.add, CoinducedModule₂.smul]; exact hx γ i g h
  have h2 : ∀ i (n : D i), p n = 1 → X i n = CoinducedModule₂.of (Γ := Γ) f (ρ i n) := fun i n h =>
    funext fun γ => hn γ i n h
  refine ⟨CoinducedModule₂.ev.comp (Sp.lift (CoinducedModule₂.of f) X h1 h2).toAddMonoidHom, fun a => ?_, fun γ i g => ?_⟩
  · rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Sp.splittingLift_inclusion]
    exact congrArg f (o_one_smul a)
  · rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul, Sp.splittingLift_localCocycle]
    exact (CoinducedModule₂.smul γ (X i g) 1).trans (by rw [one_mul])
theorem mem_unitSplittingSubmodule_iff {U : Submodule (IntGroupRing Γ) J} {z} : z ∈ SpU p D ρ U ↔
    z ∈ U.map (inJ p D ρ) ⊔ Submodule.span (IntGroupRing Γ) {w | ∃ i g, w = dd p D ρ i g} := by
  constructor
  · rintro ⟨⟨a, u⟩, ⟨ha, -⟩, rfl⟩
    rw [show (a, u) = (a, 0) + (0, u) by simp, map_add]
    refine Submodule.add_mem_sup ⟨a, ha, rfl⟩ ?_
    clear ha
    induction u using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add u v hu hv =>
      rw [show ((0 : J), u + v) = (0, u) + (0, v) by simp, map_add]; exact Submodule.add_mem _ hu hv
    | single s c =>
      rw [show ((0 : J), Finsupp.single s c) = c • (0, Finsupp.single s 1) by simp, map_smul]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨s.1, s.2, rfl⟩)
  · refine fun h => (sup_le ?_ (Submodule.span_le.2 ?_) : _ ≤ SpU p D ρ U) h
    · rintro _ ⟨a, ha, rfl⟩; exact ⟨(a, 0), ⟨ha, trivial⟩, rfl⟩
    · rintro _ ⟨i, g, rfl⟩; exact ⟨(0, _), ⟨U.zero_mem, trivial⟩, rfl⟩
end
section
variable {X R T M : Type} [AddCommGroup X] [Module (IntGroupRing Γ) X] [AddCommGroup M] [Module (IntGroupRing Γ) M]
  {p : H →* Γ} {r : H → X} {c : R → H} [Fintype T] [Fintype R]
theorem globalSplittingCocycle_mul (g h : H) : dG p r (g * h) = dG p r g + o (p g) • dG p r h :=
  localSplittingCocycle_mul (D := fun _ : Unit => ⊤) () ⟨g, trivial⟩ ⟨h, trivial⟩
theorem bd_mul (g h : H) : bd p r c T (g * h) = bd p r c T g + o (p g) • bd p r c T h := by
  unfold bd
  rw [← map_smul, ← map_add, globalSplittingCocycle_mul]; simp
theorem bd_ker (n : H) (h : p n = 1) : bd p r c T n = bX p r c T (r n) :=
  congrArg (fun z => (SplittingRelationSubmodule p r c T).mkQ (z, 0)) (localSplittingCocycle_of_mem_ker (D := fun _ : Unit => ⊤) () ⟨n, trivial⟩ h)
theorem bd_c (j : R) : bd p r c T (c j) = (o (p (c j)) - 1) • bb p r c T (Sum.inr j) := by
  unfold bd bb
  rw [← map_smul]
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨j, ?_⟩)
  simp [← Pi.single_smul]
section
variable (f : X →ₗ[IntGroupRing Γ] M) (x : H → M) (α : T ⊕ R → M) (hx : ∀ g h, x (g * h) = x g + o (p g) • x h)
  (hn : ∀ n, p n = 1 → x n = f (r n)) (hc : ∀ j, x (c j) = (o (p (c j)) - 1) • α (Sum.inr j))
def BB.lift : BB p r c T →ₗ[IntGroupRing Γ] M :=
  (SplittingRelationSubmodule p r c T).liftQ ((Sp.lift f (fun _ g => x g) (fun _ g h => hx g h) fun _ n h => hn n h).coprod
    (Fintype.linearCombination (IntGroupRing Γ) α)) (Submodule.span_le.2 (by
      rintro _ ⟨j, rfl⟩
      simp [dG, Sp.splittingLift_localCocycle, hc]))
theorem BB.boundaryLift_inclusion (a) : BB.lift f x α hx hn hc (bX p r c T a) = f a :=
  (Submodule.liftQ_apply _ _ _).trans (by simp [Sp.splittingLift_inclusion])
theorem BB.lift_bd (g) : BB.lift f x α hx hn hc (bd p r c T g) = x g :=
  (Submodule.liftQ_apply _ _ _).trans (by simp [dG, Sp.splittingLift_localCocycle])
theorem BB.boundaryLift_generator (s) : BB.lift f x α hx hn hc (bb p r c T s) = α s :=
  (Submodule.liftQ_apply _ _ _).trans (by simp)
end
theorem BB.top (V : Submodule (IntGroupRing Γ) (BB p r c T)) (h0 : ∀ a, bX p r c T a ∈ V) (h1 : ∀ g, bd p r c T g ∈ V)
    (h2 : ∀ s, bb p r c T s ∈ V) (z) : z ∈ V := by
  obtain ⟨⟨a, u⟩, rfl⟩ := (SplittingRelationSubmodule p r c T).mkQ_surjective z
  rw [show (a, u) = (a, 0) + (0, u) by simp, map_add]
  refine V.add_mem (Sp.top (V.comap ((SplittingRelationSubmodule p r c T).mkQ ∘ₗ LinearMap.inl _ _ _)) h0 (fun _ g => h1 g) a) ?_
  rw [show ((0 : SpG p r), u) = ∑ s, u s • (0, Pi.single s 1) by
    ext1
    · simp [Prod.fst_sum]
    · rw [Prod.snd_sum]
      simp only [Prod.smul_snd, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single], map_sum]
  exact V.sum_mem fun s _ => by rw [map_smul]; exact V.smul_mem _ (h2 s)
theorem BB.ext {f g : BB p r c T →ₗ[IntGroupRing Γ] M} (h0 : ∀ a, f (bX p r c T a) = g (bX p r c T a))
    (h1 : ∀ s, f (bd p r c T s) = g (bd p r c T s)) (h2 : ∀ s, f (bb p r c T s) = g (bb p r c T s)) :
    f = g := LinearMap.ext fun z => BB.top (LinearMap.eqLocus f g) h0 h1 h2 z
end
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical
open TB9 TC9 WeilGroupLocal NumberField
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
section
variable {Γ H : Type} [Group Γ] [Group H] {X R : Type} [AddCommGroup X] [Module (IntGroupRing Γ) X] [Fintype R]
def RealPlaceRelations (γ : R → Γ) (T : Type) : Submodule (IntGroupRing Γ) (IntGroupRing Γ × (T ⊕ R → IntGroupRing Γ)) := Submodule.span _
  {x | ∃ j, x = (o (γ j) - 1, -Pi.single (Sum.inr j) (o (γ j) - 1))}
abbrev W0 (γ : R → Γ) (T : Type) : Type := (IntGroupRing Γ × (T ⊕ R → IntGroupRing Γ)) ⧸ RealPlaceRelations γ T
def vp (p : H →* Γ) (r : H → X) (c : R → H) (T : Type) [Fintype T] (γ : R → Γ) (h : ∀ j, p (c j) = γ j) :
    BB p r c T →ₗ[IntGroupRing Γ] W0 γ T :=
  BB.lift 0 (fun g => (RealPlaceRelations γ T).mkQ (o (p g) - 1, 0)) (fun s => (RealPlaceRelations γ T).mkQ (0, Pi.single s 1))
    (fun a b => by rw [← map_smul, ← map_add]; simp [mul_sub])
    (fun n hn => by rw [hn, map_one, sub_self]; exact map_zero _)
    fun j => by
      rw [← map_smul, h]
      refine (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨j, ?_⟩)
      simp [← Pi.single_smul]
end
namespace T
def SplittingQuotientExistence : Prop := ∀ (Γ H : Type) [Group Γ] [Group H] [Fintype Γ] (X R T : Type) [AddCommGroup X]
  [Module (IntGroupRing Γ) X] [Fintype R] [Fintype T] (p : H →* Γ) (r : H → X) (c : R → H) (γ : R → Γ)
  (h : ∀ j, p (c j) = γ j), Function.Surjective p → Eqv p ⊤ r → (∀ j, c j * c j = 1) →
  (∀ j, γ j ≠ 1) → Function.Injective (bX p r c T) ∧ Function.Exact (bX p r c T) (vp p r c T γ h)
def FinHom : Prop := ∀ (K : Fld) (B : Finset ℕ) (A : Type) [AddCommGroup A] [Finite A],
  FiniteDimensional ℚ K → {f : Gal K → A | (∀ g h, f (g * h) = f g + f h) ∧
    (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal K, (g : G) ∈ Gal N → f g = 0) ∧
    ∀ P : Ideal AlgebraicIntegers₂, P.IsMaximal → Off B P → ∀ g : Gal K, (g : G) ∈ Ine P → f g = 0}.Finite
def RecipNeg : Prop := ∀ (F : Fld) [NumberField F] (c : InfinitePlace F → Gal F) (A : Type)
  [AddCommGroup A] (f : Gal F → A), IsTotallyRealNumberField₃ F → (∀ v, IsConjAt F v (c v)) → (∀ a : A, 2 • a = 0) →
  (∀ g h, f (g * h) = f g + f h) →
  (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal F, (g : G) ∈ Gal N → f g = 0) →
  (∀ P : Ideal AlgebraicIntegers₂, P.IsMaximal → (∀ g : Gal F, (g : G) ∈ Dec P → f g = 0) ∨
    (∀ g : Gal F, (g : G) ∈ Ine P → f g = 0) ∨ TC9.loc F P ≤ Gal (cyc 4)) → ∑ v, f (c v) = 0
end T
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace SplittingModuleAugmentation₂
variable {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {X : Type} [AddCommGroup X] [Module (IntGroupRing Γ) X]
  {p : H →* Γ} {r : H → X}
def sec (hp : Function.Surjective p) (γ : Γ) : H := (hp γ).choose
theorem p_sec (hp : Function.Surjective p) (γ : Γ) : p (sec hp γ) = γ := (hp γ).choose_spec
def aug : SpG p r →ₗ[IntGroupRing Γ] IntGroupRing Γ :=
  Sp.lift 0 (fun _ g => o (p g) - 1)
    (fun _ g h => by simp only [Subgroup.coe_mul, map_mul, smul_eq_mul, mul_sub, mul_one]; abel)
    (fun _ n h => by simp [h])
theorem augmentation_splittingInclusion (a : X) : aug (p := p) (r := r) (inJ p _ _ a) = 0 := Sp.splittingLift_inclusion _ _ _ _ a
theorem augmentation_globalSplittingCocycle (g : H) : aug (dG p r g) = o (p g) - 1 := by unfold dG; exact Sp.splittingLift_localCocycle _ _ _ _ _ _
def mu (hp : Function.Surjective p) : IntGroupRing Γ →+ SpG p r :=
  AddMonoidHom.mk' (fun l => ∑ γ : Γ, l.coeff γ • dG p r (sec hp γ)) fun a b => by
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
theorem mu_o (hp : Function.Surjective p) (γ : Γ) : mu (r := r) hp (o γ) = dG p r (sec hp γ) := by
  simp [mu, o, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
theorem smul_globalCocycle_eq_section_difference (hp : Function.Surjective p) (γ : Γ) (g : H) :
    o γ • dG p r g = dG p r (sec hp (γ * p g)) - dG p r (sec hp γ) +
      inJ p _ _ (o (γ * p g) • r ((sec hp (γ * p g))⁻¹ * sec hp γ * g)) := by
  have hn : p ((sec hp (γ * p g))⁻¹ * sec hp γ * g) = 1 := by simp [p_sec]
  have h1 := globalSplittingCocycle_mul (p := p) (r := r) (sec hp γ) g
  have h2 := globalSplittingCocycle_mul (p := p) (r := r) (sec hp (γ * p g)) ((sec hp (γ * p g))⁻¹ * sec hp γ * g)
  have h3 : dG p r ((sec hp (γ * p g))⁻¹ * sec hp γ * g) = inJ p _ _ (r ((sec hp (γ * p g))⁻¹ * sec hp γ * g)) :=
    localSplittingCocycle_of_mem_ker (D := fun _ : Unit => ⊤) () ⟨_, trivial⟩ hn
  have e : sec hp (γ * p g) * ((sec hp (γ * p g))⁻¹ * sec hp γ * g) = sec hp γ * g := by group
  rw [e, p_sec] at h2
  rw [p_sec] at h1
  rw [map_smul, ← h3]
  rw [h1] at h2
  rw [← sub_eq_zero]; rw [← sub_eq_zero] at h2; rw [← h2]; abel
theorem sub_mu (hp : Function.Surjective p) (hr : Eqv p ⊤ r) (s : SpG p r) :
    s - mu hp (aug s) ∈ LinearMap.range (inJ p (fun _ : Unit => ⊤) fun _ => r) := by
  let V : AddSubgroup (SpG p r) := (LinearMap.range (inJ p (fun _ : Unit => ⊤) fun _ => r)).toAddSubgroup.comap
    (AddMonoidHom.id (SpG p r) - (mu hp).comp (aug (p := p) (r := r)).toAddMonoidHom)
  refine Sp.topA V (fun a => ?_) (fun γ i g => ?_) s
  · simp only [V, AddSubgroup.mem_comap, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
      AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Submodule.mem_toAddSubgroup]
    rw [augmentation_splittingInclusion, map_zero, sub_zero]; exact ⟨a, rfl⟩
  · simp only [V, AddSubgroup.mem_comap, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
      AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Submodule.mem_toAddSubgroup]
    have : aug (o γ • dd p (fun _ : Unit => ⊤) (fun _ => r) i g) = o (γ * p g) - o γ := by
      rw [map_smul]; change o γ • aug (dG p r g) = _; rw [augmentation_globalSplittingCocycle, smul_eq_mul, mul_sub, mul_one, map_mul]
    rw [this, map_sub, mu_o, mu_o]
    change o γ • dG p r g - _ ∈ _
    rw [smul_globalCocycle_eq_section_difference hp γ g]
    simp only [add_sub_cancel_left]
    exact ⟨_, rfl⟩
section
variable {R T : Type} [Fintype R] [Fintype T] {c : R → H} {γ : R → Γ}
theorem boundaryToRealPlaceQuotient_mkQ (h : ∀ j, p (c j) = γ j) (s : SpG p r) (u : T ⊕ R → IntGroupRing Γ) :
    vp p r c T γ h ((SplittingRelationSubmodule p r c T).mkQ (s, u)) = (RealPlaceRelations γ T).mkQ (aug s, u) := by
  have e : vp p r c T γ h ∘ₗ (SplittingRelationSubmodule p r c T).mkQ = (RealPlaceRelations γ T).mkQ ∘ₗ aug.prodMap LinearMap.id := by
    refine LinearMap.prod_ext ?_ ?_
    · refine Sp.ext (fun a => ?_) (fun i g => ?_)
      · change vp p r c T γ h (bX p r c T a) = (RealPlaceRelations γ T).mkQ (aug (inJ p (fun _ : Unit => ⊤) (fun _ => r) a), 0)
        simp only [vp, BB.boundaryLift_inclusion, augmentation_splittingInclusion, LinearMap.zero_apply]
        rw [Prod.mk_zero_zero, map_zero]
      · change vp p r c T γ h (bd p r c T g.1) = (RealPlaceRelations γ T).mkQ (aug (dG p r g.1), 0)
        simp only [vp, BB.lift_bd, augmentation_globalSplittingCocycle]
    · refine LinearMap.pi_ext' fun s => LinearMap.ext_ring ?_
      have hb : bb p r c T s = (SplittingRelationSubmodule p r c T).mkQ (0, Pi.single s 1) := rfl
      simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.coe_single, LinearMap.prodMap_apply,
        map_zero, LinearMap.id_apply, ← hb, vp, BB.boundaryLift_generator]
  exact LinearMap.congr_fun e (s, u)
def th (hp : Function.Surjective p) : IntGroupRing Γ × (T ⊕ R → IntGroupRing Γ) →+ BB p r c T :=
  (SplittingRelationSubmodule p r c T).mkQ.toAddMonoidHom.comp ((mu hp).prodMap (AddMonoidHom.id _))
theorem theta_on_relations (hp : Function.Surjective p) (h : ∀ j, p (c j) = γ j) :
    ∀ w ∈ RealPlaceRelations γ T, th (r := r) (c := c) hp w ∈ LinearMap.range (bX p r c T) := by
  let K : Submodule (IntGroupRing Γ) (IntGroupRing Γ × (T ⊕ R → IntGroupRing Γ)) :=
    { carrier := {w | ∀ b : IntGroupRing Γ, th (r := r) (c := c) hp (b • w) ∈ LinearMap.range (bX p r c T)}
      add_mem' := fun {w w'} hw hw' b => by
        rw [smul_add, map_add]; exact Submodule.add_mem _ (hw b) (hw' b)
      zero_mem' := fun b => by rw [smul_zero, map_zero]; exact Submodule.zero_mem _
      smul_mem' := fun a w hw b => by
        change th hp (b • a • w) ∈ _
        rw [smul_smul]; exact hw (b * a) }
  have hK : RealPlaceRelations γ T ≤ K := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩ b
    induction b using IntGroupRing.ind with
    | h1 δ =>
      have hg : (SplittingRelationSubmodule p r c T).mkQ (dG p r (c j), -Pi.single (Sum.inr j) (o (p (c j)) - 1)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨j, rfl⟩)
      have e1 : mu hp (o δ * (o (γ j) - 1)) = o δ • dG p r (c j) -
          inJ p _ _ (o (δ * p (c j)) • r ((sec hp (δ * p (c j)))⁻¹ * sec hp δ * c j)) := by
        rw [smul_globalCocycle_eq_section_difference hp δ (c j), h j, mul_sub, mul_one, ← map_mul, map_sub, mu_o, mu_o]; abel
      change (SplittingRelationSubmodule p r c T).mkQ (mu hp (o δ * (o (γ j) - 1)), o δ • -Pi.single (Sum.inr j) (o (γ j) - 1)) ∈ _
      rw [e1, show ((o δ • dG p r (c j) - inJ p _ _ (o (δ * p (c j)) •
          r ((sec hp (δ * p (c j)))⁻¹ * sec hp δ * c j)), o δ • -Pi.single (Sum.inr j) (o (γ j) - 1)) :
          SpG p r × (T ⊕ R → IntGroupRing Γ)) = o δ • (dG p r (c j), -Pi.single (Sum.inr j) (o (p (c j)) - 1)) -
          (inJ p _ _ (o (δ * p (c j)) • r ((sec hp (δ * p (c j)))⁻¹ * sec hp δ * c j)), 0) from
          Prod.ext (by simp) (by simp [h j]), map_sub, map_smul, hg, smul_zero, zero_sub]
      exact Submodule.neg_mem _ ⟨_, rfl⟩
    | h2 a b ha hb => rw [add_smul, map_add]; exact Submodule.add_mem _ ha hb
    | h3 n a ha => rw [smul_assoc, map_zsmul]; exact Submodule.smul_of_tower_mem _ n ha
  intro w hw
  have := hK hw 1
  rwa [one_smul] at this
def xc (hp : Function.Surjective p) (r : H → X) (g : H) : CoinducedModule₂ Γ X := fun δ => r (sec hp δ * g * (sec hp (δ * p g))⁻¹)
def bt (hp : Function.Surjective p) (r : H → X) (c : R → H) (γ : R → Γ) (j : R) : CoinducedModule₂ Γ X := fun δ =>
  if Fintype.equivFin Γ δ < Fintype.equivFin Γ (δ * γ j) then 0 else xc hp r (c j) (δ * γ j)
theorem realPlace_cochain_eq_sub_one_smul (hp : Function.Surjective p) (hr : Eqv p ⊤ r) (h : ∀ j, p (c j) = γ j)
    (hc : ∀ j, c j * c j = 1) (hγ : ∀ j, γ j ≠ 1) (j : R) :
    xc hp r (c j) = (o (p (c j)) - 1) • bt hp r c γ j := by
  have r1 : r 1 = 0 := by
    have := hr.1 1 trivial 1 trivial (map_one p) (map_one p)
    rw [mul_one] at this; exact left_eq_add.1 this
  have hb2 : γ j * γ j = 1 := by rw [← h j, ← map_mul, hc j, map_one]
  have anti : ∀ δ, xc hp r (c j) δ + xc hp r (c j) (δ * γ j) = 0 := fun δ => by
    simp only [xc, h j]
    rw [mul_assoc δ, hb2, mul_one, ← hr.1 _ trivial _ trivial (by simp [p_sec, h j]) (by simp only [map_mul, map_inv, p_sec, h j]; rw [mul_assoc δ (γ j) (γ j), hb2, mul_one, mul_inv_cancel])]
    rw [show sec hp δ * c j * (sec hp (δ * γ j))⁻¹ * (sec hp (δ * γ j) * c j * (sec hp δ)⁻¹) =
      sec hp δ * (c j * c j) * (sec hp δ)⁻¹ by group, hc j, mul_one, mul_inv_cancel, r1]
  funext δ
  rw [sub_smul, one_smul]
  change _ = (o (p (c j)) • bt hp r c γ j) δ - bt hp r c γ j δ
  rw [CoinducedModule₂.smul, h j]
  have hne : Fintype.equivFin Γ δ ≠ Fintype.equivFin Γ (δ * γ j) := fun e =>
    hγ j (mul_eq_left.1 ((Fintype.equivFin Γ).injective e).symm)
  have hδ : δ * γ j * γ j = δ := by rw [mul_assoc, hb2, mul_one]
  by_cases hl : Fintype.equivFin Γ δ < Fintype.equivFin Γ (δ * γ j)
  · have : ¬ Fintype.equivFin Γ (δ * γ j) < Fintype.equivFin Γ δ := not_lt.2 hl.le
    simp only [bt, if_pos hl, hδ, if_neg this, sub_zero]
  · have : Fintype.equivFin Γ (δ * γ j) < Fintype.equivFin Γ δ := lt_of_le_of_ne (not_lt.1 hl) hne.symm
    simp only [bt, hδ, if_pos this, if_neg hl, zero_sub]
    exact eq_neg_of_add_eq_zero_left (anti δ)
theorem boundaryInclusion_injective (hp : Function.Surjective p) (hr : Eqv p ⊤ r) (h : ∀ j, p (c j) = γ j)
    (hc : ∀ j, c j * c j = 1) (hγ : ∀ j, γ j ≠ 1) : Function.Injective (bX p r c T) := by
  have hx : ∀ g g', xc hp r (g * g') = xc hp r g + o (p g) • xc hp r g' := fun g g' => funext fun δ => by
    rw [CoinducedModule₂.add, CoinducedModule₂.smul]
    simp only [xc]
    rw [← hr.1 _ trivial _ trivial (by simp [p_sec]) (by simp [p_sec, mul_assoc])]
    congr 1
    rw [map_mul, ← mul_assoc]; group
  have hn : ∀ n, p n = 1 → xc hp r n = CoinducedModule₂.of (Γ := Γ) (AddMonoidHom.id X) (r n) := fun n hn => funext fun δ => by
    change r _ = o δ • r n
    rw [hn, mul_one, hr.2 _ trivial n trivial hn, p_sec]
  let F := BB.lift (T := T) (CoinducedModule₂.of (Γ := Γ) (AddMonoidHom.id X)) (xc hp r)
    (Sum.elim (fun _ => 0) (bt hp r c γ)) hx hn (realPlace_cochain_eq_sub_one_smul hp hr h hc hγ)
  intro a b e
  have e2 := congrArg (fun z => F z 1) e
  have ha : F (bX p r c T a) = CoinducedModule₂.of (Γ := Γ) (AddMonoidHom.id X) a := BB.boundaryLift_inclusion _ _ _ _ _ _ a
  have hb' : F (bX p r c T b) = CoinducedModule₂.of (Γ := Γ) (AddMonoidHom.id X) b := BB.boundaryLift_inclusion _ _ _ _ _ _ b
  rw [ha, hb'] at e2
  change o (1 : Γ) • a = o (1 : Γ) • b at e2
  rwa [o_one_smul, o_one_smul] at e2
theorem mem_range_boundaryInclusion_of_quotient_zero (hp : Function.Surjective p) (hr : Eqv p ⊤ r) (h : ∀ j, p (c j) = γ j) (z : BB p r c T)
    (hz : vp p r c T γ h z = 0) : z ∈ LinearMap.range (bX p r c T) := by
  obtain ⟨⟨s, u⟩, rfl⟩ := (SplittingRelationSubmodule p r c T).mkQ_surjective z
  rw [boundaryToRealPlaceQuotient_mkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
  have h1 := theta_on_relations (r := r) hp h _ hz
  obtain ⟨a, ha⟩ := sub_mu hp hr s
  have : (SplittingRelationSubmodule p r c T).mkQ (s, u) = th hp (aug s, u) + bX p r c T a := by
    change _ = (SplittingRelationSubmodule p r c T).mkQ (mu hp (aug s), u) + (SplittingRelationSubmodule p r c T).mkQ (inJ p _ _ a, 0)
    rw [← map_add, Prod.mk_add_mk, ha, add_zero, add_sub_cancel]
  rw [this]
  exact Submodule.add_mem _ h1 ⟨a, rfl⟩
end
end SplittingModuleAugmentation₂
theorem existsBoundaryModule_holds : T.SplittingQuotientExistence := fun Γ H _ _ _ X R T _ _ _ _ p r c γ h hp hr hc hγ =>
  ⟨SplittingModuleAugmentation₂.boundaryInclusion_injective hp hr h hc hγ, fun z => ⟨fun hz => SplittingModuleAugmentation₂.mem_range_boundaryInclusion_of_quotient_zero hp hr h z hz, by
    rintro ⟨a, rfl⟩
    simp only [vp, BB.boundaryLift_inclusion, LinearMap.zero_apply]⟩⟩
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace SplittingModuleAugmentation₂
variable {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {J I : Type} [AddCommGroup J] [Module (IntGroupRing Γ) J]
  {p : H →* Γ} {D : I → Subgroup H} {ρ : I → H → J}
def sI (p : H →* Γ) (D : I → Subgroup H) (i : I) (γ : Γ) : Γ := (QuotientGroup.mk γ : Γ ⧸ (D i).map p).out
theorem cosetRep_inv_mul_mem_map_decomposition (i : I) (γ : Γ) : (sI p D i γ)⁻¹ * γ ∈ (D i).map p :=
  QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk γ : Γ ⧸ (D i).map p))
theorem cosetRep_mul_decomposition (i : I) (γ : Γ) {g : H} (hg : g ∈ D i) : sI p D i (γ * p g) = sI p D i γ := by
  unfold sI
  congr 1
  refine QuotientGroup.eq.2 ?_
  rw [show (γ * p g)⁻¹ * γ = (p g)⁻¹ by group]
  exact Subgroup.inv_mem _ (Subgroup.mem_map_of_mem p hg)
def tD (p : H →* Γ) (D : I → Subgroup H) (i : I) (γ : Γ) : D i :=
  ⟨(Subgroup.mem_map.1 (cosetRep_inv_mul_mem_map_decomposition (p := p) (D := D) i γ)).choose,
    (Subgroup.mem_map.1 (cosetRep_inv_mul_mem_map_decomposition (p := p) (D := D) i γ)).choose_spec.1⟩
theorem map_decompositionPart_eq_cosetRep_inv_mul (i : I) (γ : Γ) : p (tD p D i γ) = (sI p D i γ)⁻¹ * γ :=
  (Subgroup.mem_map.1 (cosetRep_inv_mul_mem_map_decomposition (p := p) (D := D) i γ)).choose_spec.2
theorem cosetRep_mul_map_decompositionPart (i : I) (γ : Γ) : sI p D i γ * p (tD p D i γ) = γ := by rw [map_decompositionPart_eq_cosetRep_inv_mul]; group
theorem smul_localCocycle_eq_decompositionPart_difference (i : I) (γ : Γ) (g : D i) :
    o γ • dd p D ρ i g = o (sI p D i γ) • (dd p D ρ i (tD p D i (γ * p g)) - dd p D ρ i (tD p D i γ)) +
      inJ p D ρ (o (sI p D i γ * p (tD p D i (γ * p g))) •
        ρ i ((tD p D i (γ * p g))⁻¹ * tD p D i γ * g : D i)) := by
  have hs := cosetRep_mul_decomposition (p := p) (D := D) i γ g.2
  have hn : p ((tD p D i (γ * p g))⁻¹ * tD p D i γ * g : D i) = 1 := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, map_decompositionPart_eq_cosetRep_inv_mul, hs]; group
  have h1 := localSplittingCocycle_mul (p := p) (ρ := ρ) i (tD p D i γ) g
  have h2 := localSplittingCocycle_mul (p := p) (ρ := ρ) i (tD p D i (γ * p g)) ((tD p D i (γ * p g))⁻¹ * tD p D i γ * g)
  have h3 := localSplittingCocycle_of_mem_ker (p := p) (ρ := ρ) i _ hn
  have e : tD p D i (γ * p g) * ((tD p D i (γ * p g))⁻¹ * tD p D i γ * g) = tD p D i γ * g := by group
  rw [e, h1, h3] at h2
  have e2 : o γ • dd p D ρ i g = o (sI p D i γ) • (o (p (tD p D i γ)) • dd p D ρ i g) := by
    rw [smul_smul, ← map_mul, cosetRep_mul_map_decompositionPart]
  rw [e2, eq_sub_of_add_eq' h2]
  simp only [map_smul, map_mul, mul_smul, smul_add, smul_sub]; abel
theorem ret (hρ : ∀ i, Eqv p (D i) (ρ i)) : ∃ F : Sp p D ρ →+ J, ∀ a, F (inJ p D ρ a) = a := by
  obtain ⟨F, hF, -⟩ := Sp.exists_addHom_from_splittingModule (p := p) (D := D) (ρ := ρ) (AddMonoidHom.id J)
    (fun γ i g => o (sI p D i γ) • ρ i (tD p D i γ * g * (tD p D i (γ * p g))⁻¹ : D i))
    (fun γ i g h => by
      have hg := cosetRep_mul_decomposition (p := p) (D := D) i γ g.2
      have e : γ * p ↑(g * h) = γ * p g * p h := by simp [mul_assoc]
      have hh := cosetRep_mul_decomposition (p := p) (D := D) i (γ * p g) h.2
      have q1 : p ↑(tD p D i γ * g * (tD p D i (γ * p g))⁻¹) = 1 := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, map_decompositionPart_eq_cosetRep_inv_mul, hg]; group
      have q2 : p ↑(tD p D i (γ * p g) * h * (tD p D i (γ * p g * p h))⁻¹) = 1 := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, map_decompositionPart_eq_cosetRep_inv_mul, hh]; group
      rw [e, hg, ← smul_add, ← (hρ i).1 _ (SetLike.coe_mem _) _ (SetLike.coe_mem _) q1 q2, ← Subgroup.coe_mul]
      congr 3; group)
    (fun γ i n hn => by
      simp only [AddMonoidHom.id_apply]
      rw [hn, mul_one, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, (hρ i).2 _ (tD p D i γ).2 _ n.2 hn,
        smul_smul, ← map_mul, cosetRep_mul_map_decompositionPart])
  exact ⟨F, hF⟩
section
variable [Fintype I]
def eps (p : H →* Γ) (D : I → Subgroup H) (ρ : I → H → J) (i : I) : Sp p D ρ →ₗ[IntGroupRing Γ] IntGroupRing Γ :=
  Sp.lift 0 (fun i' g => if i' = i then o (p g) - 1 else 0)
    (fun i' g h => by
      split_ifs
      · simp only [Subgroup.coe_mul, map_mul, smul_eq_mul, mul_sub, mul_one]; abel
      · simp)
    (fun i' n h => by simp [h])
theorem localAugmentation_splittingInclusion (i : I) (a : J) : eps p D ρ i (inJ p D ρ a) = 0 := Sp.splittingLift_inclusion _ _ _ _ a
theorem localAugmentation_localCocycle (i i' : I) (g : D i') : eps p D ρ i (dd p D ρ i' g) = if i' = i then o (p g) - 1 else 0 :=
  Sp.splittingLift_localCocycle _ _ _ _ i' g
def muI (p : H →* Γ) (D : I → Subgroup H) (ρ : I → H → J) (i : I) : IntGroupRing Γ →+ Sp p D ρ :=
  AddMonoidHom.mk' (fun l => ∑ γ : Γ, l.coeff γ • (o (sI p D i γ) • dd p D ρ i (tD p D i γ))) fun a b => by
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
theorem cosetAugmentationSection_of (i : I) (γ : Γ) : muI p D ρ i (o γ) = o (sI p D i γ) • dd p D ρ i (tD p D i γ) := by
  simp [muI, o, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
theorem sub_sum_augmentationSection_mem_range_inclusion (z : Sp p D ρ) :
    z - ∑ i, muI p D ρ i (eps p D ρ i z) ∈ LinearMap.range (inJ p D ρ) := by
  let V : AddSubgroup (Sp p D ρ) := (LinearMap.range (inJ p D ρ)).toAddSubgroup.comap
    (AddMonoidHom.id (Sp p D ρ) - ∑ i, (muI p D ρ i).comp (eps p D ρ i).toAddMonoidHom)
  have hV : ∀ z, z ∈ V ↔ z - ∑ i, muI p D ρ i (eps p D ρ i z) ∈ LinearMap.range (inJ p D ρ) := fun z => by
    simp only [V, AddSubgroup.mem_comap, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
      AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      Submodule.mem_toAddSubgroup]
  refine (hV z).1 (Sp.topA V (fun a => (hV _).2 ?_) (fun γ i g => (hV _).2 ?_) z)
  · simp only [localAugmentation_splittingInclusion, map_zero, Finset.sum_const_zero, sub_zero]; exact ⟨a, rfl⟩
  · have hs := cosetRep_mul_decomposition (p := p) (D := D) i γ g.2
    rw [Finset.sum_eq_single i (fun i' _ hi' => by rw [map_smul, localAugmentation_localCocycle, if_neg (Ne.symm hi'), smul_zero, map_zero])
      (fun h => absurd (Finset.mem_univ i) h)]
    rw [map_smul, localAugmentation_localCocycle, if_pos rfl, smul_eq_mul, mul_sub, mul_one, ← map_mul, map_sub, cosetAugmentationSection_of, cosetAugmentationSection_of, hs,
      ← smul_sub, smul_localCocycle_eq_decompositionPart_difference i γ g, add_sub_cancel_left]
    exact ⟨_, rfl⟩
theorem mem_range_inclusion_of_localAugmentation_zero {z : Sp p D ρ} (h : ∀ i, eps p D ρ i z = 0) : z ∈ LinearMap.range (inJ p D ρ) := by
  have := sub_sum_augmentationSection_mem_range_inclusion z
  simpa [h] using this
end
end SplittingModuleAugmentation₂
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace SplittingModuleAugmentation₂
variable {l : ℕ} {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {p : H →* Γ} {X J Kx Y T R : Type}
  [AddCommGroup X] [Module (IntGroupRing Γ) X] [AddCommGroup J] [Module (IntGroupRing Γ) J] [AddCommGroup Kx] [Module (IntGroupRing Γ) Kx]
  [MulAction Γ Y] [Fintype T] [Fintype R] {r : H → X} {Φ : J →ₗ[IntGroupRing Γ] X} {κ : Kx →ₗ[IntGroupRing Γ] J}
  {pr : Y → J →+ J} {U : Submodule (IntGroupRing Γ) J} {D : T → Subgroup H} {y : T → Y} {ρ : T → H → J} {c : R → H}
theorem splittingInclusion_injective (F : Form l p r Φ κ pr U D y ρ c) : Function.Injective (inJ p D ρ) := by
  obtain ⟨G, hG⟩ := ret (p := p) (D := D) (ρ := ρ) F.ρ_eqv
  exact fun a b e => by rw [← hG a, ← hG b, e]
theorem ρ_mem (F : Form l p r Φ κ pr U D y ρ c) (i : T) (n : D i) (hn : p n = 1) : ρ i n ∈ U := by
  have h1 := (F.ρ_range i (ρ i n)).2 ⟨n, n.2, hn, rfl⟩
  have h2 := F.full i 1 (ρ i n)
  rwa [one_smul, h1] at h2
def qU (F : Form l p r Φ κ pr U D y ρ c) : Sp p D ρ →ₗ[IntGroupRing Γ] J ⧸ U :=
  Sp.lift U.mkQ (fun _ _ => 0) (fun _ _ _ => by simp) fun i n hn => by
    rw [eq_comm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ρ_mem F i n hn
theorem unitSplittingSubmodule_le_ker_quotient (F : Form l p r Φ κ pr U D y ρ c) : SpU p D ρ U ≤ LinearMap.ker (qU F) := by
  intro z hz
  rw [mem_unitSplittingSubmodule_iff] at hz
  refine (sup_le ?_ (Submodule.span_le.2 ?_) : _ ≤ LinearMap.ker (qU F)) hz
  · rintro _ ⟨a, ha, rfl⟩
    rw [LinearMap.mem_ker, qU, Sp.splittingLift_inclusion, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ha
  · rintro _ ⟨i, g, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, qU, Sp.splittingLift_localCocycle]
theorem inclusion_mem_unitSplittingSubmodule_iff (F : Form l p r Φ κ pr U D y ρ c) (a : J) : inJ p D ρ a ∈ SpU p D ρ U ↔ a ∈ U := by
  refine ⟨fun h => ?_, fun h => Submodule.mem_map.2 ⟨(a, 0), ⟨h, trivial⟩, rfl⟩⟩
  have := unitSplittingSubmodule_le_ker_quotient F h
  rwa [LinearMap.mem_ker, qU, Sp.splittingLift_inclusion, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
theorem localCocycle_mem_unitSplittingSubmodule (i : T) (g : D i) : dd p D ρ i g ∈ SpU p D ρ U :=
  Submodule.mem_map.2 ⟨(0, _), ⟨U.zero_mem, trivial⟩, rfl⟩
theorem decomp (z : Sp p D ρ) : ∃ a, z - inJ p D ρ a ∈ SpU p D ρ U := by
  have : z ∈ LinearMap.range (inJ p D ρ) ⊔ SpU p D ρ U :=
    Sp.top _ (fun a => Submodule.mem_sup_left (LinearMap.mem_range_self _ a)) (fun i g => Submodule.mem_sup_right (localCocycle_mem_unitSplittingSubmodule i g)) z
  obtain ⟨_, ⟨a, rfl⟩, w, hw, e⟩ := Submodule.mem_sup.1 this
  exact ⟨a, by rw [← e, add_sub_cancel_left]; exact hw⟩
theorem tfC (F : Form l p r Φ κ pr U D y ρ c) (z : Sp p D ρ) (h : l • z ∈ SpU p D ρ U) : z ∈ SpU p D ρ U := by
  obtain ⟨a, ha⟩ := decomp (U := U) z
  have h2 : l • inJ p D ρ a ∈ SpU p D ρ U := by
    have := Submodule.sub_mem _ h (Submodule.smul_of_tower_mem _ l ha)
    rwa [smul_sub, sub_sub_cancel] at this
  rw [← map_nsmul, inclusion_mem_unitSplittingSubmodule_iff F] at h2
  have := (inclusion_mem_unitSplittingSubmodule_iff F a).2 (F.tfU a h2)
  simpa using Submodule.add_mem _ ha this
def piB (i : T) : BB p r c T →ₗ[IntGroupRing Γ] IntGroupRing Γ :=
  BB.lift 0 (fun _ => 0) (fun s => if s = Sum.inl i then 1 else 0) (fun _ _ => by simp) (fun _ _ => by simp)
    fun j => by simp
theorem boundaryCoordinate_differential_eq_neg_augmentation (d : Sp p D ρ →ₗ[IntGroupRing Γ] BB p r c T) (hd1 : ∀ a, d (inJ p D ρ a) = bX p r c T (Φ a))
    (hd2 : ∀ i g, d (dd p D ρ i g) = bd p r c T g - (o (p g) - 1) • bb p r c T (Sum.inl i)) (i : T) (z : Sp p D ρ) :
    piB i (d z) = -eps p D ρ i z := by
  have : piB (p := p) (r := r) (c := c) i ∘ₗ d = -eps p D ρ i := Sp.ext (fun a => by
    simp only [LinearMap.comp_apply, hd1, piB, BB.boundaryLift_inclusion, LinearMap.neg_apply, localAugmentation_splittingInclusion, neg_zero,
      LinearMap.zero_apply]) fun i' g => by
    simp only [LinearMap.comp_apply, hd2, piB, map_sub, map_smul, BB.lift_bd, BB.boundaryLift_generator, LinearMap.neg_apply, localAugmentation_localCocycle,
      Sum.inl.injEq]
    split_ifs <;> simp
  exact LinearMap.congr_fun this z
theorem ker_d (F : Form l p r Φ κ pr U D y ρ c) (d : Sp p D ρ →ₗ[IntGroupRing Γ] BB p r c T)
    (hd1 : ∀ a, d (inJ p D ρ a) = bX p r c T (Φ a))
    (hd2 : ∀ i g, d (dd p D ρ i g) = bd p r c T g - (o (p g) - 1) • bb p r c T (Sum.inl i)) (z : Sp p D ρ)
    (hz : d z = 0) : ∃ a, Φ a = 0 ∧ z = inJ p D ρ a := by
  obtain ⟨a, rfl⟩ := mem_range_inclusion_of_localAugmentation_zero (p := p) (D := D) (ρ := ρ) (z := z) fun i => by
    have := boundaryCoordinate_differential_eq_neg_augmentation d hd1 hd2 i z
    rwa [hz, map_zero, eq_comm, neg_eq_zero] at this
  refine ⟨a, ?_, rfl⟩
  rw [hd1] at hz
  exact boundaryInclusion_injective (γ := fun j => p (c j)) F.surj F.eqv (fun _ => rfl) F.c_sq F.c_ne (by rw [hz, map_zero])
end SplittingModuleAugmentation₂
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace SplittingModuleAugmentation₂
section
variable {Γ : Type} [Group Γ] [Fintype Γ]
def red (S : Subgroup Γ) : IntGroupRing Γ →+ IntGroupRing Γ :=
  AddMonoidHom.mk' (fun x => ∑ γ : Γ, x.coeff γ • o (QuotientGroup.mk γ : Γ ⧸ S).out) fun a b => by
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
theorem red_o (S : Subgroup Γ) (γ : Γ) : red S (o γ) = o (QuotientGroup.mk γ : Γ ⧸ S).out := by
  simp only [red, AddMonoidHom.mk'_apply]
  rw [Finset.sum_eq_single γ (fun b _ hb => by
    rw [show (o γ).coeff b = 0 by simp [o, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Ne.symm hb], zero_smul]) (by simp)]
  rw [show (o γ).coeff γ = 1 by simp [o, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single], one_smul]
abbrev SubgroupAugmentationIdeal (S : Subgroup Γ) : Submodule (IntGroupRing Γ) (IntGroupRing Γ) := Submodule.span (IntGroupRing Γ) {x : IntGroupRing Γ | ∃ γ ∈ S, x = o γ - 1}
theorem sub_red (S : Subgroup Γ) (x : IntGroupRing Γ) : x - red S x ∈ SubgroupAugmentationIdeal S := by
  induction x using IntGroupRing.ind with
  | h1 γ =>
    rw [red_o]
    have h : ((QuotientGroup.mk γ : Γ ⧸ S).out)⁻¹ * γ ∈ S := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    rw [show o γ - o (QuotientGroup.mk γ : Γ ⧸ S).out = o (QuotientGroup.mk γ : Γ ⧸ S).out *
      (o (((QuotientGroup.mk γ : Γ ⧸ S).out)⁻¹ * γ) - 1) by rw [mul_sub, ← map_mul, mul_inv_cancel_left, mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h, rfl⟩)
  | h2 a b ha hb => rw [map_add, add_sub_add_comm]; exact Submodule.add_mem _ ha hb
  | h3 n a ha => rw [map_zsmul, ← smul_sub]; exact Submodule.smul_of_tower_mem _ n ha
theorem red_IS (S : Subgroup Γ) {x : IntGroupRing Γ} (hx : x ∈ SubgroupAugmentationIdeal S) : red S x = 0 := by
  let K : Submodule (IntGroupRing Γ) (IntGroupRing Γ) :=
    { carrier := {x | ∀ a : IntGroupRing Γ, red S (a * x) = 0}
      add_mem' := fun {x x'} hx hx' a => by rw [mul_add, map_add, hx a, hx' a, add_zero]
      zero_mem' := fun a => by rw [mul_zero, map_zero]
      smul_mem' := fun b x hx a => by
        change red S (a * (b * x)) = 0
        rw [← mul_assoc]; exact hx (a * b) }
  have : SubgroupAugmentationIdeal S ≤ K := Submodule.span_le.2 (by
    rintro _ ⟨γ, hγ, rfl⟩ a
    induction a using IntGroupRing.ind with
    | h1 δ =>
      rw [mul_sub, mul_one, ← map_mul, map_sub, red_o, red_o,
        show (QuotientGroup.mk (δ * γ) : Γ ⧸ S) = QuotientGroup.mk δ from QuotientGroup.eq.2 (by simpa using hγ),
        sub_self]
    | h2 a b ha hb => rw [add_mul, map_add, ha, hb, add_zero]
    | h3 n a ha => rw [smul_mul_assoc, map_zsmul, ha, smul_zero])
  simpa using this hx 1
theorem mem_IS (S : Subgroup Γ) (x : IntGroupRing Γ) : x ∈ SubgroupAugmentationIdeal S ↔ red S x = 0 := by
  refine ⟨red_IS S, fun h => ?_⟩
  simpa [h] using sub_red S x
theorem permutationModule_eq_zero_of_nsmul_eq_zero {l : ℕ} (hl : l ≠ 0) (S : Subgroup Γ) (x : PermutationModule S) (h : l • x = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have h1 := (mem_IS S _).1 h
  rw [map_nsmul] at h1
  exact (mem_IS S x).2 (TateCohomologyVanishing.intGroupRing_eq_zero_of_nsmul_eq_zero hl _ h1)
end
theorem zp2 {A : Type} [Group A] {γ x : A} (h : γ * γ = 1) (hx : x ∈ Subgroup.zpowers γ) : x = 1 ∨ x = γ := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  have h2 : γ ^ (2 : ℤ) = 1 := by rw [zpow_two, h]
  rw [← Int.mul_ediv_add_emod k 2, zpow_add, zpow_mul, h2, one_zpow, one_mul]
  rcases Int.emod_two_eq_zero_or_one k with e | e <;> rw [e] <;> simp
section
variable {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {X : Type} [AddCommGroup X] [Module (IntGroupRing Γ) X]
  {p : H →* Γ} {r : H → X} {R T : Type} [Fintype R] [Fintype T] {c : R → H} {D : T → Subgroup H}
def PlaceStabilizer (p : H →* Γ) (D : T → Subgroup H) (c : R → H) : T ⊕ R → Subgroup Γ :=
  Sum.elim (fun i => (D i).map p) fun j => Subgroup.zpowers (p (c j))
abbrev GroupRingProdPermutationModule (p : H →* Γ) (D : T → Subgroup H) (c : R → H) : Type := IntGroupRing Γ × ∀ s : T ⊕ R, PermutationModule (PlaceStabilizer p D c s)
theorem kill (s : T ⊕ R) {δ : Γ} (hδ : δ ∈ PlaceStabilizer p D c s) :
    (o δ - 1) • (Pi.single s (Submodule.Quotient.mk 1) : ∀ s, PermutationModule (PlaceStabilizer p D c s)) = 0 := by
  have : (o δ - 1) • (Submodule.Quotient.mk 1 : PermutationModule (PlaceStabilizer p D c s)) = 0 := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨_, hδ, rfl⟩
  funext s'
  by_cases h : s' = s
  · subst h; simp only [Pi.smul_apply, Pi.single_eq_same, this, Pi.zero_apply]
  · simp only [Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero, Pi.zero_apply]
def om (D : T → Subgroup H) : BB p r c T →ₗ[IntGroupRing Γ] GroupRingProdPermutationModule p D c :=
  BB.lift 0 (fun g => (o (p g) - 1, 0)) (fun s => (1, -Pi.single s (Submodule.Quotient.mk 1)))
    (fun g h => by
      refine Prod.ext ?_ ?_
      · simp only [map_mul, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_sub, mul_one]; abel
      · simp)
    (fun n hn => by simp [hn])
    (fun j => by
      refine Prod.ext (by simp) ?_
      change (0 : ∀ s, PermutationModule (PlaceStabilizer p D c s)) = (o (p (c j)) - 1) • -Pi.single (Sum.inr j) (Submodule.Quotient.mk 1)
      rw [smul_neg, kill (Sum.inr j) (Subgroup.mem_zpowers _), neg_zero])
end
end SplittingModuleAugmentation₂
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace SplittingModuleAugmentation₂
section
variable {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {X : Type} [AddCommGroup X] [Module (IntGroupRing Γ) X]
  {p : H →* Γ} {r : H → X} {R T : Type} [Fintype R] [Fintype T] {c : R → H} {D : T → Subgroup H}
theorem mk_split (z : SpG p r) (u : T ⊕ R → IntGroupRing Γ) :
    (SplittingRelationSubmodule p r c T).mkQ (z, u) = (SplittingRelationSubmodule p r c T).mkQ (z, 0) + ∑ s, u s • bb p r c T s := by
  have : ((z, u) : SpG p r × (T ⊕ R → IntGroupRing Γ)) =
      (z, 0) + ∑ s, u s • ((0 : SpG p r), (Pi.single s 1 : T ⊕ R → IntGroupRing Γ)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · rw [Prod.snd_add, Prod.snd_sum]
      simp only [Prod.smul_snd, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single, zero_add]
  rw [this, map_add, map_sum]
  simp only [map_smul]; rfl
theorem omega_splittingElement (z : SpG p r) : om (c := c) (T := T) D ((SplittingRelationSubmodule p r c T).mkQ (z, 0)) = (aug z, 0) := by
  have : om (c := c) (T := T) D ∘ₗ (SplittingRelationSubmodule p r c T).mkQ ∘ₗ LinearMap.inl _ _ _ = LinearMap.inl _ _ _ ∘ₗ aug :=
    Sp.ext (fun a => by
      change om D (bX p r c T a) = (aug (inJ p (fun _ : Unit => ⊤) (fun _ => r) a), 0)
      simp only [om, BB.boundaryLift_inclusion, augmentation_splittingInclusion, LinearMap.zero_apply, Prod.mk_zero_zero]) fun i g => by
      change om D (bd p r c T g.1) = (aug (dG p r g.1), 0)
      simp only [om, BB.lift_bd, augmentation_globalSplittingCocycle]
  exact LinearMap.congr_fun this z
theorem omega_basisElement (s : T ⊕ R) : om (r := r) (c := c) D (bb p r c T s) = (1, -Pi.single s (Submodule.Quotient.mk 1)) :=
  BB.boundaryLift_generator _ _ _ _ _ _ s
theorem omega_cocycleElement (g : H) : om (r := r) (c := c) (T := T) D (bd p r c T g) = (o (p g) - 1, 0) :=
  BB.lift_bd _ _ _ _ _ _ g
theorem omega_fst (z : SpG p r) (u : T ⊕ R → IntGroupRing Γ) :
    (om (c := c) D ((SplittingRelationSubmodule p r c T).mkQ (z, u))).1 = aug z + ∑ s, u s := by
  rw [mk_split, map_add, omega_splittingElement, map_sum]
  simp [omega_basisElement, Prod.fst_sum]
theorem omega_snd (z : SpG p r) (u : T ⊕ R → IntGroupRing Γ) (s : T ⊕ R) :
    (om (c := c) D ((SplittingRelationSubmodule p r c T).mkQ (z, u))).2 s = -Submodule.Quotient.mk (u s) := by
  rw [mk_split, map_add, omega_splittingElement, map_sum]
  simp only [map_smul, omega_basisElement, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.add_apply,
    Pi.zero_apply, zero_add, Pi.smul_apply, Pi.neg_apply, smul_neg]
  rw [Finset.sum_eq_single s (fun b _ hb => by rw [Pi.single_eq_of_ne (Ne.symm hb), smul_zero, neg_zero])
    (by simp), Pi.single_eq_same, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
theorem th_o (hp : Function.Surjective p) (γ : Γ) (g : H) :
    th (r := r) (c := c) (T := T) hp (o γ * (o (p g) - 1), 0) = o γ • bd p r c T g -
      bX p r c T (o (γ * p g) • r ((sec hp (γ * p g))⁻¹ * sec hp γ * g)) := by
  change (SplittingRelationSubmodule p r c T).mkQ (mu hp (o γ * (o (p g) - 1)), 0) = _
  rw [mul_sub, mul_one, ← map_mul, map_sub, mu_o, mu_o,
    show dG p r (sec hp (γ * p g)) - dG p r (sec hp γ) = o γ • dG p r g -
      inJ p _ _ (o (γ * p g) • r ((sec hp (γ * p g))⁻¹ * sec hp γ * g)) by rw [smul_globalCocycle_eq_section_difference hp γ g]; abel,
    show ((o γ • dG p r g - inJ p _ _ (o (γ * p g) • r ((sec hp (γ * p g))⁻¹ * sec hp γ * g)),
      (0 : T ⊕ R → IntGroupRing Γ)) : SpG p r × (T ⊕ R → IntGroupRing Γ)) = o γ • (dG p r g, 0) -
      (inJ p _ _ (o (γ * p g) • r ((sec hp (γ * p g))⁻¹ * sec hp γ * g)), 0) from Prod.ext (by simp) (by simp),
    map_sub, map_smul]
  rfl
end
section
variable {l : ℕ} {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {p : H →* Γ} {X J Kx Y T R : Type}
  [AddCommGroup X] [Module (IntGroupRing Γ) X] [AddCommGroup J] [Module (IntGroupRing Γ) J] [AddCommGroup Kx] [Module (IntGroupRing Γ) Kx]
  [MulAction Γ Y] [Fintype T] [Fintype R] {r : H → X} {Φ : J →ₗ[IntGroupRing Γ] X} {κ : Kx →ₗ[IntGroupRing Γ] J}
  {pr : Y → J →+ J} {U : Submodule (IntGroupRing Γ) J} {D : T → Subgroup H} {y : T → Y} {ρ : T → H → J} {c : R → H}
  (F : Form l p r Φ κ pr U D y ρ c) {d : Sp p D ρ →ₗ[IntGroupRing Γ] BB p r c T}
  (hd1 : ∀ a, d (inJ p D ρ a) = bX p r c T (Φ a))
  (hd2 : ∀ i g, d (dd p D ρ i g) = bd p r c T g - (o (p g) - 1) • bb p r c T (Sum.inl i))
include F hd1 hd2
theorem boundaryInclusion_mem_range_differential (x : X) : bX p r c T x ∈ LinearMap.range d := by
  obtain ⟨a, rfl⟩ := F.Φ_surj x; exact ⟨inJ p D ρ a, hd1 a⟩
theorem rel_s (s : T ⊕ R) {δ : Γ} (hδ : δ ∈ PlaceStabilizer p D c s) :
    ∃ g, p g = δ ∧ bd p r c T g - (o δ - 1) • bb p r c T s ∈ LinearMap.range d := by
  rcases s with i | j
  · change δ ∈ (D i).map p at hδ
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 hδ
    exact ⟨g, rfl, ⟨dd p D ρ i ⟨g, hg⟩, hd2 i ⟨g, hg⟩⟩⟩
  · change δ ∈ Subgroup.zpowers (p (c j)) at hδ
    have h2 : p (c j) * p (c j) = 1 := by rw [← map_mul, F.c_sq j, map_one]
    rcases zp2 h2 hδ with rfl | rfl
    · refine ⟨1, map_one p, ?_⟩
      have : bd p r c T 1 = 0 := by have := bd_mul (p := p) (r := r) (c := c) (T := T) 1 1; simpa using this
      rw [this, map_one, sub_self, zero_smul, sub_zero]; exact Submodule.zero_mem _
    · exact ⟨c j, rfl, by rw [bd_c, sub_self]; exact Submodule.zero_mem _⟩
theorem genK (s : T ⊕ R) (x : IntGroupRing Γ) (hx : x ∈ SubgroupAugmentationIdeal (PlaceStabilizer p D c s)) :
    x • bb p r c T s - th (c := c) (T := T) F.surj (x, 0) ∈ LinearMap.range d := by
  have hadd : ∀ x x' : IntGroupRing Γ, th (r := r) (c := c) (T := T) F.surj (x, 0) + th F.surj (x', 0) = th F.surj (x + x', 0) :=
    fun x x' => by rw [← map_add, Prod.mk_add_mk, add_zero]
  let K : Submodule (IntGroupRing Γ) (IntGroupRing Γ) :=
    { carrier := {x | ∀ a : IntGroupRing Γ, (a * x) • bb p r c T s - th (r := r) (c := c) (T := T) F.surj (a * x, 0) ∈
        LinearMap.range d}
      add_mem' := fun {x x'} hx hx' a => by
        rw [mul_add, add_smul, ← hadd]
        convert Submodule.add_mem _ (hx a) (hx' a) using 1; abel
      zero_mem' := fun a => by
        rw [mul_zero, zero_smul, Prod.mk_zero_zero, map_zero, sub_zero]; exact Submodule.zero_mem _
      smul_mem' := fun b x hx a => by
        change ((a * (b * x)) • _ - th _ (a * (b * x), 0)) ∈ _
        rw [← mul_assoc]; exact hx (a * b) }
  have hK : SubgroupAugmentationIdeal (PlaceStabilizer p D c s) ≤ K := Submodule.span_le.2 (by
    rintro _ ⟨δ, hδ, rfl⟩ a
    induction a using IntGroupRing.ind with
    | h1 γ =>
      obtain ⟨g, rfl, hrel⟩ := rel_s F hd1 hd2 s hδ
      rw [th_o, show (o γ * (o (p g) - 1)) • bb p r c T s - (o γ • bd p r c T g -
          bX p r c T (o (γ * p g) • r ((sec F.surj (γ * p g))⁻¹ * sec F.surj γ * g))) =
          -(o γ • (bd p r c T g - (o (p g) - 1) • bb p r c T s)) +
          bX p r c T (o (γ * p g) • r ((sec F.surj (γ * p g))⁻¹ * sec F.surj γ * g)) by rw [mul_smul, smul_sub]; abel]
      exact Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.smul_mem _ _ hrel)) (boundaryInclusion_mem_range_differential F hd1 hd2 _)
    | h2 a b ha hb =>
      rw [add_mul, add_smul, ← hadd]
      convert Submodule.add_mem _ ha hb using 1; abel
    | h3 n a ha =>
      rw [smul_mul_assoc, smul_assoc, show ((n • (a * (o δ - 1)), (0 : T ⊕ R → IntGroupRing Γ)) : IntGroupRing Γ × (T ⊕ R → IntGroupRing Γ)) =
        n • (a * (o δ - 1), 0) from Prod.ext rfl (by simp), map_zsmul, ← smul_sub]
      exact Submodule.smul_of_tower_mem _ n ha)
  simpa using hK hx 1
theorem omega_aux_value : om (r := r) (c := c) D ∘ₗ d = 0 := Sp.ext (fun a => by
    simp only [LinearMap.comp_apply, hd1, om, BB.boundaryLift_inclusion, LinearMap.zero_apply]) fun i g => by
  simp only [LinearMap.comp_apply, hd2, map_sub, map_smul, omega_basisElement, omega_cocycleElement, LinearMap.zero_apply]
  refine Prod.ext ?_ ?_
  · simp
  · change (0 : ∀ s, PermutationModule (PlaceStabilizer p D c s)) - (o (p g) - 1) •
      -(Pi.single (Sum.inl i) (Submodule.Quotient.mk 1) : ∀ s, PermutationModule (PlaceStabilizer p D c s)) = 0
    rw [smul_neg, kill (Sum.inl i) (Subgroup.mem_map_of_mem p g.2), neg_zero, sub_zero]
theorem mem_range_differential_of_permutationMap_zero (b : BB p r c T) (hb : om D b = 0) : b ∈ LinearMap.range d := by
  obtain ⟨⟨z, u⟩, rfl⟩ := (SplittingRelationSubmodule p r c T).mkQ_surjective b
  have h1 : aug z + ∑ s, u s = 0 := by rw [← omega_fst (D := D), hb]; rfl
  have h2 : ∀ s, u s ∈ SubgroupAugmentationIdeal (PlaceStabilizer p D c s) := fun s => by
    have := omega_snd (c := c) (D := D) z u s
    rw [hb, Prod.snd_zero, Pi.zero_apply, eq_comm, neg_eq_zero, Submodule.Quotient.mk_eq_zero] at this
    exact this
  obtain ⟨a, ha⟩ := sub_mu F.surj F.eqv z
  have e0 : (SplittingRelationSubmodule p r c T).mkQ (z, 0) = bX p r c T a + th (c := c) (T := T) F.surj (aug z, 0) := by
    change _ = (SplittingRelationSubmodule p r c T).mkQ (inJ p _ _ a, 0) + (SplittingRelationSubmodule p r c T).mkQ (mu F.surj (aug z), 0)
    rw [← map_add, Prod.mk_add_mk, add_zero, ha, sub_add_cancel]
  have e1 : ∑ s, th (r := r) (c := c) (T := T) F.surj (u s, 0) = th F.surj (∑ s, u s, 0) := by
    rw [← map_sum]; congr 1; exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  have e2 : ∑ s, u s = -aug z := eq_neg_iff_add_eq_zero.2 (by rw [add_comm]; exact h1)
  have e : (SplittingRelationSubmodule p r c T).mkQ (z, u) = bX p r c T a +
      ∑ s, (u s • bb p r c T s - th (r := r) (c := c) (T := T) F.surj (u s, 0)) := by
    rw [mk_split, Finset.sum_sub_distrib, e1, e2, e0,
      show ((-aug z, (0 : T ⊕ R → IntGroupRing Γ)) : IntGroupRing Γ × (T ⊕ R → IntGroupRing Γ)) = -(aug z, 0) from Prod.ext rfl (by simp),
      map_neg]
    abel
  rw [e]
  exact Submodule.add_mem _ (boundaryInclusion_mem_range_differential F hd1 hd2 a) (Submodule.sum_mem _ fun s _ => genK F hd1 hd2 s _ (h2 s))
theorem tfB (b : BB p r c T) (h : l • b ∈ LinearMap.range d) : b ∈ LinearMap.range d := by
  obtain ⟨z, hz⟩ := h
  have hl : l ≠ 0 := F.prime.ne_zero
  have h0 : l • om (r := r) (c := c) D b = 0 := by
    rw [← map_nsmul, ← hz, ← LinearMap.comp_apply, omega_aux_value F hd1 hd2, LinearMap.zero_apply]
  refine mem_range_differential_of_permutationMap_zero F hd1 hd2 b (Prod.ext (TateCohomologyVanishing.intGroupRing_eq_zero_of_nsmul_eq_zero hl _ (by simpa using congrArg Prod.fst h0)) (funext fun s =>
    permutationModule_eq_zero_of_nsmul_eq_zero hl _ _ ?_))
  have := congrArg (fun w => w.2 s) h0
  simpa using this
end
end SplittingModuleAugmentation₂
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace SplittingModuleAugmentation₂
section
variable {Γ : Type} [Group Γ] {σ : Type} [Fintype σ]
  {M : σ → Type} [∀ s, AddCommGroup (M s)] [∀ s, Module (IntGroupRing Γ) (M s)]
def prF (M : σ → Type) [∀ s, AddCommGroup (M s)] [∀ s, Module (IntGroupRing Γ) (M s)] (F : Finset σ) :
    (∀ s, M s) →ₗ[IntGroupRing Γ] (∀ s, M s) :=
  LinearMap.pi fun s => if s ∈ F then LinearMap.proj s else 0
theorem finsetProjection_apply (F : Finset σ) (v : ∀ s, M s) (s : σ) : prF (Γ := Γ) M F v s = if s ∈ F then v s else 0 := by
  simp only [prF, LinearMap.pi_apply]; split_ifs <;> simp
theorem mem_range_finsetProjection (F : Finset σ) (v : ∀ s, M s) : v ∈ LinearMap.range (prF (Γ := Γ) M F) ↔ ∀ s ∉ F, v s = 0 := by
  constructor
  · rintro ⟨w, rfl⟩ s hs; rw [finsetProjection_apply, if_neg hs]
  · intro h; refine ⟨v, funext fun s => ?_⟩
    rw [finsetProjection_apply]; split_ifs with hs
    · rfl
    · exact (h s hs).symm
theorem hpi [∀ s, Module.Finite (IntGroupRing Γ) (M s)] {h : ModuleCat.{0} (IntGroupRing Γ) → ℤ} (hh : Add h) :
    h (ModuleCat.of _ (∀ s, M s)) = ∑ s, h (ModuleCat.of _ (M s)) := by
  have key : ∀ F : Finset σ, h (ModuleCat.of _ (LinearMap.range (prF (Γ := Γ) M F))) =
      ∑ s ∈ F, h (ModuleCat.of _ (M s)) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      have : Subsingleton (LinearMap.range (prF (Γ := Γ) M ∅)) := ⟨fun a b => Subtype.ext (by
        have ha := (mem_range_finsetProjection _ _).1 a.2; have hb := (mem_range_finsetProjection _ _).1 b.2
        funext s; rw [ha s (Finset.notMem_empty s), hb s (Finset.notMem_empty s)])⟩
      rw [Finset.sum_empty]; exact hh.2 _ inferInstance
    | insert a F ha ih =>
      have hle : LinearMap.range (prF (Γ := Γ) M F) ≤ LinearMap.range (prF M (insert a F)) := fun v hv =>
        (mem_range_finsetProjection _ _).2 fun s hs => (mem_range_finsetProjection _ _).1 hv s fun h' => hs (Finset.mem_insert_of_mem h')
      rw [Finset.sum_insert ha, ← ih, add_comm]
      refine hh.1 (ModuleCat.of _ (LinearMap.range (prF (Γ := Γ) M F)))
        (ModuleCat.of _ (LinearMap.range (prF (Γ := Γ) M (insert a F)))) (ModuleCat.of _ (M a))
        (Submodule.inclusion hle) ((LinearMap.proj a).comp (Submodule.subtype _)) inferInstance
        (Submodule.inclusion_injective hle) (fun v => ?_) (fun m => ?_)
      · constructor
        · intro hv
          refine ⟨⟨v.1, (mem_range_finsetProjection _ _).2 fun s hs => ?_⟩, rfl⟩
          by_cases e : s = a
          · subst e; exact hv
          · exact (mem_range_finsetProjection _ _).1 v.2 s fun h' => hs ((Finset.mem_insert.1 h').resolve_left e)
        · rintro ⟨w, rfl⟩
          exact (mem_range_finsetProjection _ _).1 w.2 a ha
      · refine ⟨⟨Pi.single a m, (mem_range_finsetProjection _ _).2 fun s hs => ?_⟩, ?_⟩
        · rw [Pi.single_eq_of_ne fun e => hs (by subst e; exact Finset.mem_insert_self _ _)]
        · simp
  have htop : LinearMap.range (prF (Γ := Γ) M Finset.univ) = ⊤ :=
    eq_top_iff.2 fun v _ => (mem_range_finsetProjection _ _).2 fun s hs => absurd (Finset.mem_univ s) hs
  rw [← key]
  exact (GroupRingTracePairing.add_iso hh ((LinearEquiv.ofEq _ _ htop).trans (LinearEquiv.ofTop ⊤ rfl))).symm
end
end SplittingModuleAugmentation₂
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace SplittingModuleAugmentation₂
section
variable {l : ℕ} {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {p : H →* Γ} {X J Kx Y T R : Type}
  [AddCommGroup X] [Module (IntGroupRing Γ) X] [AddCommGroup J] [Module (IntGroupRing Γ) J] [AddCommGroup Kx] [Module (IntGroupRing Γ) Kx]
  [MulAction Γ Y] [Fintype T] [Fintype R] {r : H → X} {Φ : J →ₗ[IntGroupRing Γ] X} {κ : Kx →ₗ[IntGroupRing Γ] J}
  {pr : Y → J →+ J} {U : Submodule (IntGroupRing Γ) J} {D : T → Subgroup H} {y : T → Y} {ρ : T → H → J} {c : R → H}
  (F : Form l p r Φ κ pr U D y ρ c) {d : Sp p D ρ →ₗ[IntGroupRing Γ] BB p r c T}
  (hd1 : ∀ a, d (inJ p D ρ a) = bX p r c T (Φ a))
  (hd2 : ∀ i g, d (dd p D ρ i g) = bd p r c T g - (o (p g) - 1) • bb p r c T (Sum.inl i))
include F hd1 hd2
theorem bXΦ_mem (u : J) (hu : u ∈ U) : bX p r c T (Φ u) ∈ (SpU p D ρ U).map d :=
  hd1 u ▸ Submodule.mem_map_of_mem ((inclusion_mem_unitSplittingSubmodule_iff F u).2 hu)
theorem fgQ : Module.Finite (IntGroupRing Γ) (BB p r c T ⧸ (SpU p D ρ U).map d) := by
  have := F.fin
  let N := (SpU p D ρ U).map d
  let rep : X ⧸ U.map Φ → X := fun q => (Submodule.mkQ_surjective _ q).choose
  have hrep : ∀ q, Submodule.Quotient.mk (rep q) = q := fun q => (Submodule.mkQ_surjective _ q).choose_spec
  let f : (X ⧸ U.map Φ) ⊕ (T ⊕ R) ⊕ Γ → BB p r c T ⧸ N :=
    Sum.elim (fun q => N.mkQ (bX p r c T (rep q)))
      (Sum.elim (fun s => N.mkQ (bb p r c T s)) fun γ => N.mkQ (bd p r c T (sec F.surj γ)))
  let V := (Submodule.span (IntGroupRing Γ) (Set.range f)).comap N.mkQ
  have hX : ∀ a, bX p r c T a ∈ V := fun a => by
    have e : N.mkQ (bX p r c T a) = f (Sum.inl (Submodule.Quotient.mk a)) := by
      refine (Submodule.Quotient.eq N).2 ?_
      obtain ⟨u, hu, hΦ⟩ := Submodule.mem_map.1 ((Submodule.Quotient.eq _).1 (hrep (Submodule.Quotient.mk a)))
      rw [← map_sub, ← neg_sub, ← hΦ, map_neg]
      exact Submodule.neg_mem _ (bXΦ_mem F hd1 hd2 u hu)
    show N.mkQ (bX p r c T a) ∈ Submodule.span (IntGroupRing Γ) (Set.range f)
    rw [e]; exact Submodule.subset_span ⟨_, rfl⟩
  have hV : ∀ b, b ∈ V := BB.top V hX (fun g => by
      have e : bd p r c T g = bd p r c T (sec F.surj (p g)) + o (p g) • bX p r c T (r ((sec F.surj (p g))⁻¹ * g)) := by
        have e1 := bd_mul (p := p) (r := r) (c := c) (T := T) (sec F.surj (p g)) ((sec F.surj (p g))⁻¹ * g)
        rw [mul_inv_cancel_left, p_sec, bd_ker ((sec F.surj (p g))⁻¹ * g) (by simp [p_sec])] at e1
        exact e1
      rw [e]
      refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hX _))
      exact Submodule.subset_span ⟨Sum.inr (Sum.inr (p g)), rfl⟩)
    fun s => Submodule.subset_span ⟨Sum.inr (Sum.inl s), rfl⟩
  refine Module.finite_def.2 (Submodule.fg_def.2 ⟨Set.range f, Set.finite_range f, eq_top_iff.2 fun x _ => ?_⟩)
  obtain ⟨b, rfl⟩ := N.mkQ_surjective x
  exact hV b
theorem eu1 {h : ModuleCat.{0} (IntGroupRing Γ) → ℤ} (hh : Add h) :
    h (ModuleCat.of _ (BB p r c T ⧸ (SpU p D ρ U).map d)) = h (ModuleCat.of _ (BB p r c T ⧸ LinearMap.range d)) := by
  have := F.fin
  have := fgQ F hd1 hd2
  let N := (SpU p D ρ U).map d
  let S' : Submodule (IntGroupRing Γ) (BB p r c T ⧸ N) := (LinearMap.range d).map N.mkQ
  let ψ : (X ⧸ U.map Φ) →ₗ[IntGroupRing Γ] BB p r c T ⧸ N := (U.map Φ).liftQ (N.mkQ ∘ₗ bX p r c T) (by
    rintro _ ⟨u, hu, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact bXΦ_mem F hd1 hd2 u hu)
  have hsub : (S' : Set (BB p r c T ⧸ N)) ⊆ Set.range ψ := by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    obtain ⟨a, ha⟩ := decomp (U := U) z
    refine ⟨Submodule.Quotient.mk (Φ a), ?_⟩
    rw [Submodule.liftQ_apply, LinearMap.comp_apply, ← hd1, Submodule.mkQ_apply, Submodule.mkQ_apply]
    refine (Submodule.Quotient.eq N).2 ?_
    rw [← map_sub, ← neg_sub, map_neg]
    exact N.neg_mem (Submodule.mem_map_of_mem ha)
  have : Finite S' := (Set.Finite.subset (Set.finite_range ψ) hsub).to_subtype
  have e1 := hh.1 (ModuleCat.of _ S') (ModuleCat.of _ (BB p r c T ⧸ N)) (ModuleCat.of _ ((BB p r c T ⧸ N) ⧸ S'))
    S'.subtype S'.mkQ inferInstance S'.injective_subtype (LinearMap.exact_subtype_mkQ S') S'.mkQ_surjective
  rw [e1, hh.2 (ModuleCat.of _ S') inferInstance, zero_add]
  exact (GroupRingTracePairing.add_iso hh (Submodule.quotientQuotientEquivQuotient N (LinearMap.range d)
    (LinearMap.map_le_range)).symm).symm
end
section
variable {Γ : Type} [Group Γ] [Fintype Γ]
def toTop (S : Subgroup Γ) : PermutationModule S →ₗ[IntGroupRing Γ] PermutationModule (⊤ : Subgroup Γ) :=
  (SubgroupAugmentationIdeal S).liftQ (SubgroupAugmentationIdeal (⊤ : Subgroup Γ)).mkQ (by
    rw [Submodule.ker_mkQ]
    exact Submodule.span_mono (fun y (hy : ∃ γ ∈ S, y = o γ - 1) => (⟨hy.choose, trivial, hy.choose_spec.2⟩ :
      ∃ γ ∈ (⊤ : Subgroup Γ), y = o γ - 1)))
theorem toTop_mk (S : Subgroup Γ) (x : IntGroupRing Γ) :
    toTop S (Submodule.Quotient.mk x) = (Submodule.Quotient.mk x : PermutationModule (⊤ : Subgroup Γ)) := rfl
end
end SplittingModuleAugmentation₂
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace SplittingModuleAugmentation₂
section
variable {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {X : Type} [AddCommGroup X] [Module (IntGroupRing Γ) X]
  {p : H →* Γ} {r : H → X} {R T : Type} [Fintype R] [Fintype T] {c : R → H} {D : T → Subgroup H}
def epT (p : H →* Γ) (D : T → Subgroup H) (c : R → H) : GroupRingProdPermutationModule p D c →ₗ[IntGroupRing Γ] PermutationModule (⊤ : Subgroup Γ) :=
  (SubgroupAugmentationIdeal (⊤ : Subgroup Γ)).mkQ ∘ₗ LinearMap.fst _ _ _ +
    ∑ s, toTop (PlaceStabilizer p D c s) ∘ₗ LinearMap.proj s ∘ₗ LinearMap.snd _ _ _
theorem totalAugmentation_apply (w : GroupRingProdPermutationModule p D c) :
    epT p D c w = Submodule.Quotient.mk w.1 + ∑ s, toTop (PlaceStabilizer p D c s) (w.2 s) := by
  simp [epT, LinearMap.sum_apply]
theorem totalAugmentation_permutationMap (b : BB p r c T) : epT p D c (om D b) = 0 := by
  have : epT p D c ∘ₗ om (r := r) (c := c) (T := T) D = 0 := BB.ext (fun a => by
      simp [om, BB.boundaryLift_inclusion]) (fun g => by
      rw [LinearMap.comp_apply, omega_cocycleElement, totalAugmentation_apply, LinearMap.zero_apply]
      simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero]
      exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨p g, trivial, rfl⟩)) fun s => by
    rw [LinearMap.comp_apply, omega_basisElement, totalAugmentation_apply, LinearMap.zero_apply]
    dsimp only
    rw [Finset.sum_eq_single s (fun b _ hb => by rw [Pi.neg_apply, Pi.single_eq_of_ne hb, neg_zero, map_zero])
      (by simp), Pi.neg_apply, Pi.single_eq_same, map_neg, toTop_mk, add_neg_cancel]
  exact LinearMap.congr_fun this b
theorem augmentationIdeal_mem_range_permutationMap (hp : Function.Surjective p) (κ : IntGroupRing Γ) (hκ : κ ∈ SubgroupAugmentationIdeal (⊤ : Subgroup Γ)) :
    ((κ, 0) : GroupRingProdPermutationModule p D c) ∈ LinearMap.range (om (r := r) (c := c) (T := T) D) := by
  have : SubgroupAugmentationIdeal (⊤ : Subgroup Γ) ≤ (LinearMap.range (om (r := r) (c := c) (T := T) D)).comap
      (LinearMap.inl (IntGroupRing Γ) (IntGroupRing Γ) (∀ s, PermutationModule (PlaceStabilizer p D c s))) := Submodule.span_le.2 (by
    rintro _ ⟨γ, -, rfl⟩
    exact ⟨bd p r c T (sec hp γ), by rw [omega_cocycleElement, p_sec]; rfl⟩)
  exact this hκ
theorem mem_range_permutationMap_of_totalAugmentation_zero (hp : Function.Surjective p) (w : GroupRingProdPermutationModule p D c) (hw : epT p D c w = 0) :
    w ∈ LinearMap.range (om (r := r) (c := c) (T := T) D) := by
  obtain ⟨v0, v⟩ := w
  let μ : T ⊕ R → IntGroupRing Γ := fun s => (Submodule.mkQ_surjective _ (v s)).choose
  have hμ : ∀ s, (Submodule.Quotient.mk (μ s) : PermutationModule (PlaceStabilizer p D c s)) = v s := fun s =>
    (Submodule.mkQ_surjective _ (v s)).choose_spec
  have h1 : om (r := r) (c := c) (T := T) D ((SplittingRelationSubmodule p r c T).mkQ (0, fun s => -μ s)) = (-∑ s, μ s, v) := by
    refine Prod.ext ?_ (funext fun s => ?_)
    · rw [omega_fst, map_zero, zero_add, Finset.sum_neg_distrib]
    · rw [omega_snd, Submodule.Quotient.mk_neg, neg_neg, hμ]
  have hκ : v0 + ∑ s, μ s ∈ SubgroupAugmentationIdeal (⊤ : Subgroup Γ) := by
    rw [totalAugmentation_apply] at hw
    simp only [← hμ, toTop_mk] at hw
    have e : (Submodule.Quotient.mk (v0 + ∑ s, μ s) : PermutationModule (⊤ : Subgroup Γ)) = 0 := by
      rw [Submodule.Quotient.mk_add, ← hw]; congr 1; exact map_sum (SubgroupAugmentationIdeal (⊤ : Subgroup Γ)).mkQ μ Finset.univ
    exact (Submodule.Quotient.mk_eq_zero _).1 e
  obtain ⟨b, hb⟩ := augmentationIdeal_mem_range_permutationMap (r := r) (c := c) (T := T) (D := D) hp _ hκ
  refine ⟨(SplittingRelationSubmodule p r c T).mkQ (0, fun s => -μ s) + b, ?_⟩
  rw [map_add, h1, hb]
  exact Prod.ext (by simp only [Prod.fst_add]; abel) (by simp only [Prod.snd_add, add_zero])
end
section
variable {l : ℕ} {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {p : H →* Γ} {X J Kx Y T R : Type}
  [AddCommGroup X] [Module (IntGroupRing Γ) X] [AddCommGroup J] [Module (IntGroupRing Γ) J] [AddCommGroup Kx] [Module (IntGroupRing Γ) Kx]
  [MulAction Γ Y] [Fintype T] [Fintype R] {r : H → X} {Φ : J →ₗ[IntGroupRing Γ] X} {κ : Kx →ₗ[IntGroupRing Γ] J}
  {pr : Y → J →+ J} {U : Submodule (IntGroupRing Γ) J} {D : T → Subgroup H} {y : T → Y} {ρ : T → H → J} {c : R → H}
  (F : Form l p r Φ κ pr U D y ρ c) {d : Sp p D ρ →ₗ[IntGroupRing Γ] BB p r c T}
  (hd1 : ∀ a, d (inJ p D ρ a) = bX p r c T (Φ a))
  (hd2 : ∀ i g, d (dd p D ρ i g) = bd p r c T g - (o (p g) - 1) • bb p r c T (Sum.inl i))
include F hd1 hd2
theorem eu2 {h : ModuleCat.{0} (IntGroupRing Γ) → ℤ} (hh : Add h) :
    h (ModuleCat.of _ (GroupRingProdPermutationModule p D c)) = h (ModuleCat.of _ (BB p r c T ⧸ LinearMap.range d)) +
      h (ModuleCat.of _ (PermutationModule (⊤ : Subgroup Γ))) := by
  let omQ : (BB p r c T ⧸ LinearMap.range d) →ₗ[IntGroupRing Γ] GroupRingProdPermutationModule p D c := (LinearMap.range d).liftQ (om D) (by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, omega_aux_value F hd1 hd2, LinearMap.zero_apply])
  have hq : ∀ b, omQ (Submodule.Quotient.mk b) = om D b := fun b => rfl
  refine hh.1 (ModuleCat.of _ (BB p r c T ⧸ LinearMap.range d)) (ModuleCat.of _ (GroupRingProdPermutationModule p D c))
    (ModuleCat.of _ (PermutationModule (⊤ : Subgroup Γ))) omQ (epT p D c) inferInstance (fun x y e => ?_) (fun w => ?_) (fun z => ?_)
  · obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨b', rfl⟩ := Submodule.mkQ_surjective _ y
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, hq, hq] at e
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact mem_range_differential_of_permutationMap_zero F hd1 hd2 _ (by rw [map_sub, e, sub_self])
  · constructor
    · intro hw
      obtain ⟨b, hb⟩ := mem_range_permutationMap_of_totalAugmentation_zero (r := r) F.surj w hw
      exact ⟨(Submodule.Quotient.mk b : BB p r c T ⧸ LinearMap.range d), (hq b).trans hb⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ x
      exact totalAugmentation_permutationMap b
  · obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
    refine ⟨(v, 0), ?_⟩
    rw [totalAugmentation_apply]
    simp
theorem eu3 {h : ModuleCat.{0} (IntGroupRing Γ) → ℤ} (hh : Add h) :
    h (ModuleCat.of _ (GroupRingProdPermutationModule p D c)) = h (ModuleCat.of _ (IntGroupRing Γ)) +
      (∑ i, h (ModuleCat.of _ (PermutationModule ((D i).map p))) + ∑ j, h (ModuleCat.of _ (PermutationModule (Subgroup.zpowers (p (c j)))))) := by
  have := hh.1 (ModuleCat.of _ (IntGroupRing Γ)) (ModuleCat.of _ (GroupRingProdPermutationModule p D c)) (ModuleCat.of _ (∀ s, PermutationModule (PlaceStabilizer p D c s)))
    (LinearMap.inl _ _ _) (LinearMap.snd _ _ _) inferInstance LinearMap.inl_injective Function.Exact.inl_snd
    LinearMap.snd_surjective
  rw [this, hpi hh, Fintype.sum_sum_type]
  rfl
theorem eulerB {h : ModuleCat.{0} (IntGroupRing Γ) → ℤ} (hh : Add h) :
    h (ModuleCat.of _ (BB p r c T ⧸ (SpU p D ρ U).map d)) =
      h (ModuleCat.of _ ((SpU p D ρ U).comap (inJ p D ρ ∘ₗ κ))) + h (ModuleCat.of _ (IntGroupRing Γ)) := by
  have := F.fgE
  have heq : (SpU p D ρ U).comap (inJ p D ρ ∘ₗ κ) = U.comap κ := by
    ext x; rw [Submodule.mem_comap, Submodule.mem_comap, LinearMap.comp_apply, inclusion_mem_unitSplittingSubmodule_iff F]
  rw [GroupRingTracePairing.add_iso hh (LinearEquiv.ofEq _ _ heq), eu1 F hd1 hd2 hh]
  have e2 := eu2 F hd1 hd2 hh
  have e3 := eu3 F hd1 hd2 hh
  have e4 := F.euler h hh
  linarith
end
end SplittingModuleAugmentation₂
end GaloisCohomology
end GaloisLiftingCohomology
end
end
end ComplementsTheory
