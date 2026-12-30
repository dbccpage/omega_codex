import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto
open ArtinAllFields.Ch ArtinAllFields.Cx

section flag
variable {K : Type} [Field K] {N : ℕ}

theorem BarKillsPMemStd {j : ℕ} {w : Fin N → K} (hw : ∀ i : Fin N, j ≤ i.val → w i = 0) :
    w ∈ CohomologyComparison.stdSub K N j := by
  rw [← Finset.univ_sum_single w]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : i.val < j
  · have e : (Pi.single i (w i) : Fin N → K) = w i • (Pi.single i (1 : K) : Fin N → K) := by
      ext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rw [hw i (by omega), Pi.single_zero]
    exact zero_mem _

theorem BarKillsPMapLe {j : ℕ} {γ : GeneralLinearOver K N}
    (hγ : (γ : Matrix (Fin N) (Fin N) K).BlockTriangular fun x : Fin N => decide (j ≤ x.val)) :
    CoordSubspace.move γ (CohomologyComparison.stdSub K N j) ≤ CohomologyComparison.stdSub K N j := by
  show Submodule.map (γ : Matrix (Fin N) (Fin N) K).mulVecLin
    (Submodule.span K {v | ∃ k : Fin N, k.val < j ∧ v = Pi.single k 1}) ≤ CohomologyComparison.stdSub K N j
  rw [Submodule.map_span_le]
  rintro _ ⟨k, hk, rfl⟩
  refine BarKillsPMemStd fun i hi => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply]
  exact hγ (by simp [hi, show ¬ j ≤ k.val by omega])

theorem BarKillsPMapEq {j : ℕ} {γ : GeneralLinearOver K N} (hγ : γ ∈ AutomorphicCohomology.parJ K N j) :
    CoordSubspace.move γ (CohomologyComparison.stdSub K N j) = CohomologyComparison.stdSub K N j := by
  obtain ⟨h1, h2⟩ := hγ
  refine le_antisymm (BarKillsPMapLe h1) ?_
  calc CohomologyComparison.stdSub K N j = CoordSubspace.move γ (CoordSubspace.move γ⁻¹ (CohomologyComparison.stdSub K N j)) := by
        show _ = Submodule.map _ (Submodule.map _ _)
        rw [← Submodule.map_comp, ← Matrix.mulVecLin_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.mulVecLin_one, Submodule.map_id]
    _ ≤ CoordSubspace.move γ (CohomologyComparison.stdSub K N j) := (CoordSubspace.move γ).monotone (BarKillsPMapLe h2)

theorem BarKillsPFix {σ : Finset ℕ} (γ : AutomorphicCohomology.standardParabolic K N σ) (v : CohomologyComparison.StandardFlagVertex K N σ) :
    ∀ j ∈ σ, CohomologyComparison.stdSub K N j ∈ ((γ : GeneralLinearOver K N) • v.1).fl := by
  intro j hj
  have hγ : (γ : GeneralLinearOver K N) ∈ AutomorphicCohomology.parJ K N j := by
    have := γ.2
    simp only [AutomorphicCohomology.standardParabolic, Subgroup.mem_iInf] at this
    exact this j hj
  show CohomologyComparison.stdSub K N j ∈ (CoordSubspace.move (γ : GeneralLinearOver K N)) '' v.1.fl
  exact ⟨CohomologyComparison.stdSub K N j, v.2 j hj, BarKillsPMapEq hγ⟩

end flag

section orbit
variable {K : Type} [Field K] {N : ℕ}

theorem BarKillsPActVal {σ : Finset ℕ} (γ : AutomorphicCohomology.standardParabolic K N σ) (v : CohomologyComparison.StandardFlagVertex K N σ) :
    (CohomologyComparison.stdAct σ γ v).1 = (γ : GeneralLinearOver K N) • v.1 := by
  rw [CohomologyComparison.stdAct, dif_pos (BarKillsPFix γ v)]

theorem BarKillsPActOne {σ : Finset ℕ} (v : CohomologyComparison.StandardFlagVertex K N σ) : CohomologyComparison.stdAct σ 1 v = v :=
  Subtype.ext (by rw [BarKillsPActVal, Subgroup.coe_one, one_smul])

theorem BarKillsPActMul {σ : Finset ℕ} (γ γ' : AutomorphicCohomology.standardParabolic K N σ) (v : CohomologyComparison.StandardFlagVertex K N σ) :
    CohomologyComparison.stdAct σ (γ * γ') v = CohomologyComparison.stdAct σ γ (CohomologyComparison.stdAct σ γ' v) :=
  Subtype.ext (by rw [BarKillsPActVal, BarKillsPActVal, BarKillsPActVal, Subgroup.coe_mul, mul_smul])

def BarKillsPRel (σ : Finset ℕ) : Setoid (CohomologyComparison.StandardFlagVertex K N σ) where
  r v w := ∃ γ : AutomorphicCohomology.standardParabolic K N σ, CohomologyComparison.stdAct σ γ w = v
  iseqv := ⟨fun v => ⟨1, BarKillsPActOne v⟩,
    fun ⟨γ, h⟩ => ⟨γ⁻¹, by rw [← h, ← BarKillsPActMul, inv_mul_cancel, BarKillsPActOne]⟩,
    fun ⟨γ, h⟩ ⟨δ, k⟩ => ⟨γ * δ, by rw [BarKillsPActMul, k, h]⟩⟩

theorem BarKillsPRep {σ : Finset ℕ} (v : CohomologyComparison.StandardFlagVertex K N σ) :
    ∃ γ : AutomorphicCohomology.standardParabolic K N σ, CohomologyComparison.stdAct σ γ (Quotient.mk (BarKillsPRel σ) v).out = v :=
  (BarKillsPRel σ).symm (Quotient.mk_out v)

def BarKillsPFr {σ : Finset ℕ} (v : CohomologyComparison.StandardFlagVertex K N σ) : AutomorphicCohomology.standardParabolic K N σ := (BarKillsPRep v).choose

theorem BarKillsPFrSpec {σ : Finset ℕ} (v : CohomologyComparison.StandardFlagVertex K N σ) :
    CohomologyComparison.stdAct σ (BarKillsPFr v) (Quotient.mk (BarKillsPRel σ) v).out = v :=
  (BarKillsPRep v).choose_spec

variable [NumberField K] {p : ℕ} {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]

theorem BarKillsPFree {X : Side p K} {𝒮 : Submodule R (GA K N → W)} (hV : (X.sys 𝒮 ∅).Valid) {σ : Finset ℕ}
    {a b : AutomorphicCohomology.standardParabolic K N σ} {v : CohomologyComparison.StandardFlagVertex K N σ} (h : CohomologyComparison.stdAct σ a v = CohomologyComparison.stdAct σ b v) : a = b := by
  have e : CohomologyComparison.stdAct σ (b⁻¹ * a) v = v := by
    rw [BarKillsPActMul, h, ← BarKillsPActMul, inv_mul_cancel, BarKillsPActOne]
  have f := hV.free ((b⁻¹ * a : AutomorphicCohomology.standardParabolic K N σ) : GeneralLinearOver K N) v.1 (by
    show ((b⁻¹ * a : AutomorphicCohomology.standardParabolic K N σ) : GeneralLinearOver K N) • v.1 = v.1
    rw [← BarKillsPActVal, e])
  have g : b⁻¹ * a = 1 := Subtype.ext f
  exact (inv_mul_eq_one.1 g).symm

theorem BarKillsPFrAct {X : Side p K} {𝒮 : Submodule R (GA K N → W)} (hV : (X.sys 𝒮 ∅).Valid) {σ : Finset ℕ}
    (γ : AutomorphicCohomology.standardParabolic K N σ) (v : CohomologyComparison.StandardFlagVertex K N σ) : BarKillsPFr (CohomologyComparison.stdAct σ γ v) = γ * BarKillsPFr v := by
  have hq : Quotient.mk (BarKillsPRel σ) (CohomologyComparison.stdAct σ γ v) = Quotient.mk (BarKillsPRel σ) v := Quotient.sound ⟨γ, rfl⟩
  apply BarKillsPFree hV (v := (Quotient.mk (BarKillsPRel σ) v).out)
  rw [BarKillsPActMul, BarKillsPFrSpec]
  have := BarKillsPFrSpec (CohomologyComparison.stdAct σ γ v)
  rw [hq] at this
  exact this

theorem BarKillsPConst (X : Side p K) (𝒮 : Submodule R (GA K N → W)) (σ : Finset ℕ)
    (hs : ∀ (γ : GeneralLinearOver K N), ∀ f ∈ 𝒮, (X.sys 𝒮 ∅).ρ γ f ∈ 𝒮) (hV : (X.sys 𝒮 ∅).Valid) :
    ArtinAllFields.Ch.Bar.IsConst (CohomologyComparison.Φstd X 𝒮 σ) (CohomologyComparison.parabolicSubmoduleRep X 𝒮 σ hs) 𝒮.subtype (BarKillsPFr (K := K) (N := N) (σ := σ)) where
  act_one := BarKillsPActOne
  act_mul := BarKillsPActMul
  fr_act := BarKillsPFrAct hV
  lin γ := hV.lin _
  ρ_one a := by
    show (X.sys 𝒮 ∅).ρ ((1 : AutomorphicCohomology.standardParabolic K N σ) : GeneralLinearOver K N) a = a
    rw [Subgroup.coe_one]; exact hV.ρ_one a
  ρ_mul γ γ' a := by
    show (X.sys 𝒮 ∅).ρ ((γ * γ' : AutomorphicCohomology.standardParabolic K N σ) : GeneralLinearOver K N) a = _
    rw [Subgroup.coe_mul]; exact hV.ρ_mul _ _ a
  inj := Submodule.injective_subtype 𝒮
  sub _ a := ⟨fun h => ⟨⟨a, h⟩, rfl⟩, fun ⟨b, hb⟩ => hb ▸ b.2⟩
  null _ _ h := (Submodule.mem_bot R).1 h
  eqv _ _ := rfl

theorem BarKillsPMap (X : Side p K) (𝒮 : Submodule R (GA K N → W)) (σ : Finset ℕ) {ι : Type}
    {h : ι → (GA K N → W) → (GA K N → W)} (hS : CohomologyComparison.HStable (X.sys 𝒮 ∅) h)
    (hl : ∀ j, ∃ g : 𝒮 →ₗ[R] 𝒮, ∀ f : 𝒮, (g f : GA K N → W) = h j f) (j : ι) :
    (CohomologyComparison.Φstd X 𝒮 σ).IsMap (CohomologyComparison.Φstd X 𝒮 σ) id id (h j) := by
  obtain ⟨g, hg⟩ := hl j
  have e : ∀ a (ha : a ∈ 𝒮), h j a = (g ⟨a, ha⟩ : GA K N → W) := fun a ha => (hg ⟨a, ha⟩).symm
  refine ⟨fun _ _ => rfl, fun _ _ => ⟨fun a ha b hb => ?_, fun r a ha => ?_⟩, fun γ _ _ a ha => ?_,
    fun _ _ a ha => ?_, fun _ _ a ha hn => ?_⟩
  · rw [e a ha, e b hb, e _ (add_mem ha hb)]
    exact congrArg Subtype.val (map_add g ⟨a, ha⟩ ⟨b, hb⟩)
  · rw [e a ha, e _ (Submodule.smul_mem _ r ha)]
    exact congrArg Subtype.val (map_smul g r ⟨a, ha⟩)
  · exact (hS j).eqv (γ : GeneralLinearOver K N) [default] (List.cons_ne_nil _ _) a ha
  · rw [e a ha]; exact (g _).2
  · obtain rfl := (Submodule.mem_bot R).1 hn
    refine (Submodule.mem_bot R).2 ?_
    rw [e 0 ha]
    exact congrArg Subtype.val (map_zero g)

end orbit

section gen
variable {R Γ I A V : Type} [CommRing R] [Group Γ] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
  {Φ : Sys R Γ I A} {ρ : Representation R Γ V} {e : V →ₗ[R] A} {fr : I → Γ} {ι : Type} {h : ι → A → A}

theorem BarKillsPComm (v : Φ.Valid) (hm : ∀ j, Φ.IsMap Φ id id (h j)) (T : FreeAlgebra R ι) (z : Φ.Ch) :
    d (CohomologyComparison.act Φ h T z) = CohomologyComparison.act Φ h T (d z) := by
  induction T using FreeAlgebra.induction generalizing z with
  | grade0 r =>
    show d ((CohomologyComparison.act Φ h) (algebraMap R (FreeAlgebra R ι) r) z) = (CohomologyComparison.act Φ h) (algebraMap R (FreeAlgebra R ι) r) (d z)
    rw [AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply, Sys.d_smul]
  | grade1 j =>
    rw [CohomologyComparison.act, FreeAlgebra.lift_ι_apply]
    exact ((hm j).isHom v v).comm z
  | mul a b ha hb => simp only [map_mul, Module.End.mul_apply, ha, hb]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

theorem BarKillsPNat (hc : ArtinAllFields.Ch.Bar.IsConst Φ ρ e fr) (g : ι → V →ₗ[R] V) (hg : ∀ j b, e (g j b) = h j (e b))
    (hm : ∀ j, Φ.IsMap Φ id id (h j)) (i : I) (n : ℕ) (T : FreeAlgebra R ι) (c : (Fin n → Γ) →₀ V) :
    CohomologyComparison.act Φ h T (hc.ofBar i n c) = hc.ofBar i n (Finsupp.mapRange.linearMap (FreeAlgebra.lift R g T) c) := by
  induction T using FreeAlgebra.induction generalizing c with
  | grade0 r =>
    show (CohomologyComparison.act Φ h) (algebraMap R (FreeAlgebra R ι) r) _ = _
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, ← map_smul]
    congr 1
  | grade1 j =>
    rw [CohomologyComparison.act, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single f b =>
      rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, hc.ofBar_single, hc.ofBar_single,
        (hm j).map_of (hc.mem _ _), List.map_id, hg]
  | mul a b ha hb =>
    rw [map_mul, Module.End.mul_apply, hb, ha, map_mul]
    congr 1
    ext f
    simp
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, ha, hb, ← map_add]
    congr 1
    ext f
    simp
end gen

theorem barKills_holds : CohomologyComparison.BarKills := by
  intro p N K R W _ _ _ _ _ X 𝒮 ι h hs hl hV hS σ _ n T hbar x hx hdx
  have hc := BarKillsPConst X 𝒮 σ hs hV
  have hm : ∀ j, (CohomologyComparison.Φstd X 𝒮 σ).IsMap (CohomologyComparison.Φstd X 𝒮 σ) id id (h j) := BarKillsPMap X 𝒮 σ hS hl
  rcases isEmpty_or_nonempty (CohomologyComparison.StandardFlagVertex K N σ) with hE | hne
  · have z : ∀ y : (CohomologyComparison.Φstd X 𝒮 σ).Ch, y = 0 := by
      intro y
      induction y using Sys.Ch.ind with
      | of s a _ =>
        cases s with
        | nil => exact Sys.of_nil
        | cons v _ => exact (IsEmpty.false v).elim
      | add y y' hy hy' => rw [hy, hy', add_zero]
    exact ⟨0, by rw [z x, map_zero, map_zero]⟩
  · have i0 : CohomologyComparison.StandardFlagVertex K N σ := Classical.choice hne
    obtain ⟨H, -, hH⟩ := hc.exists_htpy i0
    have key := hH n x hx
    rw [hdx, map_zero, add_zero] at key
    have hcyc : ArtinAllFields.Top.HomotopyCayleyHamilton.dd (CohomologyComparison.parabolicSubmoduleRep X 𝒮 σ hs) n (n - 1)
        (ArtinAllFields.Ch.Bar.toBar (CohomologyComparison.parabolicSubmoduleRep X 𝒮 σ hs) (CohomologyComparison.Φstd X 𝒮 σ) 𝒮.subtype BarKillsPFr n x) = 0 := by
      cases n with
      | zero =>
        have h00 : (groupHomology.inhomogeneousChains (Rep.of (CohomologyComparison.parabolicSubmoduleRep X 𝒮 σ hs))).d 0 0 = 0 :=
          HomologicalComplex.shape _ _ _ (by simp)
        show ModuleCat.Hom.hom ((groupHomology.inhomogeneousChains (Rep.of (CohomologyComparison.parabolicSubmoduleRep X 𝒮 σ hs))).d 0 0) _ = 0
        rw [h00, ModuleCat.hom_zero, LinearMap.zero_apply]
      | succ m =>
        rw [Nat.add_sub_cancel, ← hc.toBar_d hx, hdx, map_zero]
    obtain ⟨y', hy'⟩ := hbar _ hcyc
    refine ⟨hc.ofBar i0 (n + 1) y' + CohomologyComparison.act (CohomologyComparison.Φstd X 𝒮 σ) h T (H x), ?_⟩
    have hn := BarKillsPNat hc (fun j => (hl j).choose) (fun j b => (hl j).choose_spec b) hm i0 n T
      (ArtinAllFields.Ch.Bar.toBar (CohomologyComparison.parabolicSubmoduleRep X 𝒮 σ hs) (CohomologyComparison.Φstd X 𝒮 σ) 𝒮.subtype BarKillsPFr n x)
    calc CohomologyComparison.act (CohomologyComparison.Φstd X 𝒮 σ) h T x
        = CohomologyComparison.act (CohomologyComparison.Φstd X 𝒮 σ) h T (hc.ofBar i0 n
            (ArtinAllFields.Ch.Bar.toBar (CohomologyComparison.parabolicSubmoduleRep X 𝒮 σ hs) (CohomologyComparison.Φstd X 𝒮 σ) 𝒮.subtype BarKillsPFr n x) + d (H x)) :=
          congrArg _ key
      _ = hc.ofBar i0 n (Finsupp.mapRange.linearMap (CohomologyComparison.hEnd 𝒮 h hl T)
            (ArtinAllFields.Ch.Bar.toBar (CohomologyComparison.parabolicSubmoduleRep X 𝒮 σ hs) (CohomologyComparison.Φstd X 𝒮 σ) 𝒮.subtype BarKillsPFr n x)) +
            CohomologyComparison.act (CohomologyComparison.Φstd X 𝒮 σ) h T (d (H x)) := by
          rw [map_add, hn]; rfl
      _ = hc.ofBar i0 n (ArtinAllFields.Top.HomotopyCayleyHamilton.dd (CohomologyComparison.parabolicSubmoduleRep X 𝒮 σ hs) (n + 1) n y') +
            d (CohomologyComparison.act (CohomologyComparison.Φstd X 𝒮 σ) h T (H x)) := by
          rw [hy', BarKillsPComm hc.valid hm]
      _ = d (hc.ofBar i0 (n + 1) y' + CohomologyComparison.act (CohomologyComparison.Φstd X 𝒮 σ) h T (H x)) := by
          rw [map_add, hc.d_ofBar]

end ArtinAllFieldsProofs.EfAuto
