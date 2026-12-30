import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.ChainFunctors
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange.FaithfulStage
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx CategoryTheory Topology

variable {p n M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  {S : Set (Pl K)} {B : Blk n M K} (𝔫 : NeatLevel p B)

def triv {F F' : Type} [AddCommGroup F] [Module R F] [AddCommGroup F'] [Module R F'] (φ : F →ₗ[R] F') :
    Rep.trivial R Unit F ⟶ Rep.trivial R Unit F' :=
  Rep.ofHom ⟨φ, fun _ => rfl⟩

variable (S) in
def basicTestMap {F F' : Type} [AddCommGroup F] [Module R F] [AddCommGroup F'] [Module R F'] (φ : F →ₗ[R] F') :
    𝔫.basic R S F ⟶ 𝔫.basic R S F' :=
  (ind _).map (triv φ)

theorem basicTestMap_apply {F F' : Type} [AddCommGroup F] [Module R F] [AddCommGroup F'] [Module R F'] (φ : F →ₗ[R] F')
    (w : 𝔫.basic R S F) (g : GroupTimesTorus n M K) : ((basicTestMap S 𝔫 φ).hom w).1 g = φ (w.1 g) := rfl


theorem bmap_comp_bmap {F F' F'' : Type} [AddCommGroup F] [Module R F] [AddCommGroup F'] [Module R F'] [AddCommGroup F''] [Module R F'']
    (φ : F →ₗ[R] F') (ψ : F' →ₗ[R] F'') : basicTestMap S 𝔫 φ ≫ basicTestMap S 𝔫 ψ = basicTestMap S 𝔫 (ψ ∘ₗ φ) := rfl

theorem finite_supp {ι : Type} (w : 𝔫.basic R S (ι →₀ R)) : ∃ T : Finset ι, ∀ g, (w.1 g : ι →₀ R).support ⊆ T := by
  classical
  obtain ⟨a, c, C, hC, e⟩ := w.2
  obtain ⟨U, hU, hUc⟩ := c.exists_mem
  obtain ⟨t, -, ht⟩ := hC.elim_nhds_subcover (fun y => (· * y⁻¹) ⁻¹' U)
    (fun y _ => (continuous_mul_const y⁻¹).continuousAt.preimage_mem_nhds (by simpa using hU))
  refine ⟨t.biUnion fun y => (w.1 y : ι →₀ R).support, fun g => ?_⟩
  by_cases h0 : (w.1 g : ι →₀ R) = 0
  · simp [h0]
  obtain ⟨b, hb, hbC⟩ : ∃ b ∈ {b : GroupTimesTorus n M K × Unit × R | b.1 ∈ 𝔫.set S ∧ b.2.2 = 1}, g * b.1 ∈ C := by
    by_contra hn
    push_neg at hn
    exact h0 (e g hn)
  have hgb : (w.1 g : ι →₀ R) = w.1 (g * b.1) := by
    have := a b hb g
    rw [hb.2, one_smul] at this
    exact this.symm
  obtain ⟨y, hy, hyU⟩ := Set.mem_iUnion₂.1 (ht hbC)
  have hy' : (w.1 (g * b.1) : ι →₀ R) = w.1 y := by
    have := hUc _ hyU y
    simpa [mul_assoc] using this
  rw [hgb, hy']
  exact Finset.subset_biUnion_of_mem (fun y => (w.1 y : ι →₀ R).support) hy

variable (S B) in
theorem cut_mul (a b : GroupTimesTorus n M K) : cut S B (a * b) = cut S B a * cut S B b := by
  ext <;> simp [cut]

variable (S B) in
theorem cut_inv (a : GroupTimesTorus n M K) : cut S B a⁻¹ = (cut S B a)⁻¹ := by
  ext <;> simp [cut]

variable (S B) in
theorem cut_cut (a : GroupTimesTorus n M K) : cut S B (cut S B a) = cut S B a := by
  ext <;> simp [cut, part_part]

theorem basicTest_isLevel (F : Type) [AddCommGroup F] [Module R F] : IsSmoothOfLevel S B (𝔫.basic R S F) where
  smooth w := by
    obtain ⟨-, c, -⟩ := w.2
    exact ((continuous_inv.tendsto' (1 : GroupTimesTorus n M K) 1 inv_one).eventually c).mono fun g hg => Subtype.ext (funext fun h => hg h)
  at_ a := by
    refine LinearMap.ext fun w => Subtype.ext (funext fun h => ?_)
    show w.1 ((cut S B a)⁻¹ * h) = w.1 (a⁻¹ * h)
    obtain ⟨aa, -, -⟩ := w.2
    have hb : ((h⁻¹ * a * (cut S B a)⁻¹ * h, (), 1) : GroupTimesTorus n M K × Unit × R) ∈
        {b : GroupTimesTorus n M K × Unit × R | b.1 ∈ 𝔫.set S ∧ b.2.2 = 1} := by
      refine ⟨?_, rfl⟩
      have e1 : cut S B (h⁻¹ * a * (cut S B a)⁻¹ * h) = 1 := by
        simp only [cut_mul, cut_inv, cut_cut]
        group
      exact ⟨by simp [e1, one_mem], 1, by simp [e1]⟩
    have := aa _ hb (a⁻¹ * h)
    rw [one_smul] at this
    have e2 : a⁻¹ * h * (h⁻¹ * a * (cut S B a)⁻¹ * h) = (cut S B a)⁻¹ * h := by group
    rw [e2] at this
    exact this

section retract
variable {Φ : Rep.{0} R (GroupTimesTorus n M K) ⥤ CyclicPatchedModules.Cx R} (hΦ : IsSum S B Φ) {ι : Type} {V : Rep.{0} R (GroupTimesTorus n M K)}
  (e : V ≅ 𝔫.basic R S (ι →₀ R))

def sk (κ : ι) : 𝔫.basic R S (Unit →₀ R) ⟶ V := basicTestMap S 𝔫 (Finsupp.lsingle κ ∘ₗ Finsupp.lapply ()) ≫ e.inv
def ck (κ : ι) : V ⟶ 𝔫.basic R S (Unit →₀ R) := e.hom ≫ basicTestMap S 𝔫 (Finsupp.lsingle () ∘ₗ Finsupp.lapply κ)

include hΦ in
theorem eq_of_sum (k : ℤ) {F : Type} [AddCommGroup F] [Module R F] {x y : (Φ.obj (𝔫.basic R S F)).X k}
    (h : ∀ (J : Type) (E : ∀ V, IsSmoothOfLevel S B V → (Φ.obj V).X k ≃ₗ[R] J →₀ V),
      (∀ V V' h h' (f : V ⟶ V') v a, E V' h' (((Φ.map f).f k).hom v) a = f.hom (E V h v a)) →
        ∀ j, E _ (basicTest_isLevel 𝔫 F) x j = E _ (basicTest_isLevel 𝔫 F) y j) : x = y := by
  obtain ⟨J, E, hE⟩ := hΦ k
  exact (E _ (basicTest_isLevel 𝔫 F)).injective (Finsupp.ext (h J E hE))

include hΦ in
theorem fin (k : ℤ) (z : (Φ.obj V).X k) : (Function.support fun κ => ((Φ.map (ck 𝔫 e κ)).f k).hom z).Finite := by
  classical
  obtain ⟨J, E, hE⟩ := hΦ k
  set w := E _ (basicTest_isLevel 𝔫 (ι →₀ R)) (((Φ.map e.hom).f k).hom z)
  choose T hT using fun j => finite_supp 𝔫 (w j)
  refine (w.support.biUnion T).finite_toSet.subset fun κ hκ => ?_
  by_contra hn
  apply hκ
  apply (E _ (basicTest_isLevel 𝔫 (Unit →₀ R))).injective
  ext j : 1
  rw [map_zero, Finsupp.zero_apply]
  have e1 : ((Φ.map (ck 𝔫 e κ)).f k).hom z =
      ((Φ.map (basicTestMap S 𝔫 (Finsupp.lsingle () ∘ₗ Finsupp.lapply κ))).f k).hom (((Φ.map e.hom).f k).hom z) := by
    simp only [ck, Functor.map_comp, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  beta_reduce
  rw [e1, hE _ _ (basicTest_isLevel 𝔫 (ι →₀ R)) (basicTest_isLevel 𝔫 (Unit →₀ R))]
  refine Subtype.ext (funext fun g => ?_)
  show Finsupp.single () ((w j).1 g κ) = 0
  by_cases hj : j ∈ w.support
  · have : κ ∉ T j := fun m => hn (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, hj, m⟩))
    have h2 : (w j).1 g κ = 0 := Finsupp.notMem_support_iff.1 fun m => this (hT j g m)
    rw [h2, Finsupp.single_zero]
  · rw [Finsupp.notMem_support_iff.1 hj]
    simp

def dec (k : ℤ) : (Φ.obj V).X k →ₗ[R] (ι →₀ (Φ.obj (𝔫.basic R S (Unit →₀ R))).X k) where
  toFun z := Finsupp.ofSupportFinite _ (fin 𝔫 hΦ e k z)
  map_add' x y := by ext κ; simp [Finsupp.ofSupportFinite_coe]
  map_smul' r x := by ext κ; simp [Finsupp.ofSupportFinite_coe]

theorem dec_apply (k : ℤ) (z : (Φ.obj V).X k) (κ : ι) : dec 𝔫 hΦ e k z κ = ((Φ.map (ck 𝔫 e κ)).f k).hom z := rfl

def rec (k : ℤ) : (ι →₀ (Φ.obj (𝔫.basic R S (Unit →₀ R))).X k) →ₗ[R] (Φ.obj V).X k :=
  Finsupp.lsum R fun κ => ((Φ.map (sk 𝔫 e κ)).f k).hom

theorem rec_single (k : ℤ) (κ : ι) (z : (Φ.obj (𝔫.basic R S (Unit →₀ R))).X k) :
    rec 𝔫 e k (Finsupp.single κ z) = ((Φ.map (sk 𝔫 e κ)).f k).hom z := by
  simp [rec]

theorem section_comp_coord_eq_basicTestMap (κ κ' : ι) : sk 𝔫 e κ' ≫ ck 𝔫 e κ =
    basicTestMap S 𝔫 ((Finsupp.lsingle () ∘ₗ Finsupp.lapply κ) ∘ₗ (Finsupp.lsingle κ' ∘ₗ Finsupp.lapply ())) := by
  simp only [sk, ck, Category.assoc, Iso.inv_hom_id_assoc, bmap_comp_bmap]

theorem ck_comp_sk_comp_hom (κ : ι) : ck 𝔫 e κ ≫ sk 𝔫 e κ ≫ e.hom =
    e.hom ≫ basicTestMap S 𝔫 ((Finsupp.lsingle κ ∘ₗ Finsupp.lapply ()) ∘ₗ (Finsupp.lsingle () ∘ₗ Finsupp.lapply κ)) := by
  simp only [sk, ck, Category.assoc, Iso.inv_hom_id, Category.comp_id, bmap_comp_bmap]

include hΦ in
theorem dec_rec (k : ℤ) : dec 𝔫 hΦ e k ∘ₗ rec 𝔫 e k = LinearMap.id := by
  classical
  refine Finsupp.lhom_ext fun κ' z => ?_
  rw [LinearMap.comp_apply, rec_single, LinearMap.id_apply]
  ext κ
  rw [dec_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, ← Functor.map_comp, section_comp_coord_eq_basicTestMap]
  refine eq_of_sum 𝔫 hΦ k fun J E hE j => ?_
  rw [hE _ _ (basicTest_isLevel 𝔫 _) (basicTest_isLevel 𝔫 _)]
  by_cases h : κ' = κ
  · subst h
    rw [Finsupp.single_eq_same]
    exact Subtype.ext (funext fun g => by
      show Finsupp.single () ((Finsupp.single κ' ((E _ _ z j).1 g ())) κ') = (E _ _ z j).1 g
      ext u
      simp)
  · rw [Finsupp.single_eq_of_ne (Ne.symm h), map_zero, Finsupp.zero_apply]
    exact Subtype.ext (funext fun g => by
      show Finsupp.single () ((Finsupp.single κ' ((E _ _ z j).1 g ())) κ) = 0
      rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_zero])

include hΦ in
theorem rec_dec (k : ℤ) : rec 𝔫 e k ∘ₗ dec 𝔫 hΦ e k = LinearMap.id := by
  classical
  ext z
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  have key : ∀ x, ((Φ.map e.inv).f k).hom (((Φ.map e.hom).f k).hom x) = x := fun x => by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
  have inj : Function.Injective ((Φ.map e.hom).f k).hom := fun x y h => by rw [← key x, ← key y, h]
  apply inj
  refine eq_of_sum 𝔫 hΦ k fun J E hE j => ?_
  set w := E _ (basicTest_isLevel 𝔫 (ι →₀ R)) (((Φ.map e.hom).f k).hom z) j
  have hterm : ∀ κ, E _ (basicTest_isLevel 𝔫 (ι →₀ R)) (((Φ.map e.hom).f k).hom (((Φ.map (sk 𝔫 e κ)).f k).hom (dec 𝔫 hΦ e k z κ))) j =
      (basicTestMap S 𝔫 ((Finsupp.lsingle κ ∘ₗ Finsupp.lapply ()) ∘ₗ (Finsupp.lsingle () ∘ₗ Finsupp.lapply κ))).hom w := by
    intro κ
    rw [dec_apply, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp,
      ← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, ← Functor.map_comp, ← Functor.map_comp, ck_comp_sk_comp_hom, Functor.map_comp,
      HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, hE _ _ (basicTest_isLevel 𝔫 _) (basicTest_isLevel 𝔫 _)]
  have hsupp : ∀ g, (w.1 g : ι →₀ R).support ⊆ (dec 𝔫 hΦ e k z).support := by
    intro g κ hκ
    rw [Finsupp.mem_support_iff] at hκ ⊢
    intro h0
    apply hκ
    have := congrArg (fun x => (E _ (basicTest_isLevel 𝔫 (Unit →₀ R)) x j).1 g ()) h0
    simp only [dec_apply, ck, Functor.map_comp, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      map_zero, Finsupp.zero_apply] at this
    rw [hE _ _ (basicTest_isLevel 𝔫 _) (basicTest_isLevel 𝔫 _)] at this
    have h4 : ((basicTestMap S 𝔫 (Finsupp.lsingle () ∘ₗ Finsupp.lapply κ)).hom w).1 g () = (w.1 g : ι →₀ R) κ := by
      change (Finsupp.single () ((w.1 g : ι →₀ R) κ)) () = _
      simp
    rw [← h4]
    exact this
  rw [rec, Finsupp.lsum_apply, Finsupp.sum, map_sum, map_sum, Finsupp.finsetSum_apply]
  simp only [hterm]
  refine Subtype.ext (funext fun g => ?_)
  rw [Submodule.coe_sum, Finset.sum_apply]
  change ∑ κ ∈ (dec 𝔫 hΦ e k z).support, Finsupp.single κ ((Finsupp.single () ((w.1 g : ι →₀ R) κ)) ()) = w.1 g
  simp only [Finsupp.single_eq_same]
  conv_rhs => rw [← Finsupp.sum_single (w.1 g : ι →₀ R)]
  rw [Finsupp.sum]
  exact (Finset.sum_subset (hsupp g) fun κ _ hκ => by rw [Finsupp.notMem_support_iff.1 hκ, Finsupp.single_zero]).symm

theorem dec_nat {i j : ℤ} (u : (Φ.obj V).X i →ₗ[R] (Φ.obj V).X j)
    (u₀ : (Φ.obj (𝔫.basic R S (Unit →₀ R))).X i →ₗ[R] (Φ.obj (𝔫.basic R S (Unit →₀ R))).X j)
    (h : ∀ κ, ((Φ.map (ck 𝔫 e κ)).f j).hom ∘ₗ u = u₀ ∘ₗ ((Φ.map (ck 𝔫 e κ)).f i).hom) :
    dec 𝔫 hΦ e j ∘ₗ u = Finsupp.mapRange.linearMap u₀ ∘ₗ dec 𝔫 hΦ e i := by
  ext z κ
  simp only [LinearMap.comp_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, dec_apply]
  exact LinearMap.congr_fun (h κ) z

theorem rec_nat {i j : ℤ} (u : (Φ.obj V).X i →ₗ[R] (Φ.obj V).X j)
    (u₀ : (Φ.obj (𝔫.basic R S (Unit →₀ R))).X i →ₗ[R] (Φ.obj (𝔫.basic R S (Unit →₀ R))).X j)
    (h : ∀ κ, u ∘ₗ ((Φ.map (sk 𝔫 e κ)).f i).hom = ((Φ.map (sk 𝔫 e κ)).f j).hom ∘ₗ u₀) :
    rec 𝔫 e j ∘ₗ Finsupp.mapRange.linearMap u₀ = u ∘ₗ rec 𝔫 e i := by
  refine Finsupp.lhom_ext fun κ z => ?_
  simp only [LinearMap.comp_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, rec_single]
  exact (LinearMap.congr_fun (h κ) z).symm

theorem d_comm_coordMap (i j : ℤ) (κ : ι) : ((Φ.map (ck 𝔫 e κ)).f j).hom ∘ₗ ((Φ.obj V).d i j).hom =
    ((Φ.obj (𝔫.basic R S (Unit →₀ R))).d i j).hom ∘ₗ ((Φ.map (ck 𝔫 e κ)).f i).hom := by
  rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, (Φ.map (ck 𝔫 e κ)).comm]

theorem d_sk (i j : ℤ) (κ : ι) : ((Φ.obj V).d i j).hom ∘ₗ ((Φ.map (sk 𝔫 e κ)).f i).hom =
    ((Φ.map (sk 𝔫 e κ)).f j).hom ∘ₗ ((Φ.obj (𝔫.basic R S (Unit →₀ R))).d i j).hom := by
  rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, (Φ.map (sk 𝔫 e κ)).comm]

theorem natTrans_comm_coordMap (T : Φ ⟶ Φ) (k : ℤ) (κ : ι) : ((Φ.map (ck 𝔫 e κ)).f k).hom ∘ₗ ((T.app V).f k).hom =
    ((T.app _).f k).hom ∘ₗ ((Φ.map (ck 𝔫 e κ)).f k).hom := by
  rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, T.naturality]

theorem T_sk (T : Φ ⟶ Φ) (k : ℤ) (κ : ι) : ((T.app V).f k).hom ∘ₗ ((Φ.map (sk 𝔫 e κ)).f k).hom =
    ((Φ.map (sk 𝔫 e κ)).f k).hom ∘ₗ ((T.app _).f k).hom := by
  rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, T.naturality]

end retract

end ArtinAllFieldsProofs.StageRingChange.FaithfulStage
