import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.ChartComplexTerms
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
open CategoryTheory Sh Function Topology Ch _root_.ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] (X : Side p K) (S : Set (Pl K))
  {F : RepCochainComplex R (GA K N) ⥤ Rep.{0} R (GA K N)} (𝔅 : Set (GA K N × GA K N × R))

theorem plain_ind (h : PlainR F) : Plain (F ⋙ Sh.ind (idRel N R S) ⋙ bare) := by
  have : ∀ V : Rep.{0} R (GA K N), IsSmoothRep V → ∃ b : V →ₗ[R] indSub (idRel N R S) V, ∀ v g, (b v).1 g = V.ρ (part S g⁻¹) v := fun V sm => by
    refine ⟨(LinearMap.pi fun g : GA K N => V.ρ (part S g⁻¹)).codRestrict _ fun v => ⟨fun b m g => ?_, ?_, {1}, isCompact_singleton,
      fun g k => (k (g⁻¹, part S g⁻¹, 1) ⟨rfl, rfl⟩ (mul_inv_cancel g)).elim⟩, fun _ _ => rfl⟩
    · rw [m.2, ← m.1]; simp
    · have t : Filter.Tendsto (fun g : GA K N => part S g⁻¹) (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
      exact (t.eventually (sm v)).mono fun x e g => by simp only [LinearMap.pi_apply, mul_inv_rev, map_mul, Module.End.mul_apply, e]
  choose b e using this
  have nat : ∀ V W v w (f : V ⟶ W) x, indMap _ f (b V v x) = b W w (f.hom x) := fun V W v w f x => by ext g; rw [indMap_apply, e, e, Rep.hom_comm_apply]
  have one : ∀ V v (f : indSub (idRel N R S) V), b V v (f.1 1) = f := fun V v f => by
    ext g; simpa [e] using f.2.1 (g⁻¹, part S g⁻¹, 1) ⟨rfl, rfl⟩ g
  exact h.1.retract (fun V => LinearMap.proj (φ := fun _ => F.obj V) 1 ∘ₗ (indSub (idRel N R S) (F.obj V)).subtype) (fun V v => b _ (h.sm V v))
    (fun _ _ _ _ => rfl) (fun V W _ _ f => nat _ _ _ _ (F.map f)) fun V _ => one _ _

@[reducible] def inducedCoefficientFunctor : Rep.{0} R (GA K N) ⥤ ModuleCat.{0} R where
  obj V := .of R (coef S (cong p K N) (indSub 𝔅 V))
  map f := ModuleCat.ofHom ((f.hom.toLinearMap.compLeft _).restrict ((isMap_sysOf X S 𝔅 f (le_refl ∅)).sub [⟨1, ∅, by simp⟩] (by simp)))
  map_id _ := rfl
  map_comp _ _ := rfl

structure IsCopies {ι A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (b : ι → A →ₗ[R] B) : Prop where
  proj : ∀ j, ∃ q : B →ₗ[R] A, ∀ x, q (b j x) = x ∧ ∀ k, j ≠ k → q (b k x) = 0
  gen : ∀ P : AddSubmonoid B, (∀ j x, b j x ∈ P) → ∀ y, y ∈ P

theorem Plain.copies {ι : Type} {A : Rep.{0} R (GA K N) ⥤ ModuleCat.{0} R} (h : Plain (F ⋙ A)) (B : _ ⥤ ModuleCat.{0} R) (b : ∀ V, ι → A.obj V →ₗ[R] B.obj V)
    (c : ∀ V, IsCopies (b V)) (nb : ∀ V W (f : V ⟶ W) j x, (B.map f).hom (b V j x) = b W j ((A.map f).hom x)) : Plain (F ⋙ B) := by
  choose q same ne using fun V => (c V).proj
  have na : ∀ {V W} (f : V ⟶ W) j x, q W j ((B.map f).hom x) = (A.map f).hom (q V j x) := fun {V W} f j =>
    (c V).gen (LinearMap.eqLocus (q W j ∘ₗ (B.map f).hom) ((A.map f).hom ∘ₗ q V j)).toAddSubmonoid fun k a => by
      show q W j ((B.map f).hom _) = (A.map f).hom (q V j _)
      obtain rfl | n := eq_or_ne j k
      · rw [nb, same, same]
      · rw [nb, ne _ _ _ _ n, ne _ _ _ _ n, map_zero]
  exact .sum (fun _ : ι => h) (fun j V => q (F.obj V) j) (fun j V _ => b (F.obj V) j) (fun j _ _ f => na (F.map f) j) (fun j _ _ _ _ f => nb _ _ (F.map f) j)
    fun V _ => (c (F.obj V)).gen _ fun k a => AddSubmonoid.subset_closure ⟨k, congrArg _ (same _ k a), fun j => ne _ j a k⟩

theorem isCopies_equiv {ι A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (E : (ι →₀ A) ≃ₗ[R] B) :
    IsCopies fun j => E.toLinearMap ∘ₗ Finsupp.lsingle j := by
  refine ⟨fun j => ⟨Finsupp.lapply j ∘ₗ E.symm.toLinearMap, by simp +contextual⟩, fun P m => E.surjective.forall.2 fun z => ?_⟩
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ a b => rw [map_add]; exact add_mem a b
  | single j x => exact m j x

theorem plain_coef (off : ∀ b, (part Sᶜ b, 1, 1) ∈ 𝔅) (h : Plain (F ⋙ Sh.ind 𝔅 ⋙ bare)) : Plain (F ⋙ inducedCoefficientFunctor X S 𝔅) := by
  have : ∀ V, ∃ b : GA K N ⧸ Tr.off S (cong p K N) → indSub 𝔅 V →ₗ[R] coef S (cong p K N) (indSub 𝔅 V), IsCopies b ∧
      ∀ j f (a : GA K N), (b j f).1 a = if j = a then f.1 a else 0 := fun V => by
    obtain ⟨E, e⟩ := ExactFreeChains.exists_lattices p V off
    exact ⟨_, isCopies_equiv E, fun j f a => (e (.single j f) a).trans (by rw [Finsupp.single_apply]; split_ifs <;> rfl)⟩
  choose b c e using this
  refine h.copies (inducedCoefficientFunctor X S 𝔅) b c fun V W f j x => Subtype.ext (funext fun a => (congrArg f.hom (e V j x a)).trans (Eq.trans ?_ (e W j (indMap 𝔅 f x) a).symm))
  split_ifs
  exacts [rfl, map_zero _]

@[reducible] def chF : Rep.{0} R (GA K N) ⥤ ModuleCat.{0} R where
  obj V := .of R (sysOf X S 𝔅 V ⊥).Ch
  map f := ModuleCat.ofHom (Sys.map _ _ id (f.hom ∘ ·))
  map_id V := ModuleCat.hom_ext <| Sys.hom_ext fun s _ a m => ((isMap_sysOf X S 𝔅 (𝟙 V) le_rfl).map_of m).trans (by rw [List.map_id]; rfl)
  map_comp f g := ModuleCat.hom_ext <| Sys.hom_ext fun s n y m => by
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom]
    rw [(isMap_sysOf X S 𝔅 (f ≫ g) le_rfl).map_of m, LinearMap.comp_apply, (isMap_sysOf X S 𝔅 f le_rfl).map_of m,
      (isMap_sysOf X S 𝔅 g le_rfl).map_of ((isMap_sysOf X S 𝔅 f le_rfl).sub s n y m)]
    simp only [List.map_id]; rfl

theorem sys_sum {Γ I A : Type} [Group Γ] [AddCommGroup A] [Module R A] {Φ : Sys R Γ I A} (v : Φ.Valid) {T : Set (List I)} (ne : [] ∉ T)
    (h : ∀ s, s ≠ [] → ∃! γ, List.map (Φ.act γ) s ∈ T) (L : Set T) (live : ∀ s ∈ L, ∀ a ∈ Φ.null s, a = 0) (dead : ∀ s ∉ L, ∀ a, a ∈ Φ.null s) :
    ∃ q : ∀ j : L, Φ.Ch →ₗ[R] Φ.sub j, (∀ (j k : L) (a : Φ.sub k), (q j (Φ.of k a)).1 = if j = k then a.1 else 0) ∧
      ∀ P : AddSubmonoid Φ.Ch, (∀ (k : L) (a : Φ.sub k), Φ.of k a ∈ P) → ∀ x, x ∈ P := by
  obtain ⟨E, e⟩ := v.exists_equiv T ne h
  refine ⟨fun j => Submodule.liftQ _ .id (fun a m => Subtype.ext (live j j.2 _ m)) ∘ₗ DirectSum.component R T (Φ.Stalk ·) j ∘ₗ E.symm.toLinearMap,
    fun j k a => ?_, fun P m => E.surjective.forall.2 fun x => ?_⟩
  · simp only [← e, LinearMap.comp_apply, LinearEquiv.coe_coe, E.symm_apply_apply, ← DirectSum.apply_eq_component]
    split_ifs with n
    · subst n; rw [DirectSum.of_eq_same]; rfl
    · rw [DirectSum.of_eq_of_ne _ _ _ (Subtype.val_injective.ne n), map_zero]; rfl
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ a b => rw [map_add]; exact add_mem a b
  | of s x =>
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [e]
    by_cases l : s ∈ L
    · exact m ⟨s, l⟩ a
    · rw [Sys.of_null (dead s l _)]; exact zero_mem _

variable (N R) in
theorem exists_copies : ∃ (ι : Type) (s : ι → List (SubspaceFlagVertex K N)), ∀ (W : Type) [AddCommGroup W] [Module R W] (𝒮 : Submodule R (GA K N → W)), (X.sys 𝒮 ⊥).Valid →
    ∃ b : ι → 𝒮 →ₗ[R] (X.sys 𝒮 ⊥).Ch, IsCopies b ∧ ∀ j a, b j a = (X.sys 𝒮 ⊥).of (s j) a := by
  have key : ∀ {Γ I A : Type} [Group Γ] [AddCommGroup A] [Module R A] {Φ : Sys R Γ I A} (𝒮 : Submodule R A), Φ.Valid → Φ.sub = (fun _ => 𝒮) →
      ∀ {T : Set (List I)}, [] ∉ T → (∀ s, s ≠ [] → ∃! γ, List.map (Φ.act γ) s ∈ T) → ∀ L : Set T, (∀ s ∈ L, ∀ a ∈ Φ.null s, a = 0) → (∀ s ∉ L, ∀ a, a ∈ Φ.null s) →
      ∃ b : L → 𝒮 →ₗ[R] Φ.Ch, IsCopies b ∧ ∀ j a, b j a = Φ.of j.1.1 a := by
    rintro Γ I A _ _ _ ⟨act, ρ, _, null⟩ 𝒮 v rfl T ne h L live dead
    obtain ⟨q, e, gen⟩ := sys_sum v ne h L live dead
    exact ⟨fun j => ((Sys.isCo_of ⟨act, ρ, fun _ => 𝒮, null⟩).lin j).lm, ⟨fun j => ⟨q j, fun x => ⟨Subtype.ext ((e j j x).trans (if_pos rfl)),
      fun k n => Subtype.ext ((e j k x).trans (if_neg n))⟩⟩, gen⟩, fun _ _ => rfl⟩
  obtain ⟨T, ne, hT⟩ := (X.valid_sys (S := ∅) (U := cong p K N) (π := (⊥ : Submodule R (GA K N → R))) (A := ⊥)).exists_reps
  have act : ∀ (W : Type) [AddCommGroup W] [Module R W] (𝒮 : Submodule R (GA K N → W)), (X.sys 𝒮 ⊥).act = (· • ·) := fun _ _ _ _ => rfl
  rw [act] at hT
  obtain ⟨L, hL⟩ : ∃ L : Set T, ∀ s y, s ∈ L ↔ y ∈ X.alive ⊥ s.1 := ⟨{s | ∀ F, Shares s.1 F → F = ⊥ ∨ F = ⊤}, by simp [Side.alive, Side.Allows]⟩
  refine ⟨L, (·.1.1), fun W _ _ 𝒮 v => ?_⟩
  exact key 𝒮 v rfl ne (by rwa [act]) L (fun s l a m => funext fun y => mem_vanish.1 m y ((hL s y).1 l))
    fun s l a => mem_vanish.2 fun y m => (l ((hL s y).2 m)).elim

theorem plain_comp_chF (h : Plain (F ⋙ inducedCoefficientFunctor X S 𝔅)) : Plain (F ⋙ chF X S 𝔅) := by
  obtain ⟨ι, s, k⟩ := exists_copies N R X
  choose b c e using fun V : Rep.{0} R (GA K N) => k V (coef S (cong p K N) (indSub 𝔅 V)) X.valid_sys
  refine h.copies (chF X S 𝔅) b c fun V W f j a => ?_
  have := (isMap_sysOf X S 𝔅 f (le_refl ⊥)).map_of (s := s j) a.2
  rw [List.map_id] at this
  rw [e, e, show (((inducedCoefficientFunctor X S 𝔅).map f).hom a).1 = f.hom ∘ a.1 from rfl, ModuleCat.hom_ofHom]
  exact this

theorem plain_chains (h : PlainR F) (n : ℤ) : Plain (F ⋙ chains X S (idRel N R S) ⊥ ⋙ HomologicalComplex.eval _ _ n) := by
  have k := plain_comp_chF X S _ (plain_coef X S _ ExactFreeChains.off_id (plain_ind S h))
  generalize idRel N R S = 𝔅 at *
  have v : ∀ V, IsDifferentialGraded R (sysOf X S 𝔅 (F.obj V) ⊥).Ch := fun _ => X.valid_sys.isDifferentialGraded₂
  exact k.retract (fun V => (v V).val n) (fun V _ => ((v V).part (-n)).codRestrict ((v V).term n) ((v V).part_mem _))
    (fun _ _ f => ExactFreeChains.val_chMap X (F.map f) n) (fun V W _ _ f x => (v W).val_injective ((ExactFreeChains.val_chMap X (F.map f) n _).trans
      (((isHom_sysOf X S 𝔅 (F.map f) le_rfl).deg.map_part (v V) (v W) (-n) x).trans (by rw [add_zero]; rfl))))
    fun V _ x => (v V).val_injective ((v V).part_self ((v V).val_mem x))
end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
