import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Positions
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Hecke.AdelicOperators
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.PrincipalSeries
noncomputable section
open scoped Classical TensorProduct Pointwise
open Matrix NumberField Function
namespace ArtinAllFields.Cx
open Ch
namespace Side
variable {p N n : ℕ} [Fact p.Prime] {K R R' W : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [AddCommGroup W] [Module R W] (X : Side p K)
  {S S' : Set (Pl K)} {A A₀ A' : Set (Pos K)} {U : Subgroup (GA K N)} {π : Submodule R (GA K N → W)} {δ : Fin N → (Af K)ˣ →* Rˣ} {v w : Pl K}

theorem valid_sys : (X.sys (coef S U π) A).Valid := BorelIwasawa.valid_sys X
theorem valid_rel : (X.rel (coef S U π) A₀ A).Valid := BorelIwasawa.valid_rel X

theorem exact_rel (le : A₀ ⊆ A) :
    let i := (X.rel (coef S U π) A₀ A).map (X.sys (coef S U π) A) id id
    let r := (X.sys (coef S U π) A).map (X.sys (coef S U π) A₀) id id
    IsHom 0 i ∧ IsHom 0 r ∧ Injective i ∧ Exact i r ∧ Surjective r := by
  intro i r
  have hi : (X.rel (coef S U π) A₀ A).IsMap (X.sys (coef S U π) A) id id id :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => m.1, fun _ _ _ _ z => by rwa [List.map_id]⟩
  have hr : (X.sys (coef S U π) A).IsMap (X.sys (coef S U π) A₀) id id id :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => m, fun _ _ _ _ z => by
      rw [List.map_id]; exact fun a m => z a fun F s => (m F s).imp_right (.imp_right (le ·))⟩
  have ei {s f} (m) : i (Sys.of _ s f) = Sys.of _ s f := (hi.map_of m).trans (by simp)
  have er {s f} (m) : r (Sys.of _ s f) = Sys.of _ s f := (hr.map_of m).trans (by simp)
  refine ⟨hi.isHom X.valid_rel X.valid_sys, hr.isHom X.valid_sys X.valid_sys, ?_, LinearMap.exact_of_comp_eq_zero_of_ker_le_range
    (Sys.hom_ext fun s _ f m => (congrArg r (ei m)).trans ((er m.1).trans (Sys.of_null m.2))) ?_, fun y => ?_⟩
  · rw [← LinearMap.ker_eq_bot, hi.ker X.valid_rel X.valid_sys, Submodule.span_eq_bot]
    rintro _ ⟨s, f, -, z, rfl⟩
    exact Sys.of_null z
  · rw [hr.ker X.valid_sys X.valid_sys, Submodule.span_le]
    rintro _ ⟨s, f, m, z, rfl⟩
    exact ⟨_, ei ⟨m, z⟩⟩
  · induction y using Sys.Ch.ind with
    | of s f m => exact ⟨_, er m⟩
    | add _ _ a b => exact (LinearMap.range r).add_mem a b

theorem _root_.ArtinAllFields.Cx.exists_coef (le : S ⊆ S') (fin : S'.Finite) (hU : IsLevelSubgroup p U) : ∃ π', coef S U π = coef S' U π' := ⟨_, BorelIwasawa.coef_enlarge le hU⟩

theorem isMap_hecke (lev : IsLev p S) (hv : v ∉ S) (hA : X.IsSupp S A) (i) :
    (X.sys (coef S (cong p K N) π) A).IsMap (X.sys (coef S (cong p K N) π) A) id id (heckeP v i) := HeckeOperators.isMap_sys X lev hv hA i

theorem _root_.ArtinAllFields.Cx.heckeP_comm (lev : IsLev p S) (hv : v ∉ S) (hw : w ∉ S) (i j) {f} (hf : f ∈ coef S (cong p K N) π) :
    heckeP v i (heckeP w j f) = heckeP w j (heckeP v i f) ∧ heckeP v 0 f = f :=
  have h := HeckeOperators.sph_of lev hv hf.2.1
  ⟨h.comm (HeckeOperators.sph_of lev hw hf.2.1) i j, (h.heckeP R).trans h.zero⟩

theorem twist_heckeP (lev : IsLev p S) (hv : v ∉ S) {χ : (Af K)ˣ →* Rˣ} (h : IsClassFn S χ) (i) (f : GA K N → W) :
    X.twist (fun x => (χ x : R)) (heckeP v i f) = (χ (unif v) : R) ^ i • heckeP v i (X.twist (fun x => (χ x : R)) f) := HeckeOperators.twist X lev hv h i f

variable [Algebra ℤ_[p] R] [Algebra ℤ_[p] R']

theorem isMap_twist {χ : (Af K)ˣ →* Rˣ} (h : IsClassFn S χ) : (X.ord S (δ · * χ) A W).IsMap (X.ord S δ A W) id id (X.twist (fun x => (χ x : R))) := by
  refine ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => funext fun _ => smul_add .., fun _ _ _ => funext fun _ => smul_comm ..⟩,
    fun γ _ _ f _ => funext fun a => ?_, fun _ _ _ => BorelIwasawa.twist_mem X h, fun _ _ _ _ z => ?_⟩
  · change (χ _ : R) • f _ = (χ _ : R) • f _
    rw [id_eq, map_mul X.cls, ← map_inv, cls_emb, mul_comm (princ _), h.princ]
  · rw [List.map_id]
    exact fun a m => smul_eq_zero_of_right _ (z a m)

theorem principalSeriesAt_succ (lev : IsLev p S) (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) :
    X.principalSeriesAt W S δ = X.ind S (X.principalSeriesAt W S fun i => eps p .univ R * δ i.castSucc) (δ (.last n)) := BorelIwasawa.principalSeries_succ_eq_ind X δ

theorem exists_chart (lev : IsLev p S) : ∃ C L : Set (GA K N), IsCompact C ∧ (∀ c ∈ C, part S c = c) ∧ (∀ l ∈ L, part S l = 1) ∧
    (∀ a, ∃! x : L × C, ∃ b t, X.IsTri b t ∧ ∃ u ∈ cong p K N, a = x.1.1 * x.2.1 * part S b * part Sᶜ u) ∧
    ∀ (R W : Type) [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] (δ : Fin N → _ →* Rˣ), IsChar p S δ →
      ∃ E : X.ps W S δ ≃ₗ[R] L →₀ LocallyConstant C W, ∀ f l c, E f l c = f.1 (l * c) := BorelIwasawa.exists_chart X

theorem vanish_inter (h : IsChar p S δ) {Z : Bool → Set (GA K N)} (cl : ∀ i, IsClosed (Z i))
    (st : ∀ i, ∀ a ∈ Z i, ∀ b t, X.IsTri (part S b) t → a * b ∈ Z i) :
    X.ps W S δ ⊓ vanish R W (⋂ i, Z i) = ⨆ i, X.ps W S δ ⊓ vanish R W (Z i) := by
  refine le_antisymm (fun f m => ?_) (iSup_le fun i f m => ⟨m.1, fun a k => m.2 a (Set.mem_iInter.1 k i)⟩)
  have s (i a) (k : a ∈ Z i) (b : BorelIwasawa.standardFlagStabilizer p N S) := st i a k b _ (BorelIwasawa.isTri_tor X ⟨_, b.2.1⟩)
  obtain ⟨g, i, z, e⟩ := ((BorelIwasawa.mem_ps X).1 m.1).split BorelIwasawa.tower (cl false) (cl true) (s _) (s _) fun a k l =>
    m.2 a (Set.mem_iInter.2 (Bool.forall_bool.2 ⟨k, l⟩))
  rw [← BorelIwasawa.mem_ps] at i
  rw [iSup_bool_eq, ← sub_add_cancel f g]
  exact Submodule.add_mem_sup ⟨sub_mem m.1 i, fun a k => sub_eq_zero.2 (e a k).symm⟩ ⟨i, z⟩

theorem free_stalk (h : IsChar p S δ) (hA : X.IsSupp S A) (h₀ : X.IsSupp S A₀) (s) :
    Module.Free R ((X.ord S δ A R).Stalk s) ∧ Module.Free R ((X.rel (X.ps R S δ) A₀ A).Stalk s) :=
  let ⟨_, _, m, b, _⟩ := BorelIwasawa.bas_sys R X h (δ' := δ) (fun _ _ => rfl) (X.alive A s)
  let ⟨_, _, m', b', _⟩ := BorelIwasawa.bas_rel R X h (δ' := δ) (fun _ _ => rfl) (X.alive A₀ s) (X.alive A s)
  ⟨b.free m, b'.free m'⟩

theorem exists_tensor (h : IsChar p S δ) (hA : X.IsSupp S A) : ∃ E : W ⊗[R] (X.ord S δ A R).Ch ≃ₗ[R] (X.ord S δ A W).Ch,
    ∀ w s, ∀ f ∈ X.ps R S δ, E (w ⊗ₜ Sys.of _ s f) = Sys.of _ s (f · • w) := BorelIwasawa.tensor_sys W X h (fun _ _ => rfl) A

theorem exists_tensor_rel (h : IsChar p S δ) : ∃ E : W ⊗[R] (X.rel (X.ps R S δ) A₀ A).Ch ≃ₗ[R] (X.rel (X.ps W S δ) A₀ A).Ch,
    ∀ w s, ∀ f ∈ (X.rel (X.ps R S δ) A₀ A).sub s, E (w ⊗ₜ Sys.of _ s f) = Sys.of _ s (f · • w) := BorelIwasawa.tensor_rel W X h (fun _ _ => rfl) A₀ A

theorem exists_baseChange [Algebra R R'] (h : IsChar p S δ) (hA : X.IsSupp S A) {δ' : Fin N → (Af K)ˣ →* R'ˣ}
    (e : ∀ i x, δ' i (part S x) = algebraMap R R' (δ i (part S x))) : ∃ E : R' ⊗[R] (X.ord S δ A R).Ch ≃ₗ[R'] (X.ord S δ' A R').Ch,
    ∀ s, ∀ f ∈ X.ps R S δ, E (1 ⊗ₜ Sys.of _ s f) = Sys.of _ s (algebraMap R R' ∘ f) :=
  (BorelIwasawa.tensor_sys R' X h e A).imp fun _ k s f m => (k 1 s f m).trans (congrArg _ (funext fun _ => (Algebra.algebraMap_eq_smul_one _).symm))

theorem exists_baseChange_rel [Algebra R R'] (h : IsChar p S δ) {δ' : Fin N → (Af K)ˣ →* R'ˣ}
    (e : ∀ i x, δ' i (part S x) = algebraMap R R' (δ i (part S x))) :
    ∃ E : R' ⊗[R] (X.rel (X.ps R S δ) A₀ A).Ch ≃ₗ[R'] (X.rel (X.ps R' S δ') A₀ A).Ch,
      ∀ s, ∀ f ∈ (X.rel (X.ps R S δ) A₀ A).sub s, E (1 ⊗ₜ Sys.of _ s f) = Sys.of _ s (algebraMap R R' ∘ f) :=
  (BorelIwasawa.tensor_rel R' X h e A₀ A).imp fun _ k s f m => (k 1 s f m).trans (congrArg _ (funext fun _ => (Algebra.algebraMap_eq_smul_one _).symm))

end Side

variable {Γ I Y R R' W W' : Type} [Group Γ] [CommRing R] [CommRing R'] [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R' W'] {φ : R →+* R'}
  (w : W →ₛₗ[φ] W') (Ψ : Sys R Γ I (Y → W)) (Ψ' : Sys R' Γ I (Y → W'))

structure IsChange : Prop where
  act : Ψ.act = Ψ'.act
  eqv : ∀ γ f, w ∘ Ψ.ρ γ f = Ψ'.ρ γ (w ∘ f)
  sub : ∀ s, ∀ f ∈ Ψ.sub s, w ∘ f ∈ Ψ'.sub s
  null : ∀ s, ∀ f ∈ Ψ.null s, w ∘ f ∈ Ψ'.null s

variable {w Ψ Ψ'}
theorem IsChange.of (h : IsChange w Ψ Ψ') {s f} (hf : f ∈ Ψ.sub s) : change w Ψ Ψ' (Ψ.of s f) = Ψ'.of s (w ∘ f) :=
  Classical.epsilon_spec (BorelIwasawa.exists_change w h.act h.eqv h.sub h.null) s f hf
theorem IsChange.isHom (h : IsChange w Ψ Ψ') (v : Ψ.Valid) (v' : Ψ'.Valid) : IsHom 0 (change w Ψ Ψ') := by
  refine ⟨fun n x => Sys.mem_of_deg (change w Ψ Ψ') fun s f m l => by rw [h.of m, add_zero]; exact Sys.of_mem l, fun x => ?_⟩
  induction x using Sys.Ch.ind with
  | add _ _ a b => simp only [map_add, a, b]
  | of s f m =>
    rw [h.of m, v.d_of m, v'.d_of (h.sub s f m), ArtinSoluble.Z.K.map_cob]
    refine ArtinSoluble.Z.K.cob_congr fun t le _ => ?_
    rcases eq_or_ne t [] with rfl | ne
    · simp
    · exact (h.of (v.sub_anti ne le m)).symm

end ArtinAllFields.Cx
