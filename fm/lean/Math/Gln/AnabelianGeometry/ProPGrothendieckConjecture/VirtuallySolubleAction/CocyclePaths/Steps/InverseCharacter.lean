import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.Steps.SingleStep
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Walls
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule Filter
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {V W A B : Type} [Group V] [Group W] [Group A] [Group B]
def inverseCharacter₃ (ψ : Pt p V) : Pt p V := invMonoidHom.comp ψ
theorem inverseCharacter_apply (ψ : Pt p V) (y) : inverseCharacter₃ ψ y = ψ y⁻¹ := (map_inv ψ y).symm
theorem mul_inverseCharacter (ψ : Pt p V) : ψ * inverseCharacter₃ ψ = 1 := MonoidHom.ext fun y => by simp [inverseCharacter_apply, ← map_mul, -map_inv]
theorem mul_inverseCharacter_mul_cancel (ψ χ : Pt p V) : χ * inverseCharacter₃ ψ * ψ = χ := by rw [mul_assoc, mul_comm _ ψ, mul_inverseCharacter, mul_one]
def coboundaryDefiningForm (ψ : Pt p V) (y : V × V) : Dual ℂ_[p] (V → ℂ_[p]) := (ψ y.2 - 1) • LinearMap.proj y.1 - (ψ y.1 - 1) • LinearMap.proj y.2
variable [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace A] [TopologicalSpace B]
theorem coboundaryDefiningForm_eq_zero_of_mem (ψ : Pt p V) (y) : ∀ c ∈ TwistedCoboundaries ψ, coboundaryDefiningForm ψ y c = 0 := fun c m => by
  obtain ⟨t, rfl⟩ := mem_bc_iff_smul.1 m
  simp [coboundaryDefiningForm, mul_comm]
theorem mem_coboundaries_of_coboundaryDefiningForm_eq_zero {ψ : Pt p V} (n : ψ ≠ 1) (c) (h : ∀ y, coboundaryDefiningForm ψ y c = 0) : c ∈ TwistedCoboundaries ψ := by
  obtain ⟨y, z⟩ := DFunLike.ne_iff.1 n
  replace z : ψ y - 1 ≠ 0 := sub_ne_zero.2 z
  refine mem_bc_iff_smul.2 ⟨c y / (ψ y - 1), funext fun x => ?_⟩
  have := h (x, y)
  simp only [coboundaryDefiningForm, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] at this
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
  field_simp
  linear_combination -this
def isAffineDiscMap (ω : Pt p V → Pt p W) : Prop := ∃ (j : W → V) (ζ : Pt p W), Continuous j ∧ ζ ∈ FiniteOrderCharacters₂ p W ∧ ∀ Ψ y, ω Ψ y = Ψ (j y) * ζ y
variable {ω ω' : Pt p V → Pt p W}
theorem isAffineDiscMap.ct (h : isAffineDiscMap ω) {Ψ : Pt p V} (c : Continuous Ψ) : Continuous (ω Ψ) := let ⟨_, _, a, b, e⟩ := h; ((c.comp a).mul (IsLocallyConstant.continuous b)).congr fun y => (e Ψ y).symm
theorem isAffineDiscMap.ch (h : isAffineDiscMap ω) {Ψ : Pt p V} (c : Ψ ∈ FiniteOrderCharacters₂ p V) : ω Ψ ∈ FiniteOrderCharacters₂ p W := let ⟨_, _, a, b, e⟩ := h
  show IsLocallyConstant _ from funext (e Ψ) ▸ (IsLocallyConstant.comp_continuous c a).mul b
theorem isAffineDiscMap_id : isAffineDiscMap fun ψ : Pt p V => ψ := ⟨id, 1, continuous_id, .const 1, fun _ _ => (mul_one _).symm⟩
theorem isAffineDiscMap_const {ζ : Pt p W} (h : ζ ∈ FiniteOrderCharacters₂ p W) : isAffineDiscMap fun _ : Pt p V => ζ := ⟨1, ζ, continuous_const, h, by simp⟩
theorem isAffineDiscMap.cp (h : isAffineDiscMap ω) (f : A →* W) (c : Continuous f) : isAffineDiscMap fun Ψ => (ω Ψ).comp f := let ⟨j, ζ, a, b, e⟩ := h
  ⟨j ∘ f, ζ.comp f, a.comp c, IsLocallyConstant.comp_continuous (g := ζ) b c, fun Ψ y => e Ψ _⟩
theorem isAffineDiscMap_comp_inl : isAffineDiscMap fun Ψ : Pt p (A × B) => Ψ.comp (.inl _ _) := isAffineDiscMap_id.cp _ (.prodMk_left 1)
theorem isAffineDiscMap_comp_inr : isAffineDiscMap fun Ψ : Pt p (A × B) => Ψ.comp (.inr _ _) := isAffineDiscMap_id.cp _ (.prodMk_right 1)
theorem isAffineDiscMap.c1 {ω : Pt p A → Pt p W} (h : isAffineDiscMap ω) : isAffineDiscMap fun Ψ : Pt p (A × B) => ω (Ψ.comp (.inl _ _)) := let ⟨j, ζ, a, b, e⟩ := h
  ⟨fun y => (j y, 1), ζ, a.prodMk continuous_const, b, fun _ y => e _ y⟩
variable [IsTopologicalGroup V] [IsTopologicalGroup W] [IsTopologicalGroup A] [IsTopologicalGroup B]
omit [IsTopologicalGroup V] in
theorem isAffineDiscMap.iv (h : isAffineDiscMap ω) : isAffineDiscMap fun Ψ => inverseCharacter₃ (ω Ψ) := let ⟨j, ζ, a, b, e⟩ := h
  ⟨fun y => j y⁻¹, inverseCharacter₃ ζ, a.comp continuous_inv, IsLocallyConstant.inv b, fun Ψ y => by rw [inverseCharacter_apply, inverseCharacter_apply, e]⟩
omit [IsTopologicalGroup W]
theorem isAffineDiscMap.ml (h : isAffineDiscMap ω) (h' : isAffineDiscMap ω') : isAffineDiscMap fun Ψ => ω Ψ * ω' Ψ := let ⟨j, ζ, a, b, e⟩ := h; let ⟨j', ζ', a', b', e'⟩ := h'
  ⟨j * j', ζ * ζ', a.mul a', IsLocallyConstant.mul b b', fun Ψ y => by simp only [MonoidHom.mul_apply, Pi.mul_apply, e, e', map_mul]; ring⟩
theorem isAffineDiscMap_prod {I : Type} (s : Finset I) {ω : I → Pt p V → Pt p W} (h : ∀ i, isAffineDiscMap (ω i)) : isAffineDiscMap fun Ψ => ∏ i ∈ s, ω i Ψ := by
  induction s using Finset.induction_on with
  | empty => exact isAffineDiscMap_const (.const 1)
  | insert i s n o => simpa only [Finset.prod_insert n] using (h i).ml o
omit [IsTopologicalGroup A] [IsTopologicalGroup B] in
theorem isAffineDiscMap.pr {α : Pt p V → Pt p A} {β : Pt p V → Pt p B} (h : isAffineDiscMap α) (h' : isAffineDiscMap β) : isAffineDiscMap fun Ψ => (α Ψ).coprod (β Ψ) := (h.cp _ continuous_fst).ml (h'.cp _ continuous_snd)
theorem hasFreeFiniteRankHomology_prod_and_pi (a : HasFreeFiniteRankHomology p A) (b : HasFreeFiniteRankHomology p B) : HasFreeFiniteRankHomology p (A × B) ∧ ∀ (I : Type) [Fintype I], HasFreeFiniteRankHomology p (I → A) :=
  let ⟨a1, a2, a3, _, _, _, a4⟩ := a; let ⟨b1, b2, b3, _, _, _, b4⟩ := b
  ⟨fv_holds₂ (exists_isUniversalCharacterBasis_prod ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩).choose_spec, fun I _ => fv_holds₂ (exists_isUniversalCharacterBasis_pi ⟨a1, a2, a3, a4⟩ I).choose_spec⟩
omit [IsTopologicalGroup V] in
theorem exists_finiteOrderCharacter_and₂ {R R' : Pt p V → Prop} (h : HoldsAtGeneralFiniteOrderPoints R) (h' : HoldsAtGeneralFiniteOrderPoints R') : ∃ ψ ∈ FiniteOrderCharacters₂ p V, R ψ ∧ R' ψ := by
  obtain ⟨S, a, b⟩ := h
  obtain ⟨S', a', b'⟩ := h'
  obtain ⟨l, c, n⟩ := exists_padicInt_hom_ne_one_on_finset (p := p) (S ∪ S') fun y m => (Finset.mem_union.1 m).elim (a y) (a' y)
  obtain ⟨k, o⟩ := ((S ∪ S').eventually_all.2 fun y m => eventually_dvd_prime_pow_padicInt (a := (l y).toAdd) (n y m)).exists
  obtain ⟨E, e, -, f⟩ := exists_padicInt_character_isPrimitiveRoot (p := p) (k + 1)
  have z : ∀ y ∈ S ∪ S', E.comp l y ≠ 1 := fun y m q => by
    have := (pow_dvd_pow_iff PadicInt.prime_p.ne_zero PadicInt.prime_p.not_isUnit).1 (((f _).1 q).trans (o y m))
    omega
  have q := IsLocallyConstant.comp_continuous e c
  have w : ∀ y, killedByPadicCharacters p y → E.comp l y = 1 := fun y m => (congrArg E (m l c)).trans E.map_one
  exact ⟨E.comp l, q, b _ q w fun y m => z y (Finset.mem_union_left _ m), b' _ q w fun y m => z y (Finset.mem_union_right _ m)⟩
variable (fv : HasFreeFiniteRankHomology p V)
include fv
theorem isDomain_boundedFunctionRing : IsDomain (Br p V) := (boundedRingNoetherianFactorial_holds p V fv).2.1.1
theorem condition_of_holdsOffThinSet (bf : BoundedFunctionRingProperties) {R : Pt p V → Prop} (h : HoldsOffThinSet R) : HoldsAtGeneralFiniteOrderPoints R := let ⟨_, _, a3, _, x, χ, a4, a5, a6⟩ := fv; (bf p V _ x χ a3 a4 a5 a6).2.1 R h
theorem eventually_pow_prime_pow_eq_one {ψ : Pt p V} (h : ψ ∈ FiniteOrderCharacters₂ p V) : ∀ᶠ n in atTop, ψ ^ p ^ n = 1 := by
  obtain ⟨e, o⟩ := fv.2.2.1 ψ.ker (IsLocallyConstant.isOpen_fiber h 1) inferInstance
  refine (eventually_ge_atTop e).mono fun n l => MonoidHom.ext fun y => ?_
  rw [← Nat.add_sub_cancel' l, pow_add, MonoidHom.pow_apply, pow_mul, ← map_pow, ← o, show ψ _ = 1 from ψ.ker.pow_index_mem y, one_pow]; rfl
omit [IsTopologicalGroup A] in
theorem finite_finiteOrderCharacters_pow_eq_one (n : ℕ) : {ζ | ζ ∈ FiniteOrderCharacters₂ p V ∧ ζ ^ p ^ n = 1}.Finite := by
  obtain ⟨a1, a2, a3, _, x, χ, a4⟩ := fv
  refine .of_finite_image (f := (· ∘ x)) ((Set.Finite.pi' fun _ => (Polynomial.nthRoots (p ^ n) (1 : ℂ_[p])).finite_toSet).subset ?_) fun a m b o e => MonoidHom.ext
    (mem_closed_subgroup_of_generators_mem₄ ⟨a1, a2, a3, a4⟩ (a.eqLocus b) (isClosed_eq (IsLocallyConstant.continuous m.1) (IsLocallyConstant.continuous o.1)) (congrFun e))
  rintro _ ⟨a, m, rfl⟩ i
  exact (Polynomial.mem_nthRoots (pow_pos (Fact.out : p.Prime).pos n)).2 ((MonoidHom.pow_apply ..).symm.trans (DFunLike.congr_fun m.2 _))
variable [CompactSpace W]
theorem isAffineDiscMap.bf (h : isAffineDiscMap ω) {φ} (m : φ ∈ BoundedCharacterFunctions p W) : φ ∘ ω ∈ BoundedCharacterFunctions p V := let ⟨j, ζ, a, b, e⟩ := h; (boundedRingNoetherianFactorial_holds p V fv).2.2.2.2.2 W j ω ζ b a e φ m
theorem holdsOffThinSet_comp_of_surjective₂ (h : isAffineDiscMap ω) (s : ∀ ψ : Pt p W, Continuous ψ → ∃ Ψ : Pt p V, Continuous Ψ ∧ ω Ψ = ψ) {R : Pt p W → Prop} (t : HoldsOffThinSet R) : HoldsOffThinSet fun Ψ => R (ω Ψ) := by
  obtain ⟨φ, m, ⟨ψ, -, c, n⟩, t⟩ := t
  obtain ⟨Ψ, d, rfl⟩ := s ψ c
  exact ⟨_, h.bf fv m, ⟨Ψ, trivial, d, n⟩, fun Ψ _ c n => t _ trivial (h.ct c) n⟩
theorem holdsOffThinSet_mul_finiteOrder {ζ : Pt p V} (z : ζ ∈ FiniteOrderCharacters₂ p V) {R : Pt p V → Prop} (t : HoldsOffThinSet R) : HoldsOffThinSet fun ψ => R (ψ * ζ) :=
  have := fv.1
  holdsOffThinSet_comp_of_surjective₂ fv (isAffineDiscMap_id.ml (isAffineDiscMap_const z)) (fun ψ c => ⟨_, (isAffineDiscMap_id.ml (isAffineDiscMap_const z).iv).ct c, mul_inverseCharacter_mul_cancel ζ ψ⟩) t
omit fv
abbrev holdsOffThinPairs (R : Pt p A → Pt p B → Prop) : Prop := HoldsOffThinSet fun Ψ : Pt p (A × B) => R (Ψ.comp (.inl _ _)) (Ψ.comp (.inr _ _))
omit [IsTopologicalGroup A] [IsTopologicalGroup B] in
theorem holdsOffThinSet_of_holdsOffThinPairs (fv : HasFreeFiniteRankHomology p V) [CompactSpace A] [CompactSpace B] {α : Pt p V → Pt p A} {β : Pt p V → Pt p B} (h : isAffineDiscMap α) (h' : isAffineDiscMap β)
    (s : ∀ (a : Pt p A) (b : Pt p B), Continuous a → Continuous b → ∃ Ψ : Pt p V, Continuous Ψ ∧ α Ψ = a ∧ β Ψ = b) {R : Pt p A → Pt p B → Prop} (t : holdsOffThinPairs R) : HoldsOffThinSet fun Ψ => R (α Ψ) (β Ψ) := by
  simpa only [MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr] using holdsOffThinSet_comp_of_surjective₂ fv (h.pr h') (fun ψ c => (s _ _ (isAffineDiscMap_comp_inl.ct c) (isAffineDiscMap_comp_inr.ct c)).imp fun Ψ o => ⟨o.1, by
    rw [o.2.1, o.2.2, MonoidHom.coprod_unique]⟩) t
theorem holdsOffThinPairs_change_of_coordinates (a : HasFreeFiniteRankHomology p A) {α β : Pt p A → Pt p A → Pt p A} (h : isAffineDiscMap fun Ψ : Pt p (A × A) => α (Ψ.comp (.inl _ _)) (Ψ.comp (.inr _ _))) (h' : isAffineDiscMap fun Ψ : Pt p (A × A) => β (Ψ.comp (.inl _ _)) (Ψ.comp (.inr _ _)))
    (s : ∀ a b : Pt p A, Continuous a → Continuous b → ∃ u v : Pt p A, Continuous u ∧ Continuous v ∧ α u v = a ∧ β u v = b) {R : Pt p A → Pt p A → Prop} (t : holdsOffThinPairs R) : holdsOffThinPairs fun u v => R (α u v) (β u v) :=
  have := a.1
  holdsOffThinSet_of_holdsOffThinPairs (hasFreeFiniteRankHomology_prod_and_pi a a).1 h h' (fun a b c d => let ⟨u, v, e, f, g⟩ := s a b c d; ⟨u.coprod v, e.fst'.mul f.snd', by simpa using g⟩) t
theorem holdsOffThinSet_fibres_of_holdsOffThinPairs (bf : BoundedFunctionRingProperties) (a : HasFreeFiniteRankHomology p A) (b : HasFreeFiniteRankHomology p B) {R : Pt p A → Pt p B → Prop} (t : holdsOffThinPairs R) : HoldsOffThinSet fun u => u ∈ FiniteOrderCharacters₂ p A → HoldsOffThinSet (R u) := by
  have := a.1
  have := b.1
  obtain ⟨φ, m, n, t⟩ := t
  have o := condition_of_holdsOffThinSet (hasFreeFiniteRankHomology_prod_and_pi a b).1 bf (R := (φ · ≠ 0)) ⟨φ, m, n, fun _ _ _ => id⟩
  obtain ⟨Ψ, c, n, -⟩ := exists_finiteOrderCharacter_and₂ o o
  refine ⟨_, (isAffineDiscMap_id.pr (isAffineDiscMap_const (isAffineDiscMap_comp_inr.ch c))).bf a m, ⟨_, trivial, isAffineDiscMap_comp_inl.ct (IsLocallyConstant.continuous c), by simpa using n⟩, fun u _ _ n d =>
    ⟨_, ((isAffineDiscMap_const d).pr isAffineDiscMap_id).bf b m, ⟨_, trivial, isAffineDiscMap_comp_inr.ct (IsLocallyConstant.continuous c), n⟩, fun v _ e n => ?_⟩⟩
  simpa using t _ trivial (((isAffineDiscMap_const d).pr isAffineDiscMap_id).ct e) n
omit [IsTopologicalGroup A] [IsTopologicalGroup V]
theorem isAffineDiscMap_comp_mulSingle {I : Type} [DecidableEq I] (i : I) : isAffineDiscMap fun Ψ : Pt p (I → A) => Ψ.comp (MonoidHom.mulSingle (fun _ => A) i) := isAffineDiscMap_id.cp _ (show Continuous fun x : A => (Pi.mulSingle i x : I → A) from @continuous_mulSingle I (fun _ => A) _ _ _ i)
theorem exists_continuous_comp_mulSingle_eq₂ {I : Type} [Fintype I] [DecidableEq I] (u : I → Pt p A) (c : ∀ i, Continuous (u i)) : ∃ Ψ : Pt p (I → A), Continuous Ψ ∧ ∀ i, Ψ.comp (MonoidHom.mulSingle (fun _ => A) i) = u i :=
  ⟨∏ i, (u i).comp (Pi.evalMonoidHom _ i), (continuous_finsetProd Finset.univ fun i _ => (c i).comp (continuous_apply i)).congr fun y => by rw [MonoidHom.finsetProd_apply]; rfl, fun i => MonoidHom.ext fun y => by
    rw [MonoidHom.comp_apply, MonoidHom.finsetProd_apply, Finset.prod_eq_single i (fun k _ n => by simp [n]) (by simp)]; simp⟩
theorem holdsOffThinSet_comp_mulSingle [IsTopologicalGroup A] (a : HasFreeFiniteRankHomology p A) {I : Type} [Fintype I] [DecidableEq I] (i : I) {R : Pt p A → Prop} (t : HoldsOffThinSet R) : HoldsOffThinSet fun Ψ : Pt p (I → A) => R (Ψ.comp (MonoidHom.mulSingle (fun _ => A) i)) :=
  have := a.1
  holdsOffThinSet_comp_of_surjective₂ ((hasFreeFiniteRankHomology_prod_and_pi a a).2 I) (isAffineDiscMap_comp_mulSingle i) (fun ψ c => (exists_continuous_comp_mulSingle_eq₂ (fun _ => ψ) fun _ => c).imp fun _ o => ⟨o.1, o.2 i⟩) t
theorem holdsOffThinSet_comp_mulSingle_pair [IsTopologicalGroup A] (a : HasFreeFiniteRankHomology p A) {I : Type} [Fintype I] [DecidableEq I] {i i' : I} (n : i ≠ i') {R : Pt p A → Pt p A → Prop} (t : holdsOffThinPairs R) : HoldsOffThinSet fun Ψ : Pt p (I → A) => R (Ψ.comp (MonoidHom.mulSingle (fun _ => A) i)) (Ψ.comp (MonoidHom.mulSingle (fun _ => A) i')) :=
  have := a.1
  holdsOffThinSet_of_holdsOffThinPairs ((hasFreeFiniteRankHomology_prod_and_pi a a).2 I) (isAffineDiscMap_comp_mulSingle i) (isAffineDiscMap_comp_mulSingle i') (fun u v c d => (exists_continuous_comp_mulSingle_eq₂ (fun k => if k = i then u else v) fun _ => by split_ifs <;> assumption).imp fun _ o => ⟨o.1, by simp [o.2, n.symm]⟩) t
variable (p V) in
def boundedFunctionSubring : Subring (Pt p V → ℂ_[p]) := { (BoundedCharacterFunctions p V).toAddSubgroup with mul_mem' := mul_mem_boundedFunctions, one_mem' := mem_boundedFunctions_congr (character_apply_mem_boundedFunctions 1) (by simp) }
theorem det_mem_boundedFunctions {I : Type} [Fintype I] [DecidableEq I] {M : Pt p V → Matrix I I ℂ_[p]} (h : ∀ i j, (M · i j) ∈ BoundedCharacterFunctions p V) : (fun Ψ => (M Ψ).det) ∈ BoundedCharacterFunctions p V := by
  have : (fun Ψ => (M Ψ).det) = ∑ σ : Equiv.Perm I, (σ.sign : ℤ) • ∏ i, (M · (σ i) i) := funext fun Ψ => by simp [Matrix.det_apply', Finset.prod_apply]
  rw [this]
  exact (boundedFunctionSubring p V).sum_mem fun σ _ => (boundedFunctionSubring p V).zsmul_mem ((boundedFunctionSubring p V).prod_mem fun i _ => h _ _) _
def preservesBoundedSections {O : Type} (T : Pt p V → End ℂ_[p] (O → ℂ_[p])) : Prop := ∀ c : Pt p V → O → ℂ_[p], (∀ y, (c · y) ∈ BoundedCharacterFunctions p V) → ∀ y, (fun Ψ => T Ψ (c Ψ) y) ∈ BoundedCharacterFunctions p V
theorem preservesBoundedSections_list_prod {O I : Type} {T : I → Pt p V → End ℂ_[p] (O → ℂ_[p])} (h : ∀ i, preservesBoundedSections (T i)) (L : List I) : preservesBoundedSections fun Ψ => (L.map (T · Ψ)).prod := by
  induction L with
  | nil => exact fun _ => id
  | cons a L i => exact fun c m => by simpa only [List.map_cons, List.prod_cons, End.mul_apply] using h a _ (i c m)
theorem preservesBoundedSections_reverseOrderedProduct {O : Type} {T : ℕ → Pt p V → End ℂ_[p] (O → ℂ_[p])} (h : ∀ i, preservesBoundedSections (T i)) (m : ℕ) : preservesBoundedSections fun Ψ => reverseOrderedProduct (T · Ψ) m := by
  simpa only [reverseOrderedProduct, List.map_reverse] using preservesBoundedSections_list_prod h (List.range m).reverse
theorem coboundaryDefiningForm_mem_boundedFunctions {χ : Pt p V → Pt p A} (h : ∀ y, (χ · y) ∈ BoundedCharacterFunctions p V) {c : Pt p V → A → ℂ_[p]} (m : ∀ y, (c · y) ∈ BoundedCharacterFunctions p V) (y) : (fun Ψ => coboundaryDefiningForm (χ Ψ) y (c Ψ)) ∈ BoundedCharacterFunctions p V :=
  sub_mem (mul_mem_boundedFunctions (sub_mem (h y.2) (boundedFunctionSubring p V).one_mem) (m y.1)) (mul_mem_boundedFunctions (sub_mem (h y.1) (boundedFunctionSubring p V).one_mem) (m y.2))
end ProPGrothendieck.VirtuallySolubleAction
