import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.An.Find
open CategoryTheory HomologicalComplex Sh Function
variable {A Q M : Type} {ι : Type*} [CommRing A] [CommRing Q] [AddCommGroup M] {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} {d : ℤ} {𝒵 : Set ι}

section
variable (𝒵) (θ : ι → A) (a : ι → (Y ⟶ Y))
abbrev word (e : ι →₀ A) (i) : Module.End A (Y.homology i) := Finsupp.linearCombination A (fun T => hmap (a T) i) e

def Weak : Prop := ∃ d, ∀ e : ι →₀ A, (∀ T ∈ e.support, T ∈ 𝒵) → word a e d = 0 → Finsupp.linearCombination A θ e = 0

theorem word_apply (e v) : word a e d v = e.sum fun T c => c • hmap (a T) d v := by
  simp only [word, Finsupp.linearCombination_apply, LinearMap.finsupp_sum_apply, LinearMap.smul_apply]
end

variable (Y d) in
def cl : LinearMap.ker (Y.d d (d + 1)).hom →ₗ[A] Y.homology d :=
  (Y.liftCycles (ModuleCat.ofHom (LinearMap.ker (Y.d d (d + 1)).hom).subtype) (d + 1) (by simp) (ModuleCat.hom_ext (LinearMap.ext (·.2))) ≫ Y.homologyπ d).hom

theorem cl_eq {v : LinearMap.ker (Y.d d (d + 1)).hom} {z} (h : (Y.iCycles d).hom z = v) : cl Y d v = (Y.homologyπ d).hom z := by
  refine congrArg (Y.homologyπ d).hom ((ModuleCat.mono_iff_injective (Y.iCycles d)).1 inferInstance (.trans ?_ h.symm))
  exact congr($(Y.liftCycles_i (ModuleCat.ofHom (LinearMap.ker (Y.d d (d + 1)).hom).subtype) (d + 1) (by simp) (ModuleCat.hom_ext (LinearMap.ext (·.2)))).hom v)

theorem exists_cycle (v : LinearMap.ker (Y.d d (d + 1)).hom) : ∃ z, (Y.iCycles d).hom z = v := ⟨_, Y.i_cyclesMk v.1 (d + 1) (by simp) v.2⟩

theorem cl_onto : Surjective (cl Y d) := ((ModuleCat.epi_iff_surjective (Y.homologyπ d)).1 inferInstance).forall.2 fun z =>
  ⟨⟨(Y.iCycles d).hom z, congr($(Y.iCycles_d d (d + 1)).hom z)⟩, cl_eq rfl⟩

theorem cl_zero {v} : cl Y d v = 0 ↔ ∃ w, (Y.d (d - 1) d).hom w = v := by
  obtain ⟨z, h⟩ := exists_cycle v
  rw [cl_eq h, ← h, ← Y.toCycles_i]
  exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (ShortComplex.exact_of_g_is_cokernel (.mk _ _ (Y.toCycles_comp_homologyπ (d - 1) d))
    (Y.homologyIsCokernel (d - 1) d (by simp))) z).trans (exists_congr fun w => ((ModuleCat.mono_iff_injective (Y.iCycles d)).1 inferInstance).eq_iff.symm)

theorem map_mem (f : Y ⟶ Y') (v : LinearMap.ker (Y.d d (d + 1)).hom) : (f.f d).hom v ∈ LinearMap.ker (Y'.d d (d + 1)).hom :=
  Eq.trans congr($(f.comm d (d + 1)).hom v) ((congrArg (f.f _).hom v.2).trans (map_zero _))

theorem homologyMap_class (f : Y ⟶ Y') (v) : hmap f d (cl Y d v) = cl Y' d ⟨_, map_mem f v⟩ := by
  obtain ⟨z, h⟩ := exists_cycle v
  rw [cl_eq h, cl_eq (z := (cyclesMap f d).hom z) (Eq.trans congr($(cyclesMap_i f d).hom z) (congrArg (f.f d).hom h))]
  exact congr($(homologyπ_naturality f d).hom z)

theorem homologyMap_comp_apply₂ {Y''} (f : Y ⟶ Y') (g : Y' ⟶ Y'') (v) : hmap (f ≫ g) d v = hmap g d (hmap f d v) := congr($(homologyMap_comp f g d).hom v)
theorem homologyMap_id_eq_one : hmap (𝟙 Y) d = 1 := congr($(homologyMap_id Y d).hom)
theorem finiteComplex_homologyMap_add (f g : Y ⟶ Y') : hmap (f + g) d = hmap f d + hmap g d := congr($(homologyMap_add f g d).hom)
theorem finiteComplex_homologyMap_smul (c : A) (f : Y ⟶ Y') : hmap (c • f) d = c • hmap f d :=
  LinearMap.ext (cl_onto.forall.2 fun v => by rw [LinearMap.smul_apply, homologyMap_class, homologyMap_class, ← map_smul]; rfl)

theorem homologyMap_linearCombination_eq_word (a : ι → (Y ⟶ Y)) (e) : hmap (Finsupp.linearCombination A a e) d = word a e d :=
  Finsupp.apply_linearCombination A (⟨⟨(hmap · d), finiteComplex_homologyMap_add⟩, finiteComplex_homologyMap_smul⟩ : (Y ⟶ Y) →ₗ[A] _) a e

theorem factor {X Z : Type*} [AddCommGroup X] [Module A X] [AddCommGroup Z] [Module A Z] [Module Q M] {φ : A →+* Q} {s : X →ₗ[A] Z} (o : Surjective s)
    (f : X →ₛₗ[φ] M) (h : ∀ v, s v = 0 → f v = 0) : ∃ g : Z →ₛₗ[φ] M, ∀ v, g (s v) = f v :=
  ⟨((LinearMap.ker s).liftQ f h).comp (s.quotKerEquivOfSurjective o).symm.toLinearMap, fun _ => by simp; rfl⟩

theorem of_rankAt {f : Y ⟶ Y'} {r} (h : ArtinAllFields.OperatorCalculus.RankAt (.id A) f d r) : ∃ s : _ →ₗ[A] Fin r → A, ∀ v, s v = 0 → hmap f d (cl Y d v) = 0 := by
  obtain ⟨u, un, a, b, s, t, h⟩ := h
  rw [show RingHom.ker (.id A : A →+* A) = ⊥ from rfl, Submodule.bot_smul, Submodule.mem_bot] at h
  refine ⟨s.hom ∘ₗ Submodule.subtype _, fun v (z : s.hom v.1 = 0) => (IsUnit.smul_eq_zero (u := u) un).1 ?_⟩
  rw [homologyMap_class, ← map_smul, cl_zero]
  exact ⟨a.hom v, .symm (by simpa [z, sub_eq_zero] using congr($(h).hom v))⟩

theorem range_fg [IsNoetherianRing A] [Module A M] {u : A} {r} (h : Betti u Y r) (reg : IsSMulRegular M u) (ψ : Y.homology d →ₗ[A] M) : (LinearMap.range ψ).FG := by
  obtain ⟨k, h⟩ := h d
  obtain ⟨s, h⟩ := of_rankAt h
  obtain ⟨g, e⟩ := factor s.surjective_rangeRestrict (ψ ∘ₗ cl Y d) fun v z => reg.pow k <| by
    have := congrArg ψ (h v (congrArg Subtype.val z))
    rw [finiteComplex_homologyMap_smul, homologyMap_id_eq_one] at this; simpa using this
  refine (Submodule.fg_range g).of_le ?_
  rintro _ ⟨v, rfl⟩
  obtain ⟨v, rfl⟩ := cl_onto v
  exact ⟨_, e v⟩

theorem homologyMap_eq_zero_of_rankAt_zero {f : Y ⟶ Y'} (h : ArtinAllFields.OperatorCalculus.RankAt (.id A) f d 0) : hmap f d = 0 :=
  (of_rankAt h).elim fun _ h => LinearMap.ext (cl_onto.forall.2 fun v => h v (Subsingleton.elim ..))

variable (𝒵) in
def Top (θ : ι → A) (a : ι → (Y ⟶ Y)) : Prop := ∃ (d : ℤ) (e : ι →₀ A) (v : Y.homology d) (ℓ : _ →ₗ[A] A),
  (∃ L : Y.X d →ₗ[A] A, L ∘ₗ Submodule.subtype _ = ℓ ∘ₗ cl Y d) ∧ (∀ i > d, word a e i = 0) ∧ ∀ k : ℕ, ∀ T ∈ 𝒵, ℓ (hmap (a T) d ((word a e d ^ k) v)) = θ T

theorem Top.smul {θ : ι → A} {a : ι → (Y ⟶ Y)} (h : Top 𝒵 θ a) (c : A) : Top 𝒵 (c • θ) a :=
  let ⟨d, e, v, ℓ, x, y, z⟩ := h
  ⟨d, e, c • v, ℓ, x, y, fun k T m => by simp only [map_smul, z k T m, Pi.smul_apply]⟩

theorem top_of_proj {a : ι → (Y ⟶ Y)} {e} {v : Y.X d} {L : Y.X d →ₗ[A] A} (cyc : (Y.d d (d + 1)).hom v = 0) (coc : L ∘ₗ (Y.d (d - 1) d).hom = 0) (one : L v = 1)
    (above : ∀ i > d, ArtinAllFields.OperatorCalculus.RankAt (.id A) (Finsupp.linearCombination A a e) i 0)
    (eq : ∃ s t, (Finsupp.linearCombination A a e).f d = ModuleCat.ofHom (L.smulRight v) + s ≫ Y.d (d - 1) d + Y.d d (d + 1) ≫ t) : Top 𝒵 (fun T => L (((a T).f d).hom v)) a := by
  obtain ⟨ℓ, h⟩ := factor (cl_onto (Y := Y) (d := d)) (L ∘ₗ Submodule.subtype _) fun v z => (cl_zero.1 z).elim fun w e => (congrArg L e.symm).trans congr($coc w)
  obtain ⟨s, t, eq⟩ := eq
  have fix : word a e d (cl Y d ⟨v, LinearMap.mem_ker.2 cyc⟩) = cl Y d ⟨v, LinearMap.mem_ker.2 cyc⟩ := by
    rw [← homologyMap_linearCombination_eq_word, homologyMap_class, ← sub_eq_zero, ← map_sub, cl_zero]; exact ⟨s.hom v, by simp [eq, cyc, one]⟩
  refine ⟨d, e, cl Y d ⟨v, LinearMap.mem_ker.2 cyc⟩, ℓ, ⟨L, .symm (LinearMap.ext h)⟩, fun i l => (homologyMap_linearCombination_eq_word a e).symm.trans (homologyMap_eq_zero_of_rankAt_zero (above i l)), fun k T _ => ?_⟩
  rw [Module.End.pow_apply, iterate_fixed fix, homologyMap_class, h]; rfl

theorem Weak.down {L : Type} [Field L] [Nontrivial A] {φ : L →+* A} (C : ArtinAllFields.OperatorCalculus.Coeff φ) {Y : ArtinAllFields.OperatorCalculus.Cx L} {θ : ι → L} {a : ι → (Y ⟶ Y)}
    (h : Weak 𝒵 (φ ∘ θ) fun T => C.cx.map (a T)) : Weak 𝒵 θ a := by
  refine h.imp fun d h e s z => (map_eq_zero φ).1 (.trans (by simp [Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.sum_mapRange_index])
    (h (e.mapRange φ φ.map_zero) (fun T m => s T (Finsupp.support_mapRange m)) ?_))
  rw [← homologyMap_linearCombination_eq_word] at z ⊢
  rw [show Finsupp.linearCombination A (fun T => C.cx.map (a T)) (e.mapRange φ φ.map_zero) = C.cx.map (Finsupp.linearCombination L a e) by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp), Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, C.cx.map_sum]
    exact Finset.sum_congr rfl fun T _ => hom_ext _ _ fun i => (C.smul _ _).symm]
  generalize Finsupp.linearCombination L a e = f at z
  have inv {X X' : ModuleCat.{0} L} (g : X ⟶ X') : ∃ s : X' ⟶ X, ∀ v, g.hom (s.hom (g.hom v)) = g.hom v := by
    obtain ⟨r, e⟩ := g.hom.rangeRestrict.exists_rightInverse_of_surjective g.hom.range_rangeRestrict
    obtain ⟨s, rfl⟩ := r.exists_extend
    exact ⟨ModuleCat.ofHom s, fun v => congr(($e ⟨_, v, rfl⟩).1)⟩
  obtain ⟨s, t, k⟩ : ∃ s t, f.f d = s ≫ Y.d (d - 1) d + Y.d d (d + 1) ≫ t := by
    obtain ⟨s, hs⟩ := inv (Y.d (d - 1) d)
    obtain ⟨t, ht⟩ := inv (Y.d d (d + 1))
    refine ⟨(𝟙 _ - Y.d d (d + 1) ≫ t) ≫ f.f d ≫ s, t ≫ f.f d, ModuleCat.hom_ext (LinearMap.ext fun v => ?_)⟩
    obtain ⟨w, k⟩ := cl_zero.1 ((homologyMap_class f ⟨v - t.hom ((Y.d d (d + 1)).hom v), by simp [ht]⟩).symm.trans congr($z _))
    have := hs w
    rw [k] at this
    exact eq_add_of_sub_eq (this.trans (map_sub ..)).symm
  replace k := congrArg C.F.map k
  rw [C.F.map_add, C.F.map_comp, C.F.map_comp] at k
  exact LinearMap.ext (cl_onto.forall.2 fun v => (homologyMap_class _ v).trans (cl_zero.2 ⟨(C.F.map s).hom v.1,
    .symm (Eq.trans congr($(k).hom v.1) (add_eq_left.2 ((congrArg (C.F.map t).hom v.2).trans (map_zero _))))⟩))

theorem OccursAsMatrixCoefficient.weak {θ : ι → A} {a : ι → (Y ⟶ Y)} (h : OccursAsMatrixCoefficient 𝒵 θ fun T => hmap (a T) d) : Weak 𝒵 θ a := by
  obtain ⟨v, ℓ, h⟩ := h
  refine ⟨d, fun e s z => .trans ?_ (Eq.trans congr(ℓ ($z v)) ℓ.map_zero)⟩
  rw [word_apply, map_finsuppSum, Finsupp.linearCombination_apply]
  exact Finsupp.sum_congr fun T m => by rw [map_smul, h T (s T m)]

theorem Weak.map {θ : ι → A} {a : ι → (Y ⟶ Y)} {b : ι → (Y' ⟶ Y')} (h : Weak 𝒵 θ a) (f : HomotopyEquiv Y Y') (k : ∀ T, ArtinAllFields.OperatorCalculus.Htpy (a T ≫ f.hom) (f.hom ≫ b T)) :
    Weak 𝒵 θ b := by
  refine h.imp fun d h e s z => h e s (LinearMap.ext fun v => ?_)
  refine (map_eq_zero_iff (hmap f.hom d) (f.toHomologyIso d).toLinearEquiv.injective).1 (.trans ?_ congr($z (hmap f.hom d v)))
  rw [word_apply, word_apply, map_finsuppSum]
  exact Finsupp.sum_congr fun T _ => by rw [map_smul, ← homologyMap_comp_apply₂, ← homologyMap_comp_apply₂, hmap, (k T).some.homologyMap_eq]

theorem exists_coef {L : Type} {B : Type*} [Field L] [Ring B] [Algebra L B] [Module L M] (fg : (⊤ : Submodule L M).FG) (ρ : B →ₐ[L] Module.End L M) (t : B →ₐ[L] L)
    (h : ∀ e, ρ e = 0 → t e = 0) : ∃ (v : M) (ℓ : M →ₗ[L] L), ∀ e, ℓ (ρ e v) = t e := by
  obtain ⟨v, k⟩ : ∃ v, ∀ e, ρ e v = 0 → t e = 0 := by
    by_contra! n
    obtain ⟨s, sp⟩ := fg
    suffices ∃ e, t e ≠ 0 ∧ ∀ v ∈ s, ρ e v = 0 from this.elim fun e k => k.1 (h e (LinearMap.ext_on sp k.2))
    refine s.induction ⟨1, by simp⟩ fun v s _ ⟨e, a, b⟩ => (n (ρ e v)).elim fun f c => ⟨f * e, by simp +contextual [a, b, c]⟩
  obtain ⟨ℓ, e⟩ := (LinearMap.range_dualMap_eq_dualAnnihilator_ker (LinearMap.applyₗ v ∘ₗ ρ.toLinearMap)).ge ((Submodule.mem_dualAnnihilator t.toLinearMap).2 k)
  exact ⟨v, ℓ, LinearMap.congr_fun e⟩

theorem Weak.top {L : Type} [Field L] [Monoid ι] {Y : ArtinAllFields.OperatorCalculus.Cx L} {θ : ι → L} {a : ι → (Y ⟶ Y)} (h : Weak 𝒵 θ a) (ch : IsChr 𝒵 θ) (one : a 1 = 𝟙 _)
    (mul : ∀ T T', a (T * T') = a T' ≫ a T) {u : L} (un : IsUnit u) (pf : Perf u Y) : Top 𝒵 θ a := by
  let Z : Submonoid ι := ⟨⟨𝒵, fun a b => (ch.mul _ a _ b).1⟩, ch.one.1⟩
  obtain ⟨t, ht⟩ : ∃ t : MonoidAlgebra L Z →ₐ[L] L, ∀ T, t (.of L Z T) = θ T :=
    ⟨MonoidAlgebra.lift _ _ _ ⟨⟨(θ ·.1), ch.one.2⟩, fun a b => (ch.mul _ a.2 _ b.2).2⟩, fun _ => MonoidAlgebra.lift_of ..⟩
  have (i : ℤ) : ∃ ρ : MonoidAlgebra L Z →ₐ[L] Module.End L (Y.homology i), ∀ T, ρ (.of L Z T) = hmap (a T) i :=
    ⟨MonoidAlgebra.lift _ _ _ ⟨⟨fun T => hmap (a T.1) i, (congrArg (hmap · i) one).trans homologyMap_id_eq_one⟩,
      fun _ _ => (congrArg (hmap · i) (mul _ _)).trans (LinearMap.ext (homologyMap_comp_apply₂ _ _))⟩, fun _ => MonoidAlgebra.lift_of ..⟩
  choose ρ hρ using this
  have wd (e) : ∃ w ∈ Finsupp.supported L L 𝒵, Finsupp.linearCombination L θ w = t e ∧ ∀ i, word a w i = ρ i e := by
    refine @MonoidAlgebra.induction_on _ _ _ _ (fun e => ∃ w ∈ Finsupp.supported L L 𝒵, Finsupp.linearCombination L θ w = t e ∧ ∀ i, word a w i = ρ i e) e
      (fun T => ?_) (fun _ _ ⟨v, a, b, c⟩ ⟨w, a', b', c'⟩ => ⟨_, add_mem a a', by simp [b, b', ← c, ← c']⟩)
      fun r _ ⟨v, a, b, c⟩ => ⟨_, Submodule.smul_mem _ r a, by simp [b, ← c]⟩
    exact ⟨_, Finsupp.single_mem_supported L 1 T.2, by simp only [ht, hρ]; simp⟩
  obtain ⟨r, bt⟩ := pf
  have out (i) (n : i ∉ r.support) (e) : ρ i e = 0 := by
    obtain ⟨k, h⟩ := bt i
    have := homologyMap_eq_zero_of_rankAt_zero (Finsupp.notMem_support_iff.1 n ▸ h)
    rw [finiteComplex_homologyMap_smul, homologyMap_id_eq_one, (un.pow k).smul_eq_zero] at this
    exact eq_zero_of_zero_eq_one this.symm _
  obtain ⟨d, wk, max⟩ := Int.exists_greatest_of_bdd (P := fun i => ∀ e, ρ i e = 0 → t e = 0)
    (r.support.exists_le.imp fun _ l i k => l i (not_not.1 fun n => by simpa using k 1 (out i n _)))
    (h.imp fun d h e z => (wd e).elim fun w k => k.2.1 ▸ h w k.1 ((k.2.2 d).trans z))
  obtain ⟨e, e1, e0⟩ : ∃ e, t e = 1 ∧ ∀ i ∈ r.support, d < i → ρ i e = 0 := by
    refine r.support.induction ⟨1, by simp⟩ fun i s _ ⟨e, a, b⟩ => ?_
    by_cases l : d < i
    · obtain ⟨f, z, n⟩ := not_forall₂.1 (mt (max i) l.not_ge)
      exact ⟨(t f)⁻¹ • f * e, by simp +contextual [a, b, z, n]⟩
    · exact ⟨e, a, by simpa [l] using b⟩
  obtain ⟨v, ℓ, k⟩ := exists_coef (by simpa using range_fg (d := d) bt (un.isSMulRegular _) .id) (ρ d) t wk
  obtain ⟨w, -, -, hw⟩ := wd e
  refine ⟨d, w, v, ℓ, LinearMap.exists_extend _, fun i l => (hw i).trans (by_cases (e0 i · l) (out i · e)), fun n T m => ?_⟩
  simpa only [map_mul, map_pow, hρ, ht, e1, one_pow, mul_one, hw, Module.End.mul_apply] using k (.of L Z ⟨T, m⟩ * e ^ n)

variable (Y d) in
abbrev Coc := LinearMap.ker (Y.d (d - 1) d).hom.dualMap

variable (Y d) in
def DualCohomology₂ : Type := Coc Y d ⧸ (LinearMap.range (Y.d d (d + 1)).hom.dualMap).comap (Coc Y d).subtype

namespace DualCohomology₂
instance instAddCommGroup : AddCommGroup (DualCohomology₂ Y d) := Submodule.Quotient.addCommGroup _
instance instModule : Module A (DualCohomology₂ Y d) := Submodule.Quotient.module _

def mk : Coc Y d →ₗ[A] DualCohomology₂ Y d := Submodule.mkQ _
theorem onto : Surjective (mk (Y := Y) (d := d)) := Submodule.mkQ_surjective _
theorem mk_eq {φ ψ : Coc Y d} : mk φ = mk ψ ↔ ∃ σ : _ →ₗ[A] A, σ ∘ₗ (Y.d d (d + 1)).hom = φ.1 - ψ.1 := Submodule.Quotient.eq _

def pull (f : Y ⟶ Y') : Coc Y' d →ₗ[A] Coc Y d := (f.f d).hom.dualMap.restrict fun φ h =>
  LinearMap.ext fun v => Eq.trans congr(φ ($((f.comm (d - 1) d).symm).hom v)) (LinearMap.congr_fun (LinearMap.mem_ker.1 h) ((f.f _).hom v))

def map (f : Y ⟶ Y') : DualCohomology₂ Y' d →ₗ[A] DualCohomology₂ Y d := Submodule.mapQ _ _ (pull f) fun _ ⟨σ, h⟩ =>
  ⟨σ ∘ₗ (f.f _).hom, LinearMap.ext fun v => Eq.trans congr(σ ($((f.comm d (d + 1)).symm).hom v)) (LinearMap.congr_fun h ((f.f _).hom v))⟩

def ev (v : LinearMap.ker (Y.d d (d + 1)).hom) : DualCohomology₂ Y d →ₗ[A] A := Submodule.liftQ _ (LinearMap.applyₗ v.1 ∘ₗ (Coc Y d).subtype) fun _ ⟨σ, h⟩ =>
  (LinearMap.congr_fun h v.1).symm.trans ((congrArg σ v.2).trans σ.map_zero)

theorem ev_map (f : Y ⟶ Y') (v) : ∀ m : DualCohomology₂ Y' d, ev v (map f m) = ev ⟨_, map_mem f v⟩ m := onto.forall.2 fun _ => rfl
theorem map_comp {Y''} (f : Y ⟶ Y') (g : Y' ⟶ Y'') : ∀ m : DualCohomology₂ Y'' d, map (f ≫ g) m = map f (map g m) := onto.forall.2 fun _ => rfl
theorem map_id : ∀ m : DualCohomology₂ Y d, map (𝟙 Y) m = m := onto.forall.2 fun _ => rfl

theorem map_lin (a b : A) (f g : Y ⟶ Y') : ∀ m : DualCohomology₂ Y' d, map (a • f + b • g) m = a • map f m + b • map g m := onto.forall.2 fun φ =>
  congrArg mk (show pull _ φ = a • pull f φ + b • pull g φ from Subtype.ext (LinearMap.ext fun _ => (φ.1.map_add _ _).trans (congrArg₂ _ (φ.1.map_smul _ _) (φ.1.map_smul _ _))))

theorem map_null {f : Y ⟶ Y'} (h : ArtinAllFields.OperatorCalculus.Htpy f 0) : ∀ m : DualCohomology₂ Y' d, map f m = 0 := onto.forall.2 fun φ => by
  obtain ⟨h⟩ := h
  refine (mk_eq (φ := pull f φ) (ψ := 0)).2 ⟨φ.1 ∘ₗ (h.hom (d + 1) d).hom, LinearMap.ext fun v => ?_⟩
  have z (w) : φ.1 ((Y'.d (d - 1) d).hom w) = 0 := LinearMap.congr_fun (LinearMap.mem_ker.1 φ.2) w
  show _ = φ.1 ((f.f d).hom v) - 0
  rw [h.comm d, dNext_eq _ (i' := d + 1) rfl, prevD_eq _ (j' := d - 1) (by simp)]; simp [z]
end DualCohomology₂

variable [Algebra A Q] [IsFractionRing A Q]

theorem tens_frac : ∃ η : ∀ X : ModuleCat.{0} A, X →ₛₗ[algebraMap A Q] (ArtinAllFields.OperatorCalculus.tens (algebraMap A Q)).F.obj X,
    (∀ {X X'} (f : X ⟶ X') v, ((ArtinAllFields.OperatorCalculus.tens (algebraMap A Q)).F.map f).hom (η X v) = η X' (f.hom v)) ∧
    (∀ X v, η X v = 0 → ∃ c : nonZeroDivisors A, c.1 • v = 0) ∧ ∀ (X : ModuleCat.{0} A) w, ∃ (c : nonZeroDivisors A) (v : X), algebraMap A Q c • w = η X v := by
  have fr : @IsFractionRing A _ Q _ (algebraMap A Q).toAlgebra := by rwa [toAlgebra_algebraMap]
  generalize algebraMap A Q = φ at *
  let _ := φ.toAlgebra
  refine ⟨fun X => ⟨(TensorProduct.mk A Q X 1).toAddHom, fun c v => (map_smul (TensorProduct.mk A Q X 1) c v).trans (algebraMap_smul Q c _).symm⟩, fun _ _ => rfl,
    fun X v => (IsLocalizedModule.eq_zero_iff (nonZeroDivisors A) (TensorProduct.mk A Q X 1)).1, fun X (w : Q ⊗[A] X) => ?_⟩
  obtain ⟨⟨v, c⟩, h⟩ := IsLocalizedModule.surj (nonZeroDivisors A) (TensorProduct.mk A Q X 1) w
  exact ⟨c, v, (algebraMap_smul Q c.1 w).trans h⟩

theorem descend_tens {u : A} {r} (bt : Betti u Y' r) (un : IsUnit (algebraMap A Q u)) : letI C := (ArtinAllFields.OperatorCalculus.tens (algebraMap A Q)).cx
    ∀ w (L : DualCohomology₂ (C.obj Y') d), ∃ (c : nonZeroDivisors A) (v : _) (ψ : DualCohomology₂ Y' d),
      ∀ f : Y ⟶ Y', algebraMap A Q (DualCohomology₂.ev v (DualCohomology₂.map f ψ)) = algebraMap A Q c * DualCohomology₂.ev w (DualCohomology₂.map (C.map f) L) := by
  obtain ⟨η, nat, ker, onto⟩ := tens_frac (A := A) (Q := Q)
  generalize ArtinAllFields.OperatorCalculus.tens (algebraMap A Q) = C at *
  refine fun w => DualCohomology₂.onto.forall.2 fun L => ?_
  obtain ⟨c, v, h⟩ : ∃ (c : nonZeroDivisors A) (v : LinearMap.ker (Y.d d (d + 1)).hom), η _ v.1 = algebraMap A Q c • w.1 := by
    obtain ⟨c, v, h⟩ := onto (Y.X d) w.1
    obtain ⟨b, k⟩ := ker _ ((Y.d d (d + 1)).hom v) (by rw [← nat, ← h]; exact (algebraMap A Q c • w).2)
    exact ⟨b * c, ⟨b.1 • v, (map_smul ..).trans k⟩, ((η _).map_smulₛₗ _ _).trans (by rw [← h, Submonoid.coe_mul, map_mul]; exact smul_smul ..)⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Y'.X d →ₗ[A] Q, ∀ y, ψ y = L.1 (η _ y) :=
    let ψ : Y'.X d →ₛₗ[algebraMap A Q] Q := (show C.F.obj (Y'.X d) →ₗ[Q] Q from L.1).comp (η _)
    ⟨⟨ψ.toAddHom, fun a v => (ψ.map_smulₛₗ a v).trans (Algebra.smul_def a _).symm⟩, fun _ => rfl⟩
  have z (y) : ψ ((Y'.d (d - 1) d).hom y) = 0 := by rw [hψ, ← nat]; exact LinearMap.congr_fun (LinearMap.mem_ker.1 L.2) _
  have inj := IsFractionRing.injective A Q
  obtain ⟨b, φ, k⟩ : ∃ (b : nonZeroDivisors A) (φ : Y'.X d →ₗ[A] A), ∀ y, (Y'.d d (d + 1)).hom y = 0 → algebraMap A Q (φ y) = b.1 • ψ y := by
    obtain ⟨n, e, ue, α, β, s, t, h⟩ := bt d
    rw [show RingHom.ker (.id A : A →+* A) = ⊥ from rfl, Submodule.bot_smul, Submodule.mem_bot] at h
    obtain ⟨b, m, k⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors A) (Submodule.fg_range (M := Fin (r d) → A) (ψ ∘ₗ t.hom))
    choose φ k using fun y => k _ ⟨s.hom y, rfl⟩
    refine ⟨⟨b * (e * u ^ n), mul_mem m (mul_mem ue.mem_nonZeroDivisors (pow_mem (mem_nonZeroDivisors_of_injective inj un.mem_nonZeroDivisors) _))⟩,
      ⟨⟨φ, fun _ _ => inj (by simp only [k, map_add, smul_add])⟩, fun _ _ => inj (by simp only [k, map_smul, smul_eq_mul, map_mul]; simp [Algebra.smul_def, mul_left_comm])⟩,
      fun y cy => (k y).trans ?_⟩
    have : e • u ^ n • ψ y = ψ (t.hom (s.hom y)) := by simpa [z, cy, sub_eq_zero] using congr(ψ ($(h).hom y))
    simp only [mul_smul, this, LinearMap.comp_apply]
  refine ⟨b * c, v, DualCohomology₂.mk ⟨φ, LinearMap.ext fun y => inj ((k ((Y'.d (d - 1) d).hom y) congr($(Y'.d_comp_d (d - 1) d (d + 1)).hom y)).trans (by simp [z]))⟩,
    fun f => (k _ (map_mem f v)).trans ?_⟩
  rw [Submonoid.coe_mul, map_mul, mul_assoc, Algebra.smul_def, hψ, ← nat, h]
  exact congrArg _ ((DualCohomology₂.pull (C.cx.map f) L).1.map_smul _ w.1)

theorem exists_co {ℓ : _ →ₗ[A] A} (h : ∃ L : Y.X d →ₗ[A] A, L ∘ₗ Submodule.subtype _ = ℓ ∘ₗ cl Y d) : ∃ m : DualCohomology₂ Y d, ∀ v, DualCohomology₂.ev v m = ℓ (cl Y d v) := by
  obtain ⟨L, h⟩ := h
  exact ⟨DualCohomology₂.mk ⟨L, LinearMap.ext fun y => (LinearMap.congr_fun h ⟨(Y.d (d - 1) d).hom y, LinearMap.mem_ker.2 congr($(Y.d_comp_d (d - 1) d (d + 1)).hom y)⟩).trans
    ((congrArg ℓ (cl_zero.2 ⟨y, rfl⟩)).trans ℓ.map_zero)⟩, LinearMap.congr_fun h⟩

theorem descend_iso {𝒞 : Type*} [Category 𝒞] {F : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx A} {G : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx Q} (e : F ⋙ (ArtinAllFields.OperatorCalculus.tens (algebraMap A Q)).cx ≅ G) {X X' : 𝒞} {u : A} {r}
    (bt : Betti u (F.obj X') r) (un : IsUnit (algebraMap A Q u)) (w) {ℓ : _ →ₗ[Q] Q} (ex : ∃ L : (G.obj X').X d →ₗ[Q] Q, L ∘ₗ Submodule.subtype _ = ℓ ∘ₗ cl (G.obj X') d) :
    ∃ (c : nonZeroDivisors A) (v : _) (ψ : DualCohomology₂ (F.obj X') d), ∀ f : X ⟶ X', algebraMap A Q (DualCohomology₂.ev v (DualCohomology₂.map (F.map f) ψ)) = algebraMap A Q c * ℓ (hmap (G.map f) d w) := by
  obtain ⟨m, hm⟩ := exists_co ex
  obtain ⟨w, rfl⟩ := cl_onto w
  obtain ⟨c, v, ψ, h⟩ := descend_tens (Y := F.obj X) bt un ⟨_, map_mem (e.inv.app X) w⟩ (DualCohomology₂.map (e.hom.app X') m)
  refine ⟨c, v, ψ, fun f => (h (F.map f)).trans (congrArg _ (.symm ?_))⟩
  rw [homologyMap_class, ← hm, ← DualCohomology₂.ev_map, ← NatIso.naturality_1 e f, DualCohomology₂.map_comp, DualCohomology₂.map_comp, DualCohomology₂.ev_map]; rfl

end ArtinAllFields.EF.An.Find
