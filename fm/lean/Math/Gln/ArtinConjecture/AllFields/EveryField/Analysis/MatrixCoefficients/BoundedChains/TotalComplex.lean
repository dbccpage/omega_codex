import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.Patching
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplex
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.Core
open CategoryTheory Sh Ch _root_.ArtinAllFields.Cx Filter
variable {R : Type} [CommRing R] {n : ℤ}

section
variable {C : ℤ → Type} [∀ a, AddCommGroup (C a)] [∀ a, Module R (C a)] [∀ a, DifferentialGrading (C a)] {δ : ∀ a, C a →ₗ[R] C (a + 1)} {Y : ArtinAllFields.OperatorCalculus.Cx R} {ι : ∀ a n, C a →ₗ[R] Y.X n}
  {β : ∀ a, Submodule R (C a)}

variable (ι β n) in
def boundedTotalSubmodule : Submodule R (Y.X n) := .span R {v | ∃ a, ∃ x ∈ DifferentialGrading.X (a - n), x ∈ β a ∧ ι a n x = v}

variable (δ ι) in
structure IsTot : Prop where
  dg : ∀ a, IsDifferentialGraded R (C a)
  deg : ∀ a, Deg 0 (δ a)
  top : ∀ n, boundedTotalSubmodule n ι ⊤ = ⊤
  desc : ∀ n n' (Z : ∀ a, Module.End R (C a)), ∃ f : Y.X n →ₗ[R] Y.X n', ∀ a, ∀ x ∈ DifferentialGrading.X (a - n), f (ι a n x) = ι a n' (Z a x)
  d_eq : ∀ a n n', n + 1 = n' → ∀ x ∈ DifferentialGrading.X (a - n), (Y.d n n').hom (ι a n x) = ι (a + 1) n' (δ a x) + (a.negOnePow : ℤ) • ι a n' (d x)

theorem eqOn {n'} {f g : Y.X n →ₗ[R] Y.X n'} (h : ∀ a, ∀ x ∈ DifferentialGrading.X (a - n), x ∈ β a → f (ι a n x) = g (ι a n x)) : ∀ v ∈ boundedTotalSubmodule n ι β, f v = g v :=
  fun _ m => LinearMap.eqOn_span (by rintro _ ⟨a, x, m, k, rfl⟩; exact h a x m k) m

theorem cast_mem {M : Type} [AddCommGroup M] [DifferentialGrading M] {x : M} {a b} (m : x ∈ DifferentialGrading.X a) (h : a = b := by omega) : x ∈ DifferentialGrading.X b := h ▸ m

namespace IsTot
variable (t : IsTot δ ι) {Z : ∀ a, Module.End R (C a)} {f g : Y.X n →ₗ[R] Y.X n}
include t

theorem ext (h : ∀ a, ∀ x ∈ DifferentialGrading.X (a - n), f (ι a n x) = g (ι a n x)) : f = g :=
  LinearMap.ext fun v => eqOn (β := ⊤) (fun a x m _ => h a x m) v (t.top n ▸ trivial)

theorem adm (nat : ∀ a x, Z (a + 1) (δ a x) = δ a (Z a x)) (deg : ∀ a, Deg 0 (Z a)) (comm : ∀ a, ∀ x ∈ β a, d (Z a x) = Z a (d x))
    (e : ∀ a, ∀ x ∈ DifferentialGrading.X (a - n), f (ι a n x) = ι a n (Z a x)) : CommutesWithDifferentialOn (boundedTotalSubmodule n ι β) f := by
  obtain ⟨g, h⟩ := t.desc (n + 1) (n + 1) Z
  refine ⟨g, eqOn (f := (Y.d n _).hom ∘ₗ f) (g := g ∘ₗ (Y.d n _).hom) fun a x m k => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, e a x m, t.d_eq a n _ rfl x m, t.d_eq a n _ rfl _ (cast_mem (deg a m)), map_add, map_zsmul,
    h _ _ (cast_mem (t.deg a m)), h _ _ (cast_mem ((t.dg a).d_mem m)), nat, comm a x k]

theorem isNullHomotopicOn_boundedTotal (nat : ∀ a x, Z (a + 1) (δ a x) = δ a (Z a x)) (deg : ∀ a, Deg 1 (Z a))
    (e : ∀ a, ∀ x ∈ DifferentialGrading.X (a - n), x ∈ β a → f (ι a n x) = ι a n (d (Z a x) + Z a (d x))) : IsNullHomotopicOn (boundedTotalSubmodule n ι β) f := by
  choose g h using fun n n' => t.desc n n' fun a => (a.negOnePow : ℤ) • Z a
  refine ⟨g _ _, g _ _, eqOn (g := (Y.d (n - 1) n).hom ∘ₗ g _ _ + g _ _ ∘ₗ (Y.d n (n + 1)).hom) fun a x m k => ?_⟩
  simp only [LinearMap.smul_apply, map_zsmul] at h
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, e a x m k, h _ _ a x m, map_zsmul, t.d_eq a n _ rfl x m,
    t.d_eq a _ n (by omega) _ (cast_mem (deg a m)), map_add (g _ _), map_zsmul, h _ _ _ _ (cast_mem (t.deg a m)), h _ _ _ _ (cast_mem ((t.dg a).d_mem m)), nat,
    Int.negOnePow_succ]
  obtain u | u := Int.units_eq_one_or a.negOnePow <;> simp only [u, map_add, Units.val_neg, Units.val_one] <;> module

theorem ret {H : ∀ a, ℕ → Module.End R (C a)} (nat : ∀ m a x, H (a + 1) m (δ a x) = δ a (H a m x)) (deg : ∀ m a, Deg 1 (H a m))
    (mem : ∀ a x, ∀ᶠ m in atTop, x - d (H a m x) - H a m (d x) ∈ β a) : HomotopyRetractsOnto (boundedTotalSubmodule n ι β) := by
  choose r h using fun m => t.desc n n fun a => (t.dg a).dLin ∘ₗ H a m + H a m ∘ₗ (t.dg a).dLin
  refine ⟨r, fun m => t.top n ▸ t.isNullHomotopicOn_boundedTotal (β := ⊤) (Z := (H · m)) (nat m) (deg m) fun a x k _ => h m a x k, fun v => ?_⟩
  have : v ∈ boundedTotalSubmodule n ι ⊤ := t.top n ▸ trivial
  induction this using Submodule.span_induction with
  | zero => simp
  | add x y _ _ a b => exact (a.and b).mono fun m h => by rw [map_add, add_sub_add_comm]; exact add_mem h.1 h.2
  | smul c x _ a => exact a.mono fun m h => by rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ c h
  | mem v k =>
    obtain ⟨a, x, k, -, rfl⟩ := k
    refine (mem a x).mono fun m b => Submodule.subset_span ⟨a, _, sub_mem (sub_mem k (cast_mem ((t.dg a).d_mem (deg m a k)))) (cast_mem (deg m a ((t.dg a).d_mem k))), b, ?_⟩
    rw [h m a x k, sub_sub, map_sub]; rfl

end IsTot
end

theorem exists_retraction_supportedChains {Γ I A : Type} [AddCommGroup A] [Module R A] {Φ : Sys R Γ I A} (h : IsDifferentialGraded R Φ.Ch) (b) : ∃ f : Φ.Ch →ₗ[R] h.cx.X b, ∀ y, f (h.val b y) = y := by
  refine ⟨(Φ.scale fun k => if k = -b then 1 else 0).codRestrict (h.term b) fun x => ?_, fun y => Subtype.ext ((Sys.scale_apply _ (h.val_mem y)).trans (by simp; rfl))⟩
  induction x using Sys.Ch.ind with
  | add x y a b => rw [map_add]; exact add_mem a b
  | of s a _ =>
    rw [Sys.scale_apply _ (Sys.of_mem (n := s.length - 1) (by simp))]
    split_ifs with e
    · exact Submodule.smul_mem _ _ (Sys.of_mem (by omega))
    · simp

theorem exists_tot {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K) (S : Set (Pl K)) (τ : RepCochainComplex R (GA K N)) :
    ∃ ι : ∀ a n, SystemChains X S (τ.X a) →ₗ[R] ((tot (chains X S (idRel N R S) ∅)).obj τ).X n, IsTot (fun a => cm X S (τ.d a (a + 1))) ι ∧ ∀ a n, ∀ x ∈ DifferentialGrading.X (a - n),
      (∀ f : τ ⟶ τ, (((tot _).map f).f n).hom (ι a n x) = ι a n (cm X S (f.f a) x)) ∧
      ∀ T : Oper N R X S, (((totMap (T.nat _ _)).app τ).f n).hom (ι a n x) = ι a n (T.ch (coefOf X S _) x) := by
  have dg (a) : IsDifferentialGraded R (SystemChains X S (τ.X a)) := X.valid_sys.isDifferentialGraded₂
  let Φ := chains X S (idRel N R S) ∅
  obtain ⟨val, pr, inv, mem, ex, vd, vm, vo⟩ : ∃ (val : ∀ a b, (Φ.obj (τ.X a)).X b →ₗ[R] SystemChains X S (τ.X a)) (pr : ∀ a b, SystemChains X S (τ.X a) →ₗ[R] (Φ.obj (τ.X a)).X b),
      (∀ a b y, pr a b (val a b y) = y) ∧ (∀ a b y, val a b y ∈ DifferentialGrading.X (-b)) ∧ (∀ a n, ∀ x ∈ DifferentialGrading.X (a - n), ∃ b y, a + b = n ∧ val a b y = x) ∧
      (∀ a b y, val a _ (((Φ.obj _).d b (b + 1)).hom y) = d (val a b y)) ∧
      (∀ a a' b (f : τ.X a ⟶ τ.X a') y, val a' b (((Φ.map f).f b).hom y) = cm X S f (val a b y)) ∧
      ∀ a b (T : Oper N R X S) y, val a b ((((T.nat _ _).app _).f b).hom y) = T.ch (coefOf X S _) (val a b y) := by
    choose pr e using fun a => exists_retraction_supportedChains (dg a)
    refine ⟨fun a => (dg a).val, pr, e, fun a _ => (dg a).val_mem, fun a n x m => ⟨n - a, ⟨x, (cast_mem m : x ∈ DifferentialGrading.X (-(n - a)))⟩, by omega, rfl⟩, fun a _ => (dg a).val_d rfl,
      fun a a' _ f => (dg a).val_toHom (dg a') (isHom_sysOf X S _ f le_rfl), fun a b T y => ?_⟩
    rw [show (T.nat _ _).app _ = T.1 (coefOf X S (τ.X a)) from dif_pos _]
    exact (T.chainMap_val (coefOf X S _) b y).symm
  obtain ⟨ι, e⟩ : ∃ ι : ∀ a n, SystemChains X S (τ.X a) →ₗ[R] ((tot Φ).obj τ).X n, ∀ {a b n}, a + b = n → ∀ y, ι a n (val a b y) = (totOf Φ τ a b n).hom y :=
    ⟨fun a n => (totOf Φ τ a (n - a) n).hom ∘ₗ pr _ _, fun {a b n} h y => by obtain rfl : b = n - a := (by omega); rw [LinearMap.comp_apply, inv]⟩
  refine ⟨ι, ⟨dg, fun a => (isHom_sysOf X S _ _ le_rfl).deg, fun n => eq_top_iff.2 fun v _ => ?_,
    fun n n' Z => ⟨(totDesc Φ n fun a b => ModuleCat.ofHom (ι a n' ∘ₗ Z a ∘ₗ val a b)).hom, fun a x m => ?_⟩, fun a n n' h x m => ?_⟩, fun a n x m => ?_⟩
  · exact tot_induction v (fun a b h y => Submodule.subset_span ⟨a, _, cast_mem (mem a b y), trivial, e h y⟩) fun _ _ => add_mem
  all_goals obtain ⟨b, y, k, rfl⟩ := ex a n x m; rw [e k]
  · exact congr($(totOf_desc (Φ := Φ) (V := τ) k fun a b => ModuleCat.ofHom (ι a n' ∘ₗ Z a ∘ₗ val a b)).hom y)
  · rw [← vd, ← vm, e (by omega), e (by omega)]
    exact congr($(totOf_d (Φ := Φ) (V := τ) k rfl rfl h).hom y)
  · refine ⟨fun f => ?_, fun T => ?_⟩
    · rw [← vm, e k]; exact congr($(totOf_map (Φ := Φ) (a := a) (b := b) (n := n) f).hom y)
    · rw [← vo, e k]; exact congr($(totOf_totMap (Φ := Φ) (V := τ) (a := a) (b := b) (n := n) (T.nat _ _)).hom y)

end ArtinAllFields.EF.An.Core
