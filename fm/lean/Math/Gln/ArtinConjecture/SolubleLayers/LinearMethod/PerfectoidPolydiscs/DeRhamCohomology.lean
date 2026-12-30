import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.CompactSupportCohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ClassCalculus
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)}

theorem IsProper.of_closedIn {V : Set (Pt p R)} (h : ClosedIn V Z) : IsProper (.id _ _) V Z := by
  obtain ⟨A, hA, rfl⟩ := h
  refine ⟨fun x h => h.1, fun W hW c => ?_⟩
  convert c.inter_right hA using 1
  exact Set.ext fun x => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hW h.1, h.2⟩, h.1⟩⟩

theorem IsProper.of_bijective (b : Function.Bijective f) (h : ∀ x, x.comap f ∈ Z ↔ x ∈ Z') : IsProper f Z' Z := by
  let e := AlgEquiv.ofBijective f b
  have l (x : Pt p S) : (x.comap f).comap e.symm.toAlgHom = x := Pt.ext fun a => congrArg x (e.apply_symm_apply a)
  have r (x : Pt p R) : (x.comap e.symm.toAlgHom).comap f = x := Pt.ext fun a => congrArg x (e.symm_apply_apply a)
  refine ⟨fun x => (h x).2, fun W hW c => ?_⟩
  convert c.image (Pt.continuous_comap e.symm.toAlgHom) using 1
  refine Set.ext fun x => ⟨fun k => ⟨_, k.2, l x⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  rw [← r y] at hy
  exact ⟨(h _).1 (hW hy), hy⟩

variable (Z) (k : ℤ)
def CompactSupportDeRham.closed : Submodule ℂ_[p] (AlexanderSpanierDeRhamCochain p R) where
  carrier := {φ | deRhamComplex.Closed Z k φ}
  zero_mem' := Cx.Closed.zero
  add_mem' := Cx.Closed.add
  smul_mem' c _ h := Cx.Closed.smul h c
def CompactSupportDeRham.exact : Submodule ℂ_[p] (CompactSupportDeRham.closed Z k) where
  carrier := {φ | deRhamComplex.Exact Z k φ.1}
  zero_mem' := Cx.Exact.zero
  add_mem' := Cx.Exact.add
  smul_mem' c _ h := Cx.Exact.smul h c

def CompactSupportDeRham : Type := CompactSupportDeRham.closed Z k ⧸ CompactSupportDeRham.exact Z k
instance : AddCommGroup (CompactSupportDeRham Z k) := inferInstanceAs (AddCommGroup (_ ⧸ CompactSupportDeRham.exact Z k))
instance : Module ℂ_[p] (CompactSupportDeRham Z k) := inferInstanceAs (Module ℂ_[p] (_ ⧸ CompactSupportDeRham.exact Z k))

namespace CompactSupportDeRham
def mk : closed Z k →ₗ[ℂ_[p]] CompactSupportDeRham Z k := (exact Z k).mkQ
open Classical in
def cls (φ : AlexanderSpanierDeRhamCochain p R) : CompactSupportDeRham Z k := if h : deRhamComplex.Closed Z k φ then mk Z k ⟨φ, h⟩ else 0
variable {Z k} {φ ψ : AlexanderSpanierDeRhamCochain p R}
theorem cls_eq (h : deRhamComplex.Closed Z k φ) : cls Z k φ = mk Z k ⟨φ, h⟩ := dif_pos h
theorem exists_cls (a : CompactSupportDeRham Z k) : ∃ φ, deRhamComplex.Closed Z k φ ∧ cls Z k φ = a := by
  obtain ⟨φ, rfl⟩ := (exact Z k).mkQ_surjective a
  exact ⟨φ.1, φ.2, cls_eq φ.2⟩
theorem cls_add (h : deRhamComplex.Closed Z k φ) (h' : deRhamComplex.Closed Z k ψ) : cls Z k (φ + ψ) = cls Z k φ + cls Z k ψ := by
  rw [cls_eq h, cls_eq h', cls_eq (h.add h'), ← map_add]; rfl
theorem cls_sub (h : deRhamComplex.Closed Z k φ) (h' : deRhamComplex.Closed Z k ψ) : cls Z k (φ - ψ) = cls Z k φ - cls Z k ψ := by
  rw [eq_sub_iff_add_eq, ← cls_add (h.sub h') h', sub_add_cancel]
theorem cls_smul (h : deRhamComplex.Closed Z k φ) (c : ℂ_[p]) : cls Z k (c • φ) = c • cls Z k φ := by
  rw [cls_eq h, cls_eq (h.smul c), ← map_smul]; rfl
theorem cls_eq_zero (h : deRhamComplex.Closed Z k φ) : cls Z k φ = 0 ↔ deRhamComplex.Exact Z k φ := by
  rw [cls_eq h]; exact Submodule.Quotient.mk_eq_zero (exact Z k)

structure RepresentsClass₃ (φ : AlexanderSpanierDeRhamCochain p R) (a : CompactSupportDeRham Z k) : Prop where
  closed : deRhamComplex.Closed Z k φ
  eq : cls Z k φ = a
theorem is (h : deRhamComplex.Closed Z k φ) : RepresentsClass₃ φ (cls Z k φ) := ⟨h, rfl⟩
def out (a : CompactSupportDeRham Z k) : AlexanderSpanierDeRhamCochain p R := (exists_cls a).choose
theorem is_out (a : CompactSupportDeRham Z k) : RepresentsClass₃ a.out a := ⟨(exists_cls a).choose_spec.1, (exists_cls a).choose_spec.2⟩

def lift {V : Type} [AddCommGroup V] [Module ℂ_[p] V] (T : AlexanderSpanierDeRhamCochain p R → V)
    (add : ∀ φ ψ, deRhamComplex.Closed Z k φ → deRhamComplex.Closed Z k ψ → T (φ + ψ) = T φ + T ψ) (smul : ∀ φ, deRhamComplex.Closed Z k φ → ∀ c : ℂ_[p], T (c • φ) = c • T φ)
    (zero : ∀ φ, deRhamComplex.Exact Z k φ → T φ = 0) : CompactSupportDeRham Z k →ₗ[ℂ_[p]] V :=
  (exact Z k).liftQ ⟨⟨fun φ => T φ.1, fun φ ψ => add _ _ φ.2 ψ.2⟩, fun c φ => smul _ φ.2 c⟩ fun _ h => zero _ h

variable (k) in
def map (h : IsProper f Z' Z) : CompactSupportDeRham Z k →ₗ[ℂ_[p]] CompactSupportDeRham Z' k :=
  lift (fun φ => cls Z' k (AlexanderSpanierDeRhamCochain.map f φ)) (fun _ _ a b => by rw [map_add, cls_add (a.map h) (b.map h)])
    (fun _ a c => by rw [map_smul, cls_smul (a.map h)]) fun _ a => (cls_eq_zero (isSoft_deRham.closed (a.map h))).2 (a.map h)

variable (k) in
def res {V : Set (Pt p R)} (h : ClosedIn V Z) : CompactSupportDeRham Z k →ₗ[ℂ_[p]] CompactSupportDeRham V k := map k (.of_closedIn h)

namespace RepresentsClass₃
variable {a b : CompactSupportDeRham Z k}
theorem zero : RepresentsClass₃ 0 (0 : CompactSupportDeRham Z k) := ⟨.zero, (cls_eq_zero .zero).2 .zero⟩
theorem add (h : RepresentsClass₃ φ a) (h' : RepresentsClass₃ ψ b) : RepresentsClass₃ (φ + ψ) (a + b) := ⟨h.1.add h'.1, by rw [cls_add h.1 h'.1, h.2, h'.2]⟩
theorem sub (h : RepresentsClass₃ φ a) (h' : RepresentsClass₃ ψ b) : RepresentsClass₃ (φ - ψ) (a - b) := ⟨h.1.sub h'.1, by rw [cls_sub h.1 h'.1, h.2, h'.2]⟩
theorem smul (h : RepresentsClass₃ φ a) (c : ℂ_[p]) : RepresentsClass₃ (c • φ) (c • a) := ⟨h.1.smul c, by rw [cls_smul h.1, h.2]⟩
theorem sum {ι : Type} (s : Finset ι) {φ : ι → AlexanderSpanierDeRhamCochain p R} {a : ι → CompactSupportDeRham Z k} (h : ∀ i, RepresentsClass₃ (φ i) (a i)) : RepresentsClass₃ (∑ i ∈ s, φ i) (∑ i ∈ s, a i) := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons i s _ ih => rw [Finset.sum_cons, Finset.sum_cons]; exact (h i).add ih
theorem unique (h : RepresentsClass₃ φ a) (h' : RepresentsClass₃ φ b) : a = b := h.2.symm.trans h'.2
theorem exact_iff (h : RepresentsClass₃ φ a) : deRhamComplex.Exact Z k φ ↔ a = 0 := by rw [← h.2, cls_eq_zero h.1]
theorem eq_iff (h : RepresentsClass₃ φ a) (h' : RepresentsClass₃ ψ b) : deRhamComplex.Exact Z k (φ - ψ) ↔ a = b := (h.sub h').exact_iff.trans sub_eq_zero
theorem lift {V : Type} [AddCommGroup V] [Module ℂ_[p] V] (h : RepresentsClass₃ φ a) (T : AlexanderSpanierDeRhamCochain p R → V) (h1 h2 h3) : CompactSupportDeRham.lift T h1 h2 h3 a = T φ := by
  rw [← h.2, cls_eq h.1]; rfl
theorem map (h : RepresentsClass₃ φ a) (hf : IsProper f Z' Z) : RepresentsClass₃ (AlexanderSpanierDeRhamCochain.map f φ) (CompactSupportDeRham.map k hf a) :=
  ⟨h.1.map hf, (h.lift (fun φ => cls Z' k (AlexanderSpanierDeRhamCochain.map f φ)) _ _ _).symm⟩
theorem res (h : RepresentsClass₃ φ a) {V : Set (Pt p R)} (hV : ClosedIn V Z) : RepresentsClass₃ φ (CompactSupportDeRham.res k hV a) := by
  have := h.map (.of_closedIn hV)
  rwa [AlexanderSpanierDeRhamCochain.map_id] at this
end RepresentsClass₃
end CompactSupportDeRham
end ArtinSoluble.L.BerkovichSpaces
