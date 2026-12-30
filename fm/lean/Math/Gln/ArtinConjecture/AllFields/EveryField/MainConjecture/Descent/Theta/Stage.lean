import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Theta.Linear
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.Finiteness
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Chains
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleDescent.DescentTheta
open Function IsLocalRing Ch _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Op.EulerCycleRatio
open Sh (Oper)
open Sh.PatchedBaseChange (Univ)
open Sh.ExactFreeChains (sy dg)
variable {p N : ℕ} [Fact p.Prime] {K O A A' L : Type} [Field K] [NumberField K] [CommRing O] [CommRing A] [CommRing A'] [Field L] {X : Side p K} {T : Set (Pl K)}
  {ψ : O →+* A} {φ : A →+* A'} {ψ' : O →+* A'}

section
variable {C E E' : Type} [AddCommGroup C] [Module O C] [DifferentialGrading C] [AddCommGroup E] [Module A E] [DifferentialGrading E] [AddCommGroup E'] [Module A' E'] {r : C →ₛₗ[ψ] E}

theorem univ_of_red (h : HidaTheory.IsRed r) {m : E →ₛₗ[φ] E'} (u : Univ m) {r' : C →ₛₗ[ψ'] E'} (c : ∀ a, φ (ψ a) = ψ' a) (sq : ∀ x, m (r x) = r' x) : Univ r' := by
  refine ⟨fun {M} _ _ g => ?_, fun _ _ e => u.ext _ _ (h.onto.forall.2 fun x => by rw [sq, e])⟩
  obtain ⟨f, e⟩ : ∃ f : E → M, ∀ x, f (r x) = g x := ⟨fun y => g (surjInv h.onto y), fun x => by
    obtain ⟨t, -, z, k⟩ := h.ker
    obtain ⟨y, e⟩ := k (surjInv h.onto (r x) - x) (by simp [surjInv_eq])
    rw [← sub_eq_zero, ← map_sub, ← e]; simp [← c, z]⟩
  exact (u.lift ⟨⟨f, h.onto.forall₂.2 fun a b => by rw [← map_add, e, e, e, map_add]⟩,
    h.ring.forall.2 fun t => h.onto.forall.2 fun x => by simpa [e, c] using e (t • x)⟩).imp fun G k x => by rw [← sq, k]; exact e x

theorem isHom_sub (h : IsDifferentialGraded O C) {S : Module.End O C} (k : Ch.IsHom 0 S) (a : O) : Ch.IsHom 0 (S - a • 1 : Module.End O C) :=
  ⟨fun _ _ m => sub_mem (k.deg m) (by simpa using h.smul_mem a m), by simp [k.comm, h.d_smul]⟩

theorem commute_sub {S U : Module.End O C} (h : Commute S U) (a b : O) : Commute (S - a • 1) (U - b • 1) :=
  (h.sub_left ((Commute.one_left _).smul_left a)).sub_right ((Commute.one_right _).smul_right b)

theorem exists_lift (u : Univ r) (f : C →ₗ[O] O) : ∃ F : E →ₗ[A] A, ∀ x, F (r x) = ψ (f x) := u.lift (ψ.toSemilinearMap.comp f)

theorem lift_comp (u : Univ r) {m : E →ₛₗ[φ] E'} {F : E →ₗ[A] A} {F' : E' →ₗ[A'] A'} (h : ∀ x, F' (m (r x)) = φ (F (r x))) (y) : F' (m y) = φ (F y) :=
  u.mem (LinearMap.eqLocus (F'.comp m : E →ₛₗ[φ] A') (φ.toSemilinearMap.comp F)) h y

variable (u : Univ r) (hom : Ch.IsHom 0 r) (h : IsDifferentialGraded A E) {f : C →ₗ[O] O} {F : E →ₗ[A] A} (e : ∀ x, F (r x) = ψ (f x))
include u hom h e

theorem closed (cl : ∀ y, f (d y) = 0) : ∀ y, F (d y) = 0 := u.ext (F ∘ₗ HidaTheory.dL h) 0 fun x => show F (d _) = 0 by rw [hom.comm, e, cl, map_zero]

theorem eigen {S : Module.End O C} {S' : Module.End A E} (sq : ∀ x, S' (r x) = r (S x)) {m a : O} {η : C →ₗ[O] O} (k : ∀ x, η (d x) = m * f ((S - a • 1 : Module.End O C) x))
    {y} (dy : d y = 0) : ψ m * F (S' y) = ψ m * (ψ a * F y) := by
  obtain ⟨G, hG⟩ := exists_lift u η
  have D (x) : HidaTheory.dL h x = d x := rfl
  simpa [D, dy] using u.ext (ψ m • F ∘ₗ S') (ψ m • ψ a • F + G ∘ₗ HidaTheory.dL h) (by simp [D, hom.comm, hG, k, sq, e, mul_sub]) y
end

theorem change_comp {Ψ : OrdinaryCoefficientSystem N K O O} {Φ : OrdinaryCoefficientSystem N K A A} {Φ' : OrdinaryCoefficientSystem N K A' A'} (a : IsChange ψ.toSemilinearMap Ψ Φ) (b : IsChange φ.toSemilinearMap Φ Φ')
    (c : ∀ a, φ (ψ a) = ψ' a) : IsChange ψ'.toSemilinearMap Ψ Φ' ∧ ∀ x, change φ.toSemilinearMap Φ Φ' (change ψ.toSemilinearMap Ψ Φ x) = change ψ'.toSemilinearMap Ψ Φ' x := by
  obtain rfl : φ.comp ψ = ψ' := RingHom.ext c
  have k : IsChange (φ.comp ψ).toSemilinearMap Ψ Φ' := ⟨a.act.trans b.act, fun γ f => (congrArg (φ ∘ ·) (a.eqv γ f)).trans (b.eqv γ _),
    fun s f m => b.sub s _ (a.sub s f m), fun s f m => b.null s _ (a.null s f m)⟩
  exact ⟨k, fun x => Sys.Ch.ind (fun s f m => by rw [a.of m, k.of m, b.of (a.sub s f m)]; rfl) (fun _ _ a b => by simp only [map_add, a, b]) x⟩

theorem exists_val (C : X.Coef N A T) {k : ℤ} {z : (sy C).Ch} (mz : z ∈ DifferentialGrading.X k) (dz : d z = 0) {F : (sy C).Ch →ₗ[A] A} (cl : ∀ y, F (d y) = 0) (one : F z = 1) :
    ∃ l : Oper N A X T →+ A, (∀ Z, l Z = F (Z.ch C z)) ∧ l 1 = 1 ∧ ∃ y : RankInduction₂.Vec (Sh.functionChainComplex X T C.π C.A) (-k), ∀ Z, y.val (Z.on _ _) = l Z := by
  obtain ⟨v, rfl⟩ : ∃ v, (dg C).val (-k) v = z := ⟨⟨z, show z ∈ DifferentialGrading.X (- -k) by simpa⟩, rfl⟩
  refine ⟨.mk' (fun Z => F (Z.ch C _)) (by simp), fun _ => rfl, by simpa, ⟨v, F ∘ₗ (dg C).val _, (dg C).val_injective (((dg C).val_d rfl v).trans dz),
    LinearMap.ext fun x => (congrArg F ((dg C).val_d (sub_add_cancel _ 1) x)).trans (cl _), one⟩, fun Z => ?_⟩
  rw [Sh.Oper.on, dif_pos C.supp]; exact congrArg F (Z.chainMap_val C _ v).symm

variable [Algebra ℤ_[p] O] [Algebra ℤ_[p] A] [Algebra ℤ_[p] A'] {δ : Fin N → (Af K)ˣ →* Oˣ} {χ : Fin N → (Af K)ˣ →* Aˣ} {χ' : Fin N → (Af K)ˣ →* A'ˣ}

variable (X T χ) in
abbrev cf : X.Coef N A T := ⟨A, X.principalSeriesAt A T χ, ∅, fun _ => False.elim⟩

variable (φ) in
def IsBase (Ψ : OrdinaryCoefficientSystem N K A A) (Ψ' : OrdinaryCoefficientSystem N K A' A') : Prop := IsChange φ.toSemilinearMap Ψ Ψ' ∧ Univ (change φ.toSemilinearMap Ψ Ψ')

variable (X) in
theorem isBase_ord (h : Cx.IsChar p T χ) (e : ∀ i a, χ' i a = φ (χ i a)) : IsBase φ (X.ord T χ ∅ A) (X.ord T χ' ∅ A') := by
  obtain ⟨w, k⟩ := Sh.principalSeries_baseChange X h.lev.1 h.nil h.smooth φ (δ' := χ') fun _ _ => e _ _
  have I : Sh.PatchedBaseChange.IsInducedBaseChange (Sh.psRel X T χ) (Sh.psRel X T χ') (.trivial A Unit A) (.trivial A' Unit A') φ.toSemilinearMap := ⟨w.f, k⟩
  exact (congrArg₂ (fun P P' => IsBase φ (X.sys P ∅) (X.sys P' ∅)) (Sh.ExactFreeChains.coef_ps A X T χ) (Sh.ExactFreeChains.coef_ps A' X T χ')).mp
    (I.isChange X (.inl rfl) (Sh.ExactFreeChains.off_ps X χ) (Sh.ExactFreeChains.off_ps X χ'))

variable [NeZero N] [IsDomain O] [IsDiscreteValuationRing O] {D : HidaTheory.Dat p N O L T} (h : D.For X δ) {H : Pl K → Polynomial O} {k : ℤ}

theorem exists_eigCyc {Ψ : OrdinaryCoefficientSystem N K O O} (occ : Sh.PatchedCuspForms.rank Ψ T H k ≠ 0) : ∃ z ∈ Sh.PatchedCuspForms.eigCyc Ψ T H k, ∀ (t : O) y, d y = t • z → t = 0 := by
  contrapose! occ
  have le : Submodule.span O (Ψ.D.range.mkQ '' Sh.PatchedCuspForms.eigCyc Ψ T H k) ≤ Submodule.torsion O _ := Submodule.span_le.2 (Set.image_subset_iff.2 fun z m =>
    let ⟨t, y, e, n⟩ := occ z m; ⟨⟨t, mem_nonZeroDivisors_of_ne_zero n⟩, (Submodule.Quotient.mk_eq_zero Ψ.D.range).2 ⟨y, e⟩⟩)
  exact Module.finrank_eq_zero_of_rank_eq_zero (rank_eq_zero_iff.2 fun x => (le x.2).elim fun t e => ⟨t, nonZeroDivisors.ne_zero t.2, Subtype.ext e⟩)

include h

theorem isBase_lat {I : Ideal O} (ne : I ≠ ⊥) (ch : Cx.IsChar p T (HidaTheory.characterModIdeal δ I)) (z : ∀ a ∈ I, ψ a = 0) (e : ∀ i a, χ i a = ψ (δ i a)) :
    IsBase ψ (X.sys D.ps ∅) (X.ord T χ ∅ A) := by
  obtain ⟨b, u⟩ := isBase_ord X (φ := Ideal.Quotient.lift I ψ z) (χ' := χ) ch e
  obtain ⟨c, sq⟩ := change_comp (ψ' := ψ) (h.isChange ne) b fun _ => rfl
  exact ⟨c, univ_of_red (h.isRed ne) u (fun _ => rfl) sq⟩

theorem hecke_change (C : X.Coef N A T) {w : O →ₛₗ[ψ] C.W} (c : IsChange w (X.sys D.ps ∅) (sy C)) {v} (hv : v ∉ T) (i x) :
    (Sh.Oper.hecke X T v i).ch C (change w (X.sys D.ps ∅) (sy C) x) = change w _ _ (hecke v i _ x) := by
  have a := Sh.PatchedCuspForms.isMap_hecke h (.inl rfl) hv i
  simp only [Sh.Oper.ch_hecke_eq_hecke_sy h.lev hv]
  refine Sys.Ch.ind (fun s f m => ?_) (fun _ _ a b => by simp only [map_add, a, b]) x
  rw [c.of m, Sh.ExactFreeChains.hecke_of h.lev hv C i (c.sub s f m), hecke, a.map_of m, c.of (by exact a.sub [default] (by simp) f m), Sh.ExactFreeChains.map_heckeP, List.map_id]

theorem exists_vals [IsAdicComplete (maximalIdeal O) O] (occ : Sh.PatchedCuspForms.rank (X.sys D.ps ∅) T H k ≠ 0) {A : ℕ → Type} [∀ j, CommRing (A j)] [∀ j, Algebra ℤ_[p] (A j)]
    (ψ : ∀ j, O →+* A j) (φ : ∀ j, A (j + 1) →+* A j) (c : ∀ j a, φ j (ψ (j + 1) a) = ψ j a) (χ : ∀ j, Fin N → (Af K)ˣ →* (A j)ˣ) (ch : ∀ j, Cx.IsChar p T (χ j))
    (e : ∀ j i a, χ j i a = ψ j (δ i a)) (b : ∀ j, IsBase (ψ j) (X.sys D.ps ∅) (X.ord T (χ j) ∅ (A j))) : ∃ l : ∀ j, Oper N (A j) X T →+ A j, (∀ j, l j 1 = 1) ∧
      (∀ j, ∃ y : RankInduction₂.Vec (Sh.functionChainComplex X T (X.principalSeriesAt (A j) T (χ j)) ∅) (-k), ∀ Z, y.val (Z.on _ _) = l j Z) ∧ (∀ j Z, l j (Z.push (φ j) T) = φ j (l (j + 1) Z)) ∧
      ∀ v ∉ T, ∀ i < N, ∃ m ≠ 0, ∀ j Z, ψ j m * l j (Sh.Oper.hecke X T v (i + 1) * Z) = ψ j m * (ψ j ((H v).coeff (i + 1)) * l j Z) := by
  have V : (X.sys D.ps ∅).Valid := D.left_I.valid X
  obtain ⟨z₀, m, nt⟩ := exists_eigCyc occ
  obtain ⟨f, z, mz, dz, one, cl, eig⟩ := exists_pair V.isDifferentialGraded₂ (Sh.PatchedCuspForms.torsionFree h (.inl rfl)) (D.finite X h.lev)
    (fun i : ↥Tᶜ × Fin N => hecke i.1.1 (i.2 + 1) _ - (H i.1).coeff (i.2 + 1) • 1) (fun i => isHom_sub V.isDifferentialGraded₂ ((Sh.PatchedCuspForms.isMap_hecke h (.inl rfl) i.1.2 _).isHom V V) _)
    (fun i j => commute_sub (Sh.PatchedCuspForms.commute_hecke h (.inl rfl) i.1.2 j.1.2 _ _) _ _) m.1 m.2.1 nt fun i => m.2.2 _ i.1.2 i.2
  have hom (j) := (b j).1.isHom V X.valid_sys
  choose F hF using fun j => exists_lift (b j).2 f
  have dr (j) := ((hom j).comm z).trans ((congrArg _ dz).trans (LinearMap.map_zero _))
  choose l hl l1 y using fun j => exists_val (cf X T (χ j)) (k := k) (add_zero k ▸ (hom j).deg mz) (dr j) (closed (b j).2 (hom j) X.valid_sys.isDifferentialGraded₂ (hF j) cl)
    ((hF j z).trans (by rw [one, map_one]))
  refine ⟨l, l1, y, fun j Z => ?_, fun v hv i lt => (eig (⟨v, hv⟩, ⟨i, lt⟩)).imp fun m ⟨ne, η, k⟩ => ⟨ne, fun j Z => ?_⟩⟩
  · have a := (isBase_ord X (φ := φ j) (χ' := χ j) (ch (j + 1)) fun _ _ => by rw [e, e, c]).1
    have sq := (change_comp (b (j + 1)).1 a (c j)).2
    rw [hl, hl, ← sq]
    exact (congrArg (F j) (Z.ov_ch_push_ch (φ j) subset_rfl (cf X T (χ (j + 1))) (cf X T (χ j)) _ a _)).trans
      (lift_comp (b (j + 1)).2 (fun x => by rw [sq, hF, hF, c]) _)
  · rw [hl, hl, map_mul]
    exact eigen (b j).2 (hom j) X.valid_sys.isDifferentialGraded₂ (hF j) (hecke_change h (cf X T (χ j)) (b j).1 hv _) k
      (((Z.isHom_zero_operator_ch (cf X T (χ j))).comm _).trans ((congrArg _ (dr j)).trans (LinearMap.map_zero _)))

end ArtinAllFields.EF.MC.TupleDescent.DescentTheta
