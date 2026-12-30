import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Defs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.RingTheory.DirectFactor
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation
open CategoryTheory IsLocalRing Sh _root_.ArtinAllFields.Cx
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {W A C : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (𝒪 : OrdTh E W) [CommRing A] [ArtinSoluble.CA.IsCNL A] [CommRing C] [ArtinSoluble.CA.IsCNL C] [Algebra A C] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  [∀ j, Algebra W (R j)] {x : StageRingProduct R →+* A}

namespace KatzOperator
section
open ArtinSoluble (IsFiniteZpModule Iwasawa)
open CommGroup (torsion)
variable {O Γ T B : Type} [CommRing O] [IsCoef p O] [CommGroup Γ] [TopologicalSpace Γ] [hΓ : IsFiniteZpModule p Γ] [CommGroup T] [TopologicalSpace T] [IsFiniteZpModule p T] [CommRing B]
include hΓ

local instance closed_torsion : IsClosed (torsion Γ : Set Γ) := Set.Finite.isClosed (inferInstanceAs (Finite (torsion Γ)))

variable (Γ) in
def toFree : Γ →ₜ* Γ ⧸ torsion Γ := ⟨QuotientGroup.mk' _, continuous_quot_mk⟩

variable (O Γ) in
theorem exists_free : ∃ e : Iwasawa O Γ ⧸ tors O Γ ≃+* Iwasawa O (Γ ⧸ torsion Γ), ∀ a, e (Ideal.Quotient.mk _ a) = ArtinSoluble.Iwasawa.push O (toFree Γ) a :=
  have k : RingHom.ker (ArtinSoluble.Iwasawa.push O (toFree Γ)).toRingHom = tors O Γ :=
    (ArtinSoluble.Iwasawa.ker_push (toFree Γ)).trans (congrArg _ (Set.ext QuotientGroup.eq_one_iff))
  ⟨(Ideal.quotEquivOfEq k.symm).trans (RingHom.quotientKerEquivOfSurjective (ArtinSoluble.Iwasawa.push_surjective (φ := toFree Γ) QuotientGroup.mk_surjective)), fun _ => rfl⟩

theorem tors_pull {δ : ArtinAllFields.Pt O Γ A} (h : tors O _ ≤ RingHom.ker δ) (i : T →ₜ* Γ) : tors O _ ≤ RingHom.ker (δ.pull i) :=
  (ArtinAllFields.Pt.augIdeal_le_ker _).2 fun a m => (δ.chr_pull i a).trans (δ.augIdeal_le_ker.1 h _ (i.toMonoidHom.isOfFinOrder m))

theorem flat_pull {δ : ArtinAllFields.Pt O Γ A} (h : tors O _ ≤ RingHom.ker δ) {g : A →+* B} (fl : (g.comp (Ideal.Quotient.lift _ δ h)).Flat) (i : T →ₜ* Γ) (r : Γ →* T) (ri : ∀ t, r (i t) = t) :
    (g.comp (Ideal.Quotient.lift _ (δ.pull i) (tors_pull h i))).Flat := by
  obtain ⟨e, he⟩ := exists_free O Γ
  obtain ⟨e', he'⟩ := exists_free O T
  let j : T ⧸ torsion T →ₜ* Γ ⧸ torsion Γ := ⟨QuotientGroup.map _ _ i.toMonoidHom fun _ => i.toMonoidHom.isOfFinOrder, ArtinSoluble.IsFiniteZpModule.continuous (p := p) _⟩
  have k := CyclicPatchedModules.LocalRingTheory.flat_push (p := p) (A := O) j (QuotientGroup.map _ _ r fun _ => r.isOfFinOrder) (QuotientGroup.forall_mk.2 fun t => congrArg QuotientGroup.mk (ri t))
  have := (((RingHom.Flat.of_bijective (f := e'.toRingHom) e'.bijective).comp k).comp (.of_bijective (f := e.symm.toRingHom) e.symm.bijective)).comp fl
  refine (congrArg RingHom.Flat (Ideal.Quotient.ringHom_ext (RingHom.ext fun a => ?_))).mp this
  have : e.symm (ArtinSoluble.Iwasawa.push O j (e' (Ideal.Quotient.mk _ a))) = Ideal.Quotient.mk _ (ArtinSoluble.Iwasawa.push O i a) := by
    rw [e.symm_apply_eq, he, he', ArtinSoluble.Iwasawa.push_push, ArtinSoluble.Iwasawa.push_push]; rfl
  exact congrArg (g.comp (Ideal.Quotient.lift _ δ h)) this
end

variable {N : ℕ} {y : Datum N (StageRingProduct R) S}

open Polynomial in
theorem sub_datum_valid (ok : y.Ok) (f : Fin n → Fin N) : (sub y f).Ok := by
  refine ⟨ok.deep, ok.ring, fun i => ⟨fun k => (ok.small i).δ (f k), fun v k u => ?_⟩⟩
  have := (ok.ring i.1).isLocal
  let g : StageRingProduct R →+* _ := (residue (R i.1)).comp (Pi.evalRingHom _ i)
  have z (k) : g (y.η v k) = 0 := (residue_eq_zero_iff _).2 ((ok.small i).η v k)
  refine (u.map (residue _)).ne_zero ((coeff_map (p := y.poly v %ₘ Lagrange.nodal .univ fun i => (y.δ (f i) v.φ).val - 1) g k).symm.trans ?_)
  simp [map_modByMonic g Lagrange.nodal_monic, Datum.poly, Polynomial.map_sum, z]

open Polynomial in
theorem numbered_sub (nb : y.Numbered) (f : Fin n → Fin N) : (sub y f).Numbered := by
  refine ⟨fun _ => rfl, fun v i => (nb.τ v (f i)).trans (congrArg _ (Eq.symm ?_))⟩
  nontriviality StageRingProduct R
  have : (sub y f).poly v = y.poly v %ₘ Lagrange.nodal .univ fun i => (y.δ (f i) v.φ).val - 1 := by
    rw [← sum_modByMonic_coeff (n := n) Lagrange.nodal_monic (by simp)]
    exact Finset.sum_congr rfl fun _ _ => C_mul_X_pow_eq_monomial
  rw [this]
  exact eval₂_modByMonic_eq_self_of_root (Lagrange.eval_nodal_at_node (v := fun i => (y.δ (f i) v.φ).val - 1) (Finset.mem_univ i))

theorem sub_disc (f : Fin n ↪ Fin N) : (sub y f).disc ∣ y.disc := Finset.prod_dvd_prod_of_dvd _ _ fun v _ =>
  (Finset.prod_map Finset.univ.offDiag (f.prodMap f) fun i => (y.δ i.1 v.φ).val - (y.δ i.2 v.φ).val).symm.dvd.trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.forall_mem_map.2 (by simp)))

theorem sub_under {δ : ArtinAllFields.Pt (OO W) (S.Tor N) A} (h : y.Under x δ) {f : Fin n → Fin N} {t : S.Tor n →ₜ* S.Tor N} (e : ∀ k a, t (S.emb k a) = S.emb (f k) a) :
    (sub y f).Under x (δ.pull t) := by
  obtain ⟨φ, a, b⟩ := h
  refine ⟨fun i => (φ i).comp (Pat.StageRing.push W i.1 t), fun i k h => .trans ?_ (a i (f k) h), fun c => (congrArg δ (Pat.lim_push t c).symm).trans (b _)⟩
  rw [AlgHom.comp_apply, Pat.StageRing.push_of, ← e]; rfl

theorem homologyMap_add_smul {L : Type} [CommRing L] (g : A →+* L) (j) {Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} {a b c : ∀ i, Y i ⟶ Y i} {s : StageRingProduct R} (e : ∀ i, c i = a i + s i • b i) :
    Sh.OperatorProjectors.hm g j ((patchingFunctor x).map (X := Y) (Y := Y) a) + algebraMap L _ (g (x s)) * Sh.OperatorProjectors.hm g j ((patchingFunctor x).map (X := Y) (Y := Y) b) = Sh.OperatorProjectors.hm g j ((patchingFunctor x).map (X := Y) (Y := Y) c) := by
  have k {Z : ArtinAllFields.OperatorCalculus.Cx A} {a b c : End Z} (e : c = a + x s • b) : Sh.OperatorProjectors.hm g j a + algebraMap L _ (g (x s)) * Sh.OperatorProjectors.hm g j b = Sh.OperatorProjectors.hm g j c := by
    change _ = Sh.OperatorProjectors.hr g j Z c
    rw [e, Algebra.smul_def, map_add, map_mul, Sh.OperatorProjectors.hr_algebraMap₂]; rfl
  exact k (show Pat.patchedMap x c = Pat.patchedMap x a + x s • Pat.patchedMap x b by rw [funext e, Pat.patchedMap_add, Pat.patchedMap_smul])
end KatzOperator

variable {D} {𝒯 : Set (D.Ops n S R × C)}

variable (x 𝒯) in
inductive InSpan : D.Ops n S R → C → Prop
  | mem {T t} : (T, t) ∈ 𝒯 → InSpan T t
  | add {T t U u} (s : StageRingProduct R) : InSpan T t → InSpan U u → InSpan (fun i => T i + s i • U i) (t + algebraMap A C (x s) * u)

variable (x 𝒯) in
def span : Set (D.Ops n S R × C) := {a | InSpan x 𝒯 a.1 a.2}

theorem subset_span : 𝒯 ⊆ span x 𝒯 := fun _ => InSpan.mem

theorem KatzOperator.occ_of_words_induction {κ : Type*} {Y : ArtinAllFields.OperatorCalculus.Cx A} {op : κ → (Y ⟶ Y)} {j} {𝒮 𝒮' : Set (κ × C)} {𝔭 : Ideal C} [𝔭.IsPrime] (o : OccursModPrime op j 𝒮 𝔭)
    (h : ∀ P : κ → C → Prop, (∀ a ∈ 𝒮, P a.1 a.2) → (∀ T t U u V (s : A), P T t → P U u → (∀ (g : A →+* 𝔭.ResidueField) i,
      Sh.OperatorProjectors.hm g i (op T) + algebraMap _ _ (g s) * Sh.OperatorProjectors.hm g i (op U) = Sh.OperatorProjectors.hm g i (op V)) → P V (t + algebraMap A C s * u)) → ∀ a : 𝒮', P a.1.1 a.1.2) : OccursModPrime op j 𝒮' 𝔭 := by
  unfold OccursModPrime at o ⊢
  generalize algebraMap C 𝔭.ResidueField = g at o ⊢
  choose f v a using h (fun T t => ∃ w : FreeAlgebra C 𝒮, FreeAlgebra.lift C (·.1.2) w = t ∧
      ∀ i, Sh.OperatorProjectors.act g (fun a : 𝒮 => Sh.OperatorProjectors.hm (g.comp (algebraMap A C)) i (op a.1.1)) w = Sh.OperatorProjectors.hm _ i (op T))
    (fun a m => ⟨.ι C ⟨a, m⟩, by simp, by simp⟩) fun T t U u V s ⟨w, a, b⟩ ⟨w', a', b'⟩ e => ⟨w + algebraMap C _ (algebraMap A C s) * w',
      by rw [map_add, map_mul, a, a', AlgHom.commutes]; rfl, fun i => by rw [map_add, map_mul, b, b', Sh.OperatorProjectors.act_alg, ← e]; rfl⟩
  intro w z
  convert o (FreeAlgebra.lift C f w) fun i le => .trans ?_ (z i le) using 1 <;> clear z o h <;> induction w <;>
    simp only [map_add, map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply, Sh.OperatorProjectors.act_alg, Sh.OperatorProjectors.act_ι, *]

theorem OccursModPrime.span {𝒜 j} {y : Datum n (StageRingProduct R) S} {𝔭 : Ideal C} [𝔭.IsPrime] (o : OccursModPrime (D.patchedOperatorEnd x 𝒜 · y) j 𝒯 𝔭) : OccursModPrime (D.patchedOperatorEnd x 𝒜 · y) j (span x 𝒯) 𝔭 := by
  refine KatzOperator.occ_of_words_induction o fun P mem add a => (?_ : ∀ T t, InSpan x 𝒯 T t → P T t) _ _ a.2
  intro T t h
  induction h with
  | mem m => exact mem _ m
  | add s _ _ a b =>
    refine add _ _ _ _ _ _ a b fun g i => ?_
    unfold Sh.Num.patchedOperatorEnd Sh.Num.patchedFlagComplex
    apply KatzOperator.homologyMap_add_smul
    intro i
    unfold Oper.on
    split_ifs; exacts [rfl, by simp]

end ArtinAllFields.EF.MC.MainConjecturePropagation
