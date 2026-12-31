import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.Spectral
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicCharacters
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.HahnBanachIngleton
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.LimitKatzMeasure
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.LevelTowers
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.OneLevel
noncomputable section
namespace ArtinSoluble.L.PatchedFamilies
open Filter Matrix ArtinGalois.Z Ultra
open ArtinSoluble.Z.K (Witt)
variable {p : ℕ} [Fact p.Prime] {B : Z.Base p}

namespace Spectral

theorem exists_compatible_sequence₂ {M : ℕ → Type} [∀ j, AddCommGroup (M j)] [∀ j, Module (Witt p) (M j)] [∀ j, Module.Finite (Witt p) (M j)]
    [∀ j, Module.Free (Witt p) (M j)] (t : ∀ j, M (j + 1) →ₗ[Witt p] M j) (P : ∀ j, AffineSubspace (Witt p) (M j)) (ne : ∀ j, ∃ x, x ∈ P j)
    (h : ∀ j, ∀ x ∈ P (j + 1), t j x ∈ P j) : ∃ s : ∀ j, M j, ∀ j, s j ∈ P j ∧ t j (s (j + 1)) = s j := by
  have fin (n) : ∀ x ∈ P n, ∃ s : ∀ j, M j, s n = x ∧ ∀ j < n, s j ∈ P j ∧ t j (s (j + 1)) = s j := by
    induction n with
    | zero => exact fun x _ => ⟨Pi.single 0 x, by simp⟩
    | succ n ih =>
      intro x m
      obtain ⟨s, e, k⟩ := ih _ (h _ x m)
      refine ⟨Function.update s (n + 1) x, by simp, fun j l => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact k j l
      · simp [e, h _ x m]
  choose x hx using ne
  choose u _ hu using fun n => fin n _ (hx n)
  obtain ⟨L, hL⟩ := Z.K.Witt.exists_lim (p := p) (atTop : Filter ℕ)
  have eq {a b} (j) (e : ∀ n > j, a n = b n) : L a = L b :=
    sub_eq_zero.1 (L.map_sub a b ▸ hL _ 0 ((eventually_gt_atTop j).mono fun n l => sub_eq_zero.2 (e n l)))
  have lim (j) : ∃ v ∈ P j, ∀ φ : M j →ₗ[Witt p] Witt p, φ v = L fun n => φ (u n j) := by
    obtain ⟨d, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (P j).direction)
    have (n) (l : j < n) : ∃ a : Fin d → Witt p, ∑ i, a i • g i = u n j - x j :=
      (Submodule.mem_span_range_iff_exists_fun _).1 (hg ▸ AffineSubspace.vsub_mem_direction (hu n j l).1 (hx j))
    choose! a ha using this
    refine ⟨∑ i, L (a · i) • g i + x j, AffineSubspace.vadd_mem_of_mem_direction
      (hg ▸ (Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, rfl⟩) (hx j), fun φ => ?_⟩
    rw [eq (a := fun n => φ (u n j)) (b := ∑ i, φ (g i) • (a · i) + fun _ => φ (x j)) j fun n l => by
      rw [← eq_sub_iff_add_eq.1 (ha n l)]; simp [mul_comm]]
    simp [hL (fun _ => φ (x j)) _ (.of_forall fun _ => rfl), mul_comm]
  choose s m e using lim
  exact ⟨s, fun j => ⟨m j, Module.eval_apply_injective (Witt p) (LinearMap.ext fun φ =>
    (e _ (φ.comp (t j))).trans ((eq j fun n l => congrArg φ (hu n j l).2).trans (e j φ).symm))⟩⟩

variable {star : Bool} {Mx : Set QPlace} {G : Geo B star Mx} {f : Z.Form → ℂ_[p]}

def Has (D : Lev G) (f : Z.Form → ℂ_[p]) (e : D.GradedEndomorphismCoordinates ℂ_[p]) : Prop :=
  D.Chain (.id _) e ∧ ∀ y π, D.OccursInComplex (.id _) y π → D.Acts (.id _) e y π (f π)

theorem Has.affine {D : Lev G} {a b d} (c : ℂ_[p]) (ha : Has D f a) (hb : Has D f b) (hd : Has D f d) : Has D f (c • (a - b) + d) := by
  have e {A : Type} [CommRing A] [Algebra ℂ_[p] A] (y : D.R →+* A) (i) : D.push (c • (a - b) + d) y i = c • (D.push a y i - D.push b y i) + D.push d y i := by
    ext; simp [Lev.push, add_smul, mul_smul, sub_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  refine ⟨fun A _ _ y h i => ?_, fun y π o x m => ?_⟩
  · simp only [e, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, ha.1 A y h i, hb.1 A y h i, hd.1 A y h i]
  · convert add_mem (Submodule.smul_mem _ c (sub_mem (ha.2 y π o x m) (hb.2 y π o x m))) (hd.2 y π o x m) using 1
    rw [e, add_mulVec, smul_mulVec, sub_mulVec]; module

theorem exists_scalar (T : ArtinGalois.ZZ.Tower G) (h : ∀ j, ∃ e, (∀ i a a' β, e i a a' β ∈ WittExtendedSubring G.O) ∧ Has (T.D j) f e) :
    ∃ e, T.Scalar e ∧ ∀ j, Has (T.D j) f (e j) := by
  let _ : Algebra (Witt p) (WittExtendedSubring G.O) := (Subring.inclusion (le_sup_right : Z.WittSubring p ≤ WittExtendedSubring G.O)).toAlgebra
  have : FaithfulSMul (Witt p) (WittExtendedSubring G.O) := (faithfulSMul_iff_algebraMap_injective _ _).2 (Subring.inclusion_injective (le_sup_right : Z.WittSubring p ≤ WittExtendedSubring G.O))
  have : Module.Finite (Witt p) (WittExtendedSubring G.O) := by
    obtain ⟨C, hC⟩ := Fam.Coef.exists_eq_integersInComplexPadic G.isO
    have e : C.Br = WittExtendedSubring G.O := by rw [hC, C.unramifiedCompositumRing_eq_sup]; rfl
    obtain ⟨ι, _, s, k⟩ := C.exists_gens
    refine .of_surjective (Fintype.linearCombination (Witt p) fun i => (⟨s i, e.le (Fam.Coef.Oc_le_Br (s i).2)⟩ : WittExtendedSubring G.O)) fun x => ?_
    obtain ⟨w, k⟩ := k x (e.ge x.2)
    exact ⟨w, Subtype.ext ((map_sum (WittExtendedSubring G.O).subtype _ _).trans k)⟩
  have : Module.Free (Witt p) (WittExtendedSubring G.O) := Module.free_of_finite_type_torsion_free'
  let I := Σ i, Fin (G.rk i) × Fin (G.rk i)
  have : Finite I := let ⟨m, k⟩ := (T.D 0).C.bnd
    .of_surjective (fun x : Σ i : Fin (m + 1), Fin (G.rk i) × Fin (G.rk i) => ⟨x.1, x.2⟩) fun ⟨i, a⟩ =>
      ⟨⟨⟨i, by have := k i; have := a.1.2; omega⟩, a⟩, rfl⟩
  let co (j) (e : I → Fin (T.D j).nb → WittExtendedSubring G.O) : (T.D j).GradedEndomorphismCoordinates ℂ_[p] := fun i a a' β => e ⟨i, a, a'⟩ β
  have : ∀ j, ∃ t : (I → Fin (T.D (j + 1)).nb → WittExtendedSubring G.O) →ₗ[Witt p] I → Fin (T.D j).nb → WittExtendedSubring G.O,
      ∀ e (A : Type) [CommRing A] [Algebra ℂ_[p] A] (y : (T.D j).R →+* A), (T.D j).IsCoefficientAlgebraMap (.id _) y →
        (T.D (j + 1)).push (co _ e) (y.comp (T.tr j).toRingHom) = (T.D j).push (co _ (t e)) y := by
    refine fun j => ⟨((vecMulLinear (.of fun γ β => algebraMap G.O (WittExtendedSubring G.O) ((T.D j).b.repr (T.tr j ((T.D (j + 1)).b γ)) β))).restrictScalars (Witt p)).compLeft I,
      fun e A _ _ y h => ?_⟩
    funext i a a'
    change ∑ γ, (e ⟨i, a, a'⟩ γ).1 • y (T.tr j ((T.D (j + 1)).b γ)) =
      ∑ β, (WittExtendedSubring G.O).subtype (∑ γ, e ⟨i, a, a'⟩ γ * algebraMap G.O (WittExtendedSubring G.O) ((T.D j).b.repr (T.tr j ((T.D (j + 1)).b γ)) β)) • y ((T.D j).b β)
    simp only [map_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    conv_lhs => rw [← (T.D j).b.sum_repr (T.tr j _), map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Algebra.smul_def (R := G.O), map_mul y, h, ← Algebra.smul_def, smul_smul]; rfl
  choose t ht using this
  obtain ⟨s, k⟩ := exists_compatible_sequence₂ (M := fun j => I → Fin (T.D j).nb → WittExtendedSubring G.O) t
    (fun j => ⟨{e | Has (T.D j) f (co j e)}, fun c _ _ _ a b d => Has.affine c.1 a b d⟩)
    (fun j => let ⟨e, m, k⟩ := h j; ⟨fun i β => ⟨_, m i.1 i.2.1 i.2.2 β⟩, k⟩) fun j e (m : Has _ f _) => by
      have pt {A : Type} [CommRing A] [Algebra ℂ_[p] A] {y : (T.D j).R →+* A} (h : (T.D j).IsCoefficientAlgebraMap (.id _) y) :
        (T.D (j + 1)).IsCoefficientAlgebraMap (.id _) (y.comp (T.tr j).toRingHom) := fun o => (congrArg y ((T.tr j).commutes o)).trans (h o)
      refine ⟨fun A _ _ y h i => ?_, fun y π o => ?_⟩
      · rw [← ht j e A y h, ← T.hd j]; exact m.1 A _ (pt h) i
      have bd (q) : (T.D j).C.Bd y q = (T.D (j + 1)).C.Bd (y.comp (T.tr j).toRingHom) q := by
        cases q; rfl; rw [MatrixComplex₂.Bd, ← T.hd j]; rfl
      have E : (T.D j).E (.id _) y π = (T.D (j + 1)).E (.id _) (y.comp (T.tr j).toRingHom) π := by
        simp only [Lev.E, Eig, bd, ← T.hd j, ← T.hT j]; rfl
      rw [Lev.Acts, ← ht j e _ y o.1, E, bd]
      exact m.2 _ π ⟨pt o.1, o.2.1, by rw [← E, ← bd]; exact o.2.2⟩
  exact ⟨fun j => co j (s j), ⟨fun j A _ _ y h => by rw [ht j _ A y h, (k j).2],
    fun j => ⟨fun _ _ _ _ => Subtype.prop _, (k j).1.1, fun y π o => ⟨_, (k j).1.2 y π o⟩⟩⟩, fun j => (k j).1⟩

theorem acts_unique {D : Lev G} {e y π} {s t : ℂ_[p]} (o : D.OccursInComplex (.id _) y π) (a : D.Acts (.id _) e y π s) (b : D.Acts (.id _) e y π t) : s = t := by
  obtain ⟨x, m, n⟩ := o.2.2
  by_contra ne
  exact n ((Submodule.smul_mem_iff _ (sub_ne_zero.2 ne)).1 (by simpa [sub_smul] using sub_mem (b x m) (a x m)))

theorem apply {w H S} (h : Fam.Spectral B w H S f) {G : Geo B false ∅} {π} (o : G.Has π) (g : π.G = H) (s : G.S = S) (k : ∀ g, π.wt g = w) (D : Lev G) :
    ∃ e, (∀ i a a' β, e i a a' β ∈ WittExtendedSubring G.O) ∧ Has D f e := h G D (o.1.1.symm.trans g) s fun σ => by
  obtain ⟨g, rfl⟩ : ∃ g : GQ, Qb.toC.comp ((g : Qb →+* Qb).comp (algebraMap G.K Qb)) = σ := by
    obtain ⟨τ, e⟩ : ∃ τ : Qb →+* ℂ, τ.comp (algebraMap G.K Qb) = σ :=
      letI := σ.toAlgebra; ⟨_, (IsAlgClosed.lift : Qb →ₐ[G.K] ℂ).comp_algebraMap⟩
    let _ := Qb.toC.toAlgebra
    exact ⟨τ.toRatAlgHom.restrictNormal' Qb, e ▸ RingHom.ext fun x => τ.toRatAlgHom.restrictNormal_commutes Qb _⟩
  rw [← k g, o.1.2.2]

end Spectral

variable {L : LimitField p} {A : Type} [CommRing A] {w : Finset ℤ}

theorem Spectral.modulus (X : Z.Family B L A) {x} (m : x ∈ X.pts) {S S'} (l : IsLevel L.toSubgroup S) (s : Z.IsSetSeq S S') :
    ∀ᶠ m in NatHyperfilter, B.IsModulus false (X.π x m).G (S' m) (B.P false) := open ArtinSoluble.Z in by
  have a : ∀ᶠ m in NatHyperfilter, ∀ v : QPlace, v.char = p → v ∈ S' m := los_eventually_forall fun v hv =>
    (s v).1 (l.pPlaces_subset ((Place.char_ofSeq v).trans (Germ.coe_eq.2 hv)))
  have b : ∀ᶠ m in NatHyperfilter, (X.π x m).G ≤ B.E := los_eventually_forall fun s hs => (toGQ_ofSeq_mem_iff_eventually _ s).1 (X.le_E _ ((X.field x m s).2 hs))
  filter_upwards [a, b, s.isFinPl (X.field x m) l.toIsPrimeSet] with m a b c using B.isModulus _ b c a

open Spectral

theorem interpolates_of_patched {X : Z.Family B L A} (h : ArtinGalois.ZZ.Patched X) (wt : ∃ x ∈ X.pts, ∀ᶠ m in NatHyperfilter, ∀ g, (X.π x m).wt g = w) :
    Fam.Interpolates w X := by
  intro S H S' f l k hH s sp
  obtain ⟨x, mx, wt⟩ := wt
  obtain ⟨c⟩ := h false S _ S' _ l k (X.field x mx) s (modulus X mx l s)
  have : ∀ᶠ m in NatHyperfilter, ∃ e, (∀ i a a' β, e i a a' β ∈ WittExtendedSubring (c.G m).O) ∧ Has (c.D m) (f m) e := by
    filter_upwards [sp, c.occ x mx, hH.unique (X.field x mx), c.mod, wt] with m a b g d e using Spectral.apply a b.2.1 g d.1 e _
  obtain ⟨e, he⟩ := Filter.skolem.1 this
  exact (c.f4 e (he.mono fun _ h => ⟨h.1, h.2.1, fun y π o => ⟨_, h.2.2 y π o⟩⟩)).imp fun a h x mx =>
    h x mx _ ((he.and (c.occ x mx)).mono fun _ h => h.1.2.2 _ _ h.2)

end ArtinSoluble.L.PatchedFamilies
