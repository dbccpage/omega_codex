import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Constituents
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ConstituentModules
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Eigenvalue
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.KoszulRetracts.KoszulComplex
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.IteratedCone
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ModulusChange
open CategoryTheory ModuleAnnihilators HomologicalComplex
open Pat (OO)
open Sh.OperatorProjectors (hAlg)
open ArtinAllFields.OperatorCalculus (tens)

section
variable {A K k L : Type} [CommRing A] [CommRing K] [Field k] {Y : ArtinAllFields.OperatorCalculus.Cx A} {j : ℤ}

theorem hAlg_zero {f : End Y} : hAlg j Y f = 0 ↔ homologyMap f j = 0 := ⟨fun h => ModuleCat.hom_ext h, congrArg ModuleCat.Hom.hom⟩

theorem cones_down {G : Type*} {L' B : Type} [Ring B] [Algebra k B] {X Y : ArtinAllFields.OperatorCalculus.Cx k} {𝔲} {a : G → (X ⟶ X)} {b : G → (Y ⟶ Y)} (h : PurityFamilies.Cones 𝔲 a b) {α : L → End X} {β : L' → End Y}
    {ρ : L → B} {ρ' : L' → B} (gen : ∀ l, (∃ g l', ArtinAllFields.OperatorCalculus.Htpy (a g) (α l) ∧ b g = β l' ∧ ρ' l' = ρ l) ∨
      ∃ r : k, ρ l = r • 1 ∧ (α l = r • 1 ∨ ∃ g, ∃ s ≠ (0 : k), End.of (a g) = s • α l - (s * r) • 1 ∧ b g = 0))
    (i) (occ : ∀ f, hAlg i Y (evA k β f) = 0 → evA k ρ' f = 0) (f) (z : ∀ j ≥ i, hAlg j X (evA k α f) = 0) : IsNilpotent (evA k ρ f) := by
  simp only [evalAlgHom_apply₃] at occ z ⊢
  obtain ⟨x, f', e₁, e₂, e₃⟩ : ∃ x f', (∀ j, PurityFamilies.ev a j x = hAlg j X (ev (.id k) α f)) ∧ PurityFamilies.ev b i x = hAlg i Y (ev (.id k) β f') ∧ ev (.id k) ρ' f' = ev (.id k) ρ f := by
    clear z
    induction f using TowerConstituents.ind with
    | C r => exact ⟨algebraMap k _ r, algebraMap k _ r, by simp only [TowerConstituents.ev_C, AlgHom.commutes, RingHom.id_apply, implies_true, and_self]⟩
    | add _ _ x y => obtain ⟨⟨F, t, x⟩, G, s, y⟩ := And.intro x y; exact ⟨F + G, t + s, by simp only [map_add, x, y, implies_true, and_self]⟩
    | mul _ _ x y => obtain ⟨⟨F, t, x⟩, G, s, y⟩ := And.intro x y; exact ⟨F * G, t * s, by simp only [map_mul, x, y, implies_true, and_self]⟩
    | X l =>
      obtain ⟨g, l', x, y, z⟩ | ⟨r, x, y | ⟨g, s, ne, y, z⟩⟩ := gen l
      · exact ⟨.ι k g, TowerConstituents.X k l', by simp only [TowerConstituents.ev_X, PurityFamilies.ev_ι]; exact ⟨fun _ => PurityFamilies.homologyMap_eq_of_homotopy₃ x, congrArg (PurityFamilies.hm i) y, z⟩⟩
      · rw [← Algebra.algebraMap_eq_smul_one] at x y
        exact ⟨algebraMap k _ r, algebraMap k _ r, by simp only [TowerConstituents.ev_C, TowerConstituents.ev_X, x, y, AlgHom.commutes, RingHom.id_apply, implies_true, and_self]⟩
      · refine ⟨s⁻¹ • .ι k g + algebraMap k _ r, algebraMap k _ r, fun j => ?_, ?_, ?_⟩
        · rw [TowerConstituents.ev_X, map_add, map_smul, AlgHom.commutes, PurityFamilies.ev_ι, show PurityFamilies.hm j (a g) = _ from congrArg (hAlg j X) y, mul_smul, ← smul_sub, map_smul, inv_smul_smul₀ ne,
            ← Algebra.algebraMap_eq_smul_one, map_sub, AlgHom.commutes, sub_add_cancel]
        · rw [TowerConstituents.ev_C, map_add, map_smul, AlgHom.commutes, AlgHom.commutes, PurityFamilies.ev_ι, z, PurityFamilies.homologyMap_zero₂, smul_zero, zero_add, RingHom.id_apply]
        · rw [TowerConstituents.ev_C, TowerConstituents.ev_X, x, Algebra.algebraMap_eq_smul_one, RingHom.id_apply]
  obtain ⟨n, k⟩ := h.nilpotent (fun j l => (e₁ j).trans (z j l)) i le_rfl
  exact ⟨n, by rw [← e₃, ← map_pow]; exact occ _ (by rw [map_pow, map_pow, ← e₂, ← map_pow]; exact LinearMap.ext k)⟩

theorem carry_ev {φ : A →+* K} {Z : ArtinAllFields.OperatorCalculus.Cx K} (e : (tens φ).cx.obj Y ⟶ Z) {a : L → End Y} {b : L → End Z} (h : ∀ l, (tens φ).cx.map (a l) ≫ e = e ≫ b l) (f) :
    (tens φ).cx.map (ev (.id A) a f : End Y) ≫ e = e ≫ (ev φ b f : End Z) := by
  rw [ev_map]
  induction f using TowerConstituents.ind with
  | C r => rw [TowerConstituents.ev_C, TowerConstituents.ev_C]; show (φ r • 𝟙 _) ≫ e = e ≫ (φ r • 𝟙 _); simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  | X l => rw [TowerConstituents.ev_X, TowerConstituents.ev_X]; exact h l
  | add _ _ x y => rw [map_add, map_add]; exact (Preadditive.add_comp ..).trans ((congrArg₂ _ x y).trans (Preadditive.comp_add ..).symm)
  | mul _ _ x y => rw [map_mul, map_mul, End.mul_def, End.mul_def, Category.assoc, x, reassoc_of% y]

theorem occurs_of_specialisation {r} (h : Sh.Betti 1 Y r) {ψ : A →+* K} {φ : A →+* k} (su : Function.Surjective φ) (le : ∀ a, ψ a = 0 → φ a = 0) {Z : ArtinAllFields.OperatorCalculus.Cx K} {Z' : ArtinAllFields.OperatorCalculus.Cx k}
    {a : L → End Y} {b : L → End Z} {b' : L → End Z'} (e : (tens ψ).cx.obj Y ≅ Z) (e' : (tens φ).cx.obj Y ≅ Z') (he : ∀ l, (tens ψ).cx.map (a l) ≫ e.hom = e.hom ≫ b l)
    (he' : ∀ l, (tens φ).cx.map (a l) ≫ e'.hom = e'.hom ≫ b' l) {θ : L → K} {θ' : L → k} (ex : ∀ l, ∃ t, ψ t = θ l ∧ φ t = θ' l) (c : Vec Z j)
    (val : ∀ f, c.val (ev ψ b f : End Z) = ev ψ θ f) (f) (z : hAlg j Z' (evA k b' f) = 0) : evA k θ' f = 0 := by
  obtain ⟨F, t, e₁, e₂, e₃⟩ : ∃ F t, ev φ b' F = ev (.id k) b' f ∧ ψ t = ev ψ θ F ∧ φ t = ev (.id k) θ' f := by
    clear z
    induction f using TowerConstituents.ind with
    | C r => obtain ⟨r, rfl⟩ := su r; exact ⟨algebraMap A _ r, r, by simp only [TowerConstituents.ev_C]; simp⟩
    | X l => exact ⟨TowerConstituents.X A l, by simpa only [TowerConstituents.ev_X, true_and] using ex l⟩
    | add _ _ x y => obtain ⟨⟨F, t, x⟩, G, s, y⟩ := And.intro x y; exact ⟨F + G, t + s, by simp only [map_add, x, y, and_self]⟩
    | mul _ _ x y => obtain ⟨⟨F, t, x⟩, G, s, y⟩ := And.intro x y; exact ⟨F * G, t * s, by simp only [map_mul, x, y, and_self]⟩
  obtain ⟨d, hd⟩ := MC.OperatorDuality.vec_iso c e
  refine e₃.symm.trans (ThetaCoefficients.specialise h su le (f := ev (.id A) a F) (kills_iff.1 ?_) d (θ := ψ t) (fun n => ?_) (b := 1) (by simp))
  · rw [e'.eq_comp_inv.2 (carry_ev _ he' F), homologyMap_comp, homologyMap_comp, e₁, ← evalAlgHom_apply₃, hAlg_zero.1 z, Limits.comp_zero, Limits.zero_comp]
  · rw [← map_pow, hd _ _ (carry_ev _ he _), val, map_pow, e₂]

theorem proj_kills {c : Vec Y j} {e f : End Y} (h : c.IsProj e) (z : c.val f = 0) : ∀ i ≥ j, hAlg i Y (e * f * e) = 0 := fun i l => by
  obtain rfl | l := l.le.eq_or_lt; · exact hAlg_zero.2 (kills_iff.2 (ThetaCoefficients.bounds h z))
  obtain ⟨v, un, a, b, s, t, m⟩ := h.above i l
  rw [show RingHom.ker (RingHom.id A) = ⊥ from rfl, Submodule.bot_smul, Submodule.mem_bot, show s = 0 from ModuleCat.hom_ext (Subsingleton.elim _ _),
    Limits.zero_comp, sub_zero, sub_sub, sub_eq_zero] at m
  have : hAlg i Y (v • e) = 0 := hAlg_zero.2 (kills_iff.2 (NullAt.kills ⟨a, b, m⟩))
  rw [map_smul, IsUnit.smul_eq_zero (show IsUnit v from un)] at this
  rw [map_mul, this, mul_zero]

theorem sub_of_nil [IsAlgClosed k] [CharZero k] {V : Type} [AddCommGroup V] [Module k V] [Module.Finite k V] [Nontrivial V] {ρ : L → Module.End k V}
    (s : Algebra.adjoin k (Set.range ρ) = ⊤) {Z : ArtinAllFields.OperatorCalculus.Cx k} {u : k} (hu : u ≠ 0) (pf : Sh.Perf u Z) {op : L → End Z}
    (h : ∀ f, (∀ j, hAlg j Z (evA k op f) = 0) → IsNilpotent (evA k ρ f)) : Sub Z op ρ := by
  let M : GeometricPointModule k L := ⟨k, V, .id k, ρ⟩
  obtain ⟨r, be⟩ := pf
  by_contra no
  have (t : Finset ℤ) : ∃ f ∉ M.ker, ∀ j ∈ t, hAlg j Z (evA k op f) = 0 := by
    induction t using Finset.induction with
    | empty => exact ⟨1, RingHom.one_notMem_ker _, nofun⟩
    | insert j t _ ih =>
      obtain ⟨f, a, b⟩ := ih
      obtain ⟨F, c, d⟩ := not_forall₂.1 (mt (sub_of (M := M) (op := op) s j (Sh.ScalarKoszulComplex.finite_homology (be.rankAt hu.isUnit j))) no)
      obtain ⟨x, m⟩ := prime (M := M) s a (b := F) fun z => d ((congrArg _ (RingHom.mem_ker.1 z)).trans (map_zero _))
      change hAlg j Z (evA k op F) = 0 at c
      exact ⟨_, m, (Finset.forall_mem_insert ..).2 ⟨by rw [map_mul, map_mul, c, mul_zero], fun i m => by simp only [map_mul, b i m, zero_mul]⟩⟩
  obtain ⟨f, a, b⟩ := this r.support
  obtain ⟨x, n⟩ := exists_not_nil (M := M) s a
  refine n (h (x * f) fun j => ?_)
  by_cases z : r j = 0
  · obtain ⟨m, z⟩ := kills_of_zero be z (evA k op (x * f) : End Z)
    have : hAlg j Z (u ^ m • evA k op (x * f)) = 0 := hAlg_zero.2 (kills_iff.2 z)
    rwa [map_smul, (hu.isUnit.pow m).smul_eq_zero] at this
  · rw [map_mul, map_mul, b j (Finsupp.mem_support_iff.2 z), mul_zero]

theorem exists_between (f : A →+* K) (f' : A →+* k) (le : RingHom.ker f ≤ RingHom.ker f') : ∃ (C : Type) (_ : CommRing C) (ι : A →+* C) (ψ : C →+* K) (φ : C →+* k),
    ψ.comp ι = f ∧ φ.comp ι = f' ∧ (∀ a, ψ a = 0 → φ a = 0) ∧ ∀ x x', TowerConstituents.IsFractionSpecialization f f' x x' → ∃ t, ψ t = x ∧ φ t = x' := by
  let C : Subring (K × k) :=
    { carrier := {x | TowerConstituents.IsFractionSpecialization f f' x.1 x.2}, mul_mem' := TowerConstituents.IsFractionSpecialization.mul, add_mem' := TowerConstituents.IsFractionSpecialization.add
      one_mem' := by simpa using TowerConstituents.IsFractionSpecialization.of (f := f) (f' := f') 1
      zero_mem' := by simpa using TowerConstituents.IsFractionSpecialization.of (f := f) (f' := f') 0
      neg_mem' := fun h => by simpa using (TowerConstituents.IsFractionSpecialization.of (f := f) (f' := f') (-1)).mul h }
  refine ⟨C, _, (f.prod f').codRestrict C TowerConstituents.IsFractionSpecialization.of, (RingHom.fst _ _).comp C.subtype, (RingHom.snd _ _).comp C.subtype, rfl, rfl, ?_, fun x x' h => ⟨⟨(x, x'), h⟩, rfl, rfl⟩⟩
  rintro ⟨⟨x, x'⟩, a, c, ne, w, e, e'⟩ (z : x = 0)
  exact (mul_eq_zero.1 (e'.trans (le (e.symm.trans (mul_eq_zero_of_right _ z))))).resolve_left ne

theorem val_ev {E : Type*} [Ring E] {Z : ArtinAllFields.OperatorCalculus.Cx K} (c : Vec Z j) (ρ : E →+* End Z) (a : L → E) (θ : L → K) (mul : ∀ l T, c.val (ρ (T * a l)) = c.val (ρ T) * θ l) (ψ : A →+* K) (f) :
    c.val (ev ψ (fun l => ρ (a l)) f : End Z) = ev ψ θ f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]; exact (ThetaCoefficients.matrixCoeffLinearMap c).map_zero
  | add _ _ x y => rw [map_add, map_add, ← x, ← y]; exact (ThetaCoefficients.matrixCoeffLinearMap c).map_add _ _
  | single w r =>
    rw [ev_single, ev_single]
    refine ((ThetaCoefficients.matrixCoeffLinearMap c).map_smul _ _).trans (congrArg _ ?_)
    rw [FreeMonoid.lift_apply, FreeMonoid.lift_apply, show (fun l => ρ (a l)) = ρ ∘ a from rfl, ← List.map_map, ← map_list_prod, ThetaCoefficients.matrixCoeffLinearMap_apply]
    induction w.toList using List.reverseRecOn with
    | nil => exact (congrArg c.val ρ.map_one).trans c.one
    | append_singleton s l ih => simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, mul, ih]

theorem closure_pair {E : Type*} {B : Type} [Ring E] [Ring B] [Algebra K B] (ρ : E →+* B) (g : A →+* K) (Γ : Subalgebra K (B × K)) {s : Set (E × A)}
    (h : ∀ x ∈ s, (ρ x.1, g x.2) ∈ Γ) : ∀ x ∈ Subring.closure s, (ρ x.1, g x.2) ∈ Γ := fun _ m => (Subring.closure_le (t := Γ.toSubring.comap (ρ.prodMap g))).2 h m
end

variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔭 : Ideal (𝒰 (OO W) D.K n)} {R B L k : Type} [CommRing R] [Ring B] [Algebra R B] [Field k]

variable (S) in
def full (g : 𝕋 (OO W) D.K n →+* R) (ρ : L → B) : L ⊕ HIx S → B := Sum.elim ρ fun a => g ((uT _ _ n).rev a.1.1 a.2) • 1

def acts (𝔞 : LevelAlphabet 𝔱 S) (τ) (g : 𝕋 (OO W) D.K n →+* R) (l : 𝔞.L ⊕ HIx S) : End ((𝔱.fr n S).cx (𝔫 := 𝔱.𝔫) τ g) := (𝔱.fr n S).op τ g (𝔞.ops n l)

theorem on_acts (𝔞 : LevelAlphabet 𝔱 S) {τ e val} {g : 𝕋 (OO W) D.K n →+* R} (h : (𝔱.fr n S).CutsOutRankOneEigenmodule (𝔫 := 𝔱.𝔫) τ g e val) (su : ∀ T ∈ e.support, T ∈ (𝔱.fr n S).polys ∅) :
    ∃ c : Vec ((𝔱.fr n S).cx τ g) (Sh.top (n + 1) 𝔱.𝔫.K), (∀ (A : Type) [CommRing A] (ψ : A →+* R) f, c.val (ev ψ (acts 𝔞 τ g) f) = ev ψ (full S g fun l => val (𝔞.op n l)) f) ∧
      (∀ θ : 𝔞.L → R, ∃ f, c.IsProj (evA R (acts 𝔞 τ g) f) ∧ evA R (full S g θ) f = 1) ∧ ∀ T, c.val ((𝔱.fr n S).op τ g T) = val T := by
  obtain ⟨c, pr, hc⟩ := h.2
  obtain ⟨ρ, eq⟩ := (𝔱.fr n S).exists_opHom τ g
  refine ⟨c, fun A _ => ?_, fun θ => ?_, hc⟩
  · rw [show acts 𝔞 τ g = fun l => ρ (𝔞.ops n l) by rw [eq]; rfl]
    refine val_ev c ρ _ _ fun l T => ?_
    rw [eq, hc, hc]
    obtain l | a := l
    · exact ThetaCoefficients.val_mul (Z := 𝔞.set n) h su (Set.forall_mem_range.2 (𝔞.letter n)) _ (Subring.subset_closure (.inl ⟨l, rfl⟩)) T
    · exact (h.1 a.1.1 a.1.2 a.2 T).1.trans ((mul_comm _ _).trans (congrArg _ (mul_one _).symm))
  obtain ⟨Γ, mem⟩ : ∃ Γ : Subalgebra R (End ((𝔱.fr n S).cx τ g) × R), ∀ x, x ∈ Γ ↔ ∃ f, evA R (acts 𝔞 τ g) f = x.1 ∧ evA R (full S g θ) f = x.2 :=
    ⟨((evA R (acts 𝔞 τ g)).prod (evA R (full S g θ))).range, fun _ => exists_congr fun _ => Prod.ext_iff⟩
  have gr : ∀ x ∈ ThetaCoefficients.graph (𝔱.fr n S) 𝔱.𝔫, (ρ x.1, g x.2) ∈ Γ := closure_pair ρ g Γ (by
    rintro _ (⟨v, i, m, rfl⟩ | ⟨a, rfl⟩) <;> rw [mem]
    · exact ⟨.single (.of (.inr (⟨v, m⟩, i))) 1, (evalAlgHom_single_of _ _).trans (congrFun eq _).symm, (evalAlgHom_single_of _ _).trans (mul_one _)⟩
    · have (T : (𝔱.fr n S).Ops 𝔱.𝔫) : (𝔱.fr n S).op τ g (fun i => a i • T i) = g ((𝔱.fr n S).x a) • (𝔱.fr n S).op τ g T := by rw [Frame.op, Sh.Num.op, Sh.patchOp_smul]; rfl
      replace := this 1
      rw [← eq, ρ.map_one] at this
      exact ⟨algebraMap R _ (g ((𝔱.fr n S).x a)), (AlgHom.commutes _ _).trans ((Algebra.algebraMap_eq_smul_one _).trans this.symm), AlgHom.commutes _ _⟩)
  obtain ⟨f, a, b⟩ := (mem (∑ U ∈ e.support, e U • (ρ U, val U))).1 (Γ.sum_mem fun U m => Γ.smul_mem (by
    obtain ⟨t, m⟩ := ThetaCoefficients.exists_graph (su U m)
    rw [ThetaCoefficients.val_graph h.has m]; exact gr (U, t) m) _)
  rw [Prod.fst_sum, eq] at a
  exact ⟨f, by rw [a]; exact pr, b.trans (Prod.snd_sum.trans (ThetaCoefficients.sum_one h))⟩

theorem val_eq (𝔞 : LevelAlphabet 𝔱 S) {τ e val} {g : 𝕋 (OO W) D.K n →+* k} (o : (𝔱.fr n S).CutsOutRankOneEigenmodule (𝔫 := 𝔱.𝔫) τ g e val) (su : ∀ T ∈ e.support, T ∈ (𝔱.fr n S).polys ∅) {θ : 𝔞.L → k}
    (H : ∀ f, (∀ j ≥ Sh.top (n + 1) 𝔱.𝔫.K, hAlg j _ (evA k (acts 𝔞 τ g) f) = 0) → IsNilpotent (evA k (full S g θ) f)) (l) : θ l = val (𝔞.op n l) := by
  obtain ⟨c, hc, ex, -⟩ := on_acts 𝔞 o su
  obtain ⟨f, pr, one⟩ := ex θ
  obtain ⟨d, hd⟩ : ∃ d : Pol k (𝔞.L ⊕ HIx S), ∀ θ : 𝔞.L → k, evA k (full S g θ) d = θ l - val (𝔞.op n l) :=
    ⟨.single (.of (.inl l)) 1 - algebraMap k _ (val (𝔞.op n l)), fun θ => by rw [map_sub, evalAlgHom_single_of, AlgHom.commutes]; rfl⟩
  have := (H (f * d * f) (by rw [map_mul, map_mul]; exact proj_kills pr ((hc k (.id k) d).trans ((hd _).trans (sub_self _))))).eq_zero
  rwa [map_mul, map_mul, one, one_mul, mul_one, hd, sub_eq_zero] at this

theorem exists_lift {J : Ideal R} {g : R →+* k} (e : RingHom.ker g = J) : ∃ φ : _ →+* k, φ.comp (gen J) = g := by
  subst e
  have := RingHom.ker_isPrime g
  refine ⟨IsFractionRing.lift (K := FractionRing (R ⧸ RingHom.ker g)) g.kerLift_injective, RingHom.ext fun a => ?_⟩
  exact IsFractionRing.lift_algebraMap (K := FractionRing (R ⧸ RingHom.ker g)) g.kerLift_injective (Ideal.Quotient.mk _ a)

theorem exists_gen {J : Ideal R} (_ : J.IsPrime) : ∃ (k : Type) (_ : Field k) (s : R →+* k), RingHom.ker s = J ∧ ∀ x, ∃ a, ∃ b ∉ J, s b * x = s a :=
  ⟨_, inferInstance, gen J, TowerConstituents.ker_gen J, ThetaCoefficients.exists_frac⟩

theorem on_generic (r : Ready 𝔱 A 𝔶 S) (𝔞 : LevelAlphabet 𝔱 S) {s : _ →+* k} (ks : RingHom.ker s = Cond.locus {} 𝔶 S) : ∃ e val,
    (𝔱.fr n S).CutsOutRankOneEigenmodule ((𝔱.fr n S).ord 𝔱.𝔫) (s.comp (data (OO W) D.K n).toRingHom) e val ∧ (∀ T ∈ e.support, T ∈ (𝔱.fr n S).polys ∅) ∧ ∀ l, val (𝔞.op n l) = 𝔞.val 𝔶 s l := by
  have kg : RingHom.ker (s.comp (data (OO W) D.K n).toRingHom) = hecke (Cond.locus {} 𝔶 S) := by rw [← ks]; rfl
  obtain ⟨φ, eq⟩ := exists_lift kg
  obtain ⟨q, -, e, su, h⟩ := r.line
  replace h := h.map φ
  rw [eq] at h
  refine ⟨_, _, h, fun T m => su T (Finsupp.support_mapRange m), fun l => ?_⟩
  obtain ⟨a, c, ne, th⟩ := ThetaCoefficients.exists_frac ((𝔱.fr n S).theta (hecke (Cond.locus {} 𝔶 S)) (𝔞.op n l))
  have N := TowerConstituents.nice r
  have sp := TowerConstituents.Fine.spec r (TowerConstituents.fine ⟨N.1, le_rfl, N.3, N.4⟩ ks.ge ks.le) (TowerConstituents.thU th)
  replace th := congrArg φ th
  rw [map_mul, ← φ.comp_apply, ← φ.comp_apply, eq] at th
  exact mul_left_cancel₀ (fun z => ne (kg.le z)) (th.trans sp.symm)

theorem theta_occurs_top_degree (r : Ready 𝔱 A 𝔶 S) (𝔞 : LevelAlphabet 𝔱 S) (N : Nice (Cond.locus {} 𝔶 S) 𝔭 𝔶) {s : _ →+* k} (ks : RingHom.ker s = 𝔭) (fr : ∀ x, ∃ a, ∃ b ∉ 𝔭, s b * x = s a) :
    ∀ f, hAlg (Sh.top (n + 1) 𝔱.𝔫.K) _ (evA k (acts 𝔞 ((𝔱.fr n S).ord 𝔱.𝔫) (s.comp (data (OO W) D.K n).toRingHom)) f) = 0 →
      evA k (full S (s.comp (data (OO W) D.K n).toRingHom) (𝔞.val 𝔶 s)) f = 0 := by
  obtain ⟨K, _, s₀, k₀, -⟩ := exists_gen (TowerConstituents.nice r).prime
  have le : RingHom.ker s₀ ≤ RingHom.ker s := by rw [k₀, ks]; exact N.ge
  obtain ⟨e, val, h, su, hv⟩ := on_generic r 𝔞 k₀
  have sp (l) : TowerConstituents.IsFractionSpecialization s₀ s (val (𝔞.op n l)) (𝔞.val 𝔶 s l) := by rw [hv]; exact TowerConstituents.val_specialization_of_ker_le r N (.id _) k₀.ge le ks.le l
  generalize 𝔞.val 𝔶 s = θ at sp
  obtain ⟨C, _, ι, ψ, φ, e₁, e₂, z, ex⟩ := exists_between s₀ s le
  have sur : Function.Surjective φ := fun x => by
    obtain ⟨a, c, ne, e⟩ := fr x
    replace ne : s c ≠ 0 := fun z => ne (ks.le z)
    exact (ex (s₀ a / s₀ c) x ⟨a, c, ne, .all _, mul_div_cancel₀ _ fun z => ne (le z), e⟩).imp fun _ => And.right
  rw [← e₁, RingHom.comp_assoc] at h
  rw [← e₂, RingHom.comp_assoc]
  generalize ι.comp (data (OO W) D.K n).toRingHom = g at h
  obtain ⟨c, hc, -⟩ := on_acts 𝔞 h su
  obtain ⟨i, hi⟩ := (𝔱.fr n S).exists_iso ((𝔱.fr n S).ord 𝔱.𝔫) g ψ
  obtain ⟨i', hi'⟩ := (𝔱.fr n S).exists_iso ((𝔱.fr n S).ord 𝔱.𝔫) g φ
  obtain ⟨_, be⟩ : ∃ r, Sh.Betti 1 ((𝔱.fr n S).cx ((𝔱.fr n S).ord 𝔱.𝔫) g) r := ThetaCoefficients.betti (TowerConstituents.deep r) (g.comp (𝔱.fr n S).ι)
  exact occurs_of_specialisation be sur z (a := acts 𝔞 _ g) i i' (fun l => hi (𝔞.ops n l)) (fun l => hi' (𝔞.ops n l))
    (Sum.rec (fun l => ex _ _ (sp l)) fun a => ⟨g ((uT _ _ n).rev a.1.1 a.2), (mul_one _).symm, (mul_one _).symm⟩) c (hc C ψ)

theorem nullAt_field {Y : ArtinAllFields.OperatorCalculus.Cx k} {f : Y ⟶ Y} {j} (h : homologyMap f j = 0) : NullAt (j - 1) j f := by
  have inv {M N : ModuleCat.{0} k} (d : M ⟶ N) : ∃ s : N ⟶ M, ∀ x, d.hom (s.hom (d.hom x)) = d.hom x := by
    obtain ⟨r, e⟩ := d.hom.rangeRestrict.exists_rightInverse_of_surjective d.hom.range_rangeRestrict
    obtain ⟨s, rfl⟩ := r.exists_extend
    exact ⟨ModuleCat.ofHom s, fun x => congrArg Subtype.val (LinearMap.congr_fun e ⟨_, x, rfl⟩)⟩
  obtain ⟨s, hs⟩ := inv (Y.d j (j + 1))
  obtain ⟨t, ht⟩ := inv (Y.d (j - 1) j)
  refine ⟨(𝟙 _ - Y.d _ _ ≫ s) ≫ f.f j ≫ t, s ≫ f.f j, ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  obtain ⟨y, e⟩ := kills_iff.1 h (x - s.hom ((Y.d j (j + 1)).hom x)) (by rw [map_sub, hs, sub_self])
  have := ht y
  rw [e] at this
  exact (eq_sub_iff_add_eq.1 (this.trans (map_sub ..))).symm

theorem zero_extend {R : Type} [Field R] {Y : ArtinAllFields.OperatorCalculus.Cx k} {φ : k →+* R} {Z} (e : (tens φ).cx.obj Y ≅ Z) {f : Y ⟶ Y} {g} (c : (tens φ).cx.map f ≫ e.hom = e.hom ≫ g) {j} (h : homologyMap f j = 0) :
    homologyMap g j = 0 := by
  rw [← e.inv_comp_eq.2 c, homologyMap_comp, homologyMap_comp, kills_iff.2 ((nullAt_field h).coeff (tens φ)).kills, Limits.zero_comp, Limits.comp_zero]

theorem exists_common {E : Type*} {F B' : Type} [Ring E] [Ring F] [Ring B'] (ρ : E →+* B) (ρ' : E →+* B') (σ : F →+* B) (σ' : F →+* B') :
    ∃ Γ : Subring E, ∀ x, x ∈ Γ ↔ ∃ f, σ f = ρ x ∧ σ' f = ρ' x := ⟨(σ.prod σ').range.comap (ρ.prod ρ'), fun _ => exists_congr fun _ => Prod.ext_iff⟩

theorem closure_fst {E : Type*} [Ring E] (Γ : Subring E) {s : Set (E × R)} (h : ∀ x ∈ s, x.1 ∈ Γ) : ∀ x ∈ Subring.closure s, x.1 ∈ Γ :=
  fun _ m => (Subring.closure_le (s := s) (t := Γ.comap (RingHom.fst E R))).2 h m

theorem exists_pol (𝔞 : LevelAlphabet 𝔱 S) (τ τ') (g : 𝕋 (OO W) D.K n →+* R) (g' : 𝕋 (OO W) D.K n →+* k) {X} (m : X ∈ (𝔱.fr n S).polys (𝔞.set n)) :
    ∃ f, ev g (acts 𝔞 τ g) f = (𝔱.fr n S).op τ g X ∧ ev g' (acts 𝔞 τ' g') f = (𝔱.fr n S).op τ' g' X := by
  obtain ⟨ρ, eq⟩ := (𝔱.fr n S).exists_opHom τ g
  obtain ⟨ρ', eq'⟩ := (𝔱.fr n S).exists_opHom τ' g'
  obtain ⟨Γ, mem⟩ := exists_common ρ ρ' (ev g (acts 𝔞 τ g)) (ev g' (acts 𝔞 τ' g'))
  rw [eq, eq'] at mem
  have ops (l) : 𝔞.ops n l ∈ Γ := (mem _).2 ⟨TowerConstituents.X _ l, TowerConstituents.ev_X _, TowerConstituents.ev_X _⟩
  have sc {R : Type} [CommRing R] (τ) (g : 𝕋 (OO W) D.K n →+* R) (a) :
      ev g (acts 𝔞 τ g) (algebraMap (𝕋 (OO W) D.K n) _ ((𝔱.fr n S).x a)) = (𝔱.fr n S).op τ g fun i => a i • (1 : (𝔱.fr n S).Ops 𝔱.𝔫) i := by
    have (T : (𝔱.fr n S).Ops 𝔱.𝔫) : (𝔱.fr n S).op τ g (fun i => a i • T i) = g ((𝔱.fr n S).x a) • (𝔱.fr n S).op τ g T := by rw [Frame.op, Sh.Num.op, Sh.patchOp_smul]; rfl
    obtain ⟨ρ, eq⟩ := (𝔱.fr n S).exists_opHom τ g
    rw [this, TowerConstituents.ev_C, ← eq, ρ.map_one]; exact Algebra.algebraMap_eq_smul_one _
  have gr : ∀ x ∈ ThetaCoefficients.graph (𝔱.fr n S) 𝔱.𝔫, x.1 ∈ Γ := closure_fst Γ (by
    rintro _ (⟨v, i, m, rfl⟩ | ⟨a, rfl⟩)
    exacts [ops (.inr (⟨v, m⟩, i)), (mem _).2 ⟨_, sc τ g a, sc τ' g' a⟩])
  refine (mem X).1 (Subring.closure_le.2 ?_ m)
  rintro U (⟨l, rfl⟩ | m)
  exacts [ops (.inl l), (ThetaCoefficients.exists_graph (U := U) (Subring.subset_closure (.inr m))).elim fun t => gr (U, t)]

theorem not_bad (r : Ready 𝔱 A 𝔶 S) (𝔞 : LevelAlphabet 𝔱 S) (line : (𝔱.fr n S).IsLine 𝔱.𝔫 (hecke ((blk D b).locus 𝔶 S))) (N : Nice ((blk D b).locus 𝔶 S) 𝔭 𝔶)
    (ch : (p : 𝒰 (OO W) D.K n) ∉ 𝔭) (h : 𝔱.NotBad n b S (𝔞.set n) 𝔶 𝔭) : ¬ 𝔞.Bad 𝔶 b 𝔭 := fun bad => by
  obtain ⟨X, m, ⟨a, na, c, -, th⟩, z⟩ := h
  have G := r.unob.nice (TowerConstituents.at_blk r b)
  have ge := TowerConstituents.sheet_le r (TowerConstituents.at_blk r b)
  have N' := TowerConstituents.nice_sheet r N
  generalize (blk D b).locus 𝔶 S = Y at *
  obtain ⟨K, _, s, ks, fr⟩ := exists_gen G.prime
  obtain ⟨k, _, s', ks', -⟩ := exists_gen N.prime
  have : CharZero k := TowerConstituents.charZero (s'.comp ((algebraMap (OO W) _).comp ((Pat.ultraLimitHom W).comp (algebraMap ℤ_[p] _)))) fun z => ch (ks'.le ((map_natCast s' p).trans z))
  have kk : RingHom.ker s ≤ RingHom.ker s' := by rw [ks, ks']; exact N.ge
  obtain ⟨e, val, o, su, hv⟩ : ∃ e val, (𝔱.fr n S).CutsOutRankOneEigenmodule ((𝔱.fr n S).ord 𝔱.𝔫) (s.comp (data (OO W) D.K n).toRingHom) e val ∧ (∀ T ∈ e.support, T ∈ (𝔱.fr n S).polys ∅) ∧ s c * val X = s a := by
    obtain ⟨φ, eq⟩ := exists_lift (g := s.comp (data (OO W) D.K n).toRingHom) (J := hecke Y) (by rw [← ks]; rfl)
    obtain ⟨q, -, e, su, h⟩ := line
    replace h := h.map φ
    rw [eq] at h
    refine ⟨_, _, h, fun T m => su T (Finsupp.support_mapRange m), ?_⟩
    obtain ⟨a', c', ne, t⟩ := ThetaCoefficients.exists_frac ((𝔱.fr n S).theta (hecke Y) X)
    have u := RingHom.mem_ker.1 (ks.ge (th _ _ t))
    replace t := congrArg φ t
    rw [map_mul, ← φ.comp_apply, ← φ.comp_apply, eq] at t
    change s (data _ _ n c') * (φ ∘ (𝔱.fr n S).theta (hecke Y)) X = s (data _ _ n a') at t
    rw [map_sub, map_mul, map_mul] at u
    exact mul_left_cancel₀ (a := s (data _ _ n c')) (fun z => ne (ks.le z)) (by linear_combination s c * t - u)
  have ve := val_eq 𝔞 o su (θ := 𝔞.val 𝔶 s) fun f z => ⟨1, (pow_one _).trans (theta_occurs_top_degree r 𝔞 ⟨G.1, ge, G.3, G.4⟩ ks fr f (z _ le_rfl))⟩
  have sp := TowerConstituents.IsFractionSpecialization.ev (f := s) (f' := s') (g := s.comp (data (OO W) D.K n).toRingHom) (s := s'.comp (data (OO W) D.K n).toRingHom)
    (ρ := full S (s.comp (data (OO W) D.K n).toRingHom) (𝔞.val 𝔶 s)) (θ := full S (s'.comp (data (OO W) D.K n).toRingHom) (𝔞.val 𝔶 s')) (fun _ => .of _)
    (Sum.rec (TowerConstituents.val_specialization_of_ker_le (s := s) (s' := s') r N' (.id _) (ge.trans ks.ge) kk ks'.le) fun a => by simp only [full, Sum.elim_inr, smul_eq_mul, mul_one]; exact .of _)
  have kP := TowerConstituents.kerOf_eq (𝔞 := 𝔞) r N' ks'
  have kg : RingHom.ker (s'.comp (data (OO W) D.K n).toRingHom) = hecke 𝔭 := by rw [← ks']; rfl
  rw [show 𝔞.val 𝔶 s = _ from funext ve] at sp
  generalize s.comp (data (OO W) D.K n).toRingHom = g at o sp
  generalize s'.comp (data (OO W) D.K n).toRingHom = g' at sp kP kg
  generalize 𝔞.val 𝔶 s' = θ at sp kP
  obtain ⟨M, φ, e₁, e₂, si, -⟩ := TowerConstituents.exists_char g' θ
  obtain ⟨j, oc⟩ := of_sub (M := ⟨M.k, M.V, M.g, M.full S⟩) (op := acts 𝔞 (𝔱.comp n b S) M.g) (LevelAlphabet.Con.occurs (TowerConstituents.deep r) bad si (by rw [GeometricPointModule.ker, e₁, e₂, TowerConstituents.kerOf_char, kP])).sub
  obtain ⟨f, f₁, f₂⟩ := exists_pol 𝔞 ((𝔱.fr n S).ord 𝔱.𝔫) (𝔱.comp n b S) g M.g m
  have kill : homologyMap ((𝔱.fr n S).op (𝔱.comp n b S) M.g X) j = 0 := by
    obtain ⟨ψ, eq⟩ := exists_lift (g := M.g) (J := hecke 𝔭) (by rw [e₁, RingHom.ker_comp_of_injective _ φ.injective, kg])
    obtain ⟨i, hi⟩ := (𝔱.fr n S).exists_iso (𝔱.comp n b S) (gen (hecke 𝔭)) ψ
    have := N.prime
    rw [← eq]; exact zero_extend (k := FractionRing (_ ⧸ hecke 𝔭)) i (hi X) (z j)
  have mem : f ∈ kerOf M.g (M.full S) := oc f (hAlg_zero.2 (by rw [← f₂] at kill; exact kill))
  have fu : M.full S = fun l => algebraMap _ _ (φ (full S g' θ l)) := funext (Sum.rec (congrFun e₂) fun a => by
    simp only [GeometricPointModule.full, full, Sum.elim_inr, smul_eq_mul, mul_one, e₁, RingHom.comp_apply, Algebra.algebraMap_eq_smul_one])
  rw [fu, e₁, TowerConstituents.kerOf_char] at mem
  obtain ⟨v, hc, -, vv⟩ := on_acts 𝔞 o su
  obtain ⟨C, _, ι, ψ, χ, rfl, rfl, le, ex⟩ := exists_between s s' kk
  obtain ⟨t, x, y⟩ := ex _ _ (sp f)
  rw [← hc, f₁, vv] at x
  have := le (ι a - ι c * t) (by rw [map_sub, map_mul, x]; exact sub_eq_zero.2 hv.symm)
  rw [map_sub, map_mul, y, RingHom.mem_ker.1 mem, mul_zero, sub_zero] at this
  exact na (ks'.le this)

variable (𝔟 : LevelAlphabet 𝔱 T) {x : ∀ n, 𝔟.L → (𝔱.fr n S).Ops 𝔱.𝔫} (hx : ∀ n l, (𝔱.fr n S).IsLetter (x n l))

def Down (τ : (𝔱.fr n S).Tower 𝔱.𝔫) (τ' : (𝔱.fr n T).Tower 𝔱.𝔫) : Prop := ∀ (k : Type) [Field k] [CharZero k] (g : 𝕋 (OO W) D.K n →+* k), rel₀ _ n S ≤ RingHom.ker g → ∀ (B : Type) [Ring B] [Algebra k B] (ρ : 𝔟.L → B) (i : ℤ),
  (∀ f, hAlg i _ (evA k (acts 𝔟 τ' g) f) = 0 → evA k (full T g ρ) f = 0) → ∀ f, (∀ j ≥ i, hAlg j _ (evA k (acts ⟨_, x, hx⟩ τ g) f) = 0) → IsNilpotent (evA k (full S g ρ) f)

variable {𝔟 hx}

theorem Down.P_eq (h : Down 𝔟 hx ((𝔱.fr n S).ord 𝔱.𝔫) ((𝔱.fr n T).ord 𝔱.𝔫)) (l : S ≤ T) (r : Ready 𝔱 A 𝔶 S) (r' : Ready 𝔱 A 𝔶 T)
    (rel : rel₀ _ n S ≤ hecke (Cond.locus {} 𝔶 S)) (N : Nice (Cond.locus {} 𝔶 S) 𝔭 𝔶) : 𝔟.P 𝔶 𝔭 = LevelAlphabet.P ⟨_, x, hx⟩ 𝔶 𝔭 := by
  have G := TowerConstituents.nice r
  have le : Cond.locus {} 𝔶 T ≤ Cond.locus {} 𝔶 S := locus_mono le_rfl l r.unob r'.unob TowerConstituents.std.valid (r.unob.at_of_std TowerConstituents.std)
  obtain ⟨k, _, s, ks, fr⟩ := exists_gen G.prime
  have : CharZero k := TowerConstituents.charZero (s.comp ((algebraMap (OO W) _).comp ((Pat.ultraLimitHom W).comp (algebraMap ℤ_[p] _)))) fun z =>
    (r.unob.p_mem (r.unob.at_of_std TowerConstituents.std)).1 (ks.le ((map_natCast s p).trans z))
  have eq (l) : 𝔟.val 𝔶 s l = LevelAlphabet.val ⟨_, x, hx⟩ 𝔶 s l := by
    obtain ⟨e, val, o, su, hv⟩ := on_generic r ⟨_, x, hx⟩ ks
    have H := h k (s.comp (data (OO W) D.K n).toRingHom) (fun _ m => ks.ge (rel m)) k _ _ (theta_occurs_top_degree r' 𝔟 ⟨G.1, le, G.3, G.4⟩ ks fr)
    exact (val_eq ⟨_, x, hx⟩ o su H l).trans (hv l)
  have key {k' : Type} [Field k'] {s' : _ →+* k'} (ks' : RingHom.ker s' = 𝔭) (l) : 𝔟.val 𝔶 s' l = LevelAlphabet.val ⟨_, x, hx⟩ 𝔶 s' l := by
    have kk : RingHom.ker s ≤ RingHom.ker s' := by rw [ks, ks']; exact N.ge
    obtain ⟨C, _, ι, ψ, φ, -, -, z, ex⟩ := exists_between s s' kk
    obtain ⟨t, a, b⟩ := ex _ _ (TowerConstituents.val_specialization_of_ker_le (𝔞 := 𝔟) r' ⟨N.1, le.trans N.2, N.3, N.4⟩ (.id _) (le.trans ks.ge) kk ks'.le l)
    obtain ⟨t', a', b'⟩ := ex _ _ (TowerConstituents.val_specialization_of_ker_le (𝔞 := ⟨_, x, hx⟩) r N (.id _) ks.ge kk ks'.le l)
    have := z (t - t')
    simp only [map_sub, sub_eq_zero, a, b, a', b', RingHom.comp_id] at this
    exact this (eq l)
  have := N.prime
  exact congrArg (kerOf _) (funext (key (TowerConstituents.ker_gen 𝔭)))

theorem Down.con {o} (h : Down 𝔟 hx (tower 𝔱 o n b S) (tower 𝔱 o n b T)) (dp : S.IsDeep) (hb : b + 2 * D.b ≤ n) {P} (fx : fixed (OO W) n b S ≤ centre P) (c : 𝔟.Con o b P) :
    LevelAlphabet.Con ⟨_, x, hx⟩ o b P := by
  obtain ⟨M, ⟨s, -, sub⟩, rfl⟩ := c
  rw [TowerConstituents.centre_ker] at fx
  obtain ⟨i, k⟩ := of_sub (M := ⟨M.k, M.V, .id M.k, M.full T⟩) sub
  obtain ⟨_, fin⟩ := 𝔱.isFin dp hb (tower 𝔱 o n b S) (by cases o; exacts [.tail _ (.tail _ (.head _)), .head _])
  have pf : Sh.Perf (p : M.k) ((𝔱.fr n S).cx (tower 𝔱 o n b S) M.g) := fin.perf (InductionComplexes.frame_datum_valid_of_isDeep _ dp) (ThetaCoefficients.isAE_comp_lim (M.g.comp (𝔱.fr n S).ι)) (.inl rfl)
  exact ⟨M, ⟨s, fx, sub_of_nil (top_unique (Eq.ge s |>.trans (Algebra.adjoin_mono (Set.range_comp_subset_range Sum.inl (M.full S))))) (NeZero.ne _) pf fun f z =>
    h M.k M.g (le_sup_left.trans (le_sup_left.trans fx)) _ M.ρ i k f fun j _ => z j⟩, rfl⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.ModulusChange
