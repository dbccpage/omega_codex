import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.GreenClassDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Koszul
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.Pivot
noncomputable section
namespace ArtinAllFields.EF.MC.GreenLemmaOverField
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Gal
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {ι Λ A Q k : Type} [Fintype ι] [DecidableEq ι]
  [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [CommRing A] [CommRing Q] [Field k] {ρ : MatRep F.G ι Λ} {S T : F.Lev} {g : F.G} {q : F.Prime}
namespace CramerClasses
open Matrix Det Lines
variable {z : Place p}

section
variable [Algebra Λ A] [Algebra Λ Q] {U Z : Set (Place p)} {b : Place p × Place p → ι → A}

theorem map_mem (h : b ∈ ρ.H1 Λ U Z A) (a : A →ₗ[Λ] Q) : (fun t i => a (b t i)) ∈ ρ.H1 Λ U Z Q :=
  IsSymbol.map h (a.compLeft ι) fun g x => show a ∘ mvec (ρ g) x = mvec (ρ g) (a ∘ x) by ext; simp [mvec]

variable (ρ A U Z) in
def syms : Submodule A (Place p × Place p → ι → A) where
  toAddSubmonoid := (symbols Λ (ρ.tensor A) (inertiaOff F.G U) Z).toAddSubmonoid
  smul_mem' a _ h := map_mem (ρ := ρ) h (LinearMap.mulLeft Λ a)

variable (z) in
def vals (c : Conds B F ι A) : (Place p × Place p → ι → A) →ₗ[A] Idx B F ι → A :=
  .pi fun i => formValueLinear (c i.1 i.2) ∘ₗ .funLeft A _ fun g => (z, B.loc F.K i.1.emb g • z)

variable {c : Conds B F ι A}
theorem glue_eq (i) : (c.glue i).val (fun g => b (z, g • z)) = vals z c b i := val_push ..
theorem vals_map (a : A →+* Q) (i) : vals z (c.map a) (fun t i => a (b t i)) i = a (vals z c b i) := 
  (map_val (c i.1 i.2) a fun g => b (z, B.loc F.K i.1.emb g • z)).symm

variable (h : ρ.IsRep Λ T.set) (hz : z ∈ tames T)
include h

theorem tau_off (deep : Deep q) (out : q ∉ T.primes) : tau q ∈ inertiaOff F.G T.set := ⟨q.place, mt T.mem_primes.2 out, deep.marked.isTau.1.1⟩

include hz
variable (B) in
include B in
theorem level_iff (deep : Deep q) (out : q ∉ T.primes) {M : Type} [AddCommGroup M] [Module Λ M] {b} :
    b ∈ ρ.H1 Λ T.set (tames T) M ↔ b ∈ ρ.H1 Λ (T.set ∪ q.place.prime F.G) (tames T) M ∧ b (z, tau q • z) = 0 := by
  refine ⟨fun a => ⟨IsSymbol.anti a fun _ => .imp fun _ => .imp_left (mt .inl), IsSymbol.unr a z hz _ (tau_off h deep out)⟩, fun ⟨(a : IsSymbol ..), e⟩ => ?_⟩
  have st : ∀ g : F.G, ∀ z ∈ tames T, g • z ∈ tames T := fun g => (defect B hz).stable g g.2
  have one (g) (m : g ∈ inertiaOff F.G T.set) (x) : ρ.tensor M g x = x := show mvec (ρ g) x = x by rw [h.unr g m]; ext; simp [mvec, one_apply]
  refine ⟨a.zero, a.add, a.equiv, fun y hy => (Lines.lower (K := F.K) (a.cocycle st hy) one fun w m n =>
    ⟨_, deep.marked, mt T.mem_primes.2 out, m.resolve_left n, ?_⟩).3, a.cont⟩
  rw [show inK F.K.toSubgroup (tau q).1 = tau q from inK_of_mem (tau q).2, a.cocycle_eq st hy hz, one _ (tau_off h deep out), ← a.eq_sub hy hz (st _ _ hz), e]

variable (cyc : IsCycles (algebraMap Λ A) ρ c)
include cyc

theorem solve {m n : Type} [Fintype m] [Fintype n] {D : Matrix m n Λ} {u} (P : Presents (ρ.H1 Λ T.set (tames T)) D u) (e : m ⊕ Idx B F ι ≃ n) (y v) :
    ∃ x : n → A, mvec D x = xi (algebraMap Λ A) ρ T c • y ∧ vals z c (fun t => mvec (u t) x) = xi (algebraMap Λ A) ρ T c • v := by
  obtain ⟨w, H⟩ := model_eq h (P.reindex (.refl _) e) hz
  have k {M : Matrix (m ⊕ Idx B F ι) _ A} {s a : A} (e : s = a * M.det) : ∃ x, M *ᵥ x = s • Sum.elim y v :=
    ⟨a • M.cramer (Sum.elim y v), by rw [mulVec_smul, mulVec_cramer, e, mul_smul]⟩
  obtain ⟨x, k⟩ := k (H _ c cyc)
  have r {l : Type} (D : Matrix l n Λ) : mvec D (x ∘ e.symm) = mvec (D.submatrix id e) x := funext fun _ => (Fintype.sum_equiv e _ _ fun _ => by simp).symm
  refine ⟨x ∘ e.symm, ?_⟩
  simp only [r]
  exact ⟨(matVec_map_algebraMap (R' := A) _ x).symm.trans (congrArg (· ∘ Sum.inl) k),
    (mulVec_rows_eq_moduleFormValue (fun t => (u t).submatrix id e) z c x).symm.trans (congrArg (· ∘ Sum.inr) k)⟩

theorem exists_vals (v) : ∃ b ∈ ρ.H1 Λ T.set (tames T) A, vals z c b = xi (algebraMap Λ A) ρ T c • v := by
  obtain ⟨-, -, n, D, u, P, -⟩ := exists_model B h ⟨z, hz⟩
  obtain ⟨x, a, e⟩ := solve h hz cyc P (.refl _) 0 v
  exact ⟨_, (P A).mapsTo (a.trans (smul_zero _)), e⟩

theorem eq_zero (un : IsUnit (xi (algebraMap Λ A) ρ T c)) (m : b ∈ syms A ρ T.set (tames T)) (e : vals z c b = 0) : b = 0 := by
  obtain ⟨-, -, n, D, u, P, -⟩ := exists_model B h ⟨z, hz⟩
  obtain ⟨w, H⟩ := model_eq h P hz
  obtain ⟨x, hx, rfl⟩ := (P A).surjOn m
  rw [H _ c cyc] at un
  obtain rfl : x = 0 := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right un)) <| by
    rw [mulVec_zero]; exact funext (Sum.forall.2 ⟨congrFun ((matVec_map_algebraMap (R' := A) D x).trans hx), congrFun ((mulVec_rows_eq_moduleFormValue u z c x).trans e)⟩)
  ext; simp [mvec]

theorem exists_res (deep : Deep q) (out : q ∉ T.primes) {e} (fix : (ρ (frob q)).map (algebraMap Λ A) *ᵥ e = e) :
    ∃ b ∈ ρ.H1 Λ (T.set ∪ q.place.prime F.G) (tames T) A, vals z c b = 0 ∧ b (z, tau q • z) = xi (algebraMap Λ A) ρ T c • e := by
  have ink (g : F.G) : inK F.K.toSubgroup g.1 = g := inK_of_mem g.2
  obtain ⟨l, k, _, _, s, D, u, card, P, row, res⟩ := KoszulUnbalanced.exists_koszulModel' (K := F.K) (Q := fun _ : Unit => ⟨q.place, tau q, frob q⟩) (defect B hz)
    (h.mono Set.subset_union_left) ⟨fun _ => deep.marked, fun _ => mt T.mem_primes.2 out, fun _ _ _ _ _ => rfl⟩ hz fun _ => (congrArg ρ (ink _)).trans (h.unr _ (tau_off h deep out))
  simp only [ink] at row res
  simp only [Lines.primes, Set.iUnion_const] at P
  let D' : Matrix ((l ⊕ Unit) × ι) (k × ι) Λ := of fun i => i.1.elim (fun _ => D i) fun _ => Pi.single (s (), i.2) 1
  have last {M : Type} [AddCommGroup M] [Module Λ M] (x : _ → M) (a) : mvec D' x (.inr (), a) = x (s (), a) := by simp [mvec, D', Pi.single_apply]
  have key {M : Type} [AddCommGroup M] [Module Λ M] {x : _ → M} {e} (fix : mvec (ρ (frob q)) e = e) (a : ∀ j a, mvec D' x (.inl j, a) = 0)
      (b : ∀ a, mvec D' x (.inr (), a) = e a) : mvec D x = 0 := by
    ext ⟨j | ⟨⟨⟩⟩, i⟩
    · exact a j i
    simp only [last] at b
    simpa [mvec, row, Fintype.sum_prod_type, b, sub_smul, one_apply, sub_eq_zero] using (congrFun fix i).symm
  have P' : Presents (ρ.H1 Λ T.set (tames T)) D' u := fun M _ i j t => by
    obtain rfl : i = j := Module.ext' _ _ fun a m => by have := t.1 a 1 m; rwa [smul_eq_mul, mul_one, i.one_smul] at this
    have k {x : _ → M} (e : mvec D' x = 0) := key (x := x) (e := 0) (by ext; simp [mvec]) (fun _ _ => congrFun e _) fun _ => congrFun e _
    refine ⟨fun x e => (level_iff B h hz deep out).2 ⟨(P M).mapsTo (k e), (res M x (k e) ()).trans (funext fun a => (last x a).symm.trans (congrFun e _))⟩,
      (P M).injOn.mono fun _ => k, fun b m => ?_⟩
    obtain ⟨m, e⟩ := (level_iff B h hz deep out).1 m
    obtain ⟨x, hx, rfl⟩ := (P M).surjOn m
    exact ⟨x, funext fun | (.inl j, a) => congrFun hx (.inl j, a) | (.inr (), a) => (last x a).trans (congrFun ((res M x hx ()).symm.trans e) a), rfl⟩
  obtain ⟨x, a, v⟩ := solve h hz cyc P' (Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, ← Fintype.card_congr (Equiv.sigmaProdDistrib (Half (B := B) (F := F)) ι)]
    simp only [Fintype.card_prod, card_halves, card, add_mul])) (fun i => i.1.elim 0 fun _ => e i.2) 0
  have hx := key (x := x) (e := xi (algebraMap Λ A) ρ T c • e) ((matVec_map_algebraMap (R' := A) ..).symm.trans ((mulVec_smul ..).trans (congrArg _ fix)))
    (by simp [a]) fun _ => congrFun a _
  exact ⟨_, (P A).mapsTo hx, v.trans (smul_zero _), (res A x hx ()).trans (funext fun i => (last x i).symm.trans (congrFun a _))⟩

theorem _root_.ArtinAllFields.EF.MC.GreenLemmaOverField.IsGreen.atBase (deep : Deep q) (out : q ∉ T.primes) {e w} (k : IsGreen ρ T q (algebraMap Λ A) c e w) :
    ∃ b ∈ ρ.H1 Λ (T.set ∪ q.place.prime F.G) (tames T) A, vals z c b = 0 ∧ b (z, tau q • z) = e ∧
      ∀ ℓ, ℓ ᵥ* (ρ (frob q)).map (algebraMap Λ A) = ℓ → ℓ ⬝ᵥ b (z, frob q • z) = ℓ ⬝ᵥ w := by
  obtain ⟨f, rfl⟩ : ∃ f : Λ →+* A, ‹Algebra Λ A› = f.toAlgebra := ⟨algebraMap _ _, Algebra.algebra_ext _ _ fun _ => rfl⟩
  let _ := f.toAlgebra
  obtain ⟨y, hy, b, (m : IsSymbol ..), v, rfl, rfl⟩ := k
  have st : ∀ g : F.G, ∀ z ∈ tames T, g • z ∈ tames T := fun g => (defect B hz).stable g g.2
  have key (g : F.G) : b (z, g • z) = b (y, g • y) + ((ρ g).map (algebraMap Λ A) *ᵥ b (y, z) - b (y, z)) := by
    rw [m.cocycle_eq st hz hy, m.eq_sub hz hy (st g _ hy), sub_add_sub_cancel']; rfl
  refine ⟨b, m, funext fun i => ?_, by simp [key, h.unr _ (tau_off h deep out)], fun ℓ e => by simp [key, dotProduct_mulVec, e]⟩
  rw [← glue_eq]; simp only [key]
  have w : (c.glue i).val (fun g => (ρ g).map (algebraMap Λ A) *ᵥ b (y, z) - b (y, z)) = 0 := by rw [Conds.glue, val_push]; exact cyc i.1 i.2 _
  simp only [Form.val] at v w ⊢
  simp only [Pi.add_apply, mul_add, Finsupp.sum_add, v, w, add_zero, Pi.zero_apply]
end

theorem nakayama {I : Type} [Fintype I] (π : A →+* k) (W : Submodule A (I → A)) (h : ∀ φ : I → k, (∀ r ∈ W, φ ⬝ᵥ π ∘ r = 0) → φ = 0) :
    ∃ s, π s ≠ 0 ∧ ∀ r : I → A, s • r ∈ W := by
  obtain ⟨m, u⟩ := CohomologyPosition.exists_minor (w := fun r : W => π ∘ r.1) <| Submodule.dualAnnihilator_eq_bot_iff.1 <| (Submodule.eq_bot_iff _).2 <|
    (dotProductEquiv k I).surjective.forall.2 fun φ a => by
      rw [h φ fun r m => (Submodule.mem_dualAnnihilator _).1 a _ (Submodule.subset_span ⟨⟨r, m⟩, rfl⟩), map_zero]
  refine ⟨(of fun i j => (m j).1 i).det, (π.map_det _).trans_ne u.ne_zero, fun r => ?_⟩
  rw [← mulVec_cramer, ← vecMul_transpose, vecMul_eq_sum]; exact sum_mem fun j _ => W.smul_mem _ (m j).2

variable [Algebra Λ A] {π : A →+* k} {u : B.PrimesAboveP F.K} (h : ρ.IsRep Λ T.set) (reg : Regular (π.comp (algebraMap Λ A)) (cpt ρ u) fun g => padicIntHom p Λ (fixingCyclotomicCharacter g))
include h reg

theorem exists_gens : ∃ (n : ℕ) (δ : A) (y : Fin n → contCocycles Λ (cpt ρ u).lin ∅) (L : Fin n → Form _ ι A), π δ ≠ 0 ∧
    ∀ b, IsContCocycle Λ ((cpt ρ u).tensor A) ∅ b → ∑ l, (L l).val b • (fun g => algebraMap Λ A ∘ (y l).1 g) = δ • b := by
  let _ := (π.comp (algebraMap Λ A)).toAlgebra
  obtain ⟨m, n, D, w, X, δ, P, e, un, -⟩ := exists_local (A := k) h reg
  have z : D * (δ • 1 - X * D) = 0 := by simp [Matrix.mul_sub, ← Matrix.mul_assoc, e]
  let V : Submodule Λ (Fin n → Λ) :=
    { carrier := {r | ∃ L : Form _ ι A, ∀ x : Fin n → A, mvec D x = 0 → L.val (fun g => mvec (w g) x) = ∑ l, r l • x l}
      zero_mem' := ⟨0, by simp [val_eq]⟩
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, fun x e => by rw [val_eq, map_add, ← val_eq, ← val_eq, ha x e, hb x e]; simp [add_smul, Finset.sum_add_distrib]⟩
      smul_mem' := fun s _ ⟨a, ha⟩ => ⟨s • a, fun x e => by rw [val_eq, LinearMap.map_smul_of_tower, ← val_eq, ha x e]; simp [Finset.smul_sum, mul_smul]⟩ }
  have top : V.map (Submodule.mkQ _) = (⊤ : Submodule Λ (RowCoker D)) := top_unique (P.span_univ.ge.trans (Submodule.span_le.2 fun _ ⟨g, i, e⟩ =>
    ⟨w g i, ⟨.single (g, i) 1, by simp [val_eq, mvec]⟩, e⟩))
  rw [Submodule.map_mkQ_eq_top, sup_eq_right.2 (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact ⟨0, fun x e => (congrFun e i).symm⟩))] at top
  choose L hL using fun l => Submodule.eq_top_iff'.1 top (Pi.single l 1)
  refine ⟨n, algebraMap _ _ δ, fun k => ⟨_, (P Λ).mapsTo (x := ((δ • 1 - X * D : Matrix (Fin n) (Fin n) Λ) · k)) (funext fun i => congrFun₂ z i k)⟩, L, un.ne_zero, fun b hb => ?_⟩
  obtain ⟨x, (hx : DetForm.act D x = 0), rfl⟩ := (P A).surjOn hb
  have : mvec (δ • 1 - X * D) x = δ • x := by
    show DetForm.act _ x = _
    rw [DetForm.act_sub, DetForm.act_mul, hx]; ext; simp [DetForm.act_apply, one_apply]
  ext g i
  rw [algebraMap_smul, Finset.sum_apply, Finset.sum_apply]
  refine .trans (Finset.sum_congr rfl fun l _ => ?_) (congrFun ((matVec_mul (w g) _ x).trans ((congrArg _ this).trans ((DetForm.act (w g)).map_smul δ x))) i)
  rw [(hL l x hx).trans (c := x l) (by simp [Pi.single_apply]), Algebra.smul_def (R := Λ) _ (x l)]; exact mul_comm (x l) _

theorem full {J : Type} [Fintype J] (W : Submodule A (J → u.K.fixingSubgroup → ι → A))
    (H : ∀ d : J → Form _ ι k, (∀ b ∈ W, (∀ j, IsContCocycle Λ ((cpt ρ u).tensor A) ∅ (b j)) → ∑ j, (d j).val (fun g i => π (b j g i)) = 0) →
      ∀ j b, IsContCocycle Λ ((cpt ρ u).tensor A) ∅ b → (d j).val (fun g i => π (b g i)) = 0)
    (inc : ∀ y : contCocycles Λ (cpt ρ u).lin ∅, IsContCocycle Λ ((cpt ρ u).tensor A) ∅ fun g => algebraMap Λ A ∘ y.1 g) :
    ∃ s, π s ≠ 0 ∧ ∀ b : J → _, (∀ j, IsContCocycle Λ ((cpt ρ u).tensor A) ∅ (b j)) → s • b ∈ W := by
  obtain ⟨n, δ, y, L, ne, e⟩ := exists_gens h reg
  obtain ⟨y, inc, e⟩ : ∃ y : Fin n → _, (∀ l, IsContCocycle Λ ((cpt ρ u).tensor A) ∅ (y l)) ∧
    ∀ b, IsContCocycle Λ ((cpt ρ u).tensor A) ∅ b → ∑ l, (L l).val b • y l = δ • b := ⟨_, fun l => inc (y l), e⟩
  let Φ : (J × Fin n → A) →ₗ[A] _ := .pi fun j => Fintype.linearCombination A y ∘ₗ .funLeft A A (Prod.mk j)
  have eq {b : J → _} (m : ∀ j, IsContCocycle Λ ((cpt ρ u).tensor A) ∅ (b j)) : Φ (fun i => (L i.2).val (b i.1)) = δ • b := funext fun j => e _ (m j)
  obtain ⟨s, s0, k⟩ := nakayama π (W.comap Φ) fun φ o => by
    have val (j) (b : u.K.fixingSubgroup → ι → A) : Form.val (∑ l, φ (j, l) • (L l).map π) (fun g i => π (b g i)) = ∑ l, φ (j, l) * π ((L l).val b) := by
      simp only [map_val]; simp only [val_eq, map_sum, map_smul, smul_eq_mul]
    have := H (fun j => ∑ l, φ (j, l) • (L l).map π) fun b w m => by
      simp only [val]; exact (Fintype.sum_prod_type _).symm.trans (o _ (Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (eq m) (W.smul_mem δ w))))
    ext ⟨j, l⟩
    specialize this j _ (inc l); rw [val] at this
    have k := o ((fun i => if i.1 = j then (L i.2).val (y l) else 0) - Pi.single (j, l) δ) (Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (funext fun i => by
      by_cases c : i = j <;> simp [Φ, Fintype.linearCombination_apply, c, Pi.single_apply, sub_smul, e _ (inc l)]) W.zero_mem))
    simpa [dotProduct, mul_sub, apply_ite π, Pi.single_apply, Fintype.sum_prod_type, this, ne] using k
  exact ⟨s * δ, by simp [s0, ne], fun b m => by rw [mul_smul, ← eq m, ← map_smul]; exact k _⟩

end CramerClasses
end ArtinAllFields.EF.MC.GreenLemmaOverField
