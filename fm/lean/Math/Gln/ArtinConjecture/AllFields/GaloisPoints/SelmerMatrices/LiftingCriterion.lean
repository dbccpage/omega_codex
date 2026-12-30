import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrices.TripleProduct
import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrices.MatrixEquivalence
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Gal.Mx
open ArtinSoluble ArtinSoluble.CA Module Matrix Tate
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {A k ι : Type} [CommRing A] [IsCNL A]
  [Fintype ι] [DecidableEq ι] [CommRing k] [Algebra A k]

def vc (x : ι → k) (t : k) : ι ⊕ Unit → k := Sum.elim x fun _ => t
section
variable {x y : ι → k} {t u : k} {G : Type}
theorem vc_add : vc x t + vc y u = vc (x + y) (t + u) := by ext (i | i) <;> rfl
theorem vc_sub : vc x t - vc y u = vc (x - y) (t - u) := by ext (i | i) <;> rfl
theorem vc_inj : vc x t = vc y u ↔ x = y ∧ t = u := by simp [vc, funext_iff]
theorem vc_zero : vc x t = 0 ↔ x = 0 ∧ t = 0 := by simp [vc, funext_iff]
theorem vc_surj (z : ι ⊕ Unit → k) : ∃ x t, z = vc x t := ⟨z ∘ .inl, z (.inr ()), by ext (i | i) <;> rfl⟩
theorem vc_surj' (z : G → ι ⊕ Unit → k) : ∃ (x : G → ι → k) (t : G → k), z = fun g => vc (x g) (t g) := by
  choose x t h using fun g => vc_surj (z g); exact ⟨x, t, funext h⟩
variable [Group G] [TopologicalSpace G] {β : G → ι → k} {η : G → k} {J : Set G}
theorem vc_cont : (IsCont A fun g => vc (β g) (η g)) ↔ IsCont A β ∧ IsCont A η :=
  ⟨fun h => ⟨.pi fun i => h.apply (.inl i), h.apply (.inr ())⟩, fun h => .pi (Sum.rec h.1.apply fun _ => h.2)⟩
theorem cup_vc (c : G → ι → k) (f : G → k) (g h) : cup (fun g => vc (β g) (η g)) (fun g => vc (c g) (f g)) g h =
    (c (g * h) - c g) ⬝ᵥ β g + (f (g * h) - f g) * η g := by simp [cup, vc, dotProduct]

variable (A J η) in
structure IsHom : Prop where
  mul : ∀ g h, η (g * h) = η g + η h
  cont : IsCont A η
  unr : ∀ g ∈ J, η g = 0
theorem IsHom.isContCocycle_trivial (h : IsHom A η J) : IsContCocycle A (1 : MatRep G Unit k).lin J fun g _ => η g :=
  ⟨fun a b => by ext; simp [h.mul], .pi fun _ => h.cont, fun g o => funext fun _ => h.unr g o⟩
end

variable (A) in
def sym {w : Place p} (ξ f : Loc F.G w → k) : k := pair A (fun g (_ : Unit) => ξ g) fun g _ => f g

variable {ρ : MatRep F.G ι k} {W : MatRep F.G (ι ⊕ Unit) k} {b c : F.G → ι → k} {s s' : F.Prime → ι → k} {e ξ : F.G → k} {v : F.Prime}

theorem IsHom.loc {J} (h : IsHom A ξ J) (w : Place p) : IsHom A (loc w ξ) ∅ :=
  ⟨fun a b => h.mul (toK a) (toK b), h.cont.comp (continuous_subtype_val.subtype_mk _), by simp⟩

variable (A S ρ b s ξ) in
def Lifts : Prop := ∃ β : F.G → ι → k, (∀ g h, β (g * h) = β g + (ρ g *ᵥ β h + ξ h • b g)) ∧ IsCont A β ∧ (∀ g ∈ inertiaOff F.G S.set, β g = 0) ∧
  ∀ v ∈ S.primes, up v = false → ∃ t, ∀ g ∈ Dec v, β g = ρ g *ᵥ t - t - ξ g • s v

variable (A S ρ b W) in
structure IsExt : Prop where
  rep : W.IsRep A S.set
  act : ∀ g x t, W g *ᵥ vc x t = vc (ρ g *ᵥ x + t • b g) t
  act' : ∀ g y t, W.tate A g *ᵥ vc y t = vc (ρ.dual g *ᵥ y) (y ⬝ᵥ b g⁻¹ + t)

variable [CharP k p]
theorem tate_eq (ρ : MatRep F.G ι k) : ρ.tate A = ρ.dual := MatRep.tate_eq_dual (CharP.cast_eq_zero k p) F.mu

variable (F k) in
theorem tate_one (hp : (p : A) ∈ nonunits A) (w : Place p) : IsTate A (1 : MatRep (Loc F.G w) Unit k) 1 :=
  ⟨hp, .one, (MatRep.tate_eq_dual (K := w.D ⊓ F.G) (CharP.cast_eq_zero k p) fun g h => F.mu g h.2).trans (by ext1; simp)⟩

theorem sym_zero (hp : (p : A) ∈ nonunits A) {w : Place p} {ξ : Loc F.G w → k} (h : IsHom A ξ ∅) : sym A ξ 0 = 0 :=
  ((tate_one F k hp w).form k ⟨_, h.isContCocycle_trivial⟩).map_zero

theorem form_inj (fk : IsField k) {w : Place p} (T : IsTate A (1 : MatRep (Loc F.G w) Unit k) 1) : Function.Injective (T.form k) := by
  let _ := fk.toField
  refine (injective_iff_map_eq_zero (T.form k)).2 fun x q => ?_
  obtain ⟨z, hz⟩ := T.mem_range_cobd x.2 fun χ hχ => (T.form_apply x ⟨χ, hχ⟩).symm.trans (by rw [q]; rfl)
  ext g i; simp [← hz]

theorem exists_ext (hρ : ρ.IsRep A S.set) (hb : IsArrow A S ρ b s false) : ∃ W, IsExt S A ρ W b := by
  let w (g) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) k := fromBlocks (ρ g) (.of fun i _ => b g i) 0 1
  have act (g x t) : w g *ᵥ vc x t = vc (ρ g *ᵥ x + t • b g) t := by ext (i | i) <;> simp [w, vc, mulVec, dotProduct, mul_comm]
  have ex {M N : Matrix (ι ⊕ Unit) (ι ⊕ Unit) k} (h : ∀ x t, M *ᵥ vc x t = N *ᵥ vc x t) : M = N :=
    ext_iff_mulVec.2 fun z => by obtain ⟨x, t, rfl⟩ := vc_surj z; exact h x t
  refine ⟨⟨⟨w, ex fun x t => by simp [act, (isContCocycle_inertiaOff hb).one]⟩, fun g h => ex fun x t => ?_⟩, ⟨hρ.p_mem, ?_,
    fun g o => ex fun x t => by simp [act, (isContCocycle_inertiaOff hb).unr g o, hρ.unr g o]⟩, act, fun g y t => ?_⟩
  · simp only [← mulVec_mulVec, act, col_mul hb, _root_.map_mul, mulVec_add, mulVec_smul]; congr 1; module
  · rintro (i | i) (j | j)
    exacts [hρ.cont i j, (isContCocycle_inertiaOff hb).cont.apply i, .const (0 : k), .const ((1 : Matrix Unit Unit k) i j)]
  · rw [tate_eq]; ext (i | i) <;> simp [w, vc, mulVec, dotProduct, mul_comm]

variable (hρ : ρ.IsRep A S.set) (hb : IsArrow A S ρ b s false) (hW : IsExt S A ρ W b) (hξ : IsHom A ξ (inertiaOff F.G S.set))
include hW

theorem IsExt.dual_iff : IsContCocycle A (W.tate A).lin (inertiaOff F.G S.set) (fun g => vc (c g) (e g⁻¹)) ↔
    IsContCocycle A ρ.dual.lin (inertiaOff F.G S.set) c ∧ IsCorner A S b c e := by
  constructor
  · rintro ⟨m, n, u⟩
    simp only [MatRep.lin_apply, hW.act', vc_add, vc_inj, vc_cont, vc_zero] at m n u
    refine ⟨⟨fun g h => (m g h).1, n.1, fun g o => (u g o).1⟩, fun g h => ?_, by simpa using n.2.comp continuous_inv,
      fun g o => by simpa using (u _ (inv_off o)).2⟩
    have := (m h⁻¹ g⁻¹).2
    simp only [_root_.mul_inv_rev, inv_inv] at this; linear_combination this
  · rintro ⟨hc, he⟩
    refine ⟨fun g h => ?_, vc_cont.2 ⟨hc.cont, he.cont.comp continuous_inv⟩, fun g o => vc_zero.2 ⟨hc.unr g o, he.unr _ (inv_off o)⟩⟩
    simp only [MatRep.lin_apply, hW.act', vc_add, vc_inj, _root_.mul_inv_rev, he.mul, inv_inv]
    exact ⟨hc.mul g h, by ring⟩

include hb
theorem IsExt.pair_eq (hc : IsArrow A S ρ.dual c s' true) (he : IsCorner A S b c e) (hv : v ∈ S.primes) {β : Loc F.G v.place → ι → k}
    (hx : IsContCocycle A (W.loc v.place).lin ∅ fun g => vc (β g) (ξ (toK g)))
    (hs : up v = false → ∃ t, ∀ g, β g = ρ (toK g) *ᵥ t - t - ξ (toK g) • s v) :
    pair A (fun g => vc (β g) (ξ (toK g))) (loc v.place fun g => vc (c g) (e g⁻¹)) =
      sym A (loc v.place ξ) (loc v.place fun g => thetaAt b c s s' e v g⁻¹) := by
  have T := hW.rep.isTate v.place
  have hy := loc_mem (hW.dual_iff.2 ⟨isContCocycle_inertiaOff hc, he⟩) v.place
  cases u : up v
  · obtain ⟨t, ht⟩ := hs u
    have := (T.form k).map_sub₂ ⟨_, hx⟩ ⟨_, T.cobd_mem (vc t 0)⟩ ⟨_, hy⟩
    simp only [IsTate.form_apply, T.pair_cobd _ hy, sub_zero, Submodule.coe_sub] at this
    have q : (fun g => vc (β g) (ξ (toK g))) - cobd (W.loc v.place).lin (vc t 0) = fun g => vc (-(ξ (toK g) • s v)) (ξ (toK g)) := by
      ext1 g; simp [hW.act, vc_sub, ht]
    rw [← this, q]
    refine congrArg (localInvariantCoeff A) (funext₂ fun g h => (cup_vc (loc v.place c) (fun g => e (toK g)⁻¹) g h).trans ?_)
    simp [cup, loc, thetaAt, u]; ring
  · have := (T.form k ⟨_, hx⟩).map_sub ⟨_, hy⟩ ⟨_, T.symm.cobd_mem (vc (s' v) 0)⟩
    simp only [IsTate.form_apply, T.pair_cobd' hx, sub_zero, Submodule.coe_sub] at this
    have q : (loc v.place fun g => vc (c g) (e g⁻¹)) - cobd ((W.tate A).loc v.place).lin (vc (s' v) 0) =
        fun g => vc 0 (thetaAt b c s s' e v (toK g)⁻¹) := by
      ext1 g; simp [hW.act', loc, vc_sub, thetaAt, u, hc.split v hv u (toK g) g.2.1]
    rw [← this, q]
    refine congrArg (localInvariantCoeff A) (funext₂ fun g h => (cup_vc _ _ g h).trans ?_)
    simp [cup, loc]

variable (A S ρ b s ξ) in
def Orth : Prop := ∀ c s' e, IsArrow A S ρ.dual c s' true → IsCorner A S b c e →
  ∑ v : S.primes, sym A (loc v.1.place ξ) (loc v.1.place fun g => thetaAt b c s s' e v g⁻¹) = 0

include hξ
theorem IsExt.exists_local (fk : IsField k) (H : Orth S A ρ b s ξ) (hv : v ∈ S.primes) : ∃ β : Loc F.G v.place → ι → k,
    (IsContCocycle A (W.loc v.place).lin ∅ fun g => vc (β g) (ξ (toK g))) ∧ (up v = false → ∀ g, β g = -(ξ (toK g) • s v)) := by
  cases u : up v
  · refine ⟨_, ⟨fun g h => ?_, vc_cont.2 ⟨((hξ.loc _).cont.smul (.const (s v))).neg, (hξ.loc _).cont⟩, by simp⟩, fun _ _ => rfl⟩
    simp only [loc, MatRep.lin_apply, MatRep.pull_apply, hW.act, vc_add, _root_.map_mul, hξ.mul, hb.split v hv u (toK g) g.2.1, mulVec_neg, mulVec_smul]
    congr 1; module
  have T := hW.rep.isTate v.place
  let _ := fk.toField
  have T1 := tate_one F k hW.rep.p_mem
  have := (T1 v.place).finrank_contCocycles.1
  let pr : W.localOneCocycles A v.place →ₗ[k] contCocycles A (1 : MatRep (Loc F.G v.place) Unit k).lin ∅ :=
    ⟨⟨fun x => ⟨_, IsContCocycle.map (π' := (1 : MatRep (Loc F.G v.place) Unit k).lin) x.2 (LinearMap.funLeft A k Sum.inr) fun g z => by
      obtain ⟨x, t, rfl⟩ := vc_surj z
      simp only [MatRep.lin_apply, MatRep.pull_apply, hW.act, MonoidHom.one_apply, one_mulVec]; rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨_, ⟨x, rfl⟩, q⟩ := exists_of_ann ((T1 v.place).form k) (LinearMap.range pr) ⟨_, (hξ.loc _).isContCocycle_trivial⟩ fun χ hχ => by
    have cχ : IsContCocycle A ((W.tate A).loc v.place).lin ∅ fun g => vc 0 (χ.1 g ()) :=
      ⟨fun g h => by simp [hW.act', vc_add, IsContCocycle.mul χ.2], vc_cont.2 ⟨.const _, (IsContCocycle.cont χ.2).apply _⟩, by simp⟩
    obtain ⟨z, hz⟩ := T.symm.mem_range_cobd cχ fun x hx => by
      rw [T.pair_flip hx cχ, neg_eq_zero]
      have o : pair A (fun g i => x g (.inr i)) χ.1 = 0 := by
        have o := hχ (pr ⟨x, hx⟩) (pr.mem_range_self _)
        rwa [IsTate.form_apply] at o
      refine Eq.trans (congrArg (localInvariantCoeff A) (funext₂ fun g h => ?_)) o
      simp [cup, vc]
    obtain ⟨y, t, rfl⟩ := vc_surj z
    replace hz := congrFun hz
    simp only [cobd_apply, MatRep.lin_apply, MatRep.pull_apply, hW.act', vc_sub, vc_inj, add_sub_cancel_right, sub_eq_zero] at hz
    have := H 0 (Pi.single v (-y)) 0 ⟨zero_mem _, fun w _ _ g hg => by
      obtain rfl | n := eq_or_ne w v
      · rw [Pi.single_eq_same, mulVec_neg, show ρ.dual g *ᵥ y = y from (hz ⟨g, hg, g.2⟩).1, sub_self]; rfl
      · simp [n]⟩ ⟨by simp, .const 0, by simp⟩
    rw [Fintype.sum_eq_single ⟨v, hv⟩ fun w n => ?_] at this
    · change sym A (loc v.place ξ) (fun g => χ.1 g ()) = 0
      refine Eq.trans (congrArg (sym A (loc v.place ξ)) (funext fun g => (hz g).2.symm.trans ?_)) this
      simp [loc, thetaAt, u]
    · refine Eq.trans (congrArg (sym A (loc w.1.place ξ)) (funext fun g => ?_)) (sym_zero hW.rep.p_mem (hξ.loc _))
      simp [loc, thetaAt, show w.1 ≠ v from Subtype.coe_ne_coe.2 n]
  have hz : (fun g i => x.1 g (.inr i)) = fun g _ => loc v.place ξ g := congrArg Subtype.val (form_inj fk _ q)
  clear q
  obtain ⟨x, hx⟩ := x
  obtain ⟨β, η, rfl⟩ := vc_surj' x
  obtain rfl : η = loc v.place ξ := funext fun g => congrFun₂ hz g ()
  exact ⟨β, hx, by simp⟩

omit hW
include hρ
theorem Lifts.orth (h : Lifts S A ρ b s ξ) : Orth S A ρ b s ξ := fun c s' e hc he => by
  obtain ⟨W, hW⟩ := exists_ext hρ hb
  obtain ⟨β, m, n, u, l⟩ := h
  have hx : IsContCocycle A W.lin (inertiaOff F.G S.set) fun g => vc (β g) (ξ g) :=
    ⟨fun g h => by simp [hW.act, vc_add, m, hξ.mul], vc_cont.2 ⟨n, hξ.cont⟩, fun g o => vc_zero.2 ⟨u g o, hξ.unr g o⟩⟩
  refine (Finset.sum_congr rfl fun v _ => ?_).trans (sum_pair (E.complex.mono F.le) S.isLevel (reps S) hW.rep hx (hW.dual_iff.2 ⟨isContCocycle_inertiaOff hc, he⟩))
  exact (hW.pair_eq hb hc he v.2 (β := loc v.1.place β) (loc_mem hx _) fun u => (l v v.2 u).imp fun t h g => h (toK g) g.2.1).symm

theorem Orth.lifts (fk : IsField k) (sha : ∀ η : F.G → k, IsHom A η (inertiaOff F.G S.set) → (∀ v ∈ S.primes, ∀ g ∈ Dec v, η g = 0) → η = 0)
    (H : Orth S A ρ b s ξ) : Lifts S A ρ b s ξ := by
  obtain ⟨W, hW⟩ := exists_ext hρ hb
  choose β hβ dn using fun v : S.primes => hW.exists_local hb hξ fk H v.2
  let _ := fk.toField
  have (v : S.primes) : FiniteDimensional k (W.localOneCocycles A v.1.place) := (hW.rep.isTate _).finrank_contCocycles.1
  let x : ∀ v : S.primes, W.localOneCocycles A v.1.place := fun v => ⟨_, hβ v⟩
  let L (v : S.primes) : Submodule k (W.localOneCocycles A v.1.place) :=
    { carrier := {z | ∀ g i, i = .inr () ∨ up v.1 = false → z.1 g i = 0}
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun a b g i h => (congrArg₂ (· + ·) (a g i h) (b g i h)).trans (add_zero (0 : k))
      smul_mem' := fun c _ a g i h => mul_eq_zero_of_right c (a g i h) }
  obtain ⟨B, hB⟩ : ∃ B : (∀ v : S.primes, W.localOneCocycles A v.1.place) →ₗ[k] (W.tate A).cocycles A S.set →ₗ[k] k,
      ∀ z y, B z y = ∑ v, pair A (z v).1 (loc v.1.place y.1) :=
    ⟨(pairAll hW.rep _).compl₂ (locAll S.set A _ (W.tate A)), fun _ _ => pairAll_apply ..⟩
  obtain ⟨z, hz, q⟩ := exists_of_ann B (.pi .univ L) x fun ⟨y, hy⟩ o => by
    obtain ⟨c, f, rfl⟩ := vc_surj' y
    obtain ⟨e, rfl⟩ : ∃ e : F.G → k, f = fun g => e g⁻¹ := ⟨fun g => f g⁻¹, by simp⟩
    obtain ⟨hc, he⟩ := hW.dual_iff.1 hy
    suffices ∀ v ∈ S.primes, up v = true → ∃ t, ∀ g ∈ Dec v, c g = ρ.dual g *ᵥ t - t by
      choose! s' hs using this
      rw [hB, ← H c s' e ⟨hc, hs⟩ he]
      exact Finset.sum_congr rfl fun v _ => hW.pair_eq hb ⟨hc, hs⟩ he v.2 (hβ v) fun u => ⟨0, fun g => by simp [dn v u]⟩
    intro v hv u
    lift v to S.primes using hv
    have T := hρ.isTate v.1.place
    rw [tate_eq] at T
    refine Exists.imp (fun t h g hg => (congrFun h ⟨g, hg, g.2⟩).symm) (T.symm.mem_range_cobd (loc_mem hc _) fun a ha => ?_)
    have ca : IsContCocycle A (W.loc v.1.place).lin ∅ fun g => vc (a g) 0 :=
      ⟨fun g h => by simp [hW.act, vc_add, ha.mul], vc_cont.2 ⟨ha.cont, .const _⟩, by simp⟩
    have := o (Pi.single v ⟨_, ca⟩) fun w _ => by
      obtain rfl | n := eq_or_ne w v
      · rw [Pi.single_eq_same]; intro g i h; rw [h.resolve_right (by simp [u])]; rfl
      · rw [Pi.single_eq_of_ne n]; exact (L w).zero_mem
    rw [hB, Fintype.sum_eq_single v fun w n => by
      rw [Pi.single_eq_of_ne n]; exact ((hW.rep.isTate _).form k).map_zero₂ ⟨_, loc_mem hy _⟩, Pi.single_eq_same] at this
    rw [T.pair_flip ha (loc_mem hc _), neg_eq_zero]
    exact Eq.trans (congrArg (localInvariantCoeff A) (funext₂ fun g h => by simp [cup, loc, vc])) this
  obtain ⟨y, ⟨m, n, u⟩, l⟩ := exists_global (E.complex.mono F.le) S.isLevel (reps S) hW.rep (x - z) fun y hy =>
    (hB _ ⟨y, hy⟩).symm.trans (by rw [LinearMap.map_sub₂, q, sub_self])
  obtain ⟨γ, η, rfl⟩ := vc_surj' y
  simp only [MatRep.lin_apply, hW.act, vc_add, vc_inj, vc_cont, vc_zero] at m n u
  have K (v : S.primes) : ∃ (a : ι → k) (t : k), ∀ g ∈ Dec v.1, ξ g - η g = 0 ∧ (up v.1 = false → -(ξ g • s v) - γ g = ρ g *ᵥ a + t • b g - a) := by
    obtain ⟨w, hw⟩ := l v
    obtain ⟨a, t, rfl⟩ := vc_surj w
    refine ⟨a, t, fun g hg => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ d : Loc F.G v.1.place, toK d = g := ⟨⟨g, hg, g.2⟩, rfl⟩
    have e : vc (β v g) (ξ (toK g)) - (z v).1 g - vc (γ (toK g)) (η (toK g)) = W (toK g) *ᵥ vc a t - vc a t := (congrFun hw g).symm
    rw [hW.act] at e
    exact ⟨by simpa [vc, hz v trivial g _ (.inl rfl)] using congrFun e (.inr ()),
      fun u => funext fun i => by simpa [vc, hz v trivial g _ (.inr u), dn v u] using congrFun e (.inl i)⟩
  choose a t K using K
  obtain rfl : ξ = η := sub_eq_zero.1 (sha _ ⟨fun g h => by simp only [Pi.sub_apply, hξ.mul, (m g h).2]; ring, hξ.cont.sub n.2,
    fun g o => by simp [hξ.unr g o, (u g o).2]⟩ fun v hv g hg => (K ⟨v, hv⟩ g hg).1)
  refine ⟨γ, fun g h => (m g h).1, n.1, fun g o => (u g o).1, fun v hv d => ⟨-(a ⟨v, hv⟩ + t ⟨v, hv⟩ • s v), fun g hg => ?_⟩⟩
  have e := (K ⟨v, hv⟩ g hg).2 d
  rw [hb.split v hv d g hg] at e
  rw [mulVec_neg, mulVec_add, mulVec_smul]
  linear_combination (norm := module) -e

end ArtinAllFields.Gal.Mx
