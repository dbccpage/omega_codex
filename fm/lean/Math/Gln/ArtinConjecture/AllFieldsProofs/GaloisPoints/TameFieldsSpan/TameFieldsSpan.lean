import Gln.ArtinConjecture.AllFields.GaloisPoints.NormalityAndFlatness

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YLetters1
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module ArtinAllFields ArtinAllFields.Gal

section Cramer
variable {Y k : Type} [CommRing Y] [Field k] {f : Y →+* k}

theorem mem_span_of_cramer {L M ι : Type} [AddCommGroup L] [Module Y L] [AddCommGroup M] [Module k M] [Fintype ι]
    (q : L →ₛₗ[f] M) (Φ : L →ₗ[Y] ι → Y) (Ψ : M →ₗ[k] ι → k) (comm : ∀ x, Ψ (q x) = f ∘ Φ x)
    (top : ∀ a : ι → k, ∃ m ∈ Submodule.span k (Set.range q), Ψ m = a)
    {m : M} (hm : m ∈ Submodule.span k (Set.range q)) (h0 : Ψ m = 0) :
    m ∈ Submodule.span k {d | ∃ x, Φ x = 0 ∧ d = q x} := by
  classical
  have sp : Submodule.span k (Set.range fun x => Ψ (q x)) = ⊤ := by
    refine eq_top_iff.2 fun a _ => ?_
    obtain ⟨m, hm, rfl⟩ := top a
    rw [Set.range_comp' (g := Ψ), ← Submodule.map_span]
    exact Submodule.mem_map_of_mem hm
  let B := Basis.ofSpan sp.ge
  let e := (Pi.basisFun k ι).indexEquiv B
  have hl (i : ι) : ∃ x, Ψ (q x) = B (e i) := Basis.ofSpan_subset sp.ge ⟨e i, rfl⟩
  choose l hl using hl
  let A : Matrix ι ι Y := Matrix.of fun i j => Φ (l i) j
  have hA : IsUnit (f.mapMatrix A) := by
    refine Matrix.linearIndependent_rows_iff_isUnit.1 ?_
    rw [show (f.mapMatrix A).row = B ∘ e from funext fun i => (comm (l i)).symm.trans (hl i)]
    exact B.linearIndependent.comp _ e.injective
  have hσ : f A.det ≠ 0 := by
    rw [RingHom.map_det]; exact (Matrix.isUnit_iff_isUnit_det _ |>.1 hA).ne_zero
  let P : M →ₗ[k] M := f A.det • LinearMap.id
    - ∑ i, (((LinearMap.proj i).comp (Matrix.vecMulLinear (f.mapMatrix A).adjugate)).comp Ψ).smulRight (q (l i))
  have key : ∀ x ∈ Submodule.span k (Set.range q), P x ∈ Submodule.span k {d | ∃ x, Φ x = 0 ∧ d = q x} := by
    intro x hx
    induction hx using Submodule.span_induction with
    | zero => simp
    | add x y _ _ a b => rw [map_add]; exact add_mem a b
    | smul r x _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a
    | mem x hx =>
      obtain ⟨x, rfl⟩ := hx
      refine Submodule.subset_span ⟨A.det • x - ∑ i, Matrix.vecMul (Φ x) A.adjugate i • l i, ?_, ?_⟩
      · rw [map_sub, map_smul, map_sum]
        have : ∑ i, Φ (Matrix.vecMul (Φ x) A.adjugate i • l i) = Matrix.vecMul (Matrix.vecMul (Φ x) A.adjugate) A := by
          funext j
          simp [Matrix.vecMul, dotProduct, A, Finset.sum_apply]
        rw [this, Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one, sub_self]
      · rw [map_sub, map_sum]
        simp only [map_smulₛₗ, P, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
          LinearMap.smul_apply, LinearMap.id_coe, id_eq, LinearMap.coe_comp, Function.comp_apply, LinearMap.proj_apply,
          Matrix.vecMulLinear_apply, comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [← RingHom.map_adjugate, RingHom.map_vecMul]
        rfl
  have := key m hm
  simp only [P, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
    LinearMap.id_coe, id_eq, LinearMap.coe_comp, Function.comp_apply, h0, map_zero, zero_smul, Finset.sum_const_zero,
    sub_zero] at this
  exact (Submodule.smul_mem_iff _ hσ).1 this

def push {J : Type} (f : Y →+* k) : (J → Y) →ₛₗ[f] J → k :=
  { toFun := fun g => f ∘ g, map_add' := fun _ _ => by ext; simp, map_smul' := fun _ _ => by ext; simp }
@[simp] theorem push_apply {J : Type} (f : Y →+* k) (g : J → Y) : push f g = f ∘ g := rfl

end Cramer

section Brackets
variable {n : ℕ} {R M : Type} [CommRing R] [CommRing M] {t : Fin n → R} {up : Bool}

theorem mul_entry_zero (d : R → M) (f : R →+* M) (hd : ∀ a b, d (a * b) = f a * d b + f b * d a) {a b : R}
    (ha : d a = 0) (hb : d b = 0) : d (a * b) = 0 := by simp [hd, ha, hb]

theorem field_cst {ξ : R → R} (hξ : ξ ∈ Der (RingHom.id R) (Set.range t)) (i m k) : ξ (cst t i m k) = 0 := by
  have one : ξ 1 = 0 := by have := hξ.2.1 1 1; simp at this; linear_combination this
  unfold cst
  refine Finset.prod_induction _ (fun a => ξ a = 0) (fun a b ha hb => ?_) one fun j _ => ?_
  · simp [hξ.2.1 a b, ha, hb]
  · split_ifs
    · exact hξ.2.2 _ ⟨j, rfl⟩
    · exact one

theorem derivation_twistedMul {ξ : R → R} (hξ : ξ ∈ Der (RingHom.id R) (Set.range t)) (x y : Mat n R) :
    (triangularAlgebraMul t x y).map ξ = triangularAlgebraMul t (x.map ξ) y + triangularAlgebraMul t x (y.map ξ) := by
  ext i k
  simp only [Matrix.map_apply, orderMul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  rw [show ξ (∑ m, cst t i m k * x i m * y m k) = ∑ m, ξ (cst t i m k * x i m * y m k) from
    map_sum (AddMonoidHom.mk' ξ hξ.1) _ _]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [hξ.2.1, field_cst hξ, RingHom.id_apply]
  ring

theorem field_one {ξ : R → R} (hξ : ξ ∈ Der (RingHom.id R) (Set.range t)) : (1 : Mat n R).map ξ = 0 := by
  have one : ξ 1 = 0 := by have := hξ.2.1 1 1; simp at this; linear_combination this
  have zero : ξ 0 = 0 := (AddMonoidHom.mk' ξ hξ.1).map_zero
  ext i k; by_cases h : i = k <;> simp [Matrix.one_apply, h, one, zero]

theorem algebraCommutator_omul (m x y : Mat n R) : algebraCommutator t m (triangularAlgebraMul t x y) = triangularAlgebraMul t (algebraCommutator t m x) y + triangularAlgebraMul t x (algebraCommutator t m y) := by
  simp only [← (Ot.of t).injective.eq_iff, algebraCommutator, map_add, map_sub, Ot.of_algebraMul, sub_mul, mul_sub]
  noncomm_ring

theorem twistedBracket_mem_tri {x y : Mat n R} (hx : x ∈ tri n R up) (hy : y ∈ tri n R up) : algebraCommutator t x y ∈ tri n R up :=
  sub_mem (triangularAlgebraMul_mem_triangular t hx hy).1 (triangularAlgebraMul_mem_triangular t hy hx).1

theorem twistedBracket_diag_eq_zero {x y : Mat n R} (hx : x ∈ tri n R up) (hy : y ∈ tri n R up) (i) : algebraCommutator t x y i i = 0 := by
  simp only [algebraCommutator, triangularAlgebraMul_eq_mul_of_triangular t hx hy, triangularAlgebraMul_eq_mul_of_triangular t hy hx, Matrix.sub_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases h : m = i
  · subst h; ring
  · have : Out up i m ∨ Out up m i := by cases up <;> simp [Out] <;> omega
    rcases this with a | a <;> simp [hx _ _ a, hy _ _ a]

theorem two_mul_finrank_tri (k : Type) [Field k] : 2 * finrank k (tri n k up) = (n + 1) * (n + 2) := by
  classical
  let e : tri n k up ≃ₗ[k] ({a : Fin (n + 1) × Fin (n + 1) // ¬ Out up a.1 a.2} → k) :=
    { toFun := fun y a => y.1 a.1.1 a.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun c => ⟨Matrix.of fun i l => if h : Out up i l then 0 else c ⟨(i, l), h⟩,
        fun i l h => dif_pos h⟩
      left_inv := fun y => Subtype.ext <| Matrix.ext fun i l => by
        by_cases h : Out up i l <;> simp [h, y.2 i l]
      right_inv := fun c => funext fun a => by simp [a.2] }
  let U := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter fun a => a.1 ≤ a.2
  let D := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter fun a => a.2 ≤ a.1
  have sw : U.card = D.card :=
    Finset.card_equiv (Equiv.prodComm _ _) fun a => by simp [U, D]
  have un : U ∪ D = Finset.univ := Finset.eq_univ_iff_forall.2 fun a => by simp [U, D, le_total]
  have it : U ∩ D = Finset.univ.diag := by ext a; simp [U, D, le_antisymm_iff]
  have := Finset.card_union_add_card_inter U D
  rw [un, it, Finset.diag_card] at this
  simp at this
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]
  have : ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter fun a => ¬ Out up a.1 a.2).card = U.card := by
    cases up
    · rw [sw]; congr 1; ext a; simp [D, Out]
    · congr 1; ext a; simp [U, Out]
  rw [this]
  nlinarith

end Brackets

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}

def ptO (O : Type) [CommRing O] [IsLocalRing O] [Algebra (Y n b S) O] : Point (Y n b S) :=
  ⟨(residue O).comp (algebraMap _ _)⟩

def pt0 (z : Point (Y n b S)) : Point (Y n b S) := ptO (Localization.AtPrime z.ker)

theorem ker_pt0 (z : Point (Y n b S)) : (pt0 z).ker = z.ker := by
  ext a
  exact (residue_eq_zero_iff _).trans (IsLocalization.AtPrime.to_map_mem_maximal_iff _ z.ker a)

theorem distinct_pt0 {z : Point (Y n b S)} {v : F.Prime} (h : z.pt.Distinct v) : (pt0 z).pt.Distinct v := by
  intro i l il
  obtain ⟨g, hg, ne⟩ := h il
  refine ⟨g, hg, fun e => ne ?_⟩
  simp only [GPt.δ, Point.pt, GPt.loc_map, El.map_y, Matrix.map_apply] at e ⊢
  have : ((upt n b S).loc v g).y i i - ((upt n b S).loc v g).y l l ∈ (pt0 z).ker := by simp [e]
  rw [ker_pt0] at this
  exact sub_eq_zero.1 (by simpa using this)

theorem vanish {z : Point (Y n b S)} {v : F.Prime} {s : Finset (Dec v × Fin (n + 1) × Fin (n + 1))}
    (hs : ∀ h, IsLocTan z v h → (∀ a ∈ s, h a.1 a.2.1 a.2.2 = 0) → h = 0)
    (tl : ∀ g : Dec v, ((upt n b S).loc v g).y ∈ tri n (Y n b S) (up v))
    {V : Type} [AddCommGroup V] [Module z.k V] [Module (Y n b S) V] [IsScalarTower (Y n b S) z.k V]
    (h : Dec v → Fin (n + 1) → Fin (n + 1) → V)
    (tri : ∀ g i l, Out (up v) i l → h g i l = 0)
    (mul : ∀ g g' i l, h (g * g') i l
      = ∑ m, (((upt n b S).loc v g').y m l • h g i m + ((upt n b S).loc v g).y i m • h g' m l))
    (cont : ∀ i l, IsCont (Y n b S) fun g => h g i l)
    (tors : ∀ g : Dec v, ↑g ∈ Tors v → ∀ i, h g i i = 0)
    (zero : ∀ a ∈ s, h a.1 a.2.1 a.2.2 = 0) (g i l) : h g i l = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff z.k _).1 fun φ => ?_
  let H : Dec v → Mat n z.k := fun g => Matrix.of fun i l => φ (h g i l)
  have hH : IsLocTan z v H :=
    { tri := fun g i l o => by simp [H, tri g i l o]
      mul := fun g g' => by
        ext i l
        simp only [H, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib, mul g g' i l,
          map_sum, map_add, LinearMap.map_smul_of_tower]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [Point.pt, GPt.loc_map, El.map_y, Matrix.map_apply, Algebra.smul_def]
        rw [mul_comm]
        rfl
      cont := fun i l => (cont i l).map (φ.restrictScalars (Y n b S))
      tors := fun g a i => by simp [H, tors g a i] }
  exact congrFun₂ (congrFun (hs H hH fun a ha => by simp [H, zero a ha]) g) i l

section Loc
variable (v : F.Prime)

theorem loc_mul (g g' : F.G) : ((upt n b S).loc v (g * g')).y
    = triangularAlgebraMul (upt n b S).t ((upt n b S).loc v g).y ((upt n b S).loc v g').y := by
  have h := isLocPt_universalPoint n b S
  rw [GPt.loc, h.mul, (h.uni v).uconj_gmul_distrib, groupMul_y_eq_algebraMul]
  rfl

theorem isCont_omul_apply {T : Type} [TopologicalSpace T] {u w : T → Mat n (Y n b S)} {t : Fin n → Y n b S}
    (a : ∀ i k, IsCont (Y n b S) fun g => u g i k) (c : ∀ i k, IsCont (Y n b S) fun g => w g i k) (i k) :
    IsCont (Y n b S) fun g => triangularAlgebraMul t (u g) (w g) i k := by
  simp only [orderMul_apply]
  exact IsCont.sum _ fun m _ => ((IsCont.const _).mul (a i m)).mul (c m k)

theorem isCont_const_entry {T : Type} [TopologicalSpace T] (m : Mat n (Y n b S)) (i k : Fin (n + 1)) :
    IsCont (Y n b S) fun _ : T => m i k := IsCont.const (m i k)

theorem cont_loc (i k : Fin (n + 1)) : IsCont (Y n b S) fun g : Dec v => ((upt n b S).loc v g).y i k := by
  have h := isLocPt_universalPoint n b S
  simp only [GPt.loc, unipotentConj, groupMul_y_eq_algebraMul]
  exact isCont_omul_apply (isCont_omul_apply (isCont_const_entry _) fun i k => (h.cont_y i k).comp continuous_subtype_val) (isCont_const_entry _) i k

theorem loc_tri (hv : Wild v) (g : Dec v) : ((upt n b S).loc v g).y ∈ tri n (Y n b S) (up v) :=
  (isLocPt_universalPoint n b S).tri v hv g g.2

def bracketDefect (ξ : Y n b S → Y n b S) (m : Mat n (Y n b S)) (g : Dec v) : Mat n (Y n b S) :=
  ((upt n b S).loc v g).y.map ξ - algebraCommutator (upt n b S).t m ((upt n b S).loc v g).y

variable {v} (hv : Wild v) {ξ : Y n b S → Y n b S} (hξ : ξ ∈ Der (RingHom.id (Y n b S)) (ts n b S))
  {m : Mat n (Y n b S)} (hm : m ∈ tri n (Y n b S) (up v))
include hv hξ hm

theorem bracketDefect_tri (g : Dec v) : bracketDefect v ξ m g ∈ tri n (Y n b S) (up v) := by
  refine sub_mem (fun i k o => ?_) (twistedBracket_mem_tri hm (loc_tri v hv g))
  rw [Matrix.map_apply, loc_tri v hv g i k o]
  exact (AddMonoidHom.mk' ξ hξ.1).map_zero

theorem bracketDefect_mul (g g' : Dec v) : bracketDefect v ξ m (g * g')
    = bracketDefect v ξ m g * ((upt n b S).loc v g').y + ((upt n b S).loc v g).y * bracketDefect v ξ m g' := by
  rw [← triangularAlgebraMul_eq_mul_of_triangular (upt n b S).t (bracketDefect_tri hv hξ hm g) (loc_tri v hv g'),
    ← triangularAlgebraMul_eq_mul_of_triangular (upt n b S).t (loc_tri v hv g) (bracketDefect_tri hv hξ hm g')]
  simp only [bracketDefect, Subgroup.coe_mul, loc_mul, derivation_twistedMul hξ, algebraCommutator_omul]
  simp only [← (Ot.of (upt n b S).t).injective.eq_iff, map_add, map_sub, Ot.of_algebraMul, sub_mul, mul_sub]
  abel

theorem bracketDefect_tors (g : Dec v) (hg : ↑g ∈ Tors v) (i) : bracketDefect v ξ m g i i = 0 := by
  have one : ξ 1 = 0 := by have := hξ.2.1 1 1; simp at this; linear_combination this
  have := ((isLocPt_universalPoint n b S).tors v hv g hg).1 i
  simp only [GPt.δ] at this
  simp [bracketDefect, Matrix.sub_apply, twistedBracket_diag_eq_zero hm (loc_tri v hv g), this, one]

omit hv in
theorem cont_bracketDefect {B : Type} [CommRing B] [Algebra (Y n b S) B] (hp : IsNilpotent (p : B)) (i k) :
    IsCont (Y n b S) fun g : Dec v => algebraMap (Y n b S) B (bracketDefect v ξ m g i k) := by
  have hd : algebraMap (Y n b S) B ∘ ξ ∈ Der (algebraMap (Y n b S) B) (ts n b S) :=
    ⟨fun a c => by simp [hξ.1], fun a c => by simp [hξ.2.1], fun a ha => by simp [hξ.2.2 a ha]⟩
  have c2 : IsCont (Y n b S) fun g : Dec v => algebraCommutator (upt n b S).t m ((upt n b S).loc v g).y i k :=
    (isCont_omul_apply (isCont_const_entry m) (cont_loc v) i k).sub (isCont_omul_apply (cont_loc v) (isCont_const_entry m) i k)
  refine ((?_ : IsCont (Y n b S) fun g : Dec v => algebraMap (Y n b S) B (ξ (((upt n b S).loc v g).y i k))).sub
    (c2.map (Algebra.linearMap (Y n b S) B))).congr fun g => by simp [bracketDefect]
  obtain ⟨N, fg, all, H⟩ := Univ.der_fg (h := Univ.isFFinite_Y) hp (Univ.toDer hd)
  obtain ⟨M, -, -, c⟩ := cont_loc (n := n) (b := b) (S := S) v i k
  refine ⟨N, fg, fun g => all _, fun j g => (c (j + 1) g).mono fun g' a => ?_⟩
  have := H (Ring.jacobson (Y n b S)) j (((upt n b S).loc v g').y i k - ((upt n b S).loc v g).y i k)
    (by simpa using Submodule.smul_mono le_rfl le_top a)
  rw [map_sub] at this
  exact this

theorem bracketDefect_step (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra (Y n b S) O]
    (hp : algebraMap (Y n b S) O p ∈ maximalIdeal O)
    {s : Finset (Dec v × Fin (n + 1) × Fin (n + 1))}
    (hs : ∀ h, IsLocTan (ptO (n := n) (b := b) (S := S) O) v h → (∀ a ∈ s, h a.1 a.2.1 a.2.2 = 0) → h = 0)
    (zero : ∀ a ∈ s, bracketDefect v ξ m a.1 a.2.1 a.2.2 = 0) :
    ∀ j g i l, algebraMap (Y n b S) O (bracketDefect v ξ m g i l) ∈ maximalIdeal O ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    let B := O ⧸ maximalIdeal O ^ (j + 1)
    let V := Submodule.torsionBySet O B (maximalIdeal O : Set O)
    let _ : Module (ResidueField O) V := (inferInstance : Module (O ⧸ maximalIdeal O) V)
    let _ : Module (ptO (n := n) (b := b) (S := S) O).k V := (inferInstance : Module (ResidueField O) V)
    have : IsScalarTower (Y n b S) (ptO (n := n) (b := b) (S := S) O).k V := ⟨fun a c x => by
      obtain ⟨c, rfl⟩ : ∃ c' : O, (residue O c' : (ptO (n := n) (b := b) (S := S) O).k) = c := residue_surjective c
      show (residue O (algebraMap (Y n b S) O a) * residue O c : ResidueField O) • x = a • (c • x : V)
      rw [← map_mul]
      show (algebraMap (Y n b S) O a * c) • x = a • c • x
      rw [mul_smul, algebraMap_smul]⟩
    have mem (g : Dec v) (i l) : algebraMap (Y n b S) B (bracketDefect v ξ m g i l) ∈ V := by
      rw [Submodule.mem_torsionBySet_iff]
      rintro ⟨a, ha⟩
      show Ideal.Quotient.mk _ (a * algebraMap (Y n b S) O (bracketDefect v ξ m g i l)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, pow_succ']
      exact Ideal.mul_mem_mul ha (ih g i l)
    have nil : IsNilpotent (p : B) := ⟨j + 1, by
      rw [← map_natCast (Ideal.Quotient.mk (maximalIdeal O ^ (j + 1))), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      refine Ideal.pow_mem_pow ?_ _
      simpa using hp⟩
    intro g i l
    have e := vanish (V := V) hs (loc_tri v hv) (fun g i l => ⟨_, mem g i l⟩)
      (fun g i l o => Subtype.ext (by simp [bracketDefect_tri hv hξ hm g i l o]))
      (fun g g' i l => Subtype.ext (by
        simp only [bracketDefect_mul hv hξ hm, Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib, map_sum,
          map_add, AddSubmonoidClass.coe_finset_sum, Submodule.coe_add, SetLike.val_smul, Algebra.smul_def, map_mul]
        exact Finset.sum_congr rfl fun c _ => by simp [Algebra.smul_def]; ring))
      (fun i l => IsCont.of_injective (V.subtype.restrictScalars (Y n b S)) Subtype.val_injective
        (cont_bracketDefect hξ hm nil i l))
      (fun g a i => Subtype.ext (by simp [bracketDefect_tors hv hξ hm g a i]))
      (fun a ha => Subtype.ext (by simp [zero a ha])) g i l
    exact Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Subtype.val e)


theorem bracketDefect_eq_zero [IsDomain (Y n b S)] {z : Point (Y n b S)} (hp : (p : Y n b S) ∈ z.ker)
    {s : Finset (Dec v × Fin (n + 1) × Fin (n + 1))}
    (hs : ∀ h, IsLocTan (pt0 z) v h → (∀ a ∈ s, h a.1 a.2.1 a.2.2 = 0) → h = 0)
    (zero : ∀ a ∈ s, bracketDefect v ξ m a.1 a.2.1 a.2.2 = 0) (g : Dec v) : bracketDefect v ξ m g = 0 := by
  have : IsNoetherianRing (Localization.AtPrime z.ker) :=
    IsLocalization.isNoetherianRing z.ker.primeCompl _ inferInstance
  have H := bracketDefect_step hv hξ hm (Localization.AtPrime z.ker)
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ z.ker (p : Y n b S)).2 hp) hs zero
  ext i l
  refine IsLocalization.injective (Localization.AtPrime z.ker) z.ker.primeCompl_le_nonZeroDivisors ?_
  rw [Matrix.zero_apply, map_zero, ← Ideal.mem_bot,
    ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (Localization.AtPrime z.ker)) (maximalIdeal.isMaximal _).ne_top]
  exact Submodule.mem_iInf _ |>.2 fun j => H j g i l

end Loc

theorem fields {z : Point (Y n b S)} (h : Clean n b S) (f : IsFree ∅ z) (hd : ∀ v, Wild v → z.pt.Distinct v) :
    expectedDimension n S ≤ z.tangentDim (ts n b S) ∧ ∀ d ∈ Der z.f (ts n b S),
      d ∈ Submodule.span z.k {d | ∃ ξ ∈ Der (RingHom.id (Y n b S)) (ts n b S), d = z.f ∘ ξ} := by
  have hp := f.p_mem
  have dz (d : Y n b S → z.k) : d ∈ Der z.f (↑(⊥ : Ideal (Y n b S)) : Set (Y n b S)) ↔ d ∈ Der z.f ∅ :=
    ⟨fun a => ⟨a.1, a.2.1, by simp⟩, fun a => ⟨a.1, a.2.1, fun x hx => by
      obtain rfl : x = 0 := by simpa using hx
      exact (AddMonoidHom.mk' d a.1).map_zero⟩⟩
  have De : Der z.f (↑(⊥ : Ideal (Y n b S)) : Set (Y n b S)) = Der z.f ∅ := Submodule.ext dz
  let ev : Der z.f (∅ : Set (Y n b S)) →ₗ[z.k] Fin n → z.k :=
    { toFun := fun d j => d.1 ((upt n b S).t j), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let i0 : LinearMap.ker ev →ₗ[z.k] Der z.f (ts n b S) :=
    { toFun := fun d => ⟨d.1.1, d.1.2.1, d.1.2.2.1, by rintro _ ⟨j, rfl⟩; exact congrFun d.2 j⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have : Module.Finite z.k (Der z.f (∅ : Set (Y n b S))) := finite_Der hp _
  have : Module.Finite z.k (Der z.f (ts n b S)) := finite_Der hp _
  have ker : finrank z.k (LinearMap.ker ev) ≤ z.tangentDim (ts n b S) :=
    LinearMap.finrank_le_finrank_of_injective (f := i0) fun a c e =>
      Subtype.ext (Subtype.ext (congrArg (fun x : Der z.f (ts n b S) => x.1) e))
  have rn := LinearMap.finrank_range_add_finrank_ker ev
  have le := IsFree.tangentDim_le h.toOk f hd
  have ran : finrank z.k (LinearMap.range ev) ≤ n := (Submodule.finrank_le _).trans (by simp)
  have ge : expectedDimension n S + n ≤ finrank z.k (Der z.f (∅ : Set (Y n b S))) := by
    have := h.isCut.le_tangentDim (z := z) bot_le hp
    rwa [Point.tangentDim, De] at this
  refine ⟨by omega, fun d hd' => ?_⟩
  have top : LinearMap.range ev = ⊤ := Submodule.eq_top_of_finrank_eq (by simp; omega)
  have sp := h.isCut.span_fields (z := z) bot_le hp (by rw [Point.tangentDim, De]; omega)
  let q : Der (RingHom.id (Y n b S)) (∅ : Set (Y n b S)) →ₛₗ[z.f] Y n b S → z.k :=
    (push z.f).comp (Submodule.subtype _)
  let Φ : Der (RingHom.id (Y n b S)) (∅ : Set (Y n b S)) →ₗ[Y n b S] Fin n → Y n b S :=
    { toFun := fun d j => d.1 ((upt n b S).t j), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let Ψ : (Y n b S → z.k) →ₗ[z.k] Fin n → z.k := LinearMap.funLeft z.k z.k (upt n b S).t
  have le' : Der z.f (∅ : Set (Y n b S)) ≤ Submodule.span z.k (Set.range q) := by
    rw [← De]
    refine sp.trans (Submodule.span_mono ?_)
    rintro _ ⟨ξ, hξ, rfl⟩
    let e := Ideal.Quotient.lift (⊥ : Ideal (Y n b S)) (RingHom.id _) fun a ha => by simpa using ha
    have ee (a : Y n b S) : e (Ideal.Quotient.mk ⊥ a) = a := Ideal.Quotient.lift_mk _ _ _
    refine ⟨⟨e ∘ ξ, fun a c => by simp [hξ.1], fun a c => by simp [hξ.2.1, ee], by simp⟩, funext fun a => ?_⟩
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (ξ a)
    simp only [← hx, q, LinearMap.comp_apply, push_apply, Submodule.subtype_apply, Function.comp_apply, ee]
    exact (Ideal.Quotient.lift_mk _ _ _).symm
  have hd0 : d ∈ Der z.f (∅ : Set (Y n b S)) := ⟨hd'.1, hd'.2.1, by simp⟩
  refine Submodule.span_le.2 ?_ (mem_span_of_cramer q Φ Ψ (fun _ => rfl) (fun a => ?_) (le' hd0)
    (funext fun j => hd'.2.2 _ ⟨j, rfl⟩))
  · rintro _ ⟨x, hx, rfl⟩
    exact Submodule.subset_span ⟨x.1, ⟨x.2.1, x.2.2.1, by rintro _ ⟨j, rfl⟩; exact congrFun hx j⟩, rfl⟩
  · obtain ⟨x, hx⟩ : a ∈ LinearMap.range ev := top ▸ Submodule.mem_top
    exact ⟨x.1, le' x.2, hx⟩

theorem derivation_mem_wildIdeal {v : F.Prime} {g : Dec v} {ξ : Y n b S → Y n b S}
    (hξ : ξ ∈ Der (RingHom.id (Y n b S)) (ts n b S)) {m : Mat n (Y n b S)} (hg : bracketDefect v ξ m g = 0)
    {a : Y n b S} (ha : a ∈ (upt n b S).trivialityIdeal g.1) : ξ a ∈ (upt n b S).trivialityIdeal g.1 := by
  set t := (upt n b S).t with ht
  set I := (upt n b S).trivialityIdeal g.1 with hI
  let π := Ideal.Quotient.mk I
  set x := ((upt n b S).x g.1).y with hx
  set k := (upt n b S).k v with hk
  obtain ⟨-, u1, u2⟩ := ((isLocPt_universalPoint n b S).uni v).uinv (t := t)
  have k1 : triangularAlgebraMul t (uinv t k) k = 1 := by simpa using congrArg El.y u1
  have k2 : triangularAlgebraMul t k (uinv t k) = 1 := by simpa using congrArg El.y u2
  have eloc : ((upt n b S).loc v g).y = triangularAlgebraMul t (triangularAlgebraMul t (uinv t k) x) k := by simp [GPt.loc, unipotentConj, hx, hk, ht]
  have ex : x = triangularAlgebraMul t (triangularAlgebraMul t k ((upt n b S).loc v g).y) (uinv t k) := by
    rw [eloc, orderMul_assoc, orderMul_assoc, orderMul_assoc, k2, orderMul_one, ← orderMul_assoc, k2, one_orderMul]
  have x1 : x.map π = 1 := by
    ext i l
    rw [Matrix.map_apply, show (1 : Mat n (Y n b S ⧸ I)) i l = π ((1 : Mat n (Y n b S)) i l) by
      by_cases e : i = l <;> simp [Matrix.one_apply, e]]
    exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, l, by simp [hx]⟩)
  have l1 : ((upt n b S).loc v g).y.map π = 1 := by
    rw [eloc, map_orderMul, map_orderMul, x1, orderMul_one, ← map_orderMul, k1, Matrix.map_one _ (map_zero π) (map_one π)]
  have dl : (((upt n b S).loc v g).y.map ξ).map π = 0 := by
    rw [sub_eq_zero.1 hg, algebraCommutator, Matrix.map_sub _ (map_sub π), map_orderMul, map_orderMul, l1, orderMul_one, one_orderMul, sub_self]
  have dx : (x.map ξ).map π = 0 := by
    rw [ex, derivation_twistedMul hξ, derivation_twistedMul hξ, add_orderMul, Matrix.map_add _ (map_add π), Matrix.map_add _ (map_add π)]
    simp only [map_orderMul, l1, dl, orderMul_zero, zero_orderMul, orderMul_one, add_zero]
    rw [← map_orderMul, ← map_orderMul, ← Matrix.map_add _ (map_add π), ← derivation_twistedMul hξ, k2, field_one hξ]
    exact Matrix.map_zero _ (map_zero π)
  induction ha using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨i, l, rfl⟩ := hr
    rw [Matrix.sub_apply, show ξ (x i l - (1 : Mat n (Y n b S)) i l) = ξ (x i l) from ?_]
    · exact Ideal.Quotient.eq_zero_iff_mem.1 (congrFun₂ dx i l)
    · have e := (AddMonoidHom.mk' ξ hξ.1).map_sub (x i l) ((1 : Mat n (Y n b S)) i l)
      have o : ξ ((1 : Mat n (Y n b S)) i l) = 0 := congrFun₂ (field_one hξ) i l
      simpa [o] using e
  | zero =>
    rw [show ξ 0 = 0 from (AddMonoidHom.mk' ξ hξ.1).map_zero]; exact zero_mem _
  | add r r' _ _ a c => rw [hξ.1]; exact add_mem a c
  | smul r r' hr' a =>
    rw [smul_eq_mul, hξ.2.1]
    exact add_mem (I.mul_mem_left _ a) (I.mul_mem_right _ hr')

theorem brackets_at {z : Point (Y n b S)} (hp : (p : Y n b S) ∈ z.ker) {v : F.Prime} (hv : Wild v)
    {s : Finset (Dec v × Fin (n + 1) × Fin (n + 1))}
    (hs : ∀ h, IsLocTan (pt0 z) v h → (∀ a ∈ s, h a.1 a.2.1 a.2.2 = 0) → h = 0)
    {dd : Y n b S → z.k} (hdd : dd ∈ Der z.f (ts n b S)) {mm : Mat n z.k} (hmm : mm ∈ tri n z.k (up v))
    (zero : ∀ a ∈ s, dd (((upt n b S).loc v a.1.1).y a.2.1 a.2.2)
      = algebraCommutator (z.f ∘ (upt n b S).t) mm (((upt n b S).loc v a.1.1).y.map z.f) a.2.1 a.2.2)
    (g : Dec v) (i l) :
    dd (((upt n b S).loc v g).y i l) = algebraCommutator (z.f ∘ (upt n b S).t) mm (((upt n b S).loc v g).y.map z.f) i l := by
  let g0 : Localization.AtPrime z.ker →+* z.k :=
    IsLocalization.lift (M := z.ker.primeCompl) (g := z.f) fun y => isUnit_iff_ne_zero.2 fun e => y.2 e
  have : IsLocalHom g0 := ⟨fun a ha => by
    obtain ⟨x, y, rfl⟩ := IsLocalization.exists_mk'_eq z.ker.primeCompl a
    refine (IsLocalization.AtPrime.isUnit_mk'_iff _ z.ker x y).2 fun hx => ha.ne_zero ?_
    exact (IsLocalization.lift_mk'_spec _ _ _ _).2 (by simpa using hx)⟩
  let ι0 : (pt0 z).k →+* z.k := IsLocalRing.ResidueField.lift g0
  let _ : Algebra (pt0 z).k z.k := ι0.toAlgebra
  have : IsScalarTower (Y n b S) (pt0 z).k z.k := .of_algebraMap_eq fun a => by
    show z.f a = IsLocalRing.ResidueField.lift g0 (residue _ (algebraMap (Y n b S) (Localization.AtPrime z.ker) a))
    rw [IsLocalRing.ResidueField.lift_residue_apply]
    exact (IsLocalization.lift_eq _ a).symm
  let H : Dec v → Mat n z.k := fun g => ((upt n b S).loc v g).y.map dd
    - algebraCommutator (z.f ∘ (upt n b S).t) mm (((upt n b S).loc v g).y.map z.f)
  have tf (g : Dec v) : ((upt n b S).loc v g).y.map z.f ∈ tri n z.k (up v) := fun i l o => by
    simp [loc_tri v hv g i l o]
  have Ht (g : Dec v) : H g ∈ tri n z.k (up v) := by
    refine sub_mem (fun i l o => ?_) (twistedBracket_mem_tri hmm (tf g))
    rw [Matrix.map_apply, loc_tri v hv g i l o]
    exact (AddMonoidHom.mk' dd hdd.1).map_zero
  have one : dd 1 = 0 := by have := hdd.2.1 1 1; simp at this; linear_combination this
  have cd (i m l) : dd (cst (upt n b S).t i m l) = 0 := by
    unfold cst
    refine Finset.prod_induction _ (fun a => dd a = 0) (fun a c ha hc => mul_entry_zero dd z.f hdd.2.1 ha hc) one
      fun c _ => ?_
    split_ifs
    · exact hdd.2.2 _ ⟨c, rfl⟩
    · exact one
  have dmul (x y : Mat n (Y n b S)) : (triangularAlgebraMul (upt n b S).t x y).map dd
      = triangularAlgebraMul (z.f ∘ (upt n b S).t) (x.map dd) (y.map z.f) + triangularAlgebraMul (z.f ∘ (upt n b S).t) (x.map z.f) (y.map dd) := by
    ext i l
    simp only [Matrix.map_apply, orderMul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
    rw [show dd (∑ m, cst (upt n b S).t i m l * x i m * y m l) = ∑ m, dd (cst (upt n b S).t i m l * x i m * y m l)
      from map_sum (AddMonoidHom.mk' dd hdd.1) _ _]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [hdd.2.1, cd, map_mul, ← map_cst]
    ring
  refine sub_eq_zero.1 (vanish (V := z.k) hs (loc_tri v hv) (fun g i l => H g i l)
    (fun g i l o => Ht g i l o) (fun g g' a c => ?_) (fun a c => ?_) (fun g hg a => ?_) (fun a ha => ?_) g i l)
  · have e : H (g * g') = H g * ((upt n b S).loc v g').y.map z.f + ((upt n b S).loc v g).y.map z.f * H g' := by
      rw [← triangularAlgebraMul_eq_mul_of_triangular (z.f ∘ (upt n b S).t) (Ht g) (tf g'), ← triangularAlgebraMul_eq_mul_of_triangular (z.f ∘ (upt n b S).t) (tf g) (Ht g')]
      simp only [H, Subgroup.coe_mul, loc_mul, dmul, map_orderMul, algebraCommutator_omul]
      simp only [← (Ot.of (z.f ∘ (upt n b S).t)).injective.eq_iff, map_add, map_sub, Ot.of_algebraMul, sub_mul, mul_sub]
      abel
    simp only [e, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, ← Finset.sum_add_distrib, Algebra.smul_def]
    exact Finset.sum_congr rfl fun m _ => by rw [mul_comm (H g a m)]; rfl
  · have nil : IsNilpotent (p : z.k) := ⟨1, by simpa using hp⟩
    obtain ⟨N, fg, all, HN⟩ := Univ.der_fg (h := Univ.isFFinite_Y) nil
      (Univ.toDer (A := Y n b S) (R := z.k) (d := dd) (s := ts n b S) hdd)
    have c1 : IsCont (Y n b S) fun g : Dec v => dd (((upt n b S).loc v g).y a c) := by
      obtain ⟨N', -, -, cc⟩ := cont_loc (n := n) (b := b) (S := S) v a c
      refine ⟨N, fg, fun g => all _, fun r g => (cc (r + 1) g).mono fun g' a' => ?_⟩
      have := HN (Ring.jacobson (Y n b S)) r (((upt n b S).loc v g').y a c - ((upt n b S).loc v g).y a c)
        (by simpa using Submodule.smul_mono le_rfl le_top a')
      rw [map_sub] at this
      exact this
    have c2 (i l) : IsCont (Y n b S) fun g : Dec v => z.f (((upt n b S).loc v g).y i l) :=
      (cont_loc v i l).map (Algebra.linearMap (Y n b S) z.k)
    have cm (i l) : IsCont (Y n b S) fun _ : Dec v => mm i l := IsCont.const (mm i l)
    have co {u w : Dec v → Mat n z.k} (a' : ∀ i l, IsCont (Y n b S) fun g => u g i l)
        (c' : ∀ i l, IsCont (Y n b S) fun g => w g i l) (i l) :
        IsCont (Y n b S) fun g => triangularAlgebraMul (z.f ∘ (upt n b S).t) (u g) (w g) i l := by
      simp only [orderMul_apply]
      exact IsCont.sum _ fun m _ => ((IsCont.const _).mul (a' i m)).mul (c' m l)
    exact c1.sub ((co cm c2 a c).sub (co c2 cm a c))
  · have := ((isLocPt_universalPoint n b S).tors v hv g hg).1 a
    simp only [GPt.δ] at this
    simp [H, twistedBracket_diag_eq_zero hmm (tf g), this, one]
  · exact sub_eq_zero.2 (zero a ha)

theorem map_bracket {M : Type} [CommRing M] (f : Y n b S →+* M) (v : F.Prime) (ξ : Y n b S → Y n b S)
    (m : Mat n (Y n b S)) (g : Dec v) (i l : Fin (n + 1)) :
    f (ξ (((upt n b S).loc v g).y i l))
        - algebraCommutator (f ∘ (upt n b S).t) (m.map f) (((upt n b S).loc v g).y.map f) i l
      = f (bracketDefect v ξ m g i l) := by
  have e : algebraCommutator (f ∘ (upt n b S).t) (m.map f) (((upt n b S).loc v g).y.map f)
      = (algebraCommutator (upt n b S).t m ((upt n b S).loc v g).y).map f := by
    rw [algebraCommutator, algebraCommutator, ← map_orderMul, ← map_orderMul, Matrix.map_sub _ (map_sub f)]
  rw [e, bracketDefect, Matrix.sub_apply, map_sub]
  rfl

set_option maxHeartbeats 1000000 in
theorem span_tame {z : Point (Y n b S)} (h : Clean n b S) (f : IsFree ∅ z) (hd : ∀ v, Wild v → z.pt.Distinct v) {d}
    (hm : d ∈ (upt n b S).fib z.f ∅) :
    d.1 ∈ Submodule.span z.k {d | ∃ ξ : Derivation ℤ (Y n b S) (Y n b S), (∀ j, ξ ((upt n b S).t j) = 0) ∧
      (∀ v, Wild v → ∀ g ∈ Dec v, ∀ a ∈ (upt n b S).trivialityIdeal g, ξ a ∈ (upt n b S).trivialityIdeal g) ∧ d = z.f ∘ ξ} := by
  classical
  have hp := f.p_mem
  have := h.isDomain
  let W := {v // v ∈ (wildLev F).primes}
  have wild (v : W) : Wild v.1 := mem_wildLev.1 v.2
  have hp0 : (p : Y n b S) ∈ (pt0 z).ker := ker_pt0 z ▸ hp
  choose s hcard hs using fun v : W => exists_locCoords h.toOk hp0 (wild v) (distinct_pt0 (hd _ (wild v)))
  obtain ⟨ge, sp⟩ := fields h f hd
  let ι := Σ v : W, s v
  let Ψ : ((Y n b S → z.k) × (W → Mat n z.k)) →ₗ[z.k] ι → z.k :=
    { toFun := fun x a => x.1 (((upt n b S).loc a.1.1 a.2.1.1).y a.2.1.2.1 a.2.1.2.2)
        - algebraCommutator (z.f ∘ (upt n b S).t) (x.2 a.1) (((upt n b S).loc a.1.1 a.2.1.1).y.map z.f) a.2.1.2.1 a.2.1.2.2
      map_add' := fun x y => funext fun a => by
        simp [algebraCommutator, add_orderMul, orderMul_add]; ring
      map_smul' := fun r x => funext fun a => by
        simp [algebraCommutator, smul_orderMul, orderMul_smul]; ring }
  let Φ : (Der (RingHom.id (Y n b S)) (ts n b S) × ((v : W) → tri n (Y n b S) (up v.1))) →ₗ[Y n b S] ι → Y n b S :=
    { toFun := fun x a => bracketDefect a.1.1 x.1.1 (x.2 a.1).1 a.2.1.1 a.2.1.2.1 a.2.1.2.2
      map_add' := fun x y => funext fun a => by
        simp [bracketDefect, algebraCommutator, add_orderMul, orderMul_add]; ring
      map_smul' := fun r x => funext fun a => by
        simp [bracketDefect, algebraCommutator, smul_orderMul, orderMul_smul]; ring }
  let q : (Der (RingHom.id (Y n b S)) (ts n b S) × ((v : W) → tri n (Y n b S) (up v.1))) →ₛₗ[z.f] ((Y n b S → z.k) × (W → Mat n z.k)) :=
    { toFun := fun x => (z.f ∘ x.1.1, fun v => (x.2 v).1.map z.f)
      map_add' := fun x y => Prod.ext (by ext; simp) (by ext; simp)
      map_smul' := fun r x => Prod.ext (by ext; simp) (by ext; simp) }
  have comm (x : (Der (RingHom.id (Y n b S)) (ts n b S) × ((v : W) → tri n (Y n b S) (up v.1)))) : Ψ (q x) = z.f ∘ Φ x := funext fun a => by
    exact map_bracket z.f a.1.1 x.1.1 _ _ _ _
  let j : (Der z.f (ts n b S) × ((v : W) → tri n z.k (up v.1))) →ₗ[z.k] ((Y n b S → z.k) × (W → Mat n z.k)) :=
    { toFun := fun x => (x.1.1, fun v => (x.2 v).1), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have rj (x : (Der z.f (ts n b S) × ((v : W) → tri n z.k (up v.1)))) : j x ∈ Submodule.span z.k (Set.range q) := by
    have : j x = LinearMap.inl z.k _ _ x.1.1 +
        LinearMap.inr z.k (Y n b S → z.k) _ (∑ v : W, Pi.single v (x.2 v).1) := by
      refine Prod.ext ?_ ?_ <;> simp [j, Finset.univ_sum_single]
    rw [this]
    refine add_mem ?_ ?_
    · have hmem := Submodule.mem_map_of_mem (f := LinearMap.inl z.k (Y n b S → z.k) (W → Mat n z.k)) (sp _ x.1.2)
      rw [Submodule.map_span] at hmem
      refine Submodule.span_le.2 ?_ hmem
      rintro _ ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨(⟨ξ, hξ⟩, 0), Prod.ext rfl (by ext; simp [q])⟩
    · simp only [map_sum]
      refine Submodule.sum_mem _ fun v _ => ?_
      rw [Matrix.matrix_eq_sum_single (x.2 v).1]
      simp only [← LinearMap.single_apply (R := z.k) (φ := fun _ : W => Mat n z.k), map_sum]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun l _ => ?_
      by_cases o : Out (up v.1) i l
      · rw [(x.2 v).2 i l o, Matrix.single_zero, map_zero, map_zero]
        exact zero_mem _
      rw [show Matrix.single i l ((x.2 v).1 i l) = (x.2 v).1 i l • Matrix.single i l (1 : z.k) by simp,
        map_smul, map_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0, Pi.single v ⟨Matrix.single i l 1, ?_⟩), ?_⟩)
      · intro a c oa
        exact Matrix.single_apply_of_ne _ _ _ _ _ (by rintro ⟨rfl, rfl⟩; exact o oa)
      · refine Prod.ext (by ext; simp [q]) (funext fun w => ?_)
        rcases eq_or_ne w v with rfl | ne <;> simp [q, Pi.single_apply, *]
  have : Module.Finite z.k (Der z.f (ts n b S)) := finite_Der hp _
  have : Module.Finite z.k ((upt n b S).fib z.f ∅) := finite_fib hp ∅
  have fw {K : LinearMap.ker (Ψ.comp j)} (v : W) (g : F.G) (hg : g ∈ Dec v.1) (i l) :
      (j K.1).1 (((upt n b S).loc v.1 g).y i l)
        = algebraCommutator (z.f ∘ (upt n b S).t) ((j K.1).2 v) (((upt n b S).loc v.1 g).y.map z.f) i l :=
    brackets_at hp (wild v) (hs v) K.1.1.2 (K.1.2 v).2 (fun a ha => sub_eq_zero.1 (congrFun (LinearMap.mem_ker.1 K.2) ⟨v, a, ha⟩)) ⟨g, hg⟩ i l
  let ext' : (W → Mat n z.k) → F.Prime → Mat n z.k := fun u v => if hv : v ∈ (wildLev F).primes then u ⟨v, hv⟩ else 0
  let i1 : LinearMap.ker (Ψ.comp j) →ₗ[z.k] (upt n b S).fib z.f ∅ :=
    { toFun := fun K => ⟨((j K.1).1, ext' (j K.1).2), K.1.1.2,
        fun v hv => by simp only [ext', dif_pos (mem_wildLev.2 hv)]; exact (K.1.2 ⟨v, mem_wildLev.2 hv⟩).2,
        fun v hv _ => by simp [ext', mem_wildLev, hv],
        fun v hv => absurd hv (Finset.notMem_empty v),
        fun v hv g hg i l => by
          have hv' : v ∈ (wildLev F).primes := mem_wildLev.2 (hv.resolve_right (Finset.notMem_empty v))
          simp only [ext', dif_pos hv']
          exact fw ⟨v, hv'⟩ g hg i l⟩
      map_add' := fun K K' => Subtype.ext (Prod.ext rfl (funext fun v => by
        simp only [ext']; by_cases hv : v ∈ (wildLev F).primes <;> simp [ext', hv, j]))
      map_smul' := fun r K => Subtype.ext (Prod.ext rfl (funext fun v => by
        by_cases hv : v ∈ (wildLev F).primes <;> simp [ext', hv, j])) }
  have inj : finrank z.k (LinearMap.ker (Ψ.comp j)) ≤ finrank z.k ((upt n b S).fib z.f ∅) := by
    refine LinearMap.finrank_le_finrank_of_injective (f := i1) fun K K' e => Subtype.ext ?_
    have e1 := congrArg Prod.fst (congrArg Subtype.val e)
    have e2 := congrArg Prod.snd (congrArg Subtype.val e)
    refine Prod.ext (Subtype.ext e1) (funext fun v => Subtype.ext ?_)
    simpa [i1, ext', j, v.2] using congrFun e2 v.1
  have rn := LinearMap.finrank_range_add_finrank_ker (Ψ.comp j)
  have top : LinearMap.range (Ψ.comp j) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    have le := f.le
    simp only [tamePrimeCount, Finset.filter_empty, Finset.card_empty, mul_zero, add_zero] at le
    have eD : finrank z.k (Der z.f (ts n b S) × ((v : W) → tri n z.k (up v.1))) = z.tangentDim (ts n b S) + ∑ v : W, finrank z.k (tri n z.k (up v.1)) := by
      rw [Module.finrank_prod, Module.finrank_pi_fintype]; rfl
    have et : 2 * ∑ v : W, finrank z.k (tri n z.k (up v.1)) = Fintype.card W * ((n + 1) * (n + 2)) := by
      simp [Finset.mul_sum, two_mul_finrank_tri]
    have es : 2 * Fintype.card ι ≤ (2 * F.d + Fintype.card W) * ((n + 1) * (n + 2)) := by
      simp only [ι, Fintype.card_sigma, Fintype.card_coe, Finset.mul_sum]
      refine (Finset.sum_le_sum fun v _ => hcard v).trans ?_
      rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
        Finset.sum_coe_sort (wildLev F).primes (fun v => v.place.locDeg F.G),
        ← Finset.sum_filter_add_sum_filter_not _ (fun v : F.Prime => up v = true)]
      simp only [Bool.not_eq_true]
      rw [sum_locDeg, sum_locDeg, ← two_mul]
    rw [Module.finrank_fintype_fun_eq_card]
    rw [eD] at rn
    nlinarith
  set m₀ : ((Y n b S → z.k) × (W → Mat n z.k)) := (d.1, fun v => d.2 v.1)
  have mem0 : m₀ = j (⟨d.1, hm.1⟩, fun v => ⟨d.2 v.1, hm.2.1 v.1 (wild v)⟩) := rfl
  have := mem_span_of_cramer q Φ Ψ comm (fun a => by
    obtain ⟨x, hx⟩ : a ∈ LinearMap.range (Ψ.comp j) := top ▸ Submodule.mem_top
    exact ⟨_, rj x, hx⟩) (mem0 ▸ rj _ : m₀ ∈ Submodule.span z.k (Set.range q)) (funext fun a => by
      refine sub_eq_zero.2 ?_
      exact hm.2.2.2.2 a.1.1 (.inl (wild a.1)) _ a.2.1.1.2 _ _)
  have hmem := Submodule.mem_map_of_mem (f := LinearMap.fst z.k (Y n b S → z.k) (W → Mat n z.k)) this
  rw [Submodule.map_span] at hmem
  refine Submodule.span_le.2 ?_ hmem
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hd' : x.1.1 ∈ Der (algebraMap (Y n b S) (Y n b S)) (ts n b S) := x.1.2
  refine Submodule.subset_span ⟨Univ.toDer hd', fun c => x.1.2.2.2 _ ⟨c, rfl⟩, fun v hv g hg a ha => ?_, rfl⟩
  let w : W := ⟨v, mem_wildLev.2 hv⟩
  exact derivation_mem_wildIdeal (g := ⟨g, hg⟩) x.1.2
    (bracketDefect_eq_zero hv x.1.2 (x.2 w).2 hp (hs w) (fun a ha => congrFun hx ⟨w, a, ha⟩) _) ha

end ArtinAllFieldsProofs.YLetters1
