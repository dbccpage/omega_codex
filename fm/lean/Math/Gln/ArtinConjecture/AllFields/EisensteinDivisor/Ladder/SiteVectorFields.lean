import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SymbolDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.BaseRing
noncomputable section
namespace ArtinAllFields.EisensteinLadder.SiteDer
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing EisensteinContinuation₃ TrivSqZeroExt
open ArtinAllFieldsProofs.YSymm (exists_dual snd_twistedMul fst_twistedMul snd_inl_map fst_inl_map map_conj_eq)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R] {n : ℕ} {S : F.Lev} {b : Frame F}

def jet (ξ : Derivation ℤ R R) : R →+* DualNumber R where
  toFun a := inl a + inr (ξ a)
  map_one' := by simp
  map_zero' := by simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [mul_comm]

@[simp] theorem fst_jet (ξ) (a : R) : (jet ξ a).fst = a := add_zero a
@[simp] theorem snd_jet (ξ) (a : R) : (jet ξ a).snd = ξ a := zero_add (ξ a)

theorem extend (𝒜 : Base O n b S) (f : Y n b S →+* DualNumber 𝒜.A) (e : ∀ a, (f a).fst = 𝒜.ι a) : ∃ ξ : Derivation ℤ 𝒜.A 𝒜.A, ∀ a, ξ (𝒜.ι a) = (f a).snd := by
  have := (exists_dual (R := 𝒜.A)).1
  have : IsLocalHom f := ⟨fun a u => .of_map 𝒜.ι _ (e a ▸ isUnit_iff_isUnit_fst.1 u)⟩
  obtain ⟨g, h, -⟩ := InitialPoints₂.hom_of_etale 𝒜 (InitialPoints₂.etale 𝒜) f
  have k (x) : (g x).fst = x := AlgHom.congr_fun ((InitialPoints₂.hom_of_etale 𝒜 (InitialPoints₂.etale 𝒜) 𝒜.ι).unique (y₁ := (fstHom O _ _).comp g) (y₂ := .id _ _)
    (fun a => (congrArg fst (h a)).trans (e a)) fun _ => rfl) x
  exact ⟨.mk' (AddMonoidHom.mk' (fun y => snd (g y)) fun x y => by simp).toIntLinearMap fun x y => by simp [k, mul_comm], fun a => congrArg snd (h a)⟩

theorem extend_der (𝒜 : Base O n b S) (ξ : Derivation ℤ (Y n b S) (Y n b S)) : ∃ ξ' : Derivation ℤ 𝒜.A 𝒜.A, ∀ a, ξ' (𝒜.ι a) = 𝒜.ι (ξ a) := by
  obtain ⟨f, f1, f2⟩ : ∃ f : Y n b S → DualNumber 𝒜.A, (∀ a, fst (f a) = 𝒜.ι a) ∧ ∀ a, snd (f a) = 𝒜.ι (ξ a) :=
    ⟨fun a => (𝒜.ι a, 𝒜.ι (ξ a)), fun _ => rfl, fun _ => rfl⟩
  let g : Y n b S →+* DualNumber 𝒜.A := by
    refine { toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ } <;> intros <;> ext <;> simp [f1, f2, mul_comm]
  exact (extend 𝒜 g f1).imp fun _ h a => (h a).trans (f2 a)

variable (b S) in
def Full (P : GPt F n R) : Prop := ∀ P' : GPt F n (DualNumber R), IsLocPt b S P' → P'.map fst = P → ∃ ξ, P.map (jet ξ) = P'

theorem full (𝒜 : Base O n b S) : Full S b 𝒜.P := fun P' h e => by
  obtain ⟨_, -, _⟩ := exists_dual (R := 𝒜.A)
  obtain ⟨f, _, rfl⟩ := h.exists_hom
  have e : (fstHom 𝒜.A 𝒜.A 𝒜.A).toRingHom.comp f = 𝒜.ι := Y.hom_ext e
  have e (x) : (f x).fst = 𝒜.ι x := RingHom.congr_fun e x
  exact (extend 𝒜 f e).imp fun ξ k => congrArg (upt n b S).map (show jet ξ ∘ 𝒜.ι = f by ext <;> simp [e, k])

variable [IsCNL R] {P : GPt F (n + 1) R}

theorem symm {ξ : Derivation ℤ R R} {β} (t : ∀ j, ξ (P.t j) = if j = .last n then -β * P.t j else 0)
    (δ : ∀ v, Wild v → ∀ g ∈ Dec v, ∀ i, (P.map (jet ξ)).δ v i g = (P.map (inlHom R R)).δ v i g) (η : (P.map (jet ξ)).η = (P.map (inlHom R R)).η)
    (c : ∀ g, ((P.map (jet ξ)).mat g).charpoly = ((P.map (inlHom R R)).mat g).charpoly) : IsSymmetry P ξ β := by
  have k {a} (e : jet ξ a = inlHom R R a) : ξ a = 0 := by simpa using congrArg snd e
  simp only [GPt.δ_map, GPt.mat_map, Matrix.charpoly_map, Polynomial.ext_iff, Polynomial.coeff_map] at δ c
  exact ⟨t, fun v w g m i => k (δ v w g m i), fun w i => k (congr_fun₂ η w i), fun g i => k (c g i)⟩

variable (h : IsLocPt b S P) (fu : Full S b P)
include h fu

theorem inner (m : Mat (n + 1) R) : ∃ ξ, IsSymmetry P ξ 0 ∧ (∀ g, (P.x g).y.map ξ = algebraCommutator P.t m (P.x g).y) ∧
    ∀ v, Wild v → ∃ β ∈ tri (n + 1) _ (up v), (P.k v).map ξ = triangularAlgebraMul P.t m (P.k v) + triangularAlgebraMul P.t (P.k v) β := by
  obtain ⟨_, _, _⟩ := exists_dual (R := R)
  obtain ⟨u, u1, u2⟩ : ∃ u : Mat (n + 1) (DualNumber R), u.map fst = 1 ∧ u.map snd = m := ⟨.of fun i l => ((1 : Mat (n + 1) R) i l, m i l), rfl, rfl⟩
  have h0 := h.map (inlHom R R)
  obtain ⟨P', c, l⟩ := h0.exists_conj (u := u) fun i l => by
    simp [isUnit_iff_isUnit_fst, show (u i l).fst = _ from congr_fun₂ u1 i l, Matrix.one_apply, apply_ite fst]
  obtain ⟨ξ, rfl⟩ := fu P' l (map_conj_eq (fstHom R R R).toRingHom h0.toIsFlagged l.toIsFlagged u1 c.t c.x c.k c.η)
  have j1 (y : Mat (n + 1) R) : (y.map (jet ξ)).map fst = y := by ext; simp
  have j2 (y : Mat (n + 1) R) : (y.map (jet ξ)).map snd = y.map ξ := by ext; simp
  have x (g) : triangularAlgebraMul (inl ∘ P.t) ((P.x g).y.map (jet ξ)) u = triangularAlgebraMul (inl ∘ P.t) u ((P.x g).y.map inl) := congrArg El.y (c.x g)
  refine ⟨ξ, symm (fun j => by simpa using congrArg snd (congrFun c.t j)) c.δ c.η fun g => ?_, fun g => ?_, fun v w => ?_⟩
  · obtain ⟨U, e⟩ : IsUnit (toMat (inl ∘ P.t) u) := (Matrix.isUnit_iff_isUnit_det _).2 (.of_map (fstHom R R R).toRingHom _ (by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, map_toMat, show u.map (fstHom R R R).toRingHom = 1 from u1, toMat_one]; simp))
    have := congrArg (toMat (inl ∘ P.t)) (x g)
    rw [toMat_orderMul, toMat_orderMul, ← e, ← Units.eq_mul_inv_iff_mul_eq] at this
    rw [GPt.mat, c.t]
    exact (congrArg _ this).trans (by rw [Matrix.charpoly_mul_comm, Units.inv_mul_cancel_left]; rfl)
  · have e := congrArg (·.map snd) (x g)
    simp only [snd_twistedMul, u1, u2, orderMul_one, one_orderMul, snd_inl_map, fst_inl_map, zero_add, j1, j2] at e
    rw [algebraCommutator, ← e, add_sub_cancel_left]
  obtain ⟨β, hβ, e⟩ := c.k v w
  change triangularAlgebraMul (inl ∘ P.t) u ((P.k v).map inl) = triangularAlgebraMul (inl ∘ P.t) ((P.k v).map (jet ξ)) β at e
  have k1 : triangularAlgebraMul P.t (uinv P.t (P.k v)) (P.k v) = 1 := congrArg El.y ((h.uni v).uinv P.t).2.1
  have e0 := congrArg (fun y => triangularAlgebraMul P.t (uinv P.t (P.k v)) (y.map fst)) e
  simp only [fst_twistedMul, u1, one_orderMul, fst_inl_map, j1, ← orderMul_assoc, k1] at e0
  have e' := congrArg (·.map snd) e
  simp only [snd_twistedMul, u1, u2, one_orderMul, snd_inl_map, fst_inl_map, zero_add, j1, j2, ← e0, orderMul_one] at e'
  exact ⟨(-1 : R) • β.map snd, fun a c o => by simp [hβ a c o], by rw [orderMul_smul, e']; simp⟩

theorem euler_col : ∃ ξ, IsSymmetry P ξ 1 ∧ (∀ g, (P.x g).y.map ξ = edge true (P.x g).y) ∧ ∀ v, (P.k v).map ξ = edge true (P.k v) := by
  obtain ⟨_, _, -⟩ := exists_dual (R := R)
  let u (a : Fin (n + 1)) : (DualNumber R)ˣ :=
    ⟨1 + inr (if a = .last n then 1 else 0), 1 - inr (if a = .last n then 1 else 0), by split_ifs <;> ext <;> simp, by split_ifs <;> ext <;> simp⟩
  have w (i l) : wt (fun a => (u a).1) l i = 1 + inr (if i ≠ l ∧ l = .last _ then 1 else 0) := by
    rw [wt, Fintype.prod_eq_single (Fin.last n) fun a h => by simp [u, h],
      if_congr (Q := i ≠ l ∧ l = .last _) (by simp only [Ne, Fin.ext_iff, Fin.val_last]; omega) rfl rfl]
    split_ifs <;> simp [u]
  have e : ((P.map (inlHom R R)).scale u).map fst = P := by simp only [GPt.scale, w]; ext <;> simp [u, apply_ite fst]
  have h' := h.map (inlHom R R)
  obtain ⟨ξ, k⟩ := fu _ ⟨h'.1.scale u, h'.2, fun c a => h.3 c (by
    rw [isUnit_iff_isUnit_fst, fst_sub, ← GPt.coord_map _ fst, e] at a
    convert a; cases c <;> simp [GPt.coord, Frame.o, Matrix.one_apply, apply_ite fst])⟩ e
  obtain ⟨-, δ, c⟩ := k ▸ h'.toIsFlagged.scale u
  have co (c) := congrArg (fun Q => (Q.coord c).snd) k
  simp only [GPt.scale, w] at co
  refine ⟨ξ, symm (fun j => ?_) (fun _ _ _ _ _ => by rw [δ]) (congrArg GPt.η k :) c, fun g => Matrix.ext fun i l => ?_, fun v => Matrix.ext fun i l => ?_⟩
  · simpa [GPt.coord, u, neg_ite, apply_ite snd] using co (.t j)
  · simpa [GPt.coord, edge, apply_ite snd] using co (.y g i l)
  · simpa [GPt.coord, edge, apply_ite snd] using co (.k v i l)

theorem euler (col) : ∃ ξ, IsSymmetry P ξ 1 ∧ (∀ g, (P.x g).y.map ξ = edge col (P.x g).y) ∧ ∀ v, (P.k v).map ξ = edge col (P.k v) := by
  cases col; swap; · exact euler_col h fu
  obtain ⟨ξ, s, x, k⟩ := euler_col h fu
  obtain ⟨m, tr, br⟩ : ∃ m : Mat (n + 1) R, (∀ u, m ∈ tri _ R u) ∧ ∀ y, algebraCommutator P.t m y = edge false y - edge true y := by
    refine ⟨.diagonal fun i => if i = .last _ then 1 else 0, fun u i l o => Matrix.diagonal_apply_ne _ (by rintro rfl; simp [Out] at o), fun y => ?_⟩
    ext i l
    by_cases e : i = l <;> simp [algebraCommutator, orderMul_apply, edge, Matrix.diagonal_apply, e]
  obtain ⟨ζ, s', x', k'⟩ := inner h fu m
  have add (y : Mat (n + 1) R) : y.map (ξ + ζ : Derivation ..) = y.map ξ + y.map ζ := rfl
  refine ⟨ξ + ζ, ⟨fun j => by simp [s.t, s'.t], fun v w g m i => by simp [s.δ v w g m, s'.δ v w g m], by simp [s.η, s'.η], by simp [s.charpoly, s'.charpoly]⟩,
    fun g => by rw [add, x, x', br, add_sub_cancel], fun v => ?_⟩
  suffices (P.k v).map ζ - algebraCommutator P.t m (P.k v) = 0 by rw [add, k, sub_eq_zero.1 this, br, add_sub_cancel]
  have z (i l) (o : i ≠ l → P.k v i l = 0) : ((P.k v).map ζ - algebraCommutator P.t m (P.k v)) i l = 0 := by
    by_cases e : i = l
    · simp [br, edge, e, (h.uni v).2]
    · simp [br, edge, o e]
  by_cases w : Wild v
  swap; · exact Matrix.ext fun i l => z i l (h.k_tame v w ▸ Matrix.one_apply_ne)
  obtain ⟨β, hβ, e⟩ := k' v w
  rw [e, algebraCommutator, add_sub_sub_cancel, ← orderMul_add] at z ⊢
  obtain ⟨un, k1, -⟩ := (h.uni v).uinv P.t
  suffices β + m = 0 by ext; simp [this, orderMul_apply]
  ext i l
  by_cases o : Out (up v) i l
  · exact add_mem hβ (tr _) i l o
  rw [← one_orderMul P.t (β + m), ← show triangularAlgebraMul P.t (uinv P.t (P.k v)) (P.k v) = 1 from congrArg El.y k1, orderMul_assoc, orderMul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases o' : Out (!up v) i a
  · simp [un.1 i a o']
  rw [z a l fun ne => (h.uni v).1 a l (by revert o o'; cases up v <;> simp [Out] <;> omega), mul_zero]

end ArtinAllFields.EisensteinLadder.SiteDer
