import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.Monic.Multiplicativity
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.Monic.Line
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasureDefs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.HahnBanachIngleton
noncomputable section
namespace ArtinAllFields.Kron.MonicAffineCocycles
open Matrix
open ArtinSoluble.Z.K (Af Pl idem cob CMTypeData Witt)
variable {E J A k : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J] [CommRing A] [Field k] {P : Set (Pl E)} {χ : Eˣ →* A} {π : A →+* k}
  {p : ℕ} {μ : Set (Af E) → A} {V : Set (Af E)} {u a : Eˣ}

variable (J) in
def up (V : Set (Af E)) : Set (J → Af E) := Set.univ.pi fun _ => V

variable (J) in
def gl : Eˣ →* GL J E := Units.map (algebraMap E (Matrix J J E))

theorem gl_val : (gl J u).val = diagonal fun _ => u.1 := rfl

theorem act_up : act P (gl J u) '' up J V = up J ((sp P u.1⁻¹ u * ·) '' V) := by
  rw [up, up, ← Set.piMap_image_univ_pi]
  refine Set.image_congr fun y _ => funext fun i => ?_
  simp only [act, ← map_inv, gl_val, diagonal_map (map_zero _), Pi.add_apply, Pi.smul_apply, vecMul_diagonal, mulVec_diagonal,
    Units.val_inv_eq_inv_val, Pi.map_apply, sp, smul_eq_mul]
  ring

theorem isTest_up {O} (h : IsTest O V) : IsTest .univ (up J V) := (IsTest.pi fun _ : J => h).univ

theorem equivariant (h : IsSczechRelation P χ μ) (u : Eˣ) (t : IsTest (punct P) V) : χ u * μ ((sp P u.1⁻¹ u * ·) '' V) = μ V := by
  obtain ⟨m, pw, rel⟩ := h.rel 1
  have sy (u : Eˣ) (ξ : Matrix (Fin 1) (Fin 1) E) (e : ξ 0 0 = u) : symbol P χ m ξ (up _ V) = χ u * μ ((sp P u.1⁻¹ u * ·) '' V) := by
    obtain rfl : ξ = (gl _ u).val := by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, e]; rfl
    have un : IsUnit (sp P u.1⁻¹ u) := isUnit_piecewiseAdele (inv_ne_zero u.ne_zero) u.ne_zero
    rw [symbol, dif_pos (Units.isUnit _), IsUnit.unit_of_val_units, act_up, up, pw.pi]
    · rw [Fin.prod_univ_one]; congr 2; ext; simp [gl_val]
    refine fun _ => t.image (Homeomorph.smul un.unit) fun y hy => (?_ : sp P u.1⁻¹ u * y ∈ _)
    simpa only [punct, Set.mem_setOf_eq, smul_eq_mul, mul_left_comm (idem _), Ne, un.mul_right_eq_zero] using hy
  have ne {Q} {f : Fin 1 → E} {y : Fin 1 → Af E} (hf : f 0 ≠ 0) (hy : idem Q * y 0 ≠ 0) : idem Q * pair f y ≠ 0 := by
    rwa [pair, Fin.sum_univ_one, mul_left_comm, Ne, (hf.isUnit.map _).mul_right_eq_zero]
  have := rel (fun i _ => (![1, u] i).1) (up _ V) ((isTest_up t).of_sub fun y hy =>
    ⟨Set.forall_mem_range.2 fun i => ne (Units.ne_zero _) (t.sub (hy 0 trivial)).2,
      fun T _ ⟨f, f0, z⟩ => ⟨f, z, ne (fun e => f0 (funext (Fin.forall_fin_one.2 e))) (t.sub (hy 0 trivial)).1⟩⟩)
  rw [Fin.sum_univ_two, sy u _ rfl, sy 1 _ rfl] at this
  simpa [piecewiseAdele_self, add_neg_eq_zero] using this

theorem signed_zero {c : List (Vx E J) → Set (J → Af E) → A} (z : Fintype.card J = 0) (h : HasSymbol P μ fun s => c (s.map (·, 0))) :
    Signed P π 0 c := by
  have := Fintype.card_eq_zero_iff.1 z
  obtain ⟨u, h⟩ := h
  have e := h.pi (fun _ => ∅) fun _ => .empty
  have cu {n} (o : Fin n ≃ J) (z : n = 0) (U) : cube o (fun s => c (s.map (·, 0))) U = c [((1, ⊥), 0)] U := by
    subst z; simp [cube, kuhn_zero]
  rw [cu _ z, Fintype.prod_empty] at e
  refine ⟨up J ∅, isTest_up (O := ∅) .empty, 0, u, ?_⟩
  have : c [((1, ⊥), 0)] (up J ∅) = (u : ℤ) := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simpa [up, neg_eq_iff_eq_neg] using e
  rw [tor, kuhn_zero]
  exact (congrArg π this).trans (map_intCast ..)

def vx (F : Submodule E (Unit → E)) (v : Eˣ × E) : Vx E Unit := ((gl Unit v.1, F), (fun _ => v.2, 0))

variable {c : List (Vx E Unit) → Set (Unit → Af E) → A} (z : (aff Unit P χ).IsCocycle 1 c)

theorem act_vertex₂ (F) (x : E) : Prod.map (actVx (gl Unit a)) (actRat (gl Unit a)) (vx F (1, a * x)) = vx F (a, x) := by
  refine Prod.ext (Prod.ext (by simp [vx, actVx]) (Submodule.ext fun f => (mem_map_gl _ f F).trans ?_)) (Prod.ext (funext fun i => ?_) (mulVec_zero (gl Unit a).val))
  · rw [← map_inv, gl_val, diagonal_const_mulVec]; exact F.smul_mem_iff (Units.ne_zero _)
  · change (_ ᵥ* (gl Unit a⁻¹).val) i = x
    rw [gl_val, vecMul_diagonal]; simp [vx, mul_comm a.1]

section
include z

theorem closed_up (t : IsTest .univ V) (u v w) (h : (aff Unit P χ).allowed [u, v, w]) :
    π (c [u, v] (up _ V)) + π (c [v, w] (up _ V)) = π (c [u, w] (up _ V)) := by
  have := congrArg π (z.closed _ _ h (isTest_up t))
  simp only [cob, map_sub, map_zero] at this
  linear_combination this

theorem dist_up (s) (h : (aff Unit P χ).allowed s) : IsDist .univ fun V => π (c s (up _ V)) := by
  have (V : Set (Af E)) : up Unit V = (Homeomorph.funUnique Unit (Af E)).symm '' V := by
    rw [Homeomorph.image_symm]; ext y; exact ⟨fun h => h _ trivial, fun h _ _ => h⟩
  simp only [this]
  exact ((z.dist s h).image _ (Set.mapsTo_univ _ _)).map π.toAddMonoidHom

variable (ha : a.1 = 1 + p) (one : π (χ a) = 1)
include ha one

theorem mul_up (t : IsTest .univ V) (F G) (x : E) (h : (aff Unit P χ).allowed [vx F (1, 0), vx G (1, (1 + p) * x)]) :
    π (c [vx F (a, 0), vx G (a, x)] (up _ ((sp P (1 + p)⁻¹ (1 + p) * ·) '' V))) = π (c [vx F (1, 0), vx G (1, (1 + p) * x)] (up _ V)) := by
  rw [← z.sym _ (.inl ⟨gl _ a, rfl⟩) _ _ h (isTest_up t), ← ha]
  have d : (gl Unit a).det = a := by ext; simp [gl_val]
  have v := act_vertex₂ (a := a) F 0
  rw [mul_zero] at v
  simp only [List.map_cons, List.map_nil, act_vertex₂, v, act_up, d, map_mul, one, one_mul]

theorem line (W : Wild p P) : Line p P a fun u v V => π (c [vx ⊥ u, vx ⊥ v] (up _ V)) := by
  have ok (s : List (Eˣ × E)) : (aff Unit P χ).allowed (s.map (vx ⊥)) :=
    List.forall_mem_map.2 fun a _ => List.forall_mem_map.2 fun b _ => by simp [along, vx]
  refine ⟨W, fun u v => dist_up z _ (ok [u, v]), fun t u v w => closed_up z t _ _ _ (ok [u, v, w]), fun t h u v => ?_, fun {V} t s g x => ?_,
    fun t x => mul_up z ha one t _ _ x (ok [_, _])⟩
  · refine (congrArg π (z.supp _ _ (ok [u, v]) (isTest_up t) (Set.disjoint_left.2 fun y hy m => h _ (hy () trivial) ?_))).trans (map_zero π)
    have := (m _ List.mem_cons_self).2 (Pi.single () 1) (by simp [vx])
    rw [pair_single] at this
    simpa [mul_sub, pt_l, vx] using this
  · refine congrArg π (.trans ?_ (z.sym _ (.inr ⟨(fun _ => s, 0), rfl⟩) _ _ (ok [(1, 0), (g, x)]) (isTest_up t)))
    refine (congrArg₂ c ?_ (Set.piMap_image_univ_pi (fun _ : Unit => (sp P s 0 + ·)) fun _ => V).symm).trans (one_mul _).symm
    simp [vx, funext_iff]

theorem signed_one [CharP k p] (W : Wild p P) (odd : p ≠ 2) (h : HasSymbol P μ fun s => c (s.map (·, 0))) {r : ℤˣ}
    (res : π (μ (shell p P)) = (r : ℤ)) : Signed P π 1 c := by
  obtain ⟨u, h⟩ := h
  have e := congrArg π (h.pi (fun _ => shell p P) fun _ => W.isTest)
  have cu (o : Fin 1 ≃ Unit) (U) : cube o (fun s => c (s.map (·, 0))) U = c [vx ⊥ (1, 0), vx ⊤ (1, 0)] U := by
    have : Submodule.span E {(Pi.single (o 0) 1 : Unit → E)} = ⊤ :=
      (Submodule.span_singleton_eq_top_iff _ _).2 fun v => ⟨v (), funext fun _ => mul_one (v ())⟩
    simp only [cube, kuhn_one, vx, map_one, Finset.coe_empty, Set.image_empty, Submodule.span_empty, Finset.coe_singleton,
      Set.image_singleton, this]
    rfl
  replace e : (u : ℤ) * π (c [vx ⊥ (1, 0), vx ⊤ (1, 0)] (up _ (shell p P))) = (r : ℤ) := by
    rw [Fintype.prod_unique, res, map_mul, map_intCast] at e
    exact (congrArg (_ * π ·) (cu _ _)).symm.trans e
  have un : IsUnit (sp P p (1 + p)) := isUnit_piecewiseAdele W.p_ne succ_ne
  have t := isTest_ball un (sp P 1 0)
  have ok (s : List (Submodule E (Unit → E) × Eˣ)) : (aff Unit P χ).allowed (s.map fun v => vx v.1 (v.2, 0)) :=
    List.forall_mem_map.2 fun a _ => List.forall_mem_map.2 fun b _ => by simp [along, vx]
  have split := ball_split (y := sp P 1 0) (dist_up (π := π) z [vx ⊥ (1, 0), vx ⊤ (1, 0)] (ok [(⊥, 1), (⊤, 1)]))
    (isUnit_piecewiseAdele W.p_ne one_ne_zero) un succ_mem_lat (Set.subset_univ _)
  have c₁ := closed_up (π := π) z t (vx ⊥ (1, 0)) (vx ⊤ (1, 0)) (vx ⊤ (a, 0)) (ok [(⊥, 1), (⊤, 1), (⊤, a)])
  have c₂ := closed_up (π := π) z t (vx ⊥ (1, 0)) (vx ⊥ (a, 0)) (vx ⊤ (a, 0)) (ok [(⊥, 1), (⊥, a), (⊤, a)])
  have mul := mul_up z ha one (isTest_disc (P := P) W.p_ne ((1 + p) * 1)) ⊥ ⊤ 0 (by rw [mul_zero]; exact ok [(⊥, 1), (⊤, 1)])
  rw [W.mul_disc, mul_zero, disc_eq (z' := 1) (by simp), disc] at mul
  rw [z.supp [vx ⊤ (1, 0), vx ⊤ (a, 0)] _ (ok [(⊤, 1), (⊤, a)]) (isTest_up t) (Set.disjoint_left.2 fun y hy m => W.idem_ne (hy () trivial) (by
    have := (m _ List.mem_cons_self).1 (Pi.single () 1) (by simp [vx])
    rw [pair_single] at this
    simpa [mul_sub, pt_x, vx] using this)), map_zero] at c₁
  have key : π (c [vx ⊥ (1, 0), vx ⊥ (1, p)] (up _ (disc P p 0))) = π (c [vx ⊥ (1, 0), vx ⊤ (1, 0)] (up _ (shell p P))) := by
    rw [shell]; linear_combination (line z ha one W).dilation odd + c₁ - c₂ + mul + split
  refine ⟨up _ (disc P p 0), isTest_up (isTest_disc W.p_ne 0), fun _ => ⟨(fun _ => p, 0), rfl, ?_⟩, u * r, ?_⟩
  · refine (Set.piMap_image_univ_pi (fun _ : Unit => (sp P p 0 + ·)) fun _ => disc P p 0).trans (congrArg (up Unit) ?_)
    rw [disc, add_ball, piecewiseAdele_add, add_zero, add_zero]; exact disc_eq (by simp)
  · rw [tor, kuhn_one, Finset.sum_empty, Finset.sum_singleton, Units.val_mul, Int.cast_mul, ← e, ← key, ← mul_assoc, ← Int.cast_mul,
      Int.units_coe_mul_self, Int.cast_one, one_mul]
    simp only [vx, map_one]; rfl
end

open IsLocalRing
variable [hp : Fact p.Prime]

theorem residue_eq_zero {x : Witt p} : residue _ x = 0 ↔ (p : Witt p) ∣ x := by
  rw [residue_eq_zero_iff, ArtinSoluble.Z.K.Witt.irreducible.maximalIdeal_eq, Ideal.mem_span_singleton]

theorem charP_residue : CharP (ResidueField (Witt p)) p :=
  (CharP.charP_iff_prime_eq_zero hp.1).2 ((map_natCast (residue _) p).symm.trans (residue_eq_zero.2 dvd_rfl))

theorem residue_shell {μ : Set (Af E) → Witt p} (h : HasResidue P μ p) : ∃ u : ℤˣ, residue _ (μ (shell p P)) = (u : ℤ) := by
  simpa only [HasResidue, shell_eq, ← residue_eq_zero, map_sub, map_intCast, sub_eq_zero] using h

variable {X : CMTypeData E p} {ε : Eˣ →* Witt p}

theorem type_nonempty (q : IsQuad X ε) : X.Φ.Nonempty := Finset.card_pos.1 (by simp [X.card_Φ, q.rank])

theorem wild (q : IsQuad X ε) : Wild p X.conn :=
  let ⟨σ, h⟩ := type_nonempty q
  let ⟨w, i, _⟩ := ArtinSoluble.Z.K.existsUnique_induces X.ι σ
  ⟨hp.1, ⟨w, σ, h, i⟩, fun w ⟨σ, _, i⟩ => val_nat_lt.2 ((ArtinSoluble.Z.K.exists_induces X.ι w).1 ⟨σ, i⟩)⟩

theorem eps_succ (q : IsQuad X ε) (ha : a.1 = 1 + p) : residue _ (ε a) = 1 := by
  obtain ⟨σ, h⟩ := type_nonempty q
  obtain ⟨n, e⟩ := q.eps σ h a
  have r : residue (Witt p) (1 + p) = 1 := by rw [map_add, map_one, residue_eq_zero.2 dvd_rfl, add_zero]
  have norm {x : Witt p} (h : IsUnit x) : ‖x.1‖ = 1 :=
    (ArtinSoluble.Z.K.Witt.norm_le x).antisymm (by simpa using ArtinSoluble.Z.K.Witt.dvd_iff.1 (h.dvd (a := 1)))
  rw [show X.ι (σ a) = (1 + p : Witt p).1 by simp [ha]] at e
  have := congrArg (‖·‖) e
  rw [norm_mul, norm ((Group.isUnit a).map ε), norm ((residue_ne_zero_iff_isUnit _).1 (r ▸ one_ne_zero)), one_mul, norm_zpow, eq_comm,
    zpow_eq_one_iff_right₀ (norm_nonneg _) (ArtinSoluble.Z.K.Ad.norm_nat.2 dvd_rfl).ne] at this
  rw [this, zpow_zero, mul_one] at e
  rwa [Subtype.ext e]

end ArtinAllFields.Kron.MonicAffineCocycles
