import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.NilpotentPoints
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.Reciprocity
noncomputable section
namespace ArtinAllFields.Gal.Pres
open ArtinSoluble
variable {p n m m' : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Frame F} {S : F.Lev} {R R' ι : Type} [CommRing R] [CommRing R']
  {P : GPt F n R} {𝔪 : Ideal R} {u v : F.Prime} {Rs : Finset (Root F n)}

def IsDefinedByEquationsCost (m : ℕ) (Φ : Ideal R → Prop) : Prop := ∃ s : Finset R, s.card ≤ m ∧ ∀ I, Φ I ↔ ∀ a ∈ s, a ∈ I
theorem IsDefinedByEquationsCost.mem {a : R} : IsDefinedByEquationsCost 1 fun I : Ideal R => a ∈ I := ⟨{a}, by simp⟩
theorem IsDefinedByEquationsCost.and {Φ Ψ : Ideal R → Prop} : IsDefinedByEquationsCost m Φ → IsDefinedByEquationsCost m' Ψ → IsDefinedByEquationsCost (m + m') fun I => Φ I ∧ Ψ I := by
  classical
  rintro ⟨s, a, h⟩ ⟨t, b, k⟩
  exact ⟨s ∪ t, (s.card_union_le t).trans (by omega), fun I => by simp only [h, k, Finset.forall_mem_union]⟩
theorem IsDefinedByEquationsCost.sum {s : Finset ι} {m : ι → ℕ} {Φ : ι → Ideal R → Prop} (h : ∀ i, IsDefinedByEquationsCost (m i) (Φ i)) :
    IsDefinedByEquationsCost (∑ i ∈ s, m i) fun I => ∀ i ∈ s, Φ i I := by
  classical
  choose t a h using h
  exact ⟨s.biUnion t, Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => a i), fun I => by simp only [h]; grind⟩
theorem IsDefinedByEquationsCost.all {k} {Φ : Fin k → Ideal R → Prop} (h : ∀ i, IsDefinedByEquationsCost m (Φ i)) : IsDefinedByEquationsCost (k * m) fun I => ∀ i, Φ i I := by
  simpa using IsDefinedByEquationsCost.sum (s := .univ) h

open Classical in
def gs (v : F.Prime) : F.G := if h : Nonempty (LocBasis v) then h.some.s else 1
open Classical in
def gg (v : F.Prime) (i : Fin (v.place.locDeg F.G + 1)) : F.G := if h : Nonempty (LocBasis v) then h.some.g i else 1
theorem exists_locBasis_eq_generators (hF : F.F1) (w : Wild v) : ∃ B : LocBasis v, gs v = B.s ∧ ∀ i, gg v i = B.g i :=
  have h := nonempty_locBasis hF w; ⟨h.some, dif_pos h, fun _ => dif_pos h⟩
theorem gs_mem_tors_of_wild (hF : F.F1) (w : Wild v) : gs v ∈ Tors v := let ⟨B, e, _⟩ := exists_locBasis_eq_generators hF w; e ▸ B.s_mem
theorem generator_mem_decomposition (i) : gg v i ∈ Dec v := by unfold gg; split_ifs <;> simp

variable (b S u Rs P) in
def PointEquationsMod (I : Ideal R) : Prop :=
  (∀ v ∈ wilds F, ∀ q ∈ pos n (up v), (P.loc v (gs v)).y q.1 q.2 ∈ I ∧ ∀ i, (P.loc v (gg v i)).y q.1 q.2 ∈ I) ∧
  (∀ v ∈ wilds F, ∀ j, (P.loc v (gs v)).e j ∈ I) ∧ (∀ v ∈ (wilds F).erase u, ∀ i, P.δ v i (gs v) - 1 ∈ I) ∧
  (∀ w ∈ tames S, ∀ i k, (P.x (tau w)).y i k - (1 + orderPolyShift P.t (P.η w) (P.x (frob w ^ b.deg w)).y) i k ∈ I) ∧
  ∀ α ∈ Rs, (P.loc α.v (gs α.v)).y α.i α.k ∈ I ∧ ∀ i, P.δ α.v α.i (gg α.v i) - P.δ α.v α.k (gg α.v i) ∈ I

variable (b S Rs P) in
theorem cost_equation_count_eq_sum (w : Wild u) : ∃ m, IsDefinedByEquationsCost m (PointEquationsMod b S P u Rs) ∧ m + (n + 1) = (F.d + (wilds F).card) * (du n * 2) +
    (wilds F).card * (2 * n + 1) + tamePrimeCount S.primes * (n + 1) ^ 2 + Rs.card + ∑ α ∈ Rs, (α.v.place.locDeg F.G + 1) := by
  unfold PointEquationsMod
  refine ⟨_, .and (.sum fun v => .sum fun q => .and .mem (.all fun _ => .mem)) <| .and (.sum fun v => .all fun _ => .mem) <|
    .and (.sum fun v => .all fun _ => .mem) <| .and (.sum fun w => .all fun _ => .all fun _ => .mem) <|
    .sum fun α => .and .mem (.all fun _ => .mem), ?_⟩
  simp only [Finset.sum_const, card_pos, smul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_add_distrib, sum_wilds, card_tames]
  rw [← Finset.card_erase_add_one (mem_wilds.2 w)]; ring

theorem pointEquationsMod_map_iff (f : R →+* R') : PointEquationsMod b S (P.map f) u Rs ⊥ ↔ PointEquationsMod b S P u Rs (RingHom.ker f) := by
  simp only [PointEquationsMod, Ideal.mem_bot, RingHom.mem_ker, GPt.loc_map, GPt.δ_map, El.map_y, El.map_e, Matrix.map_apply, Function.comp_apply, map_sub,
    map_one]
  simp only [GPt.map, El.map_y, ← map_orderPolyShift, Matrix.map_apply, Matrix.add_apply, map_add, Matrix.one_apply, apply_ite f, map_one, map_zero]

theorem pointEquationsMod_of_isPt (ok : Ok n b S) (H : IsPt b S ℤ P) (r : ∀ α ∈ Rs, OnRoot P α) : PointEquationsMod b S P u Rs ⊥ := by
  have t {v : F.Prime} (w : Wild v) := gs_mem_tors_of_wild ok.base.f1 w
  simp only [PointEquationsMod, Ideal.mem_bot, sub_eq_zero, Finset.mem_erase, mem_wilds, mem_pos, mem_tames ok.deep]
  exact ⟨fun v w q o => ⟨H.tri v w _ (t w).1 _ _ o, fun i => H.tri v w _ (generator_mem_decomposition i) _ _ o⟩, fun v w => congrFun (H.tors v w _ (t w)).2,
    fun v w => (H.tors v w.2 _ (t w.2)).1, fun w d i k => by rw [H.chart w d.1],
    fun α h => ⟨(r α h).2 _ (t α.wild), fun i => (r α h).1 _ (generator_mem_decomposition i)⟩⟩

theorem exists_char (t : Fin n → R) (m : ℕ) : ∃ θ : TriangularMonoid t →* R, ∀ s (g : El n R), g.y ∈ tri n R s → g.e = 0 →
    θ (TriangularMonoid.of t g) = ∏ i : Fin (n + 1) with m ≤ i.1, g.y i i := by
  obtain _ | j := m
  · refine ⟨⟨⟨fun g : El n R => (toMat t g.y).det, show (toMat t 1).det = 1 by simp⟩, fun g h : El n R =>
      (congrArg _ (toMat_orderMul t g.y h.y)).trans (Matrix.det_mul ..)⟩, fun s g h _ => ?_⟩
    show (toMat t g.y).det = _
    cases s
    · rw [Matrix.det_of_lowerTriangular _ fun i k o => by rw [toMat_apply, h i k o, mul_zero]]; simp [toMat_apply]
    · rw [Matrix.det_of_upperTriangular fun i k o => by rw [toMat_apply, h i k o, mul_zero]]; simp [toMat_apply]
  by_cases l : j < n
  · refine ⟨⟨⟨fun g : El n R => g.a t ⟨j, l⟩, a_one ..⟩, fun g h => a_groupMul t g h _⟩, fun s g h e => ?_⟩
    show g.a t ⟨j, l⟩ = _
    simp [El.a, e, minor_tri t h]
  · exact ⟨1, fun s g _ _ => (Finset.prod_eq_one fun i h => by simp at h; omega).symm⟩

theorem PointEquationsMod.isNilPt (e : PointEquationsMod b S P u Rs ⊥) (ok : Ok n b S) (N : Nil p 𝔪) (near : Near b 𝔪 P) (sh : Shape S P) (H : IsHom P.t 𝔪 P.x)
    (unr : ∀ g ∈ inertiaOff F.G S.set, P.x g = 1) : IsNilPt b S P ∧ ∀ α ∈ Rs, OnRoot P α := by
  simp only [PointEquationsMod, Ideal.mem_bot, sub_eq_zero, Finset.mem_erase, mem_wilds, mem_pos, mem_tames ok.deep, Prod.forall] at e
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  have hF := ok.base.f1
  have L (v) : IsHom P.t 𝔪 fun g : Dec v => P.loc v g := (H.isHom_unipotentConj (sh.uni v)).sub _
  have borel₂ (v) (w : Wild v) (a c) (h : P.δ v a (gs v) = P.δ v c (gs v)) (h' : ∀ i, P.δ v a (gg v i) = P.δ v c (gg v i)) (g) (hg : g ∈ Dec v) :
      (P.loc v g).y ∈ tri n R (up v) ∧ P.δ v a g = P.δ v c g := by
    obtain ⟨B, hB⟩ := exists_locBasis_eq_generators hF w
    have := e1 v w
    simp only [hB] at this h h'
    exact (wildBasis B).tri_mem N (L v) a c ⟨fun i k o => (this i k o).1, h⟩ (fun j => ⟨fun i k o => (this i k o).2 j, h' j⟩) ⟨g, hg⟩
  have tr (v w g hg) := (borel₂ v w 0 0 rfl (fun _ => rfl) g hg).1
  have kill (v) (w : Wild v) {a c} (A : Adm (up v) a c) (d : ∀ g ∈ Dec v, P.δ v a g = P.δ v c g) (h : ∀ i, P.δ v i (gs v) = 1)
      (h' : (P.loc v (gs v)).y a c = (1 : Mat n R) a c) (g) (hg : g ∈ Tors v) : proj a c (P.loc v g) = 1 := by
    obtain ⟨B, hB, -⟩ := exists_locBasis_eq_generators hF w
    have : proj a c (P.loc v B.s) = 1 := hB ▸ proj_eq_one.2 ⟨h, h', funext (e2 v w)⟩
    exact (wildBasis B).proj_kills N (L v) A (fun g => tr v w g g.2) (fun g => d g g.2) this (g := ⟨g, hg.1⟩) ((B.tors ⟨g, hg.1⟩).1 hg)
  have tors (v) (w : Wild v) (h : ∀ i, P.δ v i (gs v) = 1) (g) (hg : g ∈ Tors v) : (∀ i, P.δ v i g = 1) ∧ (P.loc v g).e = 0 :=
    (proj_eq_one.1 (kill v w (a := 0) (.inl rfl) (fun _ _ => rfl) h ((h 0).trans (by simp)) g hg)).imp_right (·.2)
  have δ1 (v) (w : Wild v) (i) : P.δ v i (gs v) = 1 := by
    obtain ne | rfl := ne_or_eq v u
    · exact e3 v ⟨ne, w⟩ i
    have key (m : ℕ) : ∏ i : Fin (n + 1) with m ≤ i.1, P.δ v i (gs v) = 1 := by
      obtain ⟨θ, hθ⟩ := exists_char P.t m
      obtain ⟨a, ha⟩ := N.exists_pow_eq_one_of_residually_trivial P.t
      have c (v g) : θ (TriangularMonoid.of P.t (P.loc v g)) = θ.comp H.hom g := by
        rw [GPt.loc, unipotentConj, TriangularMonoid.of_groupMul, TriangularMonoid.of_groupMul, map_mul, map_mul, mul_right_comm, ← map_mul, ← TriangularMonoid.of_groupMul, ((sh.uni v).uinv P.t).2.1,
          TriangularMonoid.of_one, map_one, one_mul]; rfl
      refine (hθ _ _ (tr v w _ (gs_mem_tors_of_wild hF w).1) (funext (e2 v w))).symm.trans ((c ..).trans ?_)
      refine recip hF ok.l1 ok.deep (θ.comp H.hom) (H.lc.comp fun g => θ (TriangularMonoid.of P.t g)) (a := a)
        (fun g => (map_pow θ _ _).symm.trans ((congrArg θ (ha _ (H.res g))).trans θ.map_one))
        (fun g h => (congrArg θ (unr g h)).trans θ.map_one) w (fun v' w' ne g hg => ?_) _ (gs_mem_tors_of_wild hF w)
      have := tors v' w' (e3 v' ⟨ne, w'⟩) g hg
      rw [← c v', hθ _ _ (tr v' w' g hg.1) this.2]
      exact Finset.prod_eq_one fun i _ => this.1 i
    have := key i
    rwa [show ({k | i.1 ≤ k.1} : Finset (Fin (n + 1))) = insert i ({k | i.1 + 1 ≤ k.1} : Finset _) by grind,
      Finset.prod_insert (by simp), key, mul_one] at this
  have nil {a} (h : a ∈ 𝔪) : IsNilpotent a := N.pow.imp fun k e => e.le (Ideal.pow_mem_pow h k)
  refine ⟨{ sh with
    one := H.one, mul := H.mul, unr, tri := tr, tors := fun v w => tors v w (δ1 v w), nil_p := nil N.p_mem, nil := fun c => nil (near c)
    cont_y := fun i k => .of_isLocallyConstant (H.lc.comp (·.y i k)), cont_e := fun j => .of_isLocallyConstant (H.lc.comp (·.e j))
    chart := fun w d => ?_ }, fun α h => ?_⟩
  · by_cases h : w.place ∈ S
    · exact Matrix.ext (e4 w ⟨d, h⟩)
    · simp [unr _ ⟨_, h, (isTau_tau d.not_wild).1.1.1⟩, sh.η_zero w fun a => h a.2, orderPolyShift]
  have d (g hg) := (borel₂ _ α.wild _ _ (by simp only [δ1 _ α.wild]) (e5 α h).2 g hg).2
  have z : (1 : Mat n R) α.i α.k = 0 := Matrix.one_apply_ne (out_ne (root_out α))
  exact ⟨d, fun g hg => (proj_eq_one.1 (kill _ α.wild (root_adm α) d (δ1 _ α.wild) ((e5 α h).1.trans z.symm) g hg)).2.1.trans z⟩

end ArtinAllFields.Gal.Pres
