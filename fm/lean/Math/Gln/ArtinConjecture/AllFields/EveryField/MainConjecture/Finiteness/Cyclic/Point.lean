import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Cyclic.Power
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Cyclic.Basis
import Gln.ArtinConjecture.AllFields.GaloisPoints.FlagPaths.PointLift
noncomputable section
namespace ArtinAllFields.EF.MC.TupleFiniteness.CyclicFiniteness
open ArtinSoluble Gal ArtinSoluble.CA IsLocalRing FlagPathCongruence
variable {p n r : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {A : Set (Place p)} {B : Type} [CommRing B] [IsCNL B] {b : Fin r → F.G} {π : Fin r → F.G → ℤ_[p]}

theorem uconj_central {u} {k : Mat n B} (h : IsUni u k) (t) {g : El n B} (e : g.y = 1) : unipotentConj t k g = g := by
  rw [unipotentConj, groupMul_assoc, groupLaw_comm_of_mem_adjoin (g := g) (h := ⟨k, 0⟩) t k (by rw [e]; exact Subalgebra.one_mem _) (Algebra.self_mem_adjoin_singleton _ _), ← groupMul_assoc, (h.uinv t).2.1, one_groupMul]

variable (S A) in
structure Pre (t : Fin n → B) (y : F.G → Mat n B) (k : F.Prime → Mat n B) (η : F.Prime → Fin (n + 1) → B) : Prop where
  p_mem : (p : B) ∈ maximalIdeal B
  t_mem : ∀ j, t j ∈ maximalIdeal B
  mem : ∀ g, MatCongruent (maximalIdeal B) (y g) 1
  mul : ∀ g h, y (g * h) = triangularAlgebraMul t (y g) (y h)
  cont : ∀ i l, IsCont B fun g => y g i l
  unr : ∀ g ∈ inertiaOff F.G S.set, y g = 1
  wild : ∀ v, Wild v → ∀ g ∈ Dec v, y g = 1
  uni : ∀ v, IsUni (!up v) (k v)
  tame : ∀ v, ¬ Wild v → k v = ((Frame.std F A).o n B).k v
  k_mem : ∀ v, MatCongruent (maximalIdeal B) (k v) (((Frame.std F A).o n B).k v)
  η_mem : ∀ w i, η w i ∈ maximalIdeal B
  chart : ∀ w, Deep w → y (tau w) = 1 + orderPolyShift t (η w) (y (frob w))
  η_zero : ∀ w, ¬ (Deep w ∧ w.place ∈ S) → η w = 0

variable {t : Fin n → B} {y : F.G → Mat n B} {k : F.Prime → Mat n B} {η : F.Prime → Fin (n + 1) → B}
theorem Pre.one (h : Pre S A t y k η) : y 1 = 1 := (h.mem 1).eq_one (t := t) (by rw [← h.mul, mul_one])

theorem Pre.pt (h : Pre S A t y k η) (e : F.G → Fin n → B) (one : e 1 = 0) (mul : ∀ g h j, e (g * h) j = (groupLaw₂ t ⟨y g, e g⟩ ⟨y h, e h⟩).e j) (cont : ∀ j, IsCont B (e · j))
    (unr : ∀ g ∈ inertiaOff F.G S.set, e g = 0) (tors : ∀ v, Wild v → ∀ g ∈ Tors v, e g = 0) (mem : ∀ g j, e g j ∈ maximalIdeal B) :
    IsLocPt (.std F A) S ⟨t, fun g => ⟨y g, e g⟩, k, η⟩ := by
  have l {v g} (w : Wild v) (m : g ∈ Dec v) : GPt.loc ⟨t, fun g => ⟨y g, e g⟩, k, η⟩ v g = ⟨1, e g⟩ := by
    simp only [GPt.loc, h.wild v w g m]; exact uconj_central (h.uni v) t rfl
  refine ⟨⟨⟨El.ext h.one one, fun g k => El.ext (h.mul g k) (funext (mul g k)), h.cont, cont, fun g m => El.ext (h.unr g m) (unr g m), h.uni,
    fun v w => (h.tame v w).trans (Matrix.ext (by simp [Frame.o, w, Matrix.one_apply])), fun v w g m => by rw [l w m]; exact uni_one.1,
    fun v w g m => by simpa [GPt.δ, l w m.1] using tors v w g m⟩, by simpa using h.chart, h.η_zero⟩, h.p_mem, fun c => ?_⟩
  have z {b : B} (h : b ∈ maximalIdeal B) : b - 0 ∈ nonunits B := by rwa [sub_zero]
  cases c
  exacts [z (h.t_mem _), cg_iff.1 (h.mem _) _ _, z (mem _ _), cg_iff.1 (h.k_mem _) _ _, z (h.η_mem _ _)]

theorem Pre.lift (h : Pre S A t y k η) (reg : ∀ j, t j ∈ nonZeroDivisors B) (hF : F.F1) (l1 : S.L1) (deep : S.IsDeep) (hb : IsBasis S b π) (u : Fin r → Fin n → B)
    (mu : ∀ m j, u m j ∈ maximalIdeal B) : ∃ e : F.G → Fin n → B, IsLocPt (.std F A) S ⟨t, fun g => ⟨y g, e g⟩, k, η⟩ ∧ ∀ m j, e (b m) j = u m j := by
  obtain ⟨φ⟩ := padicHom_nonempty h.p_mem
  let _ := φ.toAlgebra
  have cm (j) : IsCont B fun g => minor t j (y g) := IsCont.det fun _ _ => (IsCont.const _).mul (h.cont _ _)
  have (j : Fin n) : ∃ a : F.G →* B, IsCont B a ∧ (∀ g ∈ inertiaOff F.G S.set, a g = 1) ∧ (∀ v, Wild v → ∀ g ∈ Tors v, a g = 1) ∧ (∀ m, a (b m) = minor t j (y (b m)) - t j * u m j) ∧
      ∀ g, ∃ e ∈ maximalIdeal B, t j * e = minor t j (y g) - a g := by
    have := (Ideal.Quotient.nontrivial_iff (I := .span {t j} * maximalIdeal B)).2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top (Ideal.mul_le_inf.trans inf_le_right))
    have r (g) : (y g).map (residue B) = 1 := Eq.trans (h.mem g) (residue B).mapMatrix.map_one
    simp only [← Ideal.mem_span_singleton_mul, ← Ideal.Quotient.eq]
    have z {x} (m : x ∈ maximalIdeal B) : Ideal.Quotient.mk (.span {t j} * maximalIdeal B) (t j * x) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_mul.2 ⟨_, m, rfl⟩)
    obtain ⟨a, a1, a2, a3, a4⟩ := char_lift h.p_mem hF l1 deep (Ideal.Quotient.mk (.span {t j} * maximalIdeal B)) Ideal.Quotient.mk_surjective (fun g => minor t j (y g)) (by simp [h.one])
      (fun g k => by rw [h.mul, minor_algebraMul_eq_mul_add_defect, map_add, z (by rw [← residue_eq_zero_iff, map_defect, r, (defect_one ..).1]), add_zero])
      (fun g => by rw [← residue_eq_zero_iff, map_sub, map_minor, r]; simp) (cm j) (fun g m => by simp [h.unr g m]) fun v w g m => by simp [h.wild v w g m.1]
    have o (m) : Ideal.Quotient.mk (.span {t j} * maximalIdeal B) (a (b m)⁻¹ * (minor t j (y (b m)) - t j * u m j)) = 1 := by
      rw [map_mul, map_sub, z (mu m j), sub_zero, a4, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
    choose c c1 c2 c3 using fun m => exists_padic_power_addChar h.p_mem (Ideal.mul_le_inf (Ideal.Quotient.eq.1 ((o m).trans (map_one (Ideal.Quotient.mk _)).symm))).2
    have π1 (m) : π m 1 = 0 := (hb.mem m).2 1 (one_mem _)
    obtain ⟨a', e⟩ : ∃ a' : F.G →* B, ∀ g, a' g = a g * ∏ m, c m (π m g) := ⟨⟨⟨fun g => a g * ∏ m, c m (π m g), by simp [π1]⟩,
      fun g k => by simp only [map_mul, (hb.mem _).1, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]; ring⟩, fun _ => rfl⟩
    refine ⟨a', (a1.mul (IsCont.prod .univ fun m _ => (c2 m).comp (S.mem_homs_padic.1 (hb.mem m)).2.1)).congr fun g => (e g).symm, fun g m => by simp [e, a2 g m, homs_unr (hb.mem _) m],
      fun v w g m => by simp [e, a3 v w g m, homs_tors (hb.mem _) w m], fun m => ?_, fun g => ?_⟩
    · rw [e, Fintype.prod_eq_single m fun _ ne => by simp [hb.dual, ne], hb.dual, if_pos rfl, c1, ← mul_assoc, ← map_mul]; simp
    · rw [e, map_mul, map_prod, Finset.prod_eq_one fun m _ => one_of_dvd _ (c3 m 1 _ (one_dvd _)) (c1 m ▸ o m), mul_one, a4]
  choose a a1 a2 a3 a4 e e1 e2 using this
  have inj (j) {x y} := (mul_cancel_left_mem_nonZeroDivisors (x := x) (y := y) (reg j)).1
  refine ⟨fun g j => e j g, h.pt _ (funext fun j => inj j (by simp [e2, h.one])) (fun g k j => inj j ?_)
    (fun j => .of_injective (LinearMap.mulLeft B (t j)) (fun _ _ => inj j) (((cm j).sub (a1 j)).congr fun g => (e2 j g).symm))
    (fun g m => funext fun j => inj j (by simp [e2, h.unr g m, a2 j g m])) (fun v w g m => funext fun j => inj j (by simp [e2, h.wild v w g m.1, a3 j v w g m])) fun _ _ => e1 _ _,
    fun m j => inj j (by simp [e2, a4])⟩
  have := a_groupMul t ⟨y g, (e · g)⟩ ⟨y k, (e · k)⟩ j
  simp only [El.a, e2, groupMul_y_eq_algebraMul, h.mul, map_mul] at this ⊢
  linear_combination this

theorem pt_ext (hb : IsBasis S b π) {P Q : GPt F n B} (hP : IsLocPt (.std F A) S P) (hQ : IsLocPt (.std F A) S Q) (et : P.t = Q.t) (ek : P.k = Q.k) (eη : P.η = Q.η)
    (ey : ∀ g, (P.x g).y = (Q.x g).y) (ee : ∀ m j, (P.x (b m)).e j = (Q.x (b m)).e j) (Z) (cy : ∀ g, Ot.of Q.t (Q.x g).y ∈ Algebra.adjoin B {Ot.of Q.t Z})
    (wild : ∀ v, Wild v → ∀ g ∈ Dec v, (Q.x g).y = 1) : P = Q := by
  suffices ∀ (m : ℕ) g, (P.x g).map (Ideal.Quotient.mk (maximalIdeal B ^ m)) = (Q.x g).map (Ideal.Quotient.mk _) from GPt.ext et (funext fun g => El.ext (ey g) (funext fun j =>
    sub_eq_zero.1 (eq_zero_of_mem_pow (maximalIdeal B) fun m => Ideal.Quotient.eq.1 (congrArg (·.e j) (this m g))))) ek eη
  intro m
  obtain ⟨a, ex⟩ := exists_exp (p := p) hQ.p_mem Q.t m
  have key {P : GPt F n B} (h : IsLocPt (.std F A) S P) (et : P.t = Q.t) (ey : ∀ g, (P.x g).y = (Q.x g).y) : ∃ f : F.G →* TriangularMonoid (Ideal.Quotient.mk (maximalIdeal B ^ m) ∘ Q.t),
      (∀ g, f g = TriangularMonoid.of _ ((P.x g).map (Ideal.Quotient.mk _))) ∧ clKer F.G S.set ≤ f.ker ∧ (∀ g, f (g ^ p ^ a) = 1) ∧ ∀ v, Wild v → ∀ g ∈ Tors v, f g = 1 := by
    let x : F.G →* TriangularMonoid Q.t := ⟨⟨fun g => TriangularMonoid.of _ (P.x g), by rw [h.one, TriangularMonoid.of_one]⟩, fun g k => by simp only [← TriangularMonoid.of_groupMul, h.mul, et]⟩
    let f := (groupMap Q.t (Ideal.Quotient.mk (maximalIdeal B ^ m))).comp x
    have one {g} (e : x g = 1) : f g = 1 := by simp [f, e]
    have pw (g) : f (g ^ p ^ a) = 1 := (map_pow ..).trans (ex (P.x g) (cg_iff.2 fun i k => h.mem (.y g i k)) fun j => sub_zero ((P.x g).e j) ▸ h.mem (.e g j))
    refine ⟨f, fun _ => rfl, sInf_le ⟨f.ker.isOpen_of_mem_nhds (g := 1) ?_, Subgroup.commutator_le.2 fun g _ k _ => one ?_, ⟨a, pw⟩, fun w a g b => one (h.unr g ⟨w, a, b⟩)⟩, pw, fun v w g t => one ?_⟩
    · filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k => isCont_self_iff.1 (h.cont_y i k) m 1, Filter.eventually_all.2 fun j => isCont_self_iff.1 (h.cont_e j) m 1] with g y e
      exact Eq.trans (b := f 1) (El.ext (cg_iff.2 y) (funext fun j => Ideal.Quotient.eq.2 (e j))) f.map_one
    · have : x g * x k = x k * x g := groupLaw_comm_of_mem_adjoin (g := P.x g) (h := P.x k) Q.t Z (ey g ▸ cy g) (ey k ▸ cy k)
      rw [commutatorElement_def, map_mul, map_mul, map_mul, this, ← map_mul, ← map_mul, ← map_mul]; simp
    · have y1 := (ey g).trans (wild v w g t.1)
      have := (h.tors v w g t).2
      rw [GPt.loc, uconj_central (h.uni v) _ y1] at this
      exact El.ext y1 this
  obtain ⟨f, e, f1, f2, f3⟩ := key hP et ey
  obtain ⟨f', e', g1, g2, g3⟩ := key hQ rfl fun _ => rfl
  exact fun g => (e g).symm.trans (Eq.trans (hb.gen (f.eqLocus f') a (fun g m => Eq.trans (f1 m) (Eq.symm (g1 m))) (fun g => (f2 g).trans (g2 g).symm)
    (fun v w g t => (f3 v w g t).trans (g3 v w g t).symm) (fun m => show f _ = f' _ by rw [e, e', El.ext (ey _) (funext (ee m))]) g) (e' g))

end ArtinAllFields.EF.MC.TupleFiniteness.CyclicFiniteness
