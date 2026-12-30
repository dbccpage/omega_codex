import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.IwahoriOrder.Iwahori

namespace ArthurParameters.Spectator.Order.Setup

open RamanujanBound Variety Function Module

noncomputable section

variable {k G ι A : Type} [Field k] [CommRing A] [Algebra k A] [Fintype G] {r δ b s l m : ℕ} (X : Setup k r δ) (Y : Net X.FS X.π X.φ G ι A (b + δ))

structure Nice (s : ℕ) : Prop where
  regU (g) : Y.FU.Reg (Y.res g ∘ X.t) δ
  regE (i g) : Y.FE.Reg (Y.β i ∘ Y.res g ∘ X.t) δ
  regT (g) : (Y.FU.map Y.cut).Reg (Y.cut ∘ Y.res g ∘ X.t) δ
  finite (j) : Module.Finite k (Y.FU j) ∧ Module.Finite k (Y.FE j)
  dimU : Dim (Y.FU (b + δ)) s
  dimE : Dim (Y.FE (b + δ)) s
  dimJ : Dim (⊤ : Submodule k Y.J) s

variable {X}

omit [Fintype G] in
theorem detects {j : ℕ} {x} (h : x ∈ X.FN (j + δ)) (l : j ≤ b) (z : ∀ g, Y.toJ (Y.jet g x) = 0) : x = 0 := by
  obtain ⟨f, m, rfl⟩ := X.surj (b + δ) (by omega) (X.FN.mono h (by omega))
  exact Y.detects f m z

variable {Y} (H : X.Nice Y s)
include H

theorem Nice.small : finrank k (X.corner.bisheaf.mod.deg (b : ℤ)) ≤ Fintype.card G * s := (X.corner.quot.finrank_eq b).trans_le
  (H.dimJ.pi.of_inj (W := X.FN (b + δ)) (.pi fun g => (Y.toJ.comp (Y.jet g)).toLinearMap) (by simp) fun _ x _ y e =>
    sub_eq_zero.1 (detects Y (sub_mem x y) le_rfl fun g => by simpa [sub_eq_zero] using congrFun e g)).2

omit H in
theorem map_mem {𝔅 : (base k r).Alg} {M N : Sheaf 𝔅} (u : M.Map N 0) {j : ℤ} {x} (h : x ∈ M.mod.deg j) : u x ∈ N.mod.deg j :=
  N.mod.mem_of_eq (u.mem h) (Int.add_zero j)

omit H in
variable (X) in
theorem whole : X.Piece (.id k _) X.FS ![⊤, RingHom.ker X.π] := ⟨fun _ _ => id, le_top, fun _ => id, X.finite, reg_ker X.reg X.reg' X.π_mem X.surj⟩

omit H in
variable (X) in
theorem exists_short : ∃ (K : Sheaf X.order.alg) (ker : K.Map X.whole.col.sheaf 0) (quot : X.whole.col.sheaf.Map X.corner.quot.sheaf 0),
    (∀ x, X.corner.quot.val (quot x) = X.π (X.whole.col.val x 0)) ∧ (∀ x, quot (ker x) = 0) ∧ ∀ j : ℕ,
      Set.BijOn ker (K.mod.deg (j : ℤ)) {x ∈ X.whole.col.sheaf.mod.deg (j : ℤ) | quot x = 0} ∧
      Set.SurjOn quot (X.whole.col.sheaf.mod.deg (j : ℤ)) (X.corner.quot.sheaf.mod.deg (j : ℤ)) := by
  have K : X.Piece (.id k _) X.FS fun _ => RingHom.ker X.π := ⟨fun _ _ => id, le_rfl, fun _ => id, X.finite, fun _ => X.whole.reg 1⟩
  obtain ⟨ker, hk⟩ := K.exists_map X.whole .id (fun _ _ => rfl) (fun _ _ => id) (by simp)
  obtain ⟨quot, hq⟩ := X.whole.col.exists_map X.corner.quot (X.π.toLinearMap ∘ₗ .proj 0) 0
    (fun j v h => (add_zero j).symm ▸ Filt.int_maps X.π.toLinearMap X.π_mem _ _ (h 0 trivial).1) fun a j v h =>
    show X.π (a.1 0 0 * v 0 + a.1 0 1 * v 1) = X.π (a.1 0 0) * X.π (v 0) by simp [show X.π (v 1) = 0 from (h 1 trivial).2]
  have zero (x) : quot (ker x) = 0 := K.col.sheaf.mod.induction (fun (j : ℤ) x h => X.corner.quot.eq (i := j) (map_mem quot (map_mem ker h)) (zero_mem _)
    (by simpa [hq, hk] using ((K.col.bijOn j).1 h 0 trivial).2)) (by simp +contextual) x
  refine ⟨_, ker, quot, hq, zero, fun j => ⟨⟨fun x h => ⟨map_mem ker h, zero x⟩, fun x a y b e => K.col.eq a b (funext fun i => ?_), fun x ⟨h, z⟩ => ?_⟩, fun x h => ?_⟩⟩
  · simpa [hk] using congr(X.whole.col.val $e i)
  · obtain ⟨y, a, e⟩ := K.lift (fun a => (X.whole.val_mem h a).1) (Fin.forall_fin_two.2 ⟨(hq x).symm.trans (by simp [z]), (X.whole.val_mem h 1).2⟩)
    exact ⟨y, a, X.whole.col.eq (map_mem ker a) h (by ext; simp [hk, e])⟩
  obtain ⟨f, m, e⟩ := X.surj (j + δ) (by omega) ((X.corner.quot.bijOn j).1 h)
  obtain ⟨y, a, b⟩ := X.whole.lift (j := j) (v := ![f, 0]) (by simpa) (by simp)
  exact ⟨y, a, X.corner.quot.eq (map_mem quot a) h (by simpa [hq, b] using e)⟩

omit [Fintype G] in
theorem Nice.piece (g) : X.Piece (Y.res g) Y.FU ![⊤, RingHom.ker Y.cut] := ⟨fun _ _ => Y.res_mem g, le_top, by simp +contextual [← Y.jet_eq], fun j => (H.finite j).1,
  reg_ker (H.regU g) (H.regT g) (fun _ f h => ⟨f, h, rfl⟩) fun _ _ => le_rfl⟩

omit [Fintype G] in
theorem Nice.exists_glue [Fintype ι] (g) : ∃ (V : Sheaf X.order.alg) (glue : ∀ a : Option ι, (H.piece (a.elim 1 Y.σ g)).col.sheaf.Map V 0),
    (∀ j ≤ b, finrank k (V.mod.deg (j : ℤ)) ≤ 2 * (Fintype.card ι * s)) ∧ ∀ (j : ℤ) (u : ∀ g, (H.piece g).col.sheaf.mod), (∀ g, u g ∈ (H.piece g).col.sheaf.mod.deg j) →
      (∑ a, glue a (u _) = 0 ↔ ∀ a i, Y.α i ((H.piece _).col.val (u (Y.σ i g)) a) = Y.β i ((H.piece g).col.val (u g) a)) := by
  classical
  have V : X.Piece (.pi fun i => (Y.β i).comp (Y.res g)) (Y.FE.pi ι) fun _ => ⊤ := by
    refine ⟨fun _ _ h i _ => (Y.edge_mem i (Y.res_mem g h)).2, le_rfl, fun _ _ => trivial, fun j => (Dim.pi ⟨(H.finite j).2, le_rfl⟩).1, fun _ => ?_⟩
    have this (j) : (Y.FE.pi ι).int j = .pi .univ fun _ => Y.FE.int j := by cases j; exacts [rfl, Submodule.pi_univ_bot.symm]
    simpa only [Submodule.restrictScalars_top, inf_top_eq, this] using! Reg.pi (H.regE · g)
  obtain ⟨u, hu⟩ := (H.piece g).exists_map V (-.pi fun i => (Y.β i).toLinearMap) (fun _ _ => by ext; simp) (fun _ _ h i _ => neg_mem (Y.edge_mem i h).2) (by simp)
  choose v hv using fun i => (H.piece (Y.σ i g)).exists_map V (.single k _ i ∘ₗ (Y.α i).toLinearMap)
    (fun _ _ => by ext j; by_cases e : j = i <;> simp [e, Y.edge]) (fun _ _ h j _ => by by_cases e : j = i <;> simp [e, Y.edge_mem i h]) (by simp)
  refine ⟨V.col.sheaf, Option.rec u v, fun _ => V.finrank_le H.dimE.pi, fun j x h => ?_⟩
  rw [Fintype.sum_option]
  change u (x g) + ∑ i, v i (x _) = 0 ↔ _
  rw [← (V.col.bijOn j).injOn.eq_iff (add_mem (map_mem u (h g)) (sum_mem fun i _ => map_mem (v i) (h _))) (zero_mem _)]
  simp [funext_iff, hu, hv, neg_add_eq_sub, sub_eq_zero]

theorem Nice.network [Nonempty G] [Fintype ι] (e : Fin l ≃ Option ι) (β : Basis (Fin m) k A) {c : ℝ} (le : (2 * (l * s) : ℕ) ≤ c / Fintype.card G) :
    Nonempty (Network X.corner.bisheaf b l m c) := by
  have : Module.Finite k Y.J := have := H.dimJ.1; .equiv Submodule.topEquiv
  have card : l = Fintype.card ι + 1 := by simpa using Fintype.card_congr e
  obtain ⟨K, ker, quot, hq, quot_ker, short⟩ := X.exists_short
  choose V glue small hg using H.exists_glue
  choose res hr using fun g => X.whole.exists_map (H.piece g) (Y.res g).toLinearMap (by simp) (fun _ _ => Y.res_mem g) (by simp +contextual [← Y.jet_eq])
  let J (g) : FSheaf Y.J X.order := .point ((Y.toJ.comp (Y.jet g)).comp X.corner.f) (by rw [AlgHom.comp_apply, X.corner.coord, π_zero, map_one])
  choose jet hj using fun (j : ℕ) μ g => X.corner.quot.exists_map (J g) (Y.ofA (β μ) • (Y.toJ.comp (Y.jet g)).toLinearMap) (-j) (fun _ _ _ => trivial)
    fun a _ x _ => show _ * Y.toJ (Y.jet g (X.corner.f a * x)) = Y.toJ (Y.jet g (X.corner.f a)) * (_ * Y.toJ (Y.jet g x)) by simp [mul_left_comm]
  replace hj (j μ g x) : (J g).val (jet j μ g x) = Y.ofA (β μ) * Y.toJ (Y.jet g (X.corner.quot.val x)) := hj j μ g x
  have sum (u : ∀ g, (H.piece g).col.sheaf.mod) (g) := e.sum_comp fun a => glue g a (u _)
  have glue_res (x g) : ∑ a, glue g a (res _ x) = 0 := X.whole.col.sheaf.mod.induction
    (fun j x h => (hg g j (res · x) fun g => map_mem _ h).2 (by simp [hr, Y.edge])) (by simp +contextual [Finset.sum_add_distrib, -Fintype.sum_option]) x
  let ρ : A →ₐ[k] Matrix (Fin m) (Fin m) k := .ofLinearMap ((Matrix.transposeLinearEquiv _ _ k k).toLinearMap ∘ₗ (Algebra.leftMulMatrix β).toLinearMap) (by simp)
    fun x y => by rw [mul_comm]; simp
  refine ⟨G, fun a => (e a).elim 1 Y.σ, K, _, fun g => (H.piece g).col.sheaf, V, fun g => (J g).sheaf, fun g F h j l => le_trans (Nat.cast_le.2 ?_) le,
    ker, quot, quot_ker, fun j _ => short j, res, fun a g => glue g (e a), fun x g => (sum (res · x) g).trans (glue_res x g), fun j l => ?_, jet, fun j μ g => ?_,
    fun j n l x h z => ?_, fun g => (ρ.comp (Y.toA g)).comp X.curve.val, fun g => by simp [X.curve.val_coord, X.zero], fun {i y} j μ g x hy => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ((H.piece g).finrank_le H.dimU l).trans (by simp [card, add_mul])
    · exact (small g j l).trans (by simp [card, add_mul])
    · exact ((J g).finrank_eq j).trans_le (H.dimJ.2.trans (by rw [card, add_mul]; omega))
  · refine ⟨fun x h g => ⟨map_mem _ h, (sum (res · x) g).trans (glue_res x g)⟩, fun x hx y hy E => X.whole.col.eq hx hy (funext fun a => sub_eq_zero.1 ?_), fun u h => ?_⟩
    · exact Y.inj _ (X.FS.mono (sub_mem (X.whole.val_mem hx a).1 (X.whole.val_mem hy a).1) (by omega)) fun g => by
        simpa [hr, sub_eq_zero] using congr((H.piece g).col.val ($E g) a)
    choose f m E using fun a => Y.surj (j + δ) (by omega) (fun g => (H.piece g).col.val (u g) a) (fun g => ((H.piece g).val_mem (h g).1 a).1)
      fun i g => (hg g j u fun g => (h g).1).1 ((sum u g).symm.trans (h g).2) a i
    obtain ⟨x, a, rfl⟩ := X.whole.lift m <| Fin.forall_fin_two.2 ⟨trivial, detects Y (X.π_mem _ _ (m 1)) l fun g => by
      rw [Y.jet_eq, E, RingHom.mem_ker.1 ((H.piece g).val_mem (h g).1 1).2, map_zero]⟩
    exact ⟨x, a, funext fun g => (H.piece g).col.eq (map_mem _ a) (h g).1 (funext fun a => (hr ..).trans (E a g))⟩
  · refine ((H.piece g).col.exists_map (J g) (Y.ofA (β μ) • (Y.toJ.comp Y.cut).toLinearMap ∘ₗ .proj 0) (-j) (fun _ _ _ => trivial) fun a _ v h => ?_).imp fun f hf x => ?_
    · change _ * Y.toJ (Y.cut (Y.res g (a.1 0 0) * v 0 + Y.res g (a.1 0 1) * v 1)) = Y.toJ (Y.jet g (X.π (a.1 0 0))) * (_ * Y.toJ (Y.cut (v 0)))
      simp [show Y.cut (v 1) = 0 from (h 1 trivial).2, Y.jet_eq, mul_left_comm]
    change jet j μ g (quot x) = _
    exact X.whole.col.sheaf.mod.induction (fun (n : ℤ) x h => (J g).eq ((jet j μ g).mem (map_mem quot h)) (f.mem (map_mem _ h))
      (by simp [hj, hq, hf, hr, Y.jet_eq])) (by simp +contextual) x
  · refine X.corner.quot.eq h (zero_mem _) (.trans (detects Y (j := n + j) ((X.corner.quot.bijOn _).1 h) l fun g => ?_) (map_zero _).symm) rfl
    have this (μ) := (hj j μ g x).symm.trans ((congrArg _ (z μ g)).trans (map_zero _))
    rw [← one_mul (Y.toJ _), ← map_one Y.ofA, ← β.sum_repr 1]
    simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, this, smul_zero, Finset.sum_const_zero]
  obtain ⟨R, E, val, mem⟩ : ∃ R : Module.End k X.corner.quot.sheaf.mod, (∀ x, X.corner.bisheaf.right y x = R x) ∧
      (∀ x, X.corner.quot.val (R x) = X.φ (X.curve.val y) * X.corner.quot.val x) ∧
      ∀ {n : ℤ} {x}, x ∈ X.corner.quot.sheaf.mod.deg n → R x ∈ X.corner.quot.sheaf.mod.deg (i + n : ℤ) :=
    ⟨X.corner.act.op X.right.act y, fun _ => rfl, X.corner.act.val_op _ y, X.corner.act.op_mem _ hy⟩
  suffices ∀ x, jet (i + j) μ g (R x) = ∑ ν, β.repr (Y.toA g (X.curve.val y) * β μ) ν • jet j ν g x by
    simpa only [← Algebra.leftMulMatrix_eq_repr_mul, ← E x] using! this x
  refine X.corner.quot.sheaf.mod.induction (fun (n : ℤ) x h => (J g).eq ((jet (i + j) μ g).mem (mem h))
    (sum_mem fun ν _ => Submodule.smul_mem _ _ ((jet j ν g).mem h)) ?_) (by simp +contextual [Finset.sum_add_distrib])
  simp only [map_sum, map_smul, hj, ← smul_mul_assoc, ← Finset.sum_mul]
  simp only [← map_smul, ← map_sum, β.sum_repr, val, map_mul, Y.ofA_toA]
  ring

end

end ArthurParameters.Spectator.Order.Setup
