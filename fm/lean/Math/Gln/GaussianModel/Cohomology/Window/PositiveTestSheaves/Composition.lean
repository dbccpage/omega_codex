import Gln.GaussianModel.Cohomology.Window.Product
import Gln.GaussianModel.Cohomology.Window.Ordinary

noncomputable section
namespace GaussianCohomology.FormMatrixWithCoefficients
open RamanujanBound RamanujanBound.Variety Function TensorProduct Window CategoryTheory
variable {k : Type} [Field k] {X Y : Variety k} {Λ B B' ι l m n U : Type} [Ring Λ] [Algebra k Λ] [Ring B] [Algebra k B] [Ring B'] [Algebra k B'] [AddCommGroup U] [Module k U]
  [Fintype l] [Fintype m] [Fintype n] (u : FormMatrixWithCoefficients X B) (β : Bases X) (V : WindowAlgebraModule k Λ B) {g : X.G} {d : Test B}

def elts (D : ι → X.G) : ((Σ i, β.idx (D i)) → U) →ₗ[k] ι → X.A ⊗[k] U := .pi fun i => β.elt (D i) ∘ₗ .funLeft k U fun t => ⟨i, t⟩

theorem elements_apply (D : ι → X.G) (v : _ → U) (i) : elts β D v i = β.elt (D i) fun t => v ⟨i, t⟩ := rfl

theorem elements_injective (D : ι → X.G) : Injective (elts (U := U) β D) := fun _ _ e => funext fun i => congrFun (β.basis_element_injective (D i.1) (congrFun e i.1)) i.2

theorem exists_elements_eq_of_mem_timesDeg {D : ι → X.G} {x : ι → X.A ⊗[k] U} (h : ∀ i, x i ∈ X.O.timesDeg U (D i)) : ∃ v, elts β D v = x := by
  choose v e using fun i => β.exists_element_eq_of_mem_timesDeg (h i)
  exact ⟨fun i => v i.1 i.2, funext e⟩

theorem lin_elements_eq_mat_part (v) : u.lin V (elts β (fun i => g + u.ds i) v) = elts β (fun j => g + u.dt j) (V.mat (u.part β g) v) := funext fun j => by
  rw [elements_apply, element_mat_part_eq_sum]
  simp [lin_apply, elements_apply, β.element_eq_sum_tmul, Fintype.sum_sigma]

def comb (b : l → ι → X.A ⊗[k] B) (w : l → V) (i : ι) : X.A ⊗[k] V := ∑ p, (V.act.flip (w p)).baseChange X.A (b p i)

theorem comb_elements_eq_mat (D : ι → X.G) (b : Matrix l (Σ i, β.idx (D i)) B) (w) : comb V (fun p => elts β D (b p)) w = elts β D (V.mat b w) := funext fun i => by
  simpa [comb, elements_apply, β.element_eq_sum_tmul, V.mat_apply, tmul_sum] using Finset.sum_comm

variable {u β} in
theorem flat_iff : d.Flat k (u.part β g) ↔ ∃ (l : Type) (_ : Fintype l) (b : l → u.src → X.A ⊗[k] B), (∀ p i, b p i ∈ X.O.timesDeg B (g + u.ds i)) ∧
    ∀ (Λ : Type) [Ring Λ] [Algebra k Λ] (V : WindowAlgebraModule k Λ B), d.Regular V → (∀ w, u.lin V (comb V b w) = 0) ∧
      ∀ x : u.src → X.A ⊗[k] V, (∀ i, x i ∈ X.O.timesDeg V (g + u.ds i)) → u.lin V x = 0 → ∃ w, comb V b w = x := by
  constructor
  · rintro ⟨l, _, b, h⟩
    refine ⟨l, inferInstance, fun p => elts β (fun i => g + u.ds i) (b p), fun _ _ => β.element_mem_timesDeg _, fun Λ _ _ V r => ⟨fun w => ?_, fun x m z => ?_⟩⟩
    · rw [comb_elements_eq_mat, lin_elements_eq_mat_part, (h r).apply_apply_eq_zero, map_zero]
    obtain ⟨v, rfl⟩ := exists_elements_eq_of_mem_timesDeg β m
    rw [lin_elements_eq_mat_part, map_eq_zero_iff _ (elements_injective β _)] at z
    exact ((h r v).1 z).imp fun w e => by rw [comb_elements_eq_mat, e]
  · rintro ⟨l, _, c, m, h⟩
    obtain ⟨b, rfl⟩ : ∃ b : Matrix l (Σ i, β.idx (g + u.ds i)) B, (fun p => elts β (fun i => g + u.ds i) (b p)) = c := by
      choose b e using fun p => exists_elements_eq_of_mem_timesDeg β (m p)
      exact ⟨b, funext e⟩
    refine ⟨l, inferInstance, b, fun Λ _ _ V r v => ?_⟩
    rw [← map_eq_zero_iff _ (elements_injective β fun j => g + u.dt j), ← lin_elements_eq_mat_part]
    exact ⟨fun z => ((h Λ V r).2 _ (fun _ => β.element_mem_timesDeg _) z).imp fun w e => elements_injective β _ ((comb_elements_eq_mat β V _ b w).symm.trans e),
      by rintro ⟨w, rfl⟩; rw [← comb_elements_eq_mat]; exact (h Λ V r).1 w⟩

abbrev times (κ : LineBundleSumMap X m n) : FormMatrixWithCoefficients X B where
  src := m × u.src
  tgt := n × u.tgt
  ds i := κ.ds i.1 + u.ds i.2
  dt j := κ.dt j.1 + u.dt j.2
  terms i j := u.terms i.2 j.2
  form i j p := κ.mat i.1 j.1 * u.form _ _ p
  coef _ _ p := u.coef _ _ p
  mem _ _ _ := X.mul_mem (κ.mem ..) (u.mem ..)

theorem gen_times (κ : LineBundleSumMap X m n) (i v j) : (u.times κ).gen V i v j = κ.mat i.1 j.1 • u.gen V i.2 v j.2 := by
  rw [gen_apply, gen_apply, Finset.smul_sum]; rfl

theorem lin_rows {w : FormMatrixWithCoefficients X B} (κ : LineBundleSumMap X m n) (es : m × u.src ≃ w.src) (et : w.tgt ≃ n × u.tgt)
    (h : ∀ i v j, w.gen V (es i) v j = κ.mat i.1 (et j).1 • u.gen V i.2 v (et j).2) (x j) :
    w.lin V x j = rows _ κ.mat (fun q => u.lin V fun i => x (es (q, i))) (et j).1 (et j).2 := by
  simp only [rows_apply, lin_apply, Finset.sum_apply, ← es.sum_comp, Fintype.sum_prod_type, Finset.smul_sum]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => (x (es (q, i))).inductionOn (by simp [h, smul_smul, mul_comm]) (by simp +contextual)

theorem exists_onRep {w : FormMatrixWithCoefficients X B} (κ : LineBundleSumMap X m n) (es : m × u.src ≃ w.src) (et : w.tgt ≃ n × u.tgt)
    (h : ∀ i v j, w.gen V (es i) v j = κ.mat i.1 (et j).1 • u.gen V i.2 v (et j).2) (deg : ∀ j, w.dt j = κ.dt (et j).1 + u.dt (et j).2) :
    ∃ f : κ.onRep (u.rep V) ⟶ w.rep V, Bijective f.hom := by
  let f : κ.onRep (u.rep V) ⟶ free V w.dt := ⟨⟨⟨⟨fun v j => (v.1 (et j).1).1 (et j).2, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun h => (mem_free V).2 fun j => by
    rw [deg, ← add_assoc]; exact (mem_free V).1 (Mod.mem_pi.1 h (et j).1) (et j).2⟩, fun _ _ => rfl⟩
  have e (x : w.src → X.A ⊗[k] V) : f ⟨_, fun q => ⟨_, fun i => x (es (q, i)), rfl⟩, rfl⟩ = w.lin V x := funext fun j => by
    change (rows (u.lin V).range κ.mat _ (et j).1).1 (et j).2 = _
    rw [u.lin_rows V κ es et h, rows_apply, rows_apply, Submodule.coe_sum]; rfl
  refine ⟨Rep.lift f ?_, fun v w q => Subtype.ext (funext fun j => Subtype.ext (funext fun j' => ?_)), ?_⟩
  · rintro ⟨_, v, rfl⟩
    choose x q using fun i => (v i).2
    obtain rfl : (fun p => ⟨_, fun i => uncurry x (es.symm (es (p, i))), rfl⟩) = v :=
      funext fun p => Subtype.ext (.trans (congrArg (u.lin V) (funext fun i => congrArg (uncurry x) (es.symm_apply_apply (p, i)))) (q p))
    exact ⟨_, (e fun i => uncurry x (es.symm i)).symm⟩
  · exact (et.surjective.forall (p := fun j => (v.1 j.1).1 j.2 = (w.1 j.1).1 j.2)).2 (fun j => congrFun (congrArg Subtype.val q) j) (j, j')
  · rintro ⟨_, x, rfl⟩
    exact ⟨_, Subtype.ext (e x)⟩

theorem exists_onRep_prod (κ : LineBundleSumMap X m n) (u' : FormMatrixWithCoefficients Y B') (V : WindowAlgebraModule k Λ (B ⊗[k] B')) :
    ∃ f : (κ.map (X.fst Y)).onRep ((u.prod u').rep V) ⟶ ((u.times κ).prod u').rep V, Bijective f.hom := by
  refine (u.prod u').exists_onRep V (w := (u.times κ).prod u') _ (Equiv.prodAssoc ..).symm (.prodAssoc ..) (fun i v j => ?_) fun j => Prod.ext rfl (zero_add _).symm
  rw [gen_apply, gen_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => congrArg (· ⊗ₜ[k] _) ((outer_mul ..).trans (congrArg (outer _) (one_mul _))).symm

variable {u β V} (C : Cplx X) {r : ℕ} (cd : CohomologyVanishesFrom X r) (f : ∀ j ≤ r + 2, u.Fine d β (g + (0 + C.deg j)))
include cd f

theorem good_times (h : d.Regular V) : ((u.times (C.d 0 0)).rep V).Good g :=
  let ⟨e, b⟩ := u.exists_onRep V (w := u.times (C.d 0 0)) (C.d 0 0) (.refl _) (.refl _) (u.gen_times V _) fun _ => rfl
  (Mod.good_congr e.mod b).1 (C.good cd (.id X) (u.rep V).toMod 0 g fun j l => (f j l).good h).1

theorem flat_times : d.Flat k ((u.times (C.d 0 0)).part β g) := by
  classical
  obtain ⟨l, _, b, mem, H⟩ := flat_iff.1 (f 1 (by omega)).resolved.flat
  let D (i) := g + (0 + C.deg 2) + u.ds i
  let I : Matrix (Σ i, β.idx (D i)) (Σ i, β.idx (D i)) B := 1
  let c : Fin (C.rank 1) × l ⊕ Fin (C.rank 2) × (Σ i, β.idx (D i)) → Fin (C.rank 1) × u.src → X.A ⊗[k] B :=
    Sum.elim (fun p i => if p.1 = i.1 then b p.2 i.2 else 0) fun p i => C.mat 1 p.1 i.1 • elts β D (I p.2) i.2
  have deg {U : Type} [AddCommGroup U] [Module k U] (p q) (v : _ → U) (i) : C.mat 1 p q • elts β D v i ∈ X.O.timesDeg U (g + (0 + C.deg 1) + u.ds i) :=
    (X.O.copies U).smul_mem' (C.mem 1 p q) (β.element_mem_timesDeg _) (by simp only [D]; abel)
  refine (flat_iff (u := u.times (C.d 0 0))).2 ⟨_, inferInstance, c, fun p i => ?_, fun Λ _ _ V h => ?_⟩
  · change c p i ∈ X.O.timesDeg B (g + (0 + C.deg 1 + u.ds i.2))
    rw [← add_assoc]
    obtain p | p := p
    · simp only [c, Sum.elim_inl]; split_ifs; exacts [mem _ _, zero_mem _]
    · exact deg _ _ _ _
  have val (w q) : (fun i => comb V c w (q, i)) = comb V b (fun p => w (.inl (q, p))) + ∑ t, C.mat 1 t q • elts β D fun s => w (.inr (t, s)) := by
    have one (v : _ → V) : elts β D v = comb V (fun s => elts β D (I s)) v := by
      rw [comb_elements_eq_mat]; congr 1; ext; simp [I, V.mat_apply, Matrix.one_apply, apply_ite V.act, DFunLike.ite_apply]
    ext i
    simp [one, comb, c, Fintype.sum_prod_type, apply_ite (LinearMap.baseChange X.A _), Finset.smul_sum]
  have zero (x : Fin (C.rank 1) × u.src → X.A ⊗[k] V) : (u.times (C.d 0 0)).lin V x = 0 ↔ rows _ (C.mat 0) (fun q => u.lin V fun i => x (q, i)) = 0 :=
    have e := u.lin_rows V (w := u.times (C.d 0 0)) (C.d 0 0) (.refl _) (.refl _) (u.gen_times V _) x
    ⟨fun z => funext₂ fun q j => (e (q, j)).symm.trans (congrFun z _), fun z => funext fun j => (e j).trans (congrFun₂ z j.1 j.2)⟩
  have coe (j) (y : _ → (u.lin V).range) (q) : (rows _ (C.mat j) y q).1 = rows _ (C.mat j) (fun p => (y p).1) q := by rw [rows_apply, rows_apply, Submodule.coe_sum]; rfl
  clear_value c
  refine ⟨fun w => (zero _).2 ?_, fun x m z => ?_⟩
  · refine .trans (congrArg _ (funext fun q => ?_)) ((rows_rows (C.mat 1) (C.mat 0) fun t => u.lin V (elts β D fun s => w (.inr (t, s)))).trans ?_)
    · rw [val, map_add, (H Λ V h).1, zero_add, map_sum, rows_apply]; simp only [map_smul]
    · rw [C.sq 0]; exact funext fun _ => by simp [rows_apply]
  have m (q i) : x (q, i) ∈ X.O.timesDeg V (g + (0 + C.deg 1) + u.ds i) := by rw [add_assoc]; exact m (q, i)
  obtain ⟨y, my, e⟩ := (C.good cd (.id X) (u.rep V).toMod 0 g fun j l => (f j l).good h).2 (fun q => (u.lin V).rangeRestrict fun i => x (q, i))
    (fun q => (u.hom V).mod.map_mem ((mem_free V).2 (m q))) (funext fun q => Subtype.ext ((coe 0 _ q).trans (congrFun ((zero x).1 z) q)))
  have ex (t) : ∃ v, u.lin V (elts β D v) = (y t).1 := by
    obtain ⟨x, hx, e⟩ := Mod.exists_preimage (u.hom V).mod (my t) (y t).2
    obtain ⟨v, rfl⟩ := exists_elements_eq_of_mem_timesDeg β (D := D) ((mem_free V).1 hx)
    exact ⟨v, e⟩
  choose v hv using ex
  choose w hw using fun q => (H Λ V h).2 ((fun i => x (q, i)) - ∑ t, C.mat 1 t q • elts β D (v t))
    (fun i => sub_mem (m q i) (by rw [Finset.sum_apply]; exact sum_mem fun t _ => deg _ _ _ _)) <| by
      simp only [map_sub, map_sum, map_smul, hv]
      exact sub_eq_zero.2 ((congrArg Subtype.val (congrFun e q)).symm.trans ((coe 1 y q).trans (rows_apply ..)))
  refine ⟨Sum.elim (uncurry w) (uncurry v), funext fun ⟨q, i⟩ => ?_⟩
  have := val (Sum.elim (uncurry w) (uncurry v)) q
  simp only [Sum.elim_inl, Sum.elim_inr, uncurry_apply_pair, hw, sub_add_cancel] at this
  exact congrFun this i

end GaussianCohomology.FormMatrixWithCoefficients
