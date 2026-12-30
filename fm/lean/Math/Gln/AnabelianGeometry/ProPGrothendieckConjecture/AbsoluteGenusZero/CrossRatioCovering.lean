import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {O : Subgroup P} {a b c d a' b' : Cusp₂ S} {κ α : CuspidalAut S} {e : Cusp₂ S → ℤ_[p]} {ψ : P → ℤ_[p]}
variable (S) in
def AllLayersGenusZero : Prop := ∀ O, IsLayer₂ S O → IsGenusZeroSubgroup S O ∧ LayerProperties S O ∧ (∀ (a b : Cusp₂ S) n, ¬ SameCuspClass O a b → ∀ y ∈ sb O a b n, ps O a b y = p ^ n * ps (sb O a b n) a b y) ∧ ∀ κ : CuspidalAut S, IsLayer₂ S (CuspidalAut.mp κ O) ∧
  ∀ a b, (SameCuspClass (CuspidalAut.mp κ O) (κ.1.2.2 a) (κ.1.2.2 b) ↔ SameCuspClass O a b) ∧ (∀ y ∈ O, ps (CuspidalAut.mp κ O) (κ.1.2.2 a) (κ.1.2.2 b) (κ.1.1 y) = κ.1.2.1 * ps O a b y) ∧ ∀ n, CuspidalAut.mp κ (sb O a b n) = sb (CuspidalAut.mp κ O) (κ.1.2.2 a) (κ.1.2.2 b) n
theorem SameCuspClass.rfl : SameCuspClass O a a := ⟨1, one_mem _, (one_smul _ _).symm⟩
theorem SameCuspClass.symm : SameCuspClass O a b → SameCuspClass O b a := fun ⟨y, m, e⟩ => ⟨y⁻¹, inv_mem m, by rw [e, inv_smul_smul]⟩
theorem SameCuspClass.trans : SameCuspClass O a b → SameCuspClass O b c → SameCuspClass O a c := fun ⟨y, m, e⟩ ⟨z, n, f⟩ => ⟨y * z, mul_mem m n, by rw [e, f, mul_smul]⟩
theorem SameCuspClass.mono {N : Subgroup P} (l : N ≤ O) : SameCuspClass N a b → SameCuspClass O a b := fun ⟨y, m, e⟩ => ⟨y, l m, e⟩
theorem SameCuspClass.iff (h : SameCuspClass O a b) : SameCuspClass O c a ↔ SameCuspClass O c b := ⟨(·.trans h), (·.trans h.symm)⟩
theorem ThreeDistinctCuspClasses.mono {N : Subgroup P} (l : N ≤ O) (h : ThreeDistinctCuspClasses O a b c) : ThreeDistinctCuspClasses N a b c := ⟨mt (.mono l) h.1, mt (.mono l) h.2.1, mt (.mono l) h.2.2⟩
theorem ThreeDistinctCuspClasses.cl (h : ThreeDistinctCuspClasses O a b c) (k : SameCuspClass O d c) : ThreeDistinctCuspClasses O a b d := ⟨h.1, mt k.symm.trans h.2.1, mt k.symm.trans h.2.2⟩
theorem ThreeDistinctCuspClasses.dv (h : ThreeDistinctCuspClasses O a b c) : dv O a b c = 0 := by simp [AbsoluteGenusZero.dv, h.2.1, h.2.2]
theorem ps_congr (h : SameCuspClass O a a') (k : SameCuspClass O b b') : ps O a b = ps O a' b' := congrArg (fun e => Classical.epsilon (IsCuspCharacter O e)) (funext fun c => by simp only [dv, h.iff, k.iff])
theorem coveringSubgroup_congr (h : SameCuspClass O a a') (k : SameCuspClass O b b') (n) : sb O a b n = sb O a' b' n := by simp only [sb, ps_congr h k]
theorem coveringSubgroup_le (n) : sb O a b n ≤ O := (Subgroup.closure_le _).2 fun _ h => h.1
theorem IsCuspCharacter.one (h : IsCuspCharacter O e ψ) : ψ 1 = 0 := by simpa using h.2.1 1 O.one_mem 1 O.one_mem
theorem IsCuspCharacter.inv (h : IsCuspCharacter O e ψ) {y} (m : y ∈ O) : ψ y⁻¹ = -ψ y := eq_neg_of_add_eq_zero_left (by rw [← h.2.1 _ (inv_mem m) _ m, inv_mul_cancel, h.one])
theorem IsCuspCharacter.res (h : IsCuspCharacter O e ψ) {N : Subgroup P} (l : N ≤ O) : IsCuspCharacter N (fun a : Cusp₂ S => ψ (gn N a)) ψ := ⟨h.1.mono l, fun x m y n => h.2.1 x (l m) y (l n), fun _ => rfl⟩
theorem cusp_map_add (a : Cusp₂ S) (s t) : a.1 (s + t) = a.1 s * a.1 t := by obtain ⟨i, q, h⟩ := a.2; simp [h, ofAdd_add]
theorem cusp_smul_self (a : Cusp₂ S) (s) : a.1 s • a = a := Subtype.ext (funext fun t => show a.1 s * a.1 t * (a.1 s)⁻¹ = _ by rw [← cusp_map_add, add_comm, cusp_map_add, mul_inv_cancel_right])
theorem CuspidalAut.smul (κ : CuspidalAut S) (y : P) (a : Cusp₂ S) : κ.1.2.2 (y • a) = κ.1.1 y • κ.1.2.2 a := Subtype.ext (funext fun t => by
  rw [← κ.1.2.1.mul_inv_cancel_left t, ← κ.2.2.2]
  show κ.1.1 (y * _ * y⁻¹) = κ.1.1 y * _ * _
  rw [map_mul, map_mul, map_inv, κ.2.2.2])
theorem CuspidalAut.mp_mul : CuspidalAut.mp (α * κ) O = CuspidalAut.mp α (CuspidalAut.mp κ O) := (O.map_map α.1.1.toMonoidHom κ.1.1.toMonoidHom).symm
theorem CuspidalAut.mp_top : CuspidalAut.mp κ ⊤ = ⊤ := Subgroup.map_top_of_surjective _ κ.1.1.surjective
variable (S) in
def inn [IsTopologicalGroup P] (q : P) : CuspidalAut S := ⟨(MulAut.conj q, 1, MulAction.toPerm q), by
  refine ⟨show Continuous fun x => q * x * q⁻¹ by fun_prop, show Continuous fun x => q⁻¹ * x * q by fun_prop, fun a t => ?_⟩
  rw [Units.val_one, one_mul]; rfl⟩
section
variable (k : LayerProperties S O)
include k
theorem LayerProperties.gm (a : Cusp₂ S) : gn O a ∈ O := by obtain ⟨n, h, m, -⟩ := k.cusp a; exact h ▸ (m _).2 dvd_rfl
theorem LayerProperties.add (a b c : Cusp₂ S) {y} (m : y ∈ O) : AbsoluteGenusZero.ps O a c y = AbsoluteGenusZero.ps O a b y + AbsoluteGenusZero.ps O b c y := k.un _ _ (fun y => AbsoluteGenusZero.ps O a b y + AbsoluteGenusZero.ps O b c y) (k.ps a c)
  ⟨(k.ps a b).1.add (k.ps b c).1, fun x m y n => by simp only [(k.ps _ _).2.1 x m y n]; ring, fun x => by simp [(k.ps _ _).2.2, dv]⟩ y m
theorem LayerProperties.self (h : SameCuspClass O a b) {y} (m : y ∈ O) : AbsoluteGenusZero.ps O a b y = 0 := by simpa [ps_congr h .rfl] using k.add b b b m
theorem LayerProperties.sameCuspClass_smul_iff_pow_dvd (t : ThreeDistinctCuspClasses O a b c) (n) {y} (m : y ∈ O) : SameCuspClass (sb O a b n) (y • c) c ↔ (p : ℤ_[p]) ^ n ∣ AbsoluteGenusZero.ps O a b y := ⟨fun ⟨z, u, v⟩ => by
  have := k.stab c _ _ (k.ps a b) t.dv _ (mul_mem (inv_mem (coveringSubgroup_le n u)) m) (by rw [mul_smul, v, inv_smul_smul])
  rw [(k.ps a b).2.1 _ (inv_mem (coveringSubgroup_le n u)) _ m, (k.ps a b).inv (coveringSubgroup_le n u), neg_add_eq_zero] at this
  exact this ▸ ((k.mem _ _ _ _).1 u).2, fun h => ⟨y, (k.mem _ _ _ _).2 ⟨m, h⟩, rfl⟩⟩
theorem LayerProperties.fst (t : ¬ SameCuspClass O a b) (n) (h : SameCuspClass O c a) : SameCuspClass (sb O a b n) c a := ((k.ram a b n t a).2 fun x => x.2.1 .rfl).2 c h
theorem LayerProperties.snd (t : ¬ SameCuspClass O a b) (n) (h : SameCuspClass O c b) : SameCuspClass (sb O a b n) c b := ((k.ram a b n t b).2 fun x => x.2.2 .rfl).2 c h
theorem LayerProperties.cls (h : IsCuspCharacter O e ψ) (l : SameCuspClass O a b) : e a = e b := by
  obtain ⟨y, m, rfl⟩ := l
  obtain ⟨i, g, u, -⟩ := k.cusp b
  obtain ⟨j, g', u', -⟩ := k.cusp (y • b)
  have w : ∀ t, (y • b).1 t ∈ O ↔ b.1 t ∈ O := fun t => (O.mul_mem_cancel_right (inv_mem m)).trans (O.mul_mem_cancel_left m)
  have x := PadicInt.prime_p (p := p)
  obtain rfl : i = j := le_antisymm ((pow_dvd_pow_iff x.ne_zero x.not_isUnit).1 ((u _).1 ((w _).1 ((u' _).2 dvd_rfl)))) ((pow_dvd_pow_iff x.ne_zero x.not_isUnit).1 ((u' _).1 ((w _).2 ((u _).2 dvd_rfl))))
  rw [← h.2.2, ← h.2.2, g', show (y • b).1 (p ^ i) = y * gn O b * y⁻¹ from g ▸ rfl, h.2.1 _ (mul_mem m (k.gm b)) _ (inv_mem m), h.2.1 _ m _ (k.gm b), h.inv m]; ring
theorem LayerProperties.span {T : Finset (Cusp₂ S)} (t : IsCuspTransversal O T) (h : IsCuspCharacter O e ψ) (o : Cusp₂ S) {y} (m : y ∈ O) : ψ y = ∑ b ∈ T, e b * AbsoluteGenusZero.ps O b o y := k.un _ _ (fun y => ∑ b ∈ T, e b * AbsoluteGenusZero.ps O b o y) h
  ⟨continuousOn_finsetSum _ fun b _ => continuousOn_const.mul (k.ps b o).1, fun x m y n => by simp only [(k.ps _ o).2.1 x m y n, mul_add, Finset.sum_add_distrib], fun x => by
    obtain ⟨b, ⟨u, v⟩, w⟩ := t x
    simp only [(k.ps _ o).2.2, dv, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, k.sum T e ψ t h, zero_mul, sub_zero]
    rw [Finset.sum_eq_single_of_mem b u fun z i n => by rw [if_neg fun f => n (w z ⟨i, f⟩), mul_zero], if_pos v, mul_one, k.cls h v]⟩ y m
end
theorem IsGenusZeroSubgroup.third (g : IsGenusZeroSubgroup S O) (a b : Cusp₂ S) : ∃ c, ¬ SameCuspClass O c a ∧ ¬ SameCuspClass O c b := by
  obtain ⟨T, -, t, l, -⟩ := g.2
  obtain ⟨x, -, u⟩ := t a
  obtain ⟨y, -, v⟩ := t b
  obtain ⟨c, m, n⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {x, y}) (t := T) (Finset.card_le_two.trans_lt l)
  exact ⟨c, fun h => n (by simp [u c ⟨m, h.symm⟩]), fun h => n (by simp [v c ⟨m, h.symm⟩])⟩
variable (H : AllLayersGenusZero S) (l : IsLayer₂ S O) {k : Type} [Field k] {u : Subgroup P → Cusp₂ S → k} {ζ : ℕ → k}
include H
theorem AllLayersGenusZero.coordinate_transport_mul {g g' : k → k} (h : TransportsAllCrossRatios u g α) (h' : TransportsAllCrossRatios u g' κ) : TransportsAllCrossRatios u (g ∘ g') (α * κ) := fun O a b c d l s t => by
  have x := (H O l).2.2.2 κ
  have y : ∀ c, ThreeDistinctCuspClasses O a b c → ThreeDistinctCuspClasses (CuspidalAut.mp κ O) (κ.1.2.2 a) (κ.1.2.2 b) (κ.1.2.2 c) := fun c s => ⟨mt (x.2 _ _).1.1 s.1, mt (x.2 _ _).1.1 s.2.1, mt (x.2 _ _).1.1 s.2.2⟩
  have := h _ _ _ _ _ x.1 (y c s) (y d t)
  rw [Tr, h' O a b c d l s t, ← CuspidalAut.mp_mul] at this
  exact this
include l
theorem AllLayersGenusZero.keepsLayer_sb (h : CuspidalAut.PreservesLayerAndCuspClasses κ O) (a b : Cusp₂ S) (n) : CuspidalAut.mp κ (sb O a b n) = sb O a b n := by
  rw [(((H O l).2.2.2 κ).2 a b).2.2, h.1, coveringSubgroup_congr (h.2 a) (h.2 b)]
theorem AllLayersGenusZero.kp (A : At u ζ) (h : TransportsAllCrossRatios u id κ) (m : CuspidalAut.mp κ O = O) (t : ThreeDistinctCuspClasses O a b c) (x : SameCuspClass O (κ.1.2.2 a) a) (y : SameCuspClass O (κ.1.2.2 b) b) (z : SameCuspClass O (κ.1.2.2 c) c) : CuspidalAut.PreservesLayerAndCuspClasses κ O := ⟨m, fun d => by
  have w := fun a b => (((H O l).2.2.2 κ).2 a b).1
  rw [m] at w
  by_cases i : SameCuspClass O d a
  · exact (((w _ _).2 i).trans x).trans i.symm
  by_cases j : SameCuspClass O d b
  · exact (((w _ _).2 j).trans y).trans j.symm
  have := h O a b c d l t ⟨t.1, i, j⟩
  have s := fun a b => A.sep O a b l
  have n := fun {a b} (h : ¬ SameCuspClass O a b) => sub_ne_zero.2 (mt (s a b).1 h)
  rw [Tr, m, cr, (s _ _).2 x, (s _ _).2 y, (s _ _).2 z, id, cr, xr, xr, div_eq_div_iff (mul_ne_zero (n fun f => j ((w _ _).1 (f.trans y.symm))) (n t.2.1)) (mul_ne_zero (n j) (n t.2.1))] at this
  exact (s _ _).1 (mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (n t.1) (n t.2.1)) (n t.2.2)) (by linear_combination this))⟩
theorem AllLayersGenusZero.mv (A : At u ζ) (h : CuspidalAut.PreservesLayerAndCuspClasses κ O) (s : ThreeDistinctCuspClasses O a b c) (t : ThreeDistinctCuspClasses O a b d) {x y} (m : x ∈ O) (m' : y ∈ O) (i : κ.1.2.2 c = x • c) (j : κ.1.2.2 d = y • d) (n) :
    cr u (sb O a b n) a b c d ≠ 0 ∧ ζ n ^ (ps O a b x).appr n * cr u (CuspidalAut.mp κ (sb O a b n)) (κ.1.2.2 a) (κ.1.2.2 b) (κ.1.2.2 c) (κ.1.2.2 d) = ζ n ^ (ps O a b y).appr n * cr u (sb O a b n) a b c d := by
  have q := fun x y => A.sep _ x y (l.step n s.1)
  have z := fun {x y} (h : ¬ SameCuspClass O x y) => sub_ne_zero.2 (mt (q x y).1 (mt (.mono (coveringSubgroup_le n)) h))
  have := A.deck O a b c c n l s s x m
  have s' := s.cl ⟨x, m, rfl⟩
  have t' := t.cl ⟨y, m', rfl⟩
  refine ⟨div_ne_zero (mul_ne_zero (z t.2.1) (z s.2.2)) (mul_ne_zero (z t.2.2) (z s.2.1)), ?_⟩
  rw [show cr u (sb O a b n) a b c c = 1 from (div_eq_one_iff_eq (mul_ne_zero (z s.2.2) (z s.2.1))).2 (mul_comm _ _), mul_one] at this
  rw [← A.deck O a b c d n l s t y m', ← this, H.keepsLayer_sb l h, i, j]
  simp only [cr, xr, (q _ _).2 ((H O l).2.1.fst s.1 n (h.2 a)), (q _ _).2 ((H O l).2.1.snd s.1 n (h.2 b))]
  field_simp [z s.2.1, z s.2.2, z s'.2.1, z s'.2.2, z t'.2.2]
end ProPGrothendieck.AbsoluteGenusZero
