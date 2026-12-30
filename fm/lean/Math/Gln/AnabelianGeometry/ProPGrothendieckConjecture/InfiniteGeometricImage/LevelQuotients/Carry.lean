import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TreeOrbitStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocalToGlobal

noncomputable section
namespace ProPGrothendieck.SO.M
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open MulAction
open ProPGrothendieck.SO.V Filter Topology
section
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (T : FiniteOrbitTree p G)
theorem levelCarry_sh {A : Type} [Group A] [TopologicalSpace A] : IsSmoothPrimaryTorsion p (1 : Representation ℤ A (ZMod p)) := sh_one fun m => ⟨1, by simp⟩
theorem exists_cochain_glue_vertices {A : Subgroup G} (c : IsClosed (A : Set G)) (z : G → T.V → ZMod p) (C : G → G → ZMod p) (l : IsLocallyConstant fun x : A × T.V => z x.1 x.2) (d : ∀ g ∈ A, ∀ h ∈ A, ∀ v, z g v + z h (g⁻¹ • v) - z (g * h) v = C g h)
    (s : ∀ a ∈ A, ∀ e : T.E, a • e = e → z a (T.t e) = z a (T.o e)) : ∃ u, IsCoboundaryOn A 1 C u ∧ ∀ a ∈ A, ∀ v : T.V, a • v = v → u a = z a v := by
  have := isCompact_iff_compactSpace.1 c.isCompact
  obtain ⟨w, w1, w2⟩ := lo_core (B := A) (z := fun g e => z g (T.t e) - z g (T.o e)) levelCarry_sh ((l.comp_continuous (continuous_id.prodMap T.co.2)).sub (l.comp_continuous (continuous_id.prodMap T.co.1)))
    (funext₃ fun g h e => by
      show _ + (z h (T.t (g.1⁻¹ • e)) - z h (T.o (g.1⁻¹ • e))) - (z (g.1 * h) _ - z (g.1 * h) _) = 0
      rw [map_smul, map_smul]
      linear_combination d g g.2 h h.2 (T.t e) - d g g.2 h h.2 (T.o e)) fun e => ⟨0, fun a m => by simp [s a a.2 e m]⟩
  obtain ⟨f, f1, f2⟩ := T.sur w w1
  obtain ⟨r⟩ := T.fin.1
  have k : ∀ g ∈ A, ∀ v, z g r - (f (g⁻¹ • r) - f r) = z g v - (f (g⁻¹ • v) - f v) := fun g m => T.con (fun v => z g v - (f (g⁻¹ • v) - f v))
    ((l.comp_continuous (Continuous.prodMk_right (⟨g, m⟩ : A))).sub ((f1.comp_continuous (continuous_const_smul _)).sub f1)) (funext fun e => by
      have a : z g (T.t e) - z g (T.o e) = w (g⁻¹ • e) - w e := congrFun₂ w2 ⟨g, m⟩ e
      simp only [← f2, Pi.sub_apply, Function.comp_apply, map_smul] at a ⊢
      linear_combination a) r
  refine ⟨fun g => z g r - (f (g⁻¹ • r) - f r), ⟨(l.comp_continuous (Continuous.prodMk_left r)).sub ((f1.comp_continuous (continuous_subtype_val.inv.smul continuous_const)).sub (.const _)), fun g a h b => ?_⟩,
    fun a m v e => by simp only [k a m v, inv_smul_eq_iff.2 e.symm, sub_self, sub_zero]⟩
  have := k h b (g⁻¹ • r)
  simp only [MonoidHom.one_apply, Module.End.one_apply, mul_inv_rev, mul_smul]
  linear_combination -d g a h b r - this
def zmodCarry (a b : ZMod p) : ℤ := (a.val + b.val - (a + b).val) / p
theorem mul_zmodCarry (a b : ZMod p) : p * zmodCarry a b = a.val + b.val - (a + b).val := Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by simp))
theorem character_eq_zero_of_pow_smul_eq (n : ℕ) {A : Subgroup G} (c : IsClosed (A : Set G)) {α : G → ZMod p} (h : Z1 A 1 α) (s : ∀ a ∈ A, ∀ v : T.V, a • v = v → α a = 0) {y} (m : y ∈ A) {v : T.V} (e : y ^ p ^ n • v = v) : α y = 0 := by
  induction n generalizing A α y with
  | zero => exact s y m v (by simpa using e)
  | succ n ih =>
    by_contra o
    wlog y1 : α y = 1 generalizing α
    · exact this (α := fun g => (α y)⁻¹ * α g) ⟨h.1.comp _, fun g a k b => by simp [h.2 g a k b, mul_add]⟩ (fun a b v k => by simp [s a b v k]) (by simp [o]) (inv_mul_cancel₀ o)
    have := isCompact_iff_compactSpace.1 c.isCompact
    have p0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    have ad : ∀ g ∈ A, ∀ k ∈ A, α (g * k) = α g + α k := h.2
    have c0 : ∀ a : ZMod p, zmodCarry a 0 = 0 := fun a => by simp [zmodCarry]
    obtain ⟨w, w1, w2⟩ := lo_core (B := A) (S := T.V) (z := fun g _ => α g) levelCarry_sh (h.1.comp_continuous continuous_fst) (funext₃ fun g k _ => sub_eq_zero.2 (ad g g.2 k k.2).symm) fun v => ⟨0, fun a b => by simp [s a a.2 v b]⟩
    obtain ⟨u, u1, u2⟩ := exists_cochain_glue_vertices T c (fun g v => zmodCarry (w v) (α g)) (fun g k => zmodCarry (α g) (α k)) ((w1.comp_continuous continuous_snd).comp₂ (h.1.comp_continuous continuous_fst) fun a b => (zmodCarry a b : ZMod p))
      (fun g a k b v => by
        rw [show w (g⁻¹ • v) = w v + α g from (eq_sub_iff_add_eq'.1 (congrFun₂ w2 ⟨g, a⟩ v)).symm, ad g a k b, ← Int.cast_add, ← Int.cast_sub]
        exact congrArg _ (mul_left_cancel₀ p0 (by simp only [mul_sub, mul_add, mul_zmodCarry, add_assoc]; ring))) fun a b e k => by simp only [s a b _ (show a • T.o e = _ by rw [← map_smul, k]), c0]
    have u3 : ∀ g ∈ A, ∀ k ∈ A, (zmodCarry (α g) (α k) : ZMod p) = u g + u k - u (g * k) := u1.2
    have pw : ∀ i : ℕ, α (y ^ i) = i ∧ u (y ^ i) = i * u y - (i / p : ℕ) := fun i => i.rec ⟨by simpa using h.one, by simpa [h.one, c0] using (u3 1 (one_mem A) 1 (one_mem A)).symm⟩ fun i q => by
      have a := u3 _ (pow_mem m i) y m
      have : zmodCarry (i : ZMod p) 1 = ((i + 1) / p : ℕ) - (i / p : ℕ) := mul_left_cancel₀ p0 (by
        rw [mul_zmodCarry, ← Nat.cast_succ, ZMod.val_natCast, ZMod.val_natCast, ZMod.val_one]
        have b := Nat.div_add_mod i p
        have d := Nat.div_add_mod (i + 1) p
        generalize i / p = x, (i + 1) / p = x', i % p = z, (i + 1) % p = z' at *
        zify at b d ⊢
        linear_combination b - d)
      rw [q.1, y1, this, q.2, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at a
      rw [pow_succ, ad _ (pow_mem m i) y m, q.1, y1, Nat.cast_succ]
      exact ⟨rfl, by linear_combination a⟩
    let K : Subgroup G := ⟨⟨⟨{g ∈ A | α g = 0}, fun a b => ⟨mul_mem a.1 b.1, by rw [ad _ a.1 _ b.1, a.2, b.2, add_zero]⟩⟩, one_mem A, h.one⟩, fun {g} a => ⟨inv_mem a.1, by simpa [a.2, h.one] using (ad _ a.1 _ (inv_mem a.1)).symm⟩⟩
    have := ih (A := K) (α := u) (y := y ^ p) (by convert c.isClosedMap_subtype_val _ (h.1.isClosed_fiber 0); ext; simp [K, and_comm]) ⟨(u1.le (K' := K) fun _ a => a.1).1, fun g a k b => by
      simpa [b.2, c0, eq_comm, sub_eq_zero] using u3 g a.1 k b.1⟩ (fun a b v k => by rw [u2 a b.1 v k, b.2, c0, Int.cast_zero]) ⟨pow_mem m p, by simpa using (pw p).1⟩ (by rwa [← pow_mul, ← pow_succ'])
    simp [(pw p).2, Nat.div_self hp.out.pos] at this
omit hp [IsTopologicalGroup G] in
theorem isLocallyConstant_orbit_mk : IsLocallyConstant (Quotient.mk'' : T.V → orbitRel.Quotient G T.V) := fun s => by
  have := T.fin.2.1
  rw [← isClosed_compl_iff, ← Set.preimage_compl, ← Set.biUnion_preimage_singleton]
  refine (Set.toFinite _).isClosed_biUnion fun x _ => x.inductionOn' fun v => ?_
  convert (isCompact_range (continuous_id.smul continuous_const : Continuous fun g : G => g • v)).isClosed using 1
  exact Set.ext fun w => Quotient.eq''
variable {Y : Type} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [T2Space Y] {φ : G →* Y} {J : Set G} {W : Subgroup Y} (pr : AbsoluteGrothendieck.SecondMomentDistributions.ProP p G) (c : Continuous φ) (su : Function.Surjective φ) (ke : φ.ker = primeSetResidualKernel {p} J)
omit hp [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace Y] [IsTopologicalGroup Y] [T2Space Y] in
include ke in
theorem character_eq_one_of_mem {g} (m : g ∈ J) : φ g = 1 := ke.ge (Subgroup.mem_sInf.2 fun _ h => h.2.2.2 m)
include pr c su ke
omit [IsTopologicalGroup Y] in
theorem exists_isLocallyConstant_factor {u : G → ZMod p} (l : IsLocallyConstant u) (h : ∀ g ∈ J, ∀ a b, u (a * g * b) = u (a * b)) : ∃ f, IsLocallyConstant f ∧ ∀ g, u g = f (φ g) := by
  let N : Subgroup G := ⟨⟨⟨{g | ∀ a b, u (a * g * b) = u (a * b)}, fun {x y} i j a b => by rw [← mul_assoc, j, i]⟩, by simp⟩, fun {x} i a b => by rw [← i, inv_mul_cancel_right]⟩
  have o : IsOpen (N : Set G) := by
    convert (isLocallyConstant_of_uncurry (f := fun g (x : G × G) => u (x.1 * g * x.2)) (l.comp_continuous (by fun_prop))).isOpen_fiber fun x => u (x.1 * x.2) using 1
    exact Set.ext fun g => by simp [N, funext_iff]
  have n : N.Normal := ⟨fun x i g a b => by simpa [mul_assoc] using i (a * g) (g⁻¹ * b)⟩
  have le : φ.ker ≤ N := ke ▸ sInf_le ⟨n, o, fun q a b => (pr N o n).elim fun e k => (Nat.prime_dvd_prime_iff_eq a hp.out).1 (a.dvd_of_dvd_pow (k ▸ b)), h⟩
  obtain ⟨s, k⟩ := su.hasRightInverse
  have e : ∀ g, u g = u (s (φ g)) := fun g => by simpa using (le (x := g⁻¹ * s (φ g)) (by simp [k _]) g 1).symm
  exact ⟨u ∘ s, fun x => (c.isClosedMap.isQuotientMap c su).isOpen_preimage.1 (by convert l x using 1; exact Set.ext fun g => by simp [← e]), e⟩
variable (hJ : ∀ y ∈ J, ∃ (n : ℕ) (v : T.V), y ^ p ^ n • v = v) (hE : ∀ (e : T.E) g, g • e = e → φ g ∈ W)
include hJ hE
omit [IsTopologicalGroup Y] in
theorem exists_db_eq_on_stabilizers (z : G → T.V → ZMod p) (ω : Y → Y → ZMod p) (l : IsLocallyConstant z.uncurry) (d : ∀ g h v, z g v + z h (g⁻¹ • v) - z (g * h) v = ω (φ g) (φ h)) (o : ∀ x, ω x 1 = ω 1 1)
    (s : ∀ a v, a • v = v → φ a ∈ W → z a v = ω 1 1) : ∃ f, IsCoboundaryOn ⊤ 1 ω f ∧ ∀ a v, a • v = v → f (φ a) = z a v := by
  obtain ⟨u, u1, u2⟩ := exists_cochain_glue_vertices T (A := ⊤) isClosed_univ z _ (l.comp_continuous (continuous_subtype_val.prodMap continuous_id)) (fun g _ h _ => d g h)
    fun a _ e k => (s a _ (by rw [← map_smul, k]) (hE e a k)).trans (s a _ (by rw [← map_smul, k]) (hE e a k)).symm
  obtain ⟨u1, u3⟩ : _ ∧ ∀ g h, ω (φ g) (φ h) = u g + u h - u (g * h) := isCoboundaryOn_top_iff.1 u1
  obtain ⟨f, f1, f2⟩ := exists_isLocallyConstant_factor pr c su ke u1 fun g m a b => by
    obtain ⟨n, v, e⟩ := hJ g m
    have := character_eq_zero_of_pow_smul_eq T n (A := φ.ker) (isClosed_singleton.preimage c) (α := fun g => u g - ω 1 1) ⟨(u1.comp_continuous continuous_subtype_val).sub (.const _), fun x _ y j => by
      have := u3 x y
      rw [j, o] at this
      show _ = _ + (u y - _)
      linear_combination this⟩ (fun a b v k => sub_eq_zero.2 ((u2 a trivial v k).trans (s a v k (b ▸ one_mem W)))) (character_eq_one_of_mem ke m) e
    have x := u3 a g
    have y := u3 (a * g) b
    rw [map_mul, character_eq_one_of_mem ke m, mul_one] at y
    rw [character_eq_one_of_mem ke m, o] at x
    linear_combination x + y - u3 a b + this
  exact ⟨f, isCoboundaryOn_top_iff.2 ⟨f1, su.forall₂.2 fun g h => by rw [← map_mul, ← f2, ← f2, ← f2]; exact u3 g h⟩, fun a v k => (f2 a).symm.trans (u2 a trivial v k)⟩
def ewO (J : Set G) (v : T.V) : Prop := ∀ β : G → ZMod p, Z1 ⊤ 1 β → (∀ g ∈ J, β g = 0) → (∀ a, a • v = v → β a = 0) → β = 0
omit pr c su ke hJ hE [IsTopologicalGroup Y] [T2Space Y] in
theorem exists_open_kernel_index_prime {f : Y → ZMod p} (h : Z1 ⊤ 1 f) (n : f ≠ 0) : ∃ M : Subgroup Y, (∀ x, x ∈ M ↔ f x = 0) ∧ IsOpen (M : Set Y) ∧ M.index = p ∧ Function.Surjective f := by
  obtain ⟨l, a⟩ := z1_top.1 h
  let χ : Y →* Multiplicative (ZMod p) := .mk' f a
  have : Fact (Nat.card (Multiplicative (ZMod p))).Prime := ⟨by simpa using hp.out⟩
  have r := χ.range.eq_bot_or_eq_top_of_prime_card.resolve_left fun e => n (funext fun x => e.le ⟨x, rfl⟩)
  exact ⟨χ.ker, fun _ => .rfl, l.isOpen_fiber 0, by simp [Subgroup.index_ker, r], MonoidHom.range_eq_top.1 r⟩
variable (nW : W.Normal) (om : ClassDyingOnMaximalSubgroups p W)
include om
omit [IsTopologicalGroup Y] in
theorem mem_orbit_of_ewO {α : Y → ZMod p} (h : Z1 ⊤ 1 α) (n : α ≠ 0) {v v'} (a : ewO T J v) (b : ewO T J v') : v ∈ orbit G v' := by_contra fun o => by
  classical
  obtain ⟨M, m1, m2, m3, -⟩ := exists_open_kernel_index_prime h n
  obtain ⟨_, -, -, -, -, k⟩ := om
  obtain ⟨l, ad⟩ : _ ∧ ∀ g h, α (g * h) = α g + α h := z1_top.1 h
  obtain ⟨f, f1, f2⟩ := exists_db_eq_on_stabilizers T pr c su ke hJ hE (fun g w => if (Quotient.mk'' w : orbitRel.Quotient G T.V) = Quotient.mk'' v then α (φ g) else 0) 0
    (((isLocallyConstant_orbit_mk T).comp_continuous continuous_snd).comp₂ (l.comp_continuous (c.comp continuous_fst)) fun x y => if x = Quotient.mk'' v then y else 0)
    (fun g h w => by rw [show (Quotient.mk'' (g⁻¹ • w) : orbitRel.Quotient G T.V) = Quotient.mk'' w from Quotient.sound' ⟨_, rfl⟩, map_mul, ad]; split_ifs <;> simp) (fun _ => rfl)
    fun g w _ m => by simp [(m1 _).1 ((k M m2 m3).1 m)]
  obtain ⟨f1, f3⟩ : _ ∧ ∀ g h, 0 = f g + f h - f (g * h) := isCoboundaryOn_top_iff.1 f1
  have := b (f ∘ φ) (z1_top.2 ⟨f1.comp_continuous c, fun g h => (congrArg f (map_mul φ g h)).trans (sub_eq_zero.1 (f3 _ _).symm).symm⟩) (fun g m => by simpa [character_eq_one_of_mem ke m] using (f3 1 1).symm)
    fun g e => (f2 g v' e).trans (if_neg fun q => o (Quotient.exact' q.symm))
  exact n (su.injective_comp_right (a (α ∘ φ) (z1_top.2 ⟨l.comp_continuous c, fun g h => (congrArg α (map_mul φ g h)).trans (ad _ _)⟩) (fun g m => (congrArg α (character_eq_one_of_mem ke m)).trans h.one)
    fun g e => ((f2 g v e).trans (if_pos rfl)).symm.trans (congrFun this g)))
include nW
theorem levelCarry_on : ∃ v, ewO T J v := by
  by_contra! H
  obtain ⟨ω, ⟨z1, z2⟩, c1, c2, n, k⟩ := om
  replace z2 : ∀ g h k, ω h k + ω g (h * k) = ω (g * h) k + ω g h := z2
  have o1 : ∀ x, ω x 1 = ω 1 1 := fun x => by simpa [eq_comm] using z2 x 1 1
  have o2 : ∀ x, ω 1 x = ω 1 1 := fun x => by simpa using z2 1 1 x
  have : ∀ r : orbitRel.Quotient G T.V, ∃ (f u : Y → ZMod p) (s : ZMod p → Y), IsLocallyConstant f ∧ IsLocallyConstant u ∧ (∀ g h, f (g * h) = f g + f h) ∧ (∀ a, f (s a) = a) ∧ (∀ w ∈ W, u w = ω 1 1) ∧
      (∀ g h, f g = 0 → f h = 0 → ω g h = u g + u h - u (g * h)) ∧ ∀ a v, Quotient.mk'' v = r → a • v = v → f (φ a) = 0 := fun r => r.inductionOn' fun r => by
    obtain ⟨β, b1, b2, b3, b4⟩ : ∃ β : G → ZMod p, Z1 ⊤ 1 β ∧ (∀ g ∈ J, β g = 0) ∧ (∀ a, a • r = r → β a = 0) ∧ β ≠ 0 := by simpa only [ewO, not_forall, exists_prop] using H r
    obtain ⟨l, ad⟩ : _ ∧ ∀ g h, β (g * h) = β g + β h := z1_top.1 b1
    obtain ⟨f, f1, f2⟩ := exists_isLocallyConstant_factor pr c su ke l fun g m a b => by simp [ad, b2 g m]
    have f3 : ∀ g h, f (g * h) = f g + f h := su.forall₂.2 fun g h => by rw [← map_mul, ← f2, ← f2, ← f2, ad]
    obtain ⟨M, m1, m2, m3, m4⟩ := exists_open_kernel_index_prime (z1_top.2 ⟨f1, f3⟩) fun e => b4 (funext fun g => (f2 g).trans (congrFun e _))
    obtain ⟨le, u, u1, u2, u3⟩ := k M m2 m3
    obtain ⟨s, hs⟩ := m4.hasRightInverse
    refine ⟨f, Set.indicator M u, s, f1, (IsLocallyConstant.iff_continuous _).2 (continuousOn_univ.1 (Set.union_compl_self (M : Set Y) ▸ (continuousOn_union_iff_of_isOpen m2 (M.isClosed_of_isOpen m2).isOpen_compl).2
      ⟨(continuousOn_iff_continuous_domRestrict.2 u2.continuous).congr fun _ m => Set.indicator_of_mem m u, continuousOn_const.congr fun _ m => Set.indicator_of_notMem m u⟩)), f3, hs, fun w m => ?_, fun g h a b => ?_, fun a v e q => ?_⟩
    · rw [Set.indicator_of_mem (le m), ← one_mul w, u1 1 w m]; simpa using (u3 1 (one_mem M) 1 (one_mem M)).symm
    · rw [← m1] at a b
      rw [Set.indicator_of_mem a, Set.indicator_of_mem b, Set.indicator_of_mem (mul_mem a b)]; exact u3 g a h b
    · obtain ⟨g, rfl⟩ := Quotient.exact' e
      have := ad g (g⁻¹ * a * g)
      rw [b3 (g⁻¹ * a * g) (by rw [mul_smul, mul_smul, q, inv_smul_smul]), mul_assoc, mul_inv_cancel_left, ad] at this
      rw [← f2]; linear_combination this
  choose f u s f1 u1 f2 s1 u2 u3 f3 using this
  let π : T.V → orbitRel.Quotient G T.V := Quotient.mk''
  have π1 : ∀ (g : G) v, π (g • v) = π v := fun g v => Quotient.sound' ⟨_, rfl⟩
  have lc : ∀ {X : Type} [TopologicalSpace X] {F : _ → Y → ZMod p} {a : X → T.V} {b : X → Y}, (∀ r, IsLocallyConstant (F r)) → Continuous a → Continuous b → IsLocallyConstant fun x => F (π (a x)) (b x) :=
    fun {X} _ {F a b} h i j => (isLocallyConstant_uncurry_of_apply ((isLocallyConstant_orbit_mk T).comp F) fun v => h _).comp_continuous (i.prodMk j)
  obtain ⟨w, w1, w2⟩ := lo_core (z := fun g v => f (π v) (φ g)) levelCarry_sh (lc f1 continuous_snd (c.comp continuous_fst)) (funext₃ fun g h v => by simp [d1, π1, f2]) fun v => ⟨0, fun a m => by simpa using f3 _ a v rfl m⟩
  let σ v := s (π v) (-w v)
  have σ1 : Continuous σ := ((isLocallyConstant_orbit_mk T).comp₂ w1 fun r a => s r (-a)).continuous
  have σ2 : ∀ g v, f (π v) ((σ v)⁻¹ * φ g * σ (g⁻¹ • v)) = 0 := fun g v => by
    have := f2 (π v) (σ v) ((σ v)⁻¹ * φ g * σ (g⁻¹ • v))
    rw [mul_assoc, mul_inv_cancel_left, f2, ← mul_assoc] at this
    simp only [σ, π1, s1] at this ⊢
    have q : f (π v) (φ g) = w (g⁻¹ • v) - w v := congrFun₂ w2 g v
    linear_combination q - this
  have σ3 : Continuous fun x : G × T.V => (σ x.2)⁻¹ * φ x.1 * σ (x.1⁻¹ • x.2) := by fun_prop
  obtain ⟨F, h, -⟩ := exists_db_eq_on_stabilizers T pr c su ke hJ hE (fun g v => u (π v) ((σ v)⁻¹ * φ g * σ (g⁻¹ • v)) + ω (φ g) (σ (g⁻¹ • v)) - ω (σ v) ((σ v)⁻¹ * φ g * σ (g⁻¹ • v))) ω
    (((lc u1 continuous_snd σ3).add (z1.comp_continuous (f := fun x : G × T.V => (φ x.1, σ (x.1⁻¹ • x.2))) (by fun_prop))).sub (z1.comp_continuous ((σ1.comp continuous_snd).prodMk σ3))) (fun g h v => by
      have D := u3 _ _ _ (σ2 g v) (π1 g⁻¹ v ▸ σ2 h (g⁻¹ • v))
      rw [π1, mul_inv_rev, mul_smul, map_mul]
      generalize σ (h⁻¹ • g⁻¹ • v) = z, σ (g⁻¹ • v) = y, σ v = x, φ g = a, φ h = b at D ⊢
      have I1 := z2 a b z
      have I2 := z2 a y (y⁻¹ * b * z)
      have I3 := z2 x (x⁻¹ * a * y) (y⁻¹ * b * z)
      simp only [mul_assoc, mul_inv_cancel_left] at D I2 I3 ⊢
      linear_combination I1 - I2 + I3 - D) o1 fun a v e m => by
      have := nW.conj_mem' _ m (σ v)
      rw [inv_smul_eq_iff.2 e.symm, u2 _ _ this, show ω (φ a) = ω 1 by simpa using c1 1 _ m, show ω (σ v) _ = ω (σ v) 1 by simpa only [one_mul] using c2 _ 1 _ this, o1 (σ v), o2 (σ v), add_sub_cancel_right]
  exact n F h
end
theorem finite_orbitRel_quotient_of_finite_index {B S : Type} [Group B] [MulAction B S] (U : Subgroup B) [Finite (B ⧸ U)] (h : Finite (orbitRel.Quotient B S)) : Finite (orbitRel.Quotient U S) :=
  .of_surjective (fun x : (B ⧸ U) × orbitRel.Quotient B S => Quotient.mk'' (x.1.out⁻¹ • x.2.out)) fun r => r.inductionOn' fun v => by
    obtain ⟨g, e⟩ := Quotient.mk_out' (s₁ := orbitRel B S) v
    obtain ⟨u, k⟩ := QuotientGroup.mk_out_eq_mul U g
    exact ⟨(g, Quotient.mk'' v), Quotient.sound' ⟨u⁻¹, by simp only [k, ← e, mul_inv_rev, mul_smul, inv_smul_smul]; rfl⟩⟩
theorem edgeGroupNotDeep_holds : EdgeGroupNotDeep := by
  intro p hp M l W T fr nW om hJ hE
  have := l.O.toSubgroup.quotient_finite_of_isOpen l.O.isOpen
  have : MeasureValuedCocycles.Pf M.Q := {}
  have := profinite_of_isClosed₃ (U := l.O.toSubgroup) l.O.isClosed
  let T' : FiniteOrbitTree p l.O.toSubgroup := { V := T.V, E := T.E, o := ⟨T.o, fun g => map_smul T.o g.1⟩, t := ⟨T.t, fun g => map_smul T.t g.1⟩, co := T.co, fin := ⟨T.fin.1, finite_orbitRel_quotient_of_finite_index _ T.fin.2.1, finite_orbitRel_quotient_of_finite_index _ T.fin.2.2⟩, con := T.con, sur := T.sur }
  have j : ∀ y ∈ (Subtype.val ⁻¹' ⋃₀ MarkedSurfaceGroups.In M.x : Set l.O.toSubgroup), ∃ (n : ℕ) (v : T'.V), y ^ p ^ n • v = v := by
    obtain ⟨v⟩ := T.fin.1
    rintro y ⟨_, rfl | ⟨c, q, rfl⟩, m⟩
    exacts [⟨0, v, by simp [show y = 1 from Subtype.ext m]⟩, (hJ y ⟨c, q, m⟩).imp fun n k => ⟨v, k.1 v⟩]
  obtain ⟨v, o⟩ := levelCarry_on T' (pro_sub M.pro _) l.con l.sur l.ker j hE nW om
  obtain ⟨α, ⟨a1, a2, -⟩, -⟩ := l.Y.sf.2.2 (Multiplicative (ZMod p)) (.of_card (n := 1) (by simp)) (fun _ => .ofAdd 1) 1 (by simp [ProPGrothendieck.rel])
  have tr : ∀ g : M.Q, v ∈ orbit l.O.toSubgroup (g • v) := fun g => mem_orbit_of_ewO T' (pro_sub M.pro _) l.con l.sur l.ker j hE om (α := α) (z1_top.2 ⟨a1, α.map_mul⟩)
    (fun e => one_ne_zero (α := ZMod p) ((congrFun a2 ⟨0, two_pos.trans_le l.Y.sf.1⟩).symm.trans (congrFun e _))) o fun β b1 b2 b3 => (MulAut.conjNormal g).surjective.injective_comp_right
      (o _ (z1_top.2 ⟨(z1_top.1 b1).1.comp_continuous (Continuous.subtype_mk (show Continuous fun x : l.O.toSubgroup => g * x * g⁻¹ by fun_prop) _), fun x y => (congrArg β (map_mul _ x y)).trans ((z1_top.1 b1).2 _ _)⟩)
        (fun y m => b2 _ (by
          obtain ⟨_, rfl | ⟨c, q, rfl⟩, m⟩ := m
          · exact ⟨_, .inl rfl, by simpa using m⟩
          exact ⟨_, .inr ⟨c, g * q, rfl⟩, Subgroup.topologicalClosure_minimal _ (t := (Cyc (g * q * M.x c * (g * q)⁻¹)).comap (MulAut.conj g).toMonoidHom) (Subgroup.zpowers_le.2 (subset_closure ⟨1, by simp [mul_assoc]⟩))
            ((Subgroup.isClosed_topologicalClosure _).preimage (show Continuous fun y => g * y * g⁻¹ by fun_prop)) m⟩)) fun a e => b3 _ (show (g * a * g⁻¹) • g • v = g • v by rw [mul_smul, inv_smul_smul, mul_smul]; exact congrArg _ e))
  refine ⟨v, fun g => by_contra fun n => ?_⟩
  obtain ⟨N, n1, _, n2⟩ := exists_open_normal_subset₂ (W := {x | (g * x⁻¹) • (show T.V from v) ≠ v}) (isOpen_ne_fun (by fun_prop) continuous_const) (by simpa using n)
  obtain ⟨s, a, x, b, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 ((fr (stabilizer M.Q (show T.V from v) ⊔ N) (Subgroup.isOpen_mono le_sup_right n1) (eq_top_iff.2 fun h _ => (tr h).elim fun u e =>
    (mul_mem_cancel_left (Subgroup.mem_sup_right u.2)).1 (Subgroup.mem_sup_left (Subgroup.mem_sup_left ((mul_smul _ _ _).trans e))))).ge (Subgroup.mem_top g))
  exact n2 b (by simpa using a)
end ProPGrothendieck.SO.M
