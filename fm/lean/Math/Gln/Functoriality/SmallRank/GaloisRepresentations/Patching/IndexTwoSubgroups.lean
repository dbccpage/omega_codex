import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FromSplitPrimes
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL AutomorphicRepresentationsGL.GaloisRepresentationBasics
noncomputable section
namespace UnitaryTraceFormula.GaloisRepresentationPatching
variable {E : Type} [Field E] {n a : ℕ} {S K : Subgroup G} {V : Rep n E}
structure I2 (S K : Subgroup G) : Prop where
  le : K ≤ S
  ex : ∃ s ∈ S, s ∉ K
  mul : ∀ a ∈ S, ∀ b ∈ S, (a * b ∈ K ↔ (a ∈ K ↔ b ∈ K))
lemma i2_of (h : K ≤ S) (e : K.relIndex S = 2) : I2 S K := by
  refine ⟨h, ?_, fun a ha b hb => Subgroup.mul_mem_iff_of_index_two (H := K.subgroupOf S) e (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)⟩
  by_contra c
  push Not at c
  rw [Subgroup.relIndex_eq_one.2 c] at e
  omega
lemma I2.cj (h : I2 S K) {g u} (hg : g ∈ S) (hu : u ∈ K) : g * u * g⁻¹ ∈ K := by
  rw [h.mul _ (mul_mem hg (h.le hu)) _ (inv_mem hg), h.mul _ hg _ (h.le hu)]; simp [hu]
def Tw (S K : Subgroup G) (V : Rep n E) : Prop := ∃ T : Mat n E, T ≠ 0 ∧ (∀ g ∈ K, (V g).val * T = T * (V g).val) ∧
  ∀ g ∈ S, g ∉ K → (V g).val * T = -(T * (V g).val)
def I2.η (E : Type) [Field E] (h : I2 S K) : S →* E where
  toFun g := if g.1 ∈ K then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    have := h.mul a a.2 b b.2
    by_cases x : a.1 ∈ K <;> by_cases y : b.1 ∈ K <;> simp [this, x, y]
lemma fin_tw [CharZero E] (S : Subgroup G) (V : Rep n E) : {K | I2 S K ∧ Tw S K V}.Finite := by
  let ι := {K | I2 S K ∧ Tw S K V}
  let η : ι → S →* E := fun K => K.2.1.η E
  have ne : (-1 : E) ≠ 1 := by norm_num
  have inj : Function.Injective η := fun K K' e => Subtype.ext <| Subgroup.ext fun g => by
    by_cases hg : g ∈ S
    · have : (if g ∈ K.1 then (1 : E) else -1) = if g ∈ K'.1 then 1 else -1 := DFunLike.congr_fun e ⟨g, hg⟩
      by_cases x : g ∈ K.1 <;> by_cases y : g ∈ K'.1 <;> simp [x, y, ne, ne.symm] at this ⊢
    · exact ⟨fun x => absurd (K.2.1.le x) hg, fun x => absurd (K'.2.1.le x) hg⟩
  choose T t0 t1 t2 using fun K : ι => K.2.2
  have c : ∀ i (g : S), (V g).val * T i * (V g)⁻¹.val = η i g • T i := fun i g => by
    show _ = (if g.1 ∈ i.1 then (1 : E) else -1) • T i
    split_ifs with x
    · rw [t1 i g x]; simp [mul_assoc]
    · rw [t2 i g g.2 x]; simp [mul_assoc]
  have li : LinearIndependent E T := linearIndependent_iff'.2 fun s a h i hi => by
    by_contra a0
    refine t0 i (Matrix.ext fun p q => ?_)
    have := linearIndependent_iff'.1 ((linearIndependent_monoidHom S E).comp η inj) s (fun i => a i * T i p q)
      (funext fun g => by
        have := congrArg (fun M => ((V g).val * M * (V g)⁻¹.val) p q) h
        simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, c, Matrix.sum_apply] at this
        simp only [Finset.sum_apply, Function.comp, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        simp only [mul_zero, zero_mul, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul] at this
        rw [← this]
        exact Finset.sum_congr rfl fun _ _ => by ring) i hi
    simpa [a0] using this
  exact li.finite
lemma stab_up (h : I2 S K) (hV : IsHom S V) (c : IsCompletelyReducibleOn K V) (t : ¬ Tw S K V) {U} (hU : IsInvariantSubmodule₂ K V U) : IsInvariantSubmodule₂ S V U := by
  obtain ⟨W, w, c⟩ := c U hU
  let e : Mat n E := LinearMap.toMatrix' (U.projection W c)
  have ev : ∀ v, e *ᵥ v = U.projection W c v := fun v => LinearMap.toMatrix'_mulVec _ _
  have pc : ∀ u ∈ K, (V u).val * e = e * (V u).val := fun u hu => ext_mv fun v => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (c.2.eq_top ▸ Submodule.mem_top : v ∈ U ⊔ W)
    simp [← Matrix.mulVec_mulVec, ev, Matrix.mulVec_add, Submodule.projection_apply_of_mem_left c ha,
      Submodule.projection_apply_of_mem_right c hb,
      Submodule.projection_apply_of_mem_left c (hU u hu a ha), Submodule.projection_apply_of_mem_right c (w u hu b hb)]
  intro s hs v hv
  by_cases x : s ∈ K
  · exact hU s x v hv
  have m : ∀ a ∈ S, ∀ b ∈ S, (V (a * b)).val = (V a).val * (V b).val := fun a ha b hb => by rw [hV a ha b hb]; rfl
  have i1 : (V s).val * (V s⁻¹).val = 1 := by rw [hV.inv hs]; simp
  have i2 : (V s⁻¹).val * (V s).val = 1 := by rw [hV.inv hs]; simp
  have hs' := inv_mem hs
  have z : e - (V s).val * e * (V s⁻¹).val = 0 := by
    by_contra z
    refine t ⟨_, z, fun g hg => ?_, fun g hg y => ?_⟩
    · have := pc _ (h.cj hs' hg)
      rw [inv_inv, m _ (mul_mem hs' (h.le hg)) _ hs, m _ hs' _ (h.le hg)] at this
      have := congrArg (fun M => (V s).val * M * (V s⁻¹).val) this
      simp only [← mul_assoc, i1, one_mul] at this
      rw [mul_sub, sub_mul, pc g hg, ← mul_assoc, ← mul_assoc, this, mul_assoc _ (V s).val, i1, mul_one]
    · have p1 := pc (s⁻¹ * g) ((h.mul _ hs' _ hg).2 (by simp [x, y]))
      have p2 := pc (g * s) ((h.mul _ hg _ hs).2 (by simp [x, y]))
      rw [m _ hs' _ hg] at p1
      rw [m _ hg _ hs] at p2
      have := congrArg (fun M => (V s).val * M) p1
      simp only [← mul_assoc, i1, one_mul] at this
      rw [mul_sub, sub_mul, this, ← mul_assoc, ← mul_assoc, p2]
      simp only [mul_assoc, i1, mul_one, neg_sub]
  have z' : (V s).val * e = e * (V s).val := by
    conv_rhs => rw [sub_eq_zero.1 z, mul_assoc, i2, mul_one]
  have : (V s).val *ᵥ v = e *ᵥ ((V s).val *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, ← z', ← Matrix.mulVec_mulVec, ev, Submodule.projection_apply_of_mem_left c hv]
  rw [this, ev]
  exact Submodule.projection_apply_mem c _
lemma fin_tr [CharZero E] {H : Type} [Group H] (ρ : H →* Mat n E) : {t | ∃ (a : ℕ) (σ : H →* Mat a E)
    (R : Matrix (Fin a) (Fin n) E) (I : Matrix (Fin n) (Fin a) E), R * I = 1 ∧ (∀ g, ρ g * I = I * σ g) ∧ t = trc σ}.Finite := by
  obtain ⟨M, m1, m2, -⟩ := IsCharacterWithCoeffsIn.dec (A := ⊤) n _ ⟨ρ, fun _ _ => trivial, rfl⟩
  refine (M.powerset.finite_toSet.image Multiset.sum).subset ?_
  rintro _ ⟨a, σ, R, I, h1, h2, rfl⟩
  have st : ∀ g, Stab (ρ g) (LinearMap.range I.mulVecLin) := fun g => by
    rintro _ ⟨v, rfl⟩
    exact ⟨σ g *ᵥ v, by simp [h2]⟩
  obtain ⟨a', b, ρ₁, ρ₂, R', I', -, -, k1, k2, k3, k4, -⟩ := split ρ _ st
  have e : trc ρ₁ = trc σ := funext fun g => by
    rw [trc, k3, ← trOn_eq k1 (k2 ▸ st g), k2, trOn_eq h1 (st g), Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1,
      Matrix.one_mul, trc]
  obtain ⟨A, a1, a2, -⟩ := IsCharacterWithCoeffsIn.dec (A := ⊤) a' _ ⟨ρ₁, fun _ _ => trivial, rfl⟩
  obtain ⟨B, b1, b2, -⟩ := IsCharacterWithCoeffsIn.dec (A := ⊤) b _ ⟨ρ₂, fun _ _ => trivial, rfl⟩
  have := multiset_eq_of_sum_irreducible_eq (M := A + B) (M' := M)
    (fun x hx => (Multiset.mem_add.1 hx).elim (fun h => (a1 x h).mem_irreducibleCharacters) fun h => (b1 x h).mem_irreducibleCharacters)
    (fun x hx => (m1 x hx).mem_irreducibleCharacters) (by simp [a2, b2, m2, k4])
  exact ⟨A, Multiset.mem_powerset.2 (this ▸ Multiset.le_add_right _ _), a2.trans e⟩
lemma step {r : Rep a E} (c : IsCompletelyReducibleOn K r) {J : Matrix (Fin n) (Fin a) E} (h : ∀ g ∈ K, (V g).val * J = J * (r g).val)
    {U} (hU : IsInvariantSubmodule₂ K V U) : ∃ C, IsInvariantSubmodule₂ K V C ∧ Disjoint U C ∧ ∀ v, J *ᵥ v ∈ U ⊔ C := by
  obtain ⟨W, w1, w2⟩ := c (U.comap J.mulVecLin) fun g hg v hv => by
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← h g hg, ← Matrix.mulVec_mulVec]; exact hU g hg _ hv
  refine ⟨W.map J.mulVecLin, fun g hg => ?_, Submodule.disjoint_def.2 ?_, fun v => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, w1 g hg v hv, by simp [h g hg]⟩
  · rintro _ hu ⟨v, hv, rfl⟩
    rw [Submodule.disjoint_def.1 w2.1 v hu hv, map_zero]
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (w2.2.eq_top ▸ Submodule.mem_top : v ∈ _ ⊔ W)
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem_sup ha ⟨b, hb, rfl⟩
lemma cp_of_direct_sum {r r' : Rep a E} (c : IsCompletelyReducibleOn K r) (c' : IsCompletelyReducibleOn K r') {J J' : Matrix (Fin n) (Fin a) E}
    (h : ∀ g ∈ K, (V g).val * J = J * (r g).val) (h' : ∀ g ∈ K, (V g).val * J' = J' * (r' g).val)
    {P P' : Matrix (Fin a) (Fin n) E} (e : J * P + J' * P' = 1) : IsCompletelyReducibleOn K V := fun U hU => by
  obtain ⟨C, c1, c2, c3⟩ := step c h hU
  obtain ⟨D, d1, d2, d3⟩ := step c' h' (hU.sup c1)
  refine ⟨C ⊔ D, c1.sup d1, c2.disjoint_sup_right_of_disjoint_sup_left d2, codisjoint_iff.2 (eq_top_iff.2 fun v _ => ?_)⟩
  rw [← sup_assoc, ← Matrix.one_mulVec v, ← e, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact add_mem (Submodule.mem_sup_left (c3 _)) (d3 _)
lemma pigeon {α β : Type} (t : Finset α → β) (h : (Set.range t).Finite) : ∃ B₀, ∀ P, ∃ B, P ∈ B ∧ t B = t B₀ := by
  by_contra c
  push Not at c
  have : ∀ y : Set.range t, ∃ P, ∀ B, P ∈ B → t B ≠ y := fun ⟨_, B₀, rfl⟩ => c B₀
  choose P hP using this
  have := h.fintype
  exact hP ⟨_, Finset.univ.image P, rfl⟩ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) rfl
end UnitaryTraceFormula.GaloisRepresentationPatching
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL AutomorphicRepresentationsGL.GaloisRepresentationBasics Matrix
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryTraceFormula.GaloisRepresentationPatching
variable {E : Type} [Field E] {n : ℕ} {S K K' : Subgroup G} {r r' : Rep n E} {s : G}
def z0 (K : Subgroup G) (r : Rep n E) (g : G) : Mat n E := if g ∈ K then (r g).val else 0
lemma z0_of {g} (h : g ∈ K) : z0 K r g = (r g).val := if_pos h
lemma z0_not {g} (h : g ∉ K) : z0 K r g = 0 := if_neg h
lemma vm (hr : IsHom K r) {a b} (ha : a ∈ K) (hb : b ∈ K) : (r (a * b)).val = (r a).val * (r b).val := by
  rw [hr a ha b hb]; rfl
lemma z0_mul (h : I2 S K) (hr : IsHom K r) (hs : s ∈ S) (ns : s ∉ K) {x y} (hx : x ∈ S) (hy : y ∈ S) :
    z0 K r (x * y) = z0 K r x * z0 K r y + z0 K r (x * s⁻¹) * z0 K r (s * y) := by
  have a := h.mul x hx y hy
  have b := h.mul x hx _ (inv_mem hs)
  have c := h.mul s hs y hy
  by_cases p : x ∈ K <;> by_cases q : y ∈ K <;> simp only [p, q, ns, inv_mem_iff, iff_true, iff_false, true_iff,
    false_iff, not_true, not_false_iff] at a b c
  · rw [z0_of a, z0_of p, z0_of q, z0_not b, vm hr p q]; simp
  · rw [z0_not a, z0_not q, z0_not b]; simp
  · rw [z0_not a, z0_not p, z0_not c]; simp
  · rw [z0_of a, z0_not p, z0_of b, z0_of c, ← vm hr b c]; simp [mul_assoc]
def ee (n : ℕ) : Fin (n + n) ≃ Fin n ⊕ Fin n := finSumFinEquiv.symm
def iM (K : Subgroup G) (r : Rep n E) (s g : G) : Mat (n + n) E :=
  (fromBlocks (z0 K r g) (z0 K r (g * s⁻¹)) (z0 K r (s * g)) (z0 K r (s * g * s⁻¹))).submatrix (ee n) (ee n)
def rw2 (X Y : Mat n E) : Matrix (Fin (n + n)) (Fin n) E := (fromRows X Y).submatrix (ee n) id
def cl2 (X Y : Mat n E) : Matrix (Fin n) (Fin (n + n)) E := (fromCols X Y).submatrix id (ee n)
lemma iM_rw (g : G) (X Y : Mat n E) : iM K r s g * rw2 X Y =
    rw2 (z0 K r g * X + z0 K r (g * s⁻¹) * Y) (z0 K r (s * g) * X + z0 K r (s * g * s⁻¹) * Y) := by
  rw [iM, rw2, submatrix_mul_equiv, fromBlocks_mul_fromRows]; rfl
lemma rw_mul (X Y Z : Mat n E) : rw2 X Y * Z = rw2 (X * Z) (Y * Z) := by
  rw [rw2, rw2, ← fromRows_mul]; rfl
lemma cl_rw (X Y Z W : Mat n E) : cl2 X Y * rw2 Z W = X * Z + Y * W := by
  rw [cl2, rw2, submatrix_mul_equiv, fromCols_mul_fromRows]; rfl
lemma rw_cl : rw2 (1 : Mat n E) 0 * cl2 (1 : Mat n E) 0 + rw2 (0 : Mat n E) 1 * cl2 (0 : Mat n E) 1 = 1 := by
  have : ∀ X Y Z W : Mat n E, rw2 X Y * cl2 Z W = (fromRows X Y * fromCols Z W).submatrix (ee n) (ee n) :=
    fun _ _ _ _ => rfl
  rw [this, this, fromRows_mul_fromCols, fromRows_mul_fromCols, ← submatrix_one_equiv (ee n), ← fromBlocks_one]
  ext i j
  simp only [Matrix.add_apply, submatrix_apply]
  rcases ee n i with a | a <;> rcases ee n j with b | b <;> simp
lemma iM_mul (h : I2 S K) (hr : IsHom K r) (hs : s ∈ S) (ns : s ∉ K) : IsHom S (iM K r s) := fun x hx y hy => by
  have z := fun {x y} => z0_mul h hr hs ns (x := x) (y := y)
  have sx := mul_mem hs hx
  have ys := mul_mem hy (inv_mem hs)
  rw [iM, iM, iM, submatrix_mul_equiv, fromBlocks_multiply, ← z hx hy, mul_assoc s y, ← z hx ys, ← z sx hy, ← z sx ys]
  simp only [mul_assoc]
lemma iM_one (hr : IsHom K r) (ns : s ∉ K) : iM K r s 1 = 1 := by
  simp [iM, z0, ns, hr.one]
def iV (K : Subgroup G) (r : Rep n E) (s : G) : Rep (n + n) E := fun g => AutomorphicRepresentationsGL.toGL (iM K r s g)
section
variable (h : I2 S K) (hr : IsHom K r) (hs : s ∈ S) (ns : s ∉ K)
include h hr hs ns
lemma iV_val_eq_iM {g} (hg : g ∈ S) : (iV K r s g).val = iM K r s g :=
  gl_val (IsUnit.of_mul_eq_one (iM K r s g⁻¹) (by rw [← iM_mul h hr hs ns g hg _ (inv_mem hg), mul_inv_cancel, iM_one hr ns]))
lemma isHom_iV : IsHom S (iV K r s) := fun x hx y hy => Units.ext (by
  rw [Units.val_mul, iV_val_eq_iM h hr hs ns hx, iV_val_eq_iM h hr hs ns hy, iV_val_eq_iM h hr hs ns (mul_mem hx hy), iM_mul h hr hs ns x hx y hy])
lemma cp_iV_of_finiteIndex [CharZero E] (fi : (K.subgroupOf S).FiniteIndex) (c : IsCompletelyReducibleOn K r) : IsCompletelyReducibleOn S (iV K r s) := by
  refine completelyReducible_of_finiteIndex (isHom_iV h hr hs ns) h.le fi (cp_of_direct_sum (r' := fun g => r (s * g * s⁻¹)) c (fun U hU => ?_)
    (fun g hg => ?_) (fun g hg => ?_) rw_cl)
  · obtain ⟨W, w, c⟩ := c U fun g hg v hv => by simpa [mul_assoc] using hU _ (h.cj (inv_mem hs) hg) v hv
    exact ⟨W, fun g hg => w _ (h.cj hs hg), c⟩
  all_goals
    have a : s * g ∉ K := fun e => ns ((mul_mem_cancel_right hg).1 e)
    have b : g * s⁻¹ ∉ K := fun e => ns (inv_mem_iff.1 ((mul_mem_cancel_left hg).1 e))
    rw [iV_val_eq_iM h hr hs ns (h.le hg), iM_rw, rw_mul, z0_of hg, z0_not a, z0_not b, z0_of (h.cj hs hg)]
    simp
lemma exists_split_intertwiner_iV (le : K' ≤ S) (hr' : IsHom K' r') {s'} (hs' : s' ∈ K') (ns' : s' ∉ K) {X : GL (Fin n) E}
    (hX : ∀ g ∈ K, g ∈ K' → r g * X = X * r' g) : ∃ (R : Matrix (Fin n) (Fin (n + n)) E)
      (I : Matrix (Fin (n + n)) (Fin n) E), R * I = 1 ∧ ∀ g ∈ K', (iV K r s g).val * I = I * (r' g).val := by
  have h0 : s * s'⁻¹ ∈ K := (h.mul _ hs _ (inv_mem (le hs'))).2 (by simp [ns, ns'])
  have F : ∀ a ∈ K, ∀ g ∈ K', z0 K r (a * g) * X.val + z0 K r (a * g * s⁻¹) * (r (s * s'⁻¹) * X * r' s').val =
      (r a * X * r' g).val := fun a ha g hg => by
    have b := h.mul _ (mul_mem (h.le ha) (le hg)) _ (inv_mem hs)
    rw [mul_mem_cancel_left ha] at b
    by_cases q : g ∈ K <;> simp only [q, ns, inv_mem_iff, iff_true, iff_false, true_iff,
      false_iff, not_true, not_false_iff] at b
    · rw [z0_not b, z0_of (mul_mem ha q), zero_mul, add_zero, ← Units.val_mul, hr a ha g q, mul_assoc, hX g q hg, mul_assoc]
    · have c : g * s'⁻¹ ∈ K := (h.mul _ (le hg) _ (inv_mem (le hs'))).2 (by simp [q, ns'])
      have c' : g * s'⁻¹ ∈ K' := mul_mem hg (inv_mem hs')
      rw [z0_of b, z0_not (fun e => q ((mul_mem_cancel_left ha).1 e)), zero_mul, zero_add, ← Units.val_mul,
        ← mul_assoc, ← mul_assoc, ← hr _ b _ h0, show a * g * s⁻¹ * (s * s'⁻¹) = a * (g * s'⁻¹) by group, hr a ha _ c,
        mul_assoc (r a), hX _ c c', mul_assoc, mul_assoc, ← hr' _ c' _ hs', inv_mul_cancel_right, mul_assoc]
  refine ⟨cl2 X⁻¹.val 0, rw2 X.val (r (s * s'⁻¹) * X * r' s').val, by simp [cl_rw], fun g hg => ?_⟩
  have f1 := F 1 K.one_mem g hg
  have f2 := F _ h0 _ (mul_mem hs' hg)
  rw [one_mul, hr.one, one_mul] at f1
  rw [show s * s'⁻¹ * (s' * g) = s * g by group, hr' _ hs' _ hg, ← mul_assoc] at f2
  rw [iV_val_eq_iM h hr hs ns (le hg), iM_rw, rw_mul, f1, f2]; rfl
end
lemma ext_sub {m : ℕ} {V : Rep m E} (h : I2 S K') (hV : IsHom S V) (c : IsCompletelyReducibleOn S V) (t : ¬ Tw S K' V)
    {R : Matrix (Fin n) (Fin m) E} {I : Matrix (Fin m) (Fin n) E} (h1 : R * I = 1)
    (h2 : ∀ g ∈ K', (V g).val * I = I * (r' g).val) : ∃ σ : S →* Mat n E, (∀ g, toH hV g * I = I * σ g) ∧ IsSemisimpleMatrixRep σ ∧
      (∀ g : S, σ g = R * (V g).val * I) ∧ ∀ g : S, g.1 ∈ K' → σ g = (r' g).val := by
  have st : IsInvariantSubmodule₂ S V (LinearMap.range I.mulVecLin) := stab_up h hV (completelyReducible_of_normal hV h.le (fun g hg u hu => h.cj hg hu) c) t
    fun g hg => by
      rintro _ ⟨v, rfl⟩
      exact ⟨(r' g).val *ᵥ v, by simp [h2 g hg]⟩
  have h5 : ∀ g : S, I * R * toH hV g * I = toH hV g * I := fun g => Stab.mul_eq h1 (st g g.2)
  let σ := cmp (toH hV) R I h1 fun g g' => by
    have := h5 g'
    simp only [Matrix.mul_assoc] at this ⊢
    rw [this]
  have e : ∀ g, toH hV g * I = I * σ g := fun g => by
    show _ = I * (R * toH hV g * I)
    rw [← h5 g]; simp only [Matrix.mul_assoc]
  refine ⟨σ, e, IsSemisimpleMatrixRep.sub (ρ := toH hV) (fun U hU => (c U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩) h1 e,
    fun _ => rfl, fun g hg => ?_⟩
  show R * (V g).val * I = _
  rw [Matrix.mul_assoc, h2 g hg, ← Matrix.mul_assoc, h1, Matrix.one_mul]
lemma z0_cont [TopologicalSpace E] (o : IsOpen (K : Set G)) (c : ContinuousOn (fun g => (r g).val) K) :
    Continuous (z0 K r) := continuous_iff_continuousAt.2 fun g => by
  by_cases hg : g ∈ K
  · exact (c.continuousAt (o.mem_nhds hg)).congr (Filter.mem_of_superset (o.mem_nhds hg) fun x hx => (z0_of hx).symm)
  · exact continuousAt_const.congr (Filter.mem_of_superset ((K.isClosed_of_isOpen o).isOpen_compl.mem_nhds hg)
      fun x hx => (z0_not hx).symm)
lemma iM_cont [TopologicalSpace E] (o : IsOpen (K : Set G)) (c : ContinuousOn (fun g => (r g).val) K) :
    Continuous (iM K r s) := by
  have z := z0_cont o c
  exact (z.matrix_fromBlocks (z.comp (by fun_prop)) (z.comp (by fun_prop)) (z.comp (by fun_prop))).matrix_submatrix _ _
end UnitaryTraceFormula.GaloisRepresentationPatching
end
end
