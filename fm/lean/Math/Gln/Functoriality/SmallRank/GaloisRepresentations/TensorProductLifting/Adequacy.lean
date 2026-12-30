import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.Defs
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.AdequacyIrreducibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Descent
section

namespace TensorProductLifting
open Matrix ResidualImage
open scoped Kronecker commutatorElement

theorem perfect_le {A B : Type} [Group A] [Group B] (Γ : Subgroup (A × B)) (N : Subgroup A)
    (U : Subgroup B) [hU : Group.IsSolvable U] (hN : ⁅N, N⁆ = N) (h1 : ∀ n ∈ N, ∃ b, (n, b) ∈ Γ)
    (h2 : ∀ x ∈ Γ, x.2 ∈ U) : ∀ n ∈ N, (n, 1) ∈ Γ := by
  have key : ∀ j : ℕ, N ≤ (Γ ⊓ ((derivedSeries U j).map U.subtype).comap (MonoidHom.snd A B)).map
      (MonoidHom.fst A B) := by
    intro j
    induction j with
    | zero =>
      intro n hn
      obtain ⟨b, hb⟩ := h1 n hn
      exact ⟨(n, b), ⟨hb, ⟨⟨b, h2 _ hb⟩, trivial, rfl⟩⟩, rfl⟩
    | succ j ih =>
      rw [← hN, Subgroup.commutator_le]
      intro a ha b hb
      obtain ⟨x, ⟨x1, u, x2, x3⟩, rfl⟩ := ih ha
      obtain ⟨y, ⟨y1, v, y2, y3⟩, rfl⟩ := ih hb
      refine ⟨⁅x, y⁆, ⟨?_, ⁅u, v⁆, Subgroup.commutator_mem_commutator x2 y2, ?_⟩,
        map_commutatorElement _ _ _⟩
      · exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem x1 y1) (Γ.inv_mem x1)) (Γ.inv_mem y1)
      · rw [map_commutatorElement, map_commutatorElement, x3, y3]
  obtain ⟨j, hj⟩ := hU.solvable
  intro n hn
  obtain ⟨x, ⟨x1, u, x2, x3⟩, rfl⟩ := key j hn
  rw [hj] at x2
  obtain rfl : u = 1 := x2
  have : x = (x.1, 1) := Prod.ext rfl x3.symm
  exact this ▸ x1

theorem index_prime {A B : Type} [Group A] [Group B] (Γ : Subgroup (A × B)) (N H : Subgroup A)
    (U : Subgroup B) {l : ℕ} (hl : l.Prime) (h0 : ∀ n ∈ N, (n, 1) ∈ Γ) (h1 : ∀ x ∈ Γ, x.1 ∈ H)
    (h2 : U = Γ.map (MonoidHom.snd A B)) (hH : ¬ l ∣ N.relIndex H) (hU : ¬ l ∣ Nat.card U) :
    ¬ l ∣ (N.map (MonoidHom.inl A B)).relIndex Γ := by
  let K : Subgroup A := Γ.comap (MonoidHom.inl A B)
  have a1 : N ≤ K := h0
  have a2 : K ≤ H := fun a ha => h1 _ ha
  have a3 : K.map (MonoidHom.inl A B) ≤ Γ := Subgroup.map_comap_le _ _
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ (Subgroup.map_mono a1) a3,
    Subgroup.relIndex_map_map_of_injective _ _ (fun a b h => congrArg Prod.fst h), hl.dvd_mul]
  rintro (h | h)
  · exact hH (by rw [← Subgroup.relIndex_mul_relIndex _ _ _ a1 a2]; exact h.mul_right _)
  · apply hU
    have : K.map (MonoidHom.inl A B) = (MonoidHom.snd A B).ker ⊓ Γ := by
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨rfl, ha⟩
      · rintro ⟨a, b⟩
        have e : x = (x.1, 1) := Prod.ext rfl a
        exact ⟨x.1, show (x.1, 1) ∈ Γ from e ▸ b, e.symm⟩
    rwa [this, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker, ← h2] at h

variable {k : Type} [Field k] {m : ℕ}

noncomputable def krH : GL (Fin m) k × GL (Fin m) k →* GL (Fin (m * m)) k where
  toFun x := kroneckerGL₂ x.1 x.2
  map_one' := by ext1; simp [kroneckerGL₂, GeneralLinearGroup.kronecker]
  map_mul' x y := by
    simp only [kroneckerGL₂]
    rw [← map_mul]; congr 1; ext1
    simp [GeneralLinearGroup.kronecker, mul_kronecker_mul]

noncomputable def kroneckerReindexed₂ (A B : Mat m k) : Mat (m * m) k := reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)

theorem kroneckerHom_val (x : GL (Fin m) k × GL (Fin m) k) : (krH x).val = kroneckerReindexed₂ x.1.val x.2.val := rfl

def blk (i j : Fin m) (Y : Mat (m * m) k) : Mat m k :=
  of fun a b => Y (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j))

theorem blk_conj (i j : Fin m) (A B : Mat m k) (Y : Mat (m * m) k) :
    blk i j (kroneckerReindexed₂ A 1 * Y * kroneckerReindexed₂ B 1) = A * blk i j Y * B := by
  ext a b
  simp only [blk, kroneckerReindexed₂, of_apply, mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    reindex_apply, submatrix_apply, Equiv.symm_apply_apply, kroneckerMap_apply, one_apply]
  simp

omit [Field k] in
theorem blk_ext {Y Y' : Mat (m * m) k} (h : ∀ i j, blk i j Y = blk i j Y') : Y = Y' := by
  ext p q
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective q
  exact congrFun (congrFun (h i j) a) b

theorem blk_one (i j : Fin m) : blk i j (1 : Mat (m * m) k) = if i = j then 1 else 0 := by
  ext a b
  by_cases h : i = j <;> simp [blk, one_apply, h]

theorem blk_add (i j : Fin m) (Y Y' : Mat (m * m) k) : blk i j (Y + Y') = blk i j Y + blk i j Y' := rfl
theorem blk_sub (i j : Fin m) (Y Y' : Mat (m * m) k) : blk i j (Y - Y') = blk i j Y - blk i j Y' := rfl
theorem blk_smul (i j : Fin m) (a : k) (Y : Mat (m * m) k) : blk i j (a • Y) = a • blk i j Y := rfl

theorem cocycle_tensor_one_coboundary_mod_scalars (hm : 0 < m) (N : Subgroup (GL (Fin m) k))
    (h1 : ∀ c : GL (Fin m) k → k, (∀ g ∈ N, ∀ h ∈ N, c (g * h) = c g + c h) → ∀ g ∈ N, c g = 0)
    (h2 : ∀ c : GL (Fin m) k → Mat m k,
      (∀ g ∈ N, ∀ h ∈ N, ∃ a : k, c (g * h) = c g + g.val * c h * g⁻¹.val + a • 1) →
      ∃ X, ∀ g ∈ N, ∃ a : k, c g = g.val * X * g⁻¹.val - X + a • 1)
    (c : GL (Fin m) k → Mat (m * m) k)
    (hc : ∀ g ∈ N, ∀ h ∈ N, ∃ a : k, c (g * h) = c g + kroneckerReindexed₂ g.val 1 * c h * kroneckerReindexed₂ g⁻¹.val 1 + a • 1) :
    ∃ X, ∀ g ∈ N, ∃ a : k, c g = kroneckerReindexed₂ g.val 1 * X * kroneckerReindexed₂ g⁻¹.val 1 - X + a • 1 := by
  classical
  have hb : ∀ g ∈ N, ∀ h ∈ N, ∃ a : k, ∀ i j, blk i j (c (g * h)) =
      blk i j (c g) + g.val * blk i j (c h) * g⁻¹.val + (if i = j then a else 0) • 1 := by
    intro g hg h hh
    obtain ⟨a, ha⟩ := hc g hg h hh
    refine ⟨a, fun i j => ?_⟩
    rw [ha, blk_add, blk_add, blk_conj, blk_smul, blk_one]
    split_ifs <;> simp
  choose X hX using fun i j => h2 (fun g => blk i j (c g)) fun g hg h hh => by
    obtain ⟨a, ha⟩ := hb g hg h hh
    exact ⟨_, ha i j⟩
  choose! A hA using hX
  let o : Fin m := ⟨0, hm⟩
  have hs : ∀ g ∈ N, ∀ h ∈ N, ∃ a : k, ∀ i j, A i j (g * h) =
      A i j g + A i j h + if i = j then a else 0 := by
    intro g hg h hh
    obtain ⟨a, ha⟩ := hb g hg h hh
    refine ⟨a, fun i j => ?_⟩
    have e := ha i j
    rw [hA i j _ (N.mul_mem hg hh), hA i j _ hg, hA i j _ hh] at e
    have e2 : A i j (g * h) • (1 : Mat m k) = (A i j g + A i j h + if i = j then a else 0) • 1 := by
      simp only [_root_.mul_inv_rev, Units.val_mul, mul_add, add_mul, mul_sub, sub_mul, mul_assoc,
        mul_smul_comm, smul_mul_assoc, mul_one, Units.mul_inv] at e
      rw [add_smul, add_smul]
      rw [← sub_eq_zero] at e ⊢
      rw [← e]; abel
    simpa using congrFun (congrFun e2 o) o
  have z1 : ∀ i j, i ≠ j → ∀ g ∈ N, A i j g = 0 := fun i j hij => h1 _ fun g hg h hh => by
    obtain ⟨a, ha⟩ := hs g hg h hh
    simpa [hij] using ha i j
  have z2 : ∀ i, ∀ g ∈ N, A i i g - A o o g = 0 := fun i =>
    h1 (fun g => A i i g - A o o g) fun g hg h hh => by
      obtain ⟨a, ha⟩ := hs g hg h hh
      simp only [ha, if_true]; ring
  let Y : Mat (m * m) k := of fun p q => X (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2
    (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1
  have hY : ∀ i j, blk i j Y = X i j := fun i j => by
    ext a b; simp only [blk, Y, of_apply, Equiv.symm_apply_apply]
  refine ⟨Y, fun g hg => ⟨A o o g, blk_ext fun i j => ?_⟩⟩
  rw [blk_add, blk_sub, blk_conj, blk_smul, blk_one, hY, hA i j g hg]
  split_ifs with e
  · subst e; rw [sub_eq_zero.1 (z2 i g hg)]
  · rw [z1 i j e g hg]; simp

theorem span_kronecker_image_eq_top (T : Set (Mat m k × Mat m k)) (U : Set (Mat m k)) (hU : Submodule.span k U = ⊤)
    (hT : ∀ u ∈ U, Submodule.span k {x | (x, u) ∈ T} = ⊤) :
    Submodule.span k ((fun x => kroneckerReindexed₂ x.1 x.2) '' T) = ⊤ := by
  set V := Submodule.span k ((fun x : Mat m k × Mat m k => kroneckerReindexed₂ x.1 x.2) '' T)
  have h1 : ∀ u ∈ U, ∀ x, kroneckerReindexed₂ x u ∈ V := fun u hu x => by
    have hx : x ∈ Submodule.span k {x | (x, u) ∈ T} := by rw [hT u hu]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨_, hx, rfl⟩
    | zero => simp [kroneckerReindexed₂]
    | add x y _ _ a b => rw [kroneckerReindexed₂, add_kronecker]; exact V.add_mem a b
    | smul a x _ b => rw [kroneckerReindexed₂, smul_kronecker]; exact V.smul_mem a b
  have h2 : ∀ u x, kroneckerReindexed₂ x u ∈ V := fun u x => by
    have hu : u ∈ Submodule.span k U := by rw [hU]; trivial
    induction hu using Submodule.span_induction with
    | mem u hu => exact h1 u hu x
    | zero => simp [kroneckerReindexed₂]
    | add x y _ _ a b => rw [kroneckerReindexed₂, kronecker_add]; exact V.add_mem a b
    | smul a x _ b => rw [kroneckerReindexed₂, kronecker_smul]; exact V.smul_mem a b
  rw [eq_top_iff]
  intro Y _
  have : Y = ∑ i, ∑ j, kroneckerReindexed₂ (blk i j Y) (single i j 1) := blk_ext fun i j => by
    ext a b
    simp [blk, kroneckerReindexed₂, Matrix.sum_apply, single_apply, ite_and]
  rw [this]
  exact V.sum_mem fun i _ => V.sum_mem fun j _ => h2 _ _

end TensorProductLifting
end
section

namespace TensorProductLifting
open Matrix ResidualImage
section
variable {k : Type} [Field k] {m : ℕ}

def SemisimpleDoubleCosetSpans (N : Subgroup (GL (Fin m) k)) (γ : GL (Fin m) k) : Prop :=
  Submodule.span k {x : Mat m k | ∃ n ∈ N, ∃ n' ∈ N, (n * γ * n').val = x ∧ Good x} = ⊤

theorem SemisimpleDoubleCosetSpans.mul {N : Subgroup (GL (Fin m) k)} {γ a : GL (Fin m) k} (h : SemisimpleDoubleCosetSpans N γ) (ha : a ∈ N) :
    SemisimpleDoubleCosetSpans N (a * γ) := eq_top_mono (Submodule.span_mono (by
  rintro _ ⟨n, hn, n', hn', rfl, hg⟩
  exact ⟨n * a⁻¹, N.mul_mem hn (N.inv_mem ha), n', hn', by simp [mul_assoc], hg⟩)) h

theorem SemisimpleDoubleCosetSpans.conj {N N' : Subgroup (GL (Fin m) k)} {γ : GL (Fin m) k} (h : SemisimpleDoubleCosetSpans N γ) (P : GL (Fin m) k)
    (hN : ∀ n ∈ N, P * n * P⁻¹ ∈ N') : SemisimpleDoubleCosetSpans N' (P * γ * P⁻¹) := by
  rw [SemisimpleDoubleCosetSpans, eq_top_iff]
  intro x _
  have e : x = matrixConjAlgHom₂ P (matrixConjAlgHom₂ P⁻¹ x) := by simp [matrixConjAlgHom_apply, mul_assoc]
  have hx : matrixConjAlgHom₂ P⁻¹ x ∈ Submodule.span k
      {x : Mat m k | ∃ n ∈ N, ∃ n' ∈ N, (n * γ * n').val = x ∧ Good x} := by
    rw [h]; trivial
  have := Submodule.apply_mem_span_image_of_mem_span (matrixConjAlgHom₂ P).toLinearMap hx
  rw [e]
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨n, h1, n', h1', rfl, h2⟩, rfl⟩
  refine ⟨_, hN n h1, _, hN n' h1', ?_, h2.conj P⟩
  change _ = matrixConjAlgHom₂ P _
  rw [matrixConjAlgHom_apply]; simp [mul_assoc]

theorem semisimpleDoubleCosetSpans_diagonal {G : Subgroup (GL (Fin m) k)}
    (hw : ∀ a b c d : Fin m, a ≠ b → chi G a b = chi G c d → c = a ∧ d = b)
    (hu : ∀ i j : Fin m, i ≠ j → ∃ u ∈ G, (u : Mat m k) j i ≠ 0 ∧
      ((u⁻¹ : GL (Fin m) k) : Mat m k) j j ≠ 0) {t₀ : GL (Fin m) k} (h₀ : IsDiagonalElement t₀) : SemisimpleDoubleCosetSpans G t₀ := by
  by_contra hne
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  let w : Mat m k := of fun i j => φ (single j i 1)
  have hφw : ∀ x, φ x = trace (x * w) := by
    intro x
    conv_lhs => rw [matrix_eq_sum_single x]
    simp only [map_sum, trace, diag, mul_apply, w, of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  have h0 : ∀ n ∈ G, ∀ n' ∈ G, Good (n * t₀ * n').val → trace ((n * t₀ * n').val * w) = 0 :=
    fun n h1 n' h1' h2 => by
      rw [← hφw]; exact hφ (Submodule.subset_span ⟨n, h1, n', h1', rfl, h2⟩)
  have hind1 : LinearIndependent k (fun a : Fin m => (torusDiagonalEntryChar G a : Tsub G → k)) := by
    refine (linearIndependent_monoidHom (Tsub G) k).comp (torusDiagonalEntryChar G) fun a b hab => ?_
    by_contra h
    have := hw a b b b h (MonoidHom.ext fun t => by
      have : (t.1 : Mat m k) a a = (t.1 : Mat m k) b b := DFunLike.congr_fun hab t
      change (t.1 : Mat m k) a a / (t.1 : Mat m k) b b = (t.1 : Mat m k) b b / (t.1 : Mat m k) b b
      rw [this])
    exact h this.1.symm
  have hdiag : ∀ g ∈ G, ∀ s, matrixConjAlgHom₂ g w s s = 0 := by
    intro g hg s
    refine (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 hind1
      (fun s => t₀.val s s * matrixConjAlgHom₂ g w s s) ?_ s)).resolve_left (h₀.ne_zero s)
    funext t
    have hT : IsDiagonalElement (t.1 * t₀) := fun i j h => by rw [t.2.2.mul_apply, h₀ i j h, mul_zero]
    have h1 := h0 (g⁻¹ * t.1) (G.mul_mem (G.inv_mem hg) t.2.1) g hg (by
      have := (good_diag fun i => (t.1 * t₀).val i i).conj g⁻¹
      rw [← hT.eq_diag, matrixConjAlgHom_apply, inv_inv] at this
      rw [mul_assoc g⁻¹]
      exact this)
    rw [mul_assoc g⁻¹, Units.val_mul, Units.val_mul g⁻¹, mul_assoc, mul_assoc, trace_mul_comm,
      mul_assoc, ← matrixConjAlgHom_apply, hT.eq_diag] at h1
    rw [Finset.sum_apply, Pi.zero_apply, ← h1]
    simp only [trace, diag, diagonal_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [t.2.2.mul_apply]
    change _ * t.1.val a a = _
    ring
  have hd : ∀ s, w s s = 0 := fun s => by simpa [matrixConjAlgHom_apply] using hdiag 1 G.one_mem s
  have hind2 : LinearIndependent k
      (fun p : {p : Fin m × Fin m // p.1 ≠ p.2} => (chi G p.1.1 p.1.2 : Tsub G → k)) := by
    refine (linearIndependent_monoidHom (Tsub G) k).comp
      (fun p : {p : Fin m × Fin m // p.1 ≠ p.2} => chi G p.1.1 p.1.2) fun p p' h => ?_
    have := hw _ _ _ _ p.2 h
    exact Subtype.ext (Prod.ext this.1.symm this.2.symm)
  have hoff : ∀ i j, i ≠ j → w i j = 0 := by
    intro i j hij
    obtain ⟨u, hu1, hu2, hu3⟩ := hu i j hij
    have := Fintype.linearIndependent_iff.1 hind2 (fun p => (u : Mat m k) j p.1.1 * w p.1.1 p.1.2 *
      ((u⁻¹ : GL (Fin m) k) : Mat m k) p.1.2 j) (by
      funext t
      have h1 := hdiag (u * t.1) (G.mul_mem hu1 t.2.1) j
      have e : matrixConjAlgHom₂ (u * t.1) w = (u : Mat m k) * ((t.1 : Mat m k) * w *
          ((t.1⁻¹ : GL (Fin m) k) : Mat m k)) * ((u⁻¹ : GL (Fin m) k) : Mat m k) := by
        simp only [matrixConjAlgHom_apply, _root_.mul_inv_rev, Units.val_mul, mul_assoc]
      rw [e, mul_apply] at h1
      simp only [mul_apply (M := (u : Mat m k)), t.2.2.conj_apply, Finset.sum_mul] at h1
      rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← Fintype.sum_subtype_add_sum_subtype
        (fun p : Fin m × Fin m => p.1 ≠ p.2), Finset.sum_eq_zero (s := Finset.univ)
          (ι := {p : Fin m × Fin m // ¬ p.1 ≠ p.2}) (fun p _ => by
            rw [← not_not.1 p.2, hd]; simp), add_zero] at h1
      rw [Finset.sum_apply, Pi.zero_apply, ← h1]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, chi, MonoidHom.coe_mk, OneHom.coe_mk]
      ring) ⟨(i, j), hij⟩
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hu3)).resolve_left hu2
  apply hφ0
  ext1 x
  have : w = 0 := by
    ext i j
    by_cases h : i = j
    · rw [h, hd]; rfl
    · exact hoff i j h
  rw [hφw, this]; simp

variable {ℓ f : ℕ} [Fact ℓ.Prime] [CharP k ℓ]

theorem semisimpleDoubleCosetSpans_frobeniusFixed_torus (S : Setting ℓ f m k) (su : Bool) {t₀ : GL (Fin m) k} (h₀ : IsDiagonalElement t₀) :
    SemisimpleDoubleCosetSpans (H0 su m (iterateFrobenius k ℓ f)) t₀ := by
  obtain ⟨F, X, R, -⟩ := S.root su
  have hU : ∀ u : GL (Fin m) k, IsUpperUnitriangularElement u → ∀ j, ((u⁻¹ : GL (Fin m) k) : Mat m k) j j ≠ 0 := by
    intro u hu j
    rw [(isUpperUnitriangular_iff_sub_one_mem.2 (inv_sub_one le_rfl (isUpperUnitriangular_iff_sub_one_mem.1 hu))).2 j]; exact one_ne_zero
  refine semisimpleDoubleCosetSpans_diagonal ?_ ?_ h₀
  · intro a b c d hab h
    exact (S.weights su (Nat.pos_of_ne_zero S.f_pos) hab fun t ht => by
      rw [pow_zero, pow_one]; exact DFunLike.congr_fun h ⟨t, ht⟩).2
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · obtain ⟨u, h1, h2, h3⟩ := R.upper j.rev i.rev (Fin.rev_lt_rev.2 h)
      obtain ⟨v, h4, h5, h6⟩ := rev_mem su _ h1
      exact ⟨v, h4, by rwa [h5], by rw [h6]; exact hU u h2 _⟩
    · obtain ⟨u, h1, h2, h3⟩ := R.upper j i h
      exact ⟨u, h1, h3, hU u h2 _⟩

noncomputable def dAt (i : Fin m) (d : kˣ) : GL (Fin m) k :=
  ⟨diagonal fun j => if j = i then d else 1, diagonal fun j => if j = i then (d⁻¹ : kˣ) else 1,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext j; split_ifs <;> simp,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext j; split_ifs <;> simp⟩

theorem isT_mul {s t : GL (Fin m) k} (hs : IsDiagonalElement s) (ht : IsDiagonalElement t) : IsDiagonalElement (s * t) :=
  fun i j h => by rw [hs.mul_apply, ht i j h, mul_zero]
theorem isT_dAt (i : Fin m) (d : kˣ) : IsDiagonalElement (dAt i d)⁻¹ := fun _ _ h => diagonal_apply_ne _ h
theorem det_dAt (i : Fin m) (d : kˣ) : det (dAt i d).val = d := by simp [dAt, det_diagonal]

theorem semisimpleDoubleCosetSpans_SL (S : Setting ℓ f m k) {g z : GL (Fin m) k} (hz : IsDiagonalElement z)
    (hg : g.val.map (iterateFrobenius k ℓ f) = g.val) :
    SemisimpleDoubleCosetSpans (FixedSpecialLinearGroup m (iterateFrobenius k ℓ f)) (g * z) := by
  let i : Fin m := ⟨0, by have := S.hm; omega⟩
  let d : kˣ := (GeneralLinearGroup.det g)⁻¹
  have hd : iterateFrobenius k ℓ f (det g.val) = det g.val := by
    conv_rhs => rw [← hg]
    exact RingHom.map_det _ _
  have := (semisimpleDoubleCosetSpans_frobeniusFixed_torus S false (isT_mul (isT_dAt i d) hz)).mul (a := g * dAt i d) ⟨by
    rw [Units.val_mul, det_mul, det_dAt]; simp [d, mul_inv_cancel₀ g.det_ne_zero], by
    rw [Units.val_mul, Matrix.map_mul, hg]
    congr 1
    ext a b
    simp only [dAt, map_apply, diagonal_apply]
    split_ifs <;> simp [d, hd]⟩
  simpa [mul_assoc, H0] using this

theorem cp_specialUnitary_antidiagonal (S : Setting ℓ f m k) (hm : Odd m) {g z : GL (Fin m) k} (hz : IsDiagonalElement z)
    (hg : (g.val.map (iterateFrobenius k ℓ f))ᵀ * antidiagonalOnes m k * g.val = antidiagonalOnes m k) :
    SemisimpleDoubleCosetSpans (TwistedSpecialUnitaryGroup (iterateFrobenius k ℓ f) (antidiagonalOnes m k)) (g * z) := by
  obtain ⟨n, hn⟩ := hm
  let i : Fin m := ⟨n, by omega⟩
  have hi : i.rev = i := by ext; simp [i]; omega
  let d : kˣ := (GeneralLinearGroup.det g)⁻¹
  have hJ : det (antidiagonalOnes m k) ≠ 0 := fun h => by
    have := congrArg det (antidiagonalOnes_mul_self (m := m) (k := k))
    rw [det_mul, h] at this; simp at this
  have hd : iterateFrobenius k ℓ f (det g.val) * det g.val = 1 := by
    have := congrArg det hg
    rw [det_mul, det_mul, det_transpose] at this
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    exact mul_right_cancel₀ hJ (by linear_combination this)
  have hd' : iterateFrobenius k ℓ f d * d = 1 := by
    simp only [d, Units.val_inv_eq_inv_val, map_inv₀, GeneralLinearGroup.val_det_apply]
    rw [← mul_inv, hd, inv_one]
  have := (semisimpleDoubleCosetSpans_frobeniusFixed_torus S true (isT_mul (isT_dAt i d) hz)).mul (a := g * dAt i d) ⟨by
    rw [Units.val_mul, det_mul, det_dAt]; simp [d, mul_inv_cancel₀ g.det_ne_zero], by
    rw [Units.val_mul, Matrix.map_mul, transpose_mul]
    calc _ = ((dAt i d).val.map (iterateFrobenius k ℓ f))ᵀ *
        ((g.val.map (iterateFrobenius k ℓ f))ᵀ * antidiagonalOnes m k * g.val) * (dAt i d).val := by
          simp only [mul_assoc]
      _ = _ := by
          rw [hg]
          simp only [dAt]
          rw [diagonal_map (map_zero _), diagonal_transpose]
          ext a b
          simp only [mul_diagonal, diagonal_mul, antidiagonalOnes, of_apply]
          by_cases e : b = a.rev
          · subst e
            by_cases e' : a = i
            · subst e'; simpa [hi] using hd'
            · have : a.rev ≠ i := fun h => e' (by rw [← hi, ← h, Fin.rev_rev])
              simp [e', this]
          · simp [e]⟩
  simpa [mul_assoc, H0] using this
end
end TensorProductLifting
end
section

namespace TensorProductLifting
open Matrix CharactersWithLocalConditions AutomorphyLiftingStatement

theorem big_struct {m l : ℕ} [Fact l.Prime] (hm : 3 ≤ m) (ho : Odd m) {S : Set (GL (Fin m) (kl l))}
    (h : Big S) : ∃ N H : Subgroup (GL (Fin m) (kl l)), (H : Set _) = S ∧ Finite H ∧ N ≤ H ∧
      ¬ l ∣ N.relIndex H ∧ ⁅N, N⁆ = N ∧ Adequate (N : Set (GL (Fin m) (kl l))) ∧ ∀ γ ∈ H, SemisimpleDoubleCosetSpans N γ := by
  obtain ⟨f, F', N₀, H, H₁, X, hq, hF, hN, hH, h1, fH, a1, a2, a3, per⟩ := h
  have St : ResidualImage.Setting l f m (kl l) := by
    let _ : Algebra (ZMod l) (kl l) := ZMod.algebra _ _
    exact ⟨hm, hq, ⟨(IsAlgClosed.lift : GaloisField l (2 * f) →ₐ[ZMod l] kl l).toRingHom⟩⟩
  set φ := iterateFrobenius (kl l) l f with hφ
  have uni : (∀ g, (F' g).val = (g⁻¹.val.map (· ^ l ^ f))ᵀ) → ∀ g : GL (Fin m) (kl l),
      F' g = g ↔ (g.val.map φ)ᵀ * 1 * g.val = 1 := fun e g => by
    rw [Units.ext_iff, e]
    have i : (g⁻¹.val.map φ)ᵀ * (g.val.map φ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Matrix.map_mul]; simp
    change (g⁻¹.val.map φ)ᵀ = _ ↔ _
    rw [mul_one]
    exact ⟨fun x => mul_eq_one_comm.1 (x ▸ i), fun x => by
      rw [← mul_one (g⁻¹.val.map _)ᵀ, ← x, ← mul_assoc, i, one_mul]⟩
  have d : ∀ g : GL (Fin m) (kl l), g ∈ Matrix.GeneralLinearGroup.det.ker ↔ g.val.det = 1 :=
    fun g => by rw [MonoidHom.mem_ker, Units.ext_iff]; rfl
  have key : (N₀ = ResidualImage.FixedSpecialLinearGroup m φ ∨ N₀ = ResidualImage.TwistedSpecialUnitaryGroup φ 1) ∧ ∀ g, F' g = g →
      ∀ z ∈ Subgroup.center (GL (Fin m) (kl l)), SemisimpleDoubleCosetSpans N₀ (g * z) := by
    have zT : ∀ z ∈ Subgroup.center (GL (Fin m) (kl l)), ResidualImage.IsDiagonalElement z := fun z hz i j hij => by
      obtain ⟨c, hc⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hz
      rw [← hc]; simp [hij]
    rcases hF with e | e
    · have : N₀ = ResidualImage.FixedSpecialLinearGroup m φ := by
        ext g
        rw [hN, Subgroup.mem_inf, d, and_comm]
        refine and_congr_right fun _ => (Units.ext_iff (u := F' g) (v := g)).trans ?_
        rw [e]; rfl
      exact ⟨.inl this, fun g hg z hz => this ▸ semisimpleDoubleCosetSpans_SL St (zT z hz) (by
        have := congrArg Units.val hg
        rwa [e] at this)⟩
    · have : N₀ = ResidualImage.TwistedSpecialUnitaryGroup φ 1 := by
        ext g
        rw [hN, Subgroup.mem_inf, d, and_comm]
        exact and_congr_right fun _ => uni e g
      refine ⟨.inr this, fun g hg z hz => ?_⟩
      obtain ⟨P, hP⟩ := St.exists_P
      have b1 : ResidualImage.antidiagonalOnes m _ * (P.map φ)ᵀ * P = 1 := by rw [mul_assoc, hP, ResidualImage.antidiagonalOnes_mul_self]
      let Q : GL (Fin m) (kl l) := ⟨P, _, mul_eq_one_comm.1 b1, b1⟩
      have hQ : (Q.val.map φ)ᵀ * Q.val = ResidualImage.antidiagonalOnes m _ := hP
      have hQ' : (Q⁻¹.val.map φ)ᵀ * ResidualImage.antidiagonalOnes m _ * Q⁻¹.val = 1 := by
        rw [← hQ, ← mul_assoc, ← transpose_mul, ← Matrix.map_mul, mul_assoc, Units.mul_inv]
        simp
      have g1 := (uni e g).1 hg
      rw [mul_one] at g1
      have c := (cp_specialUnitary_antidiagonal St ho (g := Q⁻¹ * g * Q) (zT z hz) (by
        rw [Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul, transpose_mul, transpose_mul]
        calc _ = (Q.val.map φ)ᵀ * ((g.val.map φ)ᵀ * ((Q⁻¹.val.map φ)ᵀ * ResidualImage.antidiagonalOnes m _ * Q⁻¹.val) *
              g.val) * Q.val := by simp only [mul_assoc]; rfl
          _ = _ := by rw [hQ', mul_one, g1, mul_one, hQ])).conj (N' := N₀) Q fun n hn => by
        rw [this]
        apply ResidualImage.mem_twistedSpecialUnitaryGroup_of_conj_mem _ Q⁻¹ _ _ hQ'
        simpa [mul_assoc] using hn
      have e2 : Q * (Q⁻¹ * g * Q * z) * Q⁻¹ = g * z := by
        rw [mul_assoc _ Q z, Subgroup.mem_center_iff.1 hz Q]; simp [mul_assoc]
      rwa [e2] at c
  have back : H₁.map (MulAut.conj X⁻¹).toMonoidHom = H := by
    rw [h1, Subgroup.map_map]
    ext g; simp [mul_assoc]
  have le : N₀.map (MulAut.conj X⁻¹).toMonoidHom ≤ H := back ▸ Subgroup.map_mono a1
  have fN : Finite (N₀.map (MulAut.conj X⁻¹).toMonoidHom) :=
    Finite.of_injective _ (Subgroup.inclusion_injective le)
  refine ⟨N₀.map (MulAut.conj X⁻¹).toMonoidHom, H, hH, fH, le, ?_,
    by rw [← Subgroup.map_commutator, per], GaloisComparison.adequate_of _ (ResidualImage.lemma82 l f m (kl l) St N₀
      (key.1.imp_right .inl) X⁻¹ _ fN le_rfl (by
        rw [Subgroup.relIndex_self]; exact (Fact.out : l.Prime).one_lt.ne' ∘ Nat.dvd_one.1)).1,
    fun γ hγ => ?_⟩
  · rwa [← back, Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj X⁻¹).injective]
  · rw [← back] at hγ
    obtain ⟨x, hx, rfl⟩ := hγ
    have := a2 hx
    rw [← SetLike.mem_coe, Subgroup.mul_normal] at this
    obtain ⟨g, hg, z, hz, rfl⟩ := this
    exact (key.2 g hg z hz).conj X⁻¹ fun n hn => ⟨n, hn, rfl⟩

theorem good_of_pow {n l : ℕ} [Fact l.Prime] {σ : GL (Fin n) (kl l)} {N : ℕ} (hN : ¬ l ∣ N)
    (h : σ ^ N = 1) : ResidualImage.Good σ.val := by
  refine ResidualImage.good_of_semisimple ?_ (IsAlgClosed.splits _)
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := Polynomial.X ^ N - Polynomial.C 1)
  · exact (Polynomial.separable_X_pow_sub_C 1 (fun e => hN ((CharP.cast_eq_zero_iff _ l N).1 e))
      one_ne_zero).squarefree
  · have : σ.val ^ N = 1 := by rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
    simp [← Matrix.toLin'_pow, this, Module.End.one_eq_id]

theorem third_of {m l : ℕ} [Fact l.Prime] (H : Subgroup (GL (Fin m) (kl l))) [Finite H]
    (h3 : ResidualImage.TraceCond H) :
    ∀ V : Submodule (kl l) (Matrix (Fin m) (Fin m) (kl l)), V ≠ ⊥ →
    (∀ g ∈ (H : Set (GL (Fin m) (kl l))), ∀ x ∈ V, g.val * x * g⁻¹.val ∈ V) →
    (∀ V' ≤ V, (∀ g ∈ (H : Set (GL (Fin m) (kl l))), ∀ x ∈ V', g.val * x * g⁻¹.val ∈ V') →
      V' = ⊥ ∨ V' = V) →
    ∃ σ ∈ (H : Set (GL (Fin m) (kl l))), ¬ l ∣ orderOf σ ∧
      ∃ (α : kl l) (e : Matrix (Fin m) (Fin m) (kl l)), e * e = e ∧
      σ.val * e = α • e ∧ e * σ.val = α • e ∧ (∀ v, σ.val *ᵥ v = α • v → e *ᵥ v = v) ∧
      ∃ x ∈ V, (e * x).trace ≠ 0 := by
  intro V hV hst hmin
  have had : ∀ (g : H) x, ResidualImage.ad H g x = g.1.val * x * g.1⁻¹.val := fun g x => by
    simp [ResidualImage.ad, mul_assoc]
  let W : Subrepresentation (ResidualImage.ad H) := ⟨V, fun g x hx => had g x ▸ hst g g.2 x hx⟩
  have hb : ∀ U : Subrepresentation (ResidualImage.ad H), U = ⊥ ↔ U.toSubmodule = ⊥ := fun U =>
    ⟨fun e => e ▸ rfl, fun e => Subrepresentation.toSubmodule_injective e⟩
  have hW : IsAtom W := ⟨fun e => hV ((hb W).1 e), fun U hU => by
    rcases hmin U.toSubmodule hU.le (fun g hg x hx =>
      had ⟨g, hg⟩ x ▸ U.apply_mem_toSubmodule ⟨g, hg⟩ hx) with e | e
    · exact (hb U).2 e
    · exact absurd (Subrepresentation.toSubmodule_injective e) hU.ne⟩
  obtain ⟨σ, hσ, hs, α, -, e, ⟨e1, e2, e3⟩, w, hw, ht⟩ := h3 W hW
  have ho : orderOf σ ≠ 0 := by
    rw [show orderOf σ = orderOf (⟨σ, hσ⟩ : H) from Subgroup.orderOf_coe (⟨σ, hσ⟩ : H)]
    exact (orderOf_pos _).ne'
  have e4 : σ.val * e = α • e := Matrix.ext_iff_mulVec.2 fun v => by
    rw [← Matrix.mulVec_mulVec, (e3 _).1 (by rw [Matrix.mulVec_mulVec, e1]), Matrix.smul_mulVec]
  exact ⟨σ, hσ, GaloisComparison.not_dvd_order σ ho hs, α, e, e1, e4, e2.trans e4, fun v hv => (e3 v).2 hv,
    w, hw, ht⟩

theorem adequateIrreducibleImage_holds : AdequateIrreducibleImage := by
  classical
  rintro m l _ H₀ r w hm h2 - hr hw hB hI ⟨U, hU, fU, sU, cU⟩
  have m3 : 3 ≤ m := by have := hm.two_le; omega
  have hl : l.Prime := Fact.out
  obtain ⟨N, H, hH, fH, le, ind, per, ⟨ad1, ad2, -⟩, cp⟩ := big_struct m3 (hm.odd_of_ne_two h2) hB
  let Γ : Subgroup (GL (Fin m) (kl l) × GL (Fin m) (kl l)) :=
    { carrier := (fun g => (r g, w g)) '' H₀
      one_mem' := ⟨1, H₀.one_mem, Prod.ext hr.one hw.one⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, H₀.mul_mem ha hb, Prod.ext (hr a ha b hb) (hw a ha b hb)⟩
      inv_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨a⁻¹, H₀.inv_mem ha, Prod.ext (hr.inv ha) (hw.inv ha)⟩ }
  have g1 : ∀ x ∈ Γ, x.1 ∈ H := by
    rintro _ ⟨a, ha, rfl⟩
    rw [← SetLike.mem_coe, hH]; exact ⟨a, ha, rfl⟩
  have g2 : U = Γ.map (MonoidHom.snd _ _) := SetLike.coe_injective (by
    rw [hU, Subgroup.coe_map]; exact (Set.image_image Prod.snd (fun g => (r g, w g)) _).symm)
  have g2' : ∀ x ∈ Γ, x.2 ∈ U := fun x hx => g2 ▸ ⟨x, hx, rfl⟩
  have g3 : ∀ n ∈ N, (n, 1) ∈ Γ := perfect_le Γ N U (hU := sU) per (fun n hn => by
    have := le hn
    rw [← SetLike.mem_coe, hH] at this
    obtain ⟨a, ha, rfl⟩ := this
    exact ⟨w a, a, ha, rfl⟩) g2'
  have fΓ : Finite Γ := Finite.of_injective
    (fun x : Γ => ((⟨x.1.1, g1 _ x.2⟩ : H), (⟨x.1.2, g2' _ x.2⟩ : U))) fun x y e =>
      Subtype.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.1) e))
  have ix : (((N.map (MonoidHom.inl _ _)).subgroupOf Γ).index : kl l) ≠ 0 := fun e =>
    index_prime Γ N H U hl g3 g1 g2 ind cU ((CharP.cast_eq_zero_iff _ l _).1 e)
  let T := Γ.map krH
  have hT : (T : Set _) = tens r w '' H₀ := by
    rw [Subgroup.coe_map]; exact Set.image_image _ (fun g => (r g, w g)) _
  have fT : Finite T := Finite.of_surjective _ (MonoidHom.subgroupMap_surjective _ _)
  have mT : ∀ x ∈ Γ, krH x ∈ (T : Set _) := fun x hx => ⟨x, hx, rfl⟩
  have sp : ResidualImage.GoodSpan T := by
    refine eq_top_mono (Submodule.span_mono ?_) (span_kronecker_image_eq_top
      {y | ∃ x ∈ Γ, (x.1.val, x.2.val) = y ∧ ResidualImage.Good x.1.val} _ (burnside hm.pos hw hI) ?_)
    · rintro _ ⟨_, ⟨x, hx, rfl, hg⟩, rfl⟩
      refine ⟨krH x, mT x hx, rfl, ?_⟩
      have ho : orderOf x.1 ≠ 0 := by
        rw [show orderOf x.1 = orderOf (⟨x.1, g1 x hx⟩ : H) from
          Subgroup.orderOf_coe (⟨x.1, g1 x hx⟩ : H)]
        exact (orderOf_pos _).ne'
      refine good_of_pow (σ := krH x) (N := orderOf x.1 * Nat.card U) (by
        rw [hl.dvd_mul]; exact fun h => h.elim (GaloisComparison.not_dvd_order _ ho hg.semisimple) cU) ?_
      rw [← map_pow, ← map_one krH]
      congr 1
      refine Prod.ext (by simp [pow_mul]) ?_
      have : x.2 ^ Nat.card U = 1 :=
        congrArg Subtype.val (pow_card_eq_one' (x := (⟨x.2, g2' x hx⟩ : U)))
      simp [pow_mul', this]
    · rintro _ ⟨a, ha, rfl⟩
      refine eq_top_mono (Submodule.span_mono ?_) (cp (r a) (g1 (r a, w a) ⟨a, ha, rfl⟩))
      rintro _ ⟨n, hn, n', hn', rfl, hg⟩
      refine ⟨(n * r a * n', w a), ?_, rfl, hg⟩
      simpa using Γ.mul_mem (Γ.mul_mem (g3 n hn) (⟨a, ha, rfl⟩ : (r a, w a) ∈ Γ)) (g3 n' hn')
  refine ⟨fun V hV => GaloisComparison.irr_of_span T sp.semisimpleSpan V fun g hg v hv => ?_, ?_⟩
  · have : g ∈ (T : Set _) := hg
    rw [hT] at this
    obtain ⟨x, hx, rfl⟩ := this
    exact hV x hx v hv
  rw [← hT]
  refine ⟨fun c hc g hg => ?_, fun c hc => ?_, third_of T sp.traceCond⟩
  · obtain ⟨x, hx, rfl⟩ := hg
    obtain ⟨v, hv⟩ := ResidualImage.exists_coboundary_of_cocycle_vanishing_on_subgroup (Representation.trivial (kl l) Γ (kl l)) _ ix
      (fun x : Γ => c (krH x.1)) (fun x y => by
        simpa [add_comm] using hc _ (mT _ x.2) _ (mT _ y.2)) (by
        rintro ⟨_, hy⟩ ⟨n, hn, rfl⟩
        exact ad1 (fun n => c (krH (n, 1))) (fun a ha b hb => by
          rw [← hc _ (mT _ (g3 a ha)) _ (mT _ (g3 b hb)), ← map_mul]; simp) n hn)
    simpa using hv ⟨x, hx⟩
  · let ρ : Representation (kl l) Γ _ := (ResidualImage.adModScalars T).comp (krH.subgroupMap Γ)
    have hρ : ∀ (x : Γ) Y, ρ x (Submodule.Quotient.mk Y) =
        Submodule.Quotient.mk ((krH x.1).val * Y * (krH x.1)⁻¹.val) := fun x Y => ResidualImage.adModScalars_mk T _ Y
    obtain ⟨v, hv⟩ := ResidualImage.res_inj ρ _ ix (fun x : Γ => Submodule.Quotient.mk (c (krH x.1)))
      (fun x y => by
        obtain ⟨a, ha⟩ := hc _ (mT _ x.2) _ (mT _ y.2)
        rw [hρ, ← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
        refine Submodule.mem_span_singleton.2 ⟨a, ?_⟩
        rw [Subgroup.coe_mul, map_mul, ha]; abel) (by
        have e : ∀ n : GL (Fin m) (kl l), (krH (n, 1))⁻¹.val = kroneckerReindexed₂ n⁻¹.val 1 := fun n => by
          rw [← map_inv, kroneckerHom_val]; simp
        obtain ⟨X, hX⟩ := cocycle_tensor_one_coboundary_mod_scalars hm.pos N ad1 ad2 (fun n => c (krH (n, 1))) fun a ha b hb => by
          obtain ⟨z, hz⟩ := hc _ (mT _ (g3 a ha)) _ (mT _ (g3 b hb))
          rw [← map_mul, e] at hz
          exact ⟨z, by simpa [kroneckerHom_val] using hz⟩
        refine ⟨Submodule.Quotient.mk X, ?_⟩
        rintro ⟨_, hy⟩ ⟨n, hn, rfl⟩
        obtain ⟨a, ha⟩ := hX n hn
        rw [hρ, ← Submodule.Quotient.mk_sub, Submodule.Quotient.eq]
        refine Submodule.mem_span_singleton.2 ⟨a, ?_⟩
        change _ = c (krH (n, 1)) - ((krH (n, 1)).val * X * (krH (n, 1))⁻¹.val - X)
        rw [ha, e, kroneckerHom_val]; simp)
    induction v using Submodule.Quotient.induction_on with
    | H X =>
      refine ⟨X, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have := hv ⟨x, hx⟩
      rw [hρ, ← Submodule.Quotient.mk_sub, Submodule.Quotient.eq] at this
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
      exact ⟨a, by rw [ha]; abel⟩

end TensorProductLifting

end
