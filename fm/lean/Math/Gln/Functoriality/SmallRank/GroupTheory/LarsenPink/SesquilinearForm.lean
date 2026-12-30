import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.TypeAStatement
section

open scoped MatrixGroups Matrix
open Matrix

namespace LarsenPink.D
variable {m : ℕ} {k : Type} [Field k] (φ : k →+* k)

def hf (x y : Fin m → k) : k := (φ ∘ y) ⬝ᵥ x
def Rat (x : Fin m → k) : Prop := ∀ i, φ (φ (x i)) = x i
def Uni (g : GL (Fin m) k) : Prop := (g.val.map φ)ᵀ * g.val = 1 ∧ ∀ i j, φ (φ (g.val i j)) = g.val i j
def refl (u : Fin m → k) (α : k) : Matrix (Fin m) (Fin m) k := 1 - α • vecMulVec u (φ ∘ u)

variable {φ}
theorem hf_conj {x y : Fin m → k} (hy : Rat φ y) : φ (hf φ x y) = hf φ y x := by
  simp [hf, dotProduct, map_sum, hy _, mul_comm]
theorem hf_sub_l (x y z : Fin m → k) : hf φ (x - y) z = hf φ x z - hf φ y z := dotProduct_sub _ _ _
theorem hf_add_l (x y z : Fin m → k) : hf φ (x + y) z = hf φ x z + hf φ y z := dotProduct_add _ _ _
theorem hf_smul_l (c : k) (x z : Fin m → k) : hf φ (c • x) z = c * hf φ x z := dotProduct_smul _ _ _
theorem hf_sub_r (x y z : Fin m → k) : hf φ z (x - y) = hf φ z x - hf φ z y := by
  simp [hf, dotProduct, sub_mul]
theorem hf_add_r (x y z : Fin m → k) : hf φ z (x + y) = hf φ z x + hf φ z y := by
  simp [hf, dotProduct, add_mul, Finset.sum_add_distrib]
theorem hf_smul_r (c : k) (x z : Fin m → k) : hf φ z (c • x) = φ c * hf φ z x := by
  simp [hf, dotProduct, mul_assoc, Finset.mul_sum]
theorem refl_mulVec (u x : Fin m → k) (α : k) : refl φ u α *ᵥ x = x - (α * hf φ x u) • u := by
  rw [refl, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, mul_smul]; rfl

theorem refl_uni {u : Fin m → k} {α : k} (hu : Rat φ u) (hα : φ (φ α) = α)
    (h : α + φ α = α * φ α * hf φ u u) : ∃ g : GL (Fin m) k, g.val = refl φ u α ∧ Uni φ g := by
  have e : ((refl φ u α).map φ)ᵀ = refl φ u (φ α) := by
    ext i j; simp [refl, vecMulVec_apply, one_apply, hu _, eq_comm, mul_comm, apply_ite φ]
  have e2 : refl φ u (φ α) * refl φ u α = 1 := by
    simp only [refl, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      vecMulVec_mul_vecMulVec, vecMulVec_smul]
    change _ - α • (_ - φ α • hf φ u u • _) = _
    rw [smul_sub, smul_smul, smul_smul, ← h, add_smul]; abel
  refine ⟨⟨_, _, mul_eq_one_comm.1 e2, e2⟩, rfl, (congrArg (· * refl φ u α) e).trans e2, fun i j => ?_⟩
  simp [refl, vecMulVec_apply, one_apply, hu _, hα, apply_ite φ]

theorem Uni.hf {g : GL (Fin m) k} (h : Uni φ g) (x y : Fin m → k) :
    hf φ (g.val *ᵥ x) (g.val *ᵥ y) = hf φ x y := by
  have : φ ∘ (g.val *ᵥ y) = (φ ∘ y) ᵥ* (g.val.map φ)ᵀ := by
    rw [vecMul_transpose]; funext i; exact RingHom.map_mulVec φ _ _ i
  rw [D.hf, this, dotProduct_mulVec, vecMul_vecMul, h.1, vecMul_one]; rfl

structure Fld (φ : k →+* k) : Prop where
  norm : ∀ n, φ n = n → n ≠ 0 → ∃ a, a * φ a = n ∧ φ (φ a) = a
  three : ∃ a b c, a * φ a = 1 ∧ b * φ b = 1 ∧ c * φ c = 1 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c
  big : ∃ n, φ n = n ∧ n ≠ 0 ∧ n ≠ 1

def HasRefl (φ : k →+* k) (H : Subgroup (GL (Fin m) k)) : Prop :=
  ∀ (g : GL (Fin m) k) u α, Rat φ u → hf φ u u ≠ 0 → g.val = refl φ u α → Uni φ g → g ∈ H

def Mv (H : Subgroup (GL (Fin m) k)) (T : Set (Fin m)) (v e : Fin m → k) : Prop :=
  ∃ s ∈ H, s.val *ᵥ v = e ∧ ∀ j ∉ T, s.val *ᵥ Pi.single j 1 = Pi.single j 1

theorem Mv.trans {H : Subgroup (GL (Fin m) k)} {T} {v w e : Fin m → k} (a : Mv H T v w)
    (b : Mv H T w e) : Mv H T v e := by
  obtain ⟨s, a1, a2, a3⟩ := a
  obtain ⟨r, b1, b2, b3⟩ := b
  exact ⟨r * s, mul_mem b1 a1, by rw [Units.val_mul, ← mulVec_mulVec, a2, b2],
    fun j hj => by rw [Units.val_mul, ← mulVec_mulVec, a3 j hj, b3 j hj]⟩

theorem mv_refl {H : Subgroup (GL (Fin m) k)} (hH : HasRefl φ H) {T : Set (Fin m)} {u v : Fin m → k}
    {α : k} (hu : Rat φ u) (hα : φ (φ α) = α) (h : α + φ α = α * φ α * hf φ u u)
    (h0 : hf φ u u ≠ 0) (hT : ∀ j ∉ T, u j = 0) : Mv H T v (v - (α * hf φ v u) • u) := by
  obtain ⟨g, e, hg⟩ := refl_uni hu hα h
  refine ⟨g, hH g u α hu h0 e hg, by rw [e, refl_mulVec], fun j hj => ?_⟩
  rw [e, refl_mulVec]; simp [hf, hT j hj]

theorem mv1 (F : Fld φ) {H : Subgroup (GL (Fin m) k)} (hH : HasRefl φ H) {T : Set (Fin m)}
    {v e : Fin m → k} (hv : Rat φ v) (he : Rat φ e) (v1 : hf φ v v = 1) (e1 : hf φ e e = 1)
    (vT : ∀ j ∉ T, v j = 0) (eT : ∀ j ∉ T, e j = 0) (ha : hf φ v e ≠ 0) : Mv H T v e := by
  set a := hf φ v e with haa
  have a2 : φ (φ a) = a := by rw [haa, hf_conj he, hf_conj hv]
  obtain ⟨c, c1, hc⟩ : ∃ c, c * φ c = 1 ∧ φ a * c ^ 2 - 2 * c + a ≠ 0 := by
    by_contra h; push Not at h
    obtain ⟨x, y, z, hx, hy, hz, xy, xz, yz⟩ := F.three
    have : φ a * ((x - y) * (x - z) * (y - z)) = 0 := by
      linear_combination (y - z) * h x hx - (x - z) * h y hy + (x - y) * h z hz
    simp [sub_eq_zero, xy, xz, yz, ha] at this
  have c0 : c ≠ 0 := left_ne_zero_of_mul_eq_one c1
  have c2 : φ c = c⁻¹ := eq_inv_of_mul_eq_one_right c1
  have c3 : φ (φ c) = c := by rw [c2, map_inv₀, c2, inv_inv]
  have hu : Rat φ (v - c • e) := fun i => by simp [hv i, he i, c3]
  have b1 : 1 - φ c * a ≠ 0 := fun h => hc (by
    have h' := congrArg φ h
    rw [map_sub, map_one, map_mul, c3, map_zero] at h'
    linear_combination (-c) * h' - c * h - a * c1)
  have b2 : 1 - c * φ a ≠ 0 := fun h => b1 (by simpa [a2] using congrArg φ h)
  have u1 : hf φ v (v - c • e) = 1 - φ c * a := by rw [hf_sub_r, hf_smul_r, v1]
  have u2 : hf φ (v - c • e) (v - c • e) = 2 - φ c * a - c * φ a := by
    rw [hf_sub_l, u1, hf_smul_l, hf_sub_r, hf_smul_r, e1, haa, hf_conj he]
    linear_combination c1
  have m1 := mv_refl hH (T := T) (v := v) (α := (1 - φ c * a)⁻¹) hu (by simp [c3, a2])
    (by rw [u2]; simp only [map_inv₀, map_sub, map_one, map_mul, c3]; field_simp; ring)
    (by rw [u2]; exact fun h => hc (by linear_combination (-c) * h - a * c1))
    (fun j hj => by simp [vT j hj, eT j hj])
  rw [u1, inv_mul_cancel₀ b1, one_smul, sub_sub_cancel] at m1
  have m2 := mv_refl hH (T := T) (v := c • e) (α := 1 - φ c) he (by simp [c3])
    (by rw [e1]; simp only [map_sub, map_one, c3]; linear_combination -c1) (by simp [e1]) eT
  rw [hf_smul_l, e1, ← sub_smul, show c - (1 - φ c) * (c * 1) = 1 by linear_combination c1,
    one_smul] at m2
  exact m1.trans m2

theorem mv (F : Fld φ) {H : Subgroup (GL (Fin m) k)} (hH : HasRefl φ H) {T : Set (Fin m)}
    {v e : Fin m → k} (hv : Rat φ v) (he : Rat φ e) (v1 : hf φ v v = 1) (e1 : hf φ e e = 1)
    (vT : ∀ j ∉ T, v j = 0) (eT : ∀ j ∉ T, e j = 0) : Mv H T v e := by
  by_cases ha : hf φ v e = 0
  swap; · exact mv1 F hH hv he v1 e1 vT eT ha
  have hb : hf φ e v = 0 := by rw [← hf_conj he, ha, map_zero]
  obtain ⟨n, n1, n2, n3⟩ := F.big
  obtain ⟨a, a1, a2⟩ := F.norm n n1 n2
  obtain ⟨b, b1, b2⟩ := F.norm (1 - n) (by simp [n1]) (sub_ne_zero.2 n3.symm)
  have hw : Rat φ (a • e + b • v) := fun i => by simp [hv i, he i, a2, b2]
  have w1 : hf φ (a • e + b • v) (a • e + b • v) = 1 := by
    simp only [hf_add_l, hf_add_r, hf_smul_l, hf_smul_r, ha, hb, v1, e1]
    linear_combination a1 + b1
  have wT : ∀ j ∉ T, (a • e + b • v) j = 0 := fun j hj => by simp [vT j hj, eT j hj]
  refine (mv1 F hH hv hw v1 w1 vT wT ?_).trans (mv1 F hH hw he w1 e1 wT eT ?_)
  · simp only [hf_add_r, hf_smul_r, ha, v1]
    simpa using left_ne_zero_of_mul (b1 ▸ sub_ne_zero.2 n3.symm)
  · simp only [hf_add_l, hf_smul_l, ha, e1]
    simpa using left_ne_zero_of_mul (a1 ▸ n2)

theorem rat_single (j : Fin m) : Rat φ (Pi.single j (1 : k)) := fun i => by
  simp [Pi.single_apply, apply_ite φ]
theorem hf_single (x : Fin m → k) (j : Fin m) : hf φ x (Pi.single j 1) = x j := by
  simp [hf, dotProduct, Pi.single_apply, apply_ite φ]

theorem gen (F : Fld φ) {H U : Subgroup (GL (Fin m) k)} (hH : HasRefl φ H) (hU : ∀ g, g ∈ U ↔ Uni φ g)
    (le : H ≤ U) : U ≤ H := by
  have : ∀ n : ℕ, ∀ g ∈ U, (∀ j : Fin m, n ≤ j.val → g.val *ᵥ Pi.single j 1 = Pi.single j 1) → g ∈ H := by
    intro n
    induction n with
    | zero =>
      intro g _ h
      have : g = 1 := Units.ext (by
        ext i j; simpa [one_apply, Pi.single_apply] using congrFun (h j (Nat.zero_le _)) i)
      exact this ▸ one_mem _
    | succ n ih =>
      intro g hg h
      by_cases hn : n < m
      swap; · exact ih g hg fun j hj => absurd j.2 (by omega)
      have ug := (hU g).1 hg
      obtain ⟨s, s1, s2, s3⟩ := mv F hH (T := {j | j.val ≤ n}) (v := g.val *ᵥ Pi.single ⟨n, hn⟩ 1)
        (e := Pi.single ⟨n, hn⟩ 1) (fun i => by simp [ug.2]) (rat_single _)
        (by rw [ug.hf, hf_single]; simp) (by rw [hf_single]; simp)
        (fun j hj => by
          have hj : n < j.val := not_le.1 hj
          rw [← hf_single (φ := φ) (g.val *ᵥ _) j, ← h j hj, ug.hf, hf_single, Pi.single_eq_of_ne]
          exact fun e => by simp [e] at hj)
        (fun j hj => Pi.single_eq_of_ne (fun e => by simp [e] at hj) _)
      refine (H.mul_mem_cancel_left s1).1 (ih _ (mul_mem (le s1) hg) fun j hj => ?_)
      rw [Units.val_mul, ← mulVec_mulVec]
      rcases hj.eq_or_lt with e | e
      · obtain rfl : j = ⟨n, hn⟩ := Fin.ext e.symm
        exact s2
      · rw [h j e, s3 j (not_le.2 e)]
  exact fun g hg => this m g hg fun j hj => absurd j.2 (by omega)

theorem refl_conj (F : Fld φ) {U : Subgroup (GL (Fin m) k)} (hU : ∀ g, g ∈ U ↔ Uni φ g)
    {g : GL (Fin m) k} {u α} (hu : Rat φ u) (h0 : hf φ u u ≠ 0) (e : g.val = refl φ u α) :
    ∃ s ∈ U, Mono (s * g * s⁻¹) 1 := by
  obtain ⟨a, a1, a2⟩ := F.norm _ (hf_conj hu) h0
  have a0 : a ≠ 0 := left_ne_zero_of_mul (a1 ▸ h0)
  have : Nonempty (Fin m) := by
    by_contra h; rw [not_nonempty_iff] at h; exact h0 (by simp [hf, dotProduct])
  let i : Fin m := Classical.arbitrary _
  obtain ⟨s, s1, s2, -⟩ := mv F (H := U) (fun g _ _ _ _ _ h => (hU g).2 h) (T := Set.univ)
    (v := a⁻¹ • u) (e := Pi.single i 1) (fun j => by simp [a2, hu j]) (rat_single _)
    (by rw [hf_smul_l, hf_smul_r, ← a1, map_inv₀]; have := (map_ne_zero φ).2 a0; field_simp)
    (by rw [hf_single]; simp) (by simp) (by simp)
  refine ⟨s, s1, fun x y hxy => ?_⟩
  have s3 : s.val *ᵥ u = a • Pi.single i 1 := by rw [← s2, mulVec_smul, smul_inv_smul₀ a0]
  have s4 : s.val *ᵥ (s⁻¹.val *ᵥ Pi.single y 1) = Pi.single y 1 := by
    rw [mulVec_mulVec, s.mul_inv, one_mulVec]
  have : (s * g * s⁻¹).val *ᵥ Pi.single y 1 =
      Pi.single y 1 - (α * hf φ (Pi.single y 1) (a • Pi.single i 1)) • a • Pi.single i 1 := by
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, e, refl_mulVec, mulVec_sub,
      mulVec_smul, ← ((hU s).1 s1).hf, s4, s3]
  have := congrFun this x
  rw [hf_smul_r, hf_single] at this
  simp only [mulVec_single_one, col_apply] at this
  rw [this]
  have hxy : x ≠ y := hxy
  by_cases c : x = i
  · subst c; simp [hxy]
  · simp [hxy, c]

end LarsenPink.D
end
section

open scoped MatrixGroups Matrix
open Matrix

namespace LarsenPink.D
variable {m : ℕ} {k : Type} [Field k]

def pm (σ : Equiv.Perm (Fin m)) : GL (Fin m) k :=
  ⟨σ⁻¹.permMatrix k, σ.permMatrix k, by rw [← permMatrix_mul]; simp, by rw [← permMatrix_mul]; simp⟩

theorem permMatrix_val_apply₃ (σ : Equiv.Perm (Fin m)) (i j : Fin m) :
    (pm σ : GL (Fin m) k).val i j = if i = σ j then 1 else 0 := by
  simp [pm, PEquiv.toMatrix_apply, Equiv.symm_apply_eq]
theorem permMatrix_inv_val_apply₃ (σ : Equiv.Perm (Fin m)) (i j : Fin m) :
    (pm σ : GL (Fin m) k)⁻¹.val i j = if j = σ i then 1 else 0 := by
  simp [pm, PEquiv.toMatrix_apply, eq_comm]
theorem pm_conj_dU (σ : Equiv.Perm (Fin m)) (a : Fin m → kˣ) :
    pm σ * dU (a ∘ σ) * (pm σ)⁻¹ = dU a := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  simp only [Units.val_mul, diagUnit_val₂, mul_diagonal, diagonal_mul, permMatrix_val_apply₃]
  split_ifs with h <;> simp [h]
theorem det_diagUnit (a : Fin m → kˣ) : GeneralLinearGroup.det (dU a) = ∏ i, a i :=
  Units.ext (by simp [diagUnit_val₂])

variable {l f : ℕ} [Fact l.Prime] [CharP k l] {F' : GL (Fin m) k →* GL (Fin m) k}

theorem kind_basic (h : Kind (l ^ f) F') : ∃ ψ : kˣ →* kˣ,
    ((∀ c, ψ c = c ^ l ^ f) ∨ ∀ c, ψ c = c⁻¹ ^ l ^ f) ∧ (∀ a, F' (dU a) = dU (ψ ∘ a)) ∧
    (∀ σ, F' (pm σ) = pm σ) ∧ ∀ g, GeneralLinearGroup.det (F' g) = ψ (GeneralLinearGroup.det g) := by
  have q0 : l ^ f ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  have d : ∀ g : GL (Fin m) k, (g.val.map (· ^ l ^ f)).det = g.val.det ^ l ^ f := fun g =>
    ((iterateFrobenius k l f).map_det g.val).symm
  rcases h with h | h
  · refine ⟨powMonoidHom (l ^ f), .inl fun _ => rfl, fun a => Units.ext ?_, fun σ => Units.ext ?_,
      fun g => Units.ext ?_⟩
    · rw [h, diagUnit_val₂, diagonal_map (by exact zero_pow q0)]; simp [diagUnit_val₂]
    · rw [h]; ext i j; simp [permMatrix_val_apply₃, zero_pow q0]
    · simp [h, d]
  · refine ⟨(powMonoidHom (l ^ f)).comp invMonoidHom, .inr fun _ => rfl, fun a => Units.ext ?_,
      fun σ => Units.ext ?_, fun g => Units.ext ?_⟩
    · rw [h, ← map_inv, diagUnit_val₂, diagonal_map (by exact zero_pow q0)]; simp [diagUnit_val₂]
    · rw [h]; ext i j; rw [transpose_apply, map_apply, permMatrix_inv_val_apply₃, permMatrix_val_apply₃]; simp [zero_pow q0]
    · rw [GeneralLinearGroup.val_det_apply, h, det_transpose, d]; simp

theorem dU_injective : Function.Injective (dU (m := m) (k := k)) := fun a b e => funext fun i =>
  Units.ext (by
    have : (dU a).val i i = (dU b).val i i := by rw [e]
    simpa [diagUnit_val₂] using this)

theorem mem_fix {A : Type} [Group A] {F : A →* A} {g : A} : g ∈ fix F ↔ F g = g := Iff.rfl

theorem exists_S (h : Kind (l ^ f) F') (i₀ : Fin m) : ∃ S : Subgroup (GL (Fin m) k),
    S ≤ fix F' ∧ ⁅fix F', fix F'⁆ ≤ S ∧ (∀ g ∈ fix F', Mono g 1 → g ∈ S) ∧
    (∀ s ∈ fix F', ∀ g ∈ fix F', s * g * s⁻¹ ∈ S → g ∈ S) ∧
    S ⊓ GeneralLinearGroup.det.ker ≤ ⁅fix F', fix F'⁆ := by
  obtain ⟨ψ, -, h1, h2, h3⟩ := kind_basic h
  have hs : ∀ (i : Fin m) (c : kˣ), ψ c = c → dU (Pi.mulSingle i c) ∈ fix F' := fun i c hc => by
    rw [mem_fix, h1]; congr 1; funext j; simp [Pi.mulSingle_apply, apply_ite ψ, hc]
  let δ : fix F' →* fix F' := ((dU.comp (MonoidHom.mulSingle (fun _ => kˣ) i₀)).comp
    (GeneralLinearGroup.det.comp (fix F').subtype)).codRestrict _ fun g =>
      hs _ _ (by rw [MonoidHom.comp_apply, ← h3]; exact congrArg _ g.2)
  let S := (Abelianization.of (G := fix F')).eqLocus (Abelianization.of.comp δ)
  have cm : (commutator (fix F')).map (fix F').subtype = ⁅fix F', fix F'⁆ := by
    rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have cj : ∀ s g : fix F', s * g * s⁻¹ ∈ S → g ∈ S := fun s g e => by
    have e : Abelianization.of _ = (Abelianization.of.comp δ) _ := e
    change Abelianization.of _ = (Abelianization.of.comp δ) _
    simpa using e
  refine ⟨S.map (fix F').subtype, Subgroup.map_subtype_le _, ?_, fun g hg hm => ?_,
    fun s a g b ⟨x, hx, e⟩ => ⟨⟨g, b⟩, cj ⟨s, a⟩ _ ((Subtype.ext e : x = ⟨s, a⟩ * ⟨g, b⟩ * ⟨s, a⟩⁻¹) ▸ hx), rfl⟩, ?_⟩
  · rw [← cm]
    refine Subgroup.map_mono fun g hg => ?_
    exact ((Abelianization.commutator_subset_ker _ hg).trans
      (Abelianization.commutator_subset_ker (Abelianization.of.comp δ) hg).symm :)
  · obtain ⟨a, rfl⟩ := hm.exists_eq_diagUnit
    have ha : ∀ i, ψ (a i) = a i := fun i => congrFun (dU_injective ((h1 a).symm.trans hg)) i
    let T := (S.map (fix F').subtype).comap dU
    change a ∈ T
    rw [← Finset.univ_prod_mulSingle a]
    refine prod_mem fun i _ => ⟨⟨_, hs i _ (ha i)⟩, cj ⟨pm (Equiv.swap i i₀), h2 _⟩ _ ?_, rfl⟩
    have : (⟨pm (Equiv.swap i i₀), h2 _⟩ * ⟨_, hs i _ (ha i)⟩ * (⟨pm (Equiv.swap i i₀), h2 _⟩)⁻¹ :
        fix F') = ⟨_, hs i₀ _ (ha i)⟩ := Subtype.ext (by
      refine Eq.trans ?_ (pm_conj_dU (Equiv.swap i i₀) _)
      change _ * dU _ * _ = _
      congr 3; funext j
      simp [Pi.mulSingle_apply, Equiv.swap_apply_eq_iff])
    rw [this]
    change _ = Abelianization.of (δ _)
    congr 1
    refine Subtype.ext ?_
    change _ = dU (Pi.mulSingle i₀ (GeneralLinearGroup.det (dU _)))
    simp [det_diagUnit]
  · rintro _ ⟨⟨g, hg, rfl⟩, hd⟩
    rw [← cm]
    refine ⟨g, ?_, rfl⟩
    have : δ g = 1 := Subtype.ext (by
      have hd : GeneralLinearGroup.det g.1 = 1 := hd
      change dU (Pi.mulSingle i₀ (GeneralLinearGroup.det g.1)) = 1
      simp [hd])
    have hg : Abelianization.of g = Abelianization.of (δ g) := hg
    rw [this, map_one] at hg
    exact (Abelianization.ker_of _).le hg

theorem prim [IsAlgClosed k] {n : ℕ} (hn : ¬ l ∣ n) : ∃ ζ : k, IsPrimitiveRoot ζ n := by
  have : NeZero (n : k) := ⟨fun h => hn ((CharP.cast_eq_zero_iff k l n).1 h)⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot k n

theorem not_dvd_succ (hf : f ≠ 0) : ¬ l ∣ l ^ f + 1 := fun h =>
  (Fact.out : l.Prime).one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_pow_self l hf)).1 h))
theorem not_dvd_pred (hf : f ≠ 0) : ¬ l ∣ l ^ f - 1 := fun h =>
  (Fact.out : l.Prime).one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h).1 (by
    rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : l.Prime).pos)]; exact dvd_pow_self l hf)))

theorem fld [IsAlgClosed k] (hq : 23 ≤ l ^ f) : Fld (iterateFrobenius k l f) := by
  have hf : f ≠ 0 := by rintro rfl; simp at hq
  refine ⟨fun n h h0 => ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq n (Nat.succ_pos (l ^ f))
    have e : a * iterateFrobenius k l f a = n := by rw [← ha, pow_succ']; rfl
    refine ⟨a, e, mul_left_cancel₀ ((map_ne_zero (iterateFrobenius k l f)).2
      (left_ne_zero_of_mul (e ▸ h0))) ?_⟩
    rw [← map_mul, e, h, mul_comm, e]
  · obtain ⟨ζ, h⟩ := prim (k := k) (not_dvd_succ hf)
    have e : ∀ i : ℕ, ζ ^ i * iterateFrobenius k l f (ζ ^ i) = 1 := fun i => by
      rw [iterateFrobenius_def, ← pow_succ', ← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
    refine ⟨_, _, _, e 0, e 1, e 2, fun x => ?_, fun x => ?_, fun x => ?_⟩ <;>
      simpa using h.pow_inj (by omega) (by omega) x
  · obtain ⟨ζ, h⟩ := prim (k := k) (not_dvd_pred hf)
    refine ⟨ζ, ?_, h.ne_zero (by omega), h.ne_one (by omega)⟩
    rw [iterateFrobenius_def, show l ^ f = l ^ f - 1 + 1 by omega, pow_succ, h.pow_eq_one, one_mul]

theorem uni_iff (h : ∀ g, (F' g).val = (g⁻¹.val.map (· ^ l ^ f))ᵀ) (g : GL (Fin m) k) :
    g ∈ fix F' ↔ Uni (iterateFrobenius k l f) g := by
  have e : ∀ g, F' g = g ↔ (g.val.map (iterateFrobenius k l f))ᵀ * g.val = 1 := fun g => by
    have := h g⁻¹
    rw [inv_inv] at this
    rw [← show _ = (g.val.map (iterateFrobenius k l f))ᵀ from this, ← Units.val_mul, Units.val_eq_one,
      map_inv, inv_mul_eq_one]
  refine ⟨fun hg => ⟨(e g).1 hg, fun i j => ?_⟩, fun hg => (e g).2 hg.1⟩
  have h1 := congrFun (congrFun (h g) i) j
  have h2 := congrFun (congrFun (h g⁻¹) j) i
  rw [mem_fix.1 hg] at h1
  rw [mem_fix.1 (inv_mem hg), inv_inv] at h2
  exact (congrArg (· ^ l ^ f) h2.symm).trans h1.symm

end LarsenPink.D

namespace LarsenPink
open D
theorem der : Der := by
  intro m l f k _ _ _ F' hm hl hq h
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨S, s1, s2, s3, s4, s5⟩ := exists_S h ⟨0, by omega⟩
  refine le_antisymm (le_inf (Subgroup.commutator_le_self _) ?_) (le_trans (inf_le_inf_right _ ?_) s5)
  · refine Subgroup.commutator_le.2 fun a _ b _ => ?_
    simp [commutatorElement_def]
  rcases h with h | h
  · let K := (iterateFrobenius k l f).eqLocusField (RingHom.id k)
    have lift : ∀ (M : Matrix (Fin m) (Fin m) K) (z : GL (Fin m) k), z.val = M.map K.subtype →
        z ∈ fix F' := fun M z e => Units.ext (by
          change _ = z.val; rw [h, e]; ext i j; exact (M i j).2)
    have tv : ∀ i j hij (c : K), tv0 i j hij (c : k) ∈ fix F' := fun i j hij c =>
      lift (transvection i j c) _ (by
        simp only [elemTransvection_val, transvection, Matrix.map_add, map_add, Matrix.map_single, map_zero, map_one,
          Matrix.map_one, implies_true]; rfl)
    intro g hg
    let M : Matrix (Fin m) (Fin m) K := fun i j =>
      ⟨g.val i j, (congrFun (congrFun (h g) i) j).symm.trans (by rw [mem_fix.1 hg]; rfl)⟩
    have dt : ∀ M : Matrix (Fin m) (Fin m) K, (M.map K.subtype).det = K.subtype M.det := fun M =>
      (K.subtype.map_det M).symm
    obtain ⟨z, hz, e⟩ := diagonal_transvection_induction_of_det_ne_zero
      (fun M => ∃ z ∈ S, z.val = M.map K.subtype) M
      (fun e => g.det_ne_zero ((dt M).trans (by rw [e, map_zero])))
      (fun D hD => ⟨GeneralLinearGroup.mkOfDetNeZero ((diagonal D).map K.subtype) (by rw [dt]; exact (map_ne_zero _).2 hD),
        s3 _ (lift _ _ rfl) fun _ _ h => congrArg K.subtype (diagonal_apply_ne _ h), rfl⟩)
      (fun t => ⟨tv0 t.i t.j t.hij (t.c : k), by
        obtain ⟨x, h1, h2⟩ : ∃ x : Fin m, x ≠ t.i ∧ x ≠ t.j := by
          by_contra c; push Not at c
          have := Finset.card_le_card (s := Finset.univ) (t := {t.i, t.j}) fun x _ => by
            by_cases w : x = t.i
            · simp [w]
            · simp [c x w]
          have := Finset.card_le_two (a := t.i) (b := t.j)
          simp at *; omega
        rw [elemTransvection_eq_commutator h1.symm h2 t.hij]
        exact s2 (Subgroup.commutator_mem_commutator (tv _ _ _ _) (tv _ _ _ 1)), by
        simp only [elemTransvection_val, TransvectionStruct.toMatrix, transvection, Matrix.map_add, map_add,
          Matrix.map_single, map_zero, map_one, Matrix.map_one, implies_true]; rfl⟩)
      (fun _ _ _ _ ⟨a, ha, e⟩ ⟨b, hb, e'⟩ => ⟨a * b, mul_mem ha hb, by
        rw [Matrix.map_mul, ← e, ← e']; rfl⟩)
    rwa [show g = z from Units.ext e.symm]
  · refine gen (fld hq) (fun g u α hu h0 e hg => ?_) (uni_iff h) s1
    obtain ⟨s, hs, hm⟩ := refl_conj (fld hq) (uni_iff h) hu h0 e
    have hg := (uni_iff h g).2 hg
    exact s4 s hs g hg (s3 _ (mul_mem (mul_mem hs hg) (inv_mem hs)) hm)

end LarsenPink
end
section

open scoped MatrixGroups Matrix
open Matrix Matrix.ProjGenLinGroup

namespace LarsenPink.D
variable {m : ℕ} {k : Type} [Field k]
variable {l f : ℕ} [Fact l.Prime] [CharP k l] {F' : GL (Fin m) k →* GL (Fin m) k}

def IsMatrixEigenvalue (g : GL (Fin m) k) (a : kˣ) : Prop := (g.val - (a : k) • 1).det = 0

theorem IsMatrixEigenvalue.inv {g : GL (Fin m) k} {a : kˣ} (h : IsMatrixEigenvalue g a) : IsMatrixEigenvalue g⁻¹ a⁻¹ := by
  have : g⁻¹.val - ((a⁻¹ : kˣ) : k) • 1 = (-((a⁻¹ : kˣ) : k)) • (g⁻¹.val * (g.val - (a : k) • 1)) := by
    rw [mul_sub, g.inv_mul, mul_smul_comm, smul_sub, smul_smul]; simp; abel
  rw [IsMatrixEigenvalue, this, det_smul, det_mul, h]; simp

theorem IsMatrixEigenvalue.conj {g : GL (Fin m) k} {a : kˣ} (h : IsMatrixEigenvalue g a) (Y : GL (Fin m) k) : IsMatrixEigenvalue (Y * g * Y⁻¹) a := by
  have : (Y * g * Y⁻¹).val - (a : k) • 1 = Y.val * (g.val - (a : k) • 1) * Y⁻¹.val := by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, Y.mul_inv]; rfl
  rw [IsMatrixEigenvalue, this, det_mul, det_mul, h]; simp

theorem IsMatrixEigenvalue.smul {g : GL (Fin m) k} {a : kˣ} (h : IsMatrixEigenvalue g a) (c : kˣ) :
    IsMatrixEigenvalue (g * GeneralLinearGroup.scalar _ c) (c * a) := by
  have : (g * GeneralLinearGroup.scalar _ c).val - ((c * a : kˣ) : k) • 1 =
      (c : k) • (g.val - (a : k) • 1) := by
    rw [smul_sub, smul_smul]; congr 1; ext i j; simp [mul_comm]
  rw [IsMatrixEigenvalue, this, det_smul, h]; simp

theorem eigenvalue_diagUnit_iff (v : Fin m → kˣ) (a : kˣ) : IsMatrixEigenvalue (dU v) a ↔ ∃ i, v i = a := by
  rw [IsMatrixEigenvalue, diagUnit_val₂, ← diagonal_one, ← diagonal_smul, diagonal_sub, det_diagonal, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, Units.ext_iff]

theorem IsMatrixEigenvalue.frob {g : GL (Fin m) k} {a : kˣ} (h : IsMatrixEigenvalue g a) :
    (g.val.map (· ^ l ^ f) - ((a ^ l ^ f : kˣ) : k) • 1).det = 0 := by
  have := (iterateFrobenius k l f).map_det (g.val - (a : k) • 1)
  rw [h, map_zero] at this
  rw [this]; congr 1; ext i j
  simp [iterateFrobenius_def, one_apply, sub_pow_char_pow, apply_ite (· ^ l ^ f),
    zero_pow (pow_ne_zero f (Fact.out : l.Prime).ne_zero)]

theorem kind_int (h : Kind (l ^ f) F') : ∃ ε : ℤ, (ε = l ^ f ∨ ε = -l ^ f) ∧
    (∀ a, F' (dU a) = dU fun i => a i ^ ε) ∧ (∀ σ, F' (pm σ) = pm σ) ∧
    (∀ g, GeneralLinearGroup.det (F' g) = GeneralLinearGroup.det g ^ ε) ∧
    ∀ g a, IsMatrixEigenvalue g a → IsMatrixEigenvalue (F' g) (a ^ ε) := by
  have key : ∀ ε : ℤ, (∀ a, F' (dU a) = dU fun i => a i ^ ε) →
      ∀ g, GeneralLinearGroup.det (F' g) = GeneralLinearGroup.det g ^ ε := fun ε e g => by
    obtain ⟨ψ, -, h1, -, h3⟩ := kind_basic h
    rcases isEmpty_or_nonempty (Fin m) with _ | ⟨⟨i⟩⟩
    · rw [Subsingleton.elim (F' g) 1, Subsingleton.elim g 1]; simp
    · rw [h3]; exact congrFun (dU_injective ((h1 fun _ => _).symm.trans (e _))) i
  obtain ⟨ψ, -, -, h2, -⟩ := kind_basic h
  have q0 : l ^ f ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  rcases h with h | h
  · have e : ∀ a, F' (dU a) = dU fun i => a i ^ ((l : ℤ) ^ f) := fun a => Units.ext (by
      rw [h, diagUnit_val₂, diagonal_map (by exact zero_pow q0), ← Nat.cast_pow, diagUnit_val₂]; simp only [zpow_natCast, Units.val_pow_eq_pow_val])
    refine ⟨_, .inl rfl, e, h2, key _ e, fun g a x => ?_⟩
    rw [IsMatrixEigenvalue, h, ← Nat.cast_pow, zpow_natCast]; exact x.frob
  · have e : ∀ a, F' (dU a) = dU fun i => a i ^ (-(l : ℤ) ^ f) := fun a => Units.ext (by
      rw [h, ← map_inv, diagUnit_val₂, diagonal_map (by exact zero_pow q0), ← Nat.cast_pow, diagUnit_val₂]
      simp only [_root_.zpow_neg, zpow_natCast, Units.val_pow_eq_pow_val, ← inv_pow, Pi.inv_apply,
        diagonal_transpose])
    refine ⟨_, .inr rfl, e, h2, key _ e, fun g a x => ?_⟩
    rw [IsMatrixEigenvalue, h, ← Nat.cast_pow, _root_.zpow_neg, zpow_natCast, ← inv_pow, ← det_transpose, transpose_sub,
      transpose_transpose, transpose_smul, transpose_one]
    exact x.inv.frob

theorem scalar_eq (c : kˣ) : GeneralLinearGroup.scalar (Fin m) c = dU fun _ => c := Units.ext rfl

theorem q_big {t : ℕ} (h : Kind (l ^ f) F') (hf : 0 < f) (hm : 3 ≤ m) (ht : t.Prime)
    (h23 : 23 ^ m ^ 2 < t) {v : Fin m → kˣ} (hv : dU v ^ t = 1) (inj : Function.Injective v)
    {Y : GL (Fin m) k} {c : kˣ}
    (e : F' (Y * dU v * Y⁻¹) * GeneralLinearGroup.scalar _ c = Y * dU v * Y⁻¹) : 23 ≤ l ^ f := by
  obtain ⟨ε, hε, -, -, -, h4⟩ := kind_int h
  have q2 : 2 ≤ l ^ f := (Fact.out : l.Prime).two_le.trans (Nat.le_self_pow hf.ne' l)
  have ab : ε.natAbs = l ^ f := by rcases hε with rfl | rfl <;> simp [Int.natAbs_pow]
  have : ∀ i, ∃ j, v j = c * v i ^ ε := fun i => by
    have := ((h4 _ _ (((eigenvalue_diagUnit_iff v _).2 ⟨i, rfl⟩).conj Y)).smul c)
    rw [e] at this
    simpa [mul_assoc, eigenvalue_diagUnit_iff] using this.conj Y⁻¹
  choose π hπ using this
  have fr : ∀ a : kˣ, a ^ ε = 1 → a = 1 := fun a ha => by
    have : a ^ l ^ f = 1 := by rw [← ab]; exact (pow_natAbs_eq_one).2 ha
    exact Units.ext ((iterateFrobenius k l f).injective (by
      rw [Units.val_one, map_one, iterateFrobenius_def, ← Units.val_pow_eq_pow_val, this]; rfl))
  have r : ∀ i j, v (π i) / v (π j) = (v i / v j) ^ ε := fun i j => by
    rw [hπ, hπ, mul_div_mul_left_eq_div, div_zpow]
  have pi : Function.Injective π := fun i j e =>
    inj (div_eq_one.1 (fr _ (by rw [← r, e, div_self'])))
  let p : Fin m × Fin m := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have it : ∀ n : ℕ, v ((Prod.map π π)^[n] p).1 / v ((Prod.map π π)^[n] p).2 =
      (v p.1 / v p.2) ^ ε ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', Prod.map_fst, Prod.map_snd, r, ih, pow_succ, _root_.zpow_mul]
  set n := Function.minimalPeriod (Prod.map π π) p
  have n0 : 0 < n := Function.minimalPeriod_pos_of_mem_periodicPts ((pi.prodMap pi).mem_periodicPts p)
  have n1 : n ≤ m ^ 2 := Function.minimalPeriod_le_card.trans (by simp [sq])
  have h1 := it n
  rw [Function.iterate_minimalPeriod] at h1
  have : Fact t.Prime := ⟨ht⟩
  have vt : ∀ i, v i ^ t = 1 := fun i => congrFun (dU_injective ((map_pow dU v t).trans (hv.trans (map_one dU).symm))) i
  have o : orderOf (v p.1 / v p.2) = t := orderOf_eq_prime (by rw [div_pow, vt, vt, div_one])
    fun e => by simpa [p] using inj (div_eq_one.1 e)
  have dv : (t : ℤ) ∣ ε ^ n - 1 := by
    rw [← o, orderOf_dvd_iff_zpow_eq_one, _root_.zpow_sub, ← h1]; simp
  have a1 : (ε ^ n).natAbs = (l ^ f) ^ n := by rw [Int.natAbs_pow, ab]
  have a2 : 2 ≤ (l ^ f) ^ n := q2.trans (Nat.le_self_pow n0.ne' _)
  have a3 := Nat.le_of_dvd (by omega) (Int.natCast_dvd.1 dv)
  by_contra hq
  have a4 : (l ^ f) ^ n ≤ 22 ^ m ^ 2 :=
    (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right (by norm_num) n1)
  have a5 : 22 ^ m ^ 2 < 23 ^ m ^ 2 := Nat.pow_lt_pow_left (by norm_num) (by positivity)
  omega

theorem lang_Z [IsAlgClosed k] (h : Kind (l ^ f) F') (hf : 0 < f) {g : GL (Fin m) k}
    (e : mk (F' g) = mk g) : ∃ u ∈ fix F', mk u = mk g := by
  obtain ⟨ε, hε, h1, -⟩ := kind_int h
  obtain ⟨c, hc⟩ := mk_eq_mk_iff.1 e
  have q2 : 2 ≤ l ^ f := (Fact.out : l.Prime).two_le.trans (Nat.le_self_pow hf.ne' l)
  have rt : ∀ (n : ℕ) (c : kˣ), 0 < n → ∃ z : kˣ, z ^ n = c := fun n c hn => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (c : k) hn
    exact ⟨Units.mk0 z (by rintro rfl; exact c.ne_zero (by rw [← hz, zero_pow hn.ne'])), Units.ext hz⟩
  obtain ⟨z, hz⟩ : ∃ z : kˣ, z ^ ε = c * z := by
    rcases hε with rfl | rfl
    · obtain ⟨z, rfl⟩ := rt (l ^ f - 1) c (by omega)
      exact ⟨z, by rw [← Nat.cast_pow, zpow_natCast, ← pow_succ, Nat.sub_add_cancel (by omega)]⟩
    · obtain ⟨z, rfl⟩ := rt (l ^ f + 1) c (by omega)
      exact ⟨z⁻¹, by rw [← Nat.cast_pow, _root_.inv_zpow', neg_neg, zpow_natCast, pow_succ]; simp⟩
  refine ⟨g * GeneralLinearGroup.scalar _ z, ?_, by simp⟩
  rw [mem_fix, map_mul, scalar_eq, h1, hz, ← scalar_eq, map_mul, ← mul_assoc, hc, scalar_eq]

theorem exists_noncommuting_special [IsAlgClosed k] (h : Kind (l ^ f) F') (hq : 23 ≤ l ^ f) (hm : 3 ≤ m) :
    ∃ a ∈ fix F' ⊓ GeneralLinearGroup.det.ker, ∃ b ∈ fix F' ⊓ GeneralLinearGroup.det.ker,
      mk (a * b) ≠ mk (b * a) := by
  obtain ⟨ε, hε, h1, h2, -⟩ := kind_int h
  have hf : f ≠ 0 := by rintro rfl; simp at hq
  obtain ⟨c, c1, c2⟩ : ∃ c : kˣ, c ^ ε = c ∧ c ^ 3 ≠ 1 := by
    have key : ∀ n, ¬ l ∣ n → 3 < n → ∃ c : kˣ, c ^ n = 1 ∧ c ^ 3 ≠ 1 := fun n a b => by
      obtain ⟨ζ, hζ⟩ := prim (k := k) a
      exact ⟨Units.mk0 ζ (hζ.ne_zero (by omega)), Units.ext hζ.pow_eq_one,
        fun e => hζ.pow_ne_one_of_pos_of_lt (by norm_num) b (congrArg Units.val e)⟩
    rcases hε with rfl | rfl
    · obtain ⟨c, a, b⟩ := key _ (not_dvd_pred (l := l) hf) (by omega)
      refine ⟨c, ?_, b⟩
      rw [← Nat.cast_pow, zpow_natCast, show l ^ f = l ^ f - 1 + 1 by omega, pow_succ, a, one_mul]
    · obtain ⟨c, a, b⟩ := key _ (not_dvd_succ (l := l) hf) (by omega)
      refine ⟨c, ?_, b⟩
      rw [← Nat.cast_pow, _root_.zpow_neg, zpow_natCast, inv_eq_iff_mul_eq_one, ← pow_succ, a]
  obtain ⟨i, j, n, ij, jn, ni⟩ : ∃ i j n : Fin m, i ≠ j ∧ j ≠ n ∧ n ≠ i :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp, by simp, by simp⟩
  let σ := Equiv.swap i j * Equiv.swap j n
  let v : Fin m → kˣ := Pi.mulSingle i c * Pi.mulSingle j c⁻¹
  refine ⟨pm σ, ⟨h2 σ, Units.ext ?_⟩, dU (v ∘ σ), ⟨?_, ?_⟩, fun e => c2 ?_⟩
  · simp [pm, σ, ij, jn]
  · refine (h1 _).trans (congrArg dU (funext fun x => ?_))
    simp [v, Pi.mulSingle_apply, mul_zpow, apply_ite (· ^ ε), c1]
  · change _ = 1
    rw [det_diagUnit, show ∏ x, (v ∘ σ) x = ∏ x, v x from Equiv.prod_comp σ v]
    simp [v, Finset.prod_mul_distrib]
  · rw [map_mul, map_mul, ← mul_inv_eq_iff_eq_mul, ← map_inv, ← map_mul, ← map_mul, pm_conj_dU] at e
    obtain ⟨z, hz⟩ := mk_eq_mk_iff.1 e
    rw [scalar_eq, ← map_mul] at hz
    have a := congrFun (dU_injective hz) i
    have b := congrFun (dU_injective hz) j
    simp [v, σ, Equiv.swap_apply_def, ij, jn, ni, ij.symm, jn.symm, ni.symm] at a b
    rw [inv_mul_eq_one.1 b, ← mul_inv_eq_one, inv_inv, ← inv_mul_eq_one.1 b] at a
    rw [← a]; simp [pow_succ]

end LarsenPink.D
end
section

open scoped MatrixGroups Matrix commutatorElement
open Matrix Matrix.ProjGenLinGroup

namespace LarsenPink
open D

theorem fin7 (hd : Der) : Fin7 := by
  intro m l f t k _ _ _ F F' Γ x Y hm _ hl hf hK hY ht h23 hx hxt hxm hxi hs l1 l2
  have : Fact l.Prime := ⟨hl⟩
  let e : GL (Fin m) k →* PGL(Fin m, k) := mk.comp (MulAut.conj Y).toMonoidHom
  have ee : ∀ g, e g = mk (Y * g * Y⁻¹) := fun _ => rfl
  have e2 : ∀ a b, e a = e b ↔ mk a = mk b := fun a b => by simp [ee]
  have ek : e.ker = Subgroup.center _ := by
    ext g; rw [MonoidHom.mem_ker, ← map_one e, e2, map_one, mk_eq_one]
  have fx : fix F = (fix F').map e := by
    ext g
    obtain ⟨g, rfl⟩ : ∃ a, e a = g := by
      obtain ⟨a, rfl⟩ := mk_surjective g
      exact ⟨Y⁻¹ * a * Y, by simp [ee, mul_assoc]⟩
    constructor
    · intro h
      obtain ⟨u, hu, h⟩ := lang_Z hK hf ((e2 _ _).1 ((hY g).symm.trans h))
      exact ⟨u, hu, (e2 _ _).2 h⟩
    · rintro ⟨u, hu, h⟩
      rw [← h, mem_fix, ee, hY, mem_fix.1 hu]
  have eΓ : Γ.map mk = (Γ.map (MulAut.conj Y⁻¹).toMonoidHom).map e := by
    rw [Subgroup.map_map]; congr 1; ext1 g; simp [ee, mul_assoc]
  obtain ⟨v, rfl⟩ := hxm.exists_eq_diagUnit
  have inj : Function.Injective v := fun i j h => hxi (by simp [diagUnit_val₂, h])
  have x1 : e (Y⁻¹ * dU v * Y⁻¹⁻¹) = mk (dU v) := by simp [ee, mul_assoc]
  have hq : 23 ≤ l ^ f := by
    have : F (mk (dU v)) = mk (dU v) := l2 ⟨_, hx, rfl⟩
    rw [← x1] at this
    obtain ⟨c, hc⟩ := mk_eq_mk_iff.1 ((e2 _ _).1 ((hY _).symm.trans this))
    exact q_big hK hf hm ht h23 hxt inj hc
  have der := hd m l f k F' hm hl hq hK
  set N₀ := fix F' ⊓ GeneralLinearGroup.det.ker with hN
  rw [fx, ← Subgroup.map_commutator, der] at hs l1
  have na : ¬ IsMulCommutative (N₀.map e) := fun h => by
    obtain ⟨a, ha, b, hb, ne⟩ := exists_noncommuting_special hK hq hm
    refine ne ((e2 _ _).1 ?_)
    rw [map_mul, map_mul]
    exact congrArg Subtype.val (h.is_comm.comm ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩)
  have c0 : Subgroup.center (N₀.map e) = ⊥ :=
    (hs.eq_bot_or_eq_top_of_normal _ inferInstance).resolve_right fun h =>
      na ⟨⟨fun a b => Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top b) a⟩⟩
  have c1 : commutator (N₀.map e) = ⊤ :=
    (hs.eq_bot_or_eq_top_of_normal _ inferInstance).resolve_left fun h => by
      rw [commutator_eq_bot_iff_center_eq_top, c0] at h
      exact bot_ne_top h
  have c2 : (⁅N₀, N₀⁆ : Subgroup _).map e = N₀.map e := by
    have := congrArg (Subgroup.map (N₀.map e).subtype) c1
    rwa [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype,
      ← Subgroup.map_commutator] at this
  have kc : (e.subgroupMap N₀).ker = Subgroup.center N₀ := by
    ext g
    constructor
    · intro h
      have : g.1 ∈ e.ker := congrArg Subtype.val h
      rw [ek] at this
      exact Subgroup.mem_center_iff.2 fun a => Subtype.ext (Subgroup.mem_center_iff.1 this a)
    · intro h
      have : e.subgroupMap N₀ g ∈ Subgroup.center (N₀.map e) := Subgroup.mem_center_iff.2 fun a => by
        obtain ⟨a, rfl⟩ := e.subgroupMap_surjective N₀ a
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 h a]
      rwa [c0] at this
  let iso : N₀ ⧸ Subgroup.center N₀ ≃* N₀.map e := (QuotientGroup.quotientMulEquivOfEq kc.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (e.subgroupMap_surjective N₀))
  obtain ⟨ε, -, h1, -, h3, -⟩ := kind_int hK
  have hdet : ∀ u ∈ fix F', GeneralLinearGroup.det u ^ ε = GeneralLinearGroup.det u := fun u hu => by
    rw [← h3, mem_fix.1 hu]
  refine ⟨f, F', N₀, Y⁻¹, hq, hK, rfl, ?_, ?_, ?_, der, iso.isSimpleGroup, ?_⟩
  · rw [← ek, ← Subgroup.comap_map_eq, ← eΓ]; exact Subgroup.map_le_iff_le_comap.1 l1
  · rw [← ek, ← Subgroup.comap_map_eq, ← fx, ← Subgroup.map_le_iff_le_comap, ← eΓ]; exact l2
  · refine le_antisymm (Subgroup.commutator_le_self _) (der.ge.trans ?_)
    have nN : ∀ u ∈ fix F', ∀ a ∈ N₀, u * a * u⁻¹ ∈ N₀ := fun u hu a ha =>
      ⟨(fix F').mul_mem ((fix F').mul_mem hu ha.1) ((fix F').inv_mem hu), by
        have : GeneralLinearGroup.det a = 1 := ha.2
        simp [this]⟩
    have nM : ∀ u ∈ fix F', ∀ a ∈ ⁅N₀, N₀⁆, u * a * u⁻¹ ∈ ⁅N₀, N₀⁆ := fun u hu a ha => by
      have : (⁅N₀, N₀⁆ : Subgroup _).map (MulAut.conj u).toMonoidHom ≤ ⁅N₀, N₀⁆ := by
        rw [Subgroup.map_commutator]
        refine Subgroup.commutator_mono ?_ ?_ <;> rintro _ ⟨b, hb, rfl⟩ <;> exact nN u hu b hb
      exact this ⟨a, ha, rfl⟩
    have dec : ∀ u ∈ fix F', ∃ μ ∈ ⁅N₀, N₀⁆, ∃ a, dU a ∈ fix F' ∧ u = μ * dU a := fun u hu => by
      let a : Fin m → kˣ := Pi.mulSingle ⟨0, by omega⟩ (GeneralLinearGroup.det u)
      have ha : dU a ∈ fix F' := (h1 _).trans (congrArg dU (funext fun x => by
        simp [a, Pi.mulSingle_apply, apply_ite (· ^ ε), hdet u hu]))
      have : u * (dU a)⁻¹ ∈ N₀ := ⟨(fix F').mul_mem hu ((fix F').inv_mem ha), by
        change _ = 1; simp [det_diagUnit, a]⟩
      obtain ⟨μ, hμ, h⟩ : e (u * (dU a)⁻¹) ∈ (⁅N₀, N₀⁆ : Subgroup _).map e := c2 ▸ ⟨_, this, rfl⟩
      obtain ⟨c, hc⟩ := mk_eq_mk_iff.1 ((e2 _ _).1 h)
      have h5 : u = μ * dU ((fun _ => c) * a) := by rw [map_mul, ← scalar_eq, ← mul_assoc, hc]; simp
      refine ⟨μ, hμ, _, ?_, h5⟩
      have := (fix F').mul_mem ((fix F').inv_mem (Subgroup.commutator_le_self _ hμ).1) hu
      rwa [h5, inv_mul_cancel_left] at this
    refine Subgroup.commutator_le.2 fun u hu w hw => ?_
    obtain ⟨μ, a1, a, a2, rfl⟩ := dec u hu
    obtain ⟨ν, b1, b, b2, rfl⟩ := dec w hw
    have cm : dU a * dU b = dU b * dU a := by rw [← map_mul, mul_comm, map_mul]
    have : ⁅μ * dU a, ν * dU b⁆ = μ * (dU a * ν * (dU a)⁻¹) * (dU b * μ⁻¹ * (dU b)⁻¹) * ν⁻¹ := by
      rw [commutatorElement_def, show dU b = (dU a) * dU b * (dU a)⁻¹ by rw [cm]; simp]
      rw [show dU a * dU b * (dU a)⁻¹ = dU b by rw [cm]; simp]
      calc _ = μ * dU a * ν * (dU b * (dU a)⁻¹) * μ⁻¹ * (dU b)⁻¹ * ν⁻¹ := by group
        _ = _ := by rw [show dU b * (dU a)⁻¹ = (dU a)⁻¹ * dU b by
          rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, cm]; simp]; group
    rw [this]
    exact mul_mem (mul_mem (mul_mem a1 (nM _ a2 _ b1)) (nM _ b2 _ (inv_mem a1))) (inv_mem b1)
  · obtain ⟨u, hu, h⟩ : mk (dU v) ∈ (fix F').map e := fx ▸ l2 ⟨_, hx, rfl⟩
    have hy : u ^ m * dU (fun _ => (GeneralLinearGroup.det u)⁻¹) ∈ N₀ :=
      ⟨mul_mem (pow_mem hu _) ((h1 _).trans (congrArg dU (funext fun _ => by
        rw [_root_.inv_zpow, hdet u hu]))), by change _ = 1; simp [det_diagUnit]⟩
    have : Fact t.Prime := ⟨ht⟩
    have hmt : m < t := lt_trans ((Nat.lt_pow_self (by norm_num)).trans_le
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow two_ne_zero m))) h23
    have o1 : orderOf (mk (dU v)) = t := orderOf_eq_prime (by rw [← map_pow, hxt, map_one]) fun h => by
      obtain ⟨c, hc⟩ := mk_eq_mk_iff.1 (h.symm : mk 1 = _)
      rw [one_mul, scalar_eq] at hc
      have := inj ((congrFun (dU_injective hc) ⟨0, by omega⟩).symm.trans (congrFun (dU_injective hc) ⟨1, by omega⟩))
      simp at this
    have o2 : orderOf (e.subgroupMap N₀ ⟨_, hy⟩) = t := by
      rw [← Subgroup.orderOf_coe]
      change orderOf (e _) = t
      have : e (dU fun _ => (GeneralLinearGroup.det u)⁻¹) = 1 := by
        rw [← map_one e, e2, ← scalar_eq, mk_scalar, map_one]
      rw [map_mul, this, mul_one, map_pow, h, Nat.Coprime.orderOf_pow, o1]
      rw [o1]; exact (Nat.coprime_of_lt_prime (by omega) hmt ht)
    rw [Nat.card_congr iso.toEquiv, ← o2]
    exact orderOf_dvd_natCard _

end LarsenPink
end
