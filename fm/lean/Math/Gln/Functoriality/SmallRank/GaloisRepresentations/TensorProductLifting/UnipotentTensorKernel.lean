import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
section

open Module

set_option linter.unusedSectionVars false

noncomputable section
namespace PolarisedDeformation.mt1
variable {F : Type} [Field F]

section adapted
variable {W : Type} [AddCommGroup W] [Module F W]

theorem adapted (K : ℕ → Submodule F W) (hm : Monotone K) (h0 : K 0 = ⊥) (n : ℕ) :
    ∃ (B : Set W) (d : W → ℕ), LinearIndepOn F id B ∧
      (∀ j ≤ n, (K j : Set W) ⊆ Submodule.span F {v | v ∈ B ∧ d v ≤ j}) ∧
      ∀ v ∈ B, v ∈ K (d v) ∧ d v ≤ n ∧ 0 < d v := by
  induction n with
  | zero =>
    refine ⟨∅, fun _ => 0, by simp, ?_, by simp⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    simp [h0]
  | succ n ih =>
    obtain ⟨B, d, hB, hs, hv⟩ := ih
    have hsub : B ⊆ (K (n + 1) : Set W) := fun v hvB =>
      hm (by have := (hv v hvB).2.1; omega) (hv v hvB).1
    obtain ⟨b, hbt, hBb, hspan, hli⟩ := exists_linearIndepOn_id_extension hB hsub
    classical
    refine ⟨b, fun v => if v ∈ B then d v else n + 1, hli, ?_, ?_⟩
    · intro j hj
      rcases Nat.lt_or_ge j (n + 1) with h | h
      · refine (hs j (by omega)).trans (Submodule.span_mono ?_)
        rintro v ⟨h1, h2⟩
        exact ⟨hBb h1, by simpa [h1] using h2⟩
      · obtain rfl : j = n + 1 := by omega
        refine hspan.trans (Submodule.span_mono ?_)
        intro v hvb
        refine ⟨hvb, ?_⟩
        by_cases h1 : v ∈ B
        · have := (hv v h1).2.1
          simp only [h1, if_true]; omega
        · simp [h1]
    · intro v hvb
      by_cases h1 : v ∈ B
      · have := hv v h1
        simp only [h1, if_true]
        exact ⟨this.1, by omega, this.2.2⟩
      · simp only [h1, if_false]
        exact ⟨hbt hvb, le_rfl, by omega⟩
end adapted

section ker
variable {V W : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]

def kerPowFinrank {V : Type} [AddCommGroup V] [Module F V] (N : End F V) (j : ℕ) : ℕ :=
  finrank F (LinearMap.ker (N ^ j))

theorem ker_mono (N : End F V) : Monotone fun j : ℕ => LinearMap.ker (N ^ j) := by
  intro i j hij v hv
  simp only [LinearMap.mem_ker] at hv ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, pow_add, Module.End.mul_apply, hv, map_zero]

theorem ker_step (N : End F V) {j : ℕ} {v : V} (h : v ∈ LinearMap.ker (N ^ (j + 1))) :
    N v ∈ LinearMap.ker (N ^ j) := by
  simp only [LinearMap.mem_ker] at h ⊢
  rw [pow_succ, Module.End.mul_apply] at h
  exact h

theorem ker_stable (N : End F V) {j : ℕ} {v : V} (h : v ∈ LinearMap.ker (N ^ j)) :
    N v ∈ LinearMap.ker (N ^ j) :=
  ker_step N (ker_mono N (Nat.le_succ j) h)

def sylvesterOperator (A : End F V) (C : End F W) : (W →ₗ[F] V) →ₗ[F] (W →ₗ[F] V) :=
  (LinearMap.llcomp F W V V A ∘ₗ (LinearMap.llcomp F W W V).flip C) - LinearMap.id

theorem sylvesterOperator_apply (A : End F V) (C : End F W) (Z : W →ₗ[F] V) (w : W) :
    sylvesterOperator A C Z w = A (Z (C w)) - Z w := by
  simp [sylvesterOperator]

theorem monotone_kd (N : End F V) : Monotone (kerPowFinrank N) := fun _ _ h =>
  Submodule.finrank_mono (ker_mono N h)

theorem sum_le_finrank_ker_sylvesterOperator (A : End F V) (C : End F W) (n : ℕ) (hC : (C - 1) ^ n = 0) :
    ∑ j ∈ Finset.range n, (kerPowFinrank (C - 1) (j + 1) - kerPowFinrank (C - 1) j) * (kerPowFinrank (A - 1) (j + 1) - kerPowFinrank (A - 1) j) ≤
      finrank F (LinearMap.ker (sylvesterOperator A C)) := by
  classical
  set N : End F V := A - 1 with hN
  set N' : End F W := C - 1 with hN'
  obtain ⟨B, d, hB, hs, hv⟩ := adapted (F := F) (fun j => LinearMap.ker (N' ^ j)) (ker_mono N')
    (by rw [pow_zero]; exact LinearMap.ker_id) n
  have htop : (⊤ : Submodule F W) ≤ Submodule.span F (Set.range ((↑) : B → W)) := by
    intro w _
    have : w ∈ ((LinearMap.ker (N' ^ n) : Submodule F W) : Set W) := by simp [hC]
    refine Submodule.span_mono ?_ (hs n le_rfl this)
    rintro v ⟨h1, -⟩
    exact ⟨⟨v, h1⟩, rfl⟩
  let b : Basis B F W := Basis.mk hB htop
  have hb : ∀ t : B, b t = t := fun t => by simp [b]
  have : Fintype B := FiniteDimensional.fintypeBasisIndex b
  let dd : B → ℕ := fun t => d t
  let Ψ := (t : B) → LinearMap.ker (N ^ dd t)
  let Ψm := (t : B) → LinearMap.ker (N ^ (dd t - 1))
  let zv : Ψ →ₗ[F] (B → V) := LinearMap.pi fun t => (Submodule.subtype _) ∘ₗ (LinearMap.proj t)
  let zmap : Ψ →ₗ[F] (W →ₗ[F] V) := (b.constr F : (B → V) ≃ₗ[F] (W →ₗ[F] V)).toLinearMap ∘ₗ zv
  have zb : ∀ (z : Ψ) (t : B), zmap z (b t) = z t := fun z t => by
    simp [zmap, zv]
    rfl
  have hinj : Function.Injective zmap := by
    intro z z' h
    funext t
    apply Subtype.ext
    rw [← zb z t, ← zb z' t, h]
  have hφ : ∀ (z : Ψ) (j : ℕ), j ≤ n → ∀ w ∈ LinearMap.ker (N' ^ j),
      zmap z w ∈ LinearMap.ker (N ^ j) := by
    intro z j hj w hw
    have hle : Submodule.span F {v | v ∈ B ∧ d v ≤ j} ≤
        (LinearMap.ker (N ^ j)).comap (zmap z) := by
      refine Submodule.span_le.2 ?_
      rintro v ⟨h1, h2⟩
      have e := zb z ⟨v, h1⟩
      rw [hb] at e
      rw [SetLike.mem_coe, Submodule.mem_comap, show zmap z v = (z ⟨v, h1⟩ : V) from e]
      exact ker_mono N h2 (z ⟨v, h1⟩).2
    exact hle (hs j hj hw)
  have hd : ∀ t : B, b t ∈ LinearMap.ker (N' ^ dd t) ∧ dd t ≤ n ∧ 0 < dd t := fun t => by
    rw [hb]; exact hv t t.2
  have hmem : ∀ (z : Ψ) (t : B), sylvesterOperator A C (zmap z) (b t) ∈ LinearMap.ker (N ^ (dd t - 1)) := by
    intro z t
    obtain ⟨h1, h2, h3⟩ := hd t
    obtain ⟨j, hj⟩ : ∃ j, dd t = j + 1 := ⟨dd t - 1, by omega⟩
    rw [hj, Nat.add_sub_cancel]
    rw [hj] at h1
    set Z := zmap z
    set w := b t
    have e2 : N' w ∈ LinearMap.ker (N' ^ j) := ker_step N' h1
    have e3 : Z (N' w) ∈ LinearMap.ker (N ^ j) := hφ z j (by omega) _ e2
    have e4 : Z w ∈ LinearMap.ker (N ^ (j + 1)) := hφ z (j + 1) (by omega) _ h1
    have e5 : sylvesterOperator A C Z w = N (Z w) + (N (Z (N' w)) + Z (N' w)) := by
      have c1 : C w = w + N' w := by simp [hN']
      have a1 : ∀ x, A x = x + N x := fun x => by simp [hN]
      rw [sylvesterOperator_apply, c1, a1, map_add, map_add]
      abel
    rw [e5]
    exact Submodule.add_mem _ (ker_step N e4)
      (Submodule.add_mem _ (ker_stable N e3) e3)
  let T : Ψ →ₗ[F] Ψm := LinearMap.pi fun t =>
    LinearMap.codRestrict (LinearMap.ker (N ^ (dd t - 1)))
      ((LinearMap.applyₗ (b t)) ∘ₗ (sylvesterOperator A C) ∘ₗ zmap) (fun z => hmem z t)
  have hT : ∀ z ∈ LinearMap.ker T, zmap z ∈ LinearMap.ker (sylvesterOperator A C) := by
    intro z hz
    rw [LinearMap.mem_ker] at hz ⊢
    refine b.ext fun t => ?_
    have := congrArg (fun y : Ψm => ((y t : _) : V)) hz
    exact this
  let J : LinearMap.ker T →ₗ[F] LinearMap.ker (sylvesterOperator A C) :=
    LinearMap.codRestrict _ (zmap ∘ₗ (LinearMap.ker T).subtype) (fun z => hT z z.2)
  have hJ : Function.Injective J := by
    intro x y h
    apply Subtype.ext
    apply hinj
    exact congrArg Subtype.val h
  have h1 : finrank F (LinearMap.ker T) ≤ finrank F (LinearMap.ker (sylvesterOperator A C)) :=
    LinearMap.finrank_le_finrank_of_injective hJ
  have h2 : finrank F Ψ ≤ finrank F Ψm + finrank F (LinearMap.ker T) := by
    rw [← LinearMap.finrank_range_add_finrank_ker T]
    have := Submodule.finrank_le (LinearMap.range T)
    omega
  have r1 : finrank F Ψ = ∑ t, kerPowFinrank N (dd t) := by
    simp [Ψ, kerPowFinrank, Module.finrank_pi_fintype]
  have r2 : finrank F Ψm = ∑ t, kerPowFinrank N (dd t - 1) := by
    simp [Ψm, kerPowFinrank, Module.finrank_pi_fintype]
  have h3 : ∑ t, (kerPowFinrank N (dd t) - kerPowFinrank N (dd t - 1)) ≤ finrank F (LinearMap.ker T) := by
    rw [Finset.sum_tsub_distrib _ (fun t _ => monotone_kd N (Nat.sub_le _ _)), ← r1, ← r2]
    omega
  refine le_trans (le_of_eq ?_) (h3.trans h1)
  have cnt : ∀ j ≤ n, (Finset.univ.filter fun t : B => dd t ≤ j).card = kerPowFinrank N' j := by
    intro j hj
    have e : LinearMap.ker (N' ^ j) =
        Submodule.span F (Set.range fun t : {t : B // dd t ≤ j} => b t) := by
      apply le_antisymm
      · intro w hw
        refine Submodule.span_mono ?_ (hs j hj hw)
        rintro v ⟨h1, h2⟩
        exact ⟨⟨⟨v, h1⟩, h2⟩, hb _⟩
      · refine Submodule.span_le.2 ?_
        rintro _ ⟨t, rfl⟩
        exact ker_mono N' t.2 (hd t).1
    have li : LinearIndependent F fun t : {t : B // dd t ≤ j} => b t :=
      b.linearIndependent.comp _ Subtype.val_injective
    rw [kerPowFinrank, e, finrank_span_eq_card li, Fintype.card_subtype]
  have fib : ∀ j < n, (Finset.univ.filter fun t : B => dd t = j + 1).card =
      kerPowFinrank N' (j + 1) - kerPowFinrank N' j := by
    intro j hj
    rw [← cnt (j + 1) hj, ← cnt j hj.le]
    have : (Finset.univ.filter fun t : B => dd t ≤ j + 1) =
        (Finset.univ.filter fun t : B => dd t ≤ j) ∪ (Finset.univ.filter fun t : B => dd t = j + 1) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
    rw [this, Finset.card_union_of_disjoint, Nat.add_sub_cancel_left]
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have maps : ∀ t ∈ (Finset.univ : Finset B), dd t - 1 ∈ Finset.range n := fun t _ => by
    have := hd t
    simp only [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← fib j (Finset.mem_range.1 hj), ← smul_eq_mul, ← Finset.sum_const]
  have hfil : (Finset.univ.filter fun t : B => dd t - 1 = j) =
      (Finset.univ.filter fun t : B => dd t = j + 1) := by
    ext t
    have := (hd t).2.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hfil]
  refine Finset.sum_congr rfl fun t ht => ?_
  have : dd t = j + 1 := (Finset.mem_filter.1 ht).2
  rw [this, Nat.add_sub_cancel]

end ker
end PolarisedDeformation.mt1
end
end
section

open Module Matrix
open scoped Kronecker

set_option linter.unusedSectionVars false

noncomputable section
namespace PolarisedDeformation.mt1
variable {F : Type} [Field F]

theorem abel (f g h : ℕ → ℕ) (hf : Antitone f)
    (hgh : ∀ t, ∑ i ∈ Finset.range t, g i ≤ ∑ i ∈ Finset.range t, h i) (T : ℕ) :
    ∑ i ∈ Finset.range T, f i * g i ≤ ∑ i ∈ Finset.range T, f i * h i := by
  have key : ∀ T : ℕ, (f T : ℤ) * ((∑ i ∈ Finset.range T, (h i : ℤ)) - ∑ i ∈ Finset.range T, (g i : ℤ)) ≤
      (∑ i ∈ Finset.range T, (f i : ℤ) * h i) - ∑ i ∈ Finset.range T, (f i : ℤ) * g i := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      simp only [Finset.sum_range_succ]
      have h1 : ((∑ i ∈ Finset.range (T + 1), g i : ℕ) : ℤ) ≤ ((∑ i ∈ Finset.range (T + 1), h i : ℕ) : ℤ) := by
        exact_mod_cast hgh (T + 1)
      simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_sum] at h1
      have h2 : (f (T + 1) : ℤ) ≤ f T := by exact_mod_cast hf (Nat.le_succ T)
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1)]
  have h1 : ((∑ i ∈ Finset.range T, g i : ℕ) : ℤ) ≤ ((∑ i ∈ Finset.range T, h i : ℕ) : ℤ) := by
    exact_mod_cast hgh T
  simp only [Nat.cast_sum] at h1
  have h3 := key T
  have h4 : (0 : ℤ) ≤ (f T : ℤ) * ((∑ i ∈ Finset.range T, (h i : ℤ)) - ∑ i ∈ Finset.range T, (g i : ℤ)) :=
    mul_nonneg (by positivity) (sub_nonneg.2 h1)
  have h5 : ((∑ i ∈ Finset.range T, f i * g i : ℕ) : ℤ) ≤ ((∑ i ∈ Finset.range T, f i * h i : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast h5

section ker
variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem finrank_ker_pow_concave (N : End F V) (j : ℕ) : kerPowFinrank N (j + 2) + kerPowFinrank N j ≤ 2 * kerPowFinrank N (j + 1) := by
  set K0 := LinearMap.ker (N ^ j)
  set K1 := LinearMap.ker (N ^ (j + 1))
  set K2 := LinearMap.ker (N ^ (j + 2))
  have h01 : K0 ≤ K1 := ker_mono N (Nat.le_succ j)
  let S : Submodule F K1 := K0.comap K1.subtype
  let g : K2 →ₗ[F] K1 := (N.domRestrict K2).codRestrict K1 (fun v => ker_step N v.2)
  let f : K2 →ₗ[F] (K1 ⧸ S) := S.mkQ ∘ₗ g
  have hS : finrank F S = kerPowFinrank N j := (Submodule.comapSubtypeEquivOfLe h01).finrank_eq
  have hQ : finrank F (K1 ⧸ S) + finrank F S = kerPowFinrank N (j + 1) := Submodule.finrank_quotient_add_finrank S
  have hk : finrank F (LinearMap.ker f) ≤ kerPowFinrank N (j + 1) := by
    let e : LinearMap.ker f →ₗ[F] K1 :=
      LinearMap.codRestrict K1 (K2.subtype ∘ₗ (LinearMap.ker f).subtype) (by
        rintro ⟨v, hv⟩
        have h1 : (g v : K1) ∈ S := by
          have : S.mkQ (g v) = 0 := hv
          simpa using this
        have h2 : N (v : V) ∈ K0 := h1
        simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply]
        simp only [K1, K0, LinearMap.mem_ker] at h2 ⊢
        rw [pow_succ, Module.End.mul_apply]
        exact h2)
    refine LinearMap.finrank_le_finrank_of_injective (f := e) ?_
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : K1 => (z : V)) h
  have hr : finrank F (LinearMap.range f) ≤ finrank F (K1 ⧸ S) := Submodule.finrank_le _
  have := LinearMap.finrank_range_add_finrank_ker f
  change _ = kerPowFinrank N (j + 2) at this
  omega
end ker

section mat
variable {a b : ℕ}

def dk (M : Matrix (Fin a) (Fin a) F) (j : ℕ) : ℕ := a - ((M - 1) ^ j).rank

theorem kd_toLin_sub_one_eq_dk (M : Matrix (Fin a) (Fin a) F) (j : ℕ) : kerPowFinrank (Matrix.toLin' M - 1 : End F (Fin a → F)) j = dk M j := by
  have e : ((Matrix.toLin' M - 1 : End F (Fin a → F)) ^ j) = Matrix.toLin' ((M - 1) ^ j) := by
    have : (Matrix.toLin' M - 1 : End F (Fin a → F)) = Matrix.toLin' (M - 1) := by
      rw [map_sub, Matrix.toLin'_one]; rfl
    rw [this, Matrix.toLin'_pow]
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' ((M - 1) ^ j))
  rw [Module.finrank_fin_fun] at h
  have h2 : ((M - 1) ^ j).rank = finrank F (LinearMap.range (Matrix.toLin' ((M - 1) ^ j))) := rfl
  rw [kerPowFinrank, e, dk, h2]
  omega

theorem dk_monotone (M : Matrix (Fin a) (Fin a) F) : Monotone (dk M) := by
  intro i j h
  rw [← kd_toLin_sub_one_eq_dk, ← kd_toLin_sub_one_eq_dk]
  exact monotone_kd _ h

theorem kerPowDim_zero (M : Matrix (Fin a) (Fin a) F) : dk M 0 = 0 := by
  simp [dk, Matrix.rank_one]

theorem dk_add_two_add_le_two_mul (M : Matrix (Fin a) (Fin a) F) (j : ℕ) : dk M (j + 2) + dk M j ≤ 2 * dk M (j + 1) := by
  rw [← kd_toLin_sub_one_eq_dk, ← kd_toLin_sub_one_eq_dk, ← kd_toLin_sub_one_eq_dk]
  exact finrank_ker_pow_concave _ j

def df (M : Matrix (Fin a) (Fin a) F) (j : ℕ) : ℕ := dk M (j + 1) - dk M j

theorem df_anti (M : Matrix (Fin a) (Fin a) F) : Antitone (df M) := by
  refine antitone_nat_of_succ_le fun j => ?_
  have : dk M (j + 1 + 1) + dk M j ≤ 2 * dk M (j + 1) := dk_add_two_add_le_two_mul M j
  have h1 := dk_monotone M (Nat.le_add_right j 1)
  have h2 := dk_monotone M (Nat.le_add_right (j + 1) 1)
  simp only [df]
  omega

theorem df_sum (M : Matrix (Fin a) (Fin a) F) (t : ℕ) : ∑ i ∈ Finset.range t, df M i = dk M t := by
  induction t with
  | zero => simp [kerPowDim_zero]
  | succ t ih =>
    rw [Finset.sum_range_succ, ih]
    have := dk_monotone M (Nat.le_add_right t 1)
    simp only [df]; omega

theorem dk_transpose (M : Matrix (Fin a) (Fin a) F) (j : ℕ) : dk Mᵀ j = dk M j := by
  have : (Mᵀ - 1) ^ j = ((M - 1) ^ j)ᵀ := by
    rw [Matrix.transpose_pow, Matrix.transpose_sub, Matrix.transpose_one]
  rw [dk, dk, this, Matrix.rank_transpose]

def vectorizeLinearMap : ((Fin b → F) →ₗ[F] (Fin a → F)) →ₗ[F] (Fin a × Fin b → F) where
  toFun Z := fun p => LinearMap.toMatrix' Z p.1 p.2
  map_add' x y := by ext p; simp
  map_smul' c x := by ext p; simp

theorem vectorizeLinearMap_injective : Function.Injective (vectorizeLinearMap (F := F) (a := a) (b := b)) := by
  intro x y h
  apply LinearMap.toMatrix'.injective
  ext i j
  exact congrFun h (i, j)

theorem kron_vec (A : Matrix (Fin a) (Fin a) F) (B : Matrix (Fin b) (Fin b) F)
    (Z : (Fin b → F) →ₗ[F] (Fin a → F)) :
    (A ⊗ₖ B) *ᵥ vectorizeLinearMap Z = vectorizeLinearMap (Matrix.toLin' A ∘ₗ Z ∘ₗ Matrix.toLin' Bᵀ) := by
  ext ⟨i, j⟩
  simp only [vectorizeLinearMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
    Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem kron_bound (A : Matrix (Fin a) (Fin a) F) (B : Matrix (Fin b) (Fin b) F) (n : ℕ)
    (hB : (B - 1) ^ n = 0) :
    ∑ j ∈ Finset.range n, df A j * df B j + (A ⊗ₖ B - 1).rank ≤ a * b := by
  have hC : (Matrix.toLin' Bᵀ - 1 : End F (Fin b → F)) ^ n = 0 := by
    have e1 : (Matrix.toLin' Bᵀ - 1 : End F (Fin b → F)) = Matrix.toLin' (Bᵀ - 1) := by
      rw [map_sub, Matrix.toLin'_one]; rfl
    have e2 : (Bᵀ - 1) ^ n = ((B - 1) ^ n)ᵀ := by
      rw [Matrix.transpose_pow, Matrix.transpose_sub, Matrix.transpose_one]
    rw [e1, ← Matrix.toLin'_pow, e2, hB]; simp
  have h1 := sum_le_finrank_ker_sylvesterOperator (Matrix.toLin' A) (Matrix.toLin' Bᵀ) n hC
  have h2 : ∑ j ∈ Finset.range n, df A j * df B j ≤
      finrank F (LinearMap.ker (sylvesterOperator (Matrix.toLin' A) (Matrix.toLin' Bᵀ))) := by
    refine le_trans (le_of_eq ?_) h1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [kd_toLin_sub_one_eq_dk, dk_transpose, df]
    ring
  let e : LinearMap.ker (sylvesterOperator (Matrix.toLin' A) (Matrix.toLin' Bᵀ)) →ₗ[F]
      LinearMap.ker (Matrix.toLin' (A ⊗ₖ B - 1)) :=
    LinearMap.codRestrict _ (vectorizeLinearMap ∘ₗ Submodule.subtype _) (by
      rintro ⟨Z, hZ⟩
      rw [LinearMap.mem_ker] at hZ ⊢
      have h3 : Matrix.toLin' A ∘ₗ Z ∘ₗ Matrix.toLin' Bᵀ - Z = 0 := by
        refine LinearMap.ext fun w => ?_
        have := LinearMap.congr_fun hZ w
        rw [sylvesterOperator_apply] at this
        simpa using this
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, Matrix.toLin'_apply, Matrix.sub_mulVec,
        Matrix.one_mulVec, kron_vec]
      rw [← map_sub, h3, map_zero])
  have h3 : finrank F (LinearMap.ker (sylvesterOperator (Matrix.toLin' A) (Matrix.toLin' Bᵀ))) ≤
      finrank F (LinearMap.ker (Matrix.toLin' (A ⊗ₖ B - 1))) := by
    refine LinearMap.finrank_le_finrank_of_injective (f := e) ?_
    intro x y h
    apply Subtype.ext
    exact vectorizeLinearMap_injective (congrArg Subtype.val h)
  have h4 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (A ⊗ₖ B - 1))
  have h5 : (A ⊗ₖ B - 1).rank = finrank F (LinearMap.range (Matrix.toLin' (A ⊗ₖ B - 1))) := rfl
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at h4
  omega
end mat
end PolarisedDeformation.mt1
end
end
section

open Module Matrix Polynomial
open scoped Kronecker

set_option linter.unusedSectionVars false

noncomputable section
namespace PolarisedDeformation.mt1
variable {K : Type} [Field K] {a b s s' : ℕ}

theorem aeval_one (σ : Matrix (Fin a) (Fin a) K) {ι : Type} (I : Finset ι) :
    aeval σ (∏ _j ∈ I, (X - C (1 : K))) = (σ - 1) ^ I.card := by
  rw [Finset.prod_const, map_pow]
  simp

theorem jordanTypeEquations_iff (n : Fin s → ℕ) (σ : Matrix (Fin a) (Fin a) K) :
    TameTaylorWilesSystems.JordanTypeEquations n (fun _ => (1 : K)) σ ↔ σ.charpoly = (X - C 1) ^ (∑ j, n j) ∧
      ∀ I : Finset (Fin s), ((σ - 1) ^ I.card).rank ≤ a - ∑ j ∈ I, n j := by
  unfold TameTaylorWilesSystems.JordanTypeEquations
  rw [Finset.prod_pow_eq_pow_sum]
  refine and_congr_right fun _ => forall_congr' fun I => ?_
  rw [aeval_one, TameTaylorWilesSystems.TameRingJordanTypes.rkLe_iff]

theorem sum_eq {n : Fin s → ℕ} {σ : Matrix (Fin a) (Fin a) K}
    (h : σ.charpoly = (X - C 1) ^ (∑ j, n j)) : ∑ j, n j = a := by
  have := congrArg natDegree h
  rw [Matrix.charpoly_natDegree_eq_dim, natDegree_pow, natDegree_X_sub_C] at this
  simpa using this.symm

theorem charpoly_of_nil {σ : Matrix (Fin a) (Fin a) K} (h : IsNilpotent (σ - 1)) :
    σ.charpoly = (X - C 1) ^ a := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h
  have h2 : (σ - 1).charpoly = X ^ a := by
    have := h1.eq_zero
    simpa [sub_eq_zero] using this
  have h3 := Matrix.charpoly_sub_scalar σ 1
  have h4 : (scalar (Fin a) (1 : K)) = 1 := by simp
  rw [h4, h2] at h3
  have h5 : σ.charpoly = (σ.charpoly.comp (X + C 1)).comp (X - C 1) := by
    rw [comp_assoc]; simp
  rw [h5, ← h3]; simp

theorem nil_of_charpoly {σ : Matrix (Fin a) (Fin a) K} (h : σ.charpoly = (X - C 1) ^ a) :
    (σ - 1) ^ a = 0 := by
  have := Matrix.aeval_self_charpoly σ
  rw [h, map_pow] at this
  simpa using this

def xt (n : Fin s → ℕ) (i : ℕ) : ℕ := if h : i < s then n ⟨i, h⟩ else 0

theorem antitone_xt {n : Fin s → ℕ} (h : Antitone n) : Antitone (xt n) := by
  refine antitone_nat_of_succ_le fun i => ?_
  unfold xt
  by_cases h1 : i + 1 < s
  · have h2 : i < s := by omega
    simp only [h1, h2, dif_pos]
    exact h (by simp [Fin.le_def])
  · simp [h1]

theorem sum_range_xt_eq_sum_filter (n : Fin s → ℕ) {t : ℕ} (ht : t ≤ s) :
    ∑ i ∈ Finset.range t, xt n i = ∑ j ∈ Finset.univ.filter (fun j : Fin s => (j : ℕ) < t), n j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have e : Finset.univ.filter (fun j : Fin s => (j : ℕ) < t + 1) =
        insert ⟨t, by omega⟩ (Finset.univ.filter (fun j : Fin s => (j : ℕ) < t)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [e, Finset.sum_insert (by simp), add_comm]
    simp [xt, show t < s by omega]

theorem card_lt {t : ℕ} (ht : t ≤ s) : (Finset.univ.filter (fun j : Fin s => (j : ℕ) < t)).card = t := by
  have : (Finset.univ.filter (fun j : Fin s => (j : ℕ) < t)).map Fin.valEmbedding = Finset.range t := by
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    exact ⟨fun ⟨j, h, e⟩ => e ▸ h, fun h => ⟨⟨i, by omega⟩, h, rfl⟩⟩
  rw [← Finset.card_map Fin.valEmbedding, this, Finset.card_range]

theorem dom_of {n : Fin s → ℕ} {σ : Matrix (Fin a) (Fin a) K} (h : TameTaylorWilesSystems.JordanTypeEquations n (fun _ => (1 : K)) σ)
    (t : ℕ) : ∑ i ∈ Finset.range t, xt n i ≤ ∑ i ∈ Finset.range t, df σ i := by
  obtain ⟨h1, h2⟩ := (jordanTypeEquations_iff n σ).1 h
  have hs := sum_eq h1
  rw [df_sum]
  have key : ∀ t ≤ s, ∑ i ∈ Finset.range t, xt n i ≤ dk σ t := by
    intro t ht
    rw [sum_range_xt_eq_sum_filter n ht]
    have e := h2 (Finset.univ.filter (fun j : Fin s => (j : ℕ) < t))
    rw [card_lt ht] at e
    have hle : ∑ j ∈ Finset.univ.filter (fun j : Fin s => (j : ℕ) < t), n j ≤ a := by
      rw [← hs]; exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    unfold dk; omega
  rcases Nat.le_total t s with ht | ht
  · exact key t ht
  · refine le_trans (le_of_eq ?_) ((key s le_rfl).trans (dk_monotone σ ht))
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [Finset.sum_range_add]
    simp [xt]

theorem tens_bound {n : Fin s → ℕ} {n' : Fin s' → ℕ} {A : Matrix (Fin a) (Fin a) K}
    {B : Matrix (Fin b) (Fin b) K} (h : TameTaylorWilesSystems.JordanTypeEquations n (fun _ => (1 : K)) A)
    (h' : TameTaylorWilesSystems.JordanTypeEquations n' (fun _ => (1 : K)) B) (ha : Antitone n) (ha' : Antitone n') (T : ℕ) (hT : b ≤ T) :
    ∑ i ∈ Finset.range T, xt n i * xt n' i + (A ⊗ₖ B - 1).rank ≤ a * b := by
  obtain ⟨h1, -⟩ := (jordanTypeEquations_iff n' B).1 h'
  have hB : (B - 1) ^ T = 0 := by
    have e := sum_eq h1
    rw [e] at h1
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hT
    rw [pow_add, nil_of_charpoly h1, zero_mul]
  have k := kron_bound A B T hB
  have s1 : ∑ i ∈ Finset.range T, xt n' i * xt n i ≤ ∑ i ∈ Finset.range T, xt n' i * df A i :=
    abel _ _ _ (antitone_xt ha') (dom_of h) T
  have s2 : ∑ i ∈ Finset.range T, df A i * xt n' i ≤ ∑ i ∈ Finset.range T, df A i * df B i :=
    abel _ _ _ (df_anti A) (dom_of h') T
  have e1 : ∑ i ∈ Finset.range T, xt n i * xt n' i = ∑ i ∈ Finset.range T, xt n' i * xt n i :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have e2 : ∑ i ∈ Finset.range T, xt n' i * df A i = ∑ i ∈ Finset.range T, df A i * xt n' i :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  omega

end PolarisedDeformation.mt1
end
end
section

open Module Matrix Polynomial
open scoped Kronecker

set_option linter.unusedSectionVars false

noncomputable section
namespace PolarisedDeformation.mt1
variable {K : Type} [Field K] {a b c s : ℕ}

theorem top_sum (f : ℕ → ℕ) (hf : Antitone f) (I : Finset ℕ) :
    ∑ i ∈ I, f i ≤ ∑ i ∈ Finset.range I.card, f i := by
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert x I hx ih =>
    have hn : x ∉ I := fun h => lt_irrefl _ (hx x h)
    rw [Finset.sum_insert hn, Finset.card_insert_of_notMem hn, Finset.sum_range_succ]
    have hc : I.card ≤ x := by
      have : I ⊆ Finset.range x := fun y hy => Finset.mem_range.2 (hx y hy)
      simpa using Finset.card_le_card this
    have := hf hc
    omega

theorem exists_type {l : ℕ} [Fact l.Prime] {M : Matrix (Fin a) (Fin a) (AutomorphyLiftingStatement.Ql l)} (ha : 0 < a)
    (hM : IsNilpotent (M - 1)) : ∃ (s : ℕ) (n : Fin (s + 1) → ℕ), (∀ j, 0 < n j) ∧ ∑ j, n j = a ∧
      TameTaylorWilesSystems.JordanTypeEquations n (fun _ => 1) M ∧ TameTaylorWilesSystems.Exact n M ∧ n 0 + (M - 1).rank = a := by
  classical
  have hex : ∃ t, (M - 1) ^ t = 0 := hM
  let t := Nat.find hex
  have ht : (M - 1) ^ t = 0 := Nat.find_spec hex
  have hmin : ∀ j < t, (M - 1) ^ j ≠ 0 := fun j hj => Nat.find_min hex hj
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, pow_zero] at ht
    exact one_ne_zero ht
  obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have rk : ∀ j, ((M - 1) ^ j).rank ≤ a := fun j => Matrix.rank_le_width _
  have dks : dk M t = a := by simp [dk, ht]
  have hpos : ∀ j < t, 0 < df M j := by
    intro j hj
    by_contra h0
    have z : ∀ i, j ≤ i → df M i = 0 := fun i hi => by
      have := df_anti M hi
      omega
    have e : dk M t = dk M j := by
      rw [← df_sum, ← df_sum]
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hj.le
      rw [hu, Finset.sum_range_add]
      simp only [add_eq_left]
      exact Finset.sum_eq_zero fun i _ => z _ (by omega)
    have hr : 0 < ((M - 1) ^ j).rank := by
      rw [Nat.pos_iff_ne_zero]
      intro h
      refine hmin j hj ?_
      have h' : finrank (AutomorphyLiftingStatement.Ql l) (LinearMap.range (Matrix.toLin' ((M - 1) ^ j))) = 0 := h
      rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h'
      exact Matrix.toLin'.injective (by rw [h', map_zero])
    have := rk j
    simp only [dk] at e dks
    omega
  let n : Fin (s + 1) → ℕ := fun j => df M j
  have sum_eq_sum_sum_graded : ∑ j, n j = a := by
    rw [Fin.sum_univ_eq_sum_range (fun i => df M i) (s + 1), ← hs, df_sum, dks]
  refine ⟨s, n, fun j => hpos j (by have := j.2; omega), sum_eq_sum_sum_graded, ?_, ?_, ?_⟩
  · refine (jordanTypeEquations_iff n M).2 ⟨by rw [sum_eq_sum_sum_graded]; exact charpoly_of_nil hM, fun I => ?_⟩
    have h1 : ∑ j ∈ I, n j = ∑ i ∈ I.map Fin.valEmbedding, df M i := by
      rw [Finset.sum_map]; rfl
    have h2 := top_sum (df M) (df_anti M) (I.map Fin.valEmbedding)
    rw [Finset.card_map, df_sum, ← h1] at h2
    have := rk I.card
    simp only [dk] at h2
    omega
  · intro j hj
    refine ⟨Finset.univ.filter (fun i : Fin (s + 1) => (i : ℕ) < j), card_lt hj, ?_⟩
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (s + 1) => (i : ℕ) < j), n i = dk M j := by
      rw [← df_sum]
      have := sum_range_xt_eq_sum_filter n hj
      rw [← this]
      refine Finset.sum_congr rfl fun i hi => ?_
      have : i < s + 1 := by have := Finset.mem_range.1 hi; omega
      simp [xt, n, this]
    rw [h1]
    have := rk j
    simp only [dk]; omega
  · have h1 : n 0 = dk M 1 := by
      simp [n, df, kerPowDim_zero]
    have := rk 1
    rw [h1]
    simp only [dk, pow_one] at *
    omega

theorem rank_kron_one (Z : Matrix (Fin a) (Fin a) K) : (Z ⊗ₖ (1 : Matrix (Fin c) (Fin c) K)).rank = c * Z.rank := by
  classical
  let kz := LinearMap.ker (Matrix.toLin' Z)
  let kk := LinearMap.ker (Matrix.toLin' (Z ⊗ₖ (1 : Matrix (Fin c) (Fin c) K)))
  have mv : ∀ (v : Fin a × Fin c → K) (i : Fin a) (k : Fin c),
      ((Z ⊗ₖ (1 : Matrix (Fin c) (Fin c) K)) *ᵥ v) (i, k) = (Z *ᵥ fun j => v (j, k)) i := by
    intro v i k
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
  let e : (Fin c → kz) ≃ₗ[K] kk :=
    { toFun := fun v => ⟨fun p => (v p.2 : Fin a → K) p.1, by
        simp only [kk, LinearMap.mem_ker, Matrix.toLin'_apply]
        ext ⟨i, k⟩
        rw [mv]
        have := (v k).2
        simp only [kz, LinearMap.mem_ker, Matrix.toLin'_apply] at this
        exact congrFun this i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w k => ⟨fun i => (w : Fin a × Fin c → K) (i, k), by
        have := w.2
        simp only [kk, LinearMap.mem_ker, Matrix.toLin'_apply] at this
        simp only [kz, LinearMap.mem_ker, Matrix.toLin'_apply]
        ext i
        rw [← mv]
        exact congrFun this (i, k)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 := e.finrank_eq
  rw [Module.finrank_pi_fintype] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' Z)
  have h3 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (Z ⊗ₖ (1 : Matrix (Fin c) (Fin c) K)))
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at h2 h3
  have h4 : Z.rank = finrank K (LinearMap.range (Matrix.toLin' Z)) := rfl
  have h5 : (Z ⊗ₖ (1 : Matrix (Fin c) (Fin c) K)).rank =
    finrank K (LinearMap.range (Matrix.toLin' (Z ⊗ₖ (1 : Matrix (Fin c) (Fin c) K)))) := rfl
  have h6 : finrank K kz = a - Z.rank := by simp only [kz]; omega
  have h7 : finrank K kk = a * c - (Z ⊗ₖ (1 : Matrix (Fin c) (Fin c) K)).rank := by simp only [kk]; omega
  have h8 : Z.rank ≤ a := by omega
  have h9 : (Z ⊗ₖ (1 : Matrix (Fin c) (Fin c) K)).rank ≤ a * c := by omega
  rw [h6, h7] at h1
  have h10 := Nat.mul_sub c a Z.rank
  have h11 : c * a = a * c := mul_comm _ _
  have h12 := Nat.mul_le_mul_left c h8
  omega

theorem sub_kronecker {p q r t : Type} [Fintype p] [Fintype q] [Fintype r] [Fintype t] (A B : Matrix p q K) (C : Matrix r t K) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext; simp [sub_mul]

theorem kronecker_sub {p q r t : Type} [Fintype p] [Fintype q] [Fintype r] [Fintype t] (A : Matrix p q K) (B C : Matrix r t K) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext; simp [mul_sub]

abbrev rx {m n : ℕ} (M : Matrix (Fin m × Fin n) (Fin m × Fin n) K) : Matrix (Fin (m * n)) (Fin (m * n)) K :=
  Matrix.reindexAlgEquiv K K finProdFinEquiv M

theorem rank_reindex_prod {m n : ℕ} (M : Matrix (Fin m × Fin n) (Fin m × Fin n) K) : (rx M).rank = M.rank := by
  simp [rx, Matrix.coe_reindexAlgEquiv]

theorem rx_sub_one_pow {m n : ℕ} (M : Matrix (Fin m × Fin n) (Fin m × Fin n) K) (j : ℕ) :
    (rx M - 1) ^ j = rx ((M - 1) ^ j) := by
  have : rx M - 1 = rx (M - 1) := by simp [rx, map_sub, map_one]
  rw [this, rx, rx, map_pow]

theorem kron_one_pow (Z : Matrix (Fin a) (Fin a) K) (j : ℕ) :
    (Z ⊗ₖ (1 : Matrix (Fin c) (Fin c) K) - 1) ^ j = ((Z - 1) ^ j) ⊗ₖ (1 : Matrix (Fin c) (Fin c) K) := by
  have e : Z ⊗ₖ (1 : Matrix (Fin c) (Fin c) K) - 1 = (Z - 1) ⊗ₖ (1 : Matrix (Fin c) (Fin c) K) := by
    rw [sub_kronecker, Matrix.one_kronecker_one]
  rw [e]
  induction j with
  | zero => simp [Matrix.one_kronecker_one]
  | succ j ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, Matrix.mul_one, pow_succ]

theorem rank_kronecker_one_sub_one_pow (Z : Matrix (Fin a) (Fin a) K) (j : ℕ) :
    ((rx (Z ⊗ₖ (1 : Matrix (Fin c) (Fin c) K)) - 1) ^ j).rank = c * ((Z - 1) ^ j).rank := by
  rw [rx_sub_one_pow, rank_reindex_prod, kron_one_pow, rank_kron_one]

theorem jordanTypeEquations_desc {n : Fin s → ℕ} {Z : Matrix (Fin a) (Fin a) K} (hc : 0 < c)
    (h : TameTaylorWilesSystems.JordanTypeEquations (fun j => c * n j) (fun _ => (1 : K)) (rx (Z ⊗ₖ (1 : Matrix (Fin c) (Fin c) K)))) :
    TameTaylorWilesSystems.JordanTypeEquations n (fun _ => (1 : K)) Z := by
  obtain ⟨h1, h2⟩ := (jordanTypeEquations_iff _ _).1 h
  have hs := sum_eq h1
  rw [← Finset.mul_sum, mul_comm a c] at hs
  have hs' : ∑ j, n j = a := Nat.eq_of_mul_eq_mul_left hc hs
  have key : ∀ I : Finset (Fin s), ((Z - 1) ^ I.card).rank ≤ a - ∑ j ∈ I, n j := by
    intro I
    have := h2 I
    rw [rank_kronecker_one_sub_one_pow, ← Finset.mul_sum, mul_comm a c, ← Nat.mul_sub] at this
    exact Nat.le_of_mul_le_mul_left this hc
  have h3 := key Finset.univ
  rw [hs', Nat.sub_self, Nat.le_zero] at h3
  have h5 : (Z - 1) ^ (Finset.univ : Finset (Fin s)).card = 0 := by
    have h' : finrank K (LinearMap.range (Matrix.toLin' ((Z - 1) ^ (Finset.univ : Finset (Fin s)).card))) = 0 := h3
    rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h'
    exact Matrix.toLin'.injective (by rw [h', map_zero])
  exact (jordanTypeEquations_iff n Z).2 ⟨by rw [hs']; exact charpoly_of_nil ⟨_, h5⟩, key⟩

theorem nil_kron {m n : ℕ} {A : Matrix (Fin m) (Fin m) K} {B : Matrix (Fin n) (Fin n) K}
    (hA : IsNilpotent (A - 1)) (hB : IsNilpotent (B - 1)) : IsNilpotent (A ⊗ₖ B - 1) := by
  have x1 : IsNilpotent ((A ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) - 1) := by
    obtain ⟨k, hk⟩ := hA
    refine ⟨k, ?_⟩
    rw [kron_one_pow, hk]; simp
  have y1 : IsNilpotent (((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ B) - 1) := by
    have e : ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ B) - 1 = (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ (B - 1) := by
      rw [kronecker_sub, Matrix.one_kronecker_one]
    have e2 : ∀ k : ℕ, ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ (B - 1)) ^ k = (1 : Matrix (Fin m) (Fin m) K) ⊗ₖ ((B - 1) ^ k) := by
      intro k
      induction k with
      | zero => simp [Matrix.one_kronecker_one]
      | succ k ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, Matrix.mul_one, pow_succ]
    obtain ⟨k, hk⟩ := hB
    refine ⟨k, ?_⟩
    rw [e, e2, hk]; simp
  have com : Commute (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ B) := by
    show _ * _ = _ * _
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; simp
  have e : A ⊗ₖ B - 1 = ((A ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) - 1) * ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ B) +
      (((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ B) - 1) := by
    have : (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) * ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ B) = A ⊗ₖ B := by
      rw [← Matrix.mul_kronecker_mul]; simp
    rw [sub_mul, this]; simp
  rw [e]
  have c1 : Commute ((A ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) - 1) ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ B) :=
    com.sub_left (Commute.one_left _)
  have c2 := c1.sub_right (Commute.one_right _)
  have c3 := (Commute.refl ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ B)).sub_right (Commute.one_right _)
  exact Commute.isNilpotent_add (c2.mul_left c3) (c1.isNilpotent_mul_right x1) y1

end PolarisedDeformation.mt1
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mt1

theorem coreU (hInd : H.InductionIwahoriLevel) (hLo : K.Lo) (hG : K.GaloisCompatibilityAwayFromEll) (hShp : H.TensorShapeAtDivisionPlaces)
    {l n c e e' : ℕ} [Fact l.Prime] {L M Mt L₂ : Fld} [NumberField L] [NumberField M] {σ : Fin c → G}
    {ι : Ql l ≃+* ℂ} {w : Fin c → ℤ} {D U : Set (Ideal Zb)} {θ : G → (Ol l)ˣ} {W : Rep c (Ol l)}
    {χ : Cusp M (Fin 1)} {A : Cusp L (Fin n)} {ρ : Rep n (Ol l)}
    (har : HarrisFields c L M Mt L₂ σ) (fil : Fil L M Mt L₂ σ ι e' w D θ W χ) (on : Odd n) (n1 : 1 < n)
    (dv : IsSplitPlaceSetAwayFromEll l L D) (two : Two D ∅) (conjSelfDual₂ : IsUnitaryConjSelfDual A) (att : IsAttachedIntegerExponent A ι e ρ)
    (pol : IsPolarisedOnTraces₂ (2 * e) (kp L) L (eps l) (gen ρ)) (he : (e + e' : ℤ) = hf (n * c))
    (tile : ∀ φ, multisetSumset (A.inf φ) (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) = apM (n * c) 1)
    (dU : IsSplitPlaceSetAwayFromEll l L U) (dis : Disjoint D U) (hU : ∀ P ∈ U, loc L P ≤ Gal Mt ∧ HasIwahoriFixedVector A P)
    (sph : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ U → Sph A P)
    (ty : ∀ P ∈ D, ∃ (e₀ : ℕ) (ϑ : G → ℂˣ), ¬ l ∣ e₀ ∧ IsDepthZeroSupercuspidalType A P e₀ ϑ ∧ Tm Mt P e₀ ϑ ∧
      orderOf (GaloisComparison.qq Mt P : ZMod e₀) = n ∧ InT ι L P ρ (charPowerOrbit n (GaloisComparison.qq L P) ϑ)) :
    ∃ B : Cusp L (Fin (n * c)), W0 B ∧ Rg B ∧ IsAttachedIntegerExponent B ι (hf (n * c)) (tn ρ W) ∧ Cmp B ι (tn ρ W) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (P ∉ D → P ∉ U → Sph B P) ∧ (P ∈ D → IsSupercuspidalAt₂ B P) ∧
        (P ∈ U → ∀ s (b : Fin s → ℕ), HasParahoricFixedVector A P b → HasParahoricFixedVector B P fun j => c * b j)) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box (n * c) (n * c - 1) L P (tn ρ W)) ∧
      (∀ P ∈ D, DivAt False L P (tn ρ W) (tn ρ W)) := by
  have oc : Odd c := har.odd
  have sh : ∀ P ∈ D, ∃ (e₀ : ℕ) (ϑ : G → ℂˣ), ¬ l ∣ e₀ ∧ IsDepthZeroSupercuspidalType A P e₀ ϑ ∧ Tm Mt P e₀ ϑ ∧
      orderOf (GaloisComparison.qq Mt P : ZMod e₀) = n ∧ Irr (loc Mt P) (red ρ) ∧ Irr (loc L P) (red (tn ρ W)) ∧
      ∃ k', Shape L k' P (red (tn ρ W)) ∧ Ine P ⊓ Gal Mt = Ine P ⊓ Gal k' ∧
        TameTaylorWilesSystems.residueFieldCard₃ k' P = GaloisComparison.qq Mt P ^ n ∧ ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P ∧
          ∀ g ∈ Ine P ⊓ Gal k', tn ρ W g ^ (e₀ * p) = 1 := fun P hP => by
    obtain ⟨e₀, ϑ, a, b, c', d, i⟩ := ty P hP
    obtain ⟨t, cp, od, pu⟩ := b
    exact ⟨e₀, ϑ, a, ⟨t, cp, od, pu⟩, c', d, hShp l n c e₀ L M Mt L₂ σ ι e' w D θ W χ ρ P ϑ har fil dv hP
      (att.1.mono loc_le) a t c' cp od d i⟩
  have oN : Odd (n * c) := on.mul oc
  have N1 : 1 < n * c := by
    have : 0 < c := oc.pos
    nlinarith
  obtain ⟨B, w0, aB, lB⟩ := hInd l n c e L M Mt L₂ σ ι e' w D U θ W χ A ρ har fil on n1 dv two conjSelfDual₂ att pol he
    tile dU dis hU sph fun P hP => by
      obtain ⟨e₀, ϑ, a, b, c', d, i, j, -⟩ := sh P hP
      exact ⟨⟨e₀, ϑ, a, b, c', d⟩, TensorProductLifting.irr_gen i, TensorProductLifting.irr_gen j⟩
  obtain ⟨P₀, h0, -⟩ := id two
  have m0 := dv.max _ h0
  have lo := hLo (n * c) L B P₀ (by omega) har.fdL w0.1.1
  have ap1 := (lo.1.1 w0).2
  have rg : Rg B := ⟨oN, N1, har.fdL, w0.1, lo.2.1 1 one_pos oN ap1, fun P hP => by
    by_cases h : P ∈ D
    · exact .inl (dv.spl P h)
    · by_cases h' : P ∈ U
      · exact .inl (dU.spl P h')
      · exact .inr ((lB P hP).1 h h')⟩
  have cmp : Cmp B ι (tn ρ W) := by
    obtain ⟨e₀, ϑ, -, -, -, -, -, j, -⟩ := sh P₀ h0
    exact (hG l (n * c) L ι B P₀ rg (dv.spl _ h0) ((lB _ m0).2.1 h0) (dv.ne _ h0)).1 _ aB
      (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ ((TensorProductLifting.irr_gen j).mono loc_le))
  have oth : ∀ P : Ideal Zb, P.IsMaximal → HasOtherSupercuspidalPlace l B P := fun P hP => by
    obtain ⟨P', h', -, f⟩ := mh1.two_far two hP
    exact ⟨P', dv.spl _ h', (lB _ (dv.max _ h')).2.1 h', dv.ne _ h', f⟩
  have notD : ∀ P : Ideal Zb, (l : Zb) ∈ P → P ∉ D := fun P h z => dv.ne _ z h
  have notU : ∀ P : Ideal Zb, (l : Zb) ∈ P → P ∉ U := fun P h z => dU.ne _ z h
  refine ⟨B, w0, rg, aB, cmp, lB, fun P hP hl =>
    (cmp.2 P hP (oth P hP)).2 hl w0.2 ((lB P hP).1 (notD P hl) (notU P hl)), fun P hP => ?_⟩
  obtain ⟨e₀, ϑ, a, -, -, -, -, -, k', s, -, -, p, hp, pP, x⟩ := sh P hP
  refine ⟨k', s, False.elim, e₀ * p, ?_, fun g hg => ⟨x g hg, x g hg⟩⟩
  have lp : l.Prime := Fact.out
  rw [lp.dvd_mul]
  rintro (z | z)
  · exact a z
  · rw [Nat.prime_dvd_prime_iff_eq lp hp] at z
    subst z
    exact dv.ne _ hP pP

lemma isRep_one {l : ℕ} [Fact l.Prime] (H : Subgroup G) : IsRep (m := 1) H (fun _ => (1 : GL (Fin 1) (Ol l))) :=
  ⟨fun _ _ _ _ => by simp, continuousOn_const⟩

theorem fillW (hF : H.Fill) (hS : K.Sim) (hFl : K.Fl) {l m₀ k₀ a e : ℕ} [Fact l.Prime] {K X : Fld} (ι : Ql l ≃+* ℂ)
    {D Z : Set (Ideal Zb)} {w₀ : Fin (m₀ ^ a * k₀) → ℤ} (pm : m₀.Prime) (m2 : m₀ ≠ 2) (pk : k₀ = 1 ∨ k₀.Prime)
    (ok : Odd k₀) (km : k₀ ≠ m₀) (a2 : a ≤ 2) (hl : l ∣ m₀ ^ a * k₀ → a = 1) (fd : Fd K) (fX : FiniteDimensional ℚ X)
    (gX : GalOver (kp K) X) (dD : IsSplitPlaceSetAwayFromEll l K D) (qD : ∀ P ∈ D, GaloisComparison.qq K P ≡ 1 [MOD m₀]) (kD : ∀ P ∈ D, (k₀ : Zb) ∉ P) (nD : D.Nonempty)
    (dZ : IsSplitPlaceSetAwayFromEll l K Z) (dis : Disjoint D Z) (ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P)
    (sym : (Finset.univ.val.map fun j => 2 * (e : ℤ) - w₀ j) = Finset.univ.val.map w₀) :
    ∃ (L M Mt L₂ : Fld) (_ : NumberField M) (σ : Fin (m₀ ^ a * k₀) → G) (θ : G → (Ol l)ˣ)
      (W : Rep (m₀ ^ a * k₀) (Ol l)) (χ : Cusp M (Fin 1)), FieldTower₃ K L ∧ LinearlyDisjointFromGalois (kp K) (kp L) X ∧
      LinearlyDisjointFromGalois K L X ∧ LinearlyDisjointFromGalois K Mt X ∧ HarrisFields _ L M Mt L₂ σ ∧
      (∀ P : Ideal Zb, (P ∈ D ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)) → loc K P ≤ Gal L) ∧
      (∀ P ∈ Z, Ine P ⊓ Gal K ≤ Gal L ∧ loc L P ≤ Gal Mt ∧ ∀ g ∈ loc L P, red W g = 1) ∧
      (∀ P ∈ D, GaloisComparison.qq Mt P = GaloisComparison.qq K P ^ (m₀ ^ (a - 1) * k₀) ∧
        (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal K) = m₀ ^ min a 1) ∧
      Fil L M Mt L₂ σ ι e w₀ D θ W χ ∧ ImW L (red W) := by
  have lp : l.Prime := Fact.out
  obtain ⟨T, rT, tT, cT⟩ := mh1.reps_of hFl (F := kp K) (S := {P | P.IsMaximal ∧ (l : Zb) ∈ P}) (B := {l})
    fd.1.tr.1 (fun P hP => ⟨hP.1, fun h => h l (by simp) lp hP.2⟩)
  have hT : ∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ↔ ¬ GreenbergWilesCohomology.Out (kp K) T P) := fun P hP =>
    ⟨fun h => cT P ⟨hP, h⟩, fun h => by
      obtain ⟨Q, hQ, g, -, rfl⟩ := mh1.not_out h
      exact mh1.nat_mem_smul.2 (tT Q hQ).2⟩
  choose θ hθ using fun j => mh1.exists_eps (l := l) (w₀ j)
  have ch : ∀ P ∈ T, ∀ j, IsRep (loc K P) (c1 (θ j)) ∧ PadicHodge.D.cris 1 l K P (c1 (θ j)) ∧
      PadicHodge.D.dR 1 l K P (c1 (θ j)) fun _ => {w₀ j} := fun P hP j =>
    (hS l 1 1 K P _ _ ⟨fd.1.fd, (tT P hP).1, (tT P hP).2⟩ (isRep_one _) (isRep_one _)).2.2.2.2.2.1 (w₀ j) (θ j) (hθ j)
  obtain ⟨L, M, Mt, L₂, iM, σ, ϑ, W, χ, h1, h2, h3, h4, h5, h6, -, -, h7, -, h8, -, h9⟩ :=
    hF l m₀ k₀ a e false K X ι D Z T (fun _ => w₀) (fun _ _ j _ => w₀ j) (fun _ _ j => θ j) pm m2 pk ok km a2 hl fd fX gX dD
      qD kD nD dZ dis rT hT (fun P hP => ell P (tT P hP).1 (tT P hP).2) (fun _ => sym) (fun _ _ _ _ _ => rfl)
      (fun _ P hP j => ⟨(ch P hP j).1, (ch P hP j).2.1, (ch P hP j).2.2, fun _ _ => rfl⟩)
  exact ⟨L, M, Mt, L₂, iM, σ, ϑ true, W true, χ true, h1, h2, h3, h4, h5,
    fun P hP => h6 P (hP.imp id fun z => ⟨z.1, z.2, rfl⟩),
    fun P hP => ⟨(h7 P hP).1, (h7 P hP).2.1, (h7 P hP).2.2 true⟩, h8, (h9 true).1, (h9 true).2.1⟩

end mt1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mt1
variable {l : ℕ} [Fact l.Prime] {m n c : ℕ}

section tn
variable {A B : Type} [CommRing A] [CommRing B]

theorem tensor_val_eq_reindex_kronecker (r : Rep m A) (w : Rep n A) (g : G) :
    (tn r w g).val = Matrix.reindexAlgEquiv A A finProdFinEquiv ((r g).val ⊗ₖ (w g).val) := rfl

theorem map_tensor_rep (f : A →+* B) (r : Rep m A) (w : Rep n A) (g : G) :
    Matrix.GeneralLinearGroup.map f (tn r w g) =
      tn (fun g => Matrix.GeneralLinearGroup.map f (r g)) (fun g => Matrix.GeneralLinearGroup.map f (w g)) g := by
  apply Units.ext
  ext i j
  simp [tensor_val_eq_reindex_kronecker, Matrix.coe_reindexAlgEquiv, Matrix.kroneckerMap_apply]

theorem tensor_eq_one_of_eq_one₂ (r : Rep m A) (w : Rep n A) (g : G) (h : r g = 1) (h' : w g = 1) : tn r w g = 1 := by
  apply Units.ext
  rw [tensor_val_eq_reindex_kronecker, h, h']
  simp [Matrix.one_kronecker_one]
end tn

theorem gen_tensor₂ (r : Rep m (Ol l)) (w : Rep n (Ol l)) (g : G) : gen (tn r w) g = tn (gen r) (gen w) g :=
  map_tensor_rep _ r w g
theorem red_tensor (r : Rep m (Ol l)) (w : Rep n (Ol l)) (g : G) : red (tn r w) g = tn (red r) (red w) g :=
  map_tensor_rep _ r w g

theorem gen_tensor_val (r : Rep m (Ol l)) (w : Rep n (Ol l)) (g : G) :
    (gen (tn r w) g).val = rx ((gen r g).val ⊗ₖ (gen w g).val) := by
  rw [gen_tensor₂]; rfl

theorem gen_one {r : Rep m (Ol l)} {g : G} (h : r g = 1) : gen r g = 1 := by
  simp [gen, h]
theorem red_one {r : Rep m (Ol l)} {g : G} (h : r g = 1) : red r g = 1 := by
  simp [red, h]

theorem gen_tensor_val_of_eq_one {r : Rep m (Ol l)} {w : Rep c (Ol l)} {g : G} (h : w g = 1) :
    (gen (tn r w) g).val = rx ((gen r g).val ⊗ₖ (1 : Matrix (Fin c) (Fin c) (Ql l))) := by
  rw [gen_tensor_val, gen_one h]; rfl

theorem isRep_tensor₂ {H : Subgroup G} {r : Rep m (Ol l)} {w : Rep n (Ol l)} (a : IsRep H r) (b : IsRep H w) :
    IsRep H (tn r w) := by
  refine ⟨fun x hx y hy => ?_, ?_⟩
  · apply Units.ext
    rw [Units.val_mul, tensor_val_eq_reindex_kronecker, tensor_val_eq_reindex_kronecker, tensor_val_eq_reindex_kronecker, a.1 x hx y hy, b.1 x hx y hy, Units.val_mul, Units.val_mul,
      Matrix.mul_kronecker_mul, map_mul]
  · have e : (fun g => ((gen (tn r w) g).val : Matrix (Fin (m * n)) (Fin (m * n)) (Ql l))) =
        fun g => rx ((gen r g).val ⊗ₖ (gen w g).val) := funext fun g => gen_tensor_val r w g
    rw [e]
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    simp only [rx, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply]
    exact ((continuousOn_pi.1 (continuousOn_pi.1 a.2 _) _).mul (continuousOn_pi.1 (continuousOn_pi.1 b.2 _) _))

theorem trace_tensor_rep (r : Rep m (Ql l)) (w : Rep n (Ql l)) (g : G) :
    (tn r w g).val.trace = (r g).val.trace * (w g).val.trace := by
  rw [tensor_val_eq_reindex_kronecker, Matrix.coe_reindexAlgEquiv, ← Matrix.trace_kronecker]
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp finProdFinEquiv.symm (fun i => ((r g).val ⊗ₖ (w g).val) i i)

theorem polarisation_tensor₂ {a b : ℕ} {F L : Fld} {r : Rep m (Ol l)} {w : Rep n (Ol l)} (h : IsPolarisedOnTraces₂ a F L (eps l) (gen r))
    (h' : IsPolarisedOnTraces₂ b F L (eps l) (gen w)) : IsPolarisedOnTraces₂ (a + b) F L (eps l) (gen (tn r w)) := fun s hs hn g hg => by
  have e1 := h s hs hn g hg
  have e2 := h' s hs hn g hg
  rw [gen_tensor₂, gen_tensor₂, trace_tensor_rep, trace_tensor_rep, ← e1, ← e2, pow_add]
  ring

theorem polarisation_of_le {K L : Fld} {a : ℕ} {e : G → Ql l} {r : Rep m (Ql l)} (hK : CM (kp K) K) (hL : CM (kp L) L) (h : K ≤ L)
    (p : IsPolarisedOnTraces₂ a (kp K) K e r) : IsPolarisedOnTraces₂ a (kp L) L e r := fun s hs hn g hg =>
  p s (Gal_anti (mh1.maximalReal_mono h) hs) (mh1.not_gal hK hL h hs hn) g (Gal_anti h hg)

section hodge
variable {k k' : Fld} {P : Ideal Zb} {ρ : Rep n (Ol l)}

theorem cris_loc (e : loc k P = loc k' P) (fd : FiniteDimensional ℚ k') (h : PadicHodge.D.cris n l k P ρ) :
    PadicHodge.D.cris n l k' P ρ := by
  obtain ⟨⟨-, a, b, c⟩, d⟩ := h
  refine ⟨⟨fd, a, b, e ▸ c⟩, fun j hj => ?_⟩
  have : PadicHodge.localGaloisComap j k' P = PadicHodge.localGaloisComap j k P := by simp only [PadicHodge.localGaloisComap, e]
  rw [this]
  exact d j hj

theorem deRham_of_loc_eq₂ (e : loc k P = loc k' P) (fd : FiniteDimensional ℚ k') {M : HodgeTateWeightFamily l} (h : PadicHodge.D.dR n l k P ρ M) :
    PadicHodge.D.dR n l k' P ρ M := by
  obtain ⟨⟨-, a, b, c⟩, d⟩ := h
  refine ⟨⟨fd, a, b, e ▸ c⟩, fun j hj => ?_⟩
  have : PadicHodge.localGaloisComap j k' P = PadicHodge.localGaloisComap j k P := by simp only [PadicHodge.localGaloisComap, e]
  rw [this]
  exact d j hj

theorem exists_deRham_of_crystalline (h : PadicHodge.D.cris n l k P ρ) : ∃ M : HodgeTateWeightFamily l, PadicHodge.D.dR n l k P ρ M := by
  have key : ∀ j, ∃ M, PadicHodge.Ind j P → PadicHodge.HasHT (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j ρ) 1 M := fun j => by
    by_cases hj : PadicHodge.Ind j P
    · obtain ⟨M, -, hM⟩ := ((PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ ((PadicHodge.local_admissibility_laws l).cris_dR _ _ _ (h.2 j hj))).2 1
      exact ⟨M, fun _ => hM⟩
    · exact ⟨0, fun a => (hj a).elim⟩
  choose M hM using key
  exact ⟨M, h.1, fun j hj => ⟨(PadicHodge.local_admissibility_laws l).cris_dR _ _ _ (h.2 j hj), hM j hj⟩⟩

theorem deRham_hodgeTate_unique {M M' : HodgeTateWeightFamily l} (h : PadicHodge.D.dR n l k P ρ M) (h' : PadicHodge.D.dR n l k P ρ M') {j : Qb →+* Ql l}
    (hj : Induces j P) : M j = M' j :=
  Multiset.ext.2 fun i => ((h.2 j hj).2 i).trans ((h'.2 j hj).2 i).symm
end hodge

end mt1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mt1

def G4a (n C : ℕ) : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι
  (π : Cusp K (Fin n)) (R : Rep n (Ol l)) (D : Set (Ideal Zb)) (P : Ideal Zb) (s : ℕ) (b : Fin s → ℕ)
  (τ : G), Rg π → π.Wt 0 → IsAttachedIntegerExponent π ι (hf n) R → Lrg C l K → IsSplitPlaceSetAwayFromEll l K D → Two D ∅ →
  (∀ P' ∈ D, IsSupercuspidalAt₂ π P' ∧ DivAt False K P' R R) → (∀ P' : Ideal Zb, (l : Zb) ∈ P' → P'.IsMaximal → Sph π P') →
  P ∉ D → (l : Zb) ∉ P → Spl K P → loc K P ≤ Gal (cyc l) → (∀ g ∈ loc K P, red R g = 1) →
  TameTaylorWilesSystems.GeneratesProLInertia l K P τ → HasParahoricFixedVector π P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen R τ).val

theorem nf {K : Fld} (h : Fd K) : NumberField K :=
  have := h.1.fd
  { }

variable {l : ℕ} [Fact l.Prime]

theorem isSplitPlaceSetAwayFromEll_of_le {K K' : Fld} {D : Set (Ideal Zb)} (hK : Fd K) (hK' : Fd K') (h : K ≤ K') (d : IsSplitPlaceSetAwayFromEll l K D) : IsSplitPlaceSetAwayFromEll l K' D :=
  ⟨d.max, fun P hP => mh1.spl_mono hK.1 hK'.1 h (d.spl P hP), d.ne, d.fin,
    fun P hP g hg => d.inv P hP g (Gal_anti (mh1.maximalReal_mono h) hg)⟩

theorem lgen_of_inertia_eq {k k' : Fld} {P : Ideal Zb} {τ : G} (h : Ine P ⊓ Gal k = Ine P ⊓ Gal k') (a : TameTaylorWilesSystems.GeneratesProLInertia l k P τ) :
    TameTaylorWilesSystems.GeneratesProLInertia l k' P τ := by
  unfold TameTaylorWilesSystems.GeneratesProLInertia at a ⊢
  rw [← h]
  exact a

theorem lrg_of_loc_le {C : ℕ} {K K' : Fld} (h : Lrg C l K) (s : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal K') :
    Lrg C l K' := ⟨h.1, fun P hP hl g hg => s P hP hl ⟨hg, h.2 P hP hl hg⟩⟩

theorem ell_of {C : ℕ} {K : Fld} (h : Lrg C l K) (P : Ideal Zb) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) : Spl K P :=
  fun _ hg => h.2 P hP hl hg.1

theorem inertialType_orbit_harris_step (hUp : K.Up) (hLo : K.Lo) (hGt : K.InertialTypeCompatibility) {n c' : ℕ} {K L Mt : Fld} [NumberField K] [NumberField L] {ι : Ql l ≃+* ℂ}
    {π : Cusp K (Fin n)} {A : Cusp L (Fin n)} {r : Rep n (Ol l)} {D : Set (Ideal Zb)} {P : Ideal Zb}
    (rg : Rg π) (twr : FieldTower₃ K L) (uA : A.Unitary) (bc : IsWeakBaseChangeOf π A) (att : IsAttachedIntegerExponent π ι (hf n) r) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r))
    (dv : IsSplitPlaceSetAwayFromEll l K D) (two : Two D ∅) (sc : ∀ P ∈ D, IsSupercuspidalAt₂ π P) (hP : P ∈ D) (t1 : HasLargePrimeOrderType π l P) (loL : loc K P ≤ Gal L)
    (cop : c'.Coprime n) (n0 : 0 < n) (hq : GaloisComparison.qq Mt P = GaloisComparison.qq L P ^ c') (le : Ine P ⊓ Gal Mt ≤ Ine P ⊓ Gal L)
    (i0 : (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal L) ≠ 0) (hi : (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal L) ≤ PrimeOrderBound n) :
    ∃ (e₀ : ℕ) (ϑ : G → ℂˣ), ¬ l ∣ e₀ ∧ IsDepthZeroSupercuspidalType A P e₀ ϑ ∧ Tm Mt P e₀ ϑ ∧
      orderOf (GaloisComparison.qq Mt P : ZMod e₀) = n ∧ InT ι L P r (charPowerOrbit n (GaloisComparison.qq L P) ϑ) := by
  obtain ⟨e, ϑ, pe, je, ne, it⟩ := t1
  have kL := mh1.le_of_fieldTower₃ twr
  have hq' : GaloisComparison.qq L P = GaloisComparison.qq K P := mh1.residueCard_eq_of_split₂ kL (dv.max _ hP) loL
  have ie := mh1.inertia_inf_gal_eq_of_decomposition_le kL loL
  have tmL : Tm L P e ϑ := by
    have := it.1
    unfold Tm at this ⊢
    rw [ie]
    exact this
  obtain ⟨P', h', -, f⟩ := mh1.two_far two (dv.max _ hP)
  have inT := ((hGt l n K ι π r P P' rg att (dv.spl _ h') (sc _ h') (dv.ne _ h') f ss (dv.max _ hP) (dv.ne _ hP)).1 _ it.2.2.2).1
  have inL : InT ι L P r (charPowerOrbit n (GaloisComparison.qq L P) ϑ) := by
    obtain ⟨x, Y, e1, e2⟩ := inT
    exact ⟨x, Y, hq' ▸ e1, fun g hg => e2 g (ie ▸ hg)⟩
  have hty := ((hUp n K L π A rg.fd twr rg.conjSelfDual₂.1 uA bc).2.2.2.2.2.2 P).2.2.2.2.2.2.2.1 e ϑ it
  have tmM : Tm Mt P e ϑ := mh1.tameType_of_relIndex_lt tmL pe le i0 (lt_of_le_of_lt hi je)
  have ord : orderOf (GaloisComparison.qq Mt P : ZMod e) = n := by
    rw [hq, hq']
    push_cast
    rw [Nat.Coprime.orderOf_pow (by rw [it.2.2.1]; exact cop.symm), it.2.2.1]
  refine ⟨e, ϑ, fun z => ne ((Nat.prime_dvd_prime_iff_eq Fact.out pe).1 z).symm, hty.1 tmL (by rw [hq']; exact it.2.2.1), tmM, ord, inL⟩

lemma weight_mem_interval {a b d e x c n : ℤ} (ha : 2 * a = n - 1) (hb : 2 * b = c - 1) (hd : 2 * d = n * c - 1) (hE : a + e = d)
    (b0 : 0 ≤ x + (e - b)) (b1 : x + (e + (c - 1) - b) ≤ n * c - 1) : a - c * a ≤ x ∧ x ≤ a + c * a := by
  have hca : 2 * (c * a) = n * c - c := by
    have : 2 * (c * a) = c * (2 * a) := by ring
    rw [this, ha]; ring
  constructor <;> linarith

theorem single (hF : H.Fill) (hS : K.Sim) (hFl : K.Fl) (hInd : H.InductionIwahoriLevel) (hLo : K.Lo) (hG : K.GaloisCompatibilityAwayFromEll) (hShp : H.TensorShapeAtDivisionPlaces)
    (hUp : K.Up) (hBc : K.BaseChangeSupercuspidalSplit) (hAt : K.At) (hGt : K.InertialTypeCompatibility) (hIm : H.ImUp)
    {n m₀ k₀ a C : ℕ} (hC : G4a (n * (m₀ ^ a * k₀)) C) {K K₁ : Fld} [NumberField K] {ι : Ql l ≃+* ℂ}
    {π : Cusp K (Fin n)} {r : Rep n (Ol l)} {D U : Set (Ideal Zb)} (lrg : Lrg C l K)
    (pm : m₀.Prime) (m2 : m₀ ≠ 2) (pk : k₀ = 1 ∨ k₀.Prime) (ok : Odd k₀) (km : k₀ ≠ m₀) (a2 : a ≤ 2)
    (hl : ¬ l ∣ m₀ ^ a * k₀) (on : Odd n) (n1 : 1 < n) (cop : (m₀ ^ (a - 1) * k₀).Coprime n)
    (jb : m₀ ^ min a 1 ≤ PrimeOrderBound n) (dv : IsSplitPlaceSetAwayFromEll l K D) (two : Two D ∅) (qD : ∀ P ∈ D, GaloisComparison.qq K P ≡ 1 [MOD m₀])
    (kD : ∀ P ∈ D, (k₀ : Zb) ∉ P) (fm : IsTypedIwahoriForm π (m₀ ^ a * k₀) l D U) (att : IsAttachedIntegerExponent π ι (hf n) r) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r))
    (t1 : FieldTower₃ K K₁) (f1 : Fd K₁) (lD : ∀ P ∈ D, loc K P ≤ Gal K₁)
    (lL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal K₁)
    (dU : IsSplitPlaceSetAwayFromEll l K₁ U) (dis : Disjoint D U) (cU : ∀ P ∈ U, loc K₁ P ≤ Gal (cyc l))
    (tU : ∀ P ∈ U, ∀ g ∈ loc K₁ P, red r g = 1) :
    (∀ P ∈ U, ∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l K₁ P τ → ∀ (s : ℕ) (b : Fin s → ℕ), HasParahoricFixedVector π P b →
      TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen r τ).val) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris n l K P r ∧ ∃ h : HodgeTateWeightFamily l, PadicHodge.D.dR n l K P r h ∧
      ∀ j, Induces j P → ∀ x ∈ h j, hf n - (m₀ ^ a * k₀ : ℕ) * hf n ≤ x ∧ x ≤ hf n + (m₀ ^ a * k₀ : ℕ) * hf n := by
  set c := m₀ ^ a * k₀ with hc
  have oc : Odd c := by
    rw [hc]
    exact (Odd.pow (pm.odd_of_ne_two m2)).mul ok
  have c0 : 0 < c := oc.pos
  have n0 : 0 < n := by omega
  have := nf f1
  have rg := fm.rg
  have uπ := rg.conjSelfDual₂.1
  have k1 := mh1.le_of_fieldTower₃ t1
  obtain ⟨X, fX, gX, kX, -⟩ := hIm l n K₁ r f1 (att.1.mono (Gal_anti k1))
  have gX' : GalOver (kp K₁) X := ⟨inf_le_left.trans kX, fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩
  set e' := (n * c - 1) / 2 - (n - 1) / 2 with he'
  have hE : ((n - 1) / 2 + e' : ℕ) = (n * c - 1) / 2 := by
    have : n ≤ n * c := Nat.le_mul_of_pos_right _ c0
    have : (n - 1) / 2 ≤ (n * c - 1) / 2 := Nat.div_le_div_right (by omega)
    omega
  have dv1 := isSplitPlaceSetAwayFromEll_of_le rg.fd f1 k1 dv
  have nD : D.Nonempty := by
    obtain ⟨P, h, -⟩ := two
    exact ⟨P, h⟩
  have qD1 : ∀ P ∈ D, GaloisComparison.qq K₁ P ≡ 1 [MOD m₀] := fun P hP => by
    rw [mh1.residueCard_eq_of_split₂ k1 (dv.max _ hP) (lD P hP)]
    exact qD P hP
  let w : Fin c → ℤ := fun j => e' + j - hf c
  obtain ⟨L, M, Mt, L₂, iM, σ, θ, W, χ, h1, -, -, -, har, h6, h7, h8, fil, -⟩ :=
    fillW (e := e') (w₀ := w) hF hS hFl ι (Z := U) pm m2 pk ok km a2 (fun z => (hl z).elim) f1 fX gX' dv1 qD1 kD nD dU dis
      (fun P hP hl' => mh1.spl_mono rg.fd.1 f1.1 k1 (ell_of lrg P hP hl')) (mh1.w_sym oc fun _ => rfl)
  have tL : FieldTower₃ K L := t1.trans h1
  have kL := mh1.le_of_fieldTower₃ tL
  have k1L := mh1.le_of_fieldTower₃ h1
  have fL := har.fdL
  have := nf fL
  have locD : ∀ P ∈ D, loc K P ≤ Gal L := fun P hP g hg => h6 P (.inl hP) ⟨hg.1, lD P hP hg⟩
  have locl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal L := fun P hP hl' g hg =>
    h6 P (.inr ⟨hP, hl'⟩) ⟨hg.1, lL P hP hl' hg⟩
  have dvL := isSplitPlaceSetAwayFromEll_of_le rg.fd fL kL dv
  have dUL := isSplitPlaceSetAwayFromEll_of_le f1 fL k1L dU
  have sc : ∀ P ∈ D, IsSupercuspidalAt₂ π P := fun P hP => by
    obtain ⟨e, ϑ, -, -, -, it⟩ := fm.ty P hP
    exact (hLo n K π P n0 rg.fd uπ).2.2.2.2.2.2.2.2.1 e ϑ it
  obtain ⟨P₀, h0, -⟩ := id two
  obtain ⟨A, uA, bc⟩ := hBc n K L π P₀ n0 rg.fd tL uπ (sc _ h0) (locD _ h0)
  have up := hUp n K L π A rg.fd tL uπ uA bc
  have attA : IsAttachedIntegerExponent A ι (hf n) r := ((hAt l n K ι π (hf n) r n0 uπ att).1 L A kL).1 bc
  have cmp0 : Cmp π ι r := (hG l n K ι π P₀ rg (dv.spl _ h0) (sc _ h0) (dv.ne _ h0)).1 r att ss
  have pol : IsPolarisedOnTraces₂ (2 * ((n - 1) / 2)) (kp L) L (eps l) (gen r) := by
    have e2 : 2 * ((n - 1) / 2) = n - 1 := by
      obtain ⟨t, rfl⟩ := on
      omega
    rw [e2]
    exact polarisation_of_le rg.fd.1 fL.1 kL fun s hs hn g hg => cmp0.1 s hs hn g hg
  have hM : L ≤ M := har.le
  have leMt : Gal Mt ≤ Gal L := by
    rw [har.cap]
    exact inf_le_left.trans (Gal_anti hM)
  obtain ⟨B, w0, rgB, aB, cmpB, lB, box, div⟩ := coreU hInd hLo hG hShp (e := (n - 1) / 2) (e' := e') (U := U) har fil on n1 dvL two
    (up.2.1 rg.conjSelfDual₂) attA pol (by exact_mod_cast hE)
    (fun φ => by rw [(up.2.2.2.2.2.1 c).1 fm.ap φ]; exact mh1.tile_ap oc fun _ => rfl)
    dUL dis (fun P hP => ⟨(h7 P hP).2.1, (up.2.2.2.2.2.2 P).2.2.1 (fm.iwa P hP)⟩)
    (fun P hP a b => (up.2.2.2.2.2.2 P).2.1 (fm.sph P hP a b))
    (fun P hP => by
      have e1 := mh1.inertia_inf_gal_eq_of_decomposition_le k1L (h6 P (.inl hP))
      have e2 := h8 P hP
      refine inertialType_orbit_harris_step hUp hLo hGt (c' := m₀ ^ (a - 1) * k₀) rg tL uA bc att ss dv two sc hP (fm.ty P hP) (locD P hP) cop n0
        ?_ (inf_le_inf_left _ leMt) ?_ ?_
      · rw [mh1.residueCard_eq_of_split₂ k1L (dv.max _ hP) (h6 P (.inl hP))]
        exact e2.1
      · rw [e1, e2.2]
        exact (pow_pos pm.pos _).ne'
      · rw [e1, e2.2]
        exact jb)
  refine ⟨fun P hP τ gen' s b pf => ?_, fun P hP hl' => ?_⟩
  · have ieq : Ine P ⊓ Gal K₁ = Ine P ⊓ Gal L :=
      le_antisymm (fun g hg => ⟨hg.1, (h7 P hP).1 hg⟩) (inf_le_inf_left _ (Gal_anti k1L))
    have τm : τ ∈ Ine P ⊓ Gal L := ieq ▸ gen'.1
    have notD : P ∉ D := fun z => Set.disjoint_left.1 dis z hP
    have Wτ : W τ = 1 := (fil.out P (dUL.max _ hP) notD).2.2 (dUL.ne _ hP) τ τm
    have pA : HasParahoricFixedVector A P b := (((up.2.2.2.2.2.2 P).2.2.2.2.1 (fm.iwa P hP)).1 s b).1 pf
    have pB := (lB P (dUL.max _ hP)).2.2 hP s b pA
    have ty := hC l L ι B (tn r W) D P s (fun j => c * b j) τ rgB w0.2 aB (lrg_of_loc_le lrg locl) dvL two
      (fun P' h' => ⟨(lB P' (dvL.max _ h')).2.1 h', div P' h'⟩)
      (fun P' hl'' hm => (lB P' hm).1 (fun z => dvL.ne _ z hl'') (fun z => dUL.ne _ z hl'')) notD (dUL.ne _ hP)
      (dUL.spl _ hP) ((loc_mono k1L).trans (cU P hP))
      (fun g hg => by
        rw [red_tensor]
        exact tensor_eq_one_of_eq_one₂ _ _ g (tU P hP g (loc_mono k1L hg)) ((h7 P hP).2.2 g hg))
      (lgen_of_inertia_eq ieq gen') pB
    rw [gen_tensor_val_of_eq_one Wτ] at ty
    exact jordanTypeEquations_desc c0 ty
  · obtain ⟨cr, Mb, dRb, bd⟩ := box P hP hl'
    have at' : LocalLiftingRing.At l L P := ⟨fL.1.fd, hP, hl'⟩
    have sim := hS l n c L P r W at' (attA.1.mono loc_le) (fil.rep.mono loc_le)
    obtain ⟨-, crW, dRW⟩ := fil.ell P hP hl'
    have crr := (sim.2.2.1 cr).1 c0 crW
    obtain ⟨h, dh⟩ := exists_deRham_of_crystalline crr
    have dsum := sim.2.1 h _ dh dRW
    have eL : loc L P = loc K P := mh1.loc_eq kL (locl P hP hl')
    refine ⟨cris_loc eL inferInstance crr, h, deRham_of_loc_eq₂ eL inferInstance dh, fun j hj x hx => ?_⟩
    have eq := deRham_hodgeTate_unique dsum dRb hj
    have b0 := bd j hj (x + w ⟨0, c0⟩) (by
      rw [← eq]
      exact Multiset.mem_bind.2 ⟨x, hx, Multiset.mem_map.2 ⟨_, Multiset.mem_map_of_mem _ (Finset.mem_univ_val _), rfl⟩⟩)
    have b1 := bd j hj (x + w ⟨c - 1, by omega⟩) (by
      rw [← eq]
      exact Multiset.mem_bind.2 ⟨x, hx, Multiset.mem_map.2 ⟨_, Multiset.mem_map_of_mem _ (Finset.mem_univ_val _), rfl⟩⟩)
    have ha := mh1.hf2 on
    have hb := mh1.hf2 oc
    have hd := mh1.hf2 (on.mul oc)
    have hE' : (hf n + (e' : ℤ)) = hf (n * c) := by exact_mod_cast hE
    have p1 : 1 ≤ n * c := Nat.mul_pos n0 c0
    have cn : ((n * c - 1 : ℕ) : ℤ) = (n : ℤ) * c - 1 := by push_cast [Nat.cast_sub p1]; ring
    have v0 : w ⟨0, c0⟩ = e' - hf c := by simp [w]
    have v1 : w ⟨c - 1, by omega⟩ = e' + ((c : ℤ) - 1) - hf c := by
      have cc : ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 := by push_cast [Nat.cast_sub c0]; ring
      show (e' : ℤ) + ((c - 1 : ℕ) : ℤ) - hf c = _
      rw [cc]
    have b0' := b0.1
    have b1' := b1.2
    rw [v0] at b0'
    rw [v1, cn] at b1'
    have nc : ((n * c : ℕ) : ℤ) = (n : ℤ) * c := by push_cast; ring
    rw [nc] at hd
    exact weight_mem_interval ha hb hd hE' b0' b1'

end mt1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mt1
variable {l : ℕ} [Fact l.Prime] {m n c : ℕ}

def pm (X Y : Multiset (G → ℂ)) : Multiset (G → ℂ) := X.bind fun a => Y.map fun b g => a g * b g

theorem chineseRemainder_range_map_mod_pair_of_coprime_pos {a b : ℕ} (h : a.Coprime b) (a0 : 0 < a) (b0 : 0 < b) :
    (Multiset.range (a * b)).map (fun t => (t % a, t % b)) = Multiset.range a ×ˢ Multiset.range b := by
  refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset ?_).2 fun x hx => ?_) (by simp)
  · refine (Multiset.nodup_map_iff_inj_on (Multiset.nodup_range _)).2 fun x hx y hy e => ?_
    have e1 : x ≡ y [MOD a] := congrArg Prod.fst e
    have e2 : x ≡ y [MOD b] := congrArg Prod.snd e
    exact Nat.ModEq.eq_of_lt_of_lt ((Nat.modEq_and_modEq_iff_modEq_mul h).1 ⟨e1, e2⟩)
      (Multiset.mem_range.1 hx) (Multiset.mem_range.1 hy)
  · obtain ⟨t, _, rfl⟩ := Multiset.mem_map.1 hx
    exact Multiset.mem_product.2 ⟨Multiset.mem_range.2 (Nat.mod_lt _ a0), Multiset.mem_range.2 (Nat.mod_lt _ b0)⟩

theorem pm_range_map_eq_range_mul {A : Type} {a b : ℕ} (h : a.Coprime b) (a0 : 0 < a) (b0 : 0 < b) (x y : ℕ → G → ℂ) :
    pm ((Multiset.range a).map x) ((Multiset.range b).map y) =
      (Multiset.range (a * b)).map fun t g => x (t % a) g * y (t % b) g := by
  have := congrArg (Multiset.map fun p : ℕ × ℕ => fun g => x p.1 g * y p.2 g) (chineseRemainder_range_map_mod_pair_of_coprime_pos h a0 b0)
  rw [Multiset.map_map] at this
  rw [pm, Multiset.bind_map]
  simp only [Multiset.map_map]
  refine Eq.trans ?_ this.symm
  show _ = Multiset.map _ ((Multiset.range a).bind fun i => (Multiset.range b).map (Prod.mk i))
  rw [Multiset.map_bind]
  simp only [Multiset.map_map]
  rfl

theorem orb_rel {H : Subgroup G} {ϑ ϑ' : G → ℂˣ} {e e' q : ℕ} (he : ∀ g ∈ H, ϑ g ^ e = 1) (he' : ∀ g ∈ H, ϑ' g ^ e' = 1)
    (ho : orderOf (q : ZMod e) = m) (ho' : orderOf (q : ZMod e') = n) (cp : m.Coprime n) (m0 : 0 < m) (n0 : 0 < n) :
    Multiset.Rel (fun a b : G → ℂ => ∀ g ∈ H, a g = b g) (pm (charPowerOrbit m q ϑ) (charPowerOrbit n q ϑ')) (charPowerOrbit (m * n) q (ϑ * ϑ')) := by
  have hx : ∀ {ϑ : G → ℂˣ} {e k : ℕ}, (∀ g ∈ H, ϑ g ^ e = 1) → orderOf (q : ZMod e) = k → ∀ t, ∀ g ∈ H,
      ϑ g ^ q ^ (t % k) = ϑ g ^ q ^ t := fun {ϑ e k} h1 h2 t g hg => by
    rw [pow_eq_pow_iff_modEq]
    refine Nat.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one (h1 g hg)) ?_
    rw [← ZMod.natCast_eq_natCast_iff]
    have : (q : ZMod e) ^ k = 1 := h2 ▸ pow_orderOf_eq_one _
    push_cast
    conv_rhs => rw [← Nat.mod_add_div t k, pow_add, pow_mul, this, one_pow, mul_one]
  rw [charPowerOrbit, charPowerOrbit, pm_range_map_eq_range_mul (A := Unit) cp m0 n0, charPowerOrbit, Multiset.rel_map]
  refine Multiset.rel_refl_of_refl_on fun t _ g hg => ?_
  simp only [Pi.mul_apply, mul_pow, Units.val_mul, hx he ho t g hg, hx he' ho' t g hg]

theorem tensor_mul_tensor {A : Type} [CommRing A] (a a' : Rep m A) (b b' : Rep n A) (g : G) :
    tn a b g * tn a' b' g = tn (fun g => a g * a' g) (fun g => b g * b' g) g := by
  apply Units.ext
  rw [Units.val_mul, tensor_val_eq_reindex_kronecker, tensor_val_eq_reindex_kronecker, tensor_val_eq_reindex_kronecker, Units.val_mul, Units.val_mul, Matrix.mul_kronecker_mul, map_mul]

theorem inertialType_tensor {ι : Ql l ≃+* ℂ} {K : Fld} {P : Ideal Zb} {r : Rep m (Ol l)} {r' : Rep n (Ol l)}
    {X X' : Multiset (G → ℂ)} (h : InT ι K P r X) (h' : InT ι K P r' X') : InT ι K P (tn r r') (pm X X') := by
  obtain ⟨χ, Y, e1, e2⟩ := h
  obtain ⟨χ', Y', e1', e2'⟩ := h'
  let Z : GL (Fin (m * n)) (Ql l) := tn (fun _ => Y) (fun _ => Y') 1
  let Zi : GL (Fin (m * n)) (Ql l) := tn (fun _ => Y⁻¹) (fun _ => Y'⁻¹) 1
  have hZ : Z⁻¹ = Zi := by
    rw [inv_eq_iff_mul_eq_one, tensor_mul_tensor]
    simp only [mul_inv_cancel]
    exact tensor_eq_one_of_eq_one₂ _ _ _ rfl rfl
  let e := (finProdFinEquiv (m := m) (n := n)).symm
  refine ⟨fun t g => χ (e t).1 g * χ' (e t).2 g, Z, ?_, fun g hg => ?_⟩
  · rw [← e1, ← e1', pm]
    have h1 : (Finset.univ.val.map fun t : Fin (m * n) => fun g => χ (e t).1 g * χ' (e t).2 g) =
        (Finset.univ.val.map fun p : Fin m × Fin n => fun g => χ p.1 g * χ' p.2 g) := by
      rw [← Multiset.map_univ_val_equiv e, Multiset.map_map]
      rfl
    rw [h1, ← Finset.univ_product_univ, Finset.product_val]
    show Multiset.map _ ((Finset.univ.val : Multiset (Fin m)).bind fun i =>
      (Finset.univ.val : Multiset (Fin n)).map (Prod.mk i)) = _
    rw [Multiset.map_bind, Multiset.bind_map]
    simp only [Multiset.map_map]
    rfl
  · have d1 : ∀ a b, ι ((Y * gen r g * Y⁻¹).val a b) = if a = b then χ a g else 0 := fun a b => by
      have := congrFun (congrFun (e2 g hg) a) b
      simpa [Matrix.diagonal_apply] using this
    have d2 : ∀ a b, ι ((Y' * gen r' g * Y'⁻¹).val a b) = if a = b then χ' a g else 0 := fun a b => by
      have := congrFun (congrFun (e2' g hg) a) b
      simpa [Matrix.diagonal_apply] using this
    have hT : Z * gen (tn r r') g * Z⁻¹ =
        tn (fun g => Y * gen r g * Y⁻¹) (fun g => Y' * gen r' g * Y'⁻¹) g := by
      rw [hZ, gen_tensor₂]
      show tn (fun _ => Y) (fun _ => Y') g * _ * tn (fun _ => Y⁻¹) (fun _ => Y'⁻¹) g = _
      rw [tensor_mul_tensor, tensor_mul_tensor]
    rw [hT]
    ext i j
    simp only [tensor_val_eq_reindex_kronecker, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.map_apply,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, map_mul, d1, d2, Matrix.diagonal_apply]
    have ee : (e i = e j) ↔ i = j := e.injective.eq_iff
    by_cases hij : i = j
    · subst hij
      simp [e]
    · have h3 : ¬ ((e i).1 = (e j).1 ∧ (e i).2 = (e j).2) := fun z => hij (ee.1 (Prod.ext z.1 z.2))
      rw [if_neg hij]
      by_cases h4 : (e i).1 = (e j).1
      · have h5 : ¬ (e i).2 = (e j).2 := fun z => h3 ⟨h4, z⟩
        simp [e] at h5 ⊢
        simp [h5]
      · simp [e] at h4 ⊢
        simp [h4]

end mt1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mt1
variable {l : ℕ} [Fact l.Prime] {m m' c : ℕ}

lemma kl_pow {a : kl l} (h : a ^ l = 1) : a = 1 := by
  have lp : l.Prime := Fact.out
  have h2 : (a - 1) ^ l = 0 := by rw [sub_pow_char, h, one_pow, sub_self]
  exact sub_eq_zero.1 ((pow_eq_zero_iff lp.ne_zero).1 h2)

theorem root_norm {x : Ql l} (h : x ^ l = 1) : ‖x - 1‖ < 1 := by
  have lp : l.Prime := Fact.out
  have hn : ‖x‖ = 1 := by
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) lp.ne_zero).1 this
  obtain ⟨y, rfl⟩ : ∃ y : Ol l, (y : Ql l) = x := ⟨⟨x, mem_padicClosureIntegers_iff_norm_le_one₂.2 hn.le⟩, rfl⟩
  have hy : y ^ l = 1 := Subtype.ext (by simpa using h)
  have h3 : residue (Ol l) y = 1 := kl_pow (by rw [← map_pow, hy, map_one])
  have h4 : residue (Ol l) (y - 1) = 0 := by rw [map_sub, map_one, h3, sub_self]
  have := res_eq_zero.1 h4
  simpa using this

theorem roots (s : ℕ) (hs : s ≤ l) : ∃ c : Fin s → Ql l, Function.Injective c ∧
    ∀ j, c j ^ l = 1 ∧ ‖c j - 1‖ < 1 := by
  have lp : l.Prime := Fact.out
  have : NeZero l := ⟨lp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Ql l) l
  refine ⟨fun j => ζ ^ (j : ℕ), fun i j e => ?_, fun j => ?_⟩
  · exact Fin.ext (hζ.pow_inj (by have := i.2; omega) (by have := j.2; omega) e)
  · have e : (ζ ^ (j : ℕ)) ^ l = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    exact ⟨e, root_norm e⟩

theorem place_num {A : Matrix (Fin m) (Fin m) (Ql l)} {B : Matrix (Fin m') (Fin m') (Ql l)}
    (hA : IsNilpotent (A - 1)) (hB : IsNilpotent (B - 1)) (m0 : 0 < m) (m0' : 0 < m') (c0 : 0 < c) :
    ∃ (s : ℕ) (n : Fin (s + 1) → ℕ), (∀ j, 0 < n j) ∧ ∑ j, n j = m * m' * c ∧
      TameTaylorWilesSystems.JordanTypeEquations n (fun _ => 1) (rx (rx (A ⊗ₖ B) ⊗ₖ (1 : Matrix (Fin c) (Fin c) (Ql l)))) ∧
      TameTaylorWilesSystems.Exact n (rx (rx (A ⊗ₖ B) ⊗ₖ (1 : Matrix (Fin c) (Fin c) (Ql l)))) ∧
      ∀ (s₁ s₂ : ℕ) (b : Fin s₁ → ℕ) (b' : Fin s₂ → ℕ), TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) A → TameTaylorWilesSystems.JordanTypeEquations b' (fun _ => 1) B →
        Antitone b → Antitone b' → c * ∑ i ∈ Finset.range m, xt b i * xt b' i ≤ n 0 := by
  set Y := rx (A ⊗ₖ B) with hY
  have nY : IsNilpotent (Y - 1) := by
    obtain ⟨k, hk⟩ := nil_kron hA hB
    exact ⟨k, by rw [hY, rx_sub_one_pow, hk]; simp⟩
  have nR : IsNilpotent (rx (Y ⊗ₖ (1 : Matrix (Fin c) (Fin c) (Ql l))) - 1) := by
    obtain ⟨k, hk⟩ := nY
    exact ⟨k, by rw [rx_sub_one_pow, kron_one_pow, hk]; simp⟩
  have hN : 0 < m * m' * c := by positivity
  obtain ⟨s, n, pos, sum, ty, ex, h0⟩ := exists_type hN nR
  refine ⟨s, n, pos, sum, ty, ex, fun s₁ s₂ b b' h h' a a' => ?_⟩
  have k1 := tens_bound h h' a a' (m + m') (by omega)
  have k2 : ∑ i ∈ Finset.range m, xt b i * xt b' i ≤ ∑ i ∈ Finset.range (m + m'), xt b i * xt b' i :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
  have k3 := rank_kronecker_one_sub_one_pow (c := c) Y 1
  rw [pow_one, pow_one] at k3
  have k4 : (Y - 1).rank = (A ⊗ₖ B - 1).rank := by
    have := rx_sub_one_pow (A ⊗ₖ B) 1
    rw [pow_one, pow_one] at this
    rw [hY, this, rank_reindex_prod]
  rw [k3, k4] at h0
  have k5 : c * (∑ i ∈ Finset.range m, xt b i * xt b' i + (A ⊗ₖ B - 1).rank) ≤ c * (m * m') :=
    Nat.mul_le_mul_left c (by omega)
  rw [mul_add] at k5
  have k6 : c * (m * m') = m * m' * c := mul_comm _ _
  omega

theorem shrink (hFl : K.Fl) {K X N : Fld} (hK : Fd K) (fX : FiniteDimensional ℚ X) (gX : GalOver (kp K) X)
    (fN : FiniteDimensional ℚ N) (gN : GalOver ⊥ N) {S U : Set (Ideal Zb)} {B : Finset ℕ}
    (hS : ∀ P ∈ S, P.IsMaximal ∧ ¬ Off B P) (inv : ∀ P ∈ S, ∀ g ∈ Gal (kp K), g • P ∈ S)
    (invU : ∀ P ∈ U, ∀ g ∈ Gal (kp K), g • P ∈ U) (sub : U ⊆ S) :
    ∃ K₁, FieldTower₃ K K₁ ∧ Fd K₁ ∧ LinearlyDisjointFromGalois (kp K) (kp K₁) X ∧ LinearlyDisjointFromGalois K K₁ X ∧
      (∀ P ∈ S, P ∉ U → loc K₁ P = loc K P) ∧ ∀ P ∈ U, loc K₁ P ≤ Gal N := by
  obtain ⟨T, r, t, c⟩ := mh1.reps_of hFl hK.1.tr.1 hS
  obtain ⟨K₁, h1, h2, h3, h4, h5⟩ := hFl.1 K X T (fun P => if P ∈ U then N else ⊥) hK fX gX r
    (fun P _ => by
      by_cases h : P ∈ U
      · have e : (if P ∈ U then N else ⊥) = N := if_pos h
        show FiniteDimensional ℚ (if P ∈ U then N else ⊥ : Fld) ∧ ∀ g ∈ loc (kp K) P, ∀ x ∈ loc K P ⊓ Gal (if P ∈ U then N else ⊥ : Fld), g * x * g⁻¹ ∈ Gal (if P ∈ U then N else ⊥ : Fld)
        rw [e]
        exact ⟨fN, fun g _ x hx => gN.2 g (Gal_bot g) x hx.2⟩
      · have e : (if P ∈ U then N else ⊥) = ⊥ := if_neg h
        show FiniteDimensional ℚ (if P ∈ U then N else ⊥ : Fld) ∧ ∀ g ∈ loc (kp K) P, ∀ x ∈ loc K P ⊓ Gal (if P ∈ U then N else ⊥ : Fld), g * x * g⁻¹ ∈ Gal (if P ∈ U then N else ⊥ : Fld)
        rw [e]
        exact ⟨inferInstance, fun g _ x _ => Gal_bot _⟩)
  have inU : ∀ Q : Ideal Zb, ∀ g ∈ Gal (kp K), g • Q ∈ U → Q ∈ U := fun Q g hg h => by
    have := invU _ h g⁻¹ (inv_mem hg)
    simpa using this
  refine ⟨K₁, h1, h2, h3, h4, fun P hP hU => ?_, fun P hP => ?_⟩
  · obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out (c P hP)
    have hQU : Q ∉ U := fun z => hU (invU Q z g hg)
    obtain ⟨-, b⟩ := h5 Q hQ g hg
    refine Subgroup.ext fun x => ?_
    rw [mh1.loc_smul hK.1 hg]
    have := b (g⁻¹ * x * g)
    simp only [show g * (g⁻¹ * x * g) * g⁻¹ = x by group, hQU, if_false] at this
    exact this.trans ⟨fun h => h.1, fun h => ⟨h, Gal_bot _⟩⟩
  · obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out (c P (sub hP))
    have hQU : Q ∈ U := inU Q g hg hP
    obtain ⟨-, b⟩ := h5 Q hQ g hg
    intro x hx
    have := (b (g⁻¹ * x * g)).1 (by simpa [show g * (g⁻¹ * x * g) * g⁻¹ = x by group] using hx)
    simp only [hQU, if_true] at this
    have := gN.2 g (Gal_bot g) _ this.2
    simpa [show g * (g⁻¹ * x * g) * g⁻¹ = x by group] using this

end mt1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mt1
variable {l : ℕ} [Fact l.Prime] {m m' c : ℕ}

lemma weights_reflect_eq_self {c e' s : ℕ} (oc : Odd c) {w : Fin c → ℤ} (hw : ∀ j, w j = e' + s * j - s * hf c) :
    (Finset.univ.val.map fun j => 2 * (e' : ℤ) - w j) = Finset.univ.val.map w := by
  conv_rhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  have h2 := mh1.hf2 oc
  have := j.2
  simp only [Function.comp, Fin.revPerm_apply, hw, Fin.val_rev]
  generalize hf c = h at *
  push_cast [Nat.cast_sub (show j.val + 1 ≤ c by omega)]
  linear_combination (s : ℤ) * h2

lemma weights_centred_eq_apM {c e' s : ℕ} (oc : Odd c) {w : Fin c → ℤ} (hw : ∀ j, w j = e' + s * j - s * hf c) :
    (Finset.univ.val.map fun j => (((e' : ℤ) - w j : ℤ) : ℂ)) = apM c s := by
  rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map, apM, ← mh1.fin_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  have h2 := mh1.hf2 oc
  have := j.2
  simp only [Function.comp, Fin.revPerm_apply, hw, Fin.val_rev]
  generalize hf c = h at *
  have h3 : (2 : ℂ) * h = (c : ℂ) - 1 := by exact_mod_cast h2
  push_cast [Nat.cast_sub (show j.val + 1 ≤ c by omega)]
  linear_combination ((s : ℂ) / 2) * h3

lemma sumM_apM_one_tiling (m m' k : ℕ) : multisetSumset (multisetSumset (apM m 1) (apM m' (m ^ 2 * k))) (apM (m ^ 1 * k) m) =
    apM (m * m' * (m ^ 1 * k)) 1 := by
  have a1 := ke.sumset_arithProgression_mul m (m ^ 1 * k) 1
  have a2 := ke.sumset_arithProgression_mul (m * (m ^ 1 * k)) m' 1
  rw [one_mul] at a1 a2
  rw [ke.multisetSumset_assoc, ke.multisetSumset_comm₃ (apM m' _), ← ke.multisetSumset_assoc, a1, show m ^ 2 * k = m * (m ^ 1 * k) by ring, a2]
  congr 1
  ring

lemma sumM_apM_mul_tiling (m m' k : ℕ) : multisetSumset (multisetSumset (apM m (m * k)) (apM m' (m ^ 2 * k))) (apM (m ^ 1 * k) 1) =
    apM (m * m' * (m ^ 1 * k)) 1 := by
  have a1 := ke.sumset_arithProgression_mul (m ^ 1 * k) m 1
  have a2 := ke.sumset_arithProgression_mul (m ^ 1 * k * m) m' 1
  rw [one_mul] at a1 a2
  rw [ke.multisetSumset_comm₃ _ (apM (m ^ 1 * k) 1), ← ke.multisetSumset_assoc, show m * k = m ^ 1 * k by ring, a1,
    show m ^ 2 * k = m ^ 1 * k * m by ring, a2]
  congr 1
  ring

lemma tm_mul_of_relIndex_lt {K K' : Fld} {P : Ideal Zb} {e e' : ℕ} {ϑ : G → ℂˣ} (h : Tm K P (e * e') ϑ) (he : e.Prime) (he' : e'.Prime)
    (le : Ine P ⊓ Gal K' ≤ Ine P ⊓ Gal K) (i0 : (Ine P ⊓ Gal K').relIndex (Ine P ⊓ Gal K) ≠ 0)
    (i1 : (Ine P ⊓ Gal K').relIndex (Ine P ⊓ Gal K) < e) (i2 : (Ine P ⊓ Gal K').relIndex (Ine P ⊓ Gal K) < e') :
    Tm K' P (e * e') ϑ := by
  obtain ⟨a, ⟨N, fN, b⟩, c, g, hg, o⟩ := h
  have h1 : ϑ 1 = 1 := by
    have := a 1 (one_mem _) 1 (one_mem _)
    simpa using this
  obtain ⟨i, p, q, r⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (H := (Ine P ⊓ Gal K').subgroupOf (Ine P ⊓ Gal K)) i0 ⟨g, hg⟩
  have q' : i ≤ (Ine P ⊓ Gal K').relIndex (Ine P ⊓ Gal K) := q
  refine ⟨fun x hx y hy => a x (le hx) y (le hy), ⟨N, fN, fun x hx => b x (le hx)⟩, fun x hx => c x (le hx),
    g ^ i, ?_, ?_⟩
  · simpa [Subgroup.mem_subgroupOf] using r
  · rw [mh1.hom_pow a hg h1, orderOf_pow' _ p.ne', o]
    have c1 : e.Coprime i := he.coprime_iff_not_dvd.2 fun z => by
      have := Nat.le_of_dvd p z
      omega
    have c2 : e'.Coprime i := he'.coprime_iff_not_dvd.2 fun z => by
      have := Nat.le_of_dvd p z
      omega
    rw [(Nat.Coprime.mul_left c1 c2).gcd_eq_one, Nat.div_one]

lemma inertialType_of_rel {ι : Ql l ≃+* ℂ} {K : Fld} {P : Ideal Zb} {n : ℕ} {R : Rep n (Ol l)} {X X' : Multiset (G → ℂ)}
    (h : InT ι K P R X) (r : Multiset.Rel (fun a b : G → ℂ => ∀ g ∈ Ine P ⊓ Gal K, a g = b g) X X') : InT ι K P R X' := by
  obtain ⟨x, Y, e1, e2⟩ := h
  obtain ⟨x', a, b⟩ := mh1.rel_fin _ x _ (e1 ▸ r)
  refine ⟨x', Y, a, fun g hg => ?_⟩
  rw [e2 g hg]
  congr 1
  exact funext fun j => b j g hg

theorem inertialType_orbit_over_both_fields (hUp : K.Up) (hGt : K.InertialTypeCompatibility) {n c' : ℕ} {K L Mt : Fld} [NumberField K] [NumberField L] {ι : Ql l ≃+* ℂ}
    {π : Cusp K (Fin n)} {A : Cusp L (Fin n)} {r : Rep n (Ol l)} {D : Set (Ideal Zb)} {P : Ideal Zb}
    (rg : Rg π) (twr : FieldTower₃ K L) (uA : A.Unitary) (bc : IsWeakBaseChangeOf π A) (att : IsAttachedIntegerExponent π ι (hf n) r) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r))
    (dv : IsSplitPlaceSetAwayFromEll l K D) (two : Two D ∅) (sc : ∀ P ∈ D, IsSupercuspidalAt₂ π P) (hP : P ∈ D) (t1 : HasLargePrimeOrderType π l P) (loL : loc K P ≤ Gal L)
    (cop : c'.Coprime n) (n0 : 0 < n) (hq : GaloisComparison.qq Mt P = GaloisComparison.qq L P ^ c') (le : Ine P ⊓ Gal Mt ≤ Ine P ⊓ Gal L)
    (i0 : (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal L) ≠ 0) (hi : (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal L) ≤ PrimeOrderBound n) :
    ∃ (e : ℕ) (ϑ : G → ℂˣ), e.Prime ∧ PrimeOrderBound n < e ∧ e ≠ l ∧ IsDepthZeroSupercuspidalType A P e ϑ ∧ Tm Mt P e ϑ ∧
      orderOf (GaloisComparison.qq Mt P : ZMod e) = n ∧ e.Coprime (GaloisComparison.qq Mt P) ∧ InT ι L P r (charPowerOrbit n (GaloisComparison.qq L P) ϑ) ∧
      InT ι Mt P r (charPowerOrbit n (GaloisComparison.qq Mt P) ϑ) := by
  obtain ⟨e, ϑ, pe, je, ne, it⟩ := t1
  have kL := mh1.le_of_fieldTower₃ twr
  have hq' : GaloisComparison.qq L P = GaloisComparison.qq K P := mh1.residueCard_eq_of_split₂ kL (dv.max _ hP) loL
  have ie := mh1.inertia_inf_gal_eq_of_decomposition_le kL loL
  have tmL : Tm L P e ϑ := by
    have := it.1
    unfold Tm at this ⊢
    rw [ie]
    exact this
  obtain ⟨P', h', -, f⟩ := mh1.two_far two (dv.max _ hP)
  have inT := ((hGt l n K ι π r P P' rg att (dv.spl _ h') (sc _ h') (dv.ne _ h') f ss (dv.max _ hP) (dv.ne _ hP)).1 _ it.2.2.2).1
  have inL : InT ι L P r (charPowerOrbit n (GaloisComparison.qq L P) ϑ) := by
    obtain ⟨x, Y, e1, e2⟩ := inT
    exact ⟨x, Y, hq' ▸ e1, fun g hg => e2 g (ie ▸ hg)⟩
  have hty := ((hUp n K L π A rg.fd twr rg.conjSelfDual₂.1 uA bc).2.2.2.2.2.2 P).2.2.2.2.2.2.2.1 e ϑ it
  have tmM : Tm Mt P e ϑ := mh1.tameType_of_relIndex_lt tmL pe le i0 (lt_of_le_of_lt hi je)
  have oL : orderOf (GaloisComparison.qq L P : ZMod e) = n := by rw [hq']; exact it.2.2.1
  have ord : orderOf (GaloisComparison.qq Mt P : ZMod e) = n := by
    rw [hq]
    push_cast
    rw [Nat.Coprime.orderOf_pow (by rw [oL]; exact cop.symm), oL]
  refine ⟨e, ϑ, pe, je, ne, hty.1 tmL oL, tmM, ord, ?_, inL, ?_⟩
  · rw [hq, hq']
    exact Nat.Coprime.pow_right _ it.2.1
  · rw [hq]
    exact mh1.int_pow inL le (fun g hg => tmM.2.2.1 g hg) oL cop n0

theorem inertialType_tensor_orbit (hLg : K.WeakTensorLocalConsequences) {K' : Fld} {L Mt : Fld} [NumberField L] {ι : Ql l ≃+* ℂ} {π₁ : Cusp L (Fin m)} {π₁' : Cusp L (Fin m')}
    {A : Cusp L (Fin (m * m'))} {r : Rep m (Ol l)} {r' : Rep m' (Ol l)} {P : Ideal Zb} {c' e e' : ℕ} {ϑ ϑ' : G → ℂˣ}
    (fd : Fd L) (u : π₁.Unitary) (u' : π₁'.Unitary) (uA : A.Unitary) (wt : IsWeakTensorProduct₃ π₁ π₁' A)
    (cm : m.Coprime m') (m0 : 0 < m) (m0' : 0 < m') (ne : m ≠ m') (pe : e.Prime) (pe' : e'.Prime) (el : e ≠ l) (el' : e' ≠ l)
    (ty : IsDepthZeroSupercuspidalType π₁ P e ϑ) (ty' : IsDepthZeroSupercuspidalType π₁' P e' ϑ') (it : InT ι L P r (charPowerOrbit m (GaloisComparison.qq L P) ϑ))
    (it' : InT ι L P r' (charPowerOrbit m' (GaloisComparison.qq L P) ϑ')) (cop : c'.Coprime (m * m')) (hq : GaloisComparison.qq Mt P = GaloisComparison.qq L P ^ c')
    (le : Ine P ⊓ Gal Mt ≤ Ine P ⊓ Gal L) (i0 : (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal L) ≠ 0)
    (i1 : (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal L) < e) (i2 : (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal L) < e') :
    ¬ l ∣ e * e' ∧ IsDepthZeroSupercuspidalType A P (e * e') (ϑ * ϑ') ∧ Tm Mt P (e * e') (ϑ * ϑ') ∧
      orderOf (GaloisComparison.qq Mt P : ZMod (e * e')) = m * m' ∧
      InT ι L P (tn r r') (charPowerOrbit (m * m') (GaloisComparison.qq L P) (ϑ * ϑ')) := by
  have lp : l.Prime := Fact.out
  have nee : e ≠ e' := fun z => by
    subst z
    exact ne (ty.2.2.1.symm.trans ty'.2.2.1)
  have cp : e.Coprime e' := (Nat.coprime_primes pe pe').2 nee
  have hA := (hLg m m' L π₁ π₁' A P fd u u' uA wt).2.2.2 e ϑ e' ϑ' cp cm ty ty'
  refine ⟨?_, hA, tm_mul_of_relIndex_lt hA.1 pe pe' le i0 i1 i2, ?_, ?_⟩
  · rw [lp.dvd_mul]
    rintro (z | z)
    · exact el ((Nat.prime_dvd_prime_iff_eq lp pe).1 z).symm
    · exact el' ((Nat.prime_dvd_prime_iff_eq lp pe').1 z).symm
  · rw [hq]
    push_cast
    rw [Nat.Coprime.orderOf_pow (by rw [hA.2.2.1]; exact cop.symm), hA.2.2.1]
  · exact inertialType_of_rel (inertialType_tensor it it') (orb_rel ty.1.2.2.1 ty'.1.2.2.1 ty.2.2.1 ty'.2.2.1 cm m0 m0')

section congr
variable {H : Subgroup G} {A : Type} [CommRing A]

theorem tensor_rep_congr {r r₂ : Rep m A} {w w₂ : Rep m' A} {g : G} (h : r g = r₂ g) (h' : w g = w₂ g) : tn r w g = tn r₂ w₂ g := by
  apply Units.ext
  rw [tensor_val_eq_reindex_kronecker, tensor_val_eq_reindex_kronecker, h, h']

theorem irr_congr {F : Type} [Field F] {r r₂ : Rep m F} (h : ∀ g ∈ H, r g = r₂ g) (i : Irr H r) : Irr H r₂ := fun V hV =>
  i V fun g hg v hv => by rw [h g hg]; exact hV g hg v hv

theorem big_congr {K : Fld} {r r₂ : Rep m (kl l)} (h : ∀ g ∈ Gal K, r g = r₂ g) (b : Big K r) : Big K r₂ := by
  have e : r₂ '' ((Gal K ⊓ Gal (cyc l) : Subgroup G) : Set G) = r '' ((Gal K ⊓ Gal (cyc l) : Subgroup G) : Set G) :=
    Set.image_congr fun g hg => (h g hg.1).symm
  refine ⟨irr_congr (fun g hg => h g hg.1) b.1, ?_, b.2.2⟩
  rw [e]
  exact b.2.1
end congr

end mt1
end PolarisedDeformation
end
end
