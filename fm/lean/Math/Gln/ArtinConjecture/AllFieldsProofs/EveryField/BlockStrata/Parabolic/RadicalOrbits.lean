import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Parabolic.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical Topology Matrix
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈ val val_eq)
open Matrix (mulVec mulVec_mulVec one_mulVec mulVec_surjective_iff_isUnit)
open Function CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.Cx.FlagStrata ArtinAllFields.EF.Sh ArtinAllFields.EF.Sh.Par

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

section levi2
variable (X : Side p K) (B : Blk N M K) (fin : B.V.Finite)

theorem evG_blockLeviEmbedding (v : Pl K) (g : GA K M) : (evG v (blockLeviEmbedding B fin g)).val =
    if v ∈ B.V then 1 + (1 : Matrix (Fin N) (Fin N) (v.adicCompletion K)).submatrix id (B.idx v) * ((evG v g).val - 1) *
      (1 : Matrix (Fin N) (Fin N) (v.adicCompletion K)).submatrix (B.idx v) id else 1 := (blockLeviEmbedding_spec B fin).2 v g

theorem evG_blockLeviEmbedding_of_not_mem {v : Pl K} (hv : v ∉ B.V) (g : GA K M) : evG v (blockLeviEmbedding B fin g) = 1 :=
  Units.ext (by rw [evG_blockLeviEmbedding, if_neg hv]; rfl)

theorem blockLeviEmbedding_apply_off_block (v : Pl K) (g : GA K M) (i j : Fin N) (n : ¬ (B.Has v i ∧ B.Has v j)) :
    (evG v (blockLeviEmbedding B fin g)).val i j = (1 : Matrix (Fin N) (Fin N) (v.adicCompletion K)) i j := by
  by_cases h : v ∈ B.V
  swap; · simp [evG_blockLeviEmbedding, h]
  rcases not_and_or.1 n with n | n
  · simp [evG_blockLeviEmbedding, h, Matrix.mul_apply, fun k => show i ≠ B.idx v k from fun e => n (e ▸ has_idx h k)]
  · simp [evG_blockLeviEmbedding, h, Matrix.mul_apply, fun k => show B.idx v k ≠ j from fun e => n (e ▸ has_idx h k)]

theorem blockLeviEmbedding_apply_block {v : Pl K} (h : v ∈ B.V) (g : GA K M) (i j : Fin M) :
    (evG v (blockLeviEmbedding B fin g)).val (B.idx v i) (B.idx v j) = (evG v g).val i j := by
  simp [evG_blockLeviEmbedding, h, Matrix.mul_apply, Matrix.one_apply, (idx_mono B v).injective.eq_iff]

theorem blockLeviEmbedding_isTri (g : GA K M) : B.IsTri X (blockLeviEmbedding B fin g) (part B.V g) 1 := isTri_iff.2 fun v => by
  by_cases h : v ∈ B.V
  swap; · simp [evG_blockLeviEmbedding_of_not_mem, h, Matrix.blockTriangular_one]
  refine ⟨fun i j l => (blockLeviEmbedding_apply_off_block B fin v g i j (lab_lt_lab_iff.1 l).2).trans (Matrix.one_apply_ne (lab_lt_lab_iff.1 l).1.ne'),
    Matrix.ext fun i j => ?_, fun i => ?_⟩
  · simp [h, bl, blockLeviEmbedding_apply_block]
  · by_cases k : B.Has v i <;> simp [dl, k, blockLeviEmbedding_apply_off_block]

theorem nat_blockLeviEmbedding (g : GA K M) : X.nat (blockLeviEmbedding B fin g) = blockLeviEmbedding B fin (X.nat g) := ga_ext fun v => Units.ext (by
  by_cases hP : v ∈ X.P
  · rw [evalGL_nat, if_pos hP, val_inverseTranspose, ← map_inv, ← map_inv, evG_blockLeviEmbedding, evG_blockLeviEmbedding, evalGL_nat, if_pos hP, val_inverseTranspose, map_inv]
    split_ifs <;> simp [Matrix.transpose_mul, Matrix.mul_assoc]
  · rw [evalGL_nat, if_neg hP, evG_blockLeviEmbedding, evG_blockLeviEmbedding, evalGL_nat, if_neg hP])

theorem blockLeviEmbedding_part (g : GA K M) : blockLeviEmbedding B fin (part B.V g) = blockLeviEmbedding B fin g := ga_ext fun v => Units.ext (by
  by_cases h : v ∈ B.V <;> simp [evG_blockLeviEmbedding, h])

theorem part_blockLeviEmbedding {S : Set (Pl K)} (le : B.V ⊆ S) (g : GA K M) : part S (blockLeviEmbedding B fin g) = blockLeviEmbedding B fin g := ga_ext fun v => by
  by_cases h : v ∈ S
  · simp [h]
  · simp [h, evG_blockLeviEmbedding_of_not_mem B fin (fun m => h (le m))]

include X in
theorem blockLeviEmbedding_mem_stab {S : Set (Pl K)} (le : B.V ⊆ S) (g : GA K M) : blockLeviEmbedding B fin g ∈ StratumShapiroLemma.stab p S B := by
  refine ⟨?_, ?_⟩
  · show part S (blockLeviEmbedding B fin g) ∈ Par.blockParabolicSubgroup₃ B
    rw [part_blockLeviEmbedding B fin le]
    exact tri_mem (blockLeviEmbedding_isTri X B fin g)
  · show part Sᶜ (blockLeviEmbedding B fin g) ∈ cong p K N
    rw [show part Sᶜ (blockLeviEmbedding B fin g) = 1 from ga_ext fun v => by
      by_cases h : v ∈ S
      · simp [h]
      · simp [h, evG_blockLeviEmbedding_of_not_mem B fin (fun m => h (le m))]]
    exact one_mem _

theorem mem_stratum_stab_of_mem_stb {S : Set (Pl K)} {h : GA K N} (m : h ∈ BorelIwasawa.standardFlagStabilizer p N S) : h ∈ StratumShapiroLemma.stab p S B :=
  ⟨borel_le_parabolic (BorelIwasawa.mem_stb_iff_part_mem.1 m).1, (BorelIwasawa.mem_stb_iff_part_mem.1 m).2⟩

theorem mem_stabAt_iff_of_mem_stab {S : Set (Pl K)} {J : Subgroup (GA K M)} {b : GA K N} (hb : b ∈ StratumShapiroLemma.stab p S B) :
    b ∈ stabAt X B fin S J ↔ blockProjection₃ X B fin ⟨part S b, hb.1⟩ ∈ J := by
  constructor
  · rintro ⟨-, x, hx, e⟩
    obtain rfl : x = ⟨part S b, hb.1⟩ := Subtype.ext e
    exact hx
  · exact fun h => ⟨hb, _, h, rfl⟩

theorem part_blockProjection (b : Par.blockParabolicSubgroup₃ B) : part B.V (blockProjection₃ X B fin b) = blockProjection₃ X B fin b := (isTri_blockProjection X B fin b).at_

theorem stab_split {S : Set (Pl K)} (le : B.V ⊆ S) (J : Subgroup (GA K M)) {h : GA K N} (hh : h ∈ StratumShapiroLemma.stab p S B) :
    ∃ g : GA K M, (blockLeviEmbedding B fin g)⁻¹ * h ∈ stabAt X B fin S J := by
  refine ⟨blockProjection₃ X B fin ⟨part S h, hh.1⟩, ?_⟩
  generalize hg : blockProjection₃ X B fin ⟨part S h, hh.1⟩ = g
  have m := mul_mem (inv_mem (blockLeviEmbedding_mem_stab X B fin le g)) hh
  rw [mem_stabAt_iff_of_mem_stab X B fin m]
  have e : (⟨part S ((blockLeviEmbedding B fin g)⁻¹ * h), m.1⟩ : Par.blockParabolicSubgroup₃ B) =
      (⟨blockLeviEmbedding B fin g, tri_mem (blockLeviEmbedding_isTri X B fin g)⟩ : Par.blockParabolicSubgroup₃ B)⁻¹ * ⟨part S h, hh.1⟩ :=
    Subtype.ext (by simp [part_blockLeviEmbedding B fin le])
  have k : blockProjection₃ X B fin ⟨blockLeviEmbedding B fin g, tri_mem (blockLeviEmbedding_isTri X B fin g)⟩ = g := by
    rw [(tri_unique (isTri_blockProjection X B fin _) (blockLeviEmbedding_isTri X B fin g)).1, ← hg]
    exact part_blockProjection X B fin _
  rw [e, map_mul, map_inv, k, hg, inv_mul_cancel]
  exact one_mem J

theorem blockLeviEmbedding_mulVec_off_block {v : Pl K} (g : GA K M) (x : Fin N → v.adicCompletion K) {i : Fin N} (n : ¬ B.Has v i) :
    ((evG v (blockLeviEmbedding B fin g)).val *ᵥ x) i = x i := by
  simp [mulVec, dotProduct, fun j => blockLeviEmbedding_apply_off_block B fin v g i j (fun h => n h.1), Matrix.one_apply]

theorem blockLeviEmbedding_mulVec_idx {v : Pl K} (h : v ∈ B.V) (g : GA K M) (x : Fin N → v.adicCompletion K) (i : Fin M) :
    ((evG v (blockLeviEmbedding B fin g)).val *ᵥ x) (B.idx v i) = ((evG v g).val *ᵥ (x ∘ B.idx v)) i := by
  refine (Fintype.sum_of_injective (B.idx v) (idx_mono B v).injective _ _ (fun j n => ?_) fun j => ?_).symm
  · exact mul_eq_zero_of_left ((blockLeviEmbedding_apply_off_block B fin v g _ j (fun k => n ((exists_idx k.2).imp fun _ e => e))).trans
      (Matrix.one_apply_ne (fun e => n ⟨i, e⟩))) _
  · exact congrArg (· * x (B.idx v j)) (blockLeviEmbedding_apply_block B fin h g i j).symm

theorem fits_mul {F : CoordSubspace K N} {T T' : Fin N → Set (Pl K)} {v : Pl K} {c : GL (Fin N) (v.adicCompletion K)} (g : GA K M)
    (hout : ∀ i : Fin N, ¬ B.Has v i → (v ∈ T i ↔ v ∈ T' i))
    (hin : v ∈ B.V → ∀ y : Fin M → v.adicCompletion K,
      (∀ j, v ∉ T (B.idx v j) → ((evG v g).val *ᵥ y) j = 0) ↔ ∀ j, v ∉ T' (B.idx v j) → y j = 0)
    (f : Fits T F v c) : Fits T' F v (c * evG v (blockLeviEmbedding B fin g)) := fun x => by
  rw [Units.val_mul, ← mulVec_mulVec]
  refine (f _).trans ⟨fun h i n => ?_, fun h i n => ?_⟩
  · by_cases k : B.Has v i
    · obtain ⟨j, rfl⟩ := exists_idx k
      refine (hin k.1 (x ∘ B.idx v)).1 (fun j n => ?_) j n
      rw [← blockLeviEmbedding_mulVec_idx B fin k.1]
      exact h _ n
    · exact (blockLeviEmbedding_mulVec_off_block B fin g x k).symm.trans (h i fun m => n ((hout i k).1 m))
  · by_cases k : B.Has v i
    · obtain ⟨j, rfl⟩ := exists_idx k
      rw [blockLeviEmbedding_mulVec_idx B fin k.1]
      exact (hin k.1 (x ∘ B.idx v)).2 (fun j n => h _ n) j n
    · exact (blockLeviEmbedding_mulVec_off_block B fin g x k).trans (h i fun m => n ((hout i k).2 m))

include X in
theorem nat_mem_cong_one {a : GA K M} (ha : a ∈ cong 1 K M) : X.nat a ∈ cong 1 K M := by
  have key {a : GA K M} (ha : a ∈ cong 1 K M) (i j) : (X.nat a).val i j ∈ integralFiniteAdeles₈ K := fun v => by
    rw [val_eq, show ev v ((X.nat a).val i j) = (evG v (X.nat a)).val i j from rfl, evalGL_nat]
    split_ifs
    · rw [val_inverseTranspose, ← map_inv, Matrix.transpose_apply]
      exact entry_mem_integers_of_mem_cong (inv_mem ha) j i v
    · simpa [val_eq, val_evalGL] using entry_mem_integers_of_mem_cong ha i j v
  exact mem_cong_one.2 ⟨key ha, fun i j => by rw [← map_inv]; exact key (inv_mem ha) i j⟩

end levi2

theorem exists_perm (σ : Pl K → Equiv.Perm (Fin M)) : ∃ P ∈ cong 1 K M, ∀ v x, (evG v P).val *ᵥ x = x ∘ σ v := by
  let A (σ : Pl K → Equiv.Perm (Fin M)) : Mat K M M := Matrix.of fun i j => idem {v | σ v i = j}
  have e (σ : Pl K → Equiv.Perm (Fin M)) (v : Pl K) (x : Fin M → v.adicCompletion K) : (A σ).map (ev v) *ᵥ x = x ∘ σ v :=
    funext fun i => by simp [A, mulVec, dotProduct, ArtinSoluble.Z.K.Ad.ev_idem, ite_mul]
  have inv (σ τ : Pl K → Equiv.Perm (Fin M)) (h : ∀ v, σ v * τ v = 1) : A τ * A σ = 1 := mat_ext fun v => by
    rw [Matrix.map_mul, Matrix.ext_iff_mulVec]
    intro x
    rw [← mulVec_mulVec, e, e, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
    exact funext fun i => congrArg x (Equiv.ext_iff.1 (h v) i)
  have int (S' : Set (Pl K)) : idem S' ∈ integralFiniteAdeles₈ K := fun v => by
    by_cases h : v ∈ S' <;> simp [val_eq, ArtinSoluble.Z.K.Ad.ev_idem, h]
  refine ⟨⟨A σ, A fun v => (σ v)⁻¹, inv (fun v => (σ v)⁻¹) σ fun v => inv_mul_cancel _, inv σ (fun v => (σ v)⁻¹) fun v => mul_inv_cancel _⟩,
    mem_cong_one.2 ⟨fun i j => int _, fun i j => int _⟩, fun v x => e σ v x⟩

variable (X : Side p K) (B : Blk N M K) (fin : B.V.Finite)

section statements
variable {R : Type} [CommRing R] [IsSt p R] [Algebra ℤ_[p] R] {S : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ}

omit [IsSt p R] [Algebra ℤ_[p] R] in
theorem exists_match {A₁ A : Set (Pos K)} (key : OneKey S B A₁ A) {I J : Pos K} (hI : I ∈ A \ A₁) (hJ : J ∈ A \ A₁) {k : ℕ} (k0 : 0 < k) (kN : k < N)
    (fI : ∀ v, I v ⊆ .range N ∧ (I v).card = k) (fJ : ∀ v, J v ⊆ .range N ∧ (J v).card = k) {v : Pl K} (hv : v ∈ S) (hV : v ∈ B.V) :
    ∃ σ : Equiv.Perm (Fin M), ∀ j, (B.idx v j).1 ∈ J v ↔ (B.idx v (σ j)).1 ∈ I v := by
  obtain ⟨-, out⟩ := key _ hJ _ hI ⟨k, k0, kN, fJ⟩ ⟨k, k0, kN, fI⟩ v hv
  have cnt (L : Finset ℕ) : (Finset.univ.filter fun j : Fin M => (B.idx v j).1 ∈ L).card = (L.filter fun i => B.Has v i).card := by
    refine Finset.card_bij (fun j _ => (B.idx v j).1) (fun j m => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 m).2, has_idx hV j⟩)
      (fun a _ b _ e => (idx_mono B v).injective (Fin.ext e)) fun i m => ?_
    obtain ⟨m, -, l, u⟩ := Finset.mem_filter.1 m
    have e : B.o v + (i - B.o v) = i := Nat.add_sub_cancel' l
    exact ⟨⟨i - B.o v, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, show B.o v + (i - B.o v) ∈ L by rwa [e]⟩, e⟩
  have off : ((J v).filter fun i => ¬ B.Has v i) = (I v).filter fun i => ¬ B.Has v i := by
    ext i
    simp only [Finset.mem_filter]
    exact and_congr_left fun n => out i n
  have a := Finset.card_filter_add_card_filter_not (s := J v) (fun i => B.Has v i)
  have b := Finset.card_filter_add_card_filter_not (s := I v) (fun i => B.Has v i)
  rw [off, (fJ v).2] at a
  rw [(fI v).2] at b
  obtain e : Fintype.card {j : Fin M // (B.idx v j).1 ∈ J v} = Fintype.card {j : Fin M // (B.idx v j).1 ∈ I v} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, cnt, cnt]; omega
  let f := Fintype.equivOfCardEq e
  exact ⟨f.extendSubtype, fun j => ⟨fun m => f.extendSubtype_mem j m, fun m => by_contra fun n => f.extendSubtype_not_mem j n m⟩⟩

include fin in
omit [IsSt p R] [Algebra ℤ_[p] R] in
theorem block_iwasawa (T : Fin N → Set (Pl K)) (y : GA K M) : ∃ q : GA K M, ∃ κ ∈ lvl B.V 1, blockLeviEmbedding B fin (q⁻¹ * y) = blockLeviEmbedding B fin (X.nat κ) ∧
    ∀ v ∈ B.V, ∀ z : Fin M → v.adicCompletion K,
      (∀ j, v ∉ T (B.idx v j) → ((evG v q).val *ᵥ z) j = 0) ↔ ∀ j, v ∉ T (B.idx v j) → z j = 0 := by
  let f (v : Pl K) (j : Fin M) : ℕ := if v ∈ T (B.idx v j) then 0 else 1
  let σ (v : Pl K) : Equiv.Perm (Fin M) := Tuple.sort (f v)
  obtain ⟨π, hπ, eπ⟩ := exists_perm (K := K) fun v => (σ v).symm
  obtain ⟨b, hb, hk⟩ := BorelIwasawa.iwasawa (y⁻¹ * π)
  refine ⟨π * b * π⁻¹, part B.V (X.nat ((π * b * π⁻¹)⁻¹ * y)), ⟨_, nat_mem_cong_one X ?_, rfl⟩, ?_, fun v hv z => ?_⟩
  · rw [show (π * b * π⁻¹)⁻¹ * y = π * (y⁻¹ * π * b)⁻¹ by group]
    exact mul_mem hπ (inv_mem hk)
  · rw [← nat_blockLeviEmbedding X B fin, blockLeviEmbedding_part, nat_blockLeviEmbedding, X.nat_nat]
  have dir {b} (hb : b ∈ BorelIwasawa.borel₂ M K) (z : Fin M → v.adicCompletion K) (hz : ∀ j, v ∉ T (B.idx v j) → z j = 0) :
      ∀ j, v ∉ T (B.idx v j) → ((evG v (π * b * π⁻¹)).val *ᵥ z) j = 0 := by
    intro i ni
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, eπ, Function.comp_apply]
    have ew : z = ((evG v π⁻¹).val *ᵥ z) ∘ (σ v).symm := by
      rw [← eπ, mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, one_mulVec]
    generalize (evG v π⁻¹).val *ᵥ z = w at ew ⊢
    show ∑ j, ev v (b.1 ((σ v).symm i) j) * w j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases l : j < (σ v).symm i
    · exact mul_eq_zero_of_left ((congrArg (ev v) (hb l)).trans (map_zero _)) _
    refine mul_eq_zero_of_right _ ?_
    have mo : f v i ≤ f v (σ v j) := by
      simpa [σ] using Tuple.monotone_sort (f v) (not_lt.1 l)
    have nj : v ∉ T (B.idx v (σ v j)) := fun m => by simp [f, m, ni] at mo
    have := hz _ nj
    rw [ew] at this
    simpa using this
  refine ⟨fun h => ?_, dir hb z⟩
  have := dir (inv_mem hb) _ h
  rwa [mulVec_mulVec, ← Units.val_mul, ← map_mul, show π * b⁻¹ * π⁻¹ * (π * b * π⁻¹) = 1 by group, map_one, Units.val_one, one_mulVec] at this

omit [IsSt p R] [Algebra ℤ_[p] R] in
theorem orb_eq (T : Fin N → Set (Pl K)) (b : GA K N) (κ : GA K M) (H : Subgroup (GA K N)) :
    orb X B fin T b κ H = Set.range fun x : parab (prj_sq T) => (↑(X.nat (b * x.1) * blockLeviEmbedding B fin κ) : GA K N ⧸ H) := by
  unfold orb
  congr 1
  funext x
  congr 1
  simp [nuK, mul_assoc, map_mul]

theorem orbits (hδ : IsChar p S δ) (le : B.V ⊆ wild p K) {A₁ A : Set (Pos K)} (s₁ : X.IsSupp S A₁) (sA : X.IsSupp S A)
    (j₁ : B.Inv X A₁) (jA : B.Inv X A) (sub : A₁ ⊆ A) (key : OneKey S B A₁ A) {I₀ : Pos K} {k : ℕ} (hI : I₀ ∈ A \ A₁)
    (k0 : 0 < k) (kN : k < N) (hI₀ : ∀ v, I₀ v ⊆ .range N ∧ (I₀ v).card = k)
    {T : Fin N → Set (Pl K)} (hT : ∀ v i, v ∈ T i ↔ if v ∈ S then i.1 ∈ I₀ v else i.1 < k)
    {e : Matrix (Fin N) (Fin N) K} (he : e * e = e) (hF : ∀ x : Fin N → K, x ∈ EndAndLeviPositions.stp N K k ↔ e.mulVec x = x)
    (m : ℕ) (hm : m ≠ 0) (ne : (stratumCosets X A₁ A k (stabAt X B fin S (lvl B.V m))).Nonempty) :
    ∃ b : GA K N, IsAdapted₃ (e.map (algebraMap K (Af K))) (prj T) b ∧
      stratumCosets X A₁ A k (stabAt X B fin S (lvl B.V m)) = ⋃ κ ∈ lvl B.V 1, orb X B fin T b κ (stabAt X B fin S (lvl B.V m)) ∧
      (∀ κ ∈ lvl B.V 1, ∃ U, IsOpen U ∧ orb X B fin T b κ (stabAt X B fin S (lvl B.V m)) = U ∩ stratumCosets X A₁ A k (stabAt X B fin S (lvl B.V m))) ∧
      ∀ κ ∈ lvl B.V 1, ∀ κ' ∈ lvl B.V 1, orb X B fin T b κ (stabAt X B fin S (lvl B.V m)) = orb X B fin T b κ' (stabAt X B fin S (lvl B.V m)) ∨
        Disjoint (orb X B fin T b κ (stabAt X B fin S (lvl B.V m))) (orb X B fin T b κ' (stabAt X B fin S (lvl B.V m))) := by
  have fS : S.Finite := hδ.lev.finite
  have leS : B.V ⊆ S := le.trans hδ.lev.wild
  have rk : Module.finrank K (EndAndLeviPositions.stp N K k) = k := StratumShapiroLemma.finrank_standard_step kN.le
  set Hs := StratumShapiroLemma.stab p S B with hHs
  set H := stabAt X B fin S (lvl B.V m) with hH
  let F : CoordSubspace K N := EndAndLeviPositions.stp N K k
  let St0 : Set (GA K N) := allowSet X A F \ allowSet X A₁ F
  have st (a h : GA K N) (hh : h ∈ Hs) (ha : a ∈ St0) : a * h ∈ St0 :=
    ⟨StratumShapiroLemma.allows_stab fin sA jA hh ha.1, fun n => ha.2 (by
      have := StratumShapiroLemma.allows_stab fin s₁ j₁ (inv_mem hh) n
      rwa [mul_inv_cancel_right] at this)⟩
  have back (a h : GA K N) (hh : h ∈ Hs) (ha : a * h ∈ St0) : a ∈ St0 := by
    simpa using st _ _ (inv_mem hh) ha
  have HHs : H ≤ Hs := inf_le_left
  have memQ (a : GA K N) : (↑a : GA K N ⧸ H) ∈ stratumCosets X A₁ A k H ↔ a ∈ St0 :=
    ⟨fun ⟨c, mc, ec⟩ => by simpa using st c _ (HHs (QuotientGroup.eq.1 ec)) mc, fun ha => ⟨a, ha, rfl⟩⟩
  have adapt (a : GA K N) (ha : a ∈ St0) : ∃ c κ, κ ∈ lvl B.V 1 ∧ (∀ v, Fits T F v (evG v c)) ∧
      (↑(X.nat c * blockLeviEmbedding B fin κ) : GA K N ⧸ H) = ↑a := by
    obtain ⟨hA, hA₁⟩ := ha
    simp only [allowSet, Set.mem_setOf_eq, Side.Allows, not_or] at hA hA₁
    have mJ : X.pos F a ∈ A \ A₁ := ⟨(hA.resolve_left hA₁.1).resolve_left hA₁.2.1, hA₁.2.2⟩
    have fJ (v : Pl K) : X.pos F a v ⊆ Finset.range N ∧ (X.pos F a v).card = k := ⟨EndAndLeviPositions.pos_subset .., (EndAndLeviPositions.card_pos ..).trans rk⟩
    let Ta : Fin N → Set (Pl K) := fun i => {v | if v ∈ S then i.1 ∈ X.pos F a v else i.1 < k}
    obtain ⟨h, mh, fits⟩ := exists_fits (F := F) X Ta hδ.lev a fun v i => by simp [Ta, F, rk]
    have matchσ : ∀ v, ∃ σ : Equiv.Perm (Fin M), v ∈ B.V → ∀ j, v ∈ Ta (B.idx v j) ↔ v ∈ T (B.idx v (σ j)) := fun v => by
      by_cases hv : v ∈ B.V
      · obtain ⟨σ, hσ⟩ := exists_match B key hI mJ k0 kN hI₀ fJ (leS hv) hv
        exact ⟨σ, fun _ j => by simpa [Ta, hT, leS hv] using hσ j⟩
      · exact ⟨1, fun h => (hv h).elim⟩
    choose σ hσ using matchσ
    obtain ⟨P, -, eP⟩ := exists_perm (K := K) σ
    have f₁ (v : Pl K) : Fits T F v (evG v (X.nat (a * h) * blockLeviEmbedding B fin P)) := by
      rw [map_mul]
      refine fits_mul B fin P (fun i n => ?_) (fun hv y => ?_) (fits v)
      · simp only [Ta, hT, Set.mem_setOf_eq]
        split_ifs with hv
        · exact ((key _ mJ _ hI ⟨k, k0, kN, fJ⟩ ⟨k, k0, kN, hI₀⟩ v hv).2 i n)
        · rfl
      · simp only [eP, Function.comp_apply]
        exact ⟨fun h j n => by simpa using h ((σ v).symm j) (by rw [hσ v hv]; simpa using n),
          fun h j n => h _ (by rwa [← hσ v hv])⟩
    obtain ⟨g₁, hg₁⟩ := stab_split X B fin leS (lvl B.V m) (inv_mem (mem_stratum_stab_of_mem_stb B mh))
    obtain ⟨q, κ, mκ, eκ, par⟩ := block_iwasawa X B fin T (X.nat (X.nat P⁻¹ * g₁))
    refine ⟨X.nat (a * h) * blockLeviEmbedding B fin P * blockLeviEmbedding B fin q, κ, mκ, fun v => ?_, ?_⟩
    · rw [map_mul]
      exact fits_mul B fin q (fun i _ => Iff.rfl) (fun hv z => par v hv z) (f₁ v)
    · rw [QuotientGroup.eq, hH]
      convert hg₁ using 1
      have : X.nat (blockLeviEmbedding B fin q) * blockLeviEmbedding B fin κ = X.nat (blockLeviEmbedding B fin P⁻¹) * blockLeviEmbedding B fin g₁ := by
        rw [show blockLeviEmbedding B fin κ = X.nat (blockLeviEmbedding B fin (X.nat κ)) by rw [nat_blockLeviEmbedding, X.nat_nat], ← eκ, ← map_mul, ← map_mul, mul_inv_cancel_left,
          nat_blockLeviEmbedding, X.nat_nat, map_mul, ← nat_blockLeviEmbedding]
      rw [map_mul, map_mul, X.nat_nat, mul_assoc _ (X.nat (blockLeviEmbedding B fin q)), this]
      simp [mul_assoc]
  obtain ⟨q₀, a₀, ha₀, -⟩ := ne
  obtain ⟨b, κ₀, -, fb, eb⟩ := adapt a₀ ha₀
  have ad : IsAdapted₃ (e.map (algebraMap K (Af K))) (prj T) b := (ad_iff_fits T he hF b).2 fb
  have lS (g : GA K M) : blockLeviEmbedding B fin g ∈ Hs := blockLeviEmbedding_mem_stab X B fin leS g
  have mb : X.nat b ∈ St0 := back _ _ (lS κ₀) ((memQ _).1 (eb ▸ (memQ a₀).2 ha₀))
  have mbx (x : parab (prj_sq T)) : X.nat (b * x.1) ∈ St0 := by
    have e : X.pos F (X.nat (b * x.1)) = X.pos F (X.nat b) := funext fun v => by
      rw [← EndAndLeviPositions.pos_nat X (F' := F) (F := F) (b * x.1 * b⁻¹) (X.nat b) (v := v)]
      · simp only [← map_mul, inv_mul_cancel_right]
      refine (mulVec_surjective_iff_isUnit.2 (evG v b).isUnit).forall.2 fun y => ?_
      rw [mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel_right, fb v, (ad_iff_fits T he hF _).1 (ad.mul x.2) v]
    simpa only [St0, allowSet, Side.Allows, Set.mem_sdiff, Set.mem_setOf_eq, e] using mb
  refine ⟨b, ad, ?_, fun κ mκ => ?_, fun κ _ κ' _ => ?_⟩
  · refine Set.Subset.antisymm (QuotientGroup.forall_mk.2 fun a ma => ?_) (Set.iUnion₂_subset fun κ _ => ?_)
    · obtain ⟨c, κ, mκ, fc, ec⟩ := adapt a ((memQ a).1 ma)
      refine Set.mem_iUnion₂.2 ⟨κ, mκ, ?_⟩
      rw [orb_eq]
      exact ⟨⟨b⁻¹ * c, ad.inv.mul ((ad_iff_fits T he hF c).2 fc)⟩, by simpa using ec⟩
    · rw [orb_eq]
      exact Set.range_subset_iff.2 fun x => (memQ _).2 (st _ _ (lS κ) (mbx x))
  · suffices key : ∀ q ∈ orb X B fin T b κ H, ∀ᶠ y in 𝓝 q, y ∈ stratumCosets X A₁ A k H → y ∈ orb X B fin T b κ H by
      refine ⟨interior {y | y ∈ stratumCosets X A₁ A k H → y ∈ orb X B fin T b κ H}, isOpen_interior, Set.Subset.antisymm (fun q mq => ⟨?_, ?_⟩) fun q mq => ?_⟩
      · exact mem_interior_iff_mem_nhds.2 (key q mq)
      · rw [orb_eq] at mq
        obtain ⟨x, rfl⟩ := mq
        exact (memQ _).2 (st _ _ (lS κ) (mbx x))
      · have := interior_subset mq.1
        exact this mq.2
    rw [orb_eq]
    rintro _ ⟨x, rfl⟩
    have := sigmaCompact (K := K) (N := N)
    have : SigmaCompactSpace (parab (prj_sq T)) := (isClosed_parab (prj_sq T)).isClosedEmbedding_subtypeVal.sigmaCompactSpace
    have cHs : IsClosed (Hs : Set (GA K N)) :=
      (isClosed_parabolic.preimage (continuous_part S)).inter ((Subgroup.isClosed_of_isOpen _ isOpen_cong).preimage (continuous_part Sᶜ))
    have cν : Continuous (X.nat.comp (parab (prj_sq T)).subtype) := (continuous_nat X).comp continuous_subtype_val
    have down {Z : Set (GA K N)} (cl : IsClosed Z) (stb' : ∀ a ∈ Z, ∀ h ∈ Hs, a * h ∈ Z) :
        ∃ Y : Set (GA K N ⧸ Hs), IsClosed Y ∧ QuotientGroup.mk ⁻¹' Y = Z :=
      have e : QuotientGroup.mk ⁻¹' (QuotientGroup.mk '' Z : Set (GA K N ⧸ Hs)) = Z :=
        Set.ext fun a => ⟨fun ⟨c, mc, ec⟩ => by simpa using stb' c mc _ (QuotientGroup.eq.1 ec), fun ma => ⟨a, ma, rfl⟩⟩
      ⟨_, (QuotientGroup.isQuotientMap_mk _).isClosed_preimage.1 (by rw [e]; exact cl), e⟩
    obtain ⟨Y, cY, eY⟩ := down (Z := allowSet X A F) (X.isClosed_allows fS sA F) fun a ma h hh => StratumShapiroLemma.allows_stab fin sA jA hh ma
    obtain ⟨Y₁, cY₁, eY₁⟩ := down (Z := allowSet X A₁ F) (X.isClosed_allows fS s₁ F) fun a ma h hh => StratumShapiroLemma.allows_stab fin s₁ j₁ hh ma
    have rg : (Set.range fun y : parab (prj_sq T) => (↑(X.nat b * X.nat y.1) : GA K N ⧸ Hs)) = Y ∩ Y₁ᶜ := by
      refine Set.Subset.antisymm (Set.range_subset_iff.2 fun y => ?_) (QuotientGroup.forall_mk.2 fun a ma => ?_)
      · have := mbx y
        rw [map_mul] at this
        exact ⟨eY.ge this.1, fun n => this.2 (eY₁.le n)⟩
      · obtain ⟨c, κ', -, fc, ec⟩ := adapt a ⟨eY.le ma.1, fun n => ma.2 (eY₁.ge n)⟩
        refine ⟨⟨b⁻¹ * c, ad.inv.mul ((ad_iff_fits T he hF c).2 fc)⟩, ?_⟩
        have e₂ := mul_mem (lS κ') (HHs (QuotientGroup.eq.1 ec))
        rw [QuotientGroup.eq]
        simpa [mul_assoc] using e₂
    have lc : IsLocallyClosed (Set.range fun y : parab (prj_sq T) => (↑(X.nat b * X.nat y.1) : GA K N ⧸ Hs)) :=
      rg ▸ cY.isLocallyClosed.inter cY₁.isOpen_compl.isLocallyClosed
    have := cHs
    have opn := open_orbit (H := Hs) (X.nat.comp (parab (prj_sq T)).subtype) cν (X.nat b) lc x
    have oJ : IsOpen (blockProjection₃ X B fin ⁻¹' ((lvl B.V m : Subgroup (GA K M)) : Set (GA K M))) := by
      have e : blockProjection₃ X B fin ⁻¹' ((lvl B.V m : Subgroup (GA K M)) : Set (GA K M)) = blockProjection₃ X B fin ⁻¹' ((fun g : GA K M => part B.V g) ⁻¹' ((lvl B.V m : Subgroup (GA K M)) : Set (GA K M))) := by
        ext y; simp [part_blockProjection]
      rw [e]
      refine IsOpen.preimage (Classical.choose_spec (Classical.choose_spec (Par.exists_proj X fin))).1 ?_
      have := NeZero.mk hm
      exact (Subgroup.isOpen_mono (H₁ := cong m K M) (H₂ := (lvl B.V m).comap (part B.V)) (fun c mc => ⟨c, mc, rfl⟩) isOpen_cong)
    obtain ⟨O, oO, eO⟩ := isOpen_induced_iff.1 oJ
    have inH {h : GA K N} (hh : h ∈ Hs) (ho : part S h ∈ O) : h ∈ H :=
      (mem_stabAt_iff_of_mem_stab X B fin hh).2 (eO.le (show (⟨part S h, hh.1⟩ : Par.blockParabolicSubgroup₃ B) ∈ Subtype.val ⁻¹' O from ho))
    have O1 : (1 : GA K N) ∈ O := eO.ge (show (1 : Par.blockParabolicSubgroup₃ B) ∈ blockProjection₃ X B fin ⁻¹' ((lvl B.V m : Subgroup (GA K M)) : Set (GA K M)) by simp)
    let a₁ := X.nat (b * x.1) * blockLeviEmbedding B fin κ
    have cw : Continuous fun w : parab (prj_sq T) × GA K N => part S ((X.nat (b * w.1.1) * blockLeviEmbedding B fin κ)⁻¹ * w.2) :=
      (continuous_part S).comp ((((continuous_nat X).comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul continuous_const).inv.mul continuous_snd)
    have ev₁ : ∀ᶠ w in 𝓝 (x, a₁), part S ((X.nat (b * w.1.1) * blockLeviEmbedding B fin κ)⁻¹ * w.2) ∈ O :=
      cw.continuousAt.eventually_mem (oO.mem_nhds (by
        show part S ((X.nat (b * x.1) * blockLeviEmbedding B fin κ)⁻¹ * (X.nat (b * x.1) * blockLeviEmbedding B fin κ)) ∈ O
        rw [inv_mul_cancel, map_one]
        exact O1))
    rw [nhds_prod_eq] at ev₁
    obtain ⟨P₁, hP₁, P₂, hP₂, hw⟩ := Filter.eventually_prod_iff.1 ev₁
    have ex := opn (Filter.image_mem_map (m := fun y : parab (prj_sq T) => (↑(X.nat b * X.nat y.1) : GA K N ⧸ Hs)) hP₁)
    have e₁ : (↑a₁ : GA K N ⧸ Hs) = ↑(X.nat b * X.nat x.1) := by
      rw [QuotientGroup.mk_mul_of_mem _ (lS κ), map_mul]
    rw [Filter.Eventually, mem_nhdsWithin_iff_eventually] at *
    have ev₂ := ((QuotientGroup.continuous_mk (N := Hs)).tendsto a₁).eventually (e₁ ▸ ex)
    show ∀ᶠ y in 𝓝 (↑a₁ : GA K N ⧸ H), _
    refine Filter.Eventually.filter_mono (QuotientGroup.isOpenMap_coe.nhds_le a₁) (Filter.eventually_map.2 ?_)
    filter_upwards [hP₂, ev₂] with y hy₂ hy ms
    have : (↑y : GA K N ⧸ Hs) ∈ Set.range fun z : parab (prj_sq T) => (↑(X.nat b * X.nat z.1) : GA K N ⧸ Hs) := by
      rw [rg]; exact ⟨eY.ge ((memQ y).1 ms).1, fun n => ((memQ y).1 ms).2 (eY₁.le n)⟩
    obtain ⟨z, hz, ez⟩ := hy this
    refine ⟨z, QuotientGroup.eq.2 (inH ?_ (hw hz hy₂))⟩
    rw [_root_.mul_inv_rev, map_mul, mul_assoc]
    exact mul_mem (inv_mem (lS κ)) (QuotientGroup.eq.1 ez)
  · refine or_iff_not_imp_right.2 fun nd => ?_
    obtain ⟨q, m₁, m₂⟩ := Set.not_disjoint_iff.1 nd
    rw [orb_eq] at m₁ m₂ ⊢
    rw [orb_eq]
    obtain ⟨x, rfl⟩ := m₁
    obtain ⟨x', e'⟩ := m₂
    have sh (κ κ' : GA K M) (x x' : parab (prj_sq T)) (e' : (↑(X.nat (b * x'.1) * blockLeviEmbedding B fin κ') : GA K N ⧸ H) = ↑(X.nat (b * x.1) * blockLeviEmbedding B fin κ))
        (y : parab (prj_sq T)) : (↑(X.nat (b * y.1) * blockLeviEmbedding B fin κ) : GA K N ⧸ H) ∈
        Set.range fun x : parab (prj_sq T) => (↑(X.nat (b * x.1) * blockLeviEmbedding B fin κ') : GA K N ⧸ H) := by
      refine ⟨y * x⁻¹ * x', QuotientGroup.eq.2 ?_⟩
      convert QuotientGroup.eq.1 e' using 1
      simp [mul_assoc]
    exact Set.Subset.antisymm (Set.range_subset_iff.2 (sh κ κ' x x' e')) (Set.range_subset_iff.2 (sh κ' κ x' x e'.symm))

end statements
end ArtinAllFieldsProofs.StrataBlockAnnihilation
