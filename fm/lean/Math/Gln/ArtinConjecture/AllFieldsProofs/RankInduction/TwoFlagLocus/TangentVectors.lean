import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.Ideals
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.L
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.EF.RankInduction₂.FlaggedLoci ArtinSoluble ArtinSoluble.CA IsLocalRing Matrix TrivSqZeroExt
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {B : Type} [CommRing B] [Algebra O B]

theorem exists_tan_y' {E : ImagQuad p} {F : Fld E} {n : ℕ} {𝔠 : Cond F} {f : 𝕃 O F n →ₐ[O] B} (l : 𝔠.loc O n ≤ RingHom.ker f)
    [IsCNL B] [IsLocalHom f] (hc : ∀ v, 𝔠.cut v = ∅) (ht : 𝔠.tie = ∅) {d} (hd : d ∈ Tan f (𝔠.loc O n)) (Z : ∀ v : WildPrime F, Dec v.1 → Mat n B)
    (hz : ∀ v g i, Z v g i i = d ((uL O F n).δ v g i))
    (mul : ∀ v g h, Z v (g * h) = ((uL O F n).c v g).y.map f * Z v h + Z v g * ((uL O F n).c v h).y.map f)
    (cont : ∀ v i k, IsCont B fun g => Z v g i k) (sup : ∀ v g, Z v g ∈ tri n B (up v.1)) :
    ∃ d' ∈ Tan f (𝔠.loc O n), (∀ j, d' ((uL O F n).t j) = d ((uL O F n).t j)) ∧ ∀ v g i k, d' (((uL O F n).c v g).y i k) = Z v g i k := by
  have := analyticLocalRing_of_isLocalHom f
  have := isCNL_dualNumber (B := B)
  obtain ⟨d', hd', e⟩ := Ser.exists_tan f fun | .c v g (.y i k) => Z v g i k | a => d (Ser.X O a)
  have ey (v g i k) : d' (((uL O F n).c v g).y i k) = Z v g i k := by
    simp only [uL, Loc.of, ElementCoordinate.of, Matrix.add_apply, Matrix.of_apply]
    rw [map_add, e, Matrix.one_apply]; split_ifs <;> simp [tan_one hd']
  have eδ (v g i) : d' ((uL O F n).δ v g i) = d ((uL O F n).δ v g i) := by
    change d' (1 + Ser.X O _) = d (1 + Ser.X O _)
    rw [map_add, map_add, e, tan_one hd, tan_one hd']
  obtain ⟨φ, _, φ1, φ2⟩ := exists_dual hd
  obtain ⟨ψ, _, ψ1, ψ2⟩ := exists_dual hd'
  have lφ : 𝔠.loc O n ≤ RingHom.ker φ := fun r m => TrivSqZeroExt.ext ((φ1 r).trans (l m)) ((φ2 r).trans (hd.2 r m))
  have eq {r} (h : d' r = d r) : ψ r = φ r := TrivSqZeroExt.ext (by rw [φ1, ψ1]) (by rwa [φ2, ψ2])
  have k {r} (h : 𝔠.Eqn O (uL O F n) r) : ψ r = 0 := by
    refine TrivSqZeroExt.ext ((ψ1 r).trans (eqn l h)) ((ψ2 r).trans (?_ : d' r = 0))
    have o := hd.2 r (Ideal.mem_sup_right h.mem)
    cases h with
    | w => exact (e _).trans o
    | tri v g i k a => exact (ey ..).trans (sup v g i k a)
    | chr v g i => rw [map_sub, ey, eδ, hz, sub_self]
    | tors v g j _ => exact (e _).trans o
    | wt v g i h _ _ => rw [map_sub, eδ, epow, tan_const hd']; rwa [map_sub, epow, tan_const hd] at o
    | zero j _ => exact (e _).trans o
    | cut v g i k a => simp [hc, Across] at a
    | half v g i k a _ => simp [ht] at a
    | tie v g i k a => simp [ht] at a
    | modp a _ _ => exact tan_const hd' a
  suffices 𝔠.loc O n ≤ RingHom.ker ψ from ⟨d', ⟨hd'.1, fun r m => (ψ2 r).symm.trans (congrArg snd (this m))⟩, fun j => e _, ey⟩
  refine sup_le ((locs_le_ker_iff_isLoc ψ).2 (isLoc_congr (isLoc lφ) (y_tri lφ) (fun v g i j o => k (.tri v g i j o)) (fun v g i => eq (eδ v g i))
    (fun j => eq (e _)) (fun v g j => eq (e _)) (fun v g i => ?_) (fun v => ?_) (fun v g h => ?_) fun v i j => ?_)) (Ideal.span_le.2 fun r => k)
  · exact (sub_eq_zero.1 ((map_sub ..).symm.trans (k (.chr v g i)))).trans ((eq (eδ ..)).trans (y_diag lφ v g i).symm)
  · have z : Z v 1 = 0 := by simpa [y_one l] using mul v 1 1
    ext i j
    · exact (ψ1 _).trans ((congrFun₂ (y_one l v) i j).trans (by simp [Matrix.one_apply, apply_ite fst]))
    · simp [ψ2, ey, z, Matrix.one_apply, apply_ite snd]
  · ext i j
    · simpa [Matrix.mul_apply, fst_sum, ψ1] using congrFun₂ (y_mul l v g h) i j
    · simp [Matrix.mul_apply, snd_sum, ψ1, ψ2, ey, mul, Finset.sum_add_distrib]
  · have : IsLocalHom (inlHom B B) := ⟨fun _ => isUnit_iff_isUnit_fst.1⟩
    refine (((y_cont l v i j).localHom (inlHom B B)).add (((cont v i j).localHom (inlHom B B)).mul (.const DualNumber.eps))).congr fun g => ?_
    ext <;> simp [ψ1, ψ2, ey]

theorem tri_diag {n : ℕ} {u : Bool} {x y : Mat n B} (hx : x ∈ tri n B u) (hy : y ∈ tri n B u) (i) : (x * y) i i = x i i * y i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
  by_cases o : Out u i j
  · rw [hx i j o, zero_mul]
  · rw [hy j i (by cases u <;> simp only [Out] at o ⊢ <;> simp at o ⊢ <;> omega), mul_zero]

variable {D : Setting p} {k b₀ : ℕ} [IsCNL B] [IsDomain B] {g : 𝕃 O D.K (k + k + 1) →ₐ[O] B} [IsLocalHom g]
  (l : (tied D b₀).loc O (k + k + 1) ≤ RingHom.ker g) (av : (uL O D.K (k + k + 1)).Avoids O 1 (RingHom.ker g)) (p0 : (p : B) ≠ 0)
include l av p0

theorem lift_at (v : DistinguishedWildPrimes D) (m : Dec v.1.1 → SquareBlock k B) (mc : ∀ i j, j < i → IsCont B fun x => m x i j)
    (mm : ∀ x y i j, j < i → m (x * y) i j = (if up v.1.1 then upperLeftBlock₃ k v.1 (((uL O D.K _).map g).c v.1 x).y * m y + m x * upperLeftBlock₃ k v.1 (((uL O D.K _).map g).c v.1 y).y
      else upperLeftBlock₃ k v.1 (((uL O D.K _).map g).c v.1 y).y * m x + m y * upperLeftBlock₃ k v.1 (((uL O D.K _).map g).c v.1 x).y) i j) :
    ∃ u : B, u ≠ 0 ∧ ∃ N : Dec v.1.1 → SquareBlock k B, (∀ i j, IsCont B fun x => N x i j) ∧ (∀ x y, N (x * y) =
      if up v.1.1 then upperLeftBlock₃ k v.1 (((uL O D.K _).map g).c v.1 x).y * N y + N x * upperLeftBlock₃ k v.1 (((uL O D.K _).map g).c v.1 y).y
      else upperLeftBlock₃ k v.1 (((uL O D.K _).map g).c v.1 y).y * N x + N y * upperLeftBlock₃ k v.1 (((uL O D.K _).map g).c v.1 x).y) ∧
      ∀ x i j, j < i → N x i j = u * m x i j := by
  have := analyticLocalRing_of_isLocalHom g
  have hp : (p : B) ∈ maximalIdeal B := fun u => IsScal.p_mem (O := O) ((AnalyticLocalRing.loc (B := B)).1 _ (by rwa [map_natCast]))
  have H := isLoc l
  have t := y_tri l
  have dg (x i) : upperLeftBlock₃ k v.1 (((uL O D.K _).map g).c v.1 x).y i i = g ((uL O D.K _).δ v.1 x (ee k (.inl i))) := by
    rw [← full_V, full_diag]; exact y_diag l ..
  have mV := fun x y => ((loc_blocks H t).2 v.1 x y).1
  have V1 : upperLeftBlock₃ k v.1 (((uL O D.K _).map g).c v.1 1).y = 1 := (congrArg (upperLeftBlock₃ k v.1) (y_one l v.1)).trans (blocks_one₂ v.1).1
  have cV (i j) : IsCont B fun x => upperLeftBlock₃ k v.1 (((uL O D.K _).map g).c v.1 x).y i j := (full_cont H v.1 (.inl i) (.inl j)).congr fun _ => full_V ..
  have tV (x i j) (o : j < i) := (V_tri v.1 (t v.1 x) i j o).1
  let ψ := (algebraMap O B).comp (padicIntHom p O)
  have a (i j) : ∃ x, upperLeftBlock₃ k v.1 (((uL O D.K _).map g).c v.1 x).y i i ≠ ψ (D.K.ε x.1) * upperLeftBlock₃ k v.1 (((uL O D.K _).map g).c v.1 x).y j j := by
    simp only [dg]
    by_cases e : i = j
    · obtain ⟨x, hx⟩ := exists_eps_ne D v.1 ψ p0
      refine ⟨x, fun h => hx (mul_right_cancel₀ ((Group.isUnit x).map (chr l v.1 (ee k (.inl j)))).ne_zero ?_)⟩
      rw [one_mul, chr_apply, ← h, e]
    · obtain ⟨x, hx⟩ := av v.1 (i := ee k (.inl i)) (j := ee k (.inl j)) (by simpa using e)
      refine ⟨x, fun h => hx ?_⟩
      rw [RingHom.mem_ker, map_sub, map_mul, map_epow, h, epow, zpow_one]; exact sub_self _
  change ∀ x i j, j < i → upperLeftBlock₃ k v.1 (((uL O D.K _).map g).c v.1 x).y i j = 0 at tV
  generalize hV : (fun x => upperLeftBlock₃ k v.1 (((uL O D.K _).map g).c v.1 x).y) = V
  have hV' (x) := congrFun hV x
  simp only [hV'] at mm mV V1 cV tV a ⊢
  by_cases u : up v.1.1 <;> simp only [u, if_true, if_false, Bool.false_eq_true] at mm mV ⊢
  · exact (lift_low hp ψ (fun i : Fin (k + 1) => (i.1 : ℤ)) (fun i j h => Fin.ext (by simpa using h)) ⟨⟨V, V1⟩, mV⟩ cV (fun x i j o => tV x i j (by simpa using o)) a m
      (fun i j o => mc i j (by simpa using o)) fun x y i j o => mm x y i j (by simpa using o)).imp fun u h => ⟨h.1, h.2.imp fun N h =>
        ⟨h.1, h.2.1, fun x i j o => h.2.2 x i j (by simpa using o)⟩⟩
  · obtain ⟨u, hu, N, c, mN, e⟩ := lift_low hp ψ (fun i : Fin (k + 1) => -(i.1 : ℤ)) (fun i j h => Fin.ext (by simpa using h))
      ⟨⟨fun x => (V x)ᵀ, by simp [V1]⟩, fun x y => by simp [mV]⟩ (fun i j => cV j i) (fun x i j o => tV x j i (by simpa using o)) a (fun x => (m x)ᵀ)
      (fun i j o => mc j i (by simpa using o)) fun x y i j o => (mm x y j i (by simpa using o)).trans (by
        change _ = ((V x)ᵀ * (m y)ᵀ + (m x)ᵀ * (V y)ᵀ) i j
        rw [← transpose_mul, ← transpose_mul, ← transpose_add, add_comm]; rfl)
    refine ⟨u, hu, fun x => (N x)ᵀ, fun i j => c j i, fun x y => ?_, fun x i j o => e x j i (by simpa using o)⟩
    simp [mN, add_comm]

set_option maxHeartbeats 1000000 in
theorem exists_tan_L {b : ℕ} (hb : b + 2 * D.b ≤ k) (h0 : b₀ = b ∨ b₀ = k + 1 + b) (c m : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → SquareBlock k B)
    (cc : Coc ((uL O D.K _).map g) c) (ct : ∀ v x i j, j < i → c v x i j = 0) (cn : ∀ v i j, IsCont B fun x => c v x i j)
    (mc : ∀ v i j, j < i → IsCont B fun x => m v x i j)
    (mm : ∀ v x y i j, j < i → m v (x * y) i j = (if up v.1.1 then upperLeftBlock₃ k v.1 (((uL O D.K _).map g).c v.1 x).y * m v y + m v x * lowerRightBlock₃ k v.1 (((uL O D.K _).map g).c v.1 y).y
      else upperLeftBlock₃ k v.1 (((uL O D.K _).map g).c v.1 y).y * m v x + m v y * lowerRightBlock₃ k v.1 (((uL O D.K _).map g).c v.1 x).y) i j) :
    ∃ u : B, u ≠ 0 ∧ ∃ d ∈ Tan g ((blk D b₀).loc O (k + k + 1)), (∀ j, d ((uL O D.K _).t j) = 0) ∧
      (∀ (v : DistinguishedWildPrimes D) x i j, d (lowerRightBlock₃ k v.1 ((uL O D.K _).c v.1 x).y i j) - d (upperLeftBlock₃ k v.1 ((uL O D.K _).c v.1 x).y i j) = u * c v x i j) ∧
      ∀ (v : DistinguishedWildPrimes D) x i j, j < i → d (upperRightBlock₆ k v.1 ((uL O D.K _).c v.1 x).y i j) = u * m v x i j := by
  have := analyticLocalRing_of_isLocalHom g
  have hp : (p : B) ∈ maximalIdeal B := fun u => IsScal.p_mem (O := O) ((AnalyticLocalRing.loc (B := B)).1 _ (by rwa [map_natCast]))
  have lb := blk_le_tied.trans l
  have tb := tied_blocks l
  simp only [Coc, fun v x => (tb v x).2] at cc mm
  choose u hu N₀ cN mN eN using fun v => lift_at l av p0 v (m v) (mc v) (mm v)
  have := Fintype.ofFinite (DistinguishedWildPrimes D)
  obtain ⟨α, α', eα, hα⟩ : ∃ α α' : B, α' - α = 1 ∧ ((b₀ = b ∧ α = 0) ∨ (b₀ = k + 1 + b ∧ α' = 0)) :=
    h0.elim (fun h => ⟨0, 1, by simp, .inl ⟨h, rfl⟩⟩) fun h => ⟨-1, 0, by simp, .inr ⟨h, rfl⟩⟩
  let U := ∏ v, u v
  let T (v : WildPrime D.K) (x : Dec v.1) : Mat (k + k + 1) B := if h : v ∈ DistinguishedWildPrimes D then
    fullInv v (fromBlocks ((U * α) • c ⟨v, h⟩ x) ((∏ w ∈ Finset.univ.erase ⟨v, h⟩, u w) • N₀ ⟨v, h⟩ x) 0 ((U * α') • c ⟨v, h⟩ x)) else 0
  have fT (v : DistinguishedWildPrimes D) (x) : full v.1 (T v.1 x) = fromBlocks ((U * α) • c v x) ((∏ w ∈ Finset.univ.erase v, u w) • N₀ v x) 0 ((U * α') • c v x) := by
    simp only [T, dif_pos v.2, full_fullInv]
  have T0 {v} (h : v ∉ DistinguishedWildPrimes D) (x) : T v x = 0 := dif_neg h
  clear_value T
  have tT (v x) : T v x ∈ tri _ B (up v.1) := by
    by_cases h : v ∈ DistinguishedWildPrimes D
    · refine (tri_iff v).2 ?_
      rw [fT ⟨v, h⟩]
      rintro (i | i) (j | j) o <;> simp only [val_ee_inl_eq, val_ee_inr_eq_add] at o
      · simp [ct _ _ i j o]
      · have := i.2; omega
      · rfl
      · simp [ct _ _ i j (by simpa using o)]
    · rw [T0 h]; exact zero_mem _
  have mT (v x y) : T v (x * y) = ((uL O D.K _).c v x).y.map g * T v y + T v x * ((uL O D.K _).c v y).y.map g := by
    by_cases h : v ∈ DistinguishedWildPrimes D
    · refine full_inj v ?_
      have e (x) : full v (((uL O D.K (k + k + 1)).c v x).y.map g) = fromBlocks (upperLeftBlock₃ k v (((uL O D.K _).map g).c v x).y) 0 0 (upperLeftBlock₃ k v (((uL O D.K _).map g).c v x).y) := by
        rw [full_tri _ (y_tri l v x), ← (tb ⟨v, h⟩ x).1]; congr 1; exact (tb ⟨v, h⟩ x).2
      have f' := fT ⟨v, h⟩
      have c' := cc ⟨v, h⟩ x y
      have m' := mN ⟨v, h⟩ x y
      dsimp only at f' c' m'
      rw [full_add, full_mul, full_mul, e, e, f', f', f', c', m']
      generalize upperLeftBlock₃ k v (((uL O D.K (k + k + 1)).map g).c v x).y = A
      generalize upperLeftBlock₃ k v (((uL O D.K (k + k + 1)).map g).c v y).y = A'
      generalize (∏ w ∈ Finset.univ.erase (⟨v, h⟩ : DistinguishedWildPrimes D), u w) = a
      generalize U * α = a₁
      generalize U * α' = a₂
      split_ifs <;> simp only [fromBlocks_multiply, fromBlocks_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        smul_add, smul_zero] <;> congr 1 <;> exact add_comm _ _
    · simp [T0 h]
  have cT (v i j) : IsCont B fun x => T v x i j := by
    by_cases h : v ∈ DistinguishedWildPrimes D
    · obtain ⟨a, b, e, -⟩ := entry v i j
      refine IsCont.congr ?_ fun x => ((e B (T v x)).trans (congrFun₂ (fT ⟨v, h⟩ x) a b)).symm
      rcases a with a | a <;> rcases b with b | b
      · exact ((IsCont.const (U * α)).mul (cn ⟨v, h⟩ a b)).congr fun x => by simp only [fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul]
      · exact ((IsCont.const (∏ w ∈ Finset.univ.erase (⟨v, h⟩ : DistinguishedWildPrimes D), u w)).mul (cN ⟨v, h⟩ a b)).congr fun x => by
          simp only [fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul]
      · exact (IsCont.const (0 : B)).congr fun x => by simp only [fromBlocks_apply₂₁, Matrix.zero_apply]
      · exact ((IsCont.const (U * α')).mul (cn ⟨v, h⟩ a b)).congr fun x => by simp only [fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]
    · simp only [T0 h]; exact .const _
  have inv (v i x) : chr l v i x⁻¹ * chr l v i x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have add (v x y i) : T v (x * y) i i * chr l v i (x * y)⁻¹ = T v x i i * chr l v i x⁻¹ + T v y i i * chr l v i y⁻¹ := by
    rw [mT, Matrix.add_apply, tri_diag (y_tri l v x) (tT v y), tri_diag (tT v x) (y_tri l v y), _root_.mul_inv_rev, map_mul,
      Matrix.map_apply, Matrix.map_apply, y_diag l, y_diag l, ← chr_apply l, ← chr_apply l]
    linear_combination T v y i i * chr l v i y⁻¹ * inv v i x + T v x i i * chr l v i x⁻¹ * inv v i y
  have cψ (v i) : IsCont B fun x => T v x i i * chr l v i x⁻¹ := (cT v i i).mul ((chr_cont l v i).comp continuous_inv)
  have val : (blk D b₀).Valid (k + k + 1) := Cond.Std.valid (b := b₀) ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩
  obtain ⟨s, hs, K⟩ := val.exists_tan D.f1 (RingHom.ker_isPrime g) lb av
  obtain ⟨d₁, hd₁, t₁, δ₁⟩ := K g lb 0 (fun v x i => T v x i i * chr l v i x⁻¹) ⟨fun _ _ => rfl, fun v x y => funext (add v x y), cψ,
    fun v x h => funext fun i => add_tors (O := O) hp p0 (fun x y => add v x y i) (cψ v i) h, fun v x i w _ => by
      obtain ⟨_, w⟩ := Option.ne_none_iff_exists'.1 w
      obtain ⟨⟨h, w1, w2⟩, -⟩ := FlaggedLoci.blk_wt.1 w
      obtain ⟨a, rfl⟩ := (ee k).surjective i
      beta_reduce
      rw [← full_diag v (T v x), fT ⟨v, h⟩]
      rcases a with a | a <;> simp only [val_ee_inl_eq, val_ee_inr_eq_add] at w1 w2 <;> have := a.2 <;> rcases hα with ⟨e, z⟩ | ⟨e, z⟩
      · simp [z]
      · omega
      · omega
      · simp [z], fun _ h => h.elim⟩
  obtain ⟨d, hd, t, y⟩ := exists_tan_y' lb (fun _ => rfl) rfl hd₁ (fun v x => g s • T v x)
    (fun v x i => by rw [δ₁, ← chr_apply l, mul_assoc, mul_assoc, inv, mul_one]; rfl)
    (fun v x y => by simp [mT]) (fun v i j => (IsCont.const _).mul (cT v i j)) fun v x => Submodule.smul_mem _ _ (tT v x)
  have fd (v : DistinguishedWildPrimes D) (x a b) : d (full v.1 ((uL O D.K (k + k + 1)).c v.1 x).y a b) = g s * full v.1 (T v.1 x) a b := by
    obtain ⟨i, j, e, -⟩ := entry' v.1 a b
    rw [e, e, y]; rfl
  refine ⟨g s * U, mul_ne_zero hs (Finset.prod_ne_zero_iff.2 fun v _ => hu v), d, hd, fun j => by simp [t, t₁], fun v x i j => ?_, fun v x i j o => ?_⟩
  · rw [← full_V, ← full_V', fd, fd, fT]
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]
    linear_combination g s * U * c v x i j * eα
  · rw [← full_X, fd, fT]
    simp only [fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul, eN v x i j o, U]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v)]; ring

end ArtinAllFieldsProofs.TwoFlagLocus.L
