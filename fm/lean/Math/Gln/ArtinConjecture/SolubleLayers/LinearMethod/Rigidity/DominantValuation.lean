import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Rigidity.RigidMatrices
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Lifting
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.SkewPairs

namespace ArtinSoluble.L.GaugeRigidity
open Matrix Charts G G.Can Finset
open TwistRankBound (Sp)

set_option linter.unusedSectionVars false
variable {K K' R Q H H' ι σ Γ : Type} [Field K] [Field K'] [CommRing R] [Fintype Q] [DecidableEq Q] [Fintype ι] [Fintype H] [DecidableEq H]
  [Group H] [Fintype H'] [DecidableEq H'] [Group H'] [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {g : Matrix Q Q K}
  {G B : Matrix (Q × H) (Q × H) K} {G' : Matrix (Q × H') (Q × H') K} {φ : H' →* H} {d : Q → K}

theorem exists_red [IsAlgClosed K] {S : Sp K K'} {U : Matrix Q Q K'} (hU : Rigid U) (h : ∀ J, S.R (pminor g J) (pminor U J)) :
    ∃ (V : ValuationSubring K) (Ω : Type) (_ : Field Ω) (j : K' →+* Ω) (f : V →+* Ω) (d c b : _) (M : Matrix Q Q V),
      (∀ {x x'}, S.R x x' → ∃ y : V, y = x ∧ f y = j x') ∧ (∀ i, d i ≠ 0) ∧ (∀ i, c i ≠ 0) ∧
      M.map (algebraMap V K) = ArtinSoluble.G.gauge d g ∧ M.map f = act b c (U.map j) := by
  obtain ⟨V, Ω, _, j, f, y, _, h1, h2⟩ := Gauge.exists_place (S.spec fun s : {s : K × K' // S.R s.1 s.2} => s.2)
  have k {x x'} (h : S.R x x') : ∃ y : V, y = x ∧ f y = j x' := ⟨_, h1 ⟨(x, x'), h⟩, h2 _⟩
  have := Gauge.infinite_residue V K
  obtain ⟨d, M, d0, e⟩ := exists_integral_gauge (R := V) (G := g) fun J => (k (h J)).imp fun _ => And.left
  obtain ⟨c, c0, e' | e'⟩ := ArtinSoluble.G.hartfiel_loewy (G := M.map f) (Minor.rigid_map j.injective hU) (funext fun J => by
    obtain ⟨y, h1, h2⟩ := k (h J)
    rw [principalMinor_map₂, principalMinor_map₂, ← h2]
    exact congrArg f (IsFractionRing.injective V K (by rw [← principalMinor_map₂, e, pminor_gauge d0, ← h1]; rfl)))
  exacts [⟨V, Ω, _, j, f, d, c, false, M, k, d0, c0, e, e'⟩, ⟨V, Ω, _, j, f, d, c, true, M, k, d0, c0, e, e'⟩]

theorem Base.gauge (h : Base g) (hd : ∀ i, d i ≠ 0) : Base (ArtinSoluble.G.gauge d g) := by
  refine ⟨fun a b n => by simp [ArtinSoluble.G.gauge, hd, h.ne a b n], fun a a' b b' i j e => h.minor a a' b b' i j ?_,
    fun a b c i j k e => h.cycle a b c i j k ?_⟩ <;> simp only [ArtinSoluble.G.gauge, of_apply] at e <;> field_simp [hd] at e <;>
    linear_combination e

theorem Base.of_hom {M : Matrix Q Q R} {f : R →+* K'} {i : R →+* K} (h : Base (M.map f)) (inj : Function.Injective i) : Base (M.map i) := by
  refine ⟨fun a b n => mt ?_ (h.ne a b n), fun a a' b b' i j => mt ?_ (h.minor a a' b b' i j), fun a b c i j k => mt ?_ (h.cycle a b c i j k)⟩ <;>
    simp +contextual only [map_apply, ← _root_.map_mul, inj.eq_iff, map_eq_zero_iff _ inj, _root_.map_zero, implies_true]

theorem Base.of_spec [IsAlgClosed K] {U : Matrix Q Q K'} (hU : Base U) (four : 4 ≤ Fintype.card Q) (h : Spec (pminor g) (pminor U)) : Base g := by
  obtain ⟨S, hS⟩ := Sp.of_spec h
  obtain ⟨V, Ω, _, j, f, d, c, b, M, -, d0, c0, e, e'⟩ := exists_red (hU.rigid four) hS
  have k := Base.of_hom (f := .id K') (M := U) hU j.injective
  rw [Gauge.gauge_inv d0 e]
  refine (Base.of_hom (f := f) ?_ (IsFractionRing.injective V K)).gauge (by simpa)
  rw [e']; cases b
  exacts [k.gauge c0, k.transpose.gauge c0]

theorem base_univ {r} {U : Pair Q K} (h : IsUniv id r U) (h2 : (2 : K) ≠ 0) (e) : Base (U e) :=
  ⟨fun _ _ n => h.ne_zero (fun _ => rfl) e n.symm, fun _ _ _ _ => h.minor_ne (fun _ => rfl) e,
    fun _ _ _ i j k => h.cycle_ne h2 (fun _ => rfl) e ⟨i, j, k, i, j, k⟩⟩

theorem pminor_smul (x : K) (g : Matrix Q Q K) (J) : pminor (x • g) J = x ^ J.card * pminor g J := by
  simp [pminor, submatrix_smul]

theorem huge_of_moves [IsAlgClosed K] [CharZero K] [Uncountable K] [Finite σ] (four : 4 ≤ Fintype.card Q) {b b' : σ → K}
    (h : ∀ N : Matrix Q Q K, IsSkew id N → Spec (Sum.elim (pminor g) b) (Sum.elim (pminor N) b')) :
    ∃ (V : ValuationSubring K) (d : Q → K), (∀ i, d i ≠ 0) ∧ Huge V.valuation (ArtinSoluble.G.gauge d g) ∧ ∀ s, b s ∈ V := by
  obtain ⟨U, hU⟩ := exists_univ (K := K) two_ne_zero (c := (id : Q → Q)) (fun _ => rfl) 0
  obtain ⟨x, S₀, x0, hx, h₀⟩ := Sp.exists_small (Sum.elim (pminor (U true)) b')
  obtain ⟨ε, hε⟩ := exists_generic (σ' := Unit) (Sum.elim (pminor g) b)
  obtain ⟨S, hS⟩ := Sp.of_spec (hε K _ (fun _ => x) (h (x⁻¹ • U true) fun a b => by
    rw [Matrix.smul_apply, hU.skew true a b]; simp))
  obtain ⟨T, hT⟩ := sp_comp S S₀
  have pow (n : ℕ) : S.R (ε () ^ n) (x ^ n) := by
    obtain ⟨y, h1, h2⟩ := hS (.inr ()); exact ⟨y ^ n, by simp [h1, h2]⟩
  obtain ⟨V, Ω, _, j, f, d, c, t, M, k, d0, c0, e1, e2⟩ := exists_red (g := ε () • g) ((base_univ hU two_ne_zero true).rigid four)
    fun J => hT (by simpa [pminor_smul, x0] using (pow J.card).mul (hS (.inl (.inl J)))) (h₀ (.inl J))
  refine ⟨V, d, d0, fun n e he R hR z => ?_, fun s => ?_⟩
  · obtain ⟨y, y1 : _ = ε (), y0⟩ := k (hT (hS (.inr ())) hx)
    have nz {e : Fin n ⊕ Fin n → Q} (he : Function.Injective e) : (((U true).map j).submatrix (e ∘ .inr) (e ∘ .inl)).det ≠ 0 :=
      (j.map_det ((U true).submatrix _ _)).symm.trans_ne ((map_ne_zero j).2 (univ_det hU true he))
    refine det_act c0 (nz he) (nz (he.comp (Equiv.sumComm _ _).injective)) t ?_
    let E : Matrix _ _ V := of fun i j => ⟨_, (V.valuation_le_one_iff _).1 (hR i j)⟩
    have m (a b) : (M a b : K) = _ := congrFun₂ e1 a b
    have : (M.submatrix (e ∘ .inr) (e ∘ .inl) - y • E).det = 0 := V.subtype_injective (by
      rw [RingHom.map_det, show V.subtype.mapMatrix (M.submatrix (e ∘ .inr) (e ∘ .inl) - y • E) = ε () • R by
        ext i j; simp [m, E, y1, ArtinSoluble.G.gauge]; ring, det_smul, z]; simp)
    rw [← e2, ← f.map_zero, ← this, RingHom.map_det]
    congr 1; ext; simp [y0]
  · obtain ⟨y, y1 : _ = b s, -⟩ := k (hT (hS (.inl (.inr s))) (h₀ (.inr s)))
    exact y1 ▸ y.2

theorem spread_of_gauge (h : Spread (ArtinSoluble.G.gauge (d ∘ Prod.fst) G)) : Spread G := fun k e W hW Y cl =>
  h k e (W.map (LinearMap.mulRight K fun j => (d (e j))⁻¹)) ((Submodule.finrank_map_le _ _).trans hW) Y fun x hx y hy i =>
    ⟨_, W.smul_mem (d (e i)) (cl x hx y hy i), funext fun _ => (div_eq_mul_inv _ _).symm⟩

theorem exists_top (s : ι → Γ) {n} (h : n ≤ Fintype.card ι) : ∃ T : Finset ι, T.card = n ∧ ∀ i ∈ T, ∀ j ∉ T, s j ≤ s i := by
  classical
  induction n with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    obtain ⟨T, rfl, hT⟩ := ih (by omega)
    obtain ⟨a, h1, h2⟩ := Tᶜ.exists_max_image s (card_pos.1 (by rw [card_compl]; omega))
    simp only [mem_compl] at h1 h2
    exact ⟨insert a T, card_insert_of_notMem h1, by simp +contextual [h2, hT]⟩

theorem small_support (hd : ∀ i, d i ≠ 0) (h : Huge v (ArtinSoluble.G.gauge d g)) (hB : Bounded v B) (e : ι ↪ Q) {k : ℕ} {W : Submodule K (ι → K)}
    (hW : Module.finrank K W ≤ k) (big : 2 * k + 2 ≤ Fintype.card ι) (f : ι → H → K)
    (hf : ∀ i x, (fun j => ∑ y, B (e i, x) (e j, y) * f j y - f i x * g (e i) (e j)) ∈ W) :
    ∃ Y : Finset ι, Y.card ≤ k ∧ ∀ i ∉ Y, ∀ x, f i x = 0 := by
  classical
  obtain ⟨w, w0, hw⟩ := hB
  choose x hx using fun i => Finite.exists_max fun y => w (e i, y) * v (f i y / d (e i))
  obtain ⟨T, cT, hT⟩ := exists_top (fun i => w (e i, x i) * v (f i (x i) / d (e i))) (n := k + 1) (by omega)
  suffices ∃ i ∈ T, f i (x i) = 0 by
    obtain ⟨i, hi, z⟩ := this
    refine ⟨T.erase i, by simp [hi, cT], fun j hj y => ?_⟩
    obtain rfl | n := eq_or_ne j i
    · simpa [z, w0 _, hd] using hx j y
    · simpa [z, w0 _, hd] using (hx j y).trans (hT i hi j (by simpa [n] using hj))
  by_contra! nz
  obtain ⟨a, ha⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin (k + 1)) (s := T) (by simp [cT])
  obtain ⟨b, hb⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin (k + 1)) (s := Tᶜ) (by simp [card_compl]; omega)
  simp only [Set.range_subset_iff, mem_coe, mem_compl] at ha hb
  let r (i) : W := (-d (e (a i)) / f (a i) (x (a i))) • ⟨_, hf (a i) (x (a i))⟩
  have := h (k + 1) (e ∘ Sum.elim b a) (e.injective.comp (b.injective.sumElim a.injective fun i j k => hb i (k ▸ ha j)))
    (of fun i j => (r i).1 (b j) * (d (e (b j)))⁻¹) fun i j => by
      have n := nz _ (ha i)
      refine (congrArg v (?_ : _ = (∑ y, B (e (a i), x (a i)) (e (b j), y) * (f (b j) y / d (e (b j)))) /
        (f (a i) (x (a i)) / d (e (a i))))).trans_le ?_
      · simp [r, ArtinSoluble.G.gauge, ← mul_div_assoc, ← sum_div]; field_simp [hd]; ring
      rw [map_div₀]
      refine div_le_one_of_le₀ (v.map_sum_le fun y _ => le_of_mul_le_mul_left
        (le_trans ?_ ((hx _ y).trans (hT _ (ha i) _ (hb j)))) (zero_lt_iff.2 (w0 _))) zero_le
      rw [_root_.map_mul, ← mul_assoc]; gcongr; exact hw _ _
  have li : LinearIndependent K r := .of_comp (LinearMap.mulRight K (fun j => (d (e (b j)))⁻¹) ∘ₗ LinearMap.funLeft K K b ∘ₗ W.subtype)
    (linearIndependent_rows_of_det_ne_zero this)
  simpa using li.fintype_card_le_finrank.trans hW

theorem Tight.cover [IsAlgClosed K] [CharZero K] (hG : Tight g G) (h : Cover G G' φ) (hd : ∀ i, d i ≠ 0) (hg : Huge v (ArtinSoluble.G.gauge d g))
    (hB : ∀ s, (∀ x, φ (s x) = x) → ∀ θ : φ.ker →* K, θ ≠ 1 → Bounded v (blk G' s θ)) : Tight g G' := fun ι _ e k W hW big f hf => by
  have := Classical.decEq ι
  let F (θ : φ.ker →* K) (i : ι) (y : H') : K := ∑ ε : φ.ker, θ ε * f i (ε.1⁻¹ * y)
  have eqv (θ i y) (γ : φ.ker) : F θ i (γ * y) = θ γ * F θ i y := by
    simp only [F, Finset.mul_sum]
    exact (Fintype.sum_equiv (.mulLeft γ) _ _ fun ε => by simp [mul_assoc]).symm
  choose s hs using h.surj
  have int (θ i x) : (fun j => ∑ y, blk G' s θ (e i, x) (e j, y) * F θ j (s y) - F θ i (s x) * g (e i) (e j)) ∈ W := by
    convert W.sum_mem (t := univ) fun (ε : φ.ker) _ => W.smul_mem (θ ε) (hf i (ε.1⁻¹ * s x)) using 1
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib]
    refine congrArg₂ _ (.trans (b := ∑ y, G' (e i, s x) (e j, y) * F θ j y) ?_ ?_) (by simp only [F, Finset.sum_mul, mul_assoc])
    · rw [sum_section hs]; simp only [blk, of_apply, eqv, Finset.sum_mul, mul_assoc]
    simp only [F, Finset.mul_sum]
    exact sum_comm.trans (sum_congr rfl fun ε _ =>
      Fintype.sum_equiv (.mulLeft ε.1⁻¹) _ _ fun y => by rw [← h.inv ε⁻¹]; exact mul_left_comm _ _ _)
  have key (θ) : ∃ Y : Finset ι, Y.card ≤ k * Fintype.card H ∧ ∀ i ∉ Y, ∀ x y, F θ i x = F θ i y := by
    simp only [(bijective_section hs).2.forall, eqv]
    obtain rfl | n := eq_or_ne θ 1
    · obtain ⟨Y, h1, h2⟩ := hG ι e k W hW big (fun i x => F 1 i (s x)) fun i x => by
        simpa only [blk, of_apply, MonoidHom.one_apply, mul_one, h.push, hs] using int 1 i x
      exact ⟨Y, h1, fun i hi x y => congrArg (1 * ·) (h2 i hi _ _)⟩
    · obtain ⟨Y, h1, h2⟩ := small_support hd hg (hB s hs θ n) e hW big _ (int θ)
      exact ⟨Y, h1.trans (Nat.le_mul_of_pos_right _ Fintype.card_pos), fun i hi x y => by simp [h2 i hi]⟩
  choose Y h1 h2 using key
  obtain ⟨η, ⟨inj, -⟩, -⟩ := exists_chars K h.prime
  refine ⟨univ.biUnion fun δ => Y (η δ), (card_biUnion_le_card_mul _ _ _ fun _ _ => h1 _).trans_eq ?_, fun i hi x y => ?_⟩
  · rw [← Fintype.card_of_bijective (bijective_section hs), Fintype.card_prod, card_univ]; ring
  have u : IsUnit (of fun i ε => η i ε) :=
    linearIndependent_rows_iff_isUnit.1 ((linearIndependent_monoidHom φ.ker K).comp η inj)
  have := mulVec_injective_iff_isUnit.2 u (a₁ := fun ε => f i (ε.1⁻¹ * x)) (a₂ := fun ε => f i (ε.1⁻¹ * y))
    (funext fun δ => h2 (η δ) i (fun m => hi (mem_biUnion.2 ⟨δ, mem_univ _, m⟩)) x y)
  simpa using congrFun this 1

end ArtinSoluble.L.GaugeRigidity
