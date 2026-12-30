import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.PluckerVectors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.ShortestGauge
noncomputable section
namespace ArtinSoluble.L.SliceTheory.SliceMainTheorem
open Function Charts LagrangianBundles R.Setting
open G.Can (Ker)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Q : Finset D.Probe} {K : Type} [Field K] {F : Forms D.toR K} {P : Ker D.toR K} {L : D.Layer} {lam : ℤ_[p]ˣ}

theorem rigid_flip {Q H : Type} [Fintype Q] [DecidableEq Q] [Fintype H] [DecidableEq H] {c : H → H} (hc : Involutive c) {r} {a : Bool → K} {P : G.Pair (Q × H) K}
    (s : ∀ t, IsSkew (Prod.map id c) (P t)) (h : Rigid c r fun t => graphVec (a t) (P t)) : Rigid c r fun t => graphVec (a t) (P t).transpose := by
  have i : Involutive (Prod.map (id : Q → Q) c) := fun _ => Prod.ext rfl (hc _)
  let φ := move (Prod.map (id : Q → Q) c) (fun _ => (1 : K)) (-1)
  have ap (v) : φ v = Sum.elim (fun z => v (.inl (z.1, c z.2))) fun z => -v (.inr (z.1, c z.2)) := by ext (z | z) <;> simp [φ, flipPerm, flipCoef, Prod.map]
  have iv : Involutive φ := fun v => by ext (z | z) <;> simp [ap, hc _]
  have mm (V : Submodule K _) (v) : v ∈ V.map φ ↔ φ v ∈ V := Set.mem_image_iff_of_inverse iv iv
  have n (t) := left_ne_zero_of_smul (h.ne_zero t)
  have sp (t) : space (graphVec (a t) (P t).transpose) = (space (graphVec (a t) (P t))).map φ := Submodule.ext fun v => by
    simp only [mm, mem_space_graphVec (n t), funext_iff, Matrix.mulVec, dotProduct]
    refine (forall_congr' fun z => ?_).trans i.surjective.forall.symm
    conv_rhs => rw [← i.bijective.sum_comp]
    simp [s t _ _, ap, hc _]
  have fl := flag_eq_map iv.injective sp true
  refine ⟨fun t => ne_iff.2 ⟨sel ∅, by rw [graphVec_sel_eq_mul_pminor]; simpa using n t⟩, by rw [fl, ← (Submodule.equivMapOfInjective φ iv.injective _).finrank_eq, h.rank],
    fun w k => ?_, fun d e nz k => i.surjective.forall₂.2 (h.once (d ∘ Prod.map id c) e (fun _ => nz _) fun v m => ?_)⟩
  · obtain ⟨d, e, nz, q⟩ := h.unique w ⟨k.1, fun t J => by rw [k.2, graphVec_sel_eq_mul_pminor, graphVec_sel_eq_mul_pminor]; exact congrArg _ (Matrix.det_transpose _), k.3⟩
    refine ⟨d, -e, nz, fun t => ?_⟩
    rw [q, sp, ← Submodule.map_comp]; congr 1
    exact LinearMap.ext fun v => by simp [φ, move_move i]
  · simp only [fl, mm] at k
    convert k (Sum.elim (v ∘ .inl) (-v ∘ .inr)) (by convert m using 1; ext (z | z) <;> simp [ap]) using 1
    ext (z | z) <;> by_cases o : e = 1 <;> simp [ap, flipPerm, flipCoef, o, Prod.map]

variable (F P L Q lam) in
structure Ok (R : Prop) : Prop where
  shape : G.Can.Shape P L Q
  lay : ∀ t J, F.lay L Q t J = F.lay L Q t ∅ * pminor (L.on Q (P t L)) J
  blk : L.Abelian → ∀ t (η : L.Gal →* K), ∃ c, ∀ J, ∑ g, F.blk L Q t J g * η g ^ expOf lam L = c * pminor (L.block Q (P t L) η) J
  rigid : R → Rigid L.cGal L.r (lifts F P L Q)

def flipKernel (P : Ker D.toR K) : Ker D.toR K := fun t L => .of fun z w => -P t L (z.1, L.cGal z.2) (w.1, L.cGal w.2)

theorem Ok.flip {T} (h : Ok Q F P L lam T) : Ok Q F (flipKernel P) L (-lam) T := by
  have s := h.shape
  have e (t) : L.on Q (flipKernel P t L) = (L.on Q (P t L)).transpose := Matrix.ext fun z w => neg_eq_iff_eq_neg.2 (s.skew t w z)
  have pm {ι : Type} [DecidableEq ι] (A : Matrix ι ι K) (J) : pminor A.transpose J = pminor A J := Matrix.det_transpose _
  refine ⟨⟨fun t => e t ▸ fun z w => s.skew t w z, fun t q a r b _ _ _ => by simp [flipKernel, s.inv t q a r b], fun t B le q a r b g k => ?_,
    fun ι _ _ a b n => by rw [e, e, ← Matrix.det_transpose]; exact s.rank ι b a n⟩, fun t J => by rw [e, pm, h.lay], fun ab t η => ?_,
    fun r => by unfold lifts; simp only [e]; exact rigid_flip L.cGal_cGal s.skew (h.rigid r)⟩
  · simp only [flipKernel, Matrix.of_apply, ← Layer.res_cGal, s.push t B le q a r b, Finset.sum_neg_distrib, neg_inj]
    exact (Finset.sum_bijective _ (Involutive.bijective L.cGal_cGal) (by simp [(Involutive.injective B.cGal_cGal).eq_iff]) (by simp)).symm
  have pw (g : L.Gal) : g ^ expOf (-lam) L = g⁻¹ ^ expOf lam L := by
    obtain ⟨g, rfl⟩ := L.toGal_surjective g
    obtain ⟨k, a, b, c, -⟩ := (⟨lam, 1, 1⟩ : R.Relabel D.toR).exp_spec L
    rw [expOf, ← R.Relabel.toGal_pw_eq_pow_exp, R.Relabel.toGal_pw_eq_zpow_of_odd _ (m := -(expOf lam L : ℤ)) (a _) (Odd.neg (mod_cast b))
      (by simpa [expOf, neg_add_eq_sub] using dvd_sub_comm.1 c)]; simp
  have b : L.block Q (flipKernel P t L) η = (L.block Q (P t L) (invMonoidHom.comp η)).transpose := Matrix.ext fun q r =>
    Fintype.sum_equiv (.inv _) _ _ fun g => congrArg₂ _ ((congrFun₂ (e t) (q, 1) (r, g)).trans (by simpa using s.inv t r r.2 q q.2 g 1 g⁻¹)) (by simp)
  exact (h.blk ab t (invMonoidHom.comp η)).imp fun c k J => by simp only [← map_pow, pw]; rw [b, pm, ← k]; simp

theorem liftable {N : D.Layer → ℕ} {𝓒} (h : ∀ L Q, (L, Q) ∈ 𝓒 → L.Safe → L.Splits Q → Ok Q F P L lam (N L ≤ Q.card)) : F.Liftable N 𝓒 := by
  wlog n : ¬ (p : ℤ_[p]) ∣ lam + 1 generalizing P lam
  · refine this (fun L Q a b c => (h L Q a b c).flip) fun d => D.p_ne_two ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 ?_)
    exact Int.natCast_dvd_natCast.1 ((PadicInt.norm_int_lt_one_iff_dvd _).1 ((PadicInt.norm_lt_one_iff_dvd _).2
      ((d.add (not_not.1 n)).trans (Eq.dvd (by push_cast; ring)))))
  exact ⟨lam, lifts F P, n, fun L Q a b c => have k := h L Q a b c; ⟨solves_lifts k.1 k.2 k.3, k.4⟩⟩

theorem exists_branch (V : ValuationSubring K) {m : ℕ} (hm : lam.1 = m) (η : L.Gal →* K) : ∃ (b : Bool) (ν : L.Gal →* V) (k : ℕ), (∀ g, ν g ^ p ^ k = 1) ∧
    (∀ g, η g = algebraMap V K (ν g) * (L.branchGal b g : ℤ)) ∧ ∀ g, η g ^ expOf lam L = algebraMap V K (ν g ^ m) * (L.branchGal b g : ℤ) := by
  obtain ⟨k, a, o, d, -⟩ := (⟨lam, 1, 1⟩ : R.Relabel D.toR).exp_spec L
  have op := Nat.Prime.odd_of_ne_two Fact.out D.p_ne_two
  have sq (g) : (η g ^ p ^ k) ^ 2 = 1 := by rw [← pow_mul', ← map_pow, a, map_one]
  have od (g) {n : ℕ} (o : Odd n) : (η g ^ p ^ k) ^ n = η g ^ p ^ k := by obtain ⟨n, rfl⟩ := o; rw [pow_succ, pow_mul, sq]; simp
  have ker (g) (h : L.ωGal g = 1) : η g ^ p ^ k = 1 := by
    obtain ⟨g, rfl⟩ := L.toGal_surjective g
    obtain ⟨n, e⟩ := Layer.isPGroup_ker (le_top : L ≤ ⊤) ⟨L.toGal g, ((⊤ : D.Layer).toGal_eq_one (g := g)).2 (D.mem_Kω.2 ⟨g.2, h⟩)⟩
    rw [← od _ (op.pow (n := n)), pow_right_comm, ← map_pow, show L.toGal g ^ p ^ n = 1 from congrArg Subtype.val e]; simp
  obtain ⟨b, hb⟩ : ∃ b, ∀ g, η g ^ p ^ k = (L.branchGal b g : ℤ) := by
    by_cases! h : ∀ g, η g ^ p ^ k = 1
    · exact ⟨false, by simpa [Layer.branchGal]⟩
    obtain ⟨s, h⟩ := h
    refine ⟨true, fun g => ?_⟩
    rcases Int.units_eq_one_or (L.ωGal g) with e | e
    · simp [Layer.branchGal, e, ker]
    · simpa [Layer.branchGal, e, mul_pow, (sq_eq_one_iff.1 (sq s)).resolve_left h, neg_eq_iff_eq_neg] using
        ker (g * s) (by simp [e, (Int.units_eq_one_or _).resolve_left (mt (ker s) h)])
  have pw (g) : (η g * η g ^ p ^ k) ^ p ^ k = 1 := by rw [mul_pow, od g op.pow, ← pow_two, sq]
  refine ⟨b, (η * η ^ p ^ k).codRestrict V fun g => (V.valuation_le_one_iff _).1 ((pow_le_one_iff (NeZero.ne (p ^ k))).1
    (by rw [← map_pow]; exact ((congrArg _ (pw g)).trans (map_one _)).le)), k, fun g => Subtype.ext (pw g), fun g => ?_, fun g => ?_⟩ <;> rw [← hb]
  · change _ = η g * η g ^ p ^ k * _; rw [mul_assoc, ← pow_two, sq, mul_one]
  · change _ = (η g * η g ^ p ^ k) ^ m * _
    rw [← pow_eq_pow_of_modEq (a := expOf lam L) (Nat.modEq_iff_dvd.2 ((PadicInt.pow_p_dvd_int_iff k _).1 (by simpa [hm, expOf] using d))) (pw g),
      mul_pow, expOf, od g o, mul_assoc, ← pow_two, sq, mul_one]

variable (L) in
theorem r_eq : L.r = G.rk D.toR D.K * Fintype.card L.Gal := by
  rw [Layer.r, G.rk, ← Subgroup.relIndex_mul_relIndex _ D.K.toSubgroup _ L.le_K D.K_le_E, ← mul_assoc, mul_right_comm, ← Nat.card_eq_fintype_card]; rfl
end ArtinSoluble.L.SliceTheory.SliceMainTheorem
