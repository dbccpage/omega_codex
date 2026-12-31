import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.IntegralPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.SmoothPoints
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Filter Topology IsLocalRing

namespace LocalLiftingRing.B
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

lemma le_of_pow {t c a : ℝ} (ha : a < 1) (a0 : 0 ≤ a) (h : ∀ N : ℕ, t ≤ c + a ^ N) : t ≤ c := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one a0 ha).const_add c
  exact ge_of_tendsto' (add_zero c ▸ this) h

theorem _root_.LocalLiftingRing.funFam (a : Alg) : T.FunFam := by
  intro l n _ H ρb X 𝒜 ρ hH cl F ent f hf
  obtain hX | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty X
  · convert 𝒜.zero_mem
  obtain ⟨E₀, f₀, h⟩ := hf
  obtain ⟨E₁, f₁, -, o⟩ := a.over_lift hH (F.mem x₀)
  have fd := fd_sup' f₀ f₁
  obtain ⟨R, u, hu⟩ := a.univEx l n _ H ρb fd hH (o.mono le_sup_right)
  obtain ⟨m, r, hr⟩ := h _ le_sup_left fd R u hu
  choose pt hpt using fun x => a.pt_ex fd hH hu (F.mem x)
  have i1 := fun x => (a.ptInt l _ R (pt x) fd).1
  choose c c1 hc using fun x => (a.ptInt l _ R (pt x) fd).2.1
  have gn := (a.extendedUniversalProperty₂ l n _ H ρb R u fd hH.1 hu).1
  have en : ∀ x, ∀ g ∈ H, ∀ i j, pt x ((u g).val i j) = (gen (ρ x) g).val i j := fun x g hg i j =>
    congrArg (fun M => M.val i j) (hpt x g hg)
  obtain ⟨b, b1, hb⟩ := F.near
  have c0 : ∀ x N, c x ^ N ≤ max (c x) 0 ^ N := fun x N => by
    by_cases h : 0 ≤ c x
    · rw [max_eq_left h]
    · have := (norm_nonneg _).trans (hc x 1 0 (zero_mem _))
      exact absurd (by simpa using this) h
  have adj : ∀ s ∈ Algebra.adjoin (OE (E₀ ⊔ E₁)) {e : R.R | ∃ g ∈ H, ∃ i j, e = (u g).val i j},
      (fun x => ((pt x s : Ql l) : ℂ_[l])) ∈ 𝒜 ∧ ∀ x, ‖pt x s - pt x₀ s‖ ≤ max b 0 := fun s hs => by
    induction hs using Algebra.adjoin_induction with
    | mem e he =>
      obtain ⟨g, hg, i, j, rfl⟩ := he
      simp only [en _ g hg]
      exact ⟨ent g hg i j, fun x => (hb x x₀ g hg i j).trans (le_max_left _ _)⟩
    | algebraMap o =>
      simp only [AlgHom.commutes]
      exact ⟨𝒜.algebraMap_mem (o : Ql l), by simp⟩
    | add s t _ _ hs ht =>
      simp only [map_add, cC]
      exact ⟨𝒜.add_mem hs.1 ht.1, fun x => by
        rw [add_sub_add_comm]; exact add_le (hs.2 x) (ht.2 x)⟩
    | mul s t _ _ hs ht =>
      simp only [map_mul, cC]
      refine ⟨𝒜.mul_mem hs.1 ht.1, fun x => ?_⟩
      rw [show pt x s * pt x t - pt x₀ s * pt x₀ t =
        pt x s * (pt x t - pt x₀ t) + (pt x s - pt x₀ s) * pt x₀ t by ring]
      refine add_le ?_ ?_ <;> rw [norm_mul]
      · exact (mul_le_of_le_one_left (norm_nonneg _) (i1 _ _)).trans (ht.2 x)
      · exact (mul_le_of_le_one_right (norm_nonneg _) (i1 _ _)).trans (hs.2 x)
  let d := max (max b 0) (c x₀)
  have d0 : 0 ≤ d := (le_max_right _ _).trans (le_max_left _ _)
  have d1 : d < 1 := max_lt (max_lt b1 one_pos) (c1 _)
  have m1 : ∀ x, ∀ s ∈ maximalIdeal R.R, ‖pt x s‖ ≤ d := fun x s hs => by
    refine le_of_pow (a := max (c x) 0) (max_lt (c1 x) one_pos) (le_max_right _ _) fun N => ?_
    obtain ⟨t, t1, t2⟩ := gn s (N + 1)
    have e1 : ‖pt x₀ s‖ ≤ d := by
      simpa using (hc x₀ 1 s (by simpa using hs)).trans (by simp [d] : c x₀ ^ 1 ≤ d)
    have e2 : ‖pt x₀ (s - t)‖ ≤ d := by
      simpa using (hc x₀ 1 (s - t) (Ideal.pow_le_pow_right (by omega) t2)).trans
        (by simp [d] : c x₀ ^ 1 ≤ d)
    have e3 := add_le (((adj t t1).2 x).trans (le_max_left _ (c x₀))) (sub_le e1 e2)
    have e4 := (hc x N _ (Ideal.pow_le_pow_right (by omega) t2)).trans (c0 x N)
    refine le_of_eq_of_le (congrArg norm ?_) ((norm_add_le _ _).trans (add_le_add e3 e4))
    simp only [map_sub]; ring
  have mN : ∀ x (N : ℕ), ∀ s ∈ maximalIdeal R.R ^ N, ‖pt x s‖ ≤ d ^ N := fun x N => by
    induction N with
    | zero => simpa using i1 x
    | succ N ih =>
      intro s hs
      rw [pow_succ] at hs
      refine Submodule.mul_induction_on hs (fun y hy z hz => ?_) fun y z hy hz => ?_
      · rw [map_mul, norm_mul, pow_succ]
        exact mul_le_mul (ih y hy) (m1 x z hz) (norm_nonneg _) (by positivity)
      · rw [map_add]; exact add_le hy hz
  have key : (fun x => ((pt x r : Ql l) : ℂ_[l])) ∈ 𝒜 := cl _ fun ε he => by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one he d1
    obtain ⟨t, t1, t2⟩ := gn r N
    refine ⟨_, (adj t t1).1, fun x => ?_⟩
    rw [cC, cC, ← map_sub, nC, ← map_sub]
    exact (mN x N _ t2).trans hN.le
  convert 𝒜.smul_mem key ((l : Ql l) ^ m)⁻¹ using 1
  funext x
  rw [Pi.smul_apply, ← hr (pt x) _ (hpt x), Algebra.smul_def, cC, cC, ← map_mul,
    inv_mul_cancel_left₀ (l_pow_ne m)]

lemma eventually_ne_zero_at_prime_pow_of_an {f : Ol l → Ql l} (hf : IsUniformLimitOfPolynomials fun y => ((f y : Ql l) : ℂ_[l])) {y : Ol l} (h : f y ≠ 0) :
    ∀ᶠ k : ℕ in atTop, f ((l : Ol l) ^ k) ≠ 0 :=
  (eventually_apply_pow_ne_zero_of_uniformLimit hf fun e => h (by simpa [cC] using congrFun e y)).mono fun k hk e => hk (by simp [e])

theorem _root_.LocalLiftingRing.curve (h : T.FunFam) : T.Curve := by
  intro l n _ H ρb ρ hH F ent
  have key : ∀ f y, Reg H ρb f → f (ρ y) ≠ 0 → ∀ᶠ k : ℕ in atTop, f (ρ ((l : Ol l) ^ k)) ≠ 0 :=
    fun f y hf => eventually_ne_zero_at_prime_pow_of_an (f := fun y => f (ρ y))
      (h l n H ρb _ (AnalyticFunctionAlgebra l) ρ hH (fun _ => IsUniformLimitOfPolynomials₂.lim) F ent f hf)
  refine ⟨key, fun f g hf hg e => ?_⟩
  by_contra! c
  obtain ⟨⟨_, ⟨y, rfl⟩, h1⟩, _, ⟨z, rfl⟩, h2⟩ := c
  obtain ⟨k, a, b⟩ := ((key f y hf h1).and (key g z hg h2)).exists
  exact mul_ne_zero a b (e _ ⟨_, rfl⟩)

end LocalLiftingRing.B
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing Polynomial Matrix.GeneralLinearGroup

namespace LocalLiftingRing.A
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {H : Subgroup G}

theorem diag_dec {K : Type} [Field K] {i j : Fin n} (h : i ≠ j) {c : K} (hc : c ≠ 0) :
    Matrix.SpecialLinearGroup.diag2n h c hc = .transvection h c * .transvection h.symm (-c⁻¹) *
      .transvection h c * .transvection h (-1) * .transvection h.symm 1 * .transvection h (-1) := by
  ext a b
  simp [Matrix.SpecialLinearGroup.diag2n_coe, Matrix.SpecialLinearGroup.transvection_coe, mul_add,
    add_mul, h, h.symm, hc]
  simp only [Matrix.diagonal_apply, Matrix.single_apply, Matrix.one_apply]
  grind

theorem path {K : Type} [Field K] [IsAlgClosed K] (g : GL (Fin n) K) : ∃ U : GL (Fin n) K[X],
    map (evalRingHom 0) U = 1 ∧ ∀ M, map (evalRingHom 1) U * M * (map (evalRingHom 1) U)⁻¹ =
      g * M * g⁻¹ := by
  rcases subsingleton_or_nontrivial (Fin n) with hn | hn
  · refine ⟨1, map_one _, fun M => ?_⟩
    have : g * M = M * g := by
      ext i j
      simp only [Units.val_mul, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by
        rw [Subsingleton.elim i k, Subsingleton.elim j k, mul_comm]
    simp [this]
  have key : ∀ s : Matrix.SpecialLinearGroup (Fin n) K, ∃ U : Matrix.SpecialLinearGroup (Fin n) K[X],
      U.map (evalRingHom 0) = 1 ∧ U.map (evalRingHom 1) = s := fun s => by
    have mul : ∀ A B : Matrix.SpecialLinearGroup (Fin n) K, (∃ U : Matrix.SpecialLinearGroup (Fin n) K[X],
        U.map (evalRingHom 0) = 1 ∧ U.map (evalRingHom 1) = A) → (∃ U : Matrix.SpecialLinearGroup (Fin n) K[X],
        U.map (evalRingHom 0) = 1 ∧ U.map (evalRingHom 1) = B) → ∃ U : Matrix.SpecialLinearGroup (Fin n) K[X],
        U.map (evalRingHom 0) = 1 ∧ U.map (evalRingHom 1) = A * B :=
      fun A B ⟨U, a, b⟩ ⟨V, c, d⟩ => ⟨U * V, by rw [map_mul, a, c, mul_one], by rw [map_mul, b, d]⟩
    have tr : ∀ (i j : Fin n) (h : i ≠ j) (c : K), ∃ U : Matrix.SpecialLinearGroup (Fin n) K[X],
        U.map (evalRingHom 0) = 1 ∧ U.map (evalRingHom 1) = .transvection h c := fun i j h c =>
      ⟨.transvection h (C c * X), by
        ext a b
        simp [Matrix.SpecialLinearGroup.transvection_coe, Matrix.single_apply, Matrix.one_apply,
          apply_ite (eval (0 : K))], by
        ext a b
        simp [Matrix.SpecialLinearGroup.transvection_coe, Matrix.single_apply, Matrix.one_apply,
          apply_ite (eval (1 : K))]⟩
    refine Matrix.SpecialLinearGroup.diagonal_transvection_induction' _ s (fun i j h c hc => ?_) tr mul
    rw [diag_dec]
    exact mul _ _ (mul _ _ (mul _ _ (mul _ _ (mul _ _ (tr ..) (tr ..)) (tr ..)) (tr ..)) (tr ..)) (tr ..)
  have hd := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (g.val.det)⁻¹ (Fin.pos_iff_nonempty.2 inferInstance : 0 < n)
  obtain ⟨U, h0, h1⟩ := key ⟨c • g.val, by simp [hc, hd]⟩
  refine ⟨U.toGL, Units.ext (congrArg Subtype.val h0), fun M => ?_⟩
  have e : (map (evalRingHom 1) U.toGL).val = c • g.val := congrArg Subtype.val h1
  rw [mul_inv_eq_iff_eq_mul]
  refine Units.ext ?_
  simp [e, Matrix.mul_assoc]

def Bd (c : ℝ) (M : Matrix (Fin n) (Fin n) (Ql l)) : Prop := ∀ i j, ‖M i j‖ ≤ c
theorem Bd.mul {a b : ℝ} {M N : Matrix (Fin n) (Fin n) (Ql l)} (h : Bd a M) (h' : Bd b N)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : Bd (a * b) (M * N) := fun i j => by
  rw [Matrix.mul_apply]
  exact B.norm_sum_le _ _ (mul_nonneg ha hb) fun k _ => by
    rw [norm_mul]; exact mul_le_mul (h i k) (h' k j) (norm_nonneg _) ha
theorem Bd.mono {a b : ℝ} {M : Matrix (Fin n) (Fin n) (Ql l)} (h : Bd a M) (e : a ≤ b) : Bd b M :=
  fun i j => (h i j).trans e
theorem Bd.add {a : ℝ} {M N : Matrix (Fin n) (Fin n) (Ql l)} (h : Bd a M) (h' : Bd a N) :
    Bd a (M + N) := fun i j => B.add_le (h i j) (h' i j)
theorem Bd.sub {a : ℝ} {M N : Matrix (Fin n) (Fin n) (Ql l)} (h : Bd a M) (h' : Bd a N) :
    Bd a (M - N) := fun i j => B.sub_le (h i j) (h' i j)
theorem bd_one : Bd 1 (1 : Matrix (Fin n) (Fin n) (Ql l)) := fun i j => by
  rw [Matrix.one_apply]; split_ifs <;> simp
theorem bd_poly (M : Matrix (Fin n) (Fin n) (Ql l)[X]) :
    ∃ C, 1 ≤ C ∧ ∀ y : Ol l, Bd C ((evalRingHom (y : Ql l)).mapMatrix M) := by
  choose C _ hC using fun p : Fin n × Fin n => B.IsUniformLimitOfPolynomials₂.bdd (B.IsUniformLimitOfPolynomials₂.poly (M p.1 p.2))
  obtain ⟨D, hD⟩ := (Set.finite_range C).bddAbove
  exact ⟨max 1 D, le_max_left _ _, fun y i j => ((B.nC _).symm.trans_le (hC (i, j) y)).trans
    ((hD ⟨_, rfl⟩).trans (le_max_right _ _))⟩
theorem conj_sub (A u : GL (Fin n) (Ql l)) :
    (A * u * A⁻¹).val - 1 = A.val * (u.val - 1) * (A⁻¹).val := by
  simp [mul_sub, sub_mul]

theorem _root_.LocalLiftingRing.latticesConnectOverExtension_of_laws₂ (a : Alg) (gl : T.GoodLoc) {D : PH} (L : Laws D) (si : T.SimIff D) :
    T.LatticesConnectOverExtension D := by
  intro n l _ k P ρ ρ' t r r' ⟨g, hg⟩ cr
  obtain ⟨h, hh⟩ := L.ex n l k P ρ t r cr
  obtain ⟨U, h0, h1⟩ := path g
  obtain ⟨C₁, c₁, b₁⟩ := bd_poly U.val
  obtain ⟨C₂, c₂, b₂⟩ := bd_poly (U⁻¹).val
  let w : Ol l → Rep n (Ql l) := fun y => cj (map (evalRingHom (y : Ql l)) U) (gen ρ)
  have bw : ∀ ε > 0, ∀ y x, Bd (ε / (C₁ * C₂)) ((gen ρ x).val - 1) → Bd ε ((w y x).val - 1) :=
    fun ε hε y x b => by
      have := ((b₁ y).mul b (by positivity) (by positivity)).mul (b₂ y) (by positivity) (by positivity)
      rw [show C₁ * (ε / (C₁ * C₂)) * C₂ = ε by field_simp] at this
      exact (congrArg (Bd ε) (conj_sub _ _)).mpr this
  obtain ⟨V, hV, hV'⟩ := IsRep.near r (ε := (1 / 2) / (C₁ * C₂)) (by positivity)
  obtain ⟨N, fN, hN⟩ := nhds_Gal hV
  have le : loc (k ⊔ N) P ≤ loc k P := loc_mono le_sup_left
  have fd : FiniteDimensional ℚ ↥(k ⊔ N) := have := t.1; inferInstance
  have t' : At l (k ⊔ N) P := ⟨fd, t.2⟩
  have hH := gl l _ P Fact.out fd t.2.1
  have b : ∀ y, ∀ x ∈ loc (k ⊔ N) P, Bd (1 / 2) ((w y x).val - 1) := fun y x hx =>
    bw _ (by norm_num) y x fun i j => (hV' x (hN (Gal_anti le_sup_right hx.2)) (le hx) i j).le
  have hw : ∀ y, IsHom (loc (k ⊔ N) P) (w y) := fun y x hx z hz => by
    simp only [w, cj, r.1.gen x (le hx) z (le hz)]; group
  choose σ hσ using fun y => corestrict (f := algebraMap (Ol l) (Ql l)) Subtype.val_injective (hw y)
    fun x hx i j => ⟨⟨(w y x).val i j, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
      simpa only [sub_add_cancel] using (((b y x hx).mono (by norm_num)).add bd_one) i j)⟩, rfl⟩
  change ∀ y, ∀ x ∈ _, gen (σ y) x = _ at hσ
  have rσ : ∀ y, IsRep (loc (k ⊔ N) P) (σ y) := fun y =>
    ⟨IsHom.of_push Subtype.val_injective (hw y) (hσ y),
      ((continuousOn_const.mul (r.2.mono le)).mul continuousOn_const).congr
        fun x hx => congrArg Units.val (hσ y x hx)⟩
  have S : ∀ τ, IsRep (loc (k ⊔ N) P) τ → Iso (loc (k ⊔ N) P) (gen ρ) (gen τ) →
      D.S (k ⊔ N) (k ⊔ N) P h τ := fun τ a b =>
    have := L.res n l k _ P ρ τ t t' le r a b
    ⟨this.2 h hh, this.1 cr⟩
  have F : Fam (loc (k ⊔ N) P) (fun _ => 1) σ := by
    refine ⟨fun y => ⟨rσ y, fun x hx => ?_⟩, ⟨1 / 2, by norm_num, fun y y' x hx => ?_⟩,
      fun ε hε => ?_⟩
    · ext i j
      have := (b y x hx i j).trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
      rw [← hσ y x hx] at this
      rw [← map_one (map (n := Fin n) (residue (Ol l))), ← sub_eq_zero]
      refine (map_sub (residue (Ol l)) _ _).symm.trans (res_zero ?_)
      simpa [gen, Matrix.one_apply, apply_ite (Subtype.val : Ol l → Ql l)] using this
    · simpa only [hσ _ x hx, sub_sub_sub_cancel_right, Bd] using (b y x hx).sub (b y' x hx)
    · obtain ⟨W, hW, hW'⟩ := IsRep.near r (ε := ε / (C₁ * C₂)) (by positivity)
      exact ⟨W, hW, fun x hx hx' y => hσ y x hx' ▸ bw ε hε y x fun i j => (hW' x hx (le hx') i j).le⟩
  have I := (curve (funFam a) l n _ _ σ hH F fun x hx i j => by
    convert B.IsUniformLimitOfPolynomials₂.poly ((U * map C (gen ρ x) * U⁻¹).val i j) using 3 with y
    rw [hσ y x hx]
    change _ = (map (evalRingHom (y : Ql l)) (U * map C (gen ρ x) * U⁻¹)).val i j
    rw [map_mul, map_mul, map_inv, map_map']
    have : (evalRingHom (y : Ql l)).comp C = RingHom.id _ := RingHom.ext fun _ => eval_C
    rw [this]; rfl).2
  refine ⟨k ⊔ N, le_sup_left, fd, (si n l _ P _ _).2 ⟨fd, t.2.1, 1, fun z => (z t.2.2).elim,
    fun _ => ⟨h, k ⊔ N, le_rfl, fd, ?_⟩⟩⟩
  rw [conjRep_one₂]
  refine Conn.congr a hH (.of (ρ₁ := σ 0) (ρ₂ := σ 1) (Z := Set.range σ)
    (by rintro _ ⟨y, rfl⟩; exact F.mem y) (by rintro _ ⟨y, rfl⟩; exact S _ (rσ y) ⟨_, hσ y⟩) I
    ⟨0, rfl⟩ ⟨1, rfl⟩) (fun x hx => ?_) (fun x hx => ?_) (S _ (r.mono le) ⟨1, by simp⟩)
    (S _ (r'.mono le) ⟨g, fun x hx => hg x (le hx)⟩) <;>
    refine map_inj (f := algebraMap (Ol l) (Ql l)) Subtype.val_injective (Eq.trans ?_ (hσ _ x hx).symm)
  · simp [w, cj, h0, gen]
  · exact (hg x (le hx)).trans (h1 _).symm

end LocalLiftingRing.A
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing Polynomial Matrix.GeneralLinearGroup

namespace LocalLiftingRing.A
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {H : Subgroup G}

def clo {X : Type} (𝒜 : Subalgebra (Ql l) (X → ℂ_[l])) (h : ∀ a ∈ 𝒜, ∃ C, 0 < C ∧ ∀ x, ‖a x‖ ≤ C) :
    Subalgebra (Ql l) (X → ℂ_[l]) where
  carrier := {f | ∀ ε > 0, ∃ a ∈ 𝒜, ∀ x, ‖f x - a x‖ ≤ ε}
  add_mem' := fun {f g} hf hg ε he => by
    obtain ⟨p, p1, hp⟩ := hf ε he
    obtain ⟨q, q1, hq⟩ := hg ε he
    refine ⟨p + q, add_mem p1 q1, fun y => ?_⟩
    refine le_of_eq_of_le (congrArg norm ?_) (B.add_le (hp y) (hq y))
    simp only [Pi.add_apply]; ring
  mul_mem' := fun {f g} hf hg ε he => by
    obtain ⟨a, a1, ha⟩ := hf 1 one_pos
    obtain ⟨C, C0, hC⟩ := h a a1
    have hC' : ∀ y, ‖f y‖ ≤ max 1 C := fun y => by
      simpa only [sub_add_cancel] using
        B.add_le ((ha y).trans (le_max_left 1 C)) ((hC y).trans (le_max_right 1 C))
    obtain ⟨q, q1, hq⟩ := hg (ε / max 1 C) (by positivity)
    obtain ⟨D, D0, hD⟩ := h q q1
    obtain ⟨p, p1, hp⟩ := hf (ε / D) (by positivity)
    refine ⟨p * q, mul_mem p1 q1, fun y => ?_⟩
    have h1 := mul_le_mul (hC' y) (hq y) (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul (hp y) (hD y) (norm_nonneg _) (by positivity)
    rw [← norm_mul] at h1 h2
    rw [mul_div_cancel₀ _ (by positivity)] at h1
    rw [div_mul_cancel₀ _ D0.ne'] at h2
    refine le_of_eq_of_le (congrArg norm ?_) (B.add_le h1 h2)
    simp only [Pi.mul_apply]; ring
  algebraMap_mem' c := fun ε he => ⟨_, 𝒜.algebraMap_mem c, fun x => by simpa using he.le⟩
theorem closed_clo {X : Type} (𝒜 : Subalgebra (Ql l) (X → ℂ_[l])) (h) : Closed (clo 𝒜 h) :=
  fun f hf ε he => by
    obtain ⟨a, ha, h1⟩ := hf ε he
    obtain ⟨b, hb, h2⟩ := ha ε he
    exact ⟨b, hb, fun x => by simpa using B.add_le (h1 x) (h2 x)⟩

def rat (d : (Ql l)[X]) : Subalgebra (Ql l) ({t : Ol l // ‖d.eval (t : Ql l)‖ = 1} → ℂ_[l]) where
  carrier := {f | ∃ (p : (Ql l)[X]) (k : ℕ), ∀ t, f t * algebraMap _ _ (d.eval (t.1 : Ql l)) ^ k =
    algebraMap _ _ (p.eval (t.1 : Ql l))}
  add_mem' := fun ⟨p, i, hp⟩ ⟨q, j, hq⟩ => ⟨p * d ^ j + q * d ^ i, i + j, fun t => by
    simp only [eval_add, eval_mul, eval_pow, map_add, map_mul, map_pow, ← hp t, ← hq t, Pi.add_apply]
    ring⟩
  mul_mem' := fun ⟨p, i, hp⟩ ⟨q, j, hq⟩ => ⟨p * q, i + j, fun t => by
    simp only [eval_mul, map_mul, ← hp t, ← hq t, Pi.mul_apply]
    ring⟩
  algebraMap_mem' c := ⟨C c, 0, fun t => by simp⟩
theorem rat_norm {d : (Ql l)[X]} {f} (h : f ∈ rat d) :
    ∃ p : (Ql l)[X], ∀ t, ‖f t‖ = ‖p.eval (t.1 : Ql l)‖ :=
  let ⟨p, k, hp⟩ := h
  ⟨p, fun t => by simpa [B.nC, t.2] using congrArg norm (hp t)⟩
theorem rat_bdd (d : (Ql l)[X]) : ∀ a ∈ rat d, ∃ C, 0 < C ∧ ∀ x, ‖a x‖ ≤ C := fun _ h =>
  let ⟨p, hp⟩ := rat_norm h
  let ⟨C, C0, hC⟩ := B.IsUniformLimitOfPolynomials₂.bdd (B.IsUniformLimitOfPolynomials₂.poly p)
  ⟨C, C0, fun t => (hp t).trans_le ((B.nC _).symm.trans_le (hC t.1))⟩

theorem generic (p : (Ql l)[X]) : ∃ S : Set (kl l), S.Finite ∧ ∀ t : Ol l, residue _ t ∉ S →
    ∀ s : Ol l, ‖p.eval (s : Ql l)‖ ≤ ‖p.eval (t : Ql l)‖ := by
  induction IsAlgClosed.splits p using Submonoid.closure_induction with
  | one => exact ⟨∅, Set.finite_empty, by simp⟩
  | mul p q _ _ hp hq =>
    obtain ⟨S, a, b⟩ := hp
    obtain ⟨T, c, d⟩ := hq
    refine ⟨S ∪ T, a.union c, fun t ht s => ?_⟩
    simp only [eval_mul, norm_mul]
    exact mul_le_mul (b t (fun h => ht (.inl h)) s) (d t (fun h => ht (.inr h)) s) (norm_nonneg _)
      (norm_nonneg _)
  | mem p hp =>
    rcases hp with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨∅, Set.finite_empty, by simp⟩
    simp only [eval_add, eval_X, eval_C]
    by_cases ha : ‖a‖ ≤ 1
    · refine ⟨{-residue (Ol l) ⟨a, mem_padicClosureIntegers_iff_norm_le_one₂.2 ha⟩}, Set.finite_singleton _, fun t ht s => ?_⟩
      rw [Set.mem_singleton_iff, eq_neg_iff_add_eq_zero, ← map_add, res_iff, not_lt] at ht
      exact (B.add_le (B.nle s) ha).trans ht
    · refine ⟨∅, Set.finite_empty, fun t _ s => ?_⟩
      rw [add_comm, add_comm _ a, B.norm_one_add ((B.nle s).trans_lt (not_le.1 ha)),
        B.norm_one_add ((B.nle t).trans_lt (not_le.1 ha))]
theorem generic' {d : (Ql l)[X]} {f} (h : f ∈ clo (rat d) (rat_bdd d)) {s} (hs : f s ≠ 0) :
    ∃ S : Set (kl l), S.Finite ∧ ∀ t, residue _ t.1 ∉ S → f t ≠ 0 := by
  have h0 := norm_pos_iff.2 hs
  obtain ⟨a, ha, h1⟩ := h (‖f s‖ / 2) (by positivity)
  obtain ⟨p, hp⟩ := rat_norm ha
  obtain ⟨S, a1, a2⟩ := generic p
  refine ⟨S, a1, fun t ht e => ?_⟩
  have h2 := a2 t.1 ht s.1
  have h3 := h1 t
  rw [e, zero_sub, norm_neg] at h3
  rw [← hp, ← hp] at h2
  have h4 := B.add_le (h1 s) (h2.trans h3)
  rw [sub_add_cancel] at h4
  linarith

theorem unif_lt (hH : IsClosed (H : Set G)) {M : G → Matrix (Fin n) (Fin n) (Ql l)}
    (hc : ContinuousOn M H) (h : ∀ g ∈ H, ∀ i j, ‖M g i j‖ < 1) :
    ∃ c < (1 : ℝ), 0 ≤ c ∧ ∀ g ∈ H, Bd c (M g) := by
  let M' : G → Fin n → Fin n → Ql l := M
  obtain ⟨g, hg, h1⟩ := hH.isCompact.exists_isMaxOn ⟨1, H.one_mem⟩ (ContinuousOn.norm (f := M') hc)
  exact ⟨‖M' g‖, (pi_norm_lt_iff one_pos).2 fun i => (pi_norm_lt_iff one_pos).2 (h g hg i),
    norm_nonneg _, fun x hx i j => ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (M' x) i)).trans (h1 hx)⟩
theorem bd_int (M : Matrix (Fin n) (Fin n) (Ol l)) : Bd 1 ((algebraMap _ (Ql l)).mapMatrix M) :=
  fun i j => B.nle (M i j)
theorem comm_lt (hH : IsClosed (H : Set G)) {ρb : Rep n (kl l)} {σ : Rep n (Ol l)}
    (hσ : σ ∈ Lifts H ρb) {Y : GL (Fin n) (Ol l)}
    (hY : ∀ g ∈ H, map (residue _) Y * ρb g = ρb g * map (residue _) Y) :
    ∃ c < (1 : ℝ), 0 ≤ c ∧ ∀ g ∈ H, Bd c ((algebraMap _ (Ql l)).mapMatrix Y.val * (gen σ g).val -
      (gen σ g).val * (algebraMap _ (Ql l)).mapMatrix Y.val) :=
  unif_lt hH ((continuousOn_const.mul hσ.1.2).sub (hσ.1.2.mul continuousOn_const)) fun g hg i j => by
    have h1 : map (residue _) (Y * σ g) = map (residue _) (σ g * Y) := by
      rw [map_mul, map_mul]
      exact (hσ.2 g hg ▸ hY g hg :)
    have h2 : residue _ ((Y * σ g).val i j - (σ g * Y).val i j) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg (fun u : GL (Fin n) (kl l) => u.val i j) h1
    convert res_iff.1 h2 using 2
    simp [gen, Matrix.mul_apply]

end LocalLiftingRing.A
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing Polynomial Matrix.GeneralLinearGroup

namespace LocalLiftingRing.A
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {H : Subgroup G} {ρb : Rep n (kl l)}

theorem isUnit_iff_norm_eq_one₃ {x : Ol l} : IsUnit x ↔ ‖(x : Ql l)‖ = 1 := by
  rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, res_iff, not_lt]
  exact ⟨le_antisymm (B.nle x), Eq.ge⟩

def Cen (H : Subgroup G) (ρb : Rep n (kl l)) (Y : GL (Fin n) (Ol l)) : Prop :=
  ∀ g ∈ H, map (residue _) Y * ρb g = ρb g * map (residue _) Y
theorem Cen.lift {Y : GL (Fin n) (Ol l)} (h : Cen H ρb Y) {σ : Rep n (Ol l)} (hσ : σ ∈ Lifts H ρb) :
    cj Y σ ∈ Lifts H ρb := ⟨isRep_conjRep₂ hσ.1 Y, fun g hg => by
  have := hσ.2 g hg
  simp only [red, cj, map_mul, map_inv] at this ⊢
  rw [this, h g hg, mul_inv_cancel_right]⟩

theorem line (ff : T.FunFam) (hH : Good l H) {Y Y' : GL (Fin n) (Ol l)} (hY : Cen H ρb Y)
    (hY' : Cen H ρb Y') {σ σ' : Rep n (Ol l)} (hσ : σ ∈ Lifts H ρb) (hσ' : σ' ∈ Lifts H ρb) {f f'}
    (hf : Reg H ρb f) (hf' : Reg H ρb f') (h : f (cj Y σ) ≠ 0) (h' : f' (cj Y' σ') ≠ 0) :
    ∃ V, Cen H ρb V ∧ f (cj V σ) * f' (cj V σ') ≠ 0 := by
  let ι := (algebraMap (Ol l) (Ql l)).mapMatrix (m := Fin n)
  let c := (C : Ql l →+* (Ql l)[X]).mapMatrix (m := Fin n)
  let P := c (ι Y.val) + (X : (Ql l)[X]) • c (ι (Y'.val - Y.val))
  let m := fun t : Ol l => Y.val + t • (Y'.val - Y.val)
  have hP : ∀ t : Ol l, (evalRingHom (t : Ql l)).mapMatrix P = ι (m t) := fun t => by
    ext i j; simp [P, c, ι, m]
  have hc : ∀ (t : Ql l) A, (evalRingHom t).mapMatrix (c A) = A := fun t A => by ext i j; simp [c]
  have hd : ∀ t : Ol l, P.det.eval (t : Ql l) = ((m t).det : Ol l) := fun t =>
    ((evalRingHom (t : Ql l)).map_det P).trans
      ((congrArg _ (hP t)).trans ((algebraMap (Ol l) (Ql l)).map_det _).symm)
  have hX : ∀ t : Ol l, ‖P.det.eval (t : Ql l)‖ = 1 ↔ IsUnit (m t) := fun t => by
    rw [hd, ← isUnit_iff_norm_eq_one₃, Matrix.isUnit_iff_isUnit_det]
  choose V hV using fun t : {t : Ol l // ‖P.det.eval (t : Ql l)‖ = 1} => (hX t.1).1 t.2
  have cen : ∀ t, Cen H ρb (V t) := fun t g hg => Units.ext (by
    have a := congrArg Units.val (hY g hg)
    have b := congrArg Units.val (hY' g hg)
    have e : (map (residue _) (V t)).val = (map (residue _) Y).val +
        residue _ t.1 • ((map (residue _) Y').val - (map (residue _) Y).val) := by
      ext i j; simp [hV, m]
    simp only [Units.val_mul] at a b ⊢
    simp only [e, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, a, b])
  have gv : ∀ t τ g, (gen (cj (V t) τ) g).val = ι (m t.1) * (gen τ g).val * ι (V t)⁻¹.val :=
    fun t τ g => by rw [← hV]; simp only [gen, cj, map_mul]; rfl
  have inv : ∀ t, ι (m t.1) * ι (V t)⁻¹.val = 1 := fun t => by
    rw [← hV, ← map_mul, Units.mul_inv, map_one]
  have key : ∀ τ ∈ Lifts H ρb, ∀ f, Reg H ρb f →
      (fun t => ((f (cj (V t) τ) : Ql l) : ℂ_[l])) ∈ clo (rat P.det) (rat_bdd _) := fun τ hτ => by
    refine ff l n H ρb _ _ _ hH (closed_clo _ _) ⟨fun t => (cen t).lift hτ, ?_, fun ε hε => ?_⟩
      fun g hg i j ε hε => ⟨_, ⟨(P * c (gen τ g).val * P.adjugate) i j, 1, fun t => ?_⟩,
        fun t => by rw [sub_self, norm_zero]; exact hε.le⟩
    · obtain ⟨a, a1, a0, ha⟩ := comm_lt hH.1 hτ hY
      obtain ⟨b, b1, b0, hb⟩ := comm_lt hH.1 hτ hY'
      have h1 : ∀ t, ∀ g ∈ H, Bd (max a b) ((gen (cj (V t) τ) g).val - (gen τ g).val) := by
        intro t g hg
        have ha := (ha g hg).mono (le_max_left a b)
        have hb := (hb g hg).mono (le_max_right a b)
        have h2 : Bd (max a b) (ι (m t.1) * (gen τ g).val - (gen τ g).val * ι (m t.1)) := by
          have h3 : ι (m t.1) = ι Y.val + (t.1 : Ql l) • (ι Y'.val - ι Y.val) := by
            ext i j; simp [ι, m]
          have h4 : Bd (max a b) ((t.1 : Ql l) • (_ - _)) := fun i j =>
            (norm_mul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) (B.nle t.1)).trans
              (hb.sub ha i j))
          convert ha.add h4 using 1
          simp only [h3, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, smul_sub]
          abel
        have := h2.mul (bd_int (V t)⁻¹.val) (by positivity) zero_le_one
        rwa [mul_one, sub_mul, mul_assoc _ (ι _), inv, mul_one, ← gv] at this
      exact ⟨max a b, max_lt a1 b1, fun t t' g hg => by
        simpa only [sub_sub_sub_cancel_right, Bd] using (h1 t g hg).sub (h1 t' g hg)⟩
    · obtain ⟨W, hW, hW'⟩ := IsRep.near hτ.1 hε
      refine ⟨W, hW, fun g a b t => ?_⟩
      have := ((bd_int (m t.1)).mul (fun i j => (hW' g a b i j).le) zero_le_one hε.le).mul
        (bd_int (V t)⁻¹.val) (by positivity) zero_le_one
      rwa [mul_one, one_mul, mul_sub, sub_mul, mul_one, inv, ← gv] at this
    · have h1 : (ι (m t.1)).adjugate = P.det.eval (t.1 : Ql l) • ι (V t)⁻¹.val := by
        have h2 := congrArg (· * ι (V t)⁻¹.val) (Matrix.adjugate_mul (ι (m t.1)))
        simp only [mul_assoc, inv, mul_one, smul_mul_assoc, one_mul] at h2
        rw [h2, ← hP, ← RingHom.map_det]; rfl
      rw [pow_one, B.cC, ← map_mul]
      congr 1
      change _ = (evalRingHom (t.1 : Ql l)).mapMatrix (P * c (gen τ g).val * P.adjugate) i j
      rw [map_mul, map_mul, RingHom.map_adjugate, hP, hc, h1, mul_smul_comm, ← gv, mul_comm]
      rfl
  have m0 : m 0 = Y.val := by simp [m]
  have m1 : m 1 = Y'.val := by simp [m]
  have inj := (algebraMap (Ql l) ℂ_[l]).injective
  obtain ⟨S, a1, a2⟩ := generic' (key σ hσ f hf) (s := ⟨0, (hX 0).2 (m0 ▸ Y.isUnit)⟩) (by
    rw [Units.ext ((hV _).trans m0)]; exact (map_ne_zero_iff _ inj).2 h)
  obtain ⟨S', b1, b2⟩ := generic' (key σ' hσ' f' hf') (s := ⟨1, (hX 1).2 (m1 ▸ Y'.isUnit)⟩) (by
    rw [Units.ext ((hV _).trans m1)]; exact (map_ne_zero_iff _ inj).2 h')
  obtain ⟨S'', c1, c2⟩ := generic P.det
  obtain ⟨z, hz⟩ := ((a1.union b1).union c1).exists_notMem
  obtain ⟨t, rfl⟩ := residue_surjective z
  simp only [Set.mem_union, not_or] at hz
  have ht : ‖P.det.eval (t : Ql l)‖ = 1 := le_antisymm (hd t ▸ B.nle _)
    (((hX 0).2 (m0 ▸ Y.isUnit)).ge.trans (c2 t hz.2 0))
  exact ⟨V ⟨t, ht⟩, cen _, mul_ne_zero ((map_ne_zero_iff _ inj).1 (a2 ⟨t, ht⟩ hz.1.1))
    ((map_ne_zero_iff _ inj).1 (b2 ⟨t, ht⟩ hz.1.2))⟩

theorem _root_.LocalLiftingRing.indep (a : Alg) : T.Indep := by
  intro n l _ H ρ _ hH r _ Z z1 z3 f g hf hg e
  have cen : ∀ Y : GL (Fin n) (Ol l), (∀ g ∈ H, red (cj Y ρ) g = red ρ g) ↔ Cen H (red ρ) Y :=
    fun Y => forall₂_congr fun g _ => by
      simp only [red, cj, map_mul, map_inv, mul_inv_eq_iff_eq_mul]
  have L := fun f (hf : Reg H (red ρ) f) Y (y : Cen H (red ρ) Y) =>
    (ops a l n H H hH hH ρ r).1 Y 1 (by simp) f (by
      simpa using hf.congr fun g hg => ((cen Y).2 y g hg).symm)
  simp only [inv_one, one_mul, mul_one] at L
  by_contra t
  push Not at t
  obtain ⟨⟨_, ⟨Y, y, σ, x, rfl⟩, p⟩, _, ⟨Y', y', σ', x', rfl⟩, q⟩ := t
  obtain ⟨v, v1, v2⟩ := line (funFam a) hH ((cen Y).1 y) ((cen Y').1 y') (z1 x) (z1 x') hf hg p q
  exact (z3 _ _ (L f hf v v1) (L g hg v v1) fun τ t => e _ ⟨v, (cen v).2 v1, τ, t, rfl⟩).elim
    (fun z => left_ne_zero_of_mul v2 (z σ x)) fun z => right_ne_zero_of_mul v2 (z σ' x')

end LocalLiftingRing.A
end
section

namespace LocalLiftingRing.A
theorem alg : Alg := ⟨oEx, ptInt, extendedUniversalProperty_holds, univEx, defFld, dens, bC, formallySmoothLocallyDomain_holds⟩
end LocalLiftingRing.A

end
