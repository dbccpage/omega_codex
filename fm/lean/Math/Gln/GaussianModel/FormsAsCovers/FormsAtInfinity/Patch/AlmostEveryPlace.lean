import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.UnitsUpToRotation
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.Main

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Grand Grand.𝔸 FormsAsCovers.Graph Set Filter Topology NumberField
open Grand.Limit hiding Tame
open FormsAsCovers.Tube (view)
open Complex (normSq I)

variable {n k : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]

theorem Sheet.Affine.determines {P : Type} [PairPlaces n P] [TopologicalSpace P] [DiscreteTopology P] {A : units P} (hA : fib A = pole)
    {Z : Sheet k A} {i j} (X : Z.Affine i j) {K : Complexify n k} {K' M y} {q : P → Point 1}
    (on : ∀ p ∈ Z.S, OnLeaf K (view (pair p).chain 1) M y (Z.pt p) ∧ OnBase K' p (q p))
    (h : Z.IsBase (fun p => ‖(q p).1 0 0‖ ^ 2) fun p => ‖(q p).2.1 0 * (q p).2.2 0‖ ^ 2) :
    X.Determines fun p => ‖(q p).2.1 0 * (q p).2.2 0‖ ^ 2 := by
  intro κ Θ N c le U hU
  obtain ⟨φ, e⟩ := PairPlaces.exists_exponent hU
  have mem (p) (ne : κ p ≠ 0) := (X.mem (c.sub p ne)).1
  have four (p) (ne : κ p ≠ 0) : (view (pair p).chain 1).mirror.z ≤ 4 * (view (pair p).chain 1).z := by
    obtain ⟨⟨b, hb, r, -⟩, -⟩ := on p (mem p ne)
    have l := Z.label (mem p ne)
    have := hb.z_pos
    grw [r.mirror_z hb (norm_pos_iff.1 (by linarith)), ← l, ← sq_nonneg ‖yAt _‖, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨L, mL, eL⟩ := c.length
  refine on_congr (add_mem
    ((hasUnits_views P).1.still (K := K) c.nef c.pos c.first c.second c.coord (N := N) (Φ := fun v =>
      (fun a b => v.1 (some (0, a, b)) + v.1 (some (1, a, b)) * I, fun a => v.1 (some (2, a, j)) + v.1 (some (3, a, j)) * I,
        fun b => √(v.1 none) * (v.1 (some (2, i, b)) + v.1 (some (3, i, b)) * I))) (by fun_prop)
      (fun p ne => ⟨⟨by simp [hA], le p ne, four p ne⟩, 1, ?_⟩) ((1 * ratGL (Tube.coords n).mat)⁻¹ • φ.1))
    ((hasUnits_views P).2.still (K := K') c.nef c.pos c.first c.second (fun _ : Unit => mL) (N := N)
      (Φ := fun v => (fun _ _ => √(v.1 () - v.2), 1, fun _ => √v.2)) (by fun_prop)
      (fun p ne => ⟨⟨by simp [hA, z_eq_of_fieldAnomaly (pair p).first], le p ne, ?_⟩, ?_⟩) ((1 * ratGL (Tube.coords (base n)).mat)⁻¹ • φ.2))) le_rfl fun p _ => ?_
  · obtain ⟨⟨b, hb, r, -⟩, -⟩ := on p (mem p ne)
    have l := c.sub p ne
    obtain ⟨n₁, n₂⟩ := mul_ne_zero_iff.1 (X.mem l).2
    obtain ⟨a, r⟩ := r.rescale (c := ((Z.pt p).2.1 i)⁻¹) (d := ‖Z.u i j p‖ / (Z.pt p).2.2 j) (by simp [Sheet.u, n₁, n₂])
    refine ⟨b, a, hb, cast (congrArg _ ?_) r⟩
    change _ = turn 1 (fun a b => (X.ga a b p : ℂ) + X.gb a b p * I, fun a => (X.ra a j p : ℂ) + X.rb a j p * I,
      fun b => (√(X.s p) : ℂ) * (X.ra i b p + X.rb i b p * I))
    simp only [X.g_eq l, X.r_eq l, X.s_eq l, Complex.re_add_im, ← Complex.norm_def, rescale, turn, Circle.coe_one, one_smul]
    generalize ‖Z.u i j p‖ = t
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext _ <;> simp only [Pi.smul_apply, smul_eq_mul, Sheet.u] <;> field_simp
  · have := four p ne
    rw [Tube.view_z, view_one_mirror_z, ← Chain.fieldMirror_z] at this ⊢
    rwa [z_eq_of_fieldAnomaly (pair p).first, z_eq_of_fieldAnomaly (pair p).second]
  · obtain ⟨-, b, hb, r⟩ := on p (mem p ne)
    have n₁ : (q p).2.1 0 ≠ 0 := by simpa [funext_iff] using (r.tame hb).p_ne
    have n₂ : (q p).2.2 0 ≠ 0 := by simpa [alphaAt, atomVec, dotProduct] using (r.tame hb).alpha_ne 1 one_ne_zero
    obtain ⟨θ, hθ⟩ : ∃ θ : Circle, (‖(q p).1 0 0‖ : ℂ) * θ = (q p).1 0 0 := ⟨.exp _, Complex.norm_mul_exp_arg_mul_I _⟩
    obtain ⟨a, r⟩ := r.rescale (c := θ / (q p).2.1 0) (d := ‖(q p).2.1 0 * (q p).2.2 0‖ / (q p).2.2 0) (by simp [n₁, n₂])
    refine ⟨θ, b, a, hb, cast (congrArg _ ?_) r⟩
    simp only [eL p ne, ← h.length (mem p ne), add_sub_cancel_right, Real.sqrt_sq (norm_nonneg _)]
    simp [rescale, turn, funext_iff, n₁, n₂, mul_comm (θ : ℂ), hθ]
  · have val {m} (g : GL (Fin m) 𝔸) (c : Chain m) (φ : Exponent m) : (g • c).G (g • φ).val = c.val φ := by
      rw [Chain.smul_G, (g • φ).2, (g • φ).3]; simp
    simp only [Pi.add_apply, view, val, e, ← add_div]; rfl

theorem almost_determinant (rank : 2 ≤ frank n) (K : Complexify n (frank n)) (K' : Complexify (base n) 1)
    (points : ∀ c : Chain (base n), c.IsFixed → 0 < c.z → 0 < c.mirror.z →
      ∃ (b : BlurredBall (base n) (base n)) (x : Point 1), (view c 1).IsSmoothedChain b ∧ Represents K' b.toBallForms x) :
    ∃ δ > 0, ∀ (P : Type) [PairPlaces n P], (∀ p : P, IsComplex K (view (pair p).chain 1)) →
      ∀ᶠ p in almost P, ∀ (b : BlurredBall n n) x q, (view (pair p).chain 1).IsSmoothedChain b → Represents K b.toBallForms x → offset x ≤ δ →
        OnBase K' p q → ‖q.2.1 0 * q.2.2 0‖ ^ 2 = normSq (detSigma x) := by
  have : NeZero (frank n) := ⟨by omega⟩
  have := HasField.neZero n
  obtain ⟨ρ, L, M, pol⟩ := exists_polarises (frank n) 2
  obtain ⟨r, pr, base⟩ := exists_isBase rank K K'
  obtain ⟨δ, pδ, sheet⟩ := exists_sheet K pol M.le_succ pr
  refine ⟨δ / 40, by positivity, fun P _ complex => ?_⟩
  let : TopologicalSpace P := ⊥
  have : DiscreteTopology P := ⟨rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : units P, fib A = pole :=
    have ⟨u, m, e⟩ := (hasUnits_views P).1.exists_z; ⟨⟨u, m⟩, funext fun p => (e p).symm.trans Tube.view_z⟩
  obtain ⟨s, sub, cover⟩ := (isCompact_lattice (ι := Fin n) (q := 1)).elim_nhds_subcover (fun a => (· - a) ⁻¹' lattice (Fin n) (M + 1 : ℕ))
    fun a _ => ((isOpen_lattice (NeZero.ne _)).preimage (by fun_prop)).mem_nhds (by simp)
  suffices ∀ y : Fin n → s, ∀ᶠ p in almost P, ∀ x : Point (frank n) × Point 1, OnLeaf K (view (pair p).chain 1) (M + 1) (y ·) x.1 →
      offset x.1 ≤ δ / 40 → OnBase K' p x.2 → ‖x.2.2.1 0 * x.2.2.2 0‖ ^ 2 = normSq (detSigma x.1) by
    filter_upwards [eventually_all.2 this] with p H b x q hb r
    have (i : Fin n) : ∃ a : s, b.fin (Pi.single i 1) - a.1 ∈ lattice (Fin n) (M + 1 : ℕ) := by simpa using cover (fin_single_mem b i)
    choose y cells using this
    exact H y (x, q) ⟨b, hb, r, cells⟩
  have all {α : Type} [Nonempty α] {Q : P → α → Prop} (h : ∀ x : P → α, ∀ᶠ p in almost P, Q p (x p)) : ∀ᶠ p in almost P, ∀ x, Q p x :=
    (h fun p => Classical.epsilon (¬Q p ·)).mono fun p h x => by_contra fun no => Classical.epsilon_spec (p := (¬Q p ·)) ⟨x, no⟩ h
  refine fun y => all fun x => ?_
  obtain ⟨Z, rfl, on, given⟩ := sheet (A := A) (hasUnits_views P).1 complex (by simp [hA]) (fun i => sub _ (y i).2) fun p => (x p).1
  have (p : P) (m : p ∈ Z.S) : ∃ q, OnBase K' p q ∧ (OnBase K' p (x p).2 → q = (x p).2) := by
    by_cases h : OnBase K' p (x p).2
    · exact ⟨_, h, fun _ => rfl⟩
    obtain ⟨⟨b, hb, -⟩, -⟩ := on p m
    have z' : 0 < (view (pair p).chain 1).mirror.z := hb.mirror_z ▸ div_pos hb.z_pos (Real.sqrt_pos.2 hb.det_pos)
    rw [view_one_mirror_z, ← Chain.fieldMirror_z, ← z_eq_of_fieldAnomaly (pair p).second, Chain.fieldMirror_z] at z'
    obtain ⟨b, q, k⟩ := points _ (pair p).det_fixed (by simpa [z_eq_of_fieldAnomaly (pair p).first] using hb.z_pos) z'
    exact ⟨q, ⟨b, k⟩, fun k => (h k).elim⟩
  choose! q hq same using this
  have h := base hA Z q fun p m => ⟨on p m, hq p m⟩
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j =>
    have X : Z.Affine i j := Classical.arbitrary _
    X.almost h (X.determines hA (fun p m => ⟨(on p m).1, hq p m⟩) h) rfl (δ := Z.δ / 20) (by ring)] with p H a l b
  obtain ⟨m, e⟩ := given p a (by linarith)
  have top (v : Vec (frank n)) : ∃ i, ‖v‖ ≤ ‖v i‖ := (Finite.exists_max (‖v ·‖)).imp fun _ => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  rw [← same p m b, ← e]
  exact H _ _ m (by rw [e]; linarith) (top _).choose_spec (top _).choose_spec

theorem almost_determinant_of_planar {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (rank : 2 ≤ frank n) :
    ∃ (K : Complexify n (frank n)) (K' : Complexify (base n) 1), ∃ δ > 0, ∀ (P : Type) [PairPlaces n P], (∀ p : P, (pair p).chain.IsPlanar) →
      ∀ᶠ p in almost P, IsComplex K (view (pair p).chain 1) ∧ ∀ (b : BlurredBall n n) x, (view (pair p).chain 1).IsSmoothedChain b →
        Represents K b.toBallForms x → offset x ≤ δ → ∃ q, OnBase K' p q ∧ ‖q.2.1 0 * q.2.2 0‖ ^ 2 = normSq (detSigma x) := by
  obtain ⟨K, complex⟩ := exists_complex_view (k := frank n) hi ((HasField.fieldRank_mul_finrank n).symm.trans ((congrArg _ two).trans (mul_two _)))
  obtain ⟨K', points⟩ := exists_base_points hi two
  refine ⟨K, K', (almost_determinant rank K K' points).imp fun δ H => ⟨H.1, fun P _ planar => ?_⟩⟩
  replace complex (p : P) := complex _ (pair p).fixed (planar p) 1 (one_mem _)
  refine (H.2 P complex).mono fun p H => ⟨complex p, fun b x hb r l => ?_⟩
  have z' : 0 < (view (pair p).chain 1).mirror.z := hb.mirror_z ▸ div_pos hb.z_pos (Real.sqrt_pos.2 hb.det_pos)
  rw [view_one_mirror_z, ← Chain.fieldMirror_z, ← z_eq_of_fieldAnomaly (pair p).second, Chain.fieldMirror_z] at z'
  obtain ⟨b', q, k⟩ := points _ (pair p).det_fixed (by simpa [z_eq_of_fieldAnomaly (pair p).first] using hb.z_pos) z'
  exact ⟨q, ⟨b', k⟩, H b x q hb r l ⟨b', k⟩⟩

end FormsAsCovers.Infinity.Patch
