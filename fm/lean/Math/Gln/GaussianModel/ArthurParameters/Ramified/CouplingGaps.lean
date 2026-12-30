import Gln.GaussianModel.ArthurParameters.Ramified.Eigenform
import Gln.GaussianModel.ArthurParameters.Ramified.BoundedOrderMoment
import Gln.GaussianModel.ArthurParameters.TraceBound.SpectralGap

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Ramified
open Cartan Word Chevalley Ground RamanujanBound _root_.ArthurParameters.Carrier _root_.ArthurParameters.Bound NumberField Filter Matrix
open Satake (Mat moment Frac HasValue residues)
open Soergel (exists_isKazhdanLusztigElement)
open GaussianFoundations.Ideles (Place)
variable {ι ι₁ ι₂ n E : Type} [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype n] [DecidableEq n] [Field E] [NumberField E]
  {C : Cartan ι} {G : Chevalley C n}

theorem exists_pair (w : C.AffWeyl) : ∃ L, ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {B : _ → Module.End ℂ V} {B' : _ → Module.End ℂ W} {c : ℂ}
    (T : V →ₗ[ℂ] W) {d b}, c ≠ 0 → (∀ s x, T (B s x) = c • B' s (T x)) → Couples B w d b → ∃ f : Bool → V, f false ≠ 0 ∧ (∀ i, T (f i) ∈ short B' (d + L)) ∧
      ∀ i, kl B (bif i then w⁻¹ else w) (f !i) = (bif i then 1 else b : ℂ) • f i := by
  refine (exists_steps (kl (FreeAlgebra.ι ℂ ∘ some) w⁻¹)).imp fun L steps V W _ _ _ _ B B' c T d b nz e ⟨f, m, ne, eigen⟩ =>
    ⟨fun i => bif i then kl B w⁻¹ f else f, ne, fun i => of_short (B := B) (d := d + L) T _ ?_ fun u f l z => short_mono l ?_, Bool.rec eigen (one_smul ..).symm⟩
  · cases i
    exacts [short_mono (by omega) m, by simpa [map_kl, Function.comp_def] using steps 1 m]
  clear l; induction u with
  | nil => exact mem_short fun i => (smul_eq_zero_iff_right nz).1 ((e ..).symm.trans (by simp [z]))
  | cons s u ih => simpa [e] using Submodule.smul_mem _ c (step_mem s ih)

theorem exists_equivariant (w : C.AffWeyl) : ∃ L, ∀ {O K H Γ : Type} [CommRing O] [Field K] [Algebra O K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Group Γ]
    (D₁ D : Disc O K) [D₁.IsField] [D.IsField] [Finite (O ⧸ Ideal.span {D₁.t})] [Finite (O ⧸ Ideal.span {D.t})] (τ : Γ →* G.points K) {π : _ →* H ≃ₗᵢ[ℂ] H} {d b q}, residues D₁ = q →
    Couples (cop D₁ π) w d b → ∃ f : Bool → equivariant D τ ((Change.KatoIdentity.rep π).comp τ), (∀ v, (f false).1 v ≠ 0) ∧ (∀ i, f i ∈ short (hops · τ _) (d + L)) ∧
      ∀ i, kl (fun s => (√q : ℂ)⁻¹ • hop s) (bif i then w⁻¹ else w) (f !i).1 = (bif i then 1 else b : ℂ) • (f i).1 := by
  refine (exists_pair w).imp fun L pair O K H Γ _ _ _ _ _ _ D₁ D _ _ _ _ τ π d b q card h => ?_
  rw [Satake.residues, disc_span D, ← Satake.residues] at card
  obtain ⟨J, same⟩ : ∃ J : Fix D₁ π →ₗ[ℂ] Fix D π, ∀ x, (J x).1 = x := ⟨Submodule.inclusion fun _ h g m => h g ((respects_disc G D₁ D).le m), Submodule.coe_inclusion _⟩
  obtain ⟨T, val⟩ : ∃ T : _ →ₗ[ℂ] equivariant D τ ((Change.KatoIdentity.rep π).comp τ), ∀ x, (T x).1 = spread D π (J x) :=
    ⟨(spread D π ∘ₗ J).codRestrict _ fun _ _ => spread_smul D π _ _, fun _ => rfl⟩
  have e (s x) : (T (cop D₁ π s x)).1 = (√q : ℂ)⁻¹ • hop s (T x).1 := by
    have := (respects_disc G D D₁).cop (π := π) (π₁ := π) .id (by simp) (ξ := x) (η := J x) (by simp [same]) s
    rw [val, val, ← card, ← spread_cop, show J (cop D₁ π s x) = cop D π s (J x) from Subtype.ext (by simpa [same] using this)]
  obtain ⟨f, ne, near, k⟩ := pair (B' := (hops · τ _)) (c := (√q : ℂ)⁻¹) T (inv_ne_zero (card ▸ (root_residues D).1)) (fun s x => Subtype.ext (by simp [e, hops])) h
  refine ⟨(T <| f ·), QuotientGroup.forall_mk.2 (by simpa [val, same]), near, fun i => ?_⟩
  have := map_comb (B := cop D₁ π) (B' := fun s => (√q : ℂ)⁻¹ • hop s) (Submodule.subtype _ ∘ₗ T) (by simpa using e) (exists_isKazhdanLusztigElement (bif i then w⁻¹ else w)).choose (f !i)
  rw [← kl, ← kl, k, map_smul] at this
  simpa using this.symm

theorem expands_simple {q : ℕ} (ne : q ≠ 0) {w : C.AffWeyl} {c} (h : Soergel.IsKazhdanLusztigElement c w) : Expands q (Soergel.simple w).x c ∧ Expands q (Satake.dual (Soergel.simple w).x) (rev c) := by
  have (u) (m : u ∈ c.support) : (q : ℂ) ^ ((w.length - u.length : ℤ) / 2) = √q ^ w.length * (√q : ℂ)⁻¹ ^ u.length := by
    have := h.parity u m
    rw [show (q : ℂ) = √q ^ (2 : ℤ) from mod_cast (Real.sq_sqrt (by simp)).symm, ← _root_.zpow_mul, Int.mul_ediv_cancel' (by omega), zpow_sub₀ (by simpa)]; simp [div_eq_mul_inv]
  refine ⟨fun t k => (h.trace (mod_cast ne) k.twisted).trans ?_, fun t k => (h.trace_dual (mod_cast ne) k.twisted).trans ?_⟩
  on_goal 2 => rw [rev, Finsupp.lmapDomain_apply, Finsupp.sum_mapDomain_index_inj List.reverse_injective, List.length_reverse]
  all_goals rw [Finsupp.mul_sum, Soergel.Simple.length]; exact Finsupp.sum_congr fun u m => by simp only [this u m, smul_eq_mul, List.length_reverse]; ring

variable [Cut.Bound]

theorem exists_gap {v : Place E} {p : ℕ} [Fact p.Prime] (m : (p : 𝓞 E) ∈ v.asIdeal) (X : Host G) {w} {𝔖 : Setup G (ground m) w} [𝔖.Wide] {E' : Embedding 𝔖} {M : E'.Moduli} {T}
    (A : Cut.Carrier M.cover T) (dual : ∀ i, (T i).Dual) (all : ∀ s, s ∈ w) (lef : M.cover₂.Lefschetz) (x : ∀ i, (T i).EigenvectorSplitting) (z : (T false).Detector) {ℓ k : ℕ}
    (pos : ∀ i, (x i).Positive k) (profile : (x false).profile z.z ≠ 0) (dim : ℓ + ((T false).point z.z).dim ≤ M.X.dim) {a b : ℝ} (le : A.bound x k ≤ a) (lt : a < b) :
    ∃ t ∈ Set.Ioo a b, ∀ f : A.Eigenform x ((Change.KatoIdentity.rep (X.rep v)).comp (Bound.inclusion 𝔖)) ℓ k, f.b false * f.b true ≠ t := by
  have sub := 𝔖.lattice.le.trans (X.le _)
  let := X.G'.translations v sub
  have := (Group.fg_iff_subgroup_fg _).2 𝔖.lattice.fg
  have := X.G'.invariant v (Subgroup.inclusion sub) fun _ _ => rfl
  have := X.G'.isSymmetric v (Subgroup.inclusion sub) fun _ _ => rfl
  have := X.G'.isAdelic v (Subgroup.inclusion sub) (fun _ _ => rfl) fun γ => 𝔖.lattice.algebraic γ γ.2
  have := locallyFinite_ground m
  have := M.isLamination all lef (X.G'.colours E) fun _ => id
  have : M.cover.Smooth := ⟨M.cover_I ▸ M.smooth⟩
  obtain ⟨t, mem, h⟩ := Cut.Bound.out (k := AlgebraicClosure (ZMod p)) p (X.G'.colours E) A x z dual pos profile dim a b le lt
  exact ⟨t, mem, h _ _ (weak_ultra X.G' v (Subgroup.inclusion sub) fun _ _ => rfl)⟩

variable (G) in
def Gaps (w : C.AffWeyl) (N : ℕ) : Prop := ∀ p : ℕ, p.Prime → ∃ c : ℝ, ∀ᶠ q : ℕ in atTop, ∀ d, ∀ᶠ r in atTop, ∀ (E : Type) [Field E] [NumberField E] (v : Place E),
  (p : 𝓞 E) ∈ v.asIdeal → v.asIdeal.absNorm = q → v.asIdeal.ramificationIdx ℤ = r →
    ∀ (X : Host G) (a b : ℝ), c * q ^ N ≤ a → a < b → ∃ t ∈ Set.Ioo a b, ¬Couples (cop (Change.disc v) (X.rep v)) w d t

theorem bundle_coneClass_eq_walk {l : C.AffWeyl → Frac ι} {b r} (mul : ∀ x y, l (x * y) = l x + x • l y)
    (node : ∀ s : C.Node, 2 * l s.refl = (∑ b, G.lineDeg b s + (r : ℕ) * G.lineDeg b s : ℤ) * Satake.root s.aff) {k : Type} [Field k] [IsAlgClosed k] {D w : List C.Node}
    (F : G.ConeData (D ++ w) k) (e : F.len = D.length) (ε) : Trace.bundle ε (heavy F b r) = l (Satake.walk D ε.1) := by
  refine mul_left_cancel₀ two_ne_zero ?_
  rw [← sum_line mul node D w]
  refine (Finset.mul_sum .univ (fun j : Fin (D ++ w).length => heavy F b r j • Trace.line (D ++ w) ε.1 j) 2).trans (Finset.sum_congr rfl fun j _ => ?_)
  have : 2 * heavy F b r j = if j < D.length then ∑ b, G.lineDeg b (D ++ w)[j] + r * G.lineDeg b (D ++ w)[j] else 0 := by
    change 2 * ((∑ b, G.hodge _ k F.len b).1 j + r • (G.hodge _ k F.len b).1 j) = _
    simp only [Prod.fst_sum, Finset.sum_apply, mul_add, mul_smul_comm, Finset.mul_sum, (G.hodge_eq _ F.len_le).2 j j.2]
    simp [e, ite_add_ite]
  rw [← this, zsmul_eq_mul]; push_cast; ring

set_option maxHeartbeats 800000 in
theorem gaps_of_positive [Nonempty ι] (rank : ∀ i, ∃ j ≠ i, C.A i j ≠ 0) {w : C.AffWeyl} (full : Full w) {ξ} (h : G.Contracts ξ) {l : C.AffWeyl → Frac ι} {a : _ → ℤ} {b r e N j}
    (ha : ∀ s, ∑ b, G.lineDeg b s + (r : ℕ) * G.lineDeg b s = a s) (mul : ∀ x y, l (x * y) = l x + x • l y) (node : ∀ s : C.Node, 2 * l s.refl = a s * Satake.root s.aff)
    (height : IsHeight (a ·) (fun x => -ξ (x.root.wt, x.level)) e) (high : 2 * longest C ≤ j) (le : N ≤ j) (low : ∀ j < N, signed w (e ^ j) = 0) (top : 0 < signed w (e ^ N))
    {N'} (le' : N' ≤ j) (low' : ∀ j < N', signed w⁻¹ (e ^ j) = 0) (top' : 0 < signed w⁻¹ (e ^ N')) : Gaps G w (j + 1) := fun p prime => by
  have := Fact.mk prime
  have fact (k : Type) [Field k] [CharP k p] : Fact (ringChar k).Prime := ⟨(ringChar.eq k p).symm ▸ prime⟩
  replace fact := fact (AlgebraicClosure (ZMod p))
  have ample : Satake.IsAmple l := ⟨mul, fun s => ⟨a s / 2, half_pos (Int.cast_pos.2 (ha s ▸ add_pos_of_pos_of_nonneg (G.sum_lineDeg_pos s) (mul_nonneg r.cast_nonneg (G.lineDeg_pos b s).1))), by
    simp only [Algebra.smul_def, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_ofNat, map_div₀, map_intCast, map_ofNat]
    linear_combination node s / 2⟩⟩
  have all := full _ (Soergel.simple w).prod
  let D := (Soergel.simple w).D
  let X : ∀ i, Mat (half D i) (half D i) := Bool.rec (Soergel.simple w).x (Satake.dual (Soergel.simple w).x)
  have prim := (Soergel.simple w).primitive
  have order (i) {u} (F : G.ConeData u (AlgebraicClosure (ZMod p))) (k : F.ξ = ξ) : ∃ N ≤ j, ∃ c > (0 : ℝ), (∀ j < N, HasValue (Limit.spec F) (moment l (X i) j) 0) ∧
      HasValue (Limit.spec F) (moment l (X i) N) ((-1) ^ N * c) := by
    have v := value_moment w (φ := Limit.spec F) (l := l) (e := (-1 * (F.q / 2) : ℝ) • e) <| AffWeyl.induction (by simpa [ample.one, height.one] using .zero) fun y s _ ih => by
      convert ih.add ((Limit.value_cls F ((y • s.aff).root.wt, (y • s.aff).level)).smul (a s / 2)) using 1
      · rw [mul, show l s.refl = (a s / 2 : ℂ) • Satake.root s.aff by simp only [Algebra.smul_def, map_div₀, map_intCast, map_ofNat]; linear_combination node s / 2,
          Satake.smul_const_smul, Satake.smul_root]; simp [Word.Basis.cls, Satake.root]
      · simp [height.step, k]; ring
    simp only [smul_pow, map_smul, smul_eq_mul, mul_pow] at v
    have := Nat.pos_of_ne_zero F.q_ne_zero
    cases i
    · exact ⟨N, le, (F.q / 2) ^ N * signed w (e ^ N), by positivity, fun j l => by simpa [low j l] using (v j).1, by simpa [mul_assoc] using (v N).1⟩
    · exact ⟨N', le', (F.q / 2) ^ N' * signed w⁻¹ (e ^ N'), by positivity, fun j l => by simpa [low' j l] using! (v j).2, by simpa [mul_assoc] using! (v N').2⟩
  obtain ⟨⟨K, Q, carrier⟩, L, equi⟩ := And.intro (exists_weight_bound₂ rank all (List.ne_nil_of_mem (all (.inl (Classical.arbitrary ι)))) h b r p) (exists_equivariant (G := G) w)
  choose R precise using fun i => Limit.exists_precise (AlgebraicClosure (ZMod p)) G (half D i ++ (half D i).reverse) ξ
  let spread (i) := segreWeightSup (AlgebraicClosure (ZMod p)) G (half D i ++ (half D i).reverse) b r (half D i).length ξ
  let c (i) : ℝ := Fintype.card (Satake.Sub (half D i)) ^ 2 * (10 ^ 4 * (1 + 2 * K * spread i)) ^ (j + 1)
  use ∏ i, c i
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop Q, eventually_all.2 fun i => eventually_ge_atTop (R i * p)] with q lt large fine d
  refine eventually_atTop.2 ((carrier (4 * (d + L + 1))).imp fun r₀ carrier _ deep E _ _ v mem e ram Y x y le xy => ?_)
  obtain rfl := (ground_q mem).trans e
  have := locallyFinite_ground mem
  obtain ⟨𝔖, _, E', M, A, B, roomy, lef, small⟩ := carrier (ground mem) (ground_p mem) large (deep.trans ((ground_r mem).trans ram).ge)
  obtain ⟨m, mass, positive, profile, eigen⟩ := exists_eigenform B ample (x := X) (fun i => bundle_coneClass_eq_walk mul (by simpa only [ha]) (sides _ D h i).F rfl) (Bool.rec prim prim.dual)
    (Bool.rec (fun _ => rfl) fun _ => (bend_dual_dual_eq_bend prim.hom.keeps _).symm) high (fun i => order i _ rfl)
    (fun i => ⟨R i, Nat.le_of_mul_le_mul_right (by rw [pow_sub_one_mul (Local.f_pos _).ne', ← Local.q_eq, ← Ground.p, ground_p]; exact fine i) (ground mem).F₀.p_pos, precise i _ rfl⟩)
    (c := fun i => rev (exists_isKazhdanLusztigElement (bif i then w⁻¹ else w)).choose) (Bool.rec (expands_simple q_pos.ne' (exists_isKazhdanLusztigElement w).choose_spec).2
      (of_dual_dual prim.hom.keeps (fun _ y => Expands _ y _) (expands_simple (w := w) q_pos.ne' (by simpa only [inv_inv] using! isKazhdanLusztigElement_rev (exists_isKazhdanLusztigElement w⁻¹).choose_spec)).1))
    (d := d + L) (by omega)
  have bound : B.carrier.bound m j ≤ x := by
    have := B.carrier.s_pos
    refine (Finset.prod_le_prod₀ (g := fun i => c i * (bif i then 1 else (ground mem).q : ℕ) ^ (j + 1)) (fun _ _ => by positivity)
      fun i _ => ?_).trans (le.trans_eq' (by simp only [Fintype.prod_bool, Bool.cond_true, Bool.cond_false, Nat.cast_one]; ring))
    have u : (1 : ℝ) ≤ (bif i then 1 else (ground mem).q : ℕ) := Nat.one_le_cast.2 (by cases i; exacts [lt.le, le_rfl])
    rw [mul_assoc _ (_ ^ (j + 1)), ← mul_pow]
    refine mul_le_mul (mass i) (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity) (by positivity)
    change 10 ^ 4 * (1 + B.a i * spread i / B.s) ≤ _
    linear_combination 10 ^ 4 * (u + (spread i : ℝ) * small i)
  obtain ⟨t, between, gap⟩ := exists_gap mem Y B.carrier (fun _ => dual_cone ..) (fun s => List.mem_append_left _ (all s)) lef m (detector b r (D := D) _ rfl) (ℓ := D.length)
    positive profile ((congrArg _ ((sides _ D h false).F.class_detector (D := D) rfl).1).trans_le (by simp [M.dim_eq, D])) bound xy
  refine ⟨t, between, fun couples => ?_⟩
  have : Finite (v.adicCompletionIntegers E ⧸ Ideal.span {(base (ground mem)).t}) := (fun 𝔊 : Ground => (inferInstance : Finite (𝔊.F.O ⧸ Ideal.span {(base 𝔊).t}))) (ground mem)
  have : Disc.IsField (Δ := v.adicCompletionIntegers E) (L := v.adicCompletion E) (base (ground mem)) := (fun 𝔊 : Ground => (inferInstance : (base 𝔊).IsField)) (ground mem)
  obtain ⟨f, ne, near, k⟩ := equi (Change.disc v) (base (ground mem)) (Bound.inclusion 𝔖) ((residues_disc v).trans e) couples
  obtain ⟨f, coupling⟩ := eigen f (bif · then 1 else t) ne near fun i => by rw [rev_rev]; exact k i
  exact gap f (coupling.trans (mul_one _))

omit [Cut.Bound]

variable (G) in
def level (s : C.Node) : ℤ := s.aff.level * ∑ a, (G.wt a ⬝ᵥ s.aff.root.co) ^ 2

variable (G) in
def tilt (b : n) : ι → ℤ := ∑ a, (-2 * G.depth b a) • G.wt a

theorem lineDeg_eq (b s) : G.lineDeg b s = level G s + tilt G b ⬝ᵥ s.aff.root.co := by
  have := sum_weights (G := G) s.aff.root.refl fun μ => (if 0 ≤ (μ - G.wt b) ⬝ᵥ C.reg then 0 else 1) * (μ ⬝ᵥ s.aff.root.co)
  refine add_right_cancel (Eq.trans ?_ (congrArg (HAdd.hAdd _) this.symm))
  simp only [lineDeg, level, tilt, sum_dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, smul_dotProduct, depthAt, depth, AffRoot.refl_shift, AffRoot.refl_lin, Root.refl_inv]
  congr! 1 with a
  rw [show s.aff.root.refl.wt (G.wt a) ⬝ᵥ s.aff.root.co = -(G.wt a ⬝ᵥ s.aff.root.co) by simp [Root.refl_wt, -zsmul_eq_mul]; ring]
  simp only [dotProduct_smul, smul_eq_mul]; ring

theorem exists_height {l : C.AffWeyl → Frac ι} {a : _ → ℤ} (mul : ∀ x y, l (x * y) = l x + x • l y) (node : ∀ s : C.Node, 2 * l s.refl = a s * Satake.root s.aff) (ν) (k : ℝ) :
    ∃ e, IsHeight (C := C) (a ·) (fun x => k * x.level + (x.root.wt ⬝ᵥ ν : ℤ)) e := by
  obtain ⟨g, e⟩ := (Satake.frac (ι := ι)).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Satake.frac_injective)
  refine ⟨fun y => (Satake.atCo ν k (g (2 • l y))).re, by simp [show l 1 = 0 by simpa using mul 1 1], fun y s => ?_⟩
  rw [mul, smul_add, smul_comm 2 y, show 2 • l s.refl = a s • Satake.root s.aff by simpa using node s, smul_comm y, Satake.smul_root, ← Satake.frac_affineRootPolynomial, map_add, map_zsmul,
    show g (Satake.frac _) = _ from congr($e (Satake.affineRootPolynomial (y • s.aff)))]
  simp [Satake.affineRootPolynomial]; ring

theorem gaps_square [Cut.Bound] [Nonempty ι] (rank : ∀ i, ∃ j ≠ i, C.A i j ≠ 0) :
    ∃ N, ∀ w, Full w → Gaps (G.times G) ((parts C C).aff w * (parts C C).symm.aff w) N := by
  refine ⟨2 * (longest (C.times C) + Fintype.card C.Weyl) + 1, fun w full => ?_⟩
  have : Nonempty n := (Finset.nonempty_of_sum_ne_zero (G.sum_lineDeg_pos (.inl (Classical.arbitrary ι))).ne').to_type
  obtain ⟨b, min⟩ := Finite.exists_min fun b => (G.times G).wt b ⬝ᵥ (C.times C).reg
  let P := ∑ b, tilt (G.times G) b
  have sum (s) : ∑ b, (G.times G).lineDeg b s = Fintype.card (n ⊕ n) * level (G.times G) s + P ⬝ᵥ s.aff.root.co := by
    simp only [lineDeg_eq, Finset.sum_add_distrib, P, sum_dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have cocycle (r : ℤ) (Q) : ∃ l : (C.times C).AffWeyl → Frac (ι ⊕ ι), (∀ x y, l (x * y) = l x + x • l y) ∧
      ∀ s : (C.times C).Node, 2 * l s.refl = (r * level (G.times G) s + Q ⬝ᵥ s.aff.root.co : ℤ) * Satake.root s.aff := by
    obtain ⟨l, mul, node⟩ := exists_cocycle (G.times G)
    refine ⟨fun y => (r / Fintype.card (n ⊕ n) : ℂ) • (l y - (2⁻¹ : ℂ) • (Satake.wt P - y • Satake.wt P)) + (2⁻¹ : ℂ) • (Satake.wt Q - y • Satake.wt Q), fun x y => ?_, fun s => ?_⟩
    · simp only [mul, mul_smul x y, smul_add, smul_sub, Satake.smul_const_smul]; abel
    have : (Fintype.card (n ⊕ n) : Frac (ι ⊕ ι)) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [Node.refl, Satake.refl_wt, (eq_inv_mul_iff_mul_eq₀ two_ne_zero).2 (node s), sum, Algebra.smul_def, map_div₀, map_inv₀, map_ofNat, map_intCast, map_natCast, Int.cast_add,
      Int.cast_mul, Int.cast_natCast]; field
  have reg : (C.times C).reg ∘ (parts C C).right = (C.times C).reg ∘ (parts C C).left :=
    smul_right_injective _ C.finite.det_pos.ne' ((parts C C).symm.reg_eq.trans (parts C C).reg_eq.symm)
  have even : P ∘ (parts C C).right = P ∘ (parts C C).left := funext fun i => by
    have (b a : _) : (G.times G).depth b (.inr a) = (G.times G).depth b (.inl a) := by simp [depth, wt_inl, wt_inr, reg]
    simp only [P, tilt, Function.comp_apply, Finset.sum_apply]
    congr! 1; simp only [Fintype.sum_sum_type, this]; exact add_comm ..
  have back (μ) : (parts C C).symm.vec μ ∘ (parts C C).right = μ := (parts C C).symm.vec_left μ
  have same (s) : level (G.times G) ((parts C C).symm.node s) = level (G.times G) ((parts C C).node s) := by simp [level, wt_inl, wt_inr, -Parts.vec_dot, back]
  have left {a ξ e} (h : IsHeight a ξ e) : IsHeight (a <| (parts C C).node ·) (ξ <| (parts C C).wall ·) (e <| (parts C C).aff ·) :=
    ⟨by simp [h.one], fun y s => by simpa [Node.refl] using h.step ((parts C C).aff y) ((parts C C).node s)⟩
  obtain ⟨l, mul, node⟩ := cocycle 1 0
  have order (w) := eventually_order (C := C) w (a := (level (G.times G) <| (parts C C).node ·)) (P := P ∘ (parts C C).left) (ν := (C.times C).reg ∘ (parts C C).left)
    (fun i => by simpa [level, Node.aff] using! ((G.times G).sum_lineDeg_pos (.inl (.inl i))).trans_eq (sum _))
    (fun i => by simpa [Parts.A_eq] using (C.times C).A_reg_pos ((parts C C).left i))
    (by simpa using left (exists_height mul node (C.times C).reg 0).choose_spec) (by simpa using left (exists_height mul node 0 1).choose_spec)
  obtain ⟨N, h, p, q⟩ := ((tendsto_natCast_atTop_atTop.eventually (G.times G).eventually_contracts).and ((order w).and (order w⁻¹))).exists
  obtain ⟨r, p, q⟩ := ((tendsto_add_atTop_nat (Fintype.card (n ⊕ n))).eventually (p.and q)).exists
  obtain ⟨l, mul, node⟩ := cocycle (r + Fintype.card (n ⊕ n) : ℕ) P
  obtain ⟨e, height⟩ := exists_height mul node (C.times C).reg N
  have add (y z) : e ((parts C C).aff y * (parts C C).symm.aff z) = e ((parts C C).aff y) + e ((parts C C).aff z) := by
    refine AffWeyl.induction (by simp [height.one]) (fun z s _ ih => ?_) z
    have fix (a) : (parts C C).aff y • (parts C C).symm.wall a = (parts C C).symm.wall a := (parts C C).symm.symm_aff_smul a y
    rw [(left height).step]
    simpa [Node.refl, mul_assoc, mul_smul, fix, ih, same, even, reg, add_assoc, Parts.weyl_wt, back] using height.step ((parts C C).aff y * (parts C C).symm.aff z) ((parts C C).symm.node s)
  obtain ⟨⟨i, _, a, c⟩, j, _, a', c'⟩ := And.intro (exists_positive _ add (p _ (by simpa using left height))) (exists_positive _ add (q _ (by simpa using left height)))
  rw [← Parts.commute, map_inv, map_inv, ← _root_.mul_inv_rev] at a' c'
  exact gaps_of_positive (b := b) (r := r) (rank_times rank rank) (full.mul _ full) h (fun s => by rw [sum, lineDeg_eq, show tilt _ b = 0 by simp [tilt, depth, min]]; simp; ring) mul node
    (by simpa [contraction, add_comm] using height) (by omega) (by omega) a c (by omega) a' c'

end ArthurParameters.Ramified
