import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.PositionDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryNeighbourhoods
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryBasis
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.RestrictionCorestriction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Galois
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.MC.CohomologyPosition.BoundarySplittingRank
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.CA IsLocalRing Filter Topology Function
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R Q n m Λ : Type} [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] [Group Q] [Finite Q] {t : Bool}

theorem exists_fixed (h : IsPGroup p Q) {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Nontrivial V] [DistribMulAction Q V] :
    ∃ v : V, v ≠ 0 ∧ ∀ g : Q, g • v = v := by
  obtain ⟨v, ne⟩ := exists_ne (0 : V)
  let N := Submodule.span (ZMod p) (Set.range fun g : Q => g • v)
  have : Module.Finite (ZMod p) N := .span_of_finite _ (Set.finite_range _)
  have : Nontrivial N := ⟨⟨v, Submodule.subset_span ⟨1, one_smul _ _⟩⟩, 0, by simpa⟩
  let S : SubMulAction Q V := ⟨N, fun g _ m => (Submodule.span_le (p := N.comap ((DistribSMul.toAddMonoidHom V g).toZModLinearMap p))).2
    (Set.range_subset_iff.2 fun k => Submodule.mem_comap.2 (Submodule.subset_span ⟨g * k, mul_smul ..⟩)) m⟩
  have : Finite S := Module.finite_of_finite (ZMod p) (M := N)
  have d : p ∣ Nat.card N := by rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]; exact dvd_pow_self _ Module.finrank_pos.ne'
  obtain ⟨b, hb, ne⟩ := h.exists_fixed_point_of_prime_dvd_card_of_fixed_point S d (a := ⟨0, N.zero_mem⟩) fun g => Subtype.ext (smul_zero g)
  exact ⟨b, fun e => ne (Subtype.ext e.symm), fun g => congrArg Subtype.val (hb g)⟩

theorem step [Field R] (ch : (p : R) = 0) (h : IsPGroup p Q) (τ : Q →* Matrix n n R) {d : ℕ} (c : Fintype.card n = d + 1) :
    ∃ (X : Matrix n Unit R) (Y : Matrix (Fin d) n R) (Z : Matrix n (Fin d) R), Injective X.mulVec ∧ Exact X.mulVec Y.mulVec ∧ Y * Z = 1 ∧
      ∀ g, τ g * X = X ∧ Y * τ g * Z * Y = Y * τ g := by
  obtain ⟨v, ne, fix⟩ : ∃ v, v ≠ 0 ∧ ∀ g, τ g *ᵥ v = v := by
    have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
    have : Module (ZMod p) (n → R) := AddCommGroup.zmodModule fun _ => by ext; simp [ch]
    let _ : DistribMulAction Q (n → R) := .compHom _ τ
    exact exists_fixed h (V := n → R)
  have e : ((n → R) ⧸ R ∙ v) ≃ₗ[R] Fin d → R := .ofFinrankEq _ _ (by simp [Submodule.finrank_quotient, finrank_span_singleton ne, c])
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Fin d) n R, ∀ x, Y *ᵥ x = e ((R ∙ v).mkQ x) := ⟨_, LinearMap.toMatrix'_mulVec (e.toLinearMap ∘ₗ (R ∙ v).mkQ)⟩
  obtain ⟨X, hX⟩ : ∃ X : Matrix n Unit R, ∀ x, X *ᵥ x = x () • v := ⟨.of fun i _ => v i, fun x => by ext; simp [Matrix.mulVec, mul_comm]⟩
  obtain ⟨Z, hZ⟩ := (Matrix.mulVec_surjective_iff_exists_right_inverse (A := Y)).1 (funext hY ▸ e.surjective.comp (R ∙ v).mkQ_surjective)
  have ex : Exact X.mulVec Y.mulVec := fun y => by
    rw [hY, e.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    exact ⟨fun ⟨a, h⟩ => ⟨fun _ => a, (hX _).trans h⟩, fun ⟨a, h⟩ => ⟨a (), (hX _).symm.trans h⟩⟩
  have k (g x) : τ g *ᵥ X *ᵥ x = X *ᵥ x := by rw [hX, Matrix.mulVec_smul, fix]
  refine ⟨X, Y, Z, fun a b e => funext fun _ => smul_left_injective R ne (by rwa [hX, hX] at e), ex, hZ, fun g => ?_⟩
  simp only [Matrix.ext_iff_mulVec, ← Matrix.mulVec_mulVec]
  refine ⟨k g, fun x => ?_⟩
  obtain ⟨a, ha⟩ := (ex (Z *ᵥ Y *ᵥ x - x)).1 (by rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hZ]; simp)
  rw [← sub_eq_zero, ← Matrix.mulVec_sub, ← Matrix.mulVec_sub, ← ha, k, ex.apply_apply_eq_zero]

variable [NormedCommRing R]

theorem continuous_of [CommRing Λ] [IsLocalRing Λ] {G : Type} [TopologicalSpace G] {e : Λ →+* R} (pt : IsPoint e) {χ : G → Λ} (c : IsCont Λ χ) :
    Continuous fun g => e (χ g) := by
  obtain ⟨M, r, r0, r1, le⟩ := pt
  obtain ⟨N, -, -, c⟩ := c
  refine Metric.continuous_iff'.2 fun g ε pos => ?_
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).const_mul M).eventually (gt_mem_nhds (a := ε) (by simpa))).exists
  refine (c k g).mono fun x h => ?_
  rw [ringJacobson_eq_maximalIdeal] at h
  rw [dist_eq_norm, ← map_sub]; exact (le k _ (Ideal.mul_le_inf h).1).trans_lt hk

variable [HasQuad K]

variable (K t) in
theorem two_card : 2 * (cmType K t).card = Module.finrank ℚ_[p] K := by
  classical
  obtain ⟨w, e⟩ := deg_surjective (p := p) 1
  have le (t) : (cmType K t).card ≤ (cmType K !t).card := Finset.card_le_card_of_injOn (gal w).toAlgHom.comp (fun σ m => by
    obtain ⟨v, hv⟩ := exists_weil_emb σ
    obtain rfl : side σ = t := by simpa [cmType] using m
    refine (Finset.mem_filter_univ _).2 ?_
    rw [side_eq hv, side_eq (σ := (gal w).toAlgHom.comp σ) (w := w * v) fun x => congrArg (gal w) (hv x)]; simp [e])
    fun _ _ _ _ h => AlgHom.ext fun x => (gal w).injective (AlgHom.congr_fun h x)
  have : (cmType K t)ᶜ = cmType K !t := by ext; cases t <;> simp [cmType]
  rw [← BlockBundleRank.card_emb, ← (cmType K t).card_add_card_compl, this, two_mul, ← (le t).antisymm (by simpa using le !t)]

variable [Algebra (Unr p) R] [Blk.Coef p R] {ρ : ContinuousWeilRep K R n} {ρ' : ContinuousWeilRep K R m} {s : ℝ}

theorem isPeriod {X : Matrix m n R} (h : ∀ w, X * ρ w = ρ' w * X) : IsPeriod (X.map (algebraMap R (Per p R))) ρ ρ' := fun w i k => by
  simp only [Matrix.map_apply, smul_algebraMap]
  simpa [Algebra.smul_def, Matrix.mul_apply, mul_comm] using congrArg (algebraMap R (Per p R)) (congrFun₂ (h w) i k)

theorem pos_lift {X} (h : IsPeriod X ρ ρ') (a : Cut ρ s) (b : Cut ρ' s) {y} (m : y ∈ pos ρ' s t) (k : ∃ x, h.mul x = y) :
    ∃ x ∈ pos ρ s t, h.mul x = y := by
  have c {n : Type} [Fintype n] [DecidableEq n] {U : ContinuousWeilRep K R n} (b : Cut U s) : IsCompl (pos U s t) (pos U s !t) := by
    cases t; exacts [b.isCompl.symm, b.isCompl]
  obtain ⟨x, rfl⟩ := k
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 ((c a).sup_eq_top.ge (Submodule.mem_top (x := x)))
  rw [map_add] at m ⊢
  exact ⟨u, hu, by rw [Submodule.disjoint_def.1 (c b).1 _ ((add_mem_cancel_left (h.mul_pos hu)).1 m) (h.mul_pos hv), add_zero]⟩

theorem rank_eq (hp : p ≠ 2) (F : IsField R) (ch : (p : R) = 0) (h : IsPGroup p Q) (q : weil K →* Q) {δ : Kˣ →ₜ* Rˣ}
    (cut : ∀ (n : Type) [Fintype n] [DecidableEq n] (ρ : ContinuousWeilRep K R n), (∀ w, q w = 1 → ρ w = (δ (recip w) : R) • 1) → Cut ρ s)
    (τ : Q →* Matrix n n R) (eq : ∀ w, ρ w = (δ (recip w) : R) • τ (q w)) :
    Module.rank R (pos ρ s t) = Fintype.card n * Module.rank R (pos (ofChar δ) s t) := by
  have := F.isDomain
  induction c : Fintype.card n generalizing n with
  | zero =>
    have := Fintype.card_eq_zero_iff.1 c
    have : Subsingleton (Coh ρ) := subsingleton_of_forall_eq 0 fun x => by
      obtain ⟨z, -, rfl⟩ := x.exists_cls; rw [Subsingleton.elim z 0, cls_zero]
    rw [rank_subsingleton']; simp
  | succ d ih =>
  obtain ⟨X, Y, Z, inj, ex, yz, H⟩ := letI := F.toField; step ch h τ c
  have su := Matrix.mulVec_surjective_iff_exists_right_inverse.2 ⟨Z, yz⟩
  obtain ⟨τ', hτ⟩ : ∃ τ' : Q →* Matrix (Fin d) (Fin d) R, ∀ g, τ' g = Y * τ g * Z :=
    ⟨⟨⟨(Y * τ · * Z), by simpa using yz⟩, fun a b => by simp only [map_mul, ← Matrix.mul_assoc]; exact congrArg (· * τ b * Z) (H a).2.symm⟩, fun _ => rfl⟩
  obtain ⟨ρ', hρ⟩ : ∃ ρ' : ContinuousWeilRep K R (Fin d), ∀ w, ρ' w = (δ (recip w) : R) • τ' (q w) :=
    ⟨⟨MatRep.twist (τ'.comp q) (δ.comp recip).toMonoidHom, (((continuous_const (y := Y)).matrix_mul (map_continuous ρ)).matrix_mul
      (continuous_const (y := Z))).congr fun w => by simp [eq, hτ]⟩, fun _ => rfl⟩
  have a := cut _ (ofChar δ) fun w _ => by ext; simp
  have b := cut _ ρ fun w e => by simp [eq, e]
  have c := cut _ ρ' fun w e => by simp [hρ, e]
  have x := isPeriod (ρ := ofChar δ) (ρ' := ρ) (X := X) fun w => by
    rw [eq, Matrix.smul_mul, show τ (q w) * X = X from (H _).1]; ext; simp [Matrix.mul_apply, mul_comm]
  have y := isPeriod (ρ := ρ) (ρ' := ρ') (X := Y) fun w => by rw [eq, hρ, hτ, Matrix.smul_mul, Matrix.mul_smul]; exact congrArg _ (H _).2.symm
  let f : pos (ofChar δ) s t →ₗ[R] pos ρ s t := x.mul.restrict fun _ => x.mul_pos
  let g : pos ρ s t →ₗ[R] pos ρ' s t := y.mul.restrict fun _ => y.mul_pos
  have e := Pull.exact x y inj ex su
  have E : Exact f g := fun z => ⟨fun h =>
    have ⟨u, m, k⟩ := pos_lift x a b z.2 ((e _).1 (congrArg Subtype.val h))
    ⟨⟨u, m⟩, Subtype.ext k⟩, by rintro ⟨u, rfl⟩; exact Subtype.ext (e.apply_apply_eq_zero u.1)⟩
  rw [g.rank_eq_of_surjective fun z => ?_, LinearMap.exact_iff.1 E, ih τ' hρ (by simp),
    rank_range_of_injective f fun _ _ h => Subtype.ext (c.mul_injective x y inj ex su (congrArg Subtype.val h)), Nat.cast_succ, add_one_mul]
  obtain ⟨u, m, k⟩ := pos_lift y b c z.2 (b.mul_surjective hp c y su _)
  exact ⟨⟨u, m⟩, Subtype.ext k⟩

end ArtinAllFields.EF.MC.CohomologyPosition.BoundarySplittingRank
