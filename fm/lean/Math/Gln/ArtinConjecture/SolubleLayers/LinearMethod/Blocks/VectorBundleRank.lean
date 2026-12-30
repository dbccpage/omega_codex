import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.DimensionOverField
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.ThreeTermComplex
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.Determinant
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.DualExponential
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {R S C : Type}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  (F : Frame K) (hp : p ≠ 2) {δ δ' : Kˣ →ₜ* Rˣ} {σ : Emb p K} {k : Emb p K → ℕ} {f : R →+* S} {η η' : Kˣ →ₜ* Sˣ}

variable (p) in
theorem exists_point {I : Ideal R} (h : I ≠ ⊤) : ∃ (C : Type) (_ : NormedField C) (_ : NormedAlgebra (PadicAlgCl p) C)
    (_ : IsUltrametricDist C) (_ : CompleteSpace C) (f : R →+* C), IsLin p f ∧ (∀ x, ‖f x‖ ≤ ‖x‖) ∧ I ≤ RingHom.ker f := BlockBundleRank.point p h

theorem BlockBundleRank.exists_spec (δ : Kˣ →ₜ* Rˣ) {I : Ideal R} (h : I ≠ ⊤) : ∃ (C : Type) (_ : NormedField C) (_ : NormedAlgebra (PadicAlgCl p) C)
    (_ : IsUltrametricDist C) (_ : CompleteSpace C) (f : R →+* C) (η : _), Spec f δ η ∧ IsLin p f ∧ (∀ x, ‖f x‖ ≤ ‖x‖) ∧ I ≤ RingHom.ker f := by
  obtain ⟨C, _, _, _, _, f, l, h⟩ := exists_point p h
  exact ⟨C, _, _, ‹_›, ‹_›, f, _, (l.isHom (AddMonoidHomClass.continuous_of_bound f 1 (by simp [h.1]))).spec δ, l, h⟩

theorem BlockBundleRank.span_top (δ : Kˣ →ₜ* Rˣ) {ι : Type} {g : ι → R}
    (h : ∀ (C : Type) [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] (f : R →+* C) (η), Spec f δ η → IsLin p f → ∃ i, f (g i) ≠ 0) :
    Ideal.span (Set.range g) = ⊤ := by_contra fun n => by
  obtain ⟨C, _, _, _, _, f, η, s, l, -, le⟩ := exists_spec δ n
  exact (h C f η s l).elim fun i hi => hi (le (Ideal.subset_span ⟨i, rfl⟩))

theorem BlockBundleRank.off_of_points
    (h : ∀ (C : Type) [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] (f : R →+* C) (η), Spec f δ η → IsLin p f → Off η) : Off δ := by
  constructor <;> refine fun m hm => span_top δ fun C _ _ _ _ f η s l => ?_ <;> simp only [map_sub, s.eq, l _, ← isUnit_iff_ne_zero]
  exacts [avoids_iff.1 ((h C f η s l).1 m hm), avoids_iff.1 ((h C f η s l).2 m hm)]

theorem finite_collisions (δ : Kˣ →ₜ* Rˣ) : {m | (∀ σ, m σ ≤ 0) ∧ ¬ Avoids δ (mono m) ∨ (∀ σ, 0 < m σ) ∧ ¬ Avoids δ (mono m * absK)}.Finite := by
  classical
  have key : ∀ κ u, ¬ Avoids δ κ → ‖κ u‖ ≤ ‖(δ u : R)‖ := fun κ u n => by
    obtain ⟨C, _, _, _, _, f, l, b, le⟩ := exists_point p n
    have := RingHom.mem_ker.1 (le (Ideal.subset_span ⟨u, rfl⟩))
    rw [map_sub, sub_eq_zero, l] at this
    simpa [this] using b (δ u)
  have e : ∀ m : Emb p K → ℤ, ‖mono m (BlockBundleRank.P K)‖ = (p : ℝ) ^ (-∑ σ, m σ) := fun m => by
    rw [← norm_algebraMap' ℂ_[p], ← BlockBundleRank.X_val, BlockBundleRank.X_P, norm_zpow, BlockBundleRank.norm_p, inv_zpow']
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (max ‖(δ (BlockBundleRank.P K) : R)‖ (‖(δ (BlockBundleRank.P K)⁻¹ : R)‖ / ‖absK (BlockBundleRank.P K)⁻¹‖)) (BlockBundleRank.one_lt_p p)
  rw [max_lt_iff, ← zpow_natCast, div_lt_iff₀ (norm_pos_iff.2 (zpow_ne_zero _ (NeZero.ne _)))] at hN
  refine (Set.Finite.pi' fun _ : Emb p K => Set.finite_Icc (-N : ℤ) N).subset ?_
  rintro m (⟨h, n⟩ | ⟨h, n⟩) σ <;> have := h σ
  · have a := (key _ _ n).trans_lt hN.1
    rw [e, zpow_lt_zpow_iff_right₀ (BlockBundleRank.one_lt_p p), ← Finset.sum_neg_distrib] at a
    have := Finset.single_le_sum (fun i _ => neg_nonneg.2 (h i)) (Finset.mem_univ σ)
    constructor <;> omega
  · have a := lt_of_mul_lt_mul_right (((norm_mul _ _).ge.trans (key _ _ n)).trans_lt hN.2) (norm_nonneg _)
    rw [show mono m (BlockBundleRank.P K)⁻¹ = (mono m (BlockBundleRank.P K))⁻¹ by simp [mono], norm_inv, e, zpow_neg, inv_inv, zpow_lt_zpow_iff_right₀ (BlockBundleRank.one_lt_p p)] at a
    have := Finset.single_le_sum (fun i _ => (h i).le) (Finset.mem_univ σ)
    constructor <;> omega

theorem BlockBundleRank.exists_presentsHomology_map (M : Model (ofChar δ)) (h : Spec f δ η) : ∃ κ, PresentsHomology (M.d₀.map f) (M.d₁.map f) κ ∧ ∀ x, M.κ h.over x = κ x.1 :=
  exists_presentsHomology (by rw [← Matrix.map_mul, M.d_d]; simp) _ (M.surj _) (M.κ_eq_zero _)

def BlockBundleRank.kerMap {A B D : Type} [CommRing A] [CommRing B] [CommRing D] {a b : ℕ} (d : Matrix (Fin a) (Fin b) A) (f : A →+* B) (g : B →+* D) :
    LinearMap.ker ((d.map f).map g).mulVecLin ≃ₗ[D] LinearMap.ker (d.map (g.comp f)).mulVecLin := .ofEq _ _ rfl

def BlockBundleRank.mapModel {ρ : ContinuousWeilRep K R Unit} {ρ'} (M : Model ρ) (h : Over f ρ ρ') : Model ρ' where
  a := M.a
  b := M.b
  c := M.c
  d₀ := M.d₀.map f
  d₁ := M.d₁.map f
  e := M.e.map f
  d_d := by rw [← Matrix.map_mul, M.d_d]; simp
  e_e := by rw [← Matrix.map_mul, M.e_e]
  e_d := by rw [← Matrix.map_mul, M.e_d]
  κ k := M.κ (k.comp h) ∘ₗ (kerMap M.d₁ f _).toLinearMap
  surj k := by rw [LinearMap.coe_comp]; exact (M.surj (k.comp h)).comp (kerMap M.d₁ f _).surjective
  κ_eq_zero k x := by rw [LinearMap.comp_apply, M.κ_eq_zero]; rfl
  map_κ a k b e x y t := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply]; exact M.map_κ (a.comp h) k (b.comp h) (congrArg (·.comp f) e) _ _ t
  h0 k := (M.h0 (k.comp h)).map (kerMap M.d₀ f _).trans
  top k := M.top (k.comp h)

include hp

open Classical in
theorem rank_H (δ : Kˣ →ₜ* Cˣ) : Module.rank C (H δ) = (Module.finrank ℚ_[p] K + if Off δ then 0 else 1 : ℕ) := by
  have := BlockBundleRank.finite_H hp δ
  obtain ⟨e, h⟩ := BlockBundleRank.finrank_H hp δ
  rw [← Module.finrank_eq_rank, e, Nat.cast_inj]
  obtain h | h := h <;> simp [BlockBundleRank.h0, Off, h]

theorem BlockBundleRank.model_two (δ : Kˣ →ₜ* Rˣ) : ∃ M : Model (ofChar δ), M.e.trace + M.a + Module.finrank ℚ_[p] K = M.b ∧
    ∃ (γ : inertia K) (Φ : weil K) (I J : Ivl) (h : Fund Φ I J), HerrComplex.Gen γ ∧
      ∀ (g : R) (X : Matrix (Fin M.b) (Fin M.c) R), M.d₁ * X = g • M.e → ∀ y, ∃ x, (HerrComplex.sq (ofChar δ) γ h).d₁ x = g • y := by
  have V : Val K := Classical.ofNonempty
  obtain ⟨γ, hγ⟩ := NormedField.exists_lt_norm (PadicAlgCl p) ‖(δ V.ϖ)⁻¹.1‖
  obtain ⟨g, hg⟩ := (norm_pos_iff.1 ((norm_nonneg _).trans_lt hγ)).isUnit.map (algebraMap _ R)
  obtain ⟨A, _, _, _, _, _, Δ, π, ev, bπ, cπ, cev, hπ, hev, id⟩ := exists_line_le (p := p) δ V.v V.mul V.near ⊤ 1 g (by simp)
  obtain ⟨M, γ₀, Φ, I₀, J, fund, gen, two⟩ := exists_model_two hp (ofChar Δ)
  have sπ : Spec π.toRingHom Δ δ := ⟨IsLin.isHom π.commutes cπ, hπ⟩
  refine ⟨mapModel M sπ.over, ?_, γ₀, Φ, I₀, J, fund, gen, two sπ.over bπ⟩
  clear two
  rw [add_assoc, ← Nat.cast_add]
  refine trace_of_points (Model.e_e _) fun I hI => ?_
  obtain ⟨C, _, _, _, _, f, η, s, l, b, le⟩ := exists_spec δ hI
  refine ⟨C, _, charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) C).injective, f, le, ?_⟩
  change (M.e.map (f.comp π.toRingHom)).rank + (M.a + Module.finrank ℚ_[p] K) = M.b
  have top : ∀ ζ, (M.e.map (f.comp (ev ζ).toRingHom)).rank + (M.a + Module.finrank ℚ_[p] K) = M.b ∧
      (M.e.map (f.comp (ev ζ).toRingHom)).rank + ((1 - M.e).map (f.comp (ev ζ).toRingHom)).rank = M.c := fun ζ => by
    obtain ⟨χ, k⟩ : ∃ χ, Spec (f.comp (ev ζ).toRingHom) Δ χ := ⟨_, (s.hom.spec _).comp ((IsLin.isHom (ev ζ).commutes (cev ζ)).spec Δ)⟩
    have t : BlockBundleRank.Top χ := ⟨_, V.pos, by
      have := (b _).trans_lt hγ
      rw [map_units_inv, norm_inv, inv_lt_iff_one_lt_mul₀' (by simp [s.eq])] at this
      simpa [← k.eq, hev ζ _ V.one, hg, l _, ζ.2.norm_eq_one] using this⟩
    obtain ⟨a1, a2⟩ := count hp M k
    obtain ⟨a3, a4⟩ := line hp χ ⊤ (by simp)
    have := a2 t; have := a4 (.inl t); omega
  have le := @exists_rank_le A C _ _ _ (f.comp π.toRingHom) (fun ζ => f.comp (ev ζ).toRingHom) fun a => (id C ⟨f, l⟩ b a).1
  obtain ⟨x, hx⟩ := le M.e; obtain ⟨y, hy⟩ := le (1 - M.e)
  have := top x; have := top y
  have := (count hp M (s.comp (f := π.toRingHom) ⟨IsLin.isHom π.commutes cπ, hπ⟩)).1; omega

theorem BlockBundleRank.model (δ : Kˣ →ₜ* Rˣ) : ∃ M : Model (ofChar δ), M.e.trace + M.a + Module.finrank ℚ_[p] K = M.b :=
  (model_two hp δ).imp fun _ => And.left

theorem BlockBundleRank.ranks {M : Model (ofChar δ)} (t : M.e.trace + M.a + Module.finrank ℚ_[p] K = M.b) {f : R →+* C} {η} (s : Spec f δ η) :
    (AvoidsH0Collisions η ↔ (M.d₀.map f).rank = Fintype.card (Fin M.a)) ∧ (AvoidsH2Collisions η ↔ (M.e.map f).rank ≤ (M.d₁.map f).rank) := by
  have := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) C).injective
  replace t := congrArg f t
  simp only [map_add, map_natCast, map_trace_idem f M.e_e] at t
  rw [← Nat.cast_add, ← Nat.cast_add, Nat.cast_inj] at t
  have a := (count hp M s).1
  rw [(finrank_H hp η).1, h0] at a
  split_ifs at a with x y y <;> simp only [x, y, true_iff, false_iff, Fintype.card_fin] <;> omega

theorem BlockBundleRank.finrank_off {δ : Kˣ →ₜ* Cˣ} (o : Off δ) : Module.finrank C (H δ) = Fintype.card (Emb p K) := by
  rw [Module.finrank_eq_of_rank_eq (rank_H hp δ), if_pos o, card_emb, add_zero]

theorem exists_model (δ : Kˣ →ₜ* Rˣ) : ∃ M : Model (ofChar δ), M.e.trace + M.a + Module.finrank ℚ_[p] K = M.b ∧
    ∀ (S : Type) [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
      (f : R →+* S) (η), Spec f δ η → IsLin p f →
      (AvoidsH0Collisions η → ∃ X : Matrix (Fin M.a) (Fin M.b) S, X * M.d₀.map f = 1) ∧
      (AvoidsH2Collisions η → ∃ X : Matrix (Fin M.b) (Fin M.c) S, M.d₁.map f * X = M.e.map f) := by
  obtain ⟨M, t⟩ := BlockBundleRank.model hp δ
  refine ⟨M, t, fun S _ _ _ _ _ f η s l => ⟨fun o => ?_, fun o => ?_⟩⟩
  · obtain ⟨X, e⟩ := BlockBundleRank.exists_of_span (BlockBundleRank.exists_cof M.d₀ᵀ) f (BlockBundleRank.span_top η fun C _ _ _ _ x χ k lx =>
      BlockBundleRank.exists_minor (x.comp f) _ ((Matrix.rank_transpose (M.d₀.map (x.comp f))).trans ((BlockBundleRank.ranks hp t (k.comp s)).1.1 (o.map k lx))))
    exact ⟨Xᵀ, by simpa [Matrix.transpose_map] using congrArg Matrix.transpose e⟩
  · obtain ⟨g, g1, g2⟩ := BlockBundleRank.exists_top M.e_e M.e_d
    exact BlockBundleRank.exists_of_span g1 f (BlockBundleRank.span_top η fun C _ _ _ _ x χ k lx => g2 C (x.comp f) ((BlockBundleRank.ranks hp t (k.comp s)).2.1 (o.map k lx)))

theorem BlockBundleRank.split (δ : Kˣ →ₜ* Rˣ) : ∃ (M : Model (ofChar δ)) (κ : _ → H δ), PresentsHomology M.d₀ M.d₁ κ ∧
    (AvoidsH0Collisions δ → ∃ X : Matrix (Fin M.a) (Fin M.b) R, X * M.d₀ = 1) ∧ (AvoidsH2Collisions δ → ∃ π, Proj M.d₁ 1 π) := by
  obtain ⟨M, -, h⟩ := exists_model hp δ
  obtain ⟨κ, P, -⟩ := exists_presentsHomology_map M (.refl δ)
  replace h := h R _ _ (.refl δ) fun _ => rfl
  exact ⟨M, κ, P, h.1, fun o => exists_proj M.e_d (by rw [one_smul]; exact h.2 o)⟩

theorem AvoidsH0Collisions.cob_injective (h : AvoidsH0Collisions δ) : Function.Injective (cob (ofChar δ)) := by
  obtain ⟨M, -, -, a, -⟩ := BlockBundleRank.split hp δ
  obtain ⟨X, e⟩ := a h
  have := Submodule.subsingleton_iff_eq_bot.2 ((Matrix.ker_mulVecLin_eq_bot_iff (M := M.d₀.map (RingHom.id R))).2 fun v h => by simpa [e] using congrArg (X *ᵥ ·) h)
  exact LinearMap.ker_eq_bot.1 (Submodule.subsingleton_iff_eq_bot.1 (M.h0 (.refl _)).some.symm.subsingleton)
theorem AvoidsH2Collisions.finite (h : AvoidsH2Collisions δ) : Module.Finite R (H δ) := by
  obtain ⟨M, κ, P, -, a⟩ := BlockBundleRank.split hp δ
  obtain ⟨π, e⟩ := a h
  exact .of_surjective (Fintype.linearCombination R fun i => κ (π.col i)) fun v => (P.surj v).imp fun x h => (P.sum e h.1).trans (by rw [one_smul, h.2])
theorem Off.projective (h : Off δ) : Module.Projective R (H δ) := by
  obtain ⟨M, κ, P, a, b⟩ := BlockBundleRank.split hp δ
  exact P.projective (b h.2).choose_spec (a h.1).choose_spec

open scoped TensorProduct in
theorem BlockBundleRank.baseChange [Algebra R S] (h : Spec (algebraMap R S) δ η) (o : AvoidsH2Collisions η) : ∃ e : S ⊗[R] H δ ≃ₗ[S] H η, ∀ a x, e (a ⊗ₜ x) = a • h.map x := by
  obtain ⟨M, t⟩ := model hp δ
  obtain ⟨κ, P : PresentsHomology M.d₀ M.d₁ κ, a⟩ := exists_presentsHomology_map M (.refl δ)
  obtain ⟨κ', Q, b⟩ := exists_presentsHomology_map M h
  obtain ⟨g, g1, g2⟩ := exists_top M.e_e M.e_d
  refine P.baseChange Q h.map (fun x hx hy => ?_) (fun i => exists_proj M.e_d (g1 i))
    (span_top η fun C _ _ _ _ x χ k lx => g2 C (x.comp _) ((ranks hp t (k.comp h)).2.1 (o.map k lx)))
  exact (congrArg h.map (a ⟨x, hx⟩)).symm.trans ((M.map_κ (Spec.refl δ).over h.over h.over rfl ⟨x, hx⟩ ⟨_, hy⟩ fun _ => rfl).trans (b _))

theorem Off.basis_of_points (o : Off δ) (x : Emb p K → H δ)
    (h : ∀ (C : Type) [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] (f : R →+* C) (η) (s : Spec f δ η), IsLin p f →
      LinearIndependent C fun σ => s.map (x σ)) : ∃ b : Module.Basis (Emb p K) R (H δ), ⇑b = x := by
  classical
  have := o.2.finite hp; have := o.projective hp
  refine BlockBundleRank.basis_of_points x fun I hI => ?_
  obtain ⟨C, _, _, _, _, f, η, s, l, -, le⟩ := BlockBundleRank.exists_spec δ hI
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra R C, algebraMap R C = f := ⟨f.toAlgebra, rfl⟩
  obtain ⟨e, he⟩ := BlockBundleRank.baseChange hp s (o.2.map s l)
  have : Nonempty (Emb p K) := ⟨K.val⟩
  exact ⟨C, _, _, (basisOfLinearIndependentOfCardEqFinrank (h C _ η s l) (BlockBundleRank.finrank_off hp (o.map s l)).symm).map e.symm, le, by simp [e.symm_apply_eq, he]⟩

theorem Off.nonempty_basis [Finite (MaximalSpectrum R)] (h : Off δ) : Nonempty (Module.Basis (Emb p K) R (H δ)) := by
  have := h.2.finite hp; have := h.projective hp
  refine (Module.nonempty_basis_of_flat_of_finrank_eq R (H δ) _ fun I => ?_).map (·.reindex (Fintype.equivFin _).symm)
  obtain ⟨C, _, _, _, _, f, η, s, l, -, le⟩ := BlockBundleRank.exists_spec δ I.isMaximal.ne_top
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra R C, algebraMap R C = f := ⟨f.toAlgebra, rfl⟩
  obtain ⟨e, -⟩ := BlockBundleRank.baseChange hp s (h.2.map s l)
  exact (BlockBundleRank.finrank_fibre _ le).trans (e.finrank_eq.trans (BlockBundleRank.finrank_off hp (h.map s l)))

open scoped TensorProduct in
theorem Spec.exists_baseChange [Algebra R S] (h : Spec (algebraMap R S) δ η) (l : IsLin p (algebraMap R S)) (o : AvoidsH2Collisions η) :
    ∃ e : S ⊗[R] H δ ≃ₗ[S] H η, ∀ a x, e (a ⊗ₜ x) = a • h.map x := BlockBundleRank.baseChange hp h o
theorem Spec.span_eq_top (h : Spec f δ η) (l : IsLin p f) (o : AvoidsH2Collisions η) : Submodule.span S (Set.range h.map) = ⊤ := by
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra R S, algebraMap R S = f := ⟨f.toAlgebra, rfl⟩
  obtain ⟨e, he⟩ := BlockBundleRank.baseChange hp h o
  refine Submodule.eq_top_iff'.2 (e.surjective.forall.2 fun t => ?_)
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset t
  simp only [map_sum, he]
  exact Submodule.sum_smul_mem _ _ fun x _ => Submodule.subset_span ⟨_, rfl⟩
theorem Spec.exists_basis {ι : Type} (h : Spec f δ η) (l : IsLin p f) (o : AvoidsH2Collisions η) (b : Module.Basis ι R (H δ)) :
    ∃ b' : Module.Basis ι S (H η), ∀ i, b' i = h.map (b i) := by
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra R S, algebraMap R S = f := ⟨f.toAlgebra, rfl⟩
  obtain ⟨e, he⟩ := BlockBundleRank.baseChange hp h o
  exact ⟨(b.baseChange S).map e, by simp [he]⟩

theorem BlockBundleRank.charts (δ : Kˣ →ₜ* Rˣ) : ∃ (ι : Type) (_ : Fintype ι) (g : ι → R) (s : ι → Emb p K → H δ) (d : ι → H δ →ₗ[R] Emb p K → R),
    (∀ i x, g i • x = ∑ σ, d i x σ • s i σ) ∧ ∀ (C : Type) [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] (f : R →+* C) (η) (h : Spec f δ η),
      IsLin p f → (Off η → ∃ i, f (g i) ≠ 0) ∧ ∀ i, f (g i) ≠ 0 → Off η ∧ LinearIndependent C fun σ => h.map (s i σ) := by
  have := Classical.decEq (Emb p K)
  obtain ⟨M, t⟩ := model hp δ
  obtain ⟨κ, P : PresentsHomology M.d₀ M.d₁ κ, -⟩ := exists_presentsHomology_map M (.refl δ)
  obtain ⟨g, g1, g2⟩ := exists_top M.e_e M.e_d
  choose G G1 G2 using fun i => P.charts (Emb p K) (exists_proj M.e_d (g1 i)).choose_spec
  choose dv s d e using G1
  refine ⟨_, ?_, G.uncurry, s.uncurry, d.uncurry, fun i => e i.1 i.2, fun C _ _ _ _ f η h l => ⟨fun o => ?_, fun ⟨i, j⟩ n => ?_⟩⟩
  · infer_instance
  · obtain ⟨i, hi⟩ := g2 C f ((ranks hp t h).2.1 o.2)
    obtain ⟨κ', Q, -⟩ := exists_presentsHomology_map M h
    exact (G2 i C _ f κ' Q hi ((ranks hp t h).1.1 o.1) (finrank_off hp o)).elim fun j h => ⟨(i, j), h⟩
  have o : AvoidsH2Collisions η := (ranks hp t h).2.2 (by
    obtain ⟨Y, e⟩ := exists_of_span g1 f (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) (isUnit_of_dvd_unit (map_dvd f (dv i j)) n.isUnit))
    rw [← e]; exact Matrix.rank_mul_le_left _ _)
  have sp : ⊤ ≤ Submodule.span C (Set.range fun σ => h.map (s i j σ)) := (h.span_eq_top hp l o).ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun x =>
    (Submodule.smul_mem_iff _ n).1 ((Submodule.mem_span_range_iff_exists_fun C).2 ⟨fun σ => f (d i j x σ), by simpa using congrArg h.map (e i j x).symm⟩)))
  have le := finrank_le_of_span_eq_top (top_unique sp)
  have o : Off η := by_contra fun n => by rw [Module.finrank_eq_of_rank_eq (rank_H hp η), if_neg n, card_emb] at le; omega
  exact ⟨o, linearIndependent_of_top_le_span_of_card_eq_finrank sp (finrank_off hp o).symm⟩

theorem exists_charts (δ : Kˣ →ₜ* Rˣ) : ∃ (N : ℕ) (g : Fin N → R) (s : Fin N → Emb p K → H δ) (d : Fin N → H δ →ₗ[R] Emb p K → R),
    (∀ i x, g i • x = ∑ σ, d i x σ • s i σ) ∧
    ∀ (S : Type) [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
      (f : R →+* S) (η) (h : Spec f δ η), IsLin p f → (Off η ↔ Ideal.span (Set.range (f ∘ g)) = ⊤) ∧
      ∀ i, IsUnit (f (g i)) → ∃ b : Module.Basis (Emb p K) S (H η), ∀ σ, b σ = h.map (s i σ) := by
  obtain ⟨ι, _, g, s, d, e, pt⟩ := BlockBundleRank.charts hp δ
  have o := (Fintype.equivFin ι).symm
  refine ⟨_, g ∘ o, s ∘ o, d ∘ o, fun i => e _, fun S _ _ _ _ _ f η h l => ?_⟩
  replace pt := fun (C : Type) [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] (x : S →+* C) χ (k : Spec x η χ) (lx : IsLin p x) =>
    pt C _ χ (k.comp h) fun a => (congrArg x (l a)).trans (lx a)
  have off : Ideal.span (Set.range (f ∘ g ∘ o)) = ⊤ → Off η := fun t => BlockBundleRank.off_of_points fun C _ _ _ _ x χ k lx => by_contra fun n =>
    RingHom.ker_ne_top x (eq_top_mono (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by_contra fun z => n ((pt C x χ k lx).2 (o i) z).1)) t)
  refine ⟨⟨fun a => BlockBundleRank.span_top η fun C _ _ _ _ x χ k lx => o.surjective.exists.1 ((pt C x χ k lx).1 (a.map k lx)), off⟩, fun i u => ?_⟩
  refine ((off (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) u)).basis_of_points hp (fun σ => h.map (s (o i) σ)) fun C _ _ _ _ x χ k lx => ?_).imp fun _ => congrFun
  simp only [k.map_map h (k.comp h) fun _ => rfl]
  exact ((pt C x χ k lx).2 (o i) (u.map x).ne_zero).2

theorem Frame.exists_basis_exp (h : ∀ σ, Pos δ σ) (o : AvoidsH2Collisions δ) (a : ∀ m, Avoids δ (mono m)) :
    ∃ b : Module.Basis (Emb p K) R (H δ), ⇑b = F.exp δ := 
  Off.basis_of_points hp ⟨fun m _ => a m, o⟩ _ fun C _ _ _ _ f η s l => by
    simp only [F.map_exp hp s l (h _)]
    exact linearIndepOn_univ_iff.1 ((F.exp_independent hp (I := .univ) ⟨K.val, trivial⟩ fun σ _ =>
      (h σ).imp fun n e => ⟨e.1, by rw [s.wt_eq l, e.2, map_natCast]⟩).2 fun m _ => (a m).map s l)

theorem Off.bundle (o : Off δ) : BlockBundleRank.Bundle R (H δ) (Fintype.card (Emb p K)) := by
  have := o.2.finite hp; have := o.projective hp
  obtain ⟨N, g, s, d, e, h⟩ := exists_charts hp δ
  refine BlockBundleRank.bundle (g := g) (s := s) ((h R _ _ (.refl δ) fun _ => rfl).1.1 o) (fun i x => ⟨_, e i x⟩) fun I hI => ?_
  obtain ⟨C, _, _, _, _, f, η, s, l, -, le⟩ := BlockBundleRank.exists_spec δ hI
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra R C, algebraMap R C = f := ⟨f.toAlgebra, rfl⟩
  obtain ⟨e, -⟩ := BlockBundleRank.baseChange hp s (o.2.map s l)
  exact ⟨C, _, _, le, e.finrank_eq.trans (BlockBundleRank.finrank_off hp (o.map s l))⟩

omit hp in
theorem BlockBundleRank.shift_map (h : Shift k δ' δ) (s : Spec f δ η) (s' : Spec f δ' η') (l : IsLin p f) : Shift k η' η := fun u => by
  rw [← s.eq, ← s'.eq, h, f.map_mul, l]

open Classical in
theorem BlockBundleRank.step_point {δ δ' : Kˣ →ₜ* Cˣ} (h : Shift (Pi.single σ 1) δ' δ) (o : Off δ) (o' : Off δ') (w : wt δ σ = 0) :
    F.exp δ' σ ≠ 0 ∧ LinearMap.range (F.shift h) ≠ ⊤ := by
  have pos : Pos δ' σ := ⟨1, one_pos, by simp [h.wt_eq, w]⟩
  have np : ¬ Pos δ σ := by rw [pos_iff (n := 0) (by simp [w])]; omega
  have ne := ((F.exp_independent hp (δ := δ') (Set.singleton_nonempty σ) (by rintro _ rfl; exact pos)).2 fun m hm => avoids0.2 fun e => by
    have d := eq_div_of_mul_eq' (shift_iff.1 h).symm
    rw [e, ← X_sub] at d
    refine avoids0.1 (o.1 _ fun τ => ?_) d
    obtain rfl | n := eq_or_ne τ σ
    exacts [not_lt.1 (mt (pos_iff_exponent_pos d).2 np), by simpa [n] using hm τ n]).ne_zero (i := σ) rfl
  have := finite_H hp δ; have := finite_H hp δ'
  refine ⟨ne, fun t => ne (((LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank ((finrank_off hp o').trans (finrank_off hp o).symm)).2 t).le ?_)⟩
  rw [F.ker_shift hp h fun _ _ _ => (eq_or_ne _ _).imp_right Ne.isUnit]
  exact Submodule.subset_span ⟨σ, ⟨pos, np⟩, rfl⟩

open Classical in
theorem BlockBundleRank.step (h : Shift (Pi.single σ 1) δ' δ) (o : Off δ) (o' : Off δ') : HasDet (Emb p K) (F.shift h) (wt δ σ) := by
  obtain ⟨q, ex, t⟩ := BlockBundleRank.exists_expStar F hp h
  choose a y ha hy pt using t
  refine hasDet (o.bundle hp) (o'.bundle hp) q ex a y ha hy fun I hI w => ?_
  obtain ⟨C, _, _, _, _, f, η, s, l, -, le⟩ := exists_spec δ hI
  obtain ⟨η', s'⟩ : ∃ η', Spec f δ' η' := ⟨_, s.hom.spec δ'⟩
  have t := shift_map h s s' l
  replace pt := fun x => pt x C f η η' s s' t l (le w)
  obtain ⟨n1, n2⟩ := step_point F hp t (o.map s l) (o'.map s' l) ((s.wt_eq l σ).trans (le w))
  refine ⟨not_forall.1 fun z => n2 (eq_top_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun x => (pt x).2 (le (z x)))) (s.span_eq_top hp l (o.2.map s l))), fun x a1 m => n1 ?_⟩
  have := (Submodule.smul_le (P := LinearMap.ker s'.map)).2 (fun r hr _ _ => by rw [LinearMap.mem_ker, s'.map.map_smulₛₗ, RingHom.mem_ker.1 (le hr), zero_smul]) m
  rwa [LinearMap.mem_ker, (pt x).1, (RingHom.sub_mem_ker_iff f).1 (le a1), f.map_one, one_smul] at this

open Classical in
theorem Frame.exists_det_shift (h : Shift k δ' δ) (o : Off δ) (o' : Off δ') :
    ∃ e : (H δ [⋀^Emb p K]→ₗ[R] R) ≃ₗ[R] H δ' [⋀^Emb p K]→ₗ[R] R, ∀ v x, v (F.shift h ∘ x) = wtPoly δ k * e v x := by
  change BlockBundleRank.HasDet _ (F.shift h) _
  induction k using WellFoundedLT.induction generalizing δ' with | ind k ih =>
  by_cases! z : ∀ σ, k σ = 0
  · obtain rfl : δ' = δ := DFunLike.ext _ _ fun u => Units.ext (by simpa [z] using h u)
    rw [show wtPoly δ' k = 1 by simp [wtPoly, z]]; exact BlockBundleRank.hasDet_one (F.shift_self h)
  obtain ⟨σ, z⟩ := z
  obtain ⟨j, rfl⟩ : ∃ j : Emb p K → ℕ, k = j + Pi.single σ 1 := le_iff_exists_add'.1 fun τ => by by_cases e : τ = σ <;> simp [e]; omega
  obtain ⟨χ, a⟩ := BlockBundleRank.exists_up δ j
  have b : Shift (Pi.single σ 1) δ' χ := fun u => by rw [h, a]; simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, map_mul, mul_assoc]
  have oχ : Off χ := BlockBundleRank.off_of_points fun C _ _ _ _ f η s l => by
    have a := eq_div_of_mul_eq' (BlockBundleRank.shift_iff.1 (BlockBundleRank.shift_map a (s.hom.spec _) s l)).symm
    have b := BlockBundleRank.shift_iff.1 (BlockBundleRank.shift_map b s (s.hom.spec _) l)
    refine ⟨fun m hm => BlockBundleRank.avoids0.2 fun e => ?_, fun m hm => BlockBundleRank.avoids2.2 fun e => ?_⟩
    · subst e; rw [← BlockBundleRank.X_sub] at a
      exact BlockBundleRank.avoids0.1 (o.1.map (s.hom.spec _) l _ fun τ => by have := hm τ; simp only [Pi.sub_apply]; omega) a
    · subst e; rw [mul_right_comm, ← BlockBundleRank.X_add] at b
      exact BlockBundleRank.avoids2.1 (o'.2.map (s.hom.spec _) l _ fun τ => by have := hm τ; simp only [Pi.add_apply]; omega) b
  rw [show wtPoly δ (j + Pi.single σ 1) = wtPoly δ j * wt χ σ by
    rw [← Fintype.prod_ite_eq' σ (wt χ), wtPoly, wtPoly, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun τ _ => by by_cases e : τ = σ <;> simp [e, Finset.prod_range_succ, a.wt_eq]]
  exact (ih j (Pi.lt_def.2 ⟨le_self_add, σ, by simp⟩) a oχ).comp (BlockBundleRank.step F hp b oχ o') (F.shift_shift a b h)

end ArtinSoluble.L.Blk
