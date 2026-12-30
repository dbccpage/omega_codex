import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart12.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsExistence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.GaloisTowers.GaloisActionOnCurveGroup

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Filter Topology Module ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.SenTheoryCharts
open ProPGrothendieck.IR (ContinuousTwistedCocycles continuous_and_cocycle_of_mem_Zc₂)
variable {p : ℕ} [Fact p.Prime]
theorem exists_newForm_eq_sub_conj {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {N : Subgroup Q} {z : Q} (zN : ∀ x, z * x * z⁻¹ ∈ N ↔ x ∈ N) (zp : z ^ p ∈ N) {c : N → ℂ_[p]} (m : c ∈ ContinuousTwistedCocycles (1 : N →* ℂ_[p]))
    (b : ∀ y, c y ∈ (⊥ : IntermediateField ℚ_[p] ℂ_[p])) : ∃ v : NewForms₂ p N z, ∀ y : N, algebraMap _ _ (v.1 y) = c y - c ⟨_, (zN y).2 y.2⟩ := by
  classical
  choose a ha using fun y => IntermediateField.mem_bot.1 (b y)
  obtain ⟨l, l0, l1⟩ : ∃ l : Q → ℚ_[p], (∀ x ∉ N, l x = 0) ∧ ∀ x (h : x ∈ N), algebraMap _ _ (l x) = c ⟨x, h⟩ :=
    ⟨fun x => if h : x ∈ N then a ⟨x, h⟩ else 0, fun x h => dif_neg h, fun x h => (congrArg _ (dif_pos h)).trans (ha _)⟩
  have lc : ContinuousOn l N := continuousOn_iff_continuous_domRestrict.2 ((algebraMap_isometry ℚ_[p] ℂ_[p]).isEmbedding.continuous_iff.2 ((continuous_and_cocycle_of_mem_Zc₂ m).1.congr fun x => (l1 x x.2).symm))
  have la x (h : x ∈ N) y (k : y ∈ N) : l (x * y) = l x + l y := (algebraMap _ ℂ_[p]).injective (by
    rw [map_add, l1 x h, l1 y k, l1 _ (mul_mem h k)]; simpa using (continuous_and_cocycle_of_mem_Zc₂ m).2 ⟨x, h⟩ ⟨y, k⟩)
  refine ⟨⟨fun x => l x - l (z * x * z⁻¹), mem_newForms_iff.2 ⟨lc.sub (lc.comp (by fun_prop) fun x => (zN x).2), fun x h => by simp [l0 x h, l0 _ (mt (zN x).1 h)], fun x h y k => ?_, fun x => ?_⟩⟩,
    fun y => by rw [map_sub, l1 _ y.2, l1]⟩
  · beta_reduce
    rw [la x h y k, show z * (x * y) * z⁻¹ = z * x * z⁻¹ * (z * y * z⁻¹) by group, la _ ((zN x).2 h) _ ((zN y).2 k)]; ring
  refine (Finset.sum_congr rfl fun i _ => by group).trans ((Finset.sum_range_sub' (fun i => l (z ^ i * x * (z ^ i)⁻¹)) p).trans ?_)
  simp only [pow_zero, one_mul, inv_one, mul_one]
  by_cases o : x ∈ N
  · have := la _ (mul_mem (mul_mem zp o) (inv_mem zp)) _ zp
    rw [inv_mul_cancel_right, la _ zp x o] at this
    linear_combination this
  rw [l0 x o, l0 _ (by rwa [N.mul_mem_cancel_right (inv_mem zp), N.mul_mem_cancel_left zp]), sub_zero]
theorem isCutOutOfCurves_of_subsingleton {Γ M : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [Module ℚ_[p] M] [Subsingleton M] (π : Γ →* RingAut (Qb p)) (g : Γ →* End ℚ_[p] M) : IsCutOutOfCurves₂ π g := by
  obtain ⟨X, c, -⟩ := me_holds₃ p
  obtain ⟨a, b, c, d, -⟩ := HyperbolicCurves.isCurve_adjoin_of_transcendental X.dim {c.τ 0} (Set.empty_subset _) (Finset.mem_singleton_self _) c.tr
  exact ⟨X.Ω, _, _, inferInstance, 0, 0, 0, Function.injective_of_subsingleton _, ⟨_, ⟨a, b, c, d, Set.finite_empty⟩, nofun⟩, ⟨∅, .of_forall nofun⟩, fun _ _ _ => ⟨nofun, nofun, nofun⟩⟩
theorem j4_of (mb : Z.MotivesForAllPartsOverLargerConstants) (mq : CutOutDescentToPadics) : J4 := by
  rintro p _ g₀ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 hy rfl lx ι α N z Γ _ _ _ f π g ζ hα o zp fc po pe fN hg fζ πζ
  have hJ y : y ∈ ⋃₀ CuspGroups₄ X.S ↔ y = 1 := by simp [CuspGroups₄]
  have qj {e x y} : G.ActionSendsTo X e x y ↔ y = α e x := ⟨fun h => X.inj (h.trans (hα e x).symm), fun h => h ▸ hα e x⟩
  have qd e : Continuous (α e) ∧ ∀ y, α e y ∈ ⋃₀ CuspGroups₄ X.S ↔ y ∈ ⋃₀ CuspGroups₄ X.S :=
    ⟨(X.j.continuous.isClosedEmbedding X.inj).isInducing.continuous_iff.2 (((X.j.continuous.const_mul e).mul_const e⁻¹).congr fun x => (hα e x).symm), fun y => by rw [hJ, hJ, map_eq_one_iff _ (α e).injective]⟩
  let ψ : N →* ℂ_[p] := 1
  obtain ⟨Θ, c, hΘ, hc, cψ⟩ := CurveTowers.A.exists_action_openSubgroup_preserving_character (⋃₀ CuspGroups₄ X.S) ⟨N, o⟩ ψ
  have cc a : Continuous (c a) := continuous_induced_rng.2 ((((hΘ _).1 a.2).1.1.comp continuous_subtype_val).congr fun y => (hc a y).symm)
  obtain ⟨H, η, -, -, hH, hη, -⟩ := character_part_of_additive_maps_on_ker ψ {x | x.1.1 ∈ ⋃₀ CuspGroups₄ X.S} c cc cψ (fun a x m => show (c a x.1).1 ∈ ⋃₀ CuspGroups₄ X.S from hc a x.1 ▸ (((hΘ _).1 a.2).1.2 _).2 m) (.refl _ _) 1 1 (one_mul _) fun _ => ⟨0, rfl⟩
  let β := α.subgroupComap Θ
  let φ := f.codRestrict (Θ.comap α) fun γ => (hΘ _).2 ⟨qd _, fun x => ⟨⟨_, fN γ x x.2⟩, rfl, rfl⟩⟩
  have W := mb p g₀ 0 K Ω P E X p2 hy lx ι ⟨N, o⟩ ψ (Θ.comap α) H (η.comp β) (IsLocallyConstant.const _) (fun e => (hΘ _).trans (by simp only [qj]; exact and_iff_right (qd e))) hH
    fun e l x y j => hη _ l x y (Subtype.ext ((qj.1 j).trans (hc (β e) _).symm))
  have he γ (l : H) (y : ψ.ker) : (((η.comp β).comp φ) γ l).1 y = l.1 ⟨⟨_, fN γ⁻¹ y.1 y.1.2⟩, rfl⟩ := hη _ l _ y (Subtype.ext (((hc (β (φ γ)) _).trans (show α (f γ) (α (f γ⁻¹) _) = _ by simp)).symm))
  have az (i : ℕ) x : α (f (ζ ^ i)) x = z ^ i * x * (z ^ i)⁻¹ := X.inj (by rw [hα]; simp [fζ])
  have zN x : z * x * z⁻¹ ∈ N ↔ x ∈ N := by
    rw [← pow_one z, ← az, pow_one]; exact ⟨fun h => by simpa using fN ζ⁻¹ _ h, fN _ x⟩
  let R : NewForms₂ p N z →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] H := ⟨⟨fun v => ⟨fun y => algebraMap _ _ (v.1 y.1.1), have a := mem_newForms_iff.1 v.2
    (hH _).2 ⟨⟨(continuous_algebraMap _ _).comp ((a.ho o).1.comp (continuous_subtype_val.comp continuous_subtype_val)), fun x y => (congrArg _ (a.2.2.1 _ x.1.2 _ y.1.2)).trans (map_add ..),
      fun x m => by simpa [(hJ _).1 m] using a.2.2.1 1 (one_mem _) 1 (one_mem _)⟩, fun d x => (congrArg _ (a.cj d.2 _)).trans (one_mul _).symm⟩⟩,
    fun _ _ => Subtype.ext (funext fun _ => map_add ..)⟩, fun _ _ => Subtype.ext (funext fun _ => map_mul ..)⟩
  have hR v (y : ψ.ker) : (R v).1 y = algebraMap _ _ (v.1 y.1.1) := rfl
  clear_value R
  have ex (v : NewForms₂ p N z) (h : ∀ y : ψ.ker, v.1 y.1.1 = 0) : v = 0 := Subtype.ext (funext fun x => (em (x ∈ N)).elim (fun m => h ⟨⟨x, m⟩, rfl⟩) ((mem_newForms_iff.1 v.2).2.1 x))
  by_cases h0 : H = ⊥
  · have : Subsingleton (NewForms₂ p N z) := subsingleton_of_forall_eq 0 fun v => ex v fun y => by simpa [hR] using congrFun (show (R v).1 = 0 from h0.le (R v).2) y
    exact isCutOutOfCurves_of_subsingleton π g
  obtain ⟨Ω', _, _, _, r, C, ε, k, T, inj, W⟩ := W h0
  have mo := W Γ φ π (fc.subtype_mk _) po pe
  rw [show Subfield.closure (Set.range ψ) = ⊥ from le_bot_iff.1 (Subfield.closure_le.2 (by rintro _ ⟨x, rfl⟩; exact one_mem _))] at mo
  generalize (η.comp β).comp φ = ω at he mo
  have hs (i : ℕ) (l : H) (y : ψ.ker) : (ω (ζ ^ i)⁻¹ l).1 y = l.1 ⟨⟨_, az i _ ▸ fN _ y.1 y.1.2⟩, rfl⟩ := (he _ l y).trans (congrArg l.1 (Subtype.ext (Subtype.ext (by simp only [inv_inv, az]))))
  refine mq p Γ _ H Ω' π g ω R ζ r C ε k T mo inj (fun n v li => Fintype.linearIndependent_iff.2 fun a e i => (forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun u => Fintype.linearIndependent_iff.1 li (fun i => u (a i)) (ex _ fun y => ?_) i)
    (fun γ v => Subtype.ext (funext fun y => ?_)) πζ ?_ (le_antisymm (Submodule.span_le.2 ?_) ?_)
  · have := congrArg (fun l : H => u (l.1 y)) e
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, Function.comp_apply, hR, smul_eq_mul, map_sum, mul_comm (a _), ← Algebra.smul_def, map_smul] at this ⊢
    simpa [mul_comm] using this
  · rw [he, hR, hR, ← hg γ v]; simp
  · have : ω (ζ ^ p)⁻¹ = 1 := LinearMap.ext fun l => Subtype.ext (funext fun y => (hs p l y).trans ((((hH _).1 l.2).2 ⟨_, zp⟩ y).trans (one_mul _)))
    rw [← map_pow, ← mul_one (ω _), ← this, ← map_mul, mul_inv_cancel, map_one, this]
  · rintro _ ⟨v, rfl⟩
    have a : ∑ i ∈ Finset.range p, ω (ζ ^ i)⁻¹ (R v) = 0 := Subtype.ext (funext fun y => by
      simp only [Submodule.coe_sum, Finset.sum_apply, hs, hR, ← map_sum, (mem_newForms_iff.1 v.2).2.2.2, map_zero]; rfl)
    have b (i : ℕ) : R v - ω (ζ ^ i)⁻¹ (R v) ∈ (ω ζ - 1).range := by
      induction i with
      | zero => simp
      | succ i ih =>
        convert add_mem ih ⟨ω (ζ ^ (i + 1))⁻¹ (R v), rfl⟩ using 1
        rw [LinearMap.sub_apply, ← End.mul_apply, ← map_mul, show ζ * (ζ ^ (i + 1))⁻¹ = (ζ ^ i)⁻¹ by group, End.one_apply, sub_add_sub_cancel]
    have := sum_mem (t := Finset.range p) fun i _ => b i
    rwa [Finset.sum_sub_distrib, a, sub_zero, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ_[p], Submodule.smul_mem_iff _ (NeZero.ne _)] at this
  rintro _ ⟨w, rfl⟩
  rw [show (ω ζ - 1) w = ω ζ w - ω (ζ ^ 1)⁻¹ (ω ζ w) by rw [← End.mul_apply, ← map_mul]; simp]
  generalize ω ζ w = w
  obtain ⟨S, gn⟩ := G.k1_fg X.S o
  have m := ((hH _).1 w.2).1
  obtain ⟨u, u1, u2⟩ := (Submodule.span_le (p := ((Submodule.span ℂ_[p] (Set.range R)).map H.subtype).comap
    (LinearMap.funLeft ℂ_[p] ℂ_[p] (fun y : ψ.ker => y.1) - LinearMap.funLeft ℂ_[p] ℂ_[p] fun y : ψ.ker => (⟨_, (zN _).2 y.1.2⟩ : N)))).2
    (by exact fun c ⟨a, b⟩ => (exists_newForm_eq_sub_conj zN zp a fun y => (b y).1).elim fun v e => ⟨R v, Submodule.subset_span ⟨v, rfl⟩, funext fun y => (hR v y).trans (e y.1)⟩)
    (G.crossedHom_mem_span_rational_values gn (ψ := ψ) (L := ⊥) (f := fun y => w.1 ⟨y, rfl⟩) (fun _ => one_mem _) (Submodule.subset_span ⟨m.1.comp (continuous_id.subtype_mk _), fun x y => (m.2.1 ⟨x, rfl⟩ ⟨y, rfl⟩).trans (by simp [ψ])⟩))
  refine Set.mem_of_eq_of_mem (Subtype.ext (Eq.trans (funext fun y => ?_) u2.symm)) u1
  exact congrArg (w.1 y - ·) ((hs 1 w y).trans (congrArg w.1 (a₂ := ⟨⟨_, (zN _).2 y.1.2⟩, rfl⟩) (Subtype.ext (Subtype.ext (by simp)))))
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
