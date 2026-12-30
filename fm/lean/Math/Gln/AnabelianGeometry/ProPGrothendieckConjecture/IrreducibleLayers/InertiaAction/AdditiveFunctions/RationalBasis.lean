import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Tripod
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearTrace.SeparatingCharacter

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
variable {p : ℕ} [Fact p.Prime]
theorem exists_rational_basis_additive_functions (tr : ProPGrothendieck.IR.J2.TripodTreeStatement) (Y : InertiaTripod p) (N : OpenNormalSubgroup Y.T) : ∃ (m : ℕ) (a b : Fin m → Y.T) (E : Fin m → Y.T → ℚ_[p]), (∀ j, Continuous (E j) ∧ Zn N fun y => algebraMap _ _ (E j y)) ∧
    (∀ k j, E j (a k) - E j (b k) = (1 : Matrix _ _ ℚ_[p]) k j) ∧ ∀ F, Zn N F → ∀ y, F y = ∑ j, algebraMap _ _ (E j y) * (F (a j) - F (b j)) := by
  classical
  have : Finite (Y.T ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  obtain ⟨m, ⟨q⟩⟩ := Finite.exists_equiv_fin (Fin 2 × (Y.T ⧸ N.toSubgroup))
  have em := (algebraMap_isometry ℚ_[p] ℂ_[p]).isClosedEmbedding
  let f : Fin m → Fin 2 → Y.T → ℂ_[p] := fun j i y => if q (i, y) = j then 1 else 0
  have t := fun j => tr p Y N (f j) fun i n o y => by simp only [f, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).2 o, one_mul]
  choose G g1 g2 using fun j => (t j).1.exists
  choose E e using fun j y => (t j).2 _ (g1 j) (g2 j) (algebraMap ℚ_[p] ℂ_[p]).range.toAddSubgroup em.isClosed_range (fun i y => by
    simp only [f]; split_ifs; exacts [⟨1, map_one _⟩, zero_mem _]) y
  refine ⟨m, fun k => (q.symm k).2.out * Y.x (q.symm k).1.castSucc, fun k => (q.symm k).2.out, E, fun j => ⟨em.isEmbedding.continuous_iff.2 ((g1 j).1.congr fun y => (e j y).symm), by simpa only [e] using g1 j⟩,
    fun k j => em.injective (by rw [map_sub, e, e, g2, add_sub_cancel_left, one_apply, apply_ite (algebraMap _ _), map_one, map_zero]; simp [f]), fun F z y => ?_⟩
  have iv : ∀ (i : Fin 2), ∀ n ∈ N, ∀ y, F (n * y * Y.x i.castSucc) - F (n * y) = F (y * Y.x i.castSucc) - F y := fun i n o y => by rw [mul_assoc, z.2.2 n o, z.2.2 n o, add_sub_add_left_eq_sub]
  simp only [e]
  refine congrFun ((tr p Y N _ iv).1.unique (y₂ := fun y => ∑ j, G j y * _) ⟨z, fun i y => (add_sub_cancel _ _).symm⟩ ⟨⟨continuous_finsetSum _ fun j _ => (g1 j).1.mul continuous_const, by simp [(g1 _).2.1],
    fun n o y => by simp only [(g1 _).2.2 n o, add_mul, Finset.sum_add_distrib]⟩, fun i y => ?_⟩) y
  simp only [g2, add_mul, Finset.sum_add_distrib, f, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Equiv.symm_apply_apply]
  obtain ⟨n, o⟩ := QuotientGroup.mk_out_eq_mul N.toSubgroup y
  rw [o, show y * n = y * n * y⁻¹ * y by simp, iv i _ (N.isNormal'.conj_mem _ n.2 y)]
theorem dotProduct_functionalMatrix_mulVec {Γ ι : Type} [Fintype ι] (ξ : (Γ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (ρ : Γ → Matrix ι ι ℚ_[p]) (w v : ι → ℂ_[p]) : w ⬝ᵥ mz ξ ρ *ᵥ v = ξ fun e => w ⬝ᵥ bc (ρ e) *ᵥ v := by
  rw [show (fun e => w ⬝ᵥ bc (ρ e) *ᵥ v) = ∑ k, w k • ∑ j, v j • fun e => algebraMap _ _ (ρ e k j) by ext e; simp [dotProduct, mulVec, mul_comm]]
  simp only [map_sum, map_smul, dotProduct, mulVec, mz, of_apply, smul_eq_mul, mul_comm]
theorem functionalMatrix_mulVec_apply {Γ ι : Type} [Fintype ι] (ξ : (Γ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (ρ : Γ → Matrix ι ι ℚ_[p]) (v : ι → ℂ_[p]) (k : ι) : (mz ξ ρ *ᵥ v) k = ξ fun e => (bc (ρ e) *ᵥ v) k := by
  classical
  simpa only [single_dotProduct, one_mul] using dotProduct_functionalMatrix_mulVec ξ ρ (Pi.single k 1) v
theorem functional_eq_of_eventuallyEq_of_kills_germ_zero {Γ : Type} [Group Γ] [TopologicalSpace Γ] {ξ : (Γ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (z : ∀ f, f =ᶠ[𝓝 1] 0 → ξ f = 0) {f h : Γ → ℂ_[p]} (e : f =ᶠ[𝓝 1] h) : ξ f = ξ h :=
  sub_eq_zero.1 ((map_sub ξ f h).symm.trans (z _ (e.mono fun _ => sub_eq_zero.2)))
theorem auxiliaryStatement_of_hypotheses (k1 : ProPGrothendieck.IR.J2.K1) (k2 : ProPGrothendieck.IR.J2.K2) (tr : ProPGrothendieck.IR.J2.TripodTreeStatement) : ProPGrothendieck.IR.J2.IZ := by
  intro p _ Y δ dz hy N F z zf f0 ev
  have : CompactSpace Y.H := isCompact_iff_compactSpace.1 (Y.H.isClosed_of_isOpen Y.op).isCompact
  have : MeasureValuedCocycles.Pf Y.H := {}
  by_contra! n
  obtain ⟨h, h1, h2, h3, h4⟩ := exists_character_mod_int_ne_one z n
  obtain ⟨ζ, ⟨pz, sz⟩, on⟩ := hy (fun a => h a) ⟨by simp [h2], by simp [h3], fun a b => by simp [h1]⟩
  obtain ⟨m, a, b, E, e1, e2, e3⟩ := exists_rational_basis_additive_functions tr Y N
  let U : Subgroup Y.H := ⟨⟨⟨{e | ∀ y, Y.τ e y * y⁻¹ ∈ N}, fun {c d} u v y => by simpa [mul_assoc] using mul_mem (u (Y.τ d y)) (v y)⟩, fun y => by simp⟩,
    fun {c} u y => by simpa using inv_mem (u (Y.τ c⁻¹ y))⟩
  have u0 : ∀ᶠ e in 𝓝 (1 : Y.H), e ∈ U := (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : Y.H)) (P := fun e y => Y.τ e y * y⁻¹ ∈ N) fun y _ =>
    ((Y.ct.1.mul continuous_snd.inv).tendsto' _ 1 (by simp)).eventually_mem N.toOpenSubgroup.mem_nhds_one).mono fun e o y => o y trivial
  have un : ∀ e ∈ U, ∀ n ∈ N, Y.τ e n ∈ N := fun e u n o => by simpa using mul_mem (u n) o
  have uz : ∀ e ∈ U, ∀ G, Zn N G → Zn N fun y => G (Y.τ e y) := fun e u G g => ⟨g.1.comp (Y.ct.1.comp (continuous_const.prodMk continuous_id)), by simp [g.2.1], fun n o y => by
    simp only [map_mul]; exact g.2.2 _ (un e u n o) _⟩
  have cy : ∀ y, Continuous fun e : Y.H => Y.τ e⁻¹ y := fun y => Y.ct.1.comp (continuous_inv.prodMk continuous_const)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Y.H → Matrix (Fin m) (Fin m) ℚ_[p], ∀ e k j, ρ e k j = E j (Y.τ e⁻¹ (a k)) - E j (Y.τ e⁻¹ (b k)) := ⟨fun e => of _, fun _ _ _ => rfl⟩
  have ky : ∀ G, Zn N G → ∀ e k, (bc (ρ e) *ᵥ fun j => G (a j) - G (b j)) k = G (Y.τ e⁻¹ (a k)) - G (Y.τ e⁻¹ (b k)) := fun G g e k => by
    rw [e3 G g (Y.τ _ _), e3 G g (Y.τ _ (b k)), ← Finset.sum_sub_distrib]
    simp only [mulVec, dotProduct, Matrix.map_apply, hρ, map_sub, sub_mul]
  have gm : IsOpenSubgroupRepresentation ρ := ⟨⟨U, U.isOpen_of_mem_nhds u0⟩, (continuous_matrix fun k j => (((e1 j).1.comp (cy _)).sub ((e1 j).1.comp (cy _))).congr fun e => (hρ e k j).symm).continuousOn,
    Matrix.ext fun k j => by rw [hρ, ← e2]; simp, fun c _ d u => Matrix.ext fun k j => (algebraMap ℚ_[p] ℂ_[p]).injective (by
      rw [hρ, map_sub, _root_.mul_inv_rev, map_mul, MulAut.mul_apply, MulAut.mul_apply, ← ky _ (uz _ (inv_mem u) _ (e1 j).2), mul_apply, map_sum]
      simp only [mulVec, dotProduct, Matrix.map_apply, map_mul, hρ d, map_sub])⟩
  obtain ⟨k, r, A, B, rc, ba, ar⟩ := (k1 p Y.H).2.2.1 m ρ gm
  obtain ⟨v, hv⟩ : ∃ v, v = fun j => F (a j) - F (b j) := ⟨_, rfl⟩
  have na : ∀ ξ : (Y.H → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], (∀ f, f =ᶠ[𝓝 1] 0 → ξ f = 0) → mz ξ r *ᵥ bc A *ᵥ v = bc A *ᵥ mz ξ ρ *ᵥ v := fun ξ o => funext fun i =>
    (functionalMatrix_mulVec_apply ξ _ _ i).trans ((functional_eq_of_eventuallyEq_of_kills_germ_zero o (ar.mono fun e u => by
      change _ = (bc A *ᵥ bc (ρ e) *ᵥ v) i
      simp only [mulVec_mulVec, bc, ← Matrix.map_mul, u.1])).trans (dotProduct_functionalMatrix_mulVec ξ ρ _ v).symm)
  have d1 : mz δ ρ *ᵥ v = z • v := funext fun i => by
    rw [functionalMatrix_mulVec_apply, hv]
    simp only [ky F zf]
    exact (map_sub δ _ _).trans ((congrArg₂ (· - ·) (congrFun ev (a i)) (congrFun ev (b i))).trans (smul_sub z (F (a i)) (F (b i))).symm)
  have d2 := sz k r _ z (bc A *ᵥ v) rc (dz.2.2 _ r rc) (by
    cases k with
    | zero => exact Subsingleton.elim _ _
    | succ k => rw [pow_succ, ← mulVec_mulVec, sub_mulVec, na δ dz.1, d1, mulVec_smul, smul_mulVec, one_mulVec, sub_self, mulVec_zero])
  have b1 : ∀ w, bc B *ᵥ bc A *ᵥ w = w := fun w => by rw [mulVec_mulVec, bc, bc, ← Matrix.map_mul, ba, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  have d3 := congrArg (mz ζ (ρ ·⁻¹) *ᵥ bc B *ᵥ ·) ((na ζ pz.2.1).symm.trans d2)
  simp only [mulVec_smul, b1] at d3
  rw [mulVec_mulVec, mul_eq_one_comm.1 (k2 p Y.H ζ _ ρ pz gm).2.1, one_mulVec] at d3
  have f1 : ∀ n ∈ N, F n = 0 := fun n o => by
    classical
    have := congrArg ((fun j => algebraMap ℚ_[p] ℂ_[p] (E j n)) ⬝ᵥ ·) d3
    have c := on N.toSubgroup ((N : Set Y.T).indicator F) N.isOpen ⟨N.toOpenSubgroup.isClopen.continuous_indicator zf.1, fun y u => Set.indicator_of_notMem u _, fun x (u : x ∈ N) y (w : y ∈ N) => by
      rw [Set.indicator_of_mem (mul_mem u w), Set.indicator_of_mem u, Set.indicator_of_mem w, zf.2.2 x u]⟩ n
    simp only [dotProduct_smul] at this
    rw [dotProduct_functionalMatrix_mulVec, functional_eq_of_eventuallyEq_of_kills_germ_zero pz.2.1 (u0.mono fun e u => ?_), c, Set.indicator_of_mem o, hv, dotProduct, ← e3 F zf, smul_eq_mul, eq_comm, mul_left_eq_self₀] at this
    · exact this.resolve_left fun e => h4 (Units.ext e)
    · simp only [hv, dotProduct, ky F zf, inv_inv]
      rw [Set.indicator_of_mem (un e u n o)]
      exact (e3 _ (uz e u F zf) n).symm
  have o1 := dz.2.1 1 (k1 p Y.H).1.1 1 (k1 p Y.H).1.1
  simp only [mul_one, Pi.one_apply, one_mul, left_eq_add] at o1
  refine f0 ((smul_eq_zero.1 (ev.symm.trans (funext fun y => ?_))).resolve_left (by simpa using n 0))
  refine (functional_eq_of_eventuallyEq_of_kills_germ_zero dz.1 (h := F y • 1) (u0.mono fun e u => ?_)).trans (by simp [o1])
  have := zf.2.2 _ (inv_mem u y) y
  rw [f1 _ (inv_mem u y)] at this
  simpa using this
end ProPGrothendieck.IR.J2
