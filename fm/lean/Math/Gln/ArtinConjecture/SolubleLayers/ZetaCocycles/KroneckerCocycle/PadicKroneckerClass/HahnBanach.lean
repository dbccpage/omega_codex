import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ComplexMultiplication
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Witt
namespace ArtinSoluble.Z.K.PadicKroneckerClass
open Filter Topology
section
variable {C V V' : Type} [NormedField C] [AddCommGroup V] [Module C V] [AddCommGroup V'] [Module C V']

theorem exists_of_graph (G : Submodule C (V × C)) (h : (0, 1) ∉ G) : ∃ m : V →ₗ[C] C, ∀ v y, (v, y) ∈ G → m v = y := by
  obtain ⟨f, ne, le⟩ := G.exists_le_ker_of_notMem h
  refine ⟨-(f (0, 1))⁻¹ • f ∘ₗ .inl C V C, fun v y k => ?_⟩
  have : f ((v, 0) + y • (0, 1)) = 0 := by simpa using le k
  rw [map_add, map_smul, add_eq_zero_iff_eq_neg] at this
  simp [this, field]

variable [CompleteSpace C] {W : Subring C} [IsPrincipalIdealRing W] (cl : IsClosed (W : Set C)) (le : ∀ x ∈ W, ‖x‖ ≤ 1)
  {π : C} (hπ : π ∈ W) (ne : π ≠ 0) (lt : ‖π‖ < 1)
include cl le hπ ne lt

theorem exists_factor' (f : V →ₗ[C] V') (φ : V →ₗ[C] C) (A : Submodule W V) (B : Submodule W V')
    (h : ∀ a, ∀ w ∈ W, w ≠ 0 → w • a ∈ A → f a ∈ B → φ a ∈ W) :
    ∃ l : V' →+ C, (∀ w ∈ W, ∀ v, l (w • v) = w * l v) ∧ (∀ b ∈ B, l b ∈ W) ∧ ∀ a ∈ A, l (f a) = φ a := by
  obtain ⟨Q, _, _, q, surj, ker⟩ : ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module W Q) (q : C →ₗ[W] Q), Function.Surjective q ∧ ∀ x, q x = 0 ↔ x ∈ W :=
    ⟨_, _, _, Submodule.mkQ ⟨W.toAddSubmonoid, fun a _ h => W.mul_mem a.2 h⟩, Submodule.mkQ_surjective _, fun _ => Submodule.Quotient.mk_eq_zero _⟩
  have baer : Module.Baer W Q := fun I g => by
    obtain ⟨a, rfl⟩ := IsPrincipalIdealRing.principal I
    obtain ⟨y, hy⟩ : ∃ y : Q, a • y = g ⟨a, Submodule.mem_span_singleton_self a⟩ := by
      obtain rfl | n := eq_or_ne a 0
      · exact ⟨0, (smul_zero _).trans g.map_zero.symm⟩
      exact (surj (g _)).elim fun y e => ⟨q (y / a), by rw [← map_smul, Subring.smul_def, smul_eq_mul, mul_div_cancel₀ _ (by simpa), e]⟩
    refine ⟨.toSpanSingleton W Q y, fun x hx => ?_⟩
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul, LinearMap.toSpanSingleton_apply, hy, ← map_smul]; rfl
  obtain ⟨A', hA⟩ : ∃ A' : Submodule W V, ∀ a, a ∈ A' ↔ ∃ w : W, w ≠ 0 ∧ w • a ∈ A := ⟨(Submodule.torsion W _).comap A.mkQ, fun a =>
    ⟨fun ⟨w, e⟩ => ⟨w, nonZeroDivisors.coe_ne_zero w, (Submodule.Quotient.mk_eq_zero _).1 e⟩,
      fun ⟨w, n, e⟩ => ⟨⟨w, mem_nonZeroDivisors_of_ne_zero n⟩, (Submodule.Quotient.mk_eq_zero _).2 e⟩⟩⟩
  obtain ⟨F, FB, FA⟩ : ∃ F : V' →ₗ[W] Q, (∀ b ∈ B, F b = 0) ∧ ∀ a ∈ A', F (f a) = q (φ a) := by
    let u := B.mkQ ∘ₗ f.restrictScalars W ∘ₗ A'.subtype
    obtain ⟨F, e⟩ := baer.extension_property (u.ker.liftQ u le_rfl) (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
      (u.ker.liftQ (q ∘ₗ φ.restrictScalars W ∘ₗ A'.subtype) fun a k => ((hA a).1 a.2).elim fun w m =>
        (ker _).2 (h a w w.2 (by simpa using m.1) m.2 ((Submodule.Quotient.mk_eq_zero _).1 k)))
    exact ⟨F ∘ₗ B.mkQ, fun b k => by simp [(Submodule.Quotient.mk_eq_zero _).2 k], fun a k => congr($e (u.ker.mkQ ⟨a, k⟩))⟩
  have eq : ∀ {x y}, q x = q y ↔ x - y ∈ W := by simp [← ker, sub_eq_zero]
  have near : ∀ {n : ℕ} {x y : C}, q (x / π ^ n) = q (y / π ^ n) → dist x y ≤ ‖π‖ ^ n := fun e => by
    simpa [← sub_div, div_le_one (pow_pos (norm_pos_iff.2 ne) _), dist_eq_norm] using le _ (eq.1 e)
  have : ∀ v, ∃ y, ∀ n : ℕ, q (y / π ^ n) = F ((π ^ n)⁻¹ • v) := fun v => by
    choose y hy using fun n : ℕ => surj (F ((π ^ n)⁻¹ • v))
    have key : ∀ n, ∀ m ≥ n, q (π ^ m * y m / π ^ n) = q (y n) := fun n m k => by
      obtain ⟨j, rfl⟩ := exists_add_of_le k
      have := congr((⟨π ^ j, pow_mem hπ j⟩ : W) • $(hy (n + j)))
      rw [← map_smul, ← map_smul] at this
      simp only [Subring.smul_def, smul_smul, smul_eq_mul] at this
      rw [hy]; convert this using 2
      · rw [pow_add]; field_simp
      · congr 1; rw [pow_add]; field_simp
    obtain ⟨z, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun m => π ^ m * y m) ‖π‖ 1 lt fun n => by
      rw [one_mul]; exact near ((key n n le_rfl).trans (key n _ n.le_succ).symm))
    exact ⟨z, fun n => (eq.2 (cl.mem_of_tendsto ((t.div_const _).sub_const _)
      (eventually_atTop.2 ⟨n, fun m k => eq.1 (key n m k)⟩))).trans (hy n)⟩
  choose l hl using this
  have uniq : ∀ {v y}, (∀ n : ℕ, F ((π ^ n)⁻¹ • v) = q (y / π ^ n)) → l v = y := fun k =>
    dist_le_zero.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt) fun n => near ((hl _ n).trans (k n)))
  refine ⟨.mk' l fun a b => uniq (by simp [add_div, hl]), fun w hw v => uniq fun n => ?_,
    fun b k => by simpa [FB b k, ker] using hl b 0, fun a k => uniq fun n => ?_⟩
  · rw [smul_comm, mul_div_assoc]
    exact (F.map_smul ⟨w, hw⟩ _).trans (hl v n ▸ q.map_smul ⟨w, hw⟩ _).symm
  · rw [← map_smul, FA _ ((hA _).2 ⟨⟨π ^ n, pow_mem hπ n⟩, by simp [ne], by simpa [Subring.smul_def, ne]⟩), map_smul, smul_eq_mul, inv_mul_eq_div]
end

variable {p : ℕ} [Fact p.Prime] {V V' : Type} [AddCommGroup V] [Module ℂ_[p] V] [AddCommGroup V'] [Module ℂ_[p] V'] {x : ℂ_[p]}

theorem witt_closed : IsClosed (Witt p : Set ℂ_[p]) := WittSubring.isClosed
theorem witt_le (h : x ∈ Witt p) : ‖x‖ ≤ 1 := wittSubring_le_integers h
theorem p_lt : ‖(p : ℂ_[p])‖ < 1 := WittSubring.norm_p

theorem exists_factor (f : V →ₗ[ℂ_[p]] V') (φ : V →ₗ[ℂ_[p]] ℂ_[p]) (A : AddSubgroup V) (B : AddSubgroup V')
    (hA : ∀ w ∈ Witt p, ∀ a ∈ A, w • a ∈ A) (hB : ∀ w ∈ Witt p, ∀ a ∈ B, w • a ∈ B)
    (h : ∀ a, ∀ w ∈ Witt p, w ≠ 0 → w • a ∈ A → f a ∈ B → φ (w • a) ∈ Witt p ∧ ‖φ (w • a)‖ ≤ ‖w‖) :
    ∃ l : V' →+ ℂ_[p], (∀ w ∈ Witt p, ∀ v, l (w • v) = w * l v) ∧ (∀ b ∈ B, l b ∈ Witt p) ∧ ∀ a ∈ A, l (f a) = φ a := by
  refine exists_factor' (W := WittSubring p) witt_closed (fun _ => witt_le) (natCast_mem _ p) (NeZero.ne _) p_lt f φ
    ⟨A.toAddSubmonoid, fun w a => hA w w.2 a⟩ ⟨B.toAddSubmonoid, fun w a => hB w w.2 a⟩ fun a w hw ne ha hb => ?_
  obtain ⟨F, -, le, mem⟩ := WittSubring.exists_field (p := p)
  have := h a w hw ne ha hb
  exact mem _ (by simpa [ne] using F.div_mem (le this.1) (le hw)) (by simpa [ne] using this.2)

theorem exists_sep (ne : x ≠ 0) : ∃ l : ℂ_[p] →+ ℂ_[p], (∀ w ∈ Witt p, ∀ v, l (w * v) = w * l v) ∧
    (∀ v, ∃ w ∈ Witt p, w ≠ 0 ∧ w * l v ∈ Witt p) ∧ (∀ v, ‖v‖ < ‖x‖ → l v ∈ Witt p) ∧ l x ∉ Witt p := by
  have p0 := NeZero.ne (p : ℂ_[p])
  obtain ⟨B, hB⟩ : ∃ B : AddSubgroup ℂ_[p], ∀ v, v ∈ B ↔ ‖v‖ < ‖x‖ :=
    ⟨(IsUltrametricDist.ball_openAddSubgroup ℂ_[p] (norm_pos_iff.2 ne)).1, fun _ => mem_ball_zero_iff⟩
  obtain ⟨l, lin, mem, e⟩ := exists_factor (.mulRight ℂ_[p] x) (.mulLeft ℂ_[p] (p : ℂ_[p])⁻¹) (Witt p).toAddSubgroup B
    (fun _ a _ => (Witt p).mul_mem a) (fun w hw a => by
      rw [hB, hB, norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) (witt_le hw)).trans_lt) fun a w hw n ha hb => by
    obtain ⟨F, -, le, mem⟩ := WittSubring.exists_field (p := p)
    have lt : ‖a‖ < 1 := by simpa [hB, ne] using hb
    obtain ⟨b, e⟩ := (WittSubring.dvd_iff (x := ⟨a, mem _ (by simpa [n] using F.div_mem (le ha) (le hw)) lt.le⟩)).2 lt
    rw [map_smul, LinearMap.mulLeft_apply, show a = p * b from congr($e.1), inv_mul_cancel_left₀ p0, norm_smul]
    exact ⟨mul_mem hw b.2, mul_le_of_le_one_right (norm_nonneg _) (witt_le b.2)⟩
  simp only [hB] at mem
  refine ⟨l, lin, fun v => ?_, mem, fun h => (p_lt (p := p)).not_ge ?_⟩
  · obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one p_lt).mul_const v).norm.eventually_lt_const (u := ‖x‖) (by simpa)).exists
    have m := pow_mem (natCast_mem (Witt p) p) n
    exact ⟨_, m, pow_ne_zero n p0, lin _ m v ▸ mem _ hn⟩
  · have := witt_le h
    rwa [show l x = (p : ℂ_[p])⁻¹ by simpa using e 1 (Witt p).one_mem, norm_inv, inv_le_one₀ (norm_pos_iff.2 p0)] at this

theorem norm_le_of_forall {r : ℝ} (hr : 0 ≤ r) (h : ∀ a : ℂ_[p], r ≤ ‖a‖ → ‖x‖ ≤ ‖a‖) : ‖x‖ ≤ r := by
  by_contra! lt
  have pos := hr.trans_lt lt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (NeZero.ne (p : ℂ_[p]))) ((div_lt_one pos).2 lt)
  have l := p_lt (p := p)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) (n := n) (Nat.pos_of_ne_zero fun e => by rw [e] at hn; linarith)
  rw [← ha, norm_pow] at hn l
  have := h (a * x) (by rw [norm_mul, ← div_le_iff₀ pos]; exact (lt_of_pow_lt_pow_left₀ n (norm_nonneg _) hn).le)
  rw [norm_mul, le_mul_iff_one_le_left pos] at this
  exact l.not_ge (one_le_pow₀ this)

end ArtinSoluble.Z.K.PadicKroneckerClass
