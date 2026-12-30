import Gln.GaussianModel.Cohomology.State.NearlyRegular
import Gln.GaussianModel.Cohomology.State.Window
import Gln.GaussianModel.Cohomology.State.Restriction.Defs

noncomputable section

namespace GaussianCohomology.State
open GaussianFoundations GaussianFoundations.Laurent Formula Angles Window Finset
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)
variable {k R N Λ : Type} [Field k] [OpField R] [Algebra k R] [Ring N] [Norm N] [Neumann N]

section
variable {B : Subring N} {V : Submodule N N} {p q a x y : N} {M : ℝ}

omit [Norm N] [Neumann N] in
theorem mem_iff_mul (h : Presents ⊤ V p q) : x ∈ V ↔ x * q = 0 := by rw [← h.inf_pre]; simp

omit [Norm N] [Neumann N] in
theorem mul_bar (h : Presents ⊤ V p q) (m : a ∈ keeping V) : q * (p * a * q) = a * q := by
  simpa [sub_mul, sub_eq_zero, mul_assoc, eq_comm] using h.mul_eq_zero (m _ (h.sub_mem (u := 1) trivial))

theorem moderate_image (h : Moderate B x y M 0 ⊤ V) (m : a ∈ B) (ka : a ∈ keeping V) (kx : x ∈ keeping V) (ky : y ∈ keeping V) (cx : Commute a x) (cy : Commute a y) :
    Moderate B x y M 0 (V ⊔ N ∙ a) V := fun W d l _ => by
  have e {x} (k : x ∈ keeping V) (c : Commute a x) : exc (img (V ⊔ N ∙ a) x) W = exc (img ⊤ x) (pre W a) := by
    rw [img_sup, relDim_sup, relDim_of_le (((mem_keeping.1 k).trans l).trans le_sup_right), zero_add, ← relDim_img_eq_relDim_pre, img_span, img_img, img_top, c.eq]
  rw [e kx cx, e ky cy]
  exact ⟨(h _ (d.pre m) (fun u m => l (ka u m)) le_top).1, (h W d l le_top).2⟩
end

variable [Algebra k N] [Ring Λ] [Algebra k Λ] [Norm Λ] [Neumann Λ] {r L n : ℕ} {X : RamanujanBound.Variety k} [X.Projective] [X.IsSmooth] {S : X.System (Fin (r + 1))}
  {K : GenericBundleRepresentationTester k R r L} {W : Window X (Ray.Alg S n)} (D : Restricted K W) (P : Pairing k Λ R N) {T : Λ ⊗[k] Ray.Alg S n} {w : ClassSpace X Λ}
  {α : Ray.Alg (coords k (Fin (r + 1))) n →ₗ[k] R}

theorem commute_rep {B : Type} [Ring B] [Algebra k B] {ρ : B →ₐ[k] R} {t : R} (c : ∀ b, Commute t (ρ b)) (T) : Commute (P.right t) (P.rep (.id k Λ) ρ T) :=
  T.inductionOn (fun x b => by rw [P.rep_tmul]; exact (P.commute ..).symm.mul_right ((c b).map _)) fun _ _ a b => by rw [map_add]; exact a.add_right b

theorem trial_diagonal (H : W.Trial T w) {ρ} {t : R} (h : (W.prod W).Regular ρ t) {κ} (e : (W.prod W).cl ρ t = ClassSpace.push ((RamanujanBound.Variety.Map.id X).pair (.id X)) κ) :
    letI v := P.rep (.id k Λ) (ρ.comp includeLeft) T * P.right t
    W.Regular (P.right.comp (ρ.comp includeRight)) v ∧
      W.cl (P.right.comp (ρ.comp includeRight)) v = (2⁻¹ : ℝ) • ClassSpace.map P.right (W.cl (ρ.comp includeRight) t) + ClassSpace.cap P (.id X) w κ := by
  simpa only [e, ← ClassSpace.push_cap, ClassSpace.push_push, RamanujanBound.Variety.Map.fst_pair, RamanujanBound.Variety.Map.snd_pair, ClassSpace.push_id] using Trial.apply H P h

namespace Restricted

abbrev t : R := D.p * (∑ a ∈ Ioc 0 n, K.e a) * D.q
abbrev left : Ray.Alg S n →ₐ[k] R := D.ρ.comp includeLeft
abbrev right : Ray.Alg S n →ₐ[k] R := D.ρ.comp includeRight

theorem formula : IsFormula (ratWords K.S K.z) ⊤ D.V := ⟨.top, D.definable.mono (words_mono (Set.range_subset_iff.2 (lyingAlg k R _).algebraMap_mem)), le_top⟩

theorem hom (tr : Truncates K.e K.x α) (b) : D.p * α b * D.q = D.t * D.right (toAlg S n b) := by
  have : α b * D.q = α 1 * D.q * D.right (toAlg S n b) := by
    refine mem_of_generators ((LinearMap.eqLocus (.mulRight k D.q ∘ₗ α) (.mulLeft k (α 1 * D.q) ∘ₗ (D.right.comp (toAlg S n)).toLinearMap)).toSubalgebra ?_ ?_)
      (fun i m => ?_) (fun s => ?_) b
    · exact (mul_one _).symm.trans (congrArg _ (map_one (D.right.comp (toAlg S n))).symm)
    · intro a b (p : α a * D.q = α 1 * D.q * D.right (toAlg S n a)) (q : α b * D.q = α 1 * D.q * D.right (toAlg S n b))
      change α _ * D.q = α 1 * D.q * D.right (toAlg S n _)
      rw [tr.mul, mul_assoc, q, ← mul_assoc, ← mul_assoc, ← tr.mul, mul_one, p, map_mul, map_mul, mul_assoc]
    · change α _ * D.q = α 1 * D.q * D.right (toAlg S n _)
      rw [tr.map_e m, tr.one, toAlg_e]; exact D.hom_e m
    · change α _ * D.q = α 1 * D.q * D.right (toAlg S n _)
      rw [tr.map_x, tr.one, toAlg_x]; exact D.hom_x s
  simp only [mul_assoc, this, t, tr.one]

theorem exists_formula (H : W.Trial T w) : letI V := along (P.right : R →+* N) D.V
    ∃ U p, IsFormula (words (P.right ∘ K.z) (.range P.left)) U V ∧ Presents U V p (P.right D.q) ∧ Obeys K n (p * P.right · * P.right D.q) ∧
      (∀ B ≥ words (P.right ∘ K.z) (.range P.left), Moderate B (P.right K.pos) (P.right K.neg) 6 0 ⊤ V → Moderate B (P.right K.pos) (P.right K.neg) 6 0 U V) ∧
      ∃ y u, ∀ f, (∀ j, Commute (K.z j) f) → letI μ := P.right (D.p * f * D.q) * P.rep (.id k Λ) D.left T
        y * μ = p * P.right f * P.right D.q ∧ u * (p * P.right f * P.right D.q) = μ := by
  set B := words (P.right ∘ K.z) (.range P.left)
  have sub : ∀ y ∈ words K.z (.range (algebraMap k R)), P.right y ∈ B := words_le (B := B.comap (P.right : R →+* N)) (arrow_mem_words (P.right ∘ K.z) _)
    (Set.forall_mem_range.2 fun c => mem_words ⟨algebraMap k Λ c, by simp⟩)
  have dV := D.definable.along (j := (P.right : R →+* N)) sub
  have pr := D.presents.along (P.right : R →+* N)
  simp only [along_top, RingHom.coe_coe] at pr
  generalize along (P.right : R →+* N) D.V = V at *
  obtain ⟨a, mem, aq⟩ : ∃ a ∈ B, a * P.right D.q = P.right D.q * P.rep (.id k Λ) D.left T := T.inductionOn (fun x b => by
    obtain ⟨y, m, e⟩ := D.word b
    refine ⟨P.left x * P.right y, mul_mem (mem_words ⟨x, rfl⟩) (sub y m), ?_⟩
    rw [mul_assoc, ← map_mul, e, map_mul, (P.commute ..).left_comm, P.rep_tmul]; rfl)
    fun _ _ ⟨a, m, e⟩ ⟨b, m', e'⟩ => ⟨a + b, add_mem m m', by rw [add_mul, e, e', map_add, mul_add]⟩
  have ct {t} (c : ∀ b, Commute t (D.left b)) := commute_rep P c T
  have norm {t} (h : W.Regular D.left t) := (ct h.commute).eq ▸ Trial.norm H P h
  generalize P.rep (.id k Λ) D.left T = τ at *
  have ka : a ∈ keeping V := fun u m => by rw [mem_iff_mul pr] at m ⊢; rw [mul_assoc, aq, ← mul_assoc, m, zero_mul]
  have comm' {f} (m : ∀ j, Commute (K.z j) f) : ∀ b ∈ B, Commute b (P.right f) :=
    commute_words (fun j => (m j).map P.right) (Set.forall_mem_range.2 fun _ => P.commute ..)
  have comm {f} (m : f ∈ homAlg k K.S K.z) := comm' (mem_homAlg.1 m).2
  have fo : IsFormula B (V ⊔ N ∙ a) V := ⟨dV.sup (.span mem), dV, le_sup_left⟩
  obtain ⟨v, ev⟩ : ∃ v, P.right D.p * a * P.right D.q = v := ⟨_, rfl⟩
  obtain ⟨y, vy, yv⟩ : ∃ y, v * y * v = v ∧ y * v * y = y := by
    obtain ⟨y, e⟩ := Neumann.regular v
    exact ⟨y * v * y, by simp only [← mul_assoc, e], by linear_combination (norm := noncomm_ring) y * e * (y * v * y + y)⟩
  have pq : y * (P.right D.p * a) * P.right D.q = y * v := by rw [mul_assoc, ev]
  have pres : Presents (V ⊔ N ∙ a) V (y * (P.right D.p * a)) (P.right D.q) := by
    refine ⟨le_antisymm (sup_le_sup_left ?_ _) (sup_le le_sup_left ?_), pr.kills, by rw [pq, ← mul_assoc, yv]⟩ <;> rw [Submodule.span_singleton_le_iff_mem]
    · exact Submodule.mem_span_singleton.2 ⟨_, mul_assoc ..⟩
    · refine Submodule.mem_sup.2 ⟨_, ?_, _, Submodule.mem_span_singleton.2 ⟨P.right D.q * v, rfl⟩, sub_add_cancel ..⟩
      rw [mem_iff_mul pr, sub_mul, smul_eq_mul, mul_assoc _ (y * _), pq, mul_assoc, ← mul_assoc v, vy, ← ev, mul_bar pr ka, sub_self]
  have ω' (f) (m : ∀ j, Commute (K.z j) f) : y * (P.right (D.p * f * D.q) * τ) = y * (P.right D.p * a) * P.right f * P.right D.q ∧
      v * (y * (P.right D.p * a) * P.right f * P.right D.q) = P.right (D.p * f * D.q) * τ := by
    have e : P.right (D.p * f * D.q) * τ = P.right D.p * (a * P.right f) * P.right D.q := by simp only [map_mul, mul_assoc, ← aq, (comm' m a mem).left_comm]
    have : y * (P.right D.p * a) * P.right f * P.right D.q = y * (P.right (D.p * f * D.q) * τ) := by rw [e]; simp only [mul_assoc]
    rw [this, e, ← pr.mul (fun _ _ => trivial) (dV.keeps (comm' m)), ev, ← mul_assoc v y, ← mul_assoc (v * y), vy]; exact ⟨rfl, rfl⟩
  have ω {f} (m : f ∈ homAlg k K.S K.z) := ω' f (mem_homAlg.1 m).2
  refine ⟨_, _, fo, pres, ⟨by simp [mul_add, add_mul], fun a b => by rw [pres.mul (fo.top.keeps (comm a)) (dV.keeps (comm b)), map_mul], ?_, fun {i} l => ?_⟩,
    fun C le m => moderate_image m (le mem) ka (dV.keeps (comm (pos_mem K))) (dV.keeps (comm (neg_mem K))) (comm (pos_mem K) a mem) (comm (neg_mem K) a mem), y, v, ω'⟩
  · have e {f} (m : f ∈ homAlg k K.S K.z) (h : f ∈ [K.pos, K.neg, K.e 1]) :=
      (le_antisymm ((ω m).1 ▸ Neumann.mul_le_right y _) ((congrArg _ (ω m).2).ge.trans (Neumann.mul_le_right ..))).trans (norm (D.regular h))
    rw [e (e_mem K 1) (by simp), e (pos_mem K) (by simp), e (neg_mem K) (by simp), ← D.norm_add, ← D.cl_add, map_add, map_add]; linarith
  · obtain ⟨c, e⟩ := D.onto l
    refine ⟨fun s => y * P.right (D.p * c s * D.q) * v, ?_⟩
    rw [← (ω (e_mem ..)).1, mul_assoc D.p, ← e]
    simp only [mul_sum, map_sum, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    have m := mul_mem (e_mem K i) (x_mem K s)
    generalize K.e i * K.x s = f at *
    rw [mul_assoc _ v, (ω m).2]
    simp only [map_mul, ← mul_bar pr (dV.keeps (comm m))]; simp only [mul_assoc]

theorem hom_mul (tr : Truncates K.e K.x α) (b) : P.right (D.p * α b * D.q) * P.rep (.id k Λ) D.left T =
    P.rep (.id k Λ) D.left T * P.right D.t * P.right (D.right (toAlg S n b)) := by
  rw [D.hom tr, mul_assoc _ (P.right D.t), ← map_mul]
  exact commute_rep P (ρ := D.left) (fun c => (D.regular₂.commute _).mul_left ((by simp [Commute, SemiconjBy] : Commute (1 ⊗ₜ[k] toAlg S n b) (c ⊗ₜ 1)).map D.ρ)) T

end Restricted
end GaussianCohomology.State
