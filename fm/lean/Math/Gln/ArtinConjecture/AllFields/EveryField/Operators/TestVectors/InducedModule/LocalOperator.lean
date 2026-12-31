import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.LocalGroup
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.VectorIntegral
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op.TestVectors₂
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Tr (off mem_off)
variable {p N : ℕ} [Fact p.Prime] {K R A₀ A B 𝒟 G M : Type} [Field K] [NumberField K] [CommRing R] [CommRing A₀] [CommRing A] [Algebra A₀ A] [Ring B] [Algebra R B]
  [AddCommGroup 𝒟] [Module A₀ 𝒟] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [Module R M] {X : Side p K} {S 𝔲 : Set (Pl K)}
  {L : At N G 𝔲} {J : Subgroup G} {σ H : G → B} {r : Representation A₀ (G × G) 𝒟} {v v' : 𝒟 →+ B}

theorem r_r (a b c d : G) (D) : r (a, b) (r (c, d) D) = r (a * c, b * d) D := by rw [← Module.End.mul_apply, ← map_mul]; rfl

theorem IsForm.comb (h : IsForm r J σ v) (h' : IsForm r J σ v') (a : R) : IsForm r J σ (a • v + v') := fun g m k n D => by
  simp [mul_add, add_mul, h g m k n, h' g m k n]

theorem IsForm.conv (h : IsForm r J σ v) (one : σ 1 = 1) {s : Finset (G ⧸ J)} (hs : ∀ q ∉ s, H q.out⁻¹ = 0)
    (act : ∀ g ∈ J, ∀ h ∈ J, ∀ x, H (g * x * h) = σ h * H x * σ g) (e : ∀ D, v' D = ∑ᶠ q : G ⧸ J, H q.out⁻¹ * v (r (q.out⁻¹, 1) D)) : IsForm r J σ v' := by
  intro g m k n D
  have a (x) : H (x * k) = σ k * H x := by simpa [one] using act 1 J.one_mem k n x
  rw [e D, ← finsum_quotient_out_mul_left (fun x => H x⁻¹ * v (r (x⁻¹, 1) D)) (fun x j m => ?_) k⁻¹]
  · rw [e, finsum_eq_sum_of_eq_zero s (by simp +contextual [hs]), finsum_eq_sum_of_eq_zero s (by simp +contextual [a, hs]), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    conv_rhs => rw [← h g m 1 J.one_mem]
    simp [a, r_r, one, mul_assoc]
  · have a : H (j⁻¹ * x⁻¹) = H x⁻¹ * σ j⁻¹ := by simpa [one] using act _ (inv_mem m) 1 J.one_mem x⁻¹
    conv_rhs => rw [← h 1 J.one_mem _ (inv_mem m)]
    simp [a, r_r, one, mul_assoc]

theorem isSchwartz_mul_left_right {φ : G → M} (s : IsSch .univ φ) (a b : G) : IsSch .univ fun x => φ (a * x * b) :=
  s.precomp ((Homeomorph.mulLeft a).trans (.mulRight b)).isClosedEmbedding

variable (r J σ v) in
structure IsInt (m : 𝒟 → Set G → R) : Prop where
  dist : ∀ D, Kron.IsDist .univ (m D)
  act : ∀ g U D, Kron.IsTest .univ U → m (r g D) U = m D ((g.2 * · * g.1⁻¹) ⁻¹' U)
  sch : IsSch .univ (Set.indicator J σ)
  eq : ∀ D, v D = integ (m D) (Set.indicator J σ)

variable {m : 𝒟 → Set G → R}

theorem IsInt.integ (h : IsInt J σ r v m) {φ : G → M} (s : IsSch .univ φ) (g D) : integ (m (r g D)) φ = integ (m D) fun x => φ (g.2 * x * g.1⁻¹) :=
  integ_congr (μ' := fun U => m D ((g.2 * · * g.1⁻¹) ⁻¹' U)) s fun U t _ => h.act g U D t

theorem IsInt.isForm (h : IsInt J σ r v m) (mul : ∀ g ∈ J, ∀ h ∈ J, σ (g * h) = σ h * σ g) : IsForm r J σ v := fun g a k b D => by
  rw [h.eq, h.eq, h.integ h.sch]
  refine (integ_map (h.dist D) (isSchwartz_mul_left_right h.sch _ _) (LinearMap.mulLeftRight R (σ k, σ g))).symm.trans (congrArg _ (funext fun x => ?_))
  obtain ⟨x, rfl⟩ : ∃ y, x = g * (y * k) := ⟨g⁻¹ * x * k⁻¹, by group⟩
  by_cases c : x ∈ J
  · simp [c, mul_mem a (mul_mem c b), mul g a _ (mul_mem c b), mul x c k b]
  · simp [c, mul_mem_cancel_left a, mul_mem_cancel_right b]

namespace Ind
variable (I : Ind R L J σ) {g h : G} {a : GA K N}

def act (g : G) : Module.End R I.V := I.V.ρ (L.inc g)

@[simp] theorem act_act (w) : I.act g (I.act h w) = I.act (g * h) w := by simp [act]
@[simp] theorem act_one (w) : I.act 1 w = w := by simp [act]
@[simp] theorem β_β (b b' w) : I.β b (I.β b' w) = I.β (b * b') w := (I.mul _ _ _).symm

theorem rho_finsum {ι : Type} (F : ι → I.V) : I.V.ρ a (∑ᶠ i, F i) = ∑ᶠ i, I.V.ρ a (F i) :=
  (I.V.ρ a).toAddMonoidHom.map_finsum_of_injective (I.V.ρ.apply_bijective a).1 F

theorem act_finsum₂ {ι : Type} (F : ι → I.V) : I.act g (∑ᶠ i, F i) = ∑ᶠ i, I.act g (F i) := I.rho_finsum F

theorem β_σ (m : g ∈ J) (n : h ∈ J) (b w) : I.β (σ h * b * σ g) w = I.act h⁻¹ (I.β b (I.act g⁻¹ w)) := by
  rw [I.mul, I.mul, I.left h n, I.right g m]; simp only [β_β, one_mul, mul_one]; rfl

theorem β_act (m : g ∈ J) (w) : I.β 1 (I.act g w) = I.act g (I.β 1 w) := by
  simpa only [inv_inv, act] using (I.right _ (inv_mem m) w).symm.trans (I.left _ (inv_mem m) w)

theorem ρ_β (e : part 𝔲 a = 1) (b w) : I.V.ρ a (I.β b w) = I.β b (I.V.ρ a w) := by
  rw [← part_mul_compl 𝔲 a, e, one_mul, I.away]

theorem ρ_act (e : part 𝔲 a = 1) (w) : I.V.ρ a (I.act g w) = I.act g (I.V.ρ a w) := by
  simp only [act, ← Module.End.mul_apply, ← map_mul, L.comm g e]

theorem fin (w) : ∃ s : Finset (G ⧸ J), ∀ g : G, ↑g ∉ s → ∀ b, I.β b (I.act g⁻¹ w) = 0 := by
  obtain f | f := (support fun q : G ⧸ J => I.act q.out (I.β 1 (I.act q.out⁻¹ w))).finite_or_infinite
  · refine ⟨f.toFinset, fun g n b => ?_⟩
    obtain ⟨j, e⟩ := QuotientGroup.mk_out_eq_mul J g
    rw [f.mem_toFinset, notMem_support, e, ← act_act, ← I.β_act j.2] at n
    simpa using congrArg (fun w => I.β b (I.act g⁻¹ w)) n
  · exact ⟨∅, by simp [(I.sum w).symm.trans (finsum_of_infinite_support f)]⟩

theorem fin' (b : G ⧸ J → B) (w) : (support fun q => I.β (b q) (I.act q.out⁻¹ w)).Finite :=
  let ⟨s, h⟩ := I.fin w; s.finite_toSet.subset (support_subset_iff'.2 fun q n => h _ (by simpa) _)

def tr : (G ⧸ J → B) →ₗ[R] Module.End R I.V := LinearMap.mk₂ R (fun b w => ∑ᶠ q, I.β (b q) (I.act q.out⁻¹ w))
  (fun b b' w => by simpa using finsum_add_distrib (I.fin' b w) (I.fin' b' w)) (fun c b w => by simpa using (smul_finsum' c (I.fin' b w)).symm)
  (fun b w w' => by simpa using finsum_add_distrib (I.fin' b w) (I.fin' b w')) (fun c b w => by simpa using (smul_finsum' c (I.fin' b w)).symm)

theorem tr_apply (b w) : I.tr b w = ∑ᶠ q, I.β (b q) (I.act q.out⁻¹ w) := rfl

theorem map_tr {F : Type} [FunLike F I.V M] [AddMonoidHomClass F I.V M] (φ : F) (b w) : φ (I.tr b w) = ∑ᶠ q, φ (I.β (b q) (I.act q.out⁻¹ w)) := map_finsum φ (I.fin' b w)

theorem β_tr (c b w) : I.β c (I.tr b w) = I.tr (fun q => c * b q) w := by rw [map_tr]; simp [tr_apply]

variable (r v) in
def loc : 𝒟 →+ Module.End R I.V := I.tr.toAddMonoidHom.comp (.mk' (fun D q => v (r (1, q.out⁻¹) D)) fun _ _ => by ext; simp)

theorem loc_eq (D) : I.loc r v D = I.tr fun q => v (r (1, q.out⁻¹) D) := rfl

theorem loc_act (hv : IsForm r J σ v) (m : h ∈ J) (g D w) : I.loc r v (r (h, g) D) (I.act g w) = I.act h (I.loc r v D w) := by
  simp only [loc_eq, tr_apply]
  rw [← finsum_quotient_out_mul_left (fun x => I.β (v (r (1, x⁻¹) D)) (I.act x⁻¹ w)) (fun x j m => ?_) g⁻¹, act_finsum₂]
  · refine finsum_congr fun q => ?_
    conv_rhs => rw [← hv 1 J.one_mem h m, I.β_σ J.one_mem m]
    simp [r_r]
  · conv_rhs => rw [← hv j m 1 J.one_mem, I.β_σ m J.one_mem]
    simp [r_r]

theorem ρ_loc (e : part 𝔲 a = 1) (D w) : I.V.ρ a (I.loc r v D w) = I.loc r v D (I.V.ρ a w) := by
  simp only [loc_eq, tr_apply, rho_finsum, I.ρ_β e, I.ρ_act e]

theorem loc_conv {s : Finset (G ⧸ J)} (hs : ∀ q ∉ s, H q.out⁻¹ = 0) (e : ∀ D, v' D = ∑ᶠ q : G ⧸ J, H q.out⁻¹ * v (r (q.out⁻¹, 1) D)) (D w) :
    I.loc r v' D w = ∑ q ∈ s, I.β (H q.out⁻¹) (I.loc r v (r (q.out⁻¹, 1) D) w) := by
  simp only [loc_eq, β_tr]
  rw [← LinearMap.sum_apply, ← map_sum]
  congr 2; ext q
  rw [e, finsum_eq_sum_of_eq_zero s (by simp +contextual [hs])]; simp [r_r]

theorem loc_int (k : IsInt J σ r v m) (w) : (IsSch .univ fun g => I.β 1 (I.act g⁻¹ w)) ∧ ∀ D, I.loc r v D w = integ (m D) fun g => I.β 1 (I.act g⁻¹ w) := by
  obtain ⟨s, z⟩ := I.fin w
  have sc (q : G ⧸ J) (_ : q ∈ s) := (isSchwartz_mul_left_right k.sch q.out⁻¹ 1⁻¹).comp (I.β.flip (I.act q.out⁻¹ w)) (map_zero _)
  have e (g : G) : I.β 1 (I.act g⁻¹ w) = ∑ q ∈ s, I.β.flip (I.act q.out⁻¹ w) (Set.indicator J σ (q.out⁻¹ * g * 1⁻¹)) := by
    rw [Finset.sum_eq_single (g : G ⧸ J) (fun q _ n => ?_) fun n => z _ (by simpa) _]
    · have m := QuotientGroup.eq.1 (g : G ⧸ J).out_eq'
      rw [inv_one, mul_one, Set.indicator_of_mem m, LinearMap.flip_apply, I.right _ m, ← act]; simp
    · rw [Set.indicator_of_notMem (by simpa [← QuotientGroup.eq]), map_zero]
  rw [funext e]
  refine ⟨.sum sc, fun D => ?_⟩
  rw [integ_sum (k.dist D) sc, loc_eq, tr_apply, finsum_eq_sum_of_eq_zero s fun q n => z _ (by simpa) _]
  exact Finset.sum_congr rfl fun q _ => by rw [integ_map (k.dist D) (isSchwartz_mul_left_right k.sch _ _), k.eq, k.integ k.sch]; rfl

end ArtinAllFields.EF.Op.TestVectors₂.Ind
