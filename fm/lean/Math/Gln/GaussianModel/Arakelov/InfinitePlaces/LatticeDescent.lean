import Gln.GaussianModel.Arakelov.InfinitePlaces.PlaceSymmetries

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Arch
open Filter Topology QuaternionForms MulOpposite Matrix GaussianFoundations.Laurent
open GaussianVarieties (Qbar)
open scoped GaussianCohomology
open GaussianCohomology (mrank)
open Arakelov.Transfer (size sizes gap)
open Arakelov.Eigen (im ops IsSub)
open Fintype (card)
open scoped Kronecker ENNReal
variable {F K E J I I' I'' α ν : Type} [OpField F] [VField E] [Algebra Qbar ℂ] [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] [Fintype I''] [DecidableEq I''] [Fintype ν] [DecidableEq ν]
  {κ : J → Type} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)] {s t ε : ℝ}

section
variable [Ring K]

def block {j} (r : K →+* Matrix (κ j) (κ j) Eᵐᵒᵖ) (y : Matrix I I' K) := (comp _ _ _ _ _ (y.map r)).vecMulLinear

theorem block_mul {j} (r : K →+* Matrix (κ j) (κ j) Eᵐᵒᵖ) (y : Matrix I I' K) (z : Matrix I' I'' K) : block r (y * z) = block r z ∘ₗ block r y :=
  LinearMap.ext fun x => ((vecMul_vecMul ..).trans (congrArg (x ᵥ* ·) (by ext; simp [mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]))).symm
theorem block_sub {j} (r : K →+* Matrix (κ j) (κ j) Eᵐᵒᵖ) (y z : Matrix I I' K) : block r (y - z) = block r y - block r z :=
  LinearMap.ext fun _ => .trans (congrArg (_ ᵥ* ·) (by ext; simp)) (vecMul_sub ..)

variable [Norm K] [GaussianCohomology.Neumann K] (ℱ : Filter (∀ j, K →+* Matrix (κ j) (κ j) Eᵐᵒᵖ))

def Maps (f : ∀ j, (I × κ j → Eᵐᵒᵖ) →ₗ[Eᵐᵒᵖ] I' × κ j → Eᵐᵒᵖ) : Prop := ∃ x : Matrix I I' (ops ℱ), ∀ j, block ((Pi.evalRingHom _ j).comp (ops ℱ).subtype) x = f j

def Has (Y : ∀ j, Submodule Eᵐᵒᵖ (I × κ j → Eᵐᵒᵖ)) : Prop := ∀ ε > 0, ∀ᶠ r in ℱ, ∃ y : Matrix I I K, ∀ j, gap size (Y j) (block (r j) y).range ≤ ε

variable (I) in
def lift (r : ∀ j, K →+* Matrix (κ j) (κ j) Eᵐᵒᵖ) (j) := (compRingEquiv I ..).toRingHom.comp (r j).mapMatrix

variable {ℱ} {f f' : ∀ j, (I × κ j → Eᵐᵒᵖ) →ₗ[Eᵐᵒᵖ] I' × κ j → Eᵐᵒᵖ} {Y Z : ∀ j, Submodule Eᵐᵒᵖ (I × κ j → Eᵐᵒᵖ)}

theorem Maps.comp {g : ∀ j, _ →ₗ[Eᵐᵒᵖ] I'' × κ j → Eᵐᵒᵖ} : Maps ℱ g → Maps ℱ f → Maps ℱ fun j => g j ∘ₗ f j | ⟨x, a⟩, ⟨y, b⟩ => ⟨y * x, fun j => (block_mul ..).trans congr($(a j) ∘ₗ $(b j))⟩
theorem Maps.sub : Maps ℱ f → Maps ℱ f' → Maps ℱ fun j => f j - f' j | ⟨x, a⟩, ⟨y, b⟩ => ⟨x - y, fun j => (block_sub ..).trans congr($(a j) - $(b j))⟩
theorem Maps.of_blocks (x : Matrix I I' (ops ℱ)) (h : ∀ j v b k, f j v (b, k) = ∑ a, (Function.curry v a ᵥ* (x a b).1 j) k) : Maps ℱ f :=
  ⟨x, fun _ => LinearMap.ext fun _ => funext fun _ => (Fintype.sum_prod_type _).trans (h ..).symm⟩
theorem Maps.pull (e : I' → I) : Maps ℱ fun _ => LinearMap.funLeft _ _ (Prod.map e id) :=
  .of_blocks (of fun a b => if a = e b then 1 else 0) fun _ _ b _ => by rw [Fintype.sum_eq_single (e b)] <;> simp +contextual

theorem Maps.near [Finite J] (h : Maps ℱ f) (pos : 0 < ε) : ∀ᶠ r in ℱ, ∃ y : Matrix I I' K, ∀ j, GaussianCohomology.linearMapRealRank (f j - block (r j) y) ≤ ε := by
  obtain ⟨⟨x, e⟩, δ, p, small⟩ := And.intro h (eventually_mem_nhdsWithin.and (eventually_all.2 fun j => GaussianVarieties.Transfer.Setup.small pos (card (I × κ j) * card (I' × κ j)))).exists
  filter_upwards [eventually_all.2 fun a => eventually_all.2 fun b => (x a b).2 δ p] with r h
  choose y h using h
  refine ⟨y, fun j => le_trans (b := mrank (Matrix.comp _ _ _ _ _ (of fun a b => (x a b).1 j - r j (y a b)))) (congrArg _ (LinearMap.ext fun _ => e j ▸ vecMul_sub ..)).ge ?_⟩
  grw [GaussianCohomology.mrank_le_sum, Finset.sum_le_sum fun a _ => Finset.sum_le_sum (g := fun _ => δ) fun b _ => by exact (GaussianCohomology.norm_le_mrank _ a.2 b.2).trans (h a.1 b.1 j), ← small j]; simp [mul_assoc]

theorem Has.limit (h : ∀ ε > 0, ∀ᶠ r in ℱ, ∃ y : Matrix I' I K, ∀ j, gap size (Y j) (block (r j) y).range ≤ ε) : Has ℱ Y := fun ε p => (h ε p).mono fun r ⟨y, h⟩ =>
  have ⟨z, e⟩ := GaussianCohomology.exists_quasi_matrix y
  ⟨z * y, fun j => le_of_eq_of_le (congrArg _ (le_antisymm (block_mul (r j) z y ▸ LinearMap.range_comp_le_range ..)
    (by conv_lhs => rw [← e, Matrix.mul_assoc, block_mul]
        exact LinearMap.range_comp_le_range ..))) (h j)⟩

theorem Has.map [Finite J] (h : Has ℱ Y) (k : Maps ℱ f) : Has ℱ fun j => (Y j).map (f j) := .limit fun ε p =>
  ((h (ε / 3) (by positivity)).and (k.near (ε := ε / 3) (by positivity))).mono fun r ⟨⟨y, h⟩, z, k⟩ => ⟨y * z, fun j => by grw [block_mul, LinearMap.range_comp, Eigen.gap_map, h, k]; linarith⟩

theorem Has.of (h : Nonempty I → IsSub (ℱ.map (lift I)) Y) : Has ℱ Y := (isEmpty_or_nonempty I).elim
  (fun _ _ p => .of_forall fun r => ⟨0, fun j => by simp [Subsingleton.elim (Y j) (block (r j) (0 : Matrix I I K)).range, gap, two_mul, p.le]⟩) h

theorem Has.top : Has (I := I) ℱ fun _ => ⊤ := .of fun _ => .top
theorem Has.inf (h : Has ℱ Y) (k : Has ℱ Z) : Has ℱ fun j => Y j ⊓ Z j := .of fun _ => .inf h k
theorem Has.iInf [Fintype α] {Y : α → ∀ j, Submodule Eᵐᵒᵖ (I × κ j → Eᵐᵒᵖ)} (h : ∀ a, Has ℱ (Y a)) : Has ℱ fun j => ⨅ a, Y a j := by
  simpa [Finset.inf_univ_eq_iInf, ← iInf_apply] using Finset.inf_induction (s := .univ) (p := Has ℱ) .top (fun _ a _ => a.inf) fun a _ => h a

theorem Maps.ker [Finite J] (h : Maps ℱ f) : Has ℱ (f · |>.ker) := fun ε p => (h.near (half_pos p)).mono fun r ⟨y, h⟩ =>
  have ⟨z, e⟩ := GaussianCohomology.exists_quasi_matrix y
  ⟨1 - y * z, fun j => by
    grw [show (block (r j) (1 - y * z)).range = (block (r j) y).ker from le_antisymm (LinearMap.range_le_ker_iff.2 (by rw [← block_mul, Matrix.sub_mul, e, Matrix.one_mul, block_sub, sub_self]))
      fun x (m : _ = _) => ⟨x, by simp [block_sub, block_mul, m]; simp [block, show Matrix.comp I I (κ j) (κ j) Eᵐᵒᵖ 1 = 1 from (compRingEquiv I (κ j) Eᵐᵒᵖ).map_one]⟩, Eigen.gap_ker, h]; linarith⟩

theorem Has.comap [Finite J] {Y} (h : Has ℱ Y) (k : Maps ℱ f) : Has ℱ fun j => (Y j).comap (f j) := by
  have right := Maps.pull (ℱ := ℱ) (Sum.inr (α := I) (β := I'))
  have put (T : Type) [Fintype T] [DecidableEq T] (e : I ⊕ I' → Option T) : Maps ℱ fun j => .pi fun p : _ × κ j => (e p.1).elim 0 (.proj ⟨·, p.2⟩) :=
    .of_blocks (.of fun a b => if e b = some a then 1 else 0) fun _ _ b _ => by
      rcases h : e b with _ | a; simp [h]
      rw [Fintype.sum_eq_single a] <;> simp +contextual [h, eq_comm (a := a)]
  have both : Has ℱ _ := .of fun _ => .sup (Has.top.map (put I Sum.getLeft?)) (h.map (put I' Sum.getRight?))
  convert (both.inf ((k.comp (.pull .inl)).sub right).ker).map (.pull .inl) with j
  refine le_antisymm (fun x m => ⟨_, ⟨Submodule.add_mem_sup ⟨x, trivial, rfl⟩ ⟨_, m, rfl⟩, by simp [LinearMap.funLeft, Function.comp_def]⟩, by ext; simp⟩) ?_
  rintro _ ⟨_, ⟨m, z⟩, rfl⟩
  obtain ⟨_, ⟨x, -, rfl⟩, _, ⟨y, n, rfl⟩, rfl⟩ := Submodule.mem_sup.1 m
  simp [LinearMap.funLeft, Function.comp_def, sub_eq_zero] at z ⊢; exact z ▸ n

variable (ℱ) in
def Shadow (X : ∀ j, Submodule (𝒪 E)ᵐᵒᵖ (I × κ j → Eᵐᵒᵖ)) : Prop := ∃ (I' : Type) (_ : Fintype I') (_ : DecidableEq I') (A : Set I') (Y : _) (f : _),
  Has (I := I') ℱ Y ∧ Maps ℱ f ∧ ∀ j, (whole (Y j) (Prod.fst ⁻¹' A)).map ((f j).restrictScalars _) = X j

namespace Shadow
variable [Finite J] {X X' : ∀ j, Submodule (𝒪 E)ᵐᵒᵖ (I × κ j → Eᵐᵒᵖ)}

theorem of_eq (h : Shadow ℱ X) (e : ∀ j, X j = X' j) : Shadow ℱ X' := funext e ▸ h
theorem of (h : Has ℱ Y) (A) : Shadow ℱ fun j => whole (Y j) (Prod.fst ⁻¹' A) := ⟨I, _, ‹_›, A, Y, _, h, .pull id, fun _ => Submodule.map_id _⟩
theorem space (h : Has ℱ Y) : Shadow ℱ (Y · |>.restrictScalars _) := (of h ∅).of_eq fun _ => inf_eq_left.2 fun _ _ => nofun
theorem map (k : Maps ℱ f) : Shadow ℱ X → Shadow ℱ fun j => (X j).map ((f j).restrictScalars _)
  | ⟨_, _, _, A, Y, _, a, b, e⟩ => ⟨_, _, ‹_›, A, Y, _, a, k.comp b, fun j => by simp only [← e, ← Submodule.map_comp]; rfl⟩

set_option maxHeartbeats 500000 in
theorem iInf [Fintype α] {X : α → ∀ j, Submodule (𝒪 E)ᵐᵒᵖ (I' × κ j → Eᵐᵒᵖ)} {f : α → ∀ j, (I × κ j → Eᵐᵒᵖ) →ₗ[Eᵐᵒᵖ] I' × κ j → Eᵐᵒᵖ} (h : ∀ a, Shadow ℱ (X a)) (k : ∀ a, Maps ℱ (f a)) :
    Shadow ℱ fun j => ⨅ a, (X a j).comap ((f a j).restrictScalars _) := by
  classical
  choose T _ _ A Y g has maps e using h
  have part (a) := Maps.pull (ℱ := ℱ) fun t => (.inr ⟨a, t⟩ : I ⊕ Σ a, T a)
  have left (a) := (k a).comp (Maps.pull (Sum.inl (α := I) (β := Σ a, T a)))
  have right (a) := (maps a).comp (part a)
  have both (a) := ((has a).comap (part a)).inf (((right a).sub (left a)).ker :)
  have := Has.iInf both
  refine ⟨I ⊕ Σ a, T a, _, inferInstance, {p | p.elim ⊥ fun t => t.2 ∈ A t.1}, _, _, this, .pull .inl, fun j => ?_⟩
  ext x; simp only [← e, Submodule.mem_map, Submodule.mem_inf, Submodule.restrictScalars_mem, Submodule.mem_iInf, Submodule.mem_comap]
  refine ⟨fun ⟨y, m, e⟩ a => ⟨_, ⟨(m.1 a).1, fun p => m.2 (.inr ⟨a, p.1⟩, p.2)⟩, e ▸ sub_eq_zero.1 (m.1 a).2⟩, fun h => ?_⟩
  choose y m e using h
  exact ⟨fun p => p.1.elim (x ⟨·, p.2⟩) fun t : Σ a, T a => y t.1 (t.2, p.2), ⟨fun a => ⟨(m a).1, sub_eq_zero.2 (e a)⟩, fun | (.inr t, k), i => (m t.1).2 (t.2, k) i⟩, rfl⟩

theorem inf (h : Shadow ℱ X) (k : Shadow ℱ X') : Shadow ℱ fun j => X j ⊓ X' j :=
  (iInf (X := (cond · X X')) (Bool.forall_bool.2 ⟨k, h⟩) fun _ => .pull id).of_eq fun _ => iInf_bool_eq

theorem iSup [Fintype α] {X : α → ∀ j, Submodule (𝒪 E)ᵐᵒᵖ (I × κ j → Eᵐᵒᵖ)} (h : ∀ a, Shadow ℱ (X a)) : Shadow ℱ fun j => ⨆ a, X a j := by
  classical
  refine ((iInf h fun a => .pull (Prod.mk a)).map (f := fun _ => ∑ a, .funLeft _ _ (Prod.map (Prod.mk a) id)) (.of_blocks (.of fun a b => if a.2 = b then 1 else 0) fun _ _ b _ => ?_)).of_eq fun j => le_antisymm ?_ ?_
  · simp only [LinearMap.sum_apply, Finset.sum_apply, Fintype.sum_prod_type]; congr! 1; rw [Fintype.sum_eq_single b] <;> simp +contextual
  · rintro _ ⟨x, m, rfl⟩; simpa using Submodule.sum_mem_iSup fun a => Submodule.mem_comap.1 ((Submodule.mem_iInf _).1 m a)
  refine iSup_le fun a x m => ⟨fun p => (Pi.single a x : α → _) p.1.1 (p.1.2, p.2), (Submodule.mem_iInf _).2 fun b => show (Pi.single a x : α → _) b ∈ X b j from ?_, (LinearMap.sum_apply ..).trans (Fintype.sum_pi_single' a x)⟩
  obtain rfl | n := eq_or_ne b a <;> simp [*]

theorem sup (h : Shadow ℱ X) (k : Shadow ℱ X') : Shadow ℱ fun j => X j ⊔ X' j := (iSup (X := (cond · X X')) (Bool.forall_bool.2 ⟨k, h⟩)).of_eq fun _ => iSup_bool_eq

end Shadow
end

theorem le_of_small {a b c : ℝ≥0∞} (fin : c ≠ ∞) (h : ∀ ε > 0, a ≤ b + .ofReal ε * c) : a ≤ b := ENNReal.le_of_forall_pos_le_add fun _ p _ =>
  have ⟨ε, q, l⟩ := ENNReal.exists_nnreal_pos_mul_lt fin (ENNReal.coe_pos.2 p).ne'; (h ε q).trans (by grw [ENNReal.ofReal_coe_nnreal, l])

variable {R : Type} [OpField R] [Algebra Qbar F] [Algebra Qbar R] {γ : GaussianVarieties.Germs F R} {τ : Maass.Scale} [Current.Divisible τ] {𝔓 : Current.Infinite τ γ E}

theorem ball_eq [Fintype α] (𝔓 : Current.Infinite τ γ E) (p : 0 ≤ t) : mulϖ t (ball .univ 0) = ball (E := E) (ι := α) .univ t := (mulϖ_ball le_rfl).antisymm fun x m =>
  mem_mulϖ.2 ⟨.mk _ ((EReal.coe_le_coe p).trans (𝔓.within t).le), (𝔓.within t).le, (𝔓.within t).unit, op (Ring.inverse (𝔓.power t)) • x, fun i _ => le_v_times (m i trivial) (𝔓.within t).inv,
    funext fun _ => unop_injective (Ring.inverse_mul_cancel_right _ _ (𝔓.within t).unit)⟩

variable [Finite J] [Nonempty ν] {𝕊 : PlaceSymmetryFamily 𝔓 J} {𝔉 : Fall 𝕊.emb ν κ} (j k : J)

set_option maxHeartbeats 400000 in
theorem Has.level_le {Y} (h : Has (I := I) 𝔉.ℱ Y) (A t) :
    𝕊.q k * card (κ k) * level (Y j) (Prod.fst ⁻¹' A) (𝕊.q j * t) ≤ 𝕊.q j * card (κ j) * level (Y k) (Prod.fst ⁻¹' A) (𝕊.q k * t) := by
  let c (j) := 2 * card (I × ν × κ j) + ENNReal.ofReal (𝕊.q j * t) * .ofReal (2 + 2 * card I)
  refine le_of_small (c := 𝕊.q k * card (κ k) * c j + 𝕊.q j * card (κ j) * c k) (by unfold c; finiteness) fun ε p => ?_
  have := 𝔉.neBot
  obtain ⟨r, ⟨y, close⟩, near⟩ := ((h ε p).and (𝔉.near ε p)).exists
  obtain ⟨x, same⟩ := 𝕊.same (comp _ _ _ _ _ y) (Prod.fst ⁻¹' A) t
  have both (j) : level (Y j) (Prod.fst ⁻¹' A) (𝕊.q j * t) ≤ card (κ j) * (𝕊.q j * x) + .ofReal ε * c j ∧ card (κ j) * (𝕊.q j * x) ≤ level (Y j) (Prod.fst ⁻¹' A) (𝕊.q j * t) + .ofReal ε * c j := by
    obtain ⟨X, a, b, e⟩ := near j
    rw [← same, ← level_copies, show ENNReal.ofReal ε * c j = 2 * (.ofReal ε * card (I × ν × κ j)) + .ofReal (𝕊.q j * t) * .ofReal (2 * ε + 2 * (card I * ε)) by
      rw [← mul_assoc 2 _ ε, ← add_mul, ENNReal.ofReal_mul' p.le]; ring, ← add_assoc, ← add_assoc]
    generalize hz : reindex _ _ _ = z
    have one (X : (Matrix (ν × κ j) (ν × κ j) Eᵐᵒᵖ)ˣ) : (1 : Matrix I I _) ⊗ₖ X.1 * 1 ⊗ₖ X⁻¹.1 = 1 := by rw [one_kronecker_mul, X.mul_inv]; simp
    have conj : comp _ _ _ _ _ (y.map (r j)) * 1 ⊗ₖ X.1 = 1 ⊗ₖ X.1 * z := by
      ext p q; simpa [← hz, mul_apply, Fintype.sum_prod_type (α₁ := I), one_apply (n := I)] using congrFun₂ (e (y p.1 q.1)) p.2 q.2
    have l := ((Eigen.gap_conj (Y j) (one X)).trans (close j)).trans_lt (lt_two_mul_self p)
    rw [mul_assoc, conj, ← mul_assoc, show _ * 1 ⊗ₖ X.1 = _ from one X⁻¹, one_mul] at l
    refine ⟨a.level_le b X.mul_inv l .., b.level_le a X.inv_mul (lt_of_le_of_lt ?_ l) ..⟩
    have := Eigen.gap_map (im z) ((Y j).map ((1 : Matrix I I _) ⊗ₖ X.1).vecMulLinear) ((1 : Matrix I I _) ⊗ₖ X⁻¹.1).vecMulLinear ((1 : Matrix I I _) ⊗ₖ X⁻¹.1).vecMulLinear
    rwa [Eigen.lrank_sub, sub_self, GaussianCohomology.mrank_zero, mul_zero, add_zero, Eigen.map_map, one, show vecMulLinear (1 : Matrix (I × ν × κ j) _ Eᵐᵒᵖ) = .id from LinearMap.ext vecMul_one,
      Submodule.map_id, Transfer.gap_comm (x := im z)] at this
  grw [(both j).1]
  exact le_of_eq_of_le (by ring) ((add_le_add_left (mul_le_mul_right (both k).2 (𝕊.q j * card (κ j) : ℝ≥0∞)) (𝕊.q k * card (κ k) * (.ofReal ε * c j))).trans_eq (by ring))

theorem Shadow.level_eq {X} (h : Shadow (I := I) 𝔉.ℱ X) (l : ∀ j, X j ≤ ball .univ 0) (t) :
    𝕊.q k * card (κ k) * Len (X j) (ball .univ (𝕊.q j * t)) = 𝕊.q j * card (κ j) * Len (X k) (ball .univ (𝕊.q k * t)) := by
  classical
  obtain ⟨T, _, _, A, Y, f, has, maps, e⟩ := h
  suffices ∃ Z, Has (I := I ⊕ A) 𝔉.ℱ Z ∧ ∀ j t, level (Z j) (Prod.fst ⁻¹' .range .inl) t = Len (X j) (ball .univ t) from
    this.elim fun Z h => by simpa only [h.2] using (h.1.level_le j k (.range .inl) t).antisymm (h.1.level_le k j ..)
  have inr := Maps.pull (ℱ := 𝔉.ℱ) (Sum.inr (α := I) (β := T))
  have ker := ((maps.comp inr).sub (Maps.pull (Sum.inl (α := I) (β := T)))).ker
  have := ((has.comap inr).inf ker).map (Maps.pull (Sum.map id (↑) : I ⊕ A → _))
  refine ⟨_, this, fun j t => .symm ?_⟩
  refine .trans (congrArg (Len · _) (le_antisymm (fun x m => ?_) ?_)) ((Len.map_left (LinearMap.funLeft _ _ (Prod.map .inl id)) ..).trans (congrArg _ (by ext; simp [ball])))
  · obtain ⟨y, n, q⟩ := (e _).ge m
    exact ⟨_, ⟨⟨fun p => p.1.elim (x ⟨·, p.2⟩) (y ⟨·, p.2⟩), ⟨n.1, sub_eq_zero.2 q⟩, rfl⟩, fun | (.inl _, _), _ => l j m _ trivial | (.inr a, _), _ => n.2 _ a.2⟩, rfl⟩
  rintro _ ⟨_, ⟨⟨y, m, rfl⟩, n⟩, rfl⟩; exact (e j).le ⟨_, ⟨m.1, fun p i => n (.inr ⟨p.1, i⟩, p.2) trivial⟩, sub_eq_zero.1 m.2⟩

theorem index_eq {M N : Type} [AddCommGroup M] [Module (𝒪 E)ᵐᵒᵖ M] [AddCommGroup N] [Module (𝒪 E)ᵐᵒᵖ N] {X Y Z : Submodule (𝒪 E)ᵐᵒᵖ M} {X' Y' Z' : Submodule (𝒪 E)ᵐᵒᵖ N} {a b : ℕ} {p q : ℕ+}
    (h : Locus.Embeds E Z ∧ X ≤ Z ∧ mulϖ s X ≤ Y) (k : Locus.Embeds E Z' ∧ X' ≤ Z' ∧ mulϖ t X' ≤ Y') {u : ℕ → ℝ} (big : Tendsto u atTop atTop)
    (x : ∀ n, a * Len X (mulϖ (p * u n) Z) = b * Len X' (mulϖ (q * u n) Z')) (y : ∀ n, a * Len (X ⊓ Y) (mulϖ (p * u n) Z) = b * Len (X' ⊓ Y') (mulϖ (q * u n) Z')) :
    a * Len X Y = b * Len X' Y' := by
  refine tendsto_nhds_unique (ENNReal.Tendsto.const_mul ((tendsto_index h.1 h.2.1 h.2.2).comp (big.const_mul_atTop (r := (p : ℝ)) (by simp))) (by simp))
    ((ENNReal.Tendsto.const_mul ((tendsto_index k.1 k.2.1 k.2.2).comp (big.const_mul_atTop (r := (q : ℝ)) (by simp))) (by simp)).congr fun n => .symm ?_)
  have add {M : Type} [AddCommGroup M] [Module (𝒪 E)ᵐᵒᵖ M] (X Y W : Submodule (𝒪 E)ᵐᵒᵖ M) : Len X (W ⊔ X ⊓ Y) + Len (X ⊓ Y) W = Len X W := by
    have := Len.add_of_le (sup_le_sup_left (inf_le_left (a := X) (b := Y)) W) le_sup_left
    rw [show W ⊔ X = X ⊔ (W ⊔ X ⊓ Y) by order] at this; nth_rw 2 [show X ⊔ (W ⊔ X ⊓ Y) = X ⊔ W by order] at this; simpa using this
  refine (ENNReal.add_left_inj (a := a * Len (X ⊓ Y) (mulϖ (p * u n) Z)) (ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top ?_ (Len.mono_left (inf_le_left.trans h.2.1))))).1 ?_
  · rw [← Z.map_subtype_top, ← map_mulϖ, Len.map_eq Z.injective_subtype, h.1.level]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h.1.rk_ne_top _ _)
  nth_rw 2 [y]; simp only [Function.comp, ← mul_add, add, x]

theorem Shadow.len_eq {X Y} (h : Shadow (I := I) 𝔉.ℱ X) (h' : Shadow (I := I) 𝔉.ℱ Y) (l : ∀ j, X j ≤ ball .univ 0 ∧ mulϖ t (X j) ≤ Y j) :
    𝕊.q k * card (κ k) * Len (X j) (Y j) = 𝕊.q j * card (κ j) * Len (X k) (Y k) := by
  simp only [← Nat.cast_mul]
  refine index_eq (p := 𝕊.q j) (q := 𝕊.q k) ⟨embeds_ball, l j⟩ ⟨embeds_ball, l k⟩ tendsto_natCast_atTop_atTop (fun n => ?_) fun n => ?_ <;> simp (disch := positivity) only [ball_eq 𝔓, Nat.cast_mul]
  exacts [h.level_eq j k (l · |>.1) n, (h.inf h').level_eq j k (inf_le_left.trans <| l · |>.1) n]

end Arakelov.Arch
