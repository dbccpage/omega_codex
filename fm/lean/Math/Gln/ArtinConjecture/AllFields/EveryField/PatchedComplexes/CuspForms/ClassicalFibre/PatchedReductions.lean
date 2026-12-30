import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.ClassicalFibre.MultiplicityBound
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.PatchedElements
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.HidaTheory.TorsionFreeComplex
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms.ClassicalFibre
open CategoryTheory Function Ch
open _root_.ArtinAllFields.EF.Op.EulerCycleRatio
variable {O A C κ : Type} [CommRing O] [CommRing A] [AddCommGroup C] [Module O C] [DifferentialGrading C] {τ : κ → Module.End O C}

variable (τ) in
structure Red (φ : O →+* A) {Y : ArtinAllFields.OperatorCalculus.Cx A} (T : κ → (Y ⟶ Y)) where
  ρ : ∀ k, C →ₛₗ[φ] Y.X k
  ring : Surjective φ
  onto : ∀ k v, ∃ c ∈ DifferentialGrading.X (-k), ρ k c = v
  comm : ∀ k l, k + 1 = l → ∀ c, (Y.d k l).hom (ρ k c) = ρ l (d c)
  op : ∀ a k c, ((T a).f k).hom (ρ k c) = ρ k (τ a c)
  ker : ∀ k, ∀ c ∈ DifferentialGrading.X (-k), ρ k c = 0 → ∃ a w, φ a = 0 ∧ a • w = c
  bar : ∀ k (η : C →ₗ[O] O), ∃ e : Y.X k →ₗ[A] A, ∀ c ∈ DifferentialGrading.X (-k), e (ρ k c) = φ (η c)

theorem part_comm {E : Type} [AddCommGroup E] [Module A E] [DifferentialGrading E] {φ : O →+* A} (h : IsDifferentialGraded O C) (h' : IsDifferentialGraded A E) {r : C →ₛₗ[φ] E} (hom : IsHom 0 r) (n y) :
    r (h.part n y) = h'.part n (r y) := by
  refine h.induct (p := fun y => r (h.part n y) = h'.part n (r y)) (fun i x m => ?_) (by simp +contextual) y
  rw [h.part_apply n m, IsDifferentialGraded.part_apply _ n (hom.deg m), add_zero, apply_ite r, map_zero]

theorem red_of {E : Type} [AddCommGroup E] [Module A E] [DifferentialGrading E] {φ : O →+* A} (h : IsDifferentialGraded O C) (h' : IsDifferentialGraded A E) {r : C →ₛₗ[φ] E} (red : HidaTheory.IsRed r) (σ : κ → Module.End A E)
    (hom : ∀ a, IsHom 0 (τ a)) (op : ∀ a c, r (τ a c) = σ a (r c)) : Nonempty (Red τ φ fun a => h'.toHom h' (σ a)) := by
  obtain ⟨ρ, e⟩ : ∃ ρ : ∀ k, C →ₛₗ[φ] h'.cx.X k, ∀ k c, h'.val k (ρ k c) = r (h.part (-k) c) :=
    ⟨fun k => (r ∘ₛₗ h.part (-k)).codRestrict (h'.term k) fun c => show _ ∈ DifferentialGrading.X (-k) by simpa using red.hom.deg (h.part_mem (-k) c), fun _ _ => rfl⟩
  have onto {n v} (m : v ∈ DifferentialGrading.X n) : ∃ c ∈ DifferentialGrading.X n, r c = v := (red.onto v).elim fun c k => ⟨_, h.part_mem n c, by rw [part_comm h h' red.hom, k, h'.part_self m]⟩
  have hσ (a) : IsHom 0 (σ a) := ⟨fun n v k => by obtain ⟨c, m, rfl⟩ := onto k; simpa [op] using red.hom.deg ((hom a).deg m),
    red.onto.forall.2 fun c => by simp only [← op, red.hom.comm, (hom a).comm]⟩
  refine ⟨ρ, red.ring, fun k v => (onto (h'.val_mem v)).imp fun c m => ⟨m.1, h'.val_injective ?_⟩, fun k l o c => h'.val_injective ?_, fun a k c => h'.val_injective ?_,
    fun k c m z => ?_, fun k η => ⟨red.bar η ∘ₗ h'.val k, fun c m => ?_⟩⟩
  · rw [e, h.part_self m.1, m.2]
  · rw [h'.val_d o, e, e, red.hom.comm, h.d_part, show -k - 1 = -l by omega]
  · rw [h'.val_toHom h' (hσ a), e, e, ← op, part_comm h h (hom a)]
  · obtain ⟨a, -, a0, H⟩ := red.ker
    obtain ⟨w, hw⟩ := H c (by rw [← h.part_self m, ← e, z, map_zero])
    exact ⟨a, w, a0, hw⟩
  · rw [LinearMap.comp_apply, e, h.part_self m, red.bar_eq]

variable [IsDomain O] [IsDiscreteValuationRing O]

theorem bezout (a b : O) : ∃ u v c e : O, (u * a + v * b) * c = a ∧ (u * a + v * b) * e = b := by
  obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := ValuationRing.dvd_total a b
  exacts [⟨1, 0, 1, c, by simp⟩, ⟨0, 1, c, 1, by simp⟩]

section
variable {R : ℕ → Type} [∀ j, CommRing (R j)] {φ : ∀ j, O →+* R j} {x : StageRingProduct R →+* O} (hx : ∀ a, x (fun i => φ i.1 a) = a) {Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} {k : ℤ}
  {L : Type} [Field L] [Algebra O L] [IsFractionRing O L] {ξ : StageRingProduct R →+* L} (hξ : ∀ a, ξ a = algebraMap O L (x a))
include hx hξ

theorem of_const (s : O) (v : ∀ i, (Y i).X k) : toPatched ξ Y k (fun i => φ i.1 s • v i) = algebraMap O L s • toPatched ξ Y k v := by
  rw [Kunneth₂.of_smul v fun i => φ i.1 s, hξ, hx]

theorem exists_of (u : ((patchingFunctor ξ).obj Y).X k) : ∃ s ≠ (0 : O), ∃ v, toPatched ξ Y k v = algebraMap O L s • u := by
  have ind (P : ((patchingFunctor ξ).obj Y).X k → Prop) (a : ∀ (l : L) v, P (l • toPatched ξ Y k v)) (b : ∀ u u', P u → P u' → P (u + u')) : P u :=
    letI := ξ.toAlgebra
    TensorProduct.induction_on (R := StageRingProduct R) (M := L) (N := (ArtinAllFields.OperatorCalculus.pi Y).X k) (motive := P) u ((congrArg P (zero_smul L _)).mp (a 0 0))
      (fun l v => (congrArg P (TensorProduct.tmul_eq_smul_one_tmul l v)).mpr (a l v)) b
  refine ind (fun u => ∃ s ≠ (0 : O), ∃ v, toPatched ξ Y k v = algebraMap O L s • u) (fun l v => ?_) fun u u' ⟨s, z, v, e⟩ ⟨s', z', v', e'⟩ => ?_
  · obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj (nonZeroDivisors O) l
    exact ⟨s, nonZeroDivisors.ne_zero s.2, _, (of_const hx hξ a v).trans (by rw [smul_smul, mul_comm, e])⟩
  · refine ⟨_, mul_ne_zero z z', fun i => φ i.1 s' • v i + φ i.1 s • v' i, ?_⟩
    rw [Kunneth₂.of_add, of_const hx hξ, of_const hx hξ, e, e', map_mul]; module

theorem of_eq_zero (su : ∀ i : StageIndex₂, Surjective (φ i.1)) {v} (z : toPatched ξ Y k v = 0) :
    ∃ s ≠ (0 : O), ∃ a, x a = 0 ∧ ∀ i : StageIndex₂, ∃ w, a i • w = φ i.1 s • v i := by
  have loc (M : Type) [AddCommGroup M] [Module O M] : ∃ (N : Type) (_ : AddCommGroup N) (_ : Module L N) (j : M →ₛₗ[algebraMap O L] N), ∀ m, j m = 0 → ∃ s ≠ (0 : O), s • m = 0 :=
    ⟨TensorProduct O L M, _, inferInstance, ⟨(TensorProduct.mk O L M 1).1, fun _ _ => by simp⟩, fun m z =>
      ((IsLocalizedModule.eq_zero_iff (nonZeroDivisors O) (TensorProduct.mk O L M 1)).1 z).elim fun s e => ⟨s, nonZeroDivisors.ne_zero s.2, e⟩⟩
  obtain ⟨N, _, _, j, hj⟩ := loc (((patchingFunctor x).obj Y).X k)
  obtain ⟨F, hF⟩ := Kunneth₂.of_lift (x := ξ) (Y := Y) (j := k) ⟨⟨fun v => j (toPatched x Y k v), fun v w => (congrArg j (Kunneth₂.of_add v w)).trans (j.map_add _ _)⟩,
    fun a v => (congrArg j (Kunneth₂.of_smul v a)).trans (by rw [j.map_smulₛₗ, hξ])⟩
  obtain ⟨s, s0, e⟩ := hj (toPatched x Y k v) ((hF v).symm.trans (by rw [z, map_zero]))
  rw [← hx s, ← Kunneth₂.of_smul] at e
  have key {B M : Type} [CommRing B] [Algebra B O] [AddCommGroup M] [Module B M] (h : Surjective (Algebra.ofId B O)) (v : M) (z : (1 : O) ⊗ₜ[B] v = 0) :
      v ∈ RingHom.ker (Algebra.ofId B O) • (⊤ : Submodule B M) := by
    rw [← LinearMap.ker_tensorProductMk]
    simpa using congrArg ((Ideal.quotientKerAlgEquivOfSurjective h).symm.toLinearMap.rTensor M) z
  have m : (fun i : StageIndex₂ => φ i.1 s • v i) ∈ RingHom.ker x • (⊤ : Submodule (StageRingProduct R) (∀ i, (Y i).X k)) :=
    letI := x.toAlgebra; key (B := StageRingProduct R) (M := ∀ i, (Y i).X k) (fun a => ⟨_, hx a⟩) _ e
  refine ⟨s, s0, Submodule.smul_induction_on (p := fun v : ∀ i, (Y i).X k => ∃ a, x a = 0 ∧ ∀ i, ∃ w : (Y i).X k, a i • w = v i) m
    (fun a m v _ => ⟨a, m, fun i => ⟨v i, rfl⟩⟩) fun v v' ⟨a, a0, h⟩ ⟨b, b0, h'⟩ => ?_⟩
  have bz (i : StageIndex₂) : ∀ a b : R i.1, ∃ u v c e, (u * a + v * b) * c = a ∧ (u * a + v * b) * e = b := (su i).forall₂.2 fun a b =>
    let ⟨u, v, c, e, h⟩ := bezout a b; ⟨φ _ u, φ _ v, φ _ c, φ _ e, by simp only [← map_mul, ← map_add, h, and_self]⟩
  choose u u' c c' e e' using fun i => bz i (a i) (b i)
  choose w h using h
  choose w' h' using h'
  exact ⟨u * a + u' * b, by simp [a0, b0], fun i => ⟨c i • w i + c' i • w' i, by simp only [Pi.add_apply, Pi.mul_apply, smul_add, smul_smul, e, e', h, h']⟩⟩

variable (h : IsDifferentialGraded O C) (tf : ∀ c ≠ (0 : O), ∀ x : C, c • x = 0 → x = 0) (fin : ∀ n, HidaTheory.HasFiniteHomology O C n)
include tf fin

omit hx hξ in
theorem near (n) : ∃ s ≠ (0 : O), ∀ c ∈ DifferentialGrading.X n, ∀ (a : O) (w : C), a • w = d c → ∃ u : C, s • c - a • u ∈ HidaTheory.cyc h n := by
  obtain ⟨H, _, _, _, c, -, ker⟩ := (fin (n - 1)).exists_hom h
  obtain ⟨s, s0, hs⟩ := HidaTheory.exists_exp O H
  refine ⟨s, s0, fun x m a w k => ?_⟩
  obtain rfl | a0 := eq_or_ne a 0
  · exact ⟨0, by rw [smul_zero, sub_zero]; exact Submodule.smul_mem _ _ ⟨m, k.symm.trans (zero_smul ..)⟩⟩
  obtain ⟨w, mw, hw⟩ : ∃ w ∈ DifferentialGrading.X (n - 1), a • w = d x := ⟨_, h.part_mem _ w, by rw [← map_smul, k, h.part_self (h.d_mem m)]⟩
  let w' : HidaTheory.cyc h (n - 1) := ⟨w, mw, tf a a0 (d w) (by rw [← h.d_smul, hw, h.dd])⟩
  obtain ⟨u, mu, hu⟩ := h.exists_homog (h.smul_mem s mw) ((ker (s • w')).1 ((c.map_smul ..).trans
    (hs _ ⟨⟨a, mem_nonZeroDivisors_of_ne_zero a0⟩, (c.map_smul a w').symm.trans ((ker _).2 ⟨x, hw.symm⟩)⟩)))
  exact ⟨u, (DifferentialGrading.X n).sub_mem (h.smul_mem _ m) (h.smul_mem _ (by simpa using mu)), show d _ = 0 by rw [map_sub, h.d_smul, h.d_smul, hu, ← hw, smul_comm, sub_self]⟩

variable {T : ∀ i, κ → (Y i ⟶ Y i)} (r : ∀ i : StageIndex₂, Red τ (φ i.1) (T i))

theorem exists_cycles {u} (du : (((patchingFunctor ξ).obj Y).d k (k + 1)).hom u = 0) :
    ∃ s ≠ (0 : O), ∃ c : StageIndex₂ → C, (∀ i, c i ∈ HidaTheory.cyc h (-k)) ∧ toPatched ξ Y k (fun i => (r i).ρ k (c i)) = algebraMap O L s • u := by
  obtain ⟨s₁, z₁, v, e⟩ := exists_of hx hξ u
  obtain ⟨s₂, z₂, a, a0, H⟩ := of_eq_zero hx hξ (fun i => (r i).ring) ((Kunneth₂.d_of (k := k + 1) v).symm.trans (by rw [e, map_smul, du, smul_zero]))
  obtain ⟨s, s0, nr⟩ := near h tf fin (-k)
  have one (i : StageIndex₂) (a : R i.1) (v) (e : ∃ w, a • w = ((Y i).d k (k + 1)).hom v) : ∃ c ∈ HidaTheory.cyc h (-k), ∃ u, (r i).ρ k c = φ i.1 s • v - a • u := by
    obtain ⟨w, e⟩ := e
    obtain ⟨a, rfl⟩ := (r i).ring a
    obtain ⟨v, mv, rfl⟩ := (r i).onto _ v
    obtain ⟨w, mw, rfl⟩ := (r i).onto _ w
    obtain ⟨b, w', b0, hb⟩ := (r i).ker (k + 1) (d v - a • w) (sub_mem (by rw [neg_add']; exact h.d_mem mv) (h.smul_mem _ mw))
      (by rw [map_sub, LinearMap.map_smulₛₗ, e, (r i).comm _ _ rfl, sub_self])
    obtain ⟨α, β, c, c', e, e'⟩ := bezout a b
    obtain ⟨u, m⟩ := nr v mv (α * a + β * b) (c • w + c' • w') (by rw [smul_add, smul_smul, smul_smul, e, e', hb, add_sub_cancel])
    exact ⟨_, m, (r i).ρ k (α • u), by simp only [map_sub, LinearMap.map_smulₛₗ, map_add, map_mul, b0]; module⟩
  choose c m w hc using fun i : StageIndex₂ => one i (a i) (φ i.1 s₂ • v i) (by rw [map_smul]; exact H i)
  refine ⟨_, mul_ne_zero s0 (mul_ne_zero z₂ z₁), c, m, ?_⟩
  rw [funext hc, Kunneth₂.of_sub, of_const hx hξ, of_const hx hξ, Kunneth₂.of_smul, hξ, a0, e, map_zero, zero_smul, sub_zero, map_mul, map_mul, mul_smul, mul_smul]

include r in
theorem mu_le [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (hom : ∀ a, IsHom 0 (τ a)) (q : κ → O) (k) :
    HomotopyMultiplicities.mu (fun a => (patchingFunctor ξ).map (X := Y) (Y := Y) fun i => T i a) (fun a => algebraMap O L (q a)) k ≤
      Module.finrank O (Submodule.span O ((HidaTheory.dL h).range.mkQ '' {z | z ∈ HidaTheory.cyc h (-k) ∧ ∀ a, ∃ n : ℕ, ((τ a - q a • 1) ^ n) z ∈ (HidaTheory.dL h).range})) := by
  have inj := IsFractionRing.injective O L
  obtain ⟨t, t0, n, η, z, cl, ht⟩ := HidaTheory.exists_dual h tf fin (-k)
  obtain ⟨ι, hι⟩ : ∃ ι : C →ₛₗ[algebraMap O L] ((patchingFunctor ξ).obj Y).X k, ∀ c, toPatched ξ Y k (fun i => (r i).ρ k c) = ι c :=
    ⟨⟨⟨fun c => toPatched ξ Y k fun i => (r i).ρ k c, fun _ _ => by simp only [map_add, Kunneth₂.of_add]⟩, fun _ _ => by simp only [LinearMap.map_smulₛₗ, of_const hx hξ]⟩, fun _ => rfl⟩
  have bd (y : StageIndex₂ → C) : (((patchingFunctor ξ).obj Y).d (k - 1) k).hom (toPatched ξ Y _ fun i => (r i).ρ _ (y i)) = toPatched ξ Y k fun i => (r i).ρ k (d (y i)) :=
    (Kunneth₂.d_of _).trans (congrArg _ (funext fun i => (r i).comm _ _ (by omega) _))
  refine count inj _ ι _ _ τ q t0 ?_ (fun a c m => ⟨show _ ∈ DifferentialGrading.X (-k) by simpa using (hom a).deg m.1, ((hom a).comm c).trans ((congrArg _ m.2).trans (map_zero _))⟩)
    (fun a c => ?_) ?_ (fun c m y e => ?_) fun u du => ?_
  · obtain ⟨M, fg, H⟩ := fin (-k)
    refine (fg.map (HidaTheory.dL h).range.mkQ).of_le ?_
    rintro _ ⟨z, m, rfl⟩
    obtain ⟨y, e⟩ := H z m.1 m.2
    exact ⟨_, e, ((Submodule.Quotient.eq (HidaTheory.dL h).range).2 ⟨y, (sub_sub_cancel ..).symm⟩).symm⟩
  · rw [← hι, ← hι]
    exact (Kunneth₂.pt_of _ fun i => T i a).trans (congrArg _ (funext fun i => (r i).op a k c))
  · rintro _ ⟨y, rfl⟩
    exact ⟨_, (bd fun _ => y).trans (hι _)⟩
  · suffices H : ∀ b, η b c = 0 from (ht c m).imp fun y e => e.trans (by simp [H])
    intro b
    choose l hl using fun i => (r i).bar k (η b)
    obtain ⟨F, hF⟩ : ∃ F : ((patchingFunctor ξ).obj Y).X k →ₗ[L] L, ∀ v, F (toPatched ξ Y k v) = ξ fun i => l i (v i) := Kunneth₂.of_lift
      ⟨⟨fun v => ξ fun i => l i (v i), fun _ _ => by simp only [Pi.add_apply, map_add]; exact ξ.map_add _ _⟩,
        fun _ _ => by simp only [Pi.smul_apply', map_smul]; exact ξ.map_mul _ _⟩
    obtain ⟨s, s0, v, hv⟩ := exists_of hx hξ y
    choose w mw hw using fun i => (r i).onto _ (v i)
    have := congrArg F (bd w)
    rw [funext hw, hv, map_smul, e, map_smul, ← hι, hF, hF] at this
    simp only [hl _ c m.1, fun i => hl i (d (w i)) (by simpa using h.d_mem (mw i)), cl, hξ, hx] at this
    simpa [s0] using this
  · obtain ⟨s, s0, c, m, e⟩ := exists_cycles hx hξ h tf fin r du
    choose y hy using fun i => ht _ (m i)
    refine ⟨_, (map_ne_zero_iff _ inj).2 (mul_ne_zero t0 s0), t • ∑ b, x (fun i => φ i.1 (η b (c i))) • (z b).1,
      Submodule.smul_mem _ _ (sum_mem fun b _ => Submodule.smul_mem _ _ (z b).2), _, (bd y).trans ?_⟩
    simp only [hy, LinearMap.map_smulₛₗ, map_sub, map_sum, Kunneth₂.of_smul, Kunneth₂.of_sub, Kunneth₂.of_sum, hξ, hx, hι, e, smul_sub, map_mul, mul_smul]
end

end ArtinAllFields.EF.Sh.PatchedCuspForms.ClassicalFibre
