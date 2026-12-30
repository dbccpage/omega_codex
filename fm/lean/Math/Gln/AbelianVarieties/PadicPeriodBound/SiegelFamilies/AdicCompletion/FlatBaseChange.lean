import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rows

open TensorProduct Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.M
variable {L Λ N : Type} [CommRing L] [CommRing Λ] [CommRing N] [Algebra L Λ] [Algebra L N]

theorem ml [Module.Flat L Λ] {P C : Type} [AddCommGroup P] [Module L P] [Fintype C] (φ : C → P →ₗ[L] N) (S : C → Submodule L N)
    (t : Λ ⊗[L] P) (h : ∀ c, (S c).mkQ.lTensor Λ ((φ c).lTensor Λ t) = 0) {Q : Λ ⊗[L] P → Prop} (h0 : Q 0)
    (ha : ∀ x y, Q x → Q y → Q (x + y)) (ht : ∀ a p, (∀ c, φ c p ∈ S c) → Q (a ⊗ₜ p)) : Q t := by
  classical
  let ψ : P →ₗ[L] ∀ c, N ⧸ S c := LinearMap.pi fun c => (S c).mkQ ∘ₗ φ c
  have h1 : ∀ t c, piRight L L Λ (fun c => N ⧸ S c) (ψ.lTensor Λ t) c = (S c).mkQ.lTensor Λ ((φ c).lTensor Λ t) := by
    intro t c
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a p => simp [ψ]
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  have h2 : ψ.lTensor Λ t = 0 := (piRight L L Λ (fun c => N ⧸ S c)).map_eq_zero_iff.1 (funext fun c => (h1 t c).trans (h c))
  obtain ⟨s, rfl⟩ := (Module.Flat.lTensor_exact Λ (LinearMap.exact_subtype_ker_map ψ) t).1 h2
  clear h h2
  induction s using TensorProduct.induction_on with
  | zero => simpa using h0
  | tmul a p => exact ht a p fun c => (Submodule.Quotient.mk_eq_zero _).1 (congrFun p.2 c)
  | add x y hx hy => rw [map_add]; exact ha _ _ hx hy

variable (L Λ N) in
def il : Λ →+* Λ ⊗[L] N := Algebra.TensorProduct.includeLeftRingHom
variable (L Λ N) in
def ir : N →+* Λ ⊗[L] N := (Algebra.TensorProduct.includeRight : N →ₐ[L] Λ ⊗[L] N).toRingHom
theorem includeLeft_mul_includeRight (a : Λ) (p : N) : il L Λ N a * ir L Λ N p = a ⊗ₜ p := by simp [il, ir]
theorem includeRight_algebraMap₂ (x : L) : ir L Λ N (algebraMap L N x) = il L Λ N (algebraMap L Λ x) :=
  ((Algebra.TensorProduct.includeRight : N →ₐ[L] Λ ⊗[L] N).commutes x).trans rfl

theorem ml2 [Module.Flat L Λ] {β C : Type} [Fintype β] [Fintype C] (φ : C → (β → N) →ₗ[N] N)
    (φ' : C → (β → Λ ⊗[L] N) →ₗ[Λ ⊗[L] N] Λ ⊗[L] N) (hc : ∀ c p, φ' c (fun b => ir L Λ N (p b)) = ir L Λ N (φ c p)) (S : C → Submodule L N)
    (v : β → Λ ⊗[L] N) (h : ∀ c, (S c).mkQ.lTensor Λ (φ' c v) = 0) {Q : (β → Λ ⊗[L] N) → Prop} (h0 : Q 0)
    (ha : ∀ x y, Q x → Q y → Q (x + y)) (ht : ∀ a p, (∀ c, φ c p ∈ S c) → Q fun b => il L Λ N a * ir L Λ N (p b)) : Q v := by
  classical
  obtain ⟨t, rfl⟩ := (piRight L L Λ fun _ : β => N).surjective v
  have h1 : ∀ a p, piRight L L Λ (fun _ : β => N) (a ⊗ₜ p) = fun b => il L Λ N a * ir L Λ N (p b) := fun a p => by
    ext b; simp [includeLeft_mul_includeRight]
  refine ml (fun c => (φ c).restrictScalars L) S t (fun c => ?_) (Q := fun t => Q (piRight L L Λ (fun _ : β => N) t))
    (by simpa using h0) (fun x y hx hy => by rw [map_add]; exact ha _ _ hx hy) fun a p hp => by rw [h1]; exact ht a p hp
  rw [← h c]
  congr 1
  clear h
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a p =>
    rw [h1, LinearMap.lTensor_tmul, ← includeLeft_mul_includeRight, LinearMap.restrictScalars_apply, ← hc, ← smul_eq_mul, ← map_smul]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

def sa (S : Subring N) (h : (algebraMap L N).range ≤ S) : Subalgebra L N := { S with algebraMap_mem' := fun x => h ⟨x, rfl⟩ }
def sm (S : Subring N) (h : (algebraMap L N).range ≤ S) : Submodule L N := Subalgebra.toSubmodule (sa S h)

theorem lTensor_mkQ_eq_zero_of_mem_sup (S : Subring N) (h : (algebraMap L N).range ≤ S) {x : Λ ⊗[L] N} (hx : x ∈ S.map (ir L Λ N) ⊔ (il L Λ N).range) :
    (sm S h).mkQ.lTensor Λ x = 0 := by
  have h1 : S.map (ir L Λ N) ⊔ (il L Λ N).range ≤ (Algebra.TensorProduct.map (AlgHom.id L Λ) (sa S h).val).toRingHom.range := by
    refine sup_le ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨1 ⊗ₜ ⟨y, hy⟩, rfl⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨y ⊗ₜ 1, rfl⟩
  obtain ⟨t, rfl⟩ := h1 hx
  clear hx
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a p =>
    change a ⊗ₜ[L] (sm S h).mkQ p.1 = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 p.2, tmul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

theorem mem_hat {S : Subring N} {p : N} (hp : p ∈ S) (a : Λ) : il L Λ N a * ir L Λ N p ∈ S.map (ir L Λ N) ⊔ (il L Λ N).range :=
  mul_mem ((le_sup_right : (il L Λ N).range ≤ _) ⟨a, rfl⟩) ((le_sup_left : S.map (ir L Λ N) ≤ _) ⟨p, hp, rfl⟩)
theorem mul_mem_range_includeLeft {p : N} (hp : p ∈ (algebraMap L N).range) (a : Λ) : il L Λ N a * ir L Λ N p ∈ (il L Λ N).range := by
  obtain ⟨x, rfl⟩ := hp
  exact ⟨_, by rw [includeRight_algebraMap₂, map_mul]⟩

variable {κ : Type} {g : ℕ}
open LinearMap in
def c0 (κ A : Type) [CommRing A] (c : κ × κ) : (κ → A) →ₗ[A] A :=
  (proj c.1 : (κ → A) →ₗ[A] A) - (proj c.2 : (κ → A) →ₗ[A] A)
open LinearMap in
def c1 {A : Type} [CommRing A] (ph : κ → Fin g → A) : κ ⊕ Fin g → (Option (Fin g) → A) →ₗ[A] A :=
  Sum.elim (fun i => proj none + ∑ k, ph i k • proj (some k)) fun k => proj (some k)
open LinearMap in
def c2 {A : Type} [CommRing A] (ph : κ → Fin g → A) : κ × κ ⊕ Fin g × Fin g ⊕ Fin g × Fin g → (κ ⊕ Fin g × Fin g → A) →ₗ[A] A :=
  Sum.elim (fun c => proj (.inl c.1) - proj (.inl c.2) + ∑ k, ∑ l, (ph c.1 k * (ph c.1 l - ph c.2 l)) • proj (.inr (k, l)))
    (Sum.elim (fun k => proj (.inr k)) fun k => proj (.inr k) + proj (.inr k.swap))

theorem cohomology_flat_base_change [Module.Flat L Λ] [Fintype κ] (B : Set κ → Subring N) (ph : κ → Fin g → N) (hB : ∀ s, (algebraMap L N).range ≤ B s)
    (h : Coh (algebraMap L N).range B ph) :
    Coh (il L Λ N).range (fun s => (B s).map (ir L Λ N) ⊔ (il L Λ N).range) fun i k => ir L Λ N (ph i k) := by
  obtain ⟨h0, h1, i1, i2⟩ := h
  refine ⟨fun x hx => ?_, fun v hv => ?_, fun a e he => ?_, fun a v ha hv => ?_⟩
  · exact ml2 (β := Unit) (fun _ : κ => LinearMap.proj ()) (fun _ => LinearMap.proj ()) (fun _ _ => rfl) (fun i => sm _ (hB {i})) (fun _ => x)
      (fun i => lTensor_mkQ_eq_zero_of_mem_sup _ _ (hx i)) (Q := fun v => v () ∈ (il L Λ N).range) (zero_mem _) (fun _ _ => add_mem) fun a p hp => mul_mem_range_includeLeft (h0 _ hp) a
  · refine ml2 (c0 κ _) (c0 κ _) (fun _ _ => by simp [c0])
      (fun c => sm _ (hB {c.1, c.2})) v (fun c => lTensor_mkQ_eq_zero_of_mem_sup _ _ (hv c.1 c.2)) (Q := fun v => ∃ (a : Fin g → (il L Λ N).range) (e : Λ ⊗[L] N), ∀ i,
        v i - e - ∑ k, a k * ir L Λ N (ph i k) ∈ (B {i}).map (ir L Λ N) ⊔ (il L Λ N).range) ⟨0, 0, fun i => by simp⟩ ?_ fun c p hp => ?_
    · rintro x y ⟨a, e, hx⟩ ⟨a', e', hy⟩
      refine ⟨a + a', e + e', fun i => ?_⟩
      convert add_mem (hx i) (hy i) using 1
      simp only [Pi.add_apply, Subring.coe_add, add_mul, Finset.sum_add_distrib]; ring
    · obtain ⟨a, e, he⟩ := h1 p fun i j => hp (i, j)
      refine ⟨fun k => ⟨_, mul_mem_range_includeLeft (a k).2 c⟩, il L Λ N c * ir L Λ N e, fun i => ?_⟩
      convert mem_hat (L := L) (he i) c using 1
      simp only [map_sub, map_sum, map_mul, mul_sub, Finset.mul_sum, mul_assoc]
  · have := ml2 (c1 ph) (c1 fun i k => ir L Λ N (ph i k)) (by rintro (c | c) p <;> simp [c1])
      (Sum.elim (fun i => sm _ (hB {i})) fun _ => sm _ le_rfl) (fun b => b.elim e fun k => a k) ?_
      (Q := fun v => ∀ k, v (some k) = 0) (fun _ => rfl) (fun x y hx hy k => by simp [hx, hy]) fun c p hp k => ?_
    · exact funext fun k => Subtype.ext (this k)
    · rintro (c | c)
      · exact lTensor_mkQ_eq_zero_of_mem_sup _ _ (by simpa [c1, mul_comm] using he c)
      · exact lTensor_mkQ_eq_zero_of_mem_sup _ _ ((le_sup_right : (il L Λ N).range ≤ _) (a c).2)
    · have h2 := i1 (fun k => ⟨p (some k), hp (.inr k)⟩) (p none) fun i => by
        have h3 : c1 ph (.inl i) p ∈ B {i} := hp (.inl i)
        simpa [c1, mul_comm] using h3
      have h3 : p (some k) = 0 := congrArg Subtype.val (congrFun h2 k)
      simp [h3]
  · have := ml2 (c2 ph) (c2 fun i k => ir L Λ N (ph i k)) (by rintro (c | c | c) p <;> simp [c2])
      (Sum.elim (fun c => sm _ (hB {c.1, c.2})) (Sum.elim (fun _ => sm _ le_rfl) fun _ => ⊥)) (Sum.elim v fun k => a k.1 k.2) ?_
      (Q := fun v => ∀ k, v (.inr k) = 0) (fun _ => rfl) (fun x y hx hy k => by simp [hx, hy]) fun c p hp k => ?_
    · exact Matrix.ext fun k l => Subtype.ext (this (k, l))
    · rintro (c | c | c)
      · refine lTensor_mkQ_eq_zero_of_mem_sup _ _ ?_
        convert hv c.1 c.2 using 1
        simp [c2, mul_comm, mul_assoc, mul_left_comm]
      · exact lTensor_mkQ_eq_zero_of_mem_sup _ _ ((le_sup_right : (il L Λ N).range ≤ _) (a c.1 c.2).2)
      · have h3 : a c.2 c.1 = -a c.1 c.2 := congrFun (congrFun ha c.1) c.2
        change LinearMap.lTensor Λ (Submodule.mkQ ⊥) ((a c.1 c.2).1 + (a c.2 c.1).1) = 0
        rw [h3, Subring.coe_neg, add_neg_cancel, map_zero]
    · have h2 := i2 (of fun k l => ⟨p (.inr (k, l)), hp (.inr (.inl (k, l)))⟩) (fun i => p (.inl i)) (Matrix.ext fun k l => Subtype.ext (by
        have h3 : p (.inr (l, k)) + p (.inr (k, l)) = 0 := hp (.inr (.inr (l, k)))
        exact eq_neg_of_add_eq_zero_left h3)) fun i j => by
        have h3 : c2 ph (.inl (i, j)) p ∈ B {i, j} := hp (.inl (i, j))
        convert h3 using 1
        simp [c2, mul_comm, mul_assoc, mul_left_comm]
      have h3 : p (.inr k) = 0 := congrArg Subtype.val (congrFun (congrFun h2 k.1) k.2)
      simp [h3]

theorem coh_inj {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (hf : Function.Injective f) (i₀ : κ) (L : Subring A)
    (B : Set κ → Subring A) (ph : κ → Fin g → A) (h : Coh L B ph) : Coh (L.map f) (fun s => (B s).map f) fun i k => f (ph i k) := by
  obtain ⟨h0, h1, i1, i2⟩ := h
  have hm : ∀ (S : Subring A) x, f x ∈ S.map f → x ∈ S := by
    rintro S x ⟨y, hy, h⟩
    rwa [← hf h]
  refine ⟨fun x hx => ?_, fun v hv => ?_, fun a e he => ?_, fun a v ha hv => ?_⟩
  · obtain ⟨y, -, rfl⟩ := hx i₀
    exact ⟨y, h0 y fun i => hm _ _ (hx i), rfl⟩
  · choose w hw hw' using fun i => hv i i₀
    obtain ⟨a, e, he⟩ := h1 w fun i j => hm _ _ (by rw [map_sub, hw', hw', sub_sub_sub_cancel_right]; exact hv i j)
    refine ⟨fun k => ⟨f (a k), _, (a k).2, rfl⟩, f e + v i₀, fun i => ⟨_, he i, ?_⟩⟩
    simp only [map_sub, map_sum, map_mul, hw']; ring
  · choose a' h2 h3 using fun k => (a k).2
    obtain ⟨b, -, hb⟩ := he i₀
    have := i1 (fun k => ⟨a' k, h2 k⟩) (b - ∑ k, a' k * ph i₀ k) fun i => hm _ _ (by
      convert he i using 1
      simp only [map_sub, map_add, map_sum, map_mul, h3, hb]; ring)
    refine funext fun k => Subtype.ext ?_
    have h4 : a' k = 0 := congrArg Subtype.val (congrFun this k)
    rw [← h3, h4, map_zero]; rfl
  · choose a' h2 h3 using fun k l => (a k l).2
    choose b h4 hb using fun i => hv i i₀
    have := i2 (of fun k l => ⟨a' k l, h2 k l⟩) (fun i => b i - ∑ k, ∑ l, a' k l * ph i k * (ph i l - ph i₀ l))
      (Matrix.ext fun k l => Subtype.ext (hf (by
        have h5 : a l k = -a k l := congrFun (congrFun ha k) l
        simp [h3, h5]))) fun i j => hm _ _ (by
      convert hv i j using 1
      simp only [map_sub, map_add, map_sum, map_mul, h3, hb, of_apply]; ring)
    refine Matrix.ext fun k l => Subtype.ext ?_
    have h4 : a' k l = 0 := congrArg Subtype.val (congrFun (congrFun this k) l)
    rw [← h3, h4, map_zero]; rfl

end MumfordTateTateForms.LG.LevelRing.M
