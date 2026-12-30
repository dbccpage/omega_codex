import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FoxDerivatives
variable {Γ P ι : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Group P] [Finite P]
def FrI (l : ℕ) (I : Set Γ) (x : ι → Γ) : Prop := ∀ (Q : Type) [Group Q] [Finite Q], IsPGroup l Q → ∀ y : ι → Q,
  ∃! f : Γ →* Q, IsOpen (f.ker : Set Γ) ∧ (∀ g ∈ I, f g = 1) ∧ ∀ i, f (x i) = y i
theorem lc {Q : Type} [Group Q] (f : Γ →* Q) (h : IsOpen (f.ker : Set Γ)) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨(fun a => g⁻¹ * a) ⁻¹' f.ker, h.preimage (by fun_prop), by simp, fun a ha => ?_⟩
  have : f (g⁻¹ * a) = 1 := ha
  rw [map_mul, map_inv, inv_mul_eq_one] at this; exact this.symm
variable {l : ℕ} {I : Set Γ} {x : ι → Γ}
theorem gen [CompactSpace Γ] (h : FrI l I x) (A B : Subgroup Γ) [A.Normal] (ho : IsOpen (A : Set Γ)) (hI : I ⊆ A)
    (hl : ∀ g, ∃ n, g ^ l ^ n ∈ A) (hAB : A ≤ B) (hx : ∀ i, x i ∈ B) (g : Γ) : g ∈ B := by
  have : Finite (Γ ⧸ A) := A.quotient_finite_of_isOpen ho
  have hp : IsPGroup l (Γ ⧸ A) := fun q => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective A q
    obtain ⟨n, hn⟩ := hl a
    exact ⟨n, by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).2 hn⟩
  obtain ⟨f, ⟨f1, f2, f3⟩, -⟩ := h (B.map (QuotientGroup.mk' A)) (hp.to_subgroup _) fun i => ⟨_, _, hx i, rfl⟩
  have e : (Subgroup.subtype _).comp f = QuotientGroup.mk' A := (h _ hp fun i => QuotientGroup.mk' A (x i)).unique
    ⟨by rwa [MonoidHom.ker_comp_of_injective _ _ (Subgroup.subtype_injective _)], fun g hg => by simp [f2 g hg], fun i => by simp [f3]⟩
    ⟨by rwa [QuotientGroup.ker_mk'], fun g hg => (QuotientGroup.eq_one_iff _).2 (hI hg), fun _ => rfl⟩
  obtain ⟨b, hb, e2⟩ := (f g).2
  have e3 : QuotientGroup.mk' A b = QuotientGroup.mk' A g := e2.trans (DFunLike.congr_fun e g)
  have := B.mul_mem hb (hAB (QuotientGroup.eq.1 e3))
  simpa using this
theorem uniq [CompactSpace Γ] (h : FrI l I x) (hP : IsPGroup l P) (π : Γ →* P) (ho : IsOpen (π.ker : Set Γ)) (hI : ∀ g ∈ I, π g = 1)
    {V : Type} [AddCommGroup V] (σ : P → V →+ V) (h1 : ∀ v, σ 1 v = v) (B : AddSubgroup V) (hB : ∀ p, ∀ v ∈ B, σ p v ∈ B)
    (ht : ∀ v, ∃ n, l ^ n • v ∈ B) (z : Γ → V) (hz : ∀ g h, z (g * h) = z g + σ (π g) (z h)) (hc : IsOpen {g | z g ∈ B})
    (zI : ∀ g ∈ I, z g ∈ B) (zx : ∀ i, z (x i) ∈ B) (g : Γ) : z g ∈ B := by
  have z1 : z 1 = 0 := by have := hz 1 1; simpa [h1] using this
  let K0 : Subgroup Γ :=
    { carrier := {g | z g ∈ B}
      one_mem' := by simp [z1]
      mul_mem' := fun {a b} ha hb => by
        show z _ ∈ B
        rw [hz]; exact B.add_mem ha (hB _ _ hb)
      inv_mem' := fun {a} ha => by
        show z _ ∈ B
        have := hz a⁻¹ a
        rw [inv_mul_cancel, z1] at this
        rw [eq_neg_of_add_eq_zero_left this.symm]; exact B.neg_mem (hB _ _ ha) }
  have : (π.ker ⊓ K0).Normal := ⟨fun a ha b => ⟨π.normal_ker.conj_mem _ ha.1 _, by
    show z _ ∈ B
    have := hz b b⁻¹
    rw [mul_inv_cancel, z1] at this
    have e : π a = 1 := ha.1
    rw [hz, hz, map_mul, e, mul_one, add_right_comm, ← this, zero_add]; exact hB _ _ ha.2⟩⟩
  refine gen h (π.ker ⊓ K0) K0 (ho.inter hc) (fun g hg => ⟨hI g hg, zI g hg⟩) (fun g => ?_) inf_le_right zx g
  obtain ⟨a, ha⟩ := hP (π g)
  rw [← map_pow] at ha
  obtain ⟨b, hb⟩ := ht (z (g ^ l ^ a))
  have e : ∀ n : ℕ, z ((g ^ l ^ a) ^ n) = n • z (g ^ l ^ a) := fun n => by
    induction n with
    | zero => simp [z1]
    | succ n ih => rw [pow_succ', hz, ha, h1, ih, succ_nsmul']
  refine ⟨a + b, ?_⟩
  rw [pow_add, pow_mul]
  exact ⟨π.ker.pow_mem ha _, by show z _ ∈ B; rwa [e]⟩
def tl (S : Type) [AddCommGroup S] : P →* MulAut (Multiplicative (P → S)) where
  toFun p := AddEquiv.toMultiplicative
    { toFun := fun v q => v (p⁻¹ * q), invFun := fun v q => v (p * q), left_inv := fun v => by simp, right_inv := fun v => by simp, map_add' := fun _ _ => rfl }
  map_one' := by ext v q; simp
  map_mul' a b := by ext v q; simp [mul_assoc]
theorem exf [Fact l.Prime] (h : FrI l I x) (hP : IsPGroup l P) (π : Γ →* P) (ho : IsOpen (π.ker : Set Γ)) (hI : ∀ g ∈ I, π g = 1)
    (n : ℕ) (v : ι → P → ZMod (l ^ n)) : ∃ z : Γ → P → ZMod (l ^ n), IsLocallyConstant z ∧ (∀ g h q, z (g * h) q = z g q + z h ((π g)⁻¹ * q)) ∧
    (∀ g ∈ I, z g = 0) ∧ ∀ i, z (x i) = v i := by
  have : Finite (Multiplicative (P → ZMod (l ^ n)) ⋊[tl _] P) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hq : IsPGroup l (Multiplicative (P → ZMod (l ^ n)) ⋊[tl _] P) := fun a => by
    obtain ⟨k, hk⟩ := hP a.right
    have : a ^ l ^ k ∈ SemidirectProduct.rightHom.ker := by rw [MonoidHom.mem_ker, map_pow]; exact hk
    rw [← SemidirectProduct.range_inl_eq_ker_rightHom] at this
    obtain ⟨b, hb⟩ := this
    refine ⟨k + n, ?_⟩
    have : b ^ l ^ n = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow]; ext q
      rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl
    rw [pow_add, pow_mul, ← hb, ← map_pow, this, map_one]
  obtain ⟨f, ⟨f1, f2, f3⟩, -⟩ := h _ hq fun i => ⟨Multiplicative.ofAdd (v i), π (x i)⟩
  have e : SemidirectProduct.rightHom.comp f = π := (h _ hP fun i => π (x i)).unique
    ⟨Subgroup.isOpen_mono (fun a ha => by rw [MonoidHom.mem_ker] at ha ⊢; simp [ha]) f1, fun g hg => by simp [f2 g hg], fun i => by simp [f3]⟩
    ⟨ho, hI, fun _ => rfl⟩
  refine ⟨fun g => (f g).left.toAdd, (lc f f1).comp fun a => a.left.toAdd, fun g k q => ?_, fun g hg => by simp [f2 g hg], fun i => by simp [f3]⟩
  rw [← e]; simp only [map_mul]; rfl
theorem exists_continuous_fox_cocycle [CompactSpace Γ] [Fact l.Prime] (h : FrI l I x) (hP : IsPGroup l P) (π : Γ →* P) (ho : IsOpen (π.ker : Set Γ)) (hI : ∀ g ∈ I, π g = 1)
    (v : ι → P → ℤ_[l]) : ∃ z : Γ → P → ℤ_[l], Continuous z ∧ (∀ g h q, z (g * h) q = z g q + z h ((π g)⁻¹ * q)) ∧
    (∀ g ∈ I, z g = 0) ∧ ∀ i, z (x i) = v i := by
  choose z z1 z2 z3 z4 using fun n => exf h hP π ho hI n fun i q => PadicInt.toZModPow n (v i q)
  have cp : ∀ n g q, ZMod.castHom (pow_dvd_pow l n.le_succ) (ZMod (l ^ n)) (z (n + 1) g q) = z n g q := fun n g q => by
    let w : Γ → P → ZMod (l ^ n) := fun g q => ZMod.castHom (pow_dvd_pow l n.le_succ) (ZMod (l ^ n)) (z (n + 1) g q) - z n g q
    have hw : IsLocallyConstant w := ((z1 (n + 1)).prodMk (z1 n)).comp
      fun a q => ZMod.castHom (pow_dvd_pow l n.le_succ) (ZMod (l ^ n)) (a.1 q) - a.2 q
    have := uniq h hP π ho hI (fun p => AddMonoidHom.mk' (fun (v : P → ZMod (l ^ n)) q => v (p⁻¹ * q)) fun _ _ => rfl) (by simp) ⊥
      (by rintro p _ rfl; rfl) (fun v => ⟨n, by ext q; rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl⟩) w
      (fun a b => by ext q; simp only [w, z2, map_add, Pi.add_apply, AddMonoidHom.mk'_apply]; ring) (hw.isOpen_fiber 0)
      (fun g hg => by ext q; simp [w, z3 _ g hg]) (fun i => by ext q; simp [w, z4, PadicInt.cast_toZModPow]) g
    exact sub_eq_zero.1 (congrFun this q)
  have ex : ∀ g q, ∃ a : ℤ_[l], ∀ n, PadicInt.toZModPow n a = z n g q := fun g q => by
    have hi : ∀ i, (l : ℤ) ^ i ∣ ((z (i + 1) g q).val : ℤ) - ((z i g q).val : ℤ) := fun i => by
      rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← cp i g q]; simp
    exact ⟨_, fun n => by rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun i => ((z i g q).val : ℤ)) l hi]; simp⟩
  choose a ha using ex
  refine ⟨a, continuous_pi fun q => ?_, fun g k q => PadicInt.ext_of_toZModPow.1 fun n => by simp [ha, z2],
    fun g hg => funext fun q => PadicInt.ext_of_toZModPow.1 fun n => by simp [ha, z3 _ g hg],
    fun i => funext fun q => PadicInt.ext_of_toZModPow.1 fun n => by simp [ha, z4]⟩
  rw [continuous_iff_continuousAt]; intro g
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt l hε
  filter_upwards [(z1 n).eventually_eq g] with k hk
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ hn
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, ha, ha, hk, sub_self]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FoxDerivatives
