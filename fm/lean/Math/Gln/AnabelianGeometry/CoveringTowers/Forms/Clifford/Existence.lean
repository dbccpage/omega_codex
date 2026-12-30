import Gln.AnabelianGeometry.CoveringTowers.Forms.Clifford.Basic
import Gln.AnabelianGeometry.CoveringTowers.Forms.TypeSteps

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Clifford

open Matrix Forms

section Inertia

variable {E K : Type} [Group E] [Field K] {P : Subgroup E} [P.Normal] {n : ℕ}
  (r : P →* Matrix (Fin n) (Fin n) K)

theorem conjRep_mul (a b : E) : conjRep r (a * b) = conjRep (conjRep r b) a :=
  MonoidHom.ext fun x => by simp [conjRep_apply, mul_assoc]

theorem conjRep_coe (a x : P) : conjRep r a x = r (a⁻¹ * x * a) := conjRep_apply ..

def inertia : Subgroup E where
  carrier := {e | ∀ x, (conjRep r e x).trace = (r x).trace}
  one_mem' x := by simp [conjRep_apply]
  mul_mem' ha hb x := by rw [conjRep_mul, conjRep_apply, hb, ← conjRep_apply, ha]
  inv_mem' ha x := by rw [conjRep_apply, ← ha]; simp [conjRep_apply, mul_assoc]

theorem le_inertia : P ≤ inertia r := fun a ha x => by
  rw [conjRep_coe r ⟨a, ha⟩, map_mul, trace_mul_comm, ← map_mul, mul_inv_cancel_left]

variable {r} [TopologicalSpace E] (hr : IsIrreducibleRep r)

include hr

theorem exists_intertwiner [IsAlgClosed K] (e : E) : ∃ U : Matrix (Fin n) (Fin n) K,
    U.det = 1 ∧ (e ∈ inertia r → ∀ x, r x * U = U * conjRep r e x) := by
  by_cases he : e ∈ inertia r
  · obtain ⟨u, hu⟩ := Burnside.exists_conj_of_trace_eq r (conjRep r e) hr.span he
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq u.val.det hr.pos
    refine ⟨c • u⁻¹.val, ?_, fun _ x => ?_⟩
    · rw [det_smul, Fintype.card_fin, hc, ← det_mul, u.mul_inv, det_one]
    · rw [hu, Matrix.smul_mul, Matrix.mul_smul, mul_assoc, u.inv_mul_cancel_left]
  · exact ⟨1, det_one, fun h => (he h).elim⟩

variable [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E]

theorem exists_openNormal_le_inertia : ∃ (W : Subgroup E) (_ : W.Normal), IsOpen (W : Set E) ∧
    W ≤ inertia r ∧ ∀ x y : P, (x.1 : E ⧸ W) = y.1 → r x = r y := by
  obtain ⟨W, hW⟩ :=
    (IsOpenIn.map_subtype (W := r.ker) (hr.isLocallyConstant.isOpen_fiber 1)).exists_openNormal
  have key (x y : P) (h : (x.1 : E ⧸ W.toSubgroup) = y.1) : r x = r y :=
    r.eq_iff.2 ((Subgroup.mem_map_iff_mem P.subtype_injective).1
      (hW ⟨QuotientGroup.eq.1 h.symm, (y⁻¹ * x).2⟩))
  refine ⟨W.toSubgroup, inferInstance, W.isOpen, fun w hw x => ?_, key⟩
  rw [conjRep_apply, key _ x (by simp [(QuotientGroup.eq_one_iff w).2 hw])]

theorem exists_projective [IsAlgClosed K] : ∃ (T : E → Matrix (Fin n) (Fin n) K) (m : ℕ), 0 < m ∧
    IsLocallyConstant T ∧ (∀ e, (T e).det ^ m = 1) ∧ (∀ (x : P) e, T (x * e) = r x * T e) ∧
    ∀ e ∈ inertia r, ∀ x, r x * T e = T e * conjRep r e x := by
  obtain ⟨W, _, hW, hle, hrW⟩ := exists_openNormal_le_inertia hr
  have := W.quotient_finite_of_isOpen hW
  choose U hdet hU using exists_intertwiner hr
  let s (e : E) : E := (e : E ⧸ P ⊔ W).out
  have (e : E) : ∃ x : P, (x.1 : E ⧸ W) = e * (s e : E ⧸ W)⁻¹ := by
    obtain ⟨x, hx, w, hw, h⟩ := Subgroup.mem_sup_of_normal_right.1
      (QuotientGroup.eq_iff_div_mem.1 (QuotientGroup.out_eq' (e : E ⧸ P ⊔ W)).symm)
    exact ⟨⟨x, hx⟩, by rw [← QuotientGroup.mk_mul_of_mem x hw, h, div_eq_mul_inv]; rfl⟩
  choose k hk using this
  refine ⟨fun e => r (k e) * U (s e), W.index, Nat.card_pos,
    isLocallyConstant_of_le_periods hW fun w hw e => ?_, fun e => ?_, fun x e => ?_, fun e he x => ?_⟩
    <;> beta_reduce
  · have : s (e * w) = s e :=
      congrArg Quotient.out (QuotientGroup.mk_mul_of_mem e (Subgroup.mem_sup_right hw))
    rw [this, hrW _ (k e) (by rw [hk, hk, this, QuotientGroup.mk_mul_of_mem e hw])]
  · rw [det_mul, hdet, mul_one, ← det_pow, ← map_pow,
      hrW (k e ^ W.index) 1 ((QuotientGroup.eq_one_iff _).2 (W.pow_index_mem _)), map_one, det_one]
  · have : s (x * e) = s e := congrArg Quotient.out (QuotientGroup.eq_iff_div_mem.2
      (Subgroup.mem_sup_left (by simp)))
    rw [this, ← mul_assoc, ← map_mul, hrW _ (x * k e) (by simp [hk, this, mul_assoc])]
  · have hs : s e ∈ inertia r := (mul_mem_cancel_left (inv_mem he)).1
      (sup_le (le_inertia r) hle (QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm))
    have : conjRep r e x = conjRep r (s e) ((k e)⁻¹ * (x * k e)) := by
      simp only [conjRep_apply]
      exact hrW _ _ (by simp [hk, mul_assoc])
    rw [this, mul_assoc, ← hU _ hs, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel_left]

end Inertia

variable {p : ℕ} [Fact p.Prime] {Δ : Type} [Group Δ] [TopologicalSpace Δ] {G : ProfiniteGrp.{0}}
  {X : Extension Δ G} {n : ℕ} {r : X.kernel →* Matrix (Fin n) (Fin n) (PadicAlgCl p)}

section

variable (X) (B : OpenSubgroup G)

def projOver : B.toSubgroup.comap X.proj.toMonoidHom →ₜ* B.toSubgroup :=
  ⟨X.proj.toMonoidHom.subgroupComap _, (X.proj.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem projOver_surjective : Function.Surjective (projOver X B) :=
  MonoidHom.subgroupComap_surjective _ _ X.proj_surjective

theorem compactSpace_over : CompactSpace (B.toSubgroup.comap X.proj.toMonoidHom) :=
  isCompact_iff_compactSpace.1 (B.isClosed.preimage X.proj.continuous).isCompact

end

theorem exists_comap_eq_inertia (hr : IsIrreducibleRep r) :
    ∃ B : OpenSubgroup G, B.toSubgroup.comap X.proj.toMonoidHom = inertia r := by
  obtain ⟨W, _, hW, hle, -⟩ := exists_openNormal_le_inertia hr
  exact ⟨⟨(inertia r).map X.proj.toMonoidHom,
    Profinite.isOpenMap_of_surjective X.proj X.proj_surjective _ (Subgroup.isOpen_mono hle hW)⟩,
    Subgroup.comap_map_eq_self (le_inertia r)⟩

variable (r) in
structure Extends (θ : ArtinType p X) : Prop where
  character : ∀ x : X.kernel, θ.character x = (r x).trace
  domain : θ.domain = inertia r

theorem exists_factorSet (hr : IsIrreducibleRep r) {T : X.group → Matrix (Fin n) (Fin n) (PadicAlgCl p)}
    (hu : ∀ e, IsUnit (T e)) (hl : ∀ (x : X.kernel) e, T (x * e) = r x * T e)
    (hT : ∀ e ∈ inertia r, ∀ x, r x * T e = T e * conjRep r e x) {a b : X.group} (ha : a ∈ inertia r)
    (hb : b ∈ inertia r) : ∃ c : (PadicAlgCl p)ˣ, ∀ e f, X.proj e = X.proj a → X.proj f = X.proj b →
      T e * T f = c.val • T (e * f) := by
  have := NeZero.of_pos hr.pos
  have right {e} (he : e ∈ inertia r) (y : X.kernel) : T (e * y) = T e * r y := by
    simpa [conjRep_apply, mul_assoc] using (hl (MulAut.conjNormal e y) e).trans (hT e he _)
  obtain ⟨c, hc⟩ := Burnside.exists_eq_smul_of_intertwines (a := T a * T b) (hr.conj (a * b)).span
    (hu (a * b)) (fun x => (hT _ (mul_mem ha hb) x).symm) fun x => by
      rw [conjRep_mul, conjRep_apply, mul_assoc, ← hT b hb, ← conjRep_apply, ← mul_assoc, ← hT a ha,
        mul_assoc]
  refine ⟨.mk0 c (left_ne_zero_of_smul (hc ▸ ((hu a).mul (hu b)).ne_zero)), fun e f he hf => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x : X.kernel, x * a = e := ⟨⟨e * a⁻¹, by simp [he]⟩, by simp⟩
  obtain ⟨y, rfl⟩ : ∃ y : X.kernel, b * y = f := ⟨⟨b⁻¹ * f, by simp [hf]⟩, by simp⟩
  rw [mul_assoc, ← mul_assoc a, hl, hl, right hb, right (mul_mem ha hb), mul_assoc, ← mul_assoc (T a)]
  simp [hc]

theorem exists_extends_of_tate (hG : SatisfiesTate p G) (hr : IsIrreducibleRep r) : ∃ θ, Extends r θ := by
  obtain ⟨B, hB⟩ := exists_comap_eq_inertia hr
  obtain ⟨T, m, hm, hT, hdet, hl, hconj⟩ := exists_projective hr
  have := NeZero.of_pos hr.pos
  have := compactSpace_over X B
  have hu (e) : IsUnit (T e) := (isUnit_iff_isUnit_det _).2 (.of_pow_eq_one (hdet e) hm.ne')
  have cancel (e) {a b : (PadicAlgCl p)ˣ} (h : a.val • T e = b.val • T e) : a = b :=
    Units.ext (smul_left_injective _ (hu e).ne_zero h)
  let π : B.toSubgroup.comap X.proj.toMonoidHom →ₜ* B := projOver X B
  have hπ : Function.Surjective π := projOver_surjective X B
  obtain ⟨c, hc⟩ : ∃ c : B → B → (PadicAlgCl p)ˣ, ∀ e f, (c (π e) (π f)).val • T ↑(e * f) = T e * T f := by
    have : ∀ γ δ : B, ∃ c : (PadicAlgCl p)ˣ, ∀ e f, X.proj e = γ → X.proj f = δ →
        T e * T f = c.val • T (e * f) :=
      hπ.forall₂.2 fun a b => exists_factorSet hr hu hl hconj (hB.le a.2) (hB.le b.2)
    choose c hc using this
    exact ⟨c, fun e f => (hc _ _ e f rfl rfl).symm⟩
  have hT' : IsLocallyConstant fun e : B.toSubgroup.comap X.proj.toMonoidHom => T e :=
    hT.comp_continuous continuous_subtype_val
  have hlc : IsLocallyConstant (Function.uncurry c ∘ Prod.map π π) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
      filter_upwards [(hT'.comp_continuous continuous_mul).eventually_eq z,
        ((hT'.comp_continuous continuous_fst).mul (hT'.comp_continuous continuous_snd)).eventually_eq z]
        with w h h'
      exact cancel ↑(w.1 * w.2) ((hc _ _).trans (h'.trans ((hc _ _).symm.trans (congrArg _ h.symm))))
  obtain ⟨b, hb, hcb⟩ := hG B c (n * m) (Nat.mul_pos hr.pos hm)
    (hπ.forall₂.2 fun e f => Units.ext <| by
      simpa [mul_pow, hdet, pow_mul] using congrArg (·.det ^ m) (hc e f))
    (fun s => (Topology.IsQuotientMap.of_surjective_continuous (hπ.prodMap hπ)
      (π.continuous.prodMap π.continuous)).isOpen_preimage.1 (hlc s))
    (hπ.forall₃.2 fun x y z => cancel ↑(x * y * z) <| by
      rw [← map_mul, ← map_mul, Units.val_mul, Units.val_mul, mul_smul, mul_smul, hc, mul_assoc x, hc,
        ← Matrix.smul_mul, ← Matrix.mul_smul, hc, hc, mul_assoc])
  let t e := (b (π e))⁻¹.val • T e
  have hmul (e f) : t (e * f) = t e * t f := by
    simp only [t, smul_mul_smul_comm, ← hc, smul_smul, ← Units.val_mul, ← mul_inv, ← hcb, map_mul]
    rw [_root_.mul_inv_rev, inv_mul_cancel_right]
  have h1 : t 1 = 1 := (IsUnit.mul_eq_left ((hu _).smul (b (π 1))⁻¹)).1
    ((hmul 1 1).symm.trans (congrArg t (mul_one 1)))
  refine ⟨⟨B, n, ⟨⟨t, h1⟩, hmul⟩,
    ((hb.comp_continuous π.continuous).comp₂ hT' fun a A => a⁻¹.val • A).isOpen_fiber 1⟩, fun x => ?_, hB⟩
  have hx := hB.ge (le_inertia r x.2)
  refine (Function.extend_val_apply hx).trans (congrArg trace (?_ : t ⟨x, hx⟩ = r x))
  rw [← mul_one (r x), ← h1]
  simp only [t, show π ⟨x, hx⟩ = 1 from Subtype.ext x.2, map_one, Matrix.mul_smul, ← hl, Subgroup.coe_one,
    mul_one]

theorem exists_extends_of_splitting {s : G →ₜ* X.group} (hs : ∀ γ, X.proj (s γ) = γ)
    (hr : IsIrreducibleRep r) (hn : n = 1) :
    ∃ θ : ArtinType p X, θ.IsTrivialOn s.toMonoidHom.range ∧ Extends r θ := by
  subst hn
  obtain ⟨B, hB⟩ := exists_comap_eq_inertia hr
  let k (e : X.group) : X.kernel := ⟨(s (X.proj e))⁻¹ * e, by simp [hs]⟩
  have hk (x : X.kernel) : k x = x := by simp [k, show X.proj x = 1 from x.2]
  refine ⟨⟨B, 1, ⟨⟨fun e => r (k e), (congrArg r (hk 1)).trans r.map_one⟩, fun e f => ?_⟩,
    (hr.isLocallyConstant.comp_continuous (Continuous.subtype_mk (by fun_prop) _)).isOpen_fiber 1⟩,
    ?_, fun x => ?_, hB⟩
  · have hf : s (X.proj f) ∈ inertia r := hB.le (show X.proj _ ∈ B from (hs _).symm ▸ f.2)
    have : conjRep r (s (X.proj f)) (k e) = r (k e) := by
      simpa [← Matrix.ext_iff, trace_fin_one] using hf (k e)
    show r (k (e * f)) = r (k e) * r (k f)
    rw [← this, conjRep_apply, ← map_mul]
    exact congrArg r (by simp [k, mul_assoc])
  · rintro ⟨e, _⟩ ⟨γ, rfl : s γ = e⟩
    exact (congrArg r (by simp [k, hs])).trans r.map_one
  · exact (Function.extend_val_apply (hB.ge (le_inertia r x.2))).trans (congrArg (r · |>.trace) (hk x))

theorem exists_system (Q : ArtinType p X → Prop)
    (h : ∀ n (r : X.kernel →* Matrix (Fin n) (Fin n) (PadicAlgCl p)), IsIrreducibleRep r →
      ∃ θ, Q θ ∧ Extends r θ) : ∃ Θ : ArtinSystem p X, ∀ i, Q (Θ.type i) := by
  let S : Setoid (ArtinType p X) :=
    ⟨fun θ θ' => ∃ e, ∀ x ∈ X.kernel, θ.character x = θ'.character (e⁻¹ * x * e), fun _ => ⟨1, by simp⟩,
      fun ⟨e, he⟩ => ⟨e⁻¹, fun x hx => by
        rw [he _ (Subgroup.Normal.conj_mem' inferInstance x hx _)]; simp [mul_assoc]⟩,
      fun ⟨e, he⟩ ⟨f, hf⟩ => ⟨e * f, fun x hx => by
        rw [he x hx, hf _ (Subgroup.Normal.conj_mem' inferInstance x hx _)]; simp [mul_assoc]⟩⟩
  let I := {c : Quotient S // ∃ θ, ⟦θ⟧ = c ∧ Q θ ∧
    ∃ r : X.kernel →* Matrix (Fin θ.dim) (Fin θ.dim) (PadicAlgCl p), IsIrreducibleRep r ∧ Extends r θ}
  choose θ hθ hQ r hr he using fun i : I => i.2
  refine ⟨⟨I, θ, fun i => (hr i).pos,
    fun i => ⟨⟨r i, (hr i).isLocallyConstant.continuous⟩, (hr i).span, (he i).character⟩,
    fun i e hi => (he i).domain.ge fun x => ?_, fun n r' hn ho hs => ?_⟩, hQ⟩
  · simpa only [conjRep_apply, ← (he i).character] using hi x x.2
  have hr' : IsIrreducibleRep r' := ⟨hn, isLocallyConstant_of_isOpen_ker ho, hs⟩
  obtain ⟨θ', hQ', he'⟩ := h n r' hr'
  obtain rfl : θ'.dim = n := by simpa using he'.character 1
  refine (existsUnique_congr fun i => ?_).1 (existsUnique_eq' (a' := (⟨_, θ', rfl, hQ', r', hr', he'⟩ : I)))
  simp only [← he'.character, Subtype.forall]
  rw [Subtype.ext_iff, ← hθ i]
  exact Quotient.eq

end MainClauses.AnabelianReciprocity.Tower.Clifford
