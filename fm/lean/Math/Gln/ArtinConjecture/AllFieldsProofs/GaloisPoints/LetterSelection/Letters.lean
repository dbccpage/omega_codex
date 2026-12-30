import Gln.ArtinConjecture.AllFields.GaloisPoints.NormalityAndFlatness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YLetters2
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Module ArtinAllFields.Gal.NonSpan

section Lin
variable {k W K Q r : Type} [Field k] [AddCommGroup W] [Module k W] [Finite K] [Finite Q]

theorem exists_select [Fintype r] (A : W →ₗ[k] (r × Q → k)) (B : W →ₗ[k] (K × Q → k)) (hB : Function.Surjective B)
    (hc : Nat.card (r × Q) + Nat.card r ≤ Nat.card K) :
    ∃ f : r → K, ∀ y : r × Q → k, ∃ d, A d = 0 ∧ ∀ s q, B d (f s, q) = y (s, q) := by
  classical
  have := Fintype.ofFinite K
  have := Fintype.ofFinite Q
  let V := (LinearMap.ker A).map B
  let φ := V.mkQ ∘ₗ B
  have hle : LinearMap.ker A ≤ LinearMap.ker φ := fun d hd => (Submodule.Quotient.mk_eq_zero V).2 ⟨d, hd, rfl⟩
  let ψ := ((LinearMap.ker A).liftQ φ hle) ∘ₗ (LinearMap.quotKerEquivRange A).symm.toLinearMap
  have hψ : Function.Surjective ψ := fun x => by
    obtain ⟨u, rfl⟩ := V.mkQ_surjective x
    obtain ⟨d, rfl⟩ := hB u
    exact ⟨LinearMap.quotKerEquivRange A (Submodule.Quotient.mk d), by simp [ψ, φ]⟩
  have fq : finrank k ((K × Q → k) ⧸ V) ≤ Fintype.card (r × Q) :=
    (LinearMap.finrank_le_finrank_of_surjective hψ).trans ((Submodule.finrank_le _).trans (by simp))
  obtain ⟨κ, a, -, ha, li⟩ := exists_linearIndependent' k fun x : K × Q => V.mkQ (Pi.single x 1)
  have := li.finite
  have := Fintype.ofFinite κ
  let used := Finset.univ.image fun i : κ => (a i).1
  have hu : used.card ≤ Fintype.card (r × Q) :=
    Finset.card_image_le.trans ((li.fintype_card_le_finrank).trans fq)
  obtain ⟨f⟩ : Nonempty (r ↪ (usedᶜ : Finset K)) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe, Finset.card_compl]
    simp only [Nat.card_eq_fintype_card] at hc
    omega)
  refine ⟨fun s => (f s).1, fun y => ?_⟩
  have inj : Function.Injective fun x : r × Q => ((f x.1).1, x.2) := fun x x' e => by
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (f.injective (Subtype.ext e.1)) e.2
  let y' : K × Q → k := Function.extend (fun x : r × Q => ((f x.1).1, x.2)) y 0
  have top : Submodule.span k (Set.range fun x : K × Q => V.mkQ (Pi.single x 1)) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨u, rfl⟩ := V.mkQ_surjective x
    rw [pi_eq_sum_univ' u, map_sum]
    exact sum_mem fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (show V.mkQ y' ∈ _ from (ha.trans top).ge trivial)
  have hv : y' - ∑ i, c i • Pi.single (a i) 1 ∈ V := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum, sub_eq_zero, ← hc']
    simp
  obtain ⟨d, hd, e⟩ := hv
  refine ⟨d, hd, fun s q => ?_⟩
  rw [e]
  have h0 : ∀ i, ((f s).1, q) ≠ a i := fun i h =>
    Finset.mem_compl.1 (f s).2 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, congrArg Prod.fst h.symm⟩)
  have h1 : y' ((f s).1, q) = y (s, q) := inj.extend_apply y 0 (s, q)
  simp [h1, Pi.single_eq_of_ne (h0 _)]

theorem exists_rows {I X : Type} [Fintype I] [DecidableEq I] (v : X → I → k) (h : Submodule.span k (Set.range v) = ⊤) :
    ∃ a : I → X, (Matrix.of fun i c => v (a i) c).det ≠ 0 := by
  obtain ⟨κ, a, -, ha, li⟩ := exists_linearIndependent' k v
  have := li.finite
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = Fintype.card I := by
    rw [← finrank_span_eq_card li, ha, h, finrank_top, finrank_fintype_fun_eq_card]
  let e := (Fintype.equivOfCardEq hcard).symm
  refine ⟨fun i => a (e i), ?_⟩
  have hl : LinearIndependent k (Matrix.of fun i c => v (a (e i)) c).row := li.comp _ e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hl)).ne_zero

end Lin

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev}

theorem conj_mem_inertiaOff {h : F.G} (hh : h ∈ inertiaOff F.G S.set) (g : F.G) : g * h * g⁻¹ ∈ inertiaOff F.G S.set := by
  obtain ⟨w, hw, hI⟩ := hh
  refine ⟨(g : 𝔾 p) • w, fun m => hw ((S.isLevel.1.1.smul_mem_iff g.2).1 m), ?_⟩
  simpa [Place.mem_I_smul, mul_assoc] using hI

variable (z : Point (Y n b S))

def X (g : F.G) : Mat n z.k := (z.pt.x g).y

theorem X_mul (t0 : z.pt.t = 0) (g h : F.G) : X z (g * h) = triangularAlgebraMul 0 (X z g) (X z h) := by
  rw [X, z.isPt.mul, groupMul_y_eq_algebraMul, t0]; rfl

theorem X_one : X z 1 = 1 := by rw [X, z.isPt.one]; rfl

theorem X_unr {g : F.G} (h : g ∈ inertiaOff F.G S.set) : X z g = 1 := by rw [X, z.isPt.unr g h]; rfl

theorem X_closure (t0 : z.pt.t = 0) {g : F.G} (h : g ∈ Subgroup.closure (inertiaOff F.G S.set)) : X z g = 1 := by
  induction h using Subgroup.closure_induction with
  | mem g h => exact X_unr z h
  | one => exact X_one z
  | mul g h _ _ a c => rw [X_mul z t0, a, c, orderMul_one]
  | inv g _ a =>
    have h := X_mul z t0 g g⁻¹
    rw [mul_inv_cancel, X_one, a, one_orderMul] at h
    exact h.symm

theorem X_cont : IsCont (Y n b S) (X z) := IsCont.pi fun i => IsCont.pi fun l => z.isPt.cont_y i l

theorem eventually_one (hs : z.pt.Spans) (le : S ≤ T) {W : Submodule z.k (Mat n z.k)} (hW : W ≠ ⊤) :
    ∀ᶠ T' in big F, ∃ w ∈ T'.primes, Fresh w T ∧ ∃ c, X z (c * frob w * c⁻¹) ∉ W := by
  obtain ⟨g₀, e₀, hg₀⟩ : ∃ g, F.ε g = 1 ∧ X z g ∉ W := by
    by_contra! H
    exact hW (eq_top_iff.2 (hs.ge.trans (Submodule.span_le.2 (Set.forall_mem_image.2 H))))
  have t : IsTest T {g | ∃ c, X z (c * g * c⁻¹) ∉ W} := by
    refine ⟨?_, fun g ⟨c, hc⟩ h => ⟨c * h⁻¹, by simpa [mul_assoc] using hc⟩, fun g ⟨c, hc⟩ h hh => ⟨c, ?_⟩,
      g₀, ⟨1, by simpa using hg₀⟩, e₀⟩
    · rw [show {g | ∃ c, X z (c * g * c⁻¹) ∉ W} = ⋃ c, (fun g => c * g * c⁻¹) ⁻¹' {g | X z g ∈ W}ᶜ from Set.ext fun g => by simp]
      exact isOpen_iUnion fun c =>
        ((X_cont z).isClosed_mem (W.restrictScalars (Y n b S))).isOpen_compl.preimage (by fun_prop)
    · have e : c * (g * h) * c⁻¹ = c * g * c⁻¹ * (c * h * c⁻¹) := by simp [mul_assoc]
      have u := z.isPt.unr _ (conj_mem_inertiaOff (S := S) (inertiaOff_anti le hh) c)
      rw [e, X, z.isPt.mul, u, groupMul_one]
      exact hc
  exact t.eventually

theorem eventually_batch (hs : z.pt.Spans) : ∀ (i : ℕ), i ≤ (n + 1) * (n + 1) → ∀ T : F.Lev, S ≤ T → ∀ᶠ T' in big F, T ≤ T' →
    ∃ (w : Fin i → F.Prime) (c : Fin i → F.G), Function.Injective w ∧ (∀ a, w a ∈ T'.primes ∧ Fresh (w a) T) ∧
      LinearIndependent z.k fun a => X z (c a * frob (w a) * (c a)⁻¹) := by
  intro i
  induction i with
  | zero => exact fun _ T _ => .of_forall fun T' _ => ⟨Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, linearIndependent_empty_type⟩
  | succ i ih =>
    intro hi T le
    refine big_bind ?_
    filter_upwards [ih (by omega) T le] with T1 H l
    obtain ⟨w, c, wi, hw, li⟩ := H l
    have hW : Submodule.span z.k (Set.range fun a => X z (c a * frob (w a) * (c a)⁻¹)) ≠ ⊤ := fun e => by
      have h1 := finrank_span_eq_card li
      rw [e, finrank_top, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, finrank_self] at h1
      omega
    filter_upwards [eventually_one z hs (le.trans l) hW] with T2 H2 l2
    obtain ⟨w0, m0, f0, c0, h0⟩ := H2
    refine ⟨Fin.cons w0 w, Fin.cons c0 c, Fin.cons_injective_iff.2 ⟨?_, wi⟩, fun a => ?_, ?_⟩
    · rintro ⟨a, rfl⟩; exact f0.notMem (hw a).1
    · induction a using Fin.cases with
      | zero => exact ⟨m0, fun e => f0.notMem (primes_subset.2 l e), f0.deep, f0.split⟩
      | succ a => exact ⟨primes_subset.2 l2 (hw a).1, (hw a).2⟩
    · rw [show (fun a => X z ((Fin.cons c0 c : Fin (i + 1) → F.G) a * frob ((Fin.cons w0 w : Fin (i + 1) → F.Prime) a) *
          ((Fin.cons c0 c : Fin (i + 1) → F.G) a)⁻¹)) = Fin.cons (X z (c0 * frob w0 * c0⁻¹))
            (fun a => X z (c a * frob (w a) * (c a)⁻¹)) from funext (Fin.cases rfl fun _ => rfl)]
      exact linearIndependent_finCons.2 ⟨li, h0⟩

theorem eventually_batches (hs : z.pt.Spans) : ∀ K : ℕ, ∀ᶠ T in big F, S ≤ T →
    ∃ (w : Fin K × Fin ((n + 1) * (n + 1)) → F.Prime) (c : Fin K × Fin ((n + 1) * (n + 1)) → F.G), Function.Injective w ∧
      (∀ a, w a ∈ T.primes ∧ Fresh (w a) S) ∧ ∀ i, LinearIndependent z.k fun q => X z (c (i, q) * frob (w (i, q)) * (c (i, q))⁻¹) := by
  intro K
  induction K with
  | zero => exact .of_forall fun T _ => ⟨fun a => a.1.elim0, fun a => a.1.elim0, fun a => a.1.elim0, fun a => a.1.elim0, fun a => a.elim0⟩
  | succ K ih =>
    refine big_bind ?_
    filter_upwards [ih] with T1 H l
    obtain ⟨w, c, wi, hw, li⟩ := H l
    filter_upwards [eventually_batch z hs _ le_rfl T1 l] with T2 H2 l2
    obtain ⟨w0, c0, wi0, hw0, li0⟩ := H2 l2
    refine ⟨fun a => Fin.cases (w0 a.2) (fun i => w (i, a.2)) a.1, fun a => Fin.cases (c0 a.2) (fun i => c (i, a.2)) a.1, ?_, ?_, ?_⟩
    · rintro ⟨x, q⟩ ⟨x', q'⟩ e
      induction x using Fin.cases <;> induction x' using Fin.cases <;> simp only [Fin.cases_zero, Fin.cases_succ] at e
      · rw [wi0 e]
      · exact ((hw0 q).2.notMem (e ▸ (hw _).1)).elim
      · exact ((hw0 q').2.notMem (e ▸ (hw _).1)).elim
      · have := wi e; simp_all
    · rintro ⟨x, q⟩
      induction x using Fin.cases with
      | zero => exact ⟨(hw0 q).1, fun e => (hw0 q).2.notMem (primes_subset.2 l e), (hw0 q).2.deep, (hw0 q).2.split⟩
      | succ i => exact ⟨primes_subset.2 l2 (hw (i, q)).1, (hw (i, q)).2⟩
    · exact Fin.cases li0 li

section Calc
variable {z} {d : Y n b T → z.k} {le : S ≤ T}

theorem pt_x (le : S ≤ T) (g : F.G) : ((upt n b T).x g).y.map (z.f.comp (lower n b le)) = X z g :=
  congrArg (fun P : GPt F n z.k => (P.x g).y) (z.pt_at le)

theorem t_zero (t0 : z.pt.t = 0) (le : S ≤ T) : z.f.comp (lower n b le) ∘ (upt n b T).t = 0 :=
  (congrArg GPt.t (z.pt_at le)).trans t0

def TangentValueAt (d : Y n b T → z.k) (g : F.G) : O n z.k := ev d ((upt n b T).x g).y

variable (t0 : z.pt.t = 0) (hd : d ∈ Der (z.f.comp (lower n b le)) (ts n b T))
include hd

theorem Dv_one_eq_zero : TangentValueAt d (1 : F.G) = 0 := by rw [TangentValueAt, (isLocPt_universalPoint n b T).one, El.one_y, der_one hd]

include t0

theorem tangentValueAt_mul (g h : F.G) : TangentValueAt d (g * h) = TangentValueAt d g * Ot.of 0 (X z h) + Ot.of 0 (X z g) * TangentValueAt d h := by
  rw [TangentValueAt, (isLocPt_universalPoint n b T).mul, groupMul_y_eq_algebraMul, derivation_triangularAlgebraMul (t_zero t0 le) hd]
  simp only [TangentValueAt, ev, pt_x]

theorem Dv_conj_of_X_eq_one {h : F.G} (hh : X z h = 1) (c : F.G) :
    TangentValueAt d (c * h * c⁻¹) = Ot.of 0 (X z c) * TangentValueAt d h * Ot.of 0 (X z c⁻¹) := by
  have e : TangentValueAt d (c * c⁻¹) = 0 := by rw [mul_inv_cancel, Dv_one_eq_zero hd]
  rw [tangentValueAt_mul t0 hd] at e
  rw [tangentValueAt_mul t0 hd, tangentValueAt_mul t0 hd, X_mul z t0 c h, hh, orderMul_one, Ot.of_one, mul_one, add_mul, add_right_comm, e, zero_add]

theorem Dv_tau_eq_sum {w : F.Prime} (hb : b.deg w = 1) (hw : Fresh w S) :
    TangentValueAt d (tau w) = ∑ i, d ((upt n b T).η w i) • (Ot.of 0 (X z (frob w)) - 1) ^ i.1 := by
  have e0 (i) : z.f.comp (lower n b le) ((upt n b T).η w i) = 0 := by
    have h1 : z.pt.η w = 0 := z.isPt.η_zero w fun e => hw.notMem (S.mem_primes.2 e.2)
    exact (congrArg (fun P : GPt F n z.k => P.η w i) (z.pt_at le)).trans (congrFun h1 i)
  rw [TangentValueAt, (isLocPt_universalPoint n b T).chart w hw.deep, hb, pow_one, der_orderPolyShift (t_zero t0 le) hd]
  simp only [e0, zero_smul, Finset.sum_const_zero, add_zero, ev, pt_x]

end Calc

theorem exists_prod (t0 : z.pt.t = 0) (le : S ≤ T) {ι : Type} (g : ι → F.G)
    (hg : ∀ a, g a ∈ Subgroup.closure (inertiaOff F.G S.set)) (s : Finset ι) :
    ∃ u ∈ Subgroup.closure (inertiaOff F.G S.set), ∀ d ∈ Der (z.f.comp (lower n b le)) (ts n b T), TangentValueAt d u = ∑ a ∈ s, TangentValueAt d (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, fun d hd => by simpa using Dv_one_eq_zero hd⟩
  | insert a s ha ih =>
    obtain ⟨u, hu, e⟩ := ih
    refine ⟨g a * u, mul_mem (hg a) hu, fun d hd => ?_⟩
    rw [tangentValueAt_mul t0 hd, X_closure z t0 hu, X_closure z t0 (hg a), Finset.sum_insert ha, e d hd]
    simp

theorem exists_slopes {k : Type} [Field k] (a : O n k) (x : k) :
    ∃ η : Fin (n + 1) → k, ∑ i, η i • (a - 1) ^ i.1 = x • a := by
  rcases n.eq_zero_or_pos with rfl | hn
  · refine ⟨fun _ => x * ent a 0 0, ?_⟩
    refine ent.injective (Matrix.ext fun i l => ?_)
    have h1 : ent (1 : O 0 k) = (1 : Mat 0 k) := rfl
    simp [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero l, h1]
  · refine ⟨fun i => if i.1 ≤ 1 then x else 0, ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => by simp]
    simp [← smul_add]

theorem eventually_letters (h : Clean n b S) (hb : ∀ w, b.deg w = 1) {r : Type} [Fintype r] [DecidableEq r] (g : r → F.G)
    (P : ∀ T : F.Lev, Derivation ℤ (Y n b T) (Y n b T) → Prop)
    (tame : ∀ T, Clean n b T → ∀ y : Point (Y n b T), IsFree ∅ y → (∀ v, Wild v → y.pt.Distinct v) →
      ∀ d ∈ (upt n b T).fib y.f ∅, d.1 ∈ Submodule.span y.k {d | ∃ ξ, P T ξ ∧ d = y.f ∘ ξ}) :
    ∀ᶠ T in big F, ∀ le : S ≤ T, ∃ (u : r → F.G) (ξ : r × Fin (n + 1) × Fin (n + 1) → Derivation ℤ (Y n b T) (Y n b T)),
      (∀ s, u s ∈ Subgroup.closure (inertiaOff F.G S.set)) ∧ (∀ a, P T (ξ a)) ∧
      lower n b le (Matrix.of fun a c : r × Fin (n + 1) × Fin (n + 1) =>
        ξ a (((upt n b T).x (g c.1 * u c.1)).y c.2.1 c.2.2)).det ∉ I0 n b S := by
  classical
  have := h.isPrime_I0
  obtain ⟨z, hz⟩ : ∃ z : Point (Y n b S), z.ker = I0 n b S := ⟨_, Point.ker_ofPrime _⟩
  have hzp : (p : Y n b S) ∈ z.ker := hz ▸ p_mem_I0
  obtain ⟨f0, -, hgen⟩ := h.general hzp (by have := h.dim_generic hz; omega)
  have t0 : z.pt.t = 0 := (I0_le_iff.1 hz.ge).2
  let K := Nat.card (r × (Fin (n + 1) × Fin (n + 1))) + Nat.card r
  suffices H : ∀ᶠ T in big F, S ≤ T → ∀ le : S ≤ T, _ from H.mono fun T H le => H le le
  refine big_bind ?_
  filter_upwards [eventually_batches z f0.spans K, eventually_deep] with T1 H d1 l1
  obtain ⟨w, c, wi, hw, li⟩ := H l1
  filter_upwards [eventually_free (h.toOk.mono l1 d1) ((I0_le_at l1).2 hz.ge) (by rw [z.pt_at]; exact f0.spans),
    eventually_deep] with T Hf dT l le
  have hT := h.mono le dT
  have ey : (z.at l1).at l = z.at le := by
    show (⟨(z.f.comp (lower n b l1)).comp (lower n b l)⟩ : Point (Y n b T)) = ⟨z.f.comp (lower n b le)⟩
    rw [RingHom.comp_assoc, lower_comp]
  have hy : IsFree T1.primes (z.at le) := ey ▸ Hf l
  have dist : ∀ v, Wild v → (z.at le).pt.Distinct v := fun v hv => by rw [z.pt_at]; exact (hgen v hv).2.1
  have move (η : F.Prime → Fin (n + 1) → z.k) : ∃ d, d ∈ (upt n b T).fib (z.f.comp (lower n b le)) ∅ ∧
      ∀ a, d.1 ∘ (upt n b T).η (w a) = η (w a) := by
    obtain ⟨d, hd, hwild, hJ⟩ := hy.exists_der (hT.toOk) dist (fun _ _ => 0)
      (fun v _ => ⟨fun _ => zero_mem _, fun _ _ => by simp, fun _ _ => IsCont.const 0, fun _ _ _ => rfl⟩) (fun _ => 0) η
    choose m hm he using hwild
    refine ⟨(d, fun v => if hv : Wild v then m v hv else 0), ⟨hd, fun v hv => ?_, fun v hv _ => dif_neg hv,
      by simp, fun v hv g hg i l => ?_⟩, fun a => (hJ _ (hw a).1 (hw a).2.deep.not_wild).1⟩
    · show (if hv : Wild v then m v hv else 0) ∈ tri n z.k (up v)
      rw [dif_pos hv]; exact hm v hv
    · have hv : Wild v := hv.resolve_right (Finset.notMem_empty _)
      have e : ((z.at le).pt.loc v g).y = ((upt n b T).loc v g).y.map (z.at le).f := by
        simp only [Point.pt, GPt.map, GPt.loc]
        rw [← El.map_y, map_uconj]
      show d (((upt n b T).loc v g).y i l) = algebraCommutator ((z.at le).f ∘ (upt n b T).t) (if hv : Wild v then m v hv else 0) _ i l
      have := congrFun₂ (he v hv ⟨g, hg⟩) i l
      simp only [Matrix.map_apply, zero_add, e] at this
      rw [dif_pos hv]
      exact this
  let Wd : Submodule z.k ((Y n b T → z.k) × (F.Prime → Mat n z.k)) := (upt n b T).fib (z.f.comp (lower n b le)) ∅
  have hD (d : Wd) : d.1.1 ∈ Der (z.f.comp (lower n b le)) (ts n b T) := d.2.1
  have blk (i : Fin K) : ∃ u ∈ Subgroup.closure (inertiaOff F.G S.set), ∀ d ∈ Der (z.f.comp (lower n b le)) (ts n b T),
      TangentValueAt d u = ∑ q, TangentValueAt d (c (i, q) * tau (w (i, q)) * (c (i, q))⁻¹) :=
    exists_prod z t0 le _ (fun q => Subgroup.subset_closure (conj_mem_inertiaOff (tau_off (hw (i, q)).2.notMem) _)) Finset.univ
  choose u hu eu using blk
  let B : Wd →ₗ[z.k] (Fin K × (Fin (n + 1) × Fin (n + 1)) → z.k) :=
    { toFun d a := d.1.1 (((upt n b T).x (u a.1)).y a.2.1 a.2.2)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let A : Wd →ₗ[z.k] (r × (Fin (n + 1) × Fin (n + 1)) → z.k) :=
    { toFun d a := d.1.1 (((upt n b T).x (g a.1)).y a.2.1 a.2.2)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hB : Function.Surjective B := by
    intro y
    let v (i : Fin K) (q : Fin ((n + 1) * (n + 1))) : Mat n z.k := X z (c (i, q) * frob (w (i, q)) * (c (i, q))⁻¹)
    have top (i) : Submodule.span z.k (Set.range (v i)) = ⊤ :=
      (li i).span_eq_top_of_card_eq_finrank' (by simp [Module.finrank_matrix])
    choose x hx using fun i => (Submodule.mem_span_range_iff_exists_fun z.k).1
      ((top i).ge (Submodule.mem_top (x := Matrix.of fun a e => y (i, a, e))))
    choose sl hsl using fun a => exists_slopes (Ot.of (0 : Fin n → z.k) (X z (frob (w a)))) (x a.1 a.2)
    obtain ⟨d, hd, ed⟩ := move (Function.extend w sl 0)
    refine ⟨⟨d, hd⟩, funext fun a => ?_⟩
    have hd' : d.1 ∈ Der (z.f.comp (lower n b le)) (ts n b T) := hd.1
    have key : TangentValueAt d.1 (u a.1) = Ot.of 0 (Matrix.of fun e e' => y (a.1, e, e')) := by
      rw [eu _ _ hd', ← hx, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Dv_conj_of_X_eq_one t0 hd' (X_unr z (tau_off (hw (a.1, q)).2.notMem)), Dv_tau_eq_sum t0 hd' (hb _) (hw (a.1, q)).2]
      simp_rw [show ∀ i, d.1 ((upt n b T).η (w (a.1, q)) i) = sl (a.1, q) i from fun i =>
        (congrFun (ed (a.1, q)) i).trans (congrFun (wi.extend_apply sl 0 (a.1, q)) i)]
      dsimp only [v]
      rw [hsl, mul_smul_comm, smul_mul_assoc, map_smul, X_mul z t0, X_mul z t0, Ot.of_algebraMul, Ot.of_algebraMul]
    exact congrFun₂ (congrArg ent key) a.2.1 a.2.2
  obtain ⟨pick, hpick⟩ := exists_select A B hB (by simp [K])
  refine ⟨fun s => u (pick s), ?_⟩
  let entry (a : r × Fin (n + 1) × Fin (n + 1)) : Y n b T := ((upt n b T).x (g a.1 * u (pick a.1))).y a.2.1 a.2.2
  let L : (Y n b T → z.k) →ₗ[z.k] (r × Fin (n + 1) × Fin (n + 1) → z.k) := LinearMap.funLeft z.k z.k entry
  have onto : ∀ y, ∃ d : Wd, L d.1.1 = y := by
    intro y
    let y' (s : r) : O n z.k := Ot.of 0 (X z (g s)⁻¹) * Ot.of 0 (Matrix.of fun e e' => y (s, e, e'))
    obtain ⟨d, hA, hBd⟩ := hpick fun a => ent (y' a.1) a.2.1 a.2.2
    refine ⟨d, funext fun a => ?_⟩
    have e1 : TangentValueAt d.1.1 (g a.1) = 0 := ent.injective (Matrix.ext fun e e' => congrFun hA (a.1, e, e'))
    have e2 : TangentValueAt d.1.1 (u (pick a.1)) = y' a.1 := ent.injective (Matrix.ext fun e e' => hBd a.1 (e, e'))
    have e3 : TangentValueAt d.1.1 (g a.1 * u (pick a.1)) = Ot.of 0 (Matrix.of fun e e' => y (a.1, e, e')) := by
      rw [tangentValueAt_mul t0 (hD d), e1, zero_mul, zero_add, e2]
      dsimp only [y']
      rw [← mul_assoc, ← Ot.of_algebraMul, ← X_mul z t0, mul_inv_cancel, X_one, Ot.of_one, one_mul]
    exact congrFun₂ (congrArg ent e3) a.2.1 a.2.2
  have sp : Submodule.span z.k (Set.range fun ξ : {ξ // P T ξ} => fun a => z.f (lower n b le (ξ.1 (entry a)))) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨d, rfl⟩ := onto y
    have hm : d.1.1 ∈ Submodule.span z.k {e : Y n b T → z.k | ∃ ξ, P T ξ ∧ e = z.f.comp (lower n b le) ∘ ξ} := tame T hT _ (f0.at le dT) dist _ d.2
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span L hm)
    rintro _ ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
    exact ⟨⟨ξ, hξ⟩, rfl⟩
  obtain ⟨sel, hsel⟩ := exists_rows _ sp
  refine ⟨fun a => (sel a).1, fun s => hu _, fun a => (sel a).2, fun hm => hsel ?_⟩
  rw [← hz, Point.mem_ker, ← RingHom.comp_apply, RingHom.map_det] at hm
  exact hm

end ArtinAllFieldsProofs.YLetters2
