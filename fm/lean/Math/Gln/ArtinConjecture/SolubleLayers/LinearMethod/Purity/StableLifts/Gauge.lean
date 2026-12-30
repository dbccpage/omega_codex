import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.StableLifts.Tensor
noncomputable section
namespace ArtinSoluble.L.Purity₂.StableLifts
open PreBlocks
set_option linter.unusedSectionVars false
variable {k Γ ι E : Type} [Field k] [CharZero k] [Group Γ] [AddCommGroup E] [Module k E] {B : Blocks k Γ} {N M L : Subgroup Γ}
  {F : Subgroup Γ → (Γ → kˣ) → B.Pt → k} {f : B.Pt → k} {T : Set B.S} {x y e W : B.Pt} {φ ψ : B.X → k} {G : B.Mat} {s s' : B.S}
  {D : B.X → B.Pt}

theorem exists_gauge (ga : Galois N ⊤) (sa : Sat T) (hf : B.IsForm N 1 f) (hx : Inv N x) (ne : f x ≠ 0) (l : B.Lifts N 1 T f x G) (sym : B.Symmetric N T G)
    (m : D ∈ EquivariantTensors N ⊤ T) (z : f (x + pt D) = 0) {s₀} (h₀ : s₀ ∈ T) (E : B.S → B.Pt) (hE : ∀ g : Γ, ∀ s ∈ T, E (g • s) = tr g (E s))
    (live : ∀ s ∈ T, B.IsCol N 1 s (E s) ∧ ∃ φ, B.IsRow N 1 s φ ∧ f (x + pt D + φ • E s) ≠ 0) :
    ∃ G', Eqv N ⊤ G' ∧ B.Lifts N 1 T f x G' ∧ ∃ ψ ≠ 0, Ker ⊤ ψ G' D := by
  have := hf.finite
  have h := eqv_self sym.1
  obtain ⟨u, u0, ku⟩ := (zero_iff h ga sa hf hx ne l (mem_equivariantTensors_of_top m)).1 z
  have one : ∀ s ∈ T, ∀ ψ, Ker N ψ G D → G s (E s) ψ = 0 → ψ = 0 := fun s i ψ k e => by_contra fun n => by
    obtain ⟨b, φ, a, c⟩ := live s i
    exact c (by simpa [add_assoc] using (zero_iff h ga sa hf hx ne l (add_mem (mem_equivariantTensors_of_top m) (gen_mem ga le_rfl sa ⟨i, a, b⟩))).2 ⟨ψ, n, k.1, fun r => by
      simpa [h.gen ga le_rfl a b k.1, loc, cut_eq b.on, e] using k.2 r⟩)
  obtain ⟨a, ea, a0⟩ : ∃ a : B.S → k, (∀ s ∈ T, a s = G s (E s) u) ∧ ∀ s ∉ T, a s = 0 := ⟨T.indicator fun s => G s (E s) u, by simp +contextual, by simp +contextual⟩
  have na : ∀ s ∈ T, a s ≠ 0 := fun s i => ea s i ▸ mt (one s i u ku) u0
  have ia : Inv N a := fun g j s => (em (s ∈ T)).elim (fun i => by rw [ea s i, ea _ ((sa g s).2 i), hE g s i, sym.1 g j, (col_inv (live s i).1).tr_eq j])
    fun n => by rw [a0 s n, a0 _ ((sa g s).not.2 n)]
  have sc : ∀ {c : B.S → k} {s φ}, Inv N c → B.IsRow N 1 s φ → c ∘ B.slot * φ = c s • φ := fun {c s φ} i a => funext fun r =>
    (em (B.slot r ∈ orb N s)).elim (fun o => by simp [i.eq o]) fun n => by simp [a.on r n]
  have im : ∀ {c : B.S → k} {φ}, Inv N c → Inv N φ → Inv N (c ∘ B.slot * φ) := fun a b l j r => by simp [B.slot_smul, a l j, b l j]
  let G' : B.Mat := fun s => (a s)⁻¹ • (G s).compl₂ (.mulLeft k (a ∘ B.slot))
  have eG : ∀ s e φ, G' s e φ = (a s)⁻¹ * G s e (a ∘ B.slot * φ) := fun _ _ _ => rfl
  have au : a ∘ B.slot * (a⁻¹ ∘ B.slot * u) = u := funext fun r => (em (B.slot r ∈ T)).elim (fun i => by simp [na _ i]) fun n => by simp [ku.on m.2.1 r n]
  suffices key : ∀ g : Γ, (∀ s e φ, B.IsCol N 1 s e → Inv N φ → G' (g • s) (tr g e) (tr g φ) = G' s e φ) ∧ ∀ r, (a⁻¹ ∘ B.slot * u) (g • r) = (a⁻¹ ∘ B.slot * u) r by
    refine ⟨G', fun g _ => (key g).1, fun n s φ e ok => ?_, _, right_ne_zero_of_mul (au.trans_ne u0), fun g _ => (key g).2, fun r => by simp [eG, au, ← mul_add, ku.2 r]⟩
    rw [l n s φ e ok]; congr 1
    convert Matrix.det_one_add_mul_comm (.of fun i j => a (s j) * G (s i) (e i) (φ j)) (.diagonal fun i => (a (s i))⁻¹) using 3 <;> ext i j
    · simp [mul_right_comm _ _ (a _)⁻¹, na _ (ok j).1]
    · simp [eG, sc ia (ok j).2.1]
  intro g
  obtain ⟨c, ic, hc⟩ := sym.2 g
  let d := fun s => (c s : k)⁻¹
  have id : Inv N d := fun l j s => by simp [d, ic l j]
  have tw : ∀ s ∈ T, ∀ e φ, B.IsCol N 1 s e → Inv N φ → B.VanishesOutsideSlots T φ → G (g • s) (tr g e) φ = c s * G s e (d ∘ B.slot * tr g⁻¹ φ) := fun s i e φ he j o => by
    obtain ⟨n, v, hv, -, sum⟩ := cut_sum (T := T) (u := tr g⁻¹ φ) N fun r n => o _ (by rwa [B.slot_smul, sa])
    have : φ = ∑ a, tr g (cut (orb N (v a)) (tr g⁻¹ φ)) := funext fun r => by simpa [tr] using (congrFun sum (g⁻¹ • r)).symm
    rw [← sum, Finset.mul_sum, map_sum, Finset.mul_sum]
    nth_rw 1 [this, map_sum]
    refine Fintype.sum_congr _ _ fun a => ?_
    have row := cut_row (j.tr (g := g⁻¹) ga trivial) (v a)
    rw [hc s i _ (hv a) e _ he row, sc id row, map_smul, div_eq_mul_inv, mul_assoc]; rfl
  have kg : Ker N (d ∘ B.slot * tr g⁻¹ u) G D := ⟨im id (ku.1.tr ga trivial), fun r => by
    by_cases i : B.slot r ∈ T
    · have := ku.2 (g • r)
      rw [B.slot_smul, m.2.2 g trivial, tw _ i _ _ (m.1 r) ku.1 (ku.on m.2.1)] at this
      simp [tr, eq_neg_of_add_eq_zero_left this, d]
    · simp [tr, m.2.1 r i, ku.on m.2.1 (g • r) (by rwa [B.slot_smul, sa])]⟩
  obtain ⟨μ, eμ⟩ : ∃ μ : k, d ∘ B.slot * tr g⁻¹ u = μ • u := by
    generalize d ∘ B.slot * tr g⁻¹ u = v at kg
    exact ⟨G s₀ (E s₀) v / a s₀, sub_eq_zero.1 (one s₀ h₀ _ ⟨kg.1.sub (ku.1.smul _), fun r => by
      simp; linear_combination kg.2 r - G s₀ (E s₀) v / a s₀ * ku.2 r⟩ (by simp [← ea _ h₀, na _ h₀]))⟩
  have ag : ∀ s, a (g • s) = c s * (μ * a s) := fun s => (em (s ∈ T)).elim
    (fun i => by rw [ea s i, ea _ ((sa g s).2 i), hE g s i, tw s i _ _ (live s i).1 ku.1 (ku.on m.2.1), eμ, map_smul]; rfl) fun n => by simp [a0 s n, a0 _ ((sa g s).not.2 n)]
  have μ0 : μ ≠ 0 := fun e => na _ ((sa g _).2 h₀) (by simp [ag, e])
  refine ⟨fun s e φ he j => ?_, fun r => ?_⟩
  · rw [eG, eG, ag]
    by_cases i : s ∈ T
    · rw [tw s i e _ he (im ia (j.tr ga trivial)) fun r n => by simp [a0 _ n],
        show d ∘ B.slot * tr g⁻¹ (a ∘ B.slot * tr g φ) = μ • (a ∘ B.slot * φ) by ext; simp [tr, d, B.slot_smul, ag, mul_assoc]]
      simp [mul_assoc, μ0]
    · simp [a0 s i]
  · have : (c (B.slot r) : k)⁻¹ * u (g • r) = μ * u r := by simpa [tr] using congrFun eμ r
    simp [B.slot_smul, ag, mul_assoc, this, μ0]

theorem ratio {U : Submodule k E} {Φ g Ψ : E → k} (pΦ : Pol U Φ) (pg : Pol U g) (pΨ : Pol U Ψ) (Φ0 : Φ 0 = 1) (sub : ∀ z ∈ U, Φ z = 0 → g z * Ψ z = 0) {w} (hw : w ∈ U)
    (Φw : Φ w = 0) (Ψw : Ψ w ≠ 0) : ∃ S : Submodule k E, (∀ y ∈ S, g y = g 0 * Φ y) ∧ ∀ y ∈ U, (∀ z (t : k), Φ (z + t • y) = Φ z + t * (Φ (z + y) - Φ z)) →
      (∀ z ∈ U, ∀ t : k, g (z + t • y) = g z + t * (g (z + y) - g z)) → g (w + y) ≠ 0 → y ∈ S := by
  have pq := fun {y} (m : y ∈ U) => ((pg.shift m).mul pΦ).sub (pg.mul (pΦ.shift m))
  refine ⟨{
    carrier := {y | y ∈ U ∧ ∀ t : k, ∀ z ∈ U, g (z + t • y) * Φ z - g z * Φ (z + t • y) = 0}
    zero_mem' := by simp
    smul_mem' := fun c y h => ⟨U.smul_mem c h.1, fun t => by rw [smul_smul]; exact h.2 _⟩
    add_mem' := fun {x y} a b => ⟨add_mem a.1 b.1, fun t => (pΦ.shift (U.smul_mem t a.1)).cancel (pq (U.smul_mem t (add_mem a.1 b.1))) (neg_mem (U.smul_mem t a.1)) (by simp [Φ0])
      fun z m => by
        rw [smul_add, ← add_assoc]
        linear_combination Φ z * b.2 t _ (add_mem m (U.smul_mem t a.1)) + Φ (z + t • x + t • y) * a.2 t z m⟩ },
    fun y h => by simpa [Φ0, sub_eq_zero] using h.2 1 0 (zero_mem _), fun y hy aΦ ag ne => ⟨hy, fun t z m => ?_⟩⟩
  suffices g (z + y) * Φ z - g z * Φ (z + y) = 0 by rw [aΦ, ag z m]; linear_combination t * this
  by_contra n
  obtain ⟨z, m, τ, a, b, c⟩ := project pΦ pΨ (pq hy) hw hy Φw (fun e => by
    obtain ⟨P, eP⟩ := pΨ.line hw hy
    have := coeff_one (P := 0) (Q := .C (g (w + y)) * P) fun t => by
      have := sub _ (add_mem hw (U.smul_mem t hy)) (by simp [aΦ, e, Φw])
      rw [ag w hw, eq_zero_of_ne_zero_of_mul_right_eq_zero Ψw (sub w hw Φw), eP] at this
      rw [Polynomial.eval_zero, Polynomial.eval_C_mul]; linear_combination -this
    simp [← eP, ne, Ψw] at this) Ψw m n
  have := eq_zero_of_ne_zero_of_mul_right_eq_zero b (sub _ (add_mem m (U.smul_mem τ hy)) ((aΦ z τ).trans a))
  rw [ag z m] at this
  exact c (by linear_combination (g (z + y) - g z) * a - (Φ (z + y) - Φ z) * this)

theorem Good.stable [IsAlgClosed k] (g : Good N F T W) (t : B.Tower N ⊤ 1 F) (sa : Sat T) (hx : Inv (⊤ : Subgroup Γ) x) (on : B.VanishesOutsideSlots T (W - x)) (ne : F N 1 x ≠ 0)
    (l : B.Lifts N 1 T (F N 1) x G) (sym : B.Symmetric N T G) : ∃ G', B.Stable N G' ∧ ∀ M, N ≤ M → Reach ⊤ M → B.Lifts M 1 T (F M 1) x G' := by
  have hN := WreathDefect.top t
  have hK := form t le_top .refl
  have := hN.finite
  have ga := t.galois
  obtain ⟨D, m, -, same⟩ := exists_equivariantTensor_of_move ga hx g.inv on
  obtain ⟨s₀, h₀⟩ := g.nonempty
  replace g : Good N F T (x + pt D) := by
    obtain ⟨Ψ, p, eq, -⟩ := g.cofactor
    obtain ⟨e, φ, a, b, n⟩ := g.existsRowColNeZero s₀ h₀
    have z : F ⊤ 1 (x + pt D) = 0 := by simpa [g.zero] using same le_top hK .zero
    exact ⟨hx.add (pt_inv m), z, g.nonempty, ⟨Ψ, p, eq, ((deriv_iff t le_top hK p eq (hx.add (pt_inv m)) z a b).1
      ((same le_rfl hN (cut_inv ((a.inv_smul b).mono le_top) fun _ m _ => smul_mem_orb m)).trans_ne (g.at t le_rfl t.reach a b n).2.1)).2⟩,
      fun s i => have ⟨e, φ, a, b, n⟩ := g.existsRowColNeZero s i; ⟨e, φ, a, b, (same le_top hK (a.inv_smul b)).trans_ne n⟩⟩
  have : ∀ o : Set B.S, ∃ e φ, ∀ s ∈ T, orb (⊤ : Subgroup Γ) s = o → B.IsRow ⊤ 1 s φ ∧ B.IsCol ⊤ 1 s e ∧ F ⊤ 1 (x + pt D + φ • e) ≠ 0 := fun o => by
    by_cases h : ∃ s ∈ T, s ∈ o
    · obtain ⟨s, i, j⟩ := h
      obtain ⟨e, φ, a, b, n⟩ := g.existsRowColNeZero s i
      exact ⟨e, φ, by rintro _ _ rfl; exact ⟨a.of_mem j, b.of_mem j, n⟩⟩
    · exact ⟨0, 0, fun s i e => (h ⟨s, i, e ▸ mem_orb_self⟩).elim⟩
  choose E R a b n using this
  have row := fun M s i => cut_row (L := M) ((row_inv (a _ s i rfl)).mono le_top) s
  have col := fun M s i => cut_col (L := M) (b _ s i rfl).mem ((col_inv (b _ s i rfl)).mono le_top) s
  have gM := fun {M} (le : N ≤ M) r s i => g.at t le r (a _ s i rfl) (b _ s i rfl) (n _ s i rfl)
  obtain ⟨G, h, l, u, u0, ku⟩ := exists_gauge ga sa hN (hx.mono le_top) ne l sym m (gM le_rfl t.reach s₀ h₀).1 h₀ (fun s => cut (orb N s) (E (orb (⊤ : Subgroup Γ) s)))
    (fun γ s i => by rw [orb_top, ← cut_tr ga, (col_inv (b _ s i rfl)).tr_eq trivial]) fun s i => ⟨col N s i, _, row N s i, by rw [cut_mul]; exact (gM le_rfl t.reach s i).2.1⟩
  refine ⟨_, h.stable ga, fun M le r => ?_⟩
  have hM := form t le r
  have := hM.finite
  have xM : Inv M x := hx.mono le_top
  obtain ⟨A⟩ := exists_bas M T
  obtain ⟨Ψ, p, eq, nΨ⟩ := (gM le r s₀ h₀).2.2
  obtain ⟨S, val, mem⟩ := ratio (U := EquivariantTensors N M T) (A.pol (G := G)) ((pol hM).comp xM pt fun _ => pt_inv) (p.comp xM pt fun _ => pt_inv) (by simp [Bas.det])
    (fun C k z => (eq _ (xM.add (pt_inv k))).symm.trans ((zero_iff h.of_top ga sa hN (hx.mono le_top) ne l ⟨k.1, k.2.1, fun l j => k.2.2 l (le j)⟩).2
      (((A.det_eq_zero h.of_top ga le sa k).1 z).imp fun _ k => ⟨k.1, k.2.1.mono le, k.2.2⟩))) (mem_equivariantTensors_of_top m)
    ((A.det_eq_zero h.of_top ga le sa (mem_equivariantTensors_of_top m)).2 ⟨u, u0, ku.1.mono le_top, ku.2⟩) nΨ
  suffices ∀ s ∈ T, ∀ φ e, B.IsRow M 1 s φ → B.IsCol M 1 s e → gen N φ e ∈ S from fun _ s φ e ok => by
    simpa [A.det_sum h.of_top ga le sa ok] using val _ (sum_mem (t := .univ) fun i _ => this _ (ok i).1 _ _ (ok i).2.1 (ok i).2.2)
  intro s i φ e hφ he
  have good : ∀ {φ e}, B.IsRow M 1 s φ → B.IsCol M 1 s e → F M 1 (x + pt D + φ • e) ≠ 0 → gen N φ e ∈ S := fun a b n =>
    mem _ (gen_mem ga le sa ⟨i, a, b⟩) (A.affine h.of_top ga le sa a b) (fun C k => by simpa [add_assoc] using hM.affine _ _ _ _ (xM.add (pt_inv k)) a b) (by simpa [add_assoc] using n)
  have near : ∀ {y φ e}, Inv M y → F M 1 (x + pt D + y) ≠ 0 → B.IsRow M 1 s φ → B.IsCol M 1 s e → ∃ t : k, t ≠ 0 ∧ F M 1 (x + pt D + (y + t • φ • e)) ≠ 0 := fun j n a b => by
    simp only [← add_assoc, hM.affine _ _ _ _ ((g.inv.mono le_top).add j) a b]
    contrapose! n; linear_combination 2 * n 1 one_ne_zero - n 2 two_ne_zero
  obtain ⟨φ₀, e₀, a₀, b₀, n₀⟩ : ∃ φ e, B.IsRow M 1 s φ ∧ B.IsCol M 1 s e ∧ F M 1 (x + pt D + φ • e) ≠ 0 := ⟨_, _, row M s i, col M s i, by rw [cut_mul]; exact (gM le r s i).2.1⟩
  have any : ∀ {e}, B.IsCol M 1 s e → F M 1 (x + pt D + φ₀ • e) ≠ 0 → gen N φ e ∈ S := fun b n => by
    obtain ⟨t, t0, k⟩ := near (a₀.inv_smul b) n hφ b
    exact (S.smul_mem_iff t0).1 (by simpa using sub_mem (good (a₀.add (hφ.smul t)) b (by rwa [add_smul, smul_assoc])) (good a₀ b n))
  obtain ⟨t, t0, k⟩ := near (a₀.inv_smul b₀) n₀ a₀ he
  exact (S.smul_mem_iff t0).1 (by simpa using sub_mem (any (b₀.add (he.smul t)) (by rwa [smul_add, smul_comm])) (any b₀ n₀))

end ArtinSoluble.L.Purity₂.StableLifts
