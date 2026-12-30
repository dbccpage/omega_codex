import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Wreath.Defect
namespace ArtinSoluble.L.Purity₂
open PreBlocks
variable {k Γ : Type} [Field k] [Group Γ] {B : Blocks k Γ} {N M L : Subgroup Γ} {χ ν : Γ → kˣ}
  {F : Subgroup Γ → (Γ → kˣ) → B.Pt → k} {h : B.S} {x y : B.Pt} {f : B.Pt → k} {T : Set B.S}

theorem PreBlocks.IsForm.exists_inv (hf : B.IsForm M (χ * ν) f) (gal : Galois M L) (hχ : IsChar L χ) (hT : ∀ l ∈ L, ∀ s ∈ T, l • s ∈ T)
    (ne : ∀ s ∈ T, ∀ l ∈ L, l ∉ M → ¬ SameAt M s ν fun m => ν (l * m * l⁻¹)) (hy : Inv M y) (on : B.VanishesOutsideSlots T y) :
    ∃ y', Inv L y' ∧ B.VanishesOutsideSlots T y' ∧ ∀ x, Inv M x → f (x + y) = f (x + y') := by
  classical
  have := hf.finite
  let G : Submodule k B.Pt := pts B L ⊓ .pi {r | B.slot r ∉ T} ⊥ ⊔ .pi .univ (B.null M (χ * ν))
  suffices y ∈ G by
    obtain ⟨y', a, z, b, rfl⟩ := Submodule.mem_sup.1 this
    exact ⟨y', a.1, a.2, fun x hx => hf.null _ _ ((pts B M).add_mem hx hy) ((pts B M).add_mem hx fun l m => a.1 l (gal.1 m)) fun r => by simpa using b r trivial⟩
  have key (s) (hs : s ∈ T) : B.dirs M (χ * ν) {s} ≤ G := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨s, rfl, φ, e, ro, co, rfl⟩
    have := Fintype.ofFinite (L ⧸ M.subgroupOf L)
    obtain ⟨D, hD⟩ : ∃ D : L ⧸ M.subgroupOf L → B.Pt, ∀ (l : L) r, D l r = (φ • e) (l.1⁻¹ • r) := ⟨fun q r => (φ • e) (q.out.1⁻¹ • r), fun l r => by
      obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul (M.subgroupOf L) l
      simp only [hm, Subgroup.coe_mul, mul_inv_rev, mul_smul]; exact dirs_le_pts (WreathDefect.smul_mem_directions_singleton ro co) _ (M.inv_mem m.2) _⟩
    have zero (r) (n : B.slot r ∉ T) : ∀ q, D q r = 0 := QuotientGroup.mk_surjective.forall.2 fun l => by
      simp [hD, ro.on (l.1⁻¹ • r) fun ⟨m, hm, e⟩ => n (by simpa [e, B.slot_smul] using hT _ l.2 _ (hT _ (gal.1 hm) _ hs))]
    rw [show φ • e = ∑ q, D q - ∑ q ∈ Finset.univ.erase ((1 : L) : L ⧸ M.subgroupOf L), D q by ext r; simp [hD]]
    refine sub_mem (Submodule.mem_sup_left ⟨fun l hl r => ?_, sum_mem fun q _ r n => zero r n q⟩)
      (Submodule.mem_sup_right (sum_mem (QuotientGroup.mk_surjective.forall.2 fun l n r _ => ?_)))
    · simp only [Finset.sum_apply]
      exact (Fintype.sum_equiv (MulAction.toPerm (⟨l, hl⟩ : L)) _ _ (QuotientGroup.mk_surjective.forall.2 fun u => by simp [hD, mul_smul])).symm
    by_cases hr : B.slot r ∈ T
    swap
    · rw [zero r hr]; exact zero_mem _
    have := ne _ hr _ (inv_mem l.2) fun m => Finset.ne_of_mem_erase n (QuotientGroup.eq.2 (by rwa [mul_one]))
    simp only [SameAt, not_forall] at this
    obtain ⟨m, hm, fix, n⟩ := this
    rw [hD]
    refine Submodule.smul_mem _ (φ _) ((Submodule.smul_mem_iff _ (mul_ne_zero (χ m).ne_zero (sub_ne_zero.2 (Units.val_injective.ne (Ne.symm n))))).1
      (Submodule.mem_sup_right (Submodule.subset_span ⟨_, B.cols_tr l e co.1, m, hm, fix, ?_⟩)))
    have := co.eig _ (gal.2 _ (inv_mem l.2) m hm) (l.1⁻¹ • r)
    rw [mul_smul, inv_smul_smul, mul_smul, Pi.mul_apply, WreathDefect.char_conj hχ (inv_mem l.2) (gal.1 hm)] at this
    simp [Purity₂.tr, this, mul_sub, sub_smul]
  have := B.finite
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient M B.X)
  rw [show y = ∑ q : MulAction.orbitRel.Quotient M B.X, fun r => if ⟦r⟧ = q then y r else 0 by ext; simp]
  refine sum_mem (Quotient.forall.2 fun u _ => ?_)
  by_cases hu : B.slot u ∈ T
  swap
  · convert G.zero_mem with r
    refine ite_eq_right_iff.2 fun e => ?_
    obtain ⟨m, rfl⟩ := Quotient.exact e
    exact (hy m m.2 u).trans (on u hu)
  obtain ⟨d, m, n⟩ := exists_mem_directions_sub_mem_null (B := B) (s := B.slot u) (y := fun r => if (⟦r⟧ : MulAction.orbitRel.Quotient M B.X) = ⟦u⟧ then y r else 0) hf.isChar
    (fun l m r => if_congr (Eq.congr_left (Quotient.sound ⟨⟨l, m⟩, rfl⟩)) (hy l m r) rfl)
    fun r n => if_neg fun e =>
      let ⟨m, e⟩ := Quotient.exact (s := MulAction.orbitRel M B.X) (a := r) (b := u) e
      n ⟨m, m.2, (B.slot_smul _ _).symm.trans (congrArg B.slot e)⟩
  exact (G.sub_mem_iff_left (key _ hu m)).1 (Submodule.mem_sup_right fun r _ => n r)

namespace WreathDefect
variable {W : Type} [AddCommGroup W] [Module k W] {u : B.X → W} {l m : Γ} {c : k}

theorem ev_conj (h : ActsByScalar₄ (l * m * l⁻¹) c u) : ActsByScalar₄ m c fun r => u (l • r) := fun r => by simpa [mul_smul] using h (l • r)

theorem ev_sum {p : ℕ} (c0 : c ≠ 0) (h : ActsByScalar₄ (l ^ p) (c ^ p) u) : ActsByScalar₄ l c (∑ i : Fin p, (c ^ i.1)⁻¹ • fun r => u (l ^ i.1 • r)) := fun r => by
  have := (Fin.sum_univ_succ fun i : Fin (p + 1) => c • (c ^ i.1)⁻¹ • u (l ^ i.1 • r)).symm.trans (Fin.sum_univ_castSucc _)
  rw [add_comm] at this
  simpa [h r, c0, pow_succ, mul_smul, Finset.smul_sum] using this

theorem vecs_conj (gal : Galois N L) (ns : NonSplit N L h) (le : N ≤ M) (le' : M ≤ L) (hl : l ∈ L) (e : ∀ n ∈ N, ν (l * n * l⁻¹) = χ n)
    (hu : u ∈ vecs W M ν h) : (fun r => u (l • r)) ∈ vecs W N χ h :=
  ⟨fun n m => ev_conj (e n m ▸ hu.1 _ (le (gal.2 l hl n m))),
    fun r n => hu.2 _ fun ⟨m, hm, e⟩ => n (by simpa only [mul_smul, e, B.slot_smul, inv_smul_smul] using ns _ (mul_mem (inv_mem hl) (le' hm)))⟩

theorem defect_top [CharZero k] [IsAlgClosed k] (t : B.Tower N L χ F) {p : ℕ} (hp : p.Prime) (pg : ∃ n, N.relIndex L = p ^ n)
    (gal : Galois M L) (idx : M.relIndex L = p) (le : N ≤ M) (ab : ⁅M, M⁆ ≤ N) (ns : NonSplit N L h) (hν : CharOf N M ν)
    (wr : ∃ g ∈ M, ν g ^ 2 ≠ 1 ∧ ∀ l ∈ L, l ∉ M → ν (l * g * l⁻¹) = 1) (hx : Inv L x) : B.PureAt M (χ * ν) h (F N 1) x := by
  intro φ φ' e e' r r' c c'
  have := Fact.mk hp
  obtain ⟨g, hg, g2, wr⟩ := wr
  have g1 : ν g ≠ 1 := fun e => g2 (by rw [e, one_pow])
  have hχ : IsChar L χ := mul_one χ ▸ (t.isForm L 1 t.galois.1 .refl charOf_one).isChar
  have hN : Inv N x := fun l m => hx l (t.galois.1 m)
  obtain ⟨γ, hγ, γp, ne⟩ : ∃ γ ∈ L, γ ^ p ∈ M ∧ ∀ i j : Fin p, γ ^ i.1 * (γ ^ j.1)⁻¹ ∈ M → i = j := by
    have : (M.subgroupOf L).Normal := ⟨fun x h g => gal.2 g g.2 x h⟩
    have : Finite (L ⧸ M.subgroupOf L) := Nat.finite_of_card_ne_zero (idx.trans_ne hp.ne_zero)
    obtain ⟨γ, o⟩ := QuotientGroup.mk_surjective.exists.1 (exists_prime_orderOf_dvd_card' (G := L ⧸ M.subgroupOf L) p idx.symm.dvd)
    exact ⟨γ, γ.2, idx ▸ (M.subgroupOf L).pow_index_mem γ, fun i j m => Fin.ext (pow_injOn_Iio_orderOf (i.2.trans_eq o.symm) (j.2.trans_eq o.symm)
      (mul_inv_eq_one.1 ((QuotientGroup.eq_one_iff (N := M.subgroupOf L) (γ ^ i.1 * (γ ^ j.1)⁻¹)).2 m)))⟩
  have γi (i : Fin p) := pow_mem hγ i.1
  have onN (i : Fin p) (n) (m : n ∈ N) : (χ * ν) (γ ^ i.1 * n * (γ ^ i.1)⁻¹) = χ n := by
    rw [Pi.mul_apply, hν.2 _ (t.galois.2 _ (γi i) n m), mul_one, char_conj hχ (γi i) (t.galois.1 m)]
  have R {φ} (r : B.IsRow M (χ * ν) h φ) (i : Fin p) : B.IsRow N χ h fun r => φ (γ ^ i.1 • r) :=
    row_iff.2 (vecs_conj (ν := (χ * ν)⁻¹) t.galois ns le gal.1 (γi i) (fun n m => congrArg (·⁻¹) (onN i n m)) (row_iff.1 r))
  have C {e} (c : B.IsCol M (χ * ν) h e) (i : Fin p) : B.IsCol N χ h fun r => e (γ ^ i.1 • r) :=
    col_iff.2 ⟨inv_inv (γ ^ i.1) ▸ B.cols_tr (γ ^ i.1)⁻¹ e c.1, vecs_conj t.galois ns le gal.1 (γi i) (onN i) (col_iff.1 c).2⟩
  have diag (j : Fin p) : ∃ m ∈ M, ∀ i : Fin p, (χ * ν) (γ ^ i.1 * m * (γ ^ i.1)⁻¹) = χ g * if i = j then ν g else 1 := by
    refine ⟨_, gal.2 _ (inv_mem (γi j)) g hg, fun i => ?_⟩
    split_ifs with n
    · simp [n, mul_assoc]
    have m := mul_mem (γi i) (inv_mem (γi j))
    rw [← wr _ m (mt (ne i j) n), ← char_conj hχ m (gal.1 hg)]; simp [mul_assoc]
  have ev {W : Type} [AddCommGroup W] [Module k W] {u : B.X → W} {ψ : Γ → kˣ} (E : Eig M ψ u) (i) {m} (hm : m ∈ M) := ev_conj (B := B) (E _ (gal.2 _ (γi i) m hm))
  have axes {φ φ'} (r : B.IsRow M (χ * ν) h φ) (r' : B.IsRow M (χ * ν) h φ') {i j : Fin p} (n : i ≠ j) :=
    have m := (diag j).choose_spec
    orth t le gal.1 ab (reach_of_pow hp t.galois pg le gal.1) ns hx (R r i) (C c i) (R r' j) (C c' j) (fun _ m => ⟨_, ev r.1 i m, ev c.2 i m⟩)
      (fun _ m => ⟨_, ev r'.1 j m, ev c'.2 j m⟩) m.1 (ev c.2 i m.1) (ev c'.2 j m.1) (by rw [m.2, m.2]; simp [n, g1])
  have all (i j i' j' : Fin p) : defect (F N 1) x (fun r => φ (γ ^ i.1 • r)) (fun r => φ' (γ ^ i'.1 • r)) (fun r => e (γ ^ j.1 • r)) (fun r => e' (γ ^ j'.1 • r)) =
      if j' = i ∧ i' = i ∧ j = i then defect (F N 1) x φ φ' e e' else 0 := by
    split_ifs with n
    · rw [n.1, n.2.1, n.2.2]; simpa using defect_conj t (γi i) hx (R r 0) (C c 0) (R r' 0) (C c' 0)
    by_contra d
    have wt (u : Fin p) : (if j = u then ν g else 1) * (if j' = u then ν g else 1) = (if i = u then ν g else 1) * if i' = u then ν g else 1 := by
      obtain ⟨m, hm, v⟩ := diag u
      have := defect_weight t (gal.1 hm) hx (R r i) (C c j) (R r' i') (C c' j') (ev r.1 i hm) (ev c.2 j hm) (ev r'.1 i' hm) (ev c'.2 j' hm) d
      simp only [Pi.inv_apply, v, ← Units.val_mul, Units.val_eq_one, inv_mul_eq_div, mul_div_mul_left_eq_div] at this
      rwa [div_mul_div_comm, div_eq_one] at this
    obtain rfl | n1 := eq_or_ne j i
    · obtain rfl : j' = i' := by simpa [g1.symm] using mul_left_cancel (wt i')
      exact d (axes r r' fun e => n (by simp [e]))
    obtain rfl | n2 := eq_or_ne j' i
    · obtain rfl : j = i' := by simpa [g1.symm] using mul_left_cancel ((mul_comm _ _).trans (wt i'))
      exact d (by simpa only [axes r' r n1, add_zero] using defect_alt (top t) hN (R r j') (C c j) (R r' j) (C c' j'))
    have := (wt i).symm
    by_cases n3 : i' = i <;> simp [n1, n2, n3, ← sq, g1, g2] at this
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((χ * ν) (γ ^ p) : k) hp.pos
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k p
  have hb : (ζ * a) ^ p = (χ * ν) (γ ^ p) := by rw [mul_pow, hζ.pow_eq_one, one_mul, ha]
  have n0 {a : k} (h : a ^ p = (χ * ν) (γ ^ p)) : a ≠ 0 := ne_zero_pow hp.ne_zero (h.trans_ne (Units.ne_zero _))
  have E {e} (c : B.IsCol M (χ * ν) h e) {a : k} (h : a ^ p = (χ * ν) (γ ^ p)) := ev_sum (B := B) (u := e) (l := γ) (p := p) (n0 h) (h ▸ c.2 _ γp)
  have st {φ e} (r : B.IsRow M (χ * ν) h φ) (c : B.IsCol M (χ * ν) h e) {a : k} (h : a ^ p = (χ * ν) (γ ^ p)) :
      N ⊔ .zpowers γ ≤ stab (∑ i : Fin p, (a⁻¹ ^ i.1)⁻¹ • fun r => φ (γ ^ i.1 • r)) (∑ i : Fin p, (a ^ i.1)⁻¹ • fun r => e (γ ^ i.1 • r)) :=
    sup_le (fun n m => ⟨χ n, (row_sum (R r) _).1 n m, (col_sum (C c) _).2 n m⟩) (Subgroup.zpowers_le.2 ⟨.mk0 a (n0 h),
      ev_sum (c := a⁻¹) (inv_ne_zero (n0 h)) (by rw [inv_pow, h, ← Units.val_inv_eq_inv_val]; exact r.1 _ γp), E c h⟩)
  have le' := sup_le t.galois.1 (Subgroup.zpowers_le.2 hγ)
  have z := orth t le_sup_left le' (Subgroup.commutator_le.2 fun u hu v hv => by
      have : (N.subgroupOf L).Normal := ⟨fun x h g => t.galois.2 g g.2 x h⟩
      let q := QuotientGroup.mk' (N.subgroupOf L)
      have le : N ⊔ .zpowers γ ≤ ((Subgroup.zpowers (q ⟨γ, hγ⟩)).comap q).map L.subtype := sup_le
        (fun n m => ⟨⟨n, t.galois.1 m⟩, QuotientGroup.le_comap_mk' _ _ m, rfl⟩) (Subgroup.zpowers_le.2 ⟨⟨γ, hγ⟩, Subgroup.mem_zpowers _, rfl⟩)
      obtain ⟨u, ⟨i, hi⟩, rfl⟩ := le hu
      obtain ⟨v, ⟨j, hj⟩, rfl⟩ := le hv
      exact (QuotientGroup.eq_one_iff (N := N.subgroupOf L) (u * v * u⁻¹ * v⁻¹)).1 (show q u * q v * (q u)⁻¹ * (q v)⁻¹ = 1 by rw [← hi, ← hj]; group))
    (reach_of_pow hp t.galois pg le_sup_left le') ns hx (row_sum (R r) _) (col_sum (C c) _) (row_sum (R r') _) (col_sum (C c') _) (st r c hb) (st r' c' ha)
    (Subgroup.mem_sup_right (Subgroup.mem_zpowers γ)) (E c hb) (E c' ha) (mt (mul_eq_right₀ (n0 ha)).1 (hζ.ne_one hp.one_lt))
  rw [defect_sum (top t) hN (R r) (C c) (R r') (C c')] at z
  generalize ζ * a = b at hb z
  simpa [all, ite_and, n0 ha, n0 hb, hp.ne_zero] using z

end WreathDefect

theorem PreBlocks.Tower.pureAt [CharZero k] [IsAlgClosed k] (t : B.Tower N L χ F) {p : ℕ} (hp : p.Prime) (pg : ∃ n, N.relIndex L = p ^ n)
    (gal : Galois M L) (idx : M.relIndex L = p) (le : N ≤ M) (ab : ⁅M, M⁆ ≤ N) (ns : NonSplit N L h) (hν : CharOf N M ν)
    (wr : ∃ g ∈ M, ν g ^ 2 ≠ 1 ∧ ∀ l ∈ L, l ∉ M → ν (l * g * l⁻¹) = 1) (hx : Inv L x) : B.PureAt M (χ * ν) h (F M ν) x := by
  classical
  intro φ φ' e e' r r' c c'
  have re := WreathDefect.reach_of_pow hp t.galois pg le gal.1
  have := (WreathDefect.top t).finite
  obtain ⟨ι, _, θ, li, off, su⟩ := WreathDefect.exists_lists le ab ν
  obtain ⟨⟨C, hC⟩, nul⟩ := WreathDefect.factors t li re fun l m => ns l (gal.1 m)
  obtain ⟨i, hi⟩ := su ν hν
  obtain rfl : θ i = ν := funext fun g => (em _).elim (hi g) (off i g)
  have d1 := WreathDefect.smul_mem_directions_singleton r c
  have d2 := WreathDefect.smul_mem_directions_singleton r' c'
  have d3 := WreathDefect.smul_mem_directions_singleton r c'
  have d4 := WreathDefect.smul_mem_directions_singleton r' c
  have d5 := add_mem d1 d2
  by_contra ne
  obtain ⟨y, hy, n⟩ := PolyOn.exists_ne (U := pts B L) (x := 0) (u := ![F N 1, fun x => defect (F M (θ i)) x φ φ' e e'])
    (Fin.forall_fin_two.2 ⟨(WreathDefect.top t).polyOn (fun _ _ _ => rfl) fun x h l m => h l (t.galois.1 m), fun a ha b hb => by
      choose P hP using fun d (m : d ∈ B.dirs M (χ * θ i) {h}) => (t.isForm M _ le re hν).polyOn (U := pts B L) (dirs_le_pts m) (fun x h l m => h l (gal.1 m)) a ha b hb
      refine ⟨P 0 (zero_mem _) * P _ d5 - P _ d1 * P _ d2 + (P _ d3 - P 0 (zero_mem _)) * (P _ d4 - P 0 (zero_mem _)), fun s => ?_⟩
      simp [← hP, defect, mix]; abel_nf⟩)
    (Fin.forall_fin_two.2 ⟨by simp only [zero_add]; exact t.ne_zero N 1 le_rfl t.reach WreathDefect.charOf_one, x, hx, by rwa [zero_add]⟩)
  have hM : Inv M y := fun l m => hy l (gal.1 m)
  obtain ⟨D, hD⟩ : ∃ D, ∀ d ∈ B.dirs M (χ * θ i) {h}, F N 1 (y + d) = D * F M (θ i) (y + d) := ⟨C * ∏ j ∈ {i}ᶜ, F M (θ j) y, fun d m => by
    rw [hC _ (WreathDefect.inv_add hM m), Fintype.prod_eq_prod_compl_mul i, Finset.prod_congr rfl fun j n => nul j i (by simpa using n) d m y hM, mul_assoc]⟩
  have h0 := hD 0 (zero_mem _)
  rw [add_zero] at h0; rw [zero_add] at n
  refine mul_ne_zero (pow_ne_zero 2 (left_ne_zero_of_mul (h0.symm.trans_ne (n 0)))) (n 1)
    (.trans ?_ (WreathDefect.defect_top t hp pg gal idx le ab ns hν wr hy _ _ _ _ r r' c c'))
  simp [defect, mix, add_assoc y, hD, h0, d1, d2, d3, d4, d5]; ring

end ArtinSoluble.L.Purity₂
