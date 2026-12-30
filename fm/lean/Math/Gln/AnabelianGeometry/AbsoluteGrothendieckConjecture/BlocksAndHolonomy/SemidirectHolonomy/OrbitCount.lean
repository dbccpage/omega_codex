import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.DifferentialModuleDefs

namespace AbsoluteGrothendieck.HolonomyTower.SemidirectHolonomy
noncomputable section

lemma apply_one_eq_zero_of_additive_on {F B : Type} [Group F] [AddCommGroup B] {W : Subgroup F} {b : F → B}
    (h : ∀ v ∈ W, ∀ v' ∈ W, b (v * v') = b v + b v') : b 1 = 0 := by
  have := h 1 W.one_mem 1 W.one_mem
  rw [one_mul] at this
  exact left_eq_add.1 this

lemma apply_inv_eq_neg_of_additive_on {F B : Type} [Group F] [AddCommGroup B] {W : Subgroup F} {b : F → B}
    (h : ∀ v ∈ W, ∀ v' ∈ W, b (v * v') = b v + b v') {v : F} (hv : v ∈ W) : b v⁻¹ = -b v := by
  have := h v⁻¹ (W.inv_mem hv) v hv
  rw [inv_mul_cancel, apply_one_eq_zero_of_additive_on h] at this
  exact eq_neg_of_add_eq_zero_left this.symm

lemma subgroup_chain_le_of_succ_le {F : Type} [Group F] {V : ℕ → Subgroup F} (h : ∀ k, V (k + 1) ≤ V k) {a b : ℕ}
    (hab : a ≤ b) : V b ≤ V a := antitone_nat_of_succ_le h hab

lemma addSubgroup_chain_le_of_succ_le {B : Type} [AddCommGroup B] {N : ℕ → AddSubgroup B} {i : ℕ}
    (h : ∀ k, k < i → N (k + 1) ≤ N k) : ∀ d k : ℕ, k + d = i → N i ≤ N k := by
  intro d
  induction d with
  | zero => intro k hk; simp only [add_zero] at hk; rw [hk]
  | succ d ih => intro k hk; exact (ih (k + 1) (by omega)).trans (h k (by omega))

def levelTranslationSet {F B G : Type} [Group F] [AddCommGroup B] [Group G] (G0 : Subgroup G) (t : G →* Equiv.Perm B)
    (P : B → Prop) (W : Subgroup F) (N : AddSubgroup B) (b : F → B) : Set G :=
  {g | g ∈ G0 ∧ ∃ v ∈ W, ∀ x, P x → t g x - x + b v ∈ N}

lemma semidirectHolonomy_orb {F B G X : Type} [Group F] [AddCommGroup B] [Group G] [MulAction G X] [Finite X]
    (G0 : Subgroup G) (t : G →* Equiv.Perm B) (P : B → Prop) (V : ℕ → Subgroup F) (i : ℕ)
    (N : ℕ → AddSubgroup B) (bk : ℕ → F → B) (c : X) (x : B) (hx : P x)
    (hP : ∀ g z, P z → P (t g z)) (hc : ∀ g g' : G, g • c = g' • c → t g' x - t g x ∈ N i)
    (hV : ∀ k, V (k + 1) ≤ V k) (hN : ∀ k, k < i → N (k + 1) ≤ N k)
    (hb : ∀ k, ∀ v ∈ V k, ∀ v' ∈ V k, bk k (v * v') = bk k v + bk k v')
    (hbb : ∀ k, k < i → ∀ v ∈ V (k + 1), bk (k + 1) v - bk k v ∈ N k)
    (hk : ∀ k, k < i → ∀ v ∈ V k, bk k v ∈ N k → v ∈ V (k + 1))
    (hex : ∀ k, k ≤ i → ∀ v ∈ V k, ∃ g ∈ G0, ∀ z, P z → t g z - z + bk k v ∈ N k) :
    ∀ d k : ℕ, k + d = i →
      (V i).relIndex (V k) ≤ Nat.card ((fun g : G => g • c) '' levelTranslationSet G0 t P (V k) (N k) (bk k)) := by
  intro d
  induction d with
  | zero =>
    intro k hki
    simp only [add_zero] at hki
    subst hki
    rw [Subgroup.relIndex_self]
    have : Nonempty ((fun g : G => g • c) '' levelTranslationSet G0 t P (V k) (N k) (bk k)) :=
      ⟨⟨_, 1, ⟨G0.one_mem, 1, (V k).one_mem, fun z _ => by simp [apply_one_eq_zero_of_additive_on (hb k)]⟩, rfl⟩⟩
    exact Nat.card_pos
  | succ d ih =>
    intro k hki
    have hlt : k < i := by omega
    have IH := ih (k + 1) (by omega)
    choose gq hgq0 hgq using hex k hlt.le
    have hmul : ∀ v (hv : v ∈ V k), ∀ h ∈ G0, ∀ w ∈ V (k + 1),
        (∀ z, P z → t h z - z + bk (k + 1) w ∈ N (k + 1)) →
        ∀ z, P z → t (gq v hv * h) z - z + bk k (v * w) ∈ N k := by
      intro v hv h _ w hw hh z hz
      have h1 := hgq v hv _ (hP h z hz)
      have h2 := hN k hlt (hh z hz)
      have h3 := hbb k hlt w hw
      have h4 := (N k).sub_mem ((N k).add_mem h1 h2) h3
      rw [hb k v hv w (hV k hw), map_mul, Equiv.Perm.mul_apply]
      convert h4 using 1
      abel
    let Q := (V k) ⧸ (V (k + 1)).subgroupOf (V k)
    let O1 := (fun g : G => g • c) '' levelTranslationSet G0 t P (V (k + 1)) (N (k + 1)) (bk (k + 1))
    have hmem : ∀ (q : Q) (c' : O1), gq (q.out : V k) (q.out : V k).2 • (c' : X) ∈
        (fun g : G => g • c) '' levelTranslationSet G0 t P (V k) (N k) (bk k) := by
      rintro q ⟨_, h, ⟨h0, w, hw, hh⟩, rfl⟩
      exact ⟨gq (q.out : V k) (q.out : V k).2 * h, ⟨G0.mul_mem (hgq0 _ _) h0, _,
        (V k).mul_mem (q.out : V k).2 (hV k hw), hmul _ _ h h0 w hw hh⟩, mul_smul _ _ _⟩
    have hinj : Function.Injective (fun z : O1 × Q =>
        (⟨_, hmem z.2 z.1⟩ : (fun g : G => g • c) '' levelTranslationSet G0 t P (V k) (N k) (bk k))) := by
      rintro ⟨⟨_, h, ⟨h0, w, hw, hh⟩, rfl⟩, q⟩ ⟨⟨_, h', ⟨h0', w', hw', hh'⟩, rfl⟩, q'⟩ he
      have he' : gq (q.out : V k) (q.out : V k).2 • h • c = gq (q'.out : V k) (q'.out : V k).2 • h' • c :=
        congrArg Subtype.val he
      have hq : q = q' := by
        have e1 := addSubgroup_chain_le_of_succ_le hN (d + 1) k hki (hc _ _ ((mul_smul _ _ _).trans
          (he'.trans (mul_smul _ _ _).symm)))
        have e2 := hmul _ (q.out : V k).2 h h0 w hw hh x hx
        have e3 := hmul _ (q'.out : V k).2 h' h0' w' hw' hh' x hx
        have m1 := (V k).mul_mem (q.out : V k).2 (hV k hw)
        have m2 := (V k).mul_mem (q'.out : V k).2 (hV k hw')
        have e4 : bk k (((q.out : V k) * w)⁻¹ * ((q'.out : V k) * w')) ∈ N k := by
          rw [hb k _ ((V k).inv_mem m1) _ m2, apply_inv_eq_neg_of_additive_on (hb k) m1]
          convert (N k).sub_mem ((N k).sub_mem e3 e2) e1 using 1
          abel
        have e5 := hk k hlt _ ((V k).mul_mem ((V k).inv_mem m1) m2) e4
        have e6 := (V (k + 1)).mul_mem ((V (k + 1)).mul_mem hw e5) ((V (k + 1)).inv_mem hw')
        rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq,
          Subgroup.mem_subgroupOf]
        convert e6 using 1
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        group
      subst hq
      have := smul_left_cancel _ he'
      exact Prod.ext (Subtype.ext this) rfl
    have hle := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_prod] at hle
    rw [← Subgroup.relIndex_mul_relIndex (V i) (V (k + 1)) (V k) (subgroup_chain_le_of_succ_le hV (by omega)) (hV k)]
    exact (Nat.mul_le_mul_right _ IH).trans hle

lemma exists_orbit_representatives_card_le {G X : Type} [Group G] [MulAction G X] [Fintype X] (G0 : Subgroup G) (μ : X → ℕ) (m R : ℕ)
    (hR : R ≠ 0) (hs : ∑ c : X, μ c = m * R) (hpos : ∀ c, 0 < μ c) (hinv : ∀ (g : G) c, μ (g • c) = μ c)
    (ho : ∀ c : X, R ≤ Nat.card ((fun g : G => g • c) '' (G0 : Set G))) :
    (∀ c, μ c ≤ m) ∧ ∃ T : Finset X, T.card ≤ m ∧ ∀ x, ∃ t ∈ T, ∃ g ∈ G0, x = g • t := by
  classical
  have hR' : 0 < R := Nat.pos_of_ne_zero hR
  let f : X → Quotient (MulAction.orbitRel G0 X) := Quotient.mk _
  have hf : ∀ c c' : X, f c' = f c ↔ ∃ g ∈ G0, c' = g • c := by
    intro c c'
    rw [Quotient.eq, MulAction.orbitRel_apply]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g, g.2, hg.symm⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, hg⟩, rfl⟩
  have exists_place_above₆ : ∀ c : X, R ≤ (Finset.univ.filter (fun c' => f c' = f c)).card := by
    intro c
    refine (ho c).trans (le_of_eq ?_)
    rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
    congr 1
    ext c'
    simp only [Set.mem_image, SetLike.mem_coe, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, hf]
    exact ⟨fun ⟨g, h1, h2⟩ => ⟨g, h1, h2.symm⟩, fun ⟨g, h1, h2⟩ => ⟨g, h1, h2.symm⟩⟩
  refine ⟨fun c => ?_, (Finset.univ.image f).image Quotient.out, ?_, fun x => ?_⟩
  · have h1 : ∑ c' ∈ Finset.univ.filter (fun c' => f c' = f c), μ c' ≤ ∑ c' : X, μ c' :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    rw [Finset.sum_const_nat (m := μ c), hs] at h1
    · have h2 := (Nat.mul_le_mul_right (μ c) (exists_place_above₆ c)).trans h1
      rw [mul_comm m R] at h2
      exact Nat.le_of_mul_le_mul_left h2 hR'
    · intro c' hc'
      obtain ⟨g, _, rfl⟩ := (hf c c').1 (Finset.mem_filter.1 hc').2
      exact hinv g c
  · refine Finset.card_image_le.trans (Nat.le_of_mul_le_mul_right ?_ hR')
    have h1 : (Finset.univ : Finset X).card ≤ m * R := by
      rw [← hs, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun c _ => hpos c
    refine le_trans ?_ h1
    rw [Finset.card_eq_sum_card_image f Finset.univ, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun q hq => ?_
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hq
    exact exists_place_above₆ c
  · refine ⟨(f x).out, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)), ?_⟩
    exact (hf _ _).1 (Quotient.out_eq _).symm

end
end AbsoluteGrothendieck.HolonomyTower.SemidirectHolonomy
