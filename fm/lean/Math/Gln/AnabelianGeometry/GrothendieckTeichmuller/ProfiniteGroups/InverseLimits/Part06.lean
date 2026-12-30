import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.InverseLimits.Basic
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GrothendieckTeichmuller.Properties
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas
noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory

section
variable {P Q : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [TotallyDisconnectedSpace P] [Group Q] [TopologicalSpace Q]
  [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]

theorem zp_hat_of (g : P) (n : Multiplicative ℤ) : zp g (Hat.of n) = g ^ n.toAdd := by
  rw [zp, Hat.lift_of]; rfl

theorem continuous_zp₂ (g : P) : Continuous (zp g) := (Hat.lift (zpowersHom P g)).continuous

theorem map_zp₂ (f : P →ₜ* Q) (g : P) (m : ProfiniteInt₃) : f (zp g m) = zp (f g) m :=
  congrFun (Hat.ext (f := fun m => f (zp g m)) (g := zp (f g))
    (f.continuous.comp (continuous_zp₂ g)) (continuous_zp₂ _)
    fun n => by simp only [zp_hat_of, map_zpow]) m

theorem conj_zp (c g : P) (m : ProfiniteInt₃) : zp (c * g * c⁻¹) m = c * zp g m * c⁻¹ :=
  congrFun (Hat.ext (f := zp (c * g * c⁻¹)) (g := fun m => c * zp g m * c⁻¹) (continuous_zp₂ _)
    ((continuous_const.mul (continuous_zp₂ g)).mul continuous_const)
    fun n => by simp only [zp_hat_of, conj_zpow]) m

theorem one_zp₂ (m : ProfiniteInt₃) : zp (1 : P) m = 1 :=
  congrFun (Hat.ext (f := zp (1 : P)) (g := fun _ => 1) (continuous_zp₂ _) continuous_const
    fun n => by simp only [zp_hat_of, one_zpow]) m

theorem zp_one₂ (g : P) : zp g 1 = 1 := map_one (Hat.lift (zpowersHom P g))
end

theorem generator_zp_eq_self (m : ProfiniteInt₃) : zp (Hat.of (Multiplicative.ofAdd (1 : ℤ)) : ProfiniteInt₃) m = m :=
  congrFun (Hat.ext (f := zp (Hat.of (Multiplicative.ofAdd (1 : ℤ)) : ProfiniteInt₃)) (g := id)
    (continuous_zp₂ _) continuous_id
    fun n => by
      rw [zp_hat_of, ← map_zpow, ← ofAdd_zsmul]; simp) m

theorem eq_one_of_conj_generator_pow_eq (g h : F2) (m n : ProfiniteInt₃)
    (e : zp (g * Hat.of (FreeGroup.of 0) * g⁻¹) m = zp (h * Hat.of (FreeGroup.of 1) * h⁻¹) n) :
    m = 1 := by
  have := congrArg (ev (Hat.of (Multiplicative.ofAdd (1 : ℤ)) : ProfiniteInt₃) 1) e
  simp only [map_zp₂, map_mul, map_inv, ev, Hat.lift_of, FreeGroup.lift_apply_of,
    Matrix.cons_val_zero, Matrix.cons_val_one, conj_zp, generator_zp_eq_self, one_zp₂] at this
  simpa using this

theorem isClusterTwist_forget {I J : Type} (j : J ↪ I) {A : Set I} {a : M I} {g : G (M I)} (h : IsClusterTwist A a g) :
    IsClusterTwist (j ⁻¹' A) (fg j a) (profinitePathMap (fg j) g) := by
  obtain ⟨b, γ, ⟨z, r, h1, h2, h3⟩, t, ht, rfl⟩ := h
  refine ⟨forgetConfiguration j b, γ.map (forgetConfiguration j).continuous, ⟨z, r, fun i hi => h1 _ hi, fun i hi => h2 _ hi,
    fun s => ⟨fun i hi => (h3 s).1 _ hi, fun i hi => (h3 s).2 _ hi⟩⟩, profinitePathMap (fg j) t,
    P.map (fg j) ht, ?_⟩
  rw [map_mul, map_mul, map_inv, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]; rfl

theorem profinitePathMap_forget_eq_one_of_range {I J L : Type} (j : J ↪ I) (k : L ↪ I) (h : ∀ l, k l ∈ Set.range j)
    {z : G (M I)} (hz : profinitePathMap (fg j) z = 1) : profinitePathMap (fg k) z = 1 := by
  choose f hf using h
  let e : L ↪ J := ⟨f, fun x y hxy => k.injective (by rw [← hf, ← hf, hxy])⟩
  have : k = e.trans j := by ext l; exact (hf l).symm
  rw [this, fg_trans, profinitePathMap_comp, hz, map_one]

theorem moduli_fin_two_eq (hB : Base) (a b : M (Fin 2)) : a = b := by
  obtain ⟨ν, hν⟩ := hB.nf (Fin 2) 0 1 (by decide)
  rw [← (hν a).1, ← (hν b).1]
  congr 1
  ext i
  fin_cases i
  · exact (hν a).2.1.trans (hν b).2.1.symm
  · exact (hν a).2.2.trans (hν b).2.2.symm

theorem eq_one_of_clusterTwist_pow_eq (hB : Base) (a : M (Option (Fin 2))) (x y : G (M (Option (Fin 2))))
    (hx : IsClusterTwist {none, some 0} a x) (hy : IsClusterTwist {none, some 1} a y) (m n : ProfiniteInt₃)
    (e : zp x m = zp y n) : m = 1 := by
  obtain ⟨a⟩ := a
  let b : PlaneConfiguration (Fin 2) := forgetConfiguration Function.Embedding.some a
  let w : PuncturedLine b := ⟨a.1 none, fun ⟨i, hi⟩ => by simpa using a.2 hi⟩
  have ha : Quot.mk _ a = inc b w := by
    refine congrArg (Quotient.mk (affineSetoid _)) (Subtype.ext (funext fun o => ?_))
    cases o <;> rfl
  rw [ha] at hx hy
  obtain ⟨c, hc, -, -, hF⟩ := hB.fr 2 b w
  have hE := hB.ex (Fin 2) b w w
  let Φ : F2 →ₜ* G (M (Option (Fin 2))) := (profinitePathMap (inc b)).comp (Hat.lift (FreeGroup.lift c))
  have hΦ := hE.comp hF
  have inj : Function.Injective Φ := Set.injOn_univ.1 hΦ.injOn
  have sur : ∀ g ∈ ProfiniteFundamentalGroup (inc b w), ∃ f, Φ f = g := fun g hg => by
    obtain ⟨f, -, hf⟩ := hΦ.surjOn (a := g) ⟨mem_Pi.1 hg,
      gmap_eq_one_of_const _ (mk b) (fun _ => moduli_fin_two_eq hB _ _) _⟩
    exact ⟨f, hf⟩
  have key : ∀ (i : Fin 2) t, IsClusterTwist {none, some i} (inc b w) t →
      ∃ f, t = Φ (f * Hat.of (FreeGroup.of i) * f⁻¹) := fun i t ht => by
    obtain ⟨g, -, hg⟩ := (hB.on (Option (Fin 2))).1 {none, some i} (inc b w)
    obtain ⟨p, hp, rfl⟩ := (hg _).1 ht
    obtain ⟨q, hq, hq'⟩ := (hg _).1 (((hB.on (Fin 2)).2 b w).2.2.1 i _ (hc i).2)
    obtain ⟨f, hf⟩ := sur _ ((ProfiniteFundamentalGroup (inc b w)).mul_mem hp ((ProfiniteFundamentalGroup (inc b w)).inv_mem hq))
    have : Φ (Hat.of (FreeGroup.of i)) = q * g * q⁻¹ := by
      rw [← hq']
      change profinitePathMap (inc b) (Hat.lift (FreeGroup.lift c) (Hat.of (FreeGroup.of i))) = _
      rw [Hat.lift_of, FreeGroup.lift_apply_of]
    refine ⟨f, ?_⟩
    rw [map_mul, map_mul, map_inv, hf, this]; group
  obtain ⟨f, rfl⟩ := key 0 x hx
  obtain ⟨g, rfl⟩ := key 1 y hy
  rw [← map_zp₂, ← map_zp₂] at e
  exact eq_one_of_conj_generator_pow_eq f g m n (inj e)

theorem eq_one_of_commute_two_twist_pow (hB : Base) {I : Type} [Finite I] (v : Fin 2 → I) (hv : v 0 ≠ v 1)
    (a : M (Option I)) (z : G (M (Option I))) (hz : z ∈ ProfiniteFundamentalGroup a)
    (h1 : profinitePathMap (fg Function.Embedding.some) z = 1)
    (h : ∀ n, ∃ x, ∃ k : ℕ, 0 < k ∧ IsClusterTwist {none, some (v n)} a x ∧ Commute z (x ^ k)) : z = 1 := by
  have hi : Function.Injective v := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> first | rfl | exact (hv hpq).elim | exact (hv hpq.symm).elim
  let e : Option (Fin 2) ↪ Option I := Function.Embedding.optionMap ⟨v, hi⟩
  have h' : ∀ n, ∃ x m, IsClusterTwist {none, some n} (fg e a) (profinitePathMap (fg e) x) ∧ z = zp x m := fun n => by
    obtain ⟨x, k, hk, hx, hc⟩ := h n
    obtain ⟨c1, c2, -⟩ := hB.cx I (v n) a x hx
    obtain ⟨m, hm⟩ := c2 z hz (c1 k hk z hz hc) h1
    refine ⟨x, m, ?_, hm⟩
    convert isClusterTwist_forget e hx using 1
    ext o
    cases o <;> simp [e, hi.eq_iff]
  obtain ⟨x, m, hx, hm⟩ := h' 0
  obtain ⟨y, n, hy, hn⟩ := h' 1
  have := eq_one_of_clusterTwist_pow_eq hB _ _ _ hx hy m n (by rw [← map_zp₂, ← map_zp₂, ← hm, ← hn])
  rw [hm, this, zp_one₂]

theorem rankOrderedLabelCondition_of_base (hB : Base) : RankOrderedLabelCondition := by
  intro I J _ _ j rk a A _ hrk hj hA z hz hz1 hc
  have main : ∀ N : ℕ, profinitePathMap (fg (.subtype fun i => rk i < N)) z = 1 := by
    intro N
    induction N with
    | zero => exact profinitePathMap_forget_eq_one_of_range j _ (fun l => (Nat.not_lt_zero _ l.2).elim) hz1
    | succ N ih =>
      by_cases hN : ∃ u, rk u = N
      swap
      · refine profinitePathMap_forget_eq_one_of_range _ _ (fun l => ⟨⟨l.1, ?_⟩, rfl⟩) ih
        have := l.2
        have : rk l.1 ≠ N := fun h => hN ⟨_, h⟩
        omega
      obtain ⟨u, rfl⟩ := hN
      by_cases hu : u ∈ Set.range j
      · refine profinitePathMap_forget_eq_one_of_range j _ (fun l => by_contra fun hl => ?_) hz1
        obtain ⟨k, rfl⟩ := hu
        have h1 := hj k _ hl
        have h2 := l.2
        simp only [Function.Embedding.coe_subtype] at h1
        omega
      obtain ⟨v, hv, hn⟩ := hA u hu
      have hlt : ∀ n, rk (v n).1 < rk u := fun n =>
        lt_of_le_of_ne (v n).2 fun h => (hn n).1 (hrk h)
      let e : Option {i // rk i < rk u} ↪ {i // rk i ≤ rk u} :=
        ⟨fun o => o.elim ⟨u, le_rfl⟩ fun i => ⟨i.1, i.2.le⟩, by
          rintro (_ | p) (_ | q) h
          · rfl
          · exact (q.2.ne (congrArg (fun t => rk t.1) h).symm).elim
          · exact (p.2.ne (congrArg (fun t => rk t.1) h)).elim
          · exact congrArg some (Subtype.ext (congrArg (fun t => t.1) h))⟩
      let s : {i // rk i ≤ rk u} ↪ I := .subtype _
      have := eq_one_of_commute_two_twist_pow hB (fun n => (⟨(v n).1, hlt n⟩ : {i // rk i < rk u}))
        (fun h => hv (Subtype.ext (congrArg (fun t => t.1) h))) (fg e (fg s a))
        (profinitePathMap (fg e) (profinitePathMap (fg s) z)) (mem_Pi.2 (P.map _ (P.map _ (mem_Pi.1 hz))))
        (by
          rw [← profinitePathMap_comp, ← profinitePathMap_comp, ← fg_trans, ← fg_trans]
          exact profinitePathMap_forget_eq_one_of_range _ _ (fun l => ⟨l, rfl⟩) ih)
        (fun n => by
          obtain ⟨g, hg, x, k, hk, hx, hgx⟩ := (hn n).2
          refine ⟨profinitePathMap (fg e) x, k, hk, ?_, ?_⟩
          · convert isClusterTwist_forget e hx using 1
            ext o
            change _ ↔ e o = e none ∨ e o = e (some ⟨(v n).1, hlt n⟩)
            simp only [e.injective.eq_iff]
            rfl
          · rw [← map_pow, ← hgx]
            exact ((hc g hg).map (profinitePathMap (fg s))).map (profinitePathMap (fg e)))
      rw [← profinitePathMap_comp, ← fg_trans] at this
      refine profinitePathMap_forget_eq_one_of_range _ _ (fun l => ?_) this
      rcases (Nat.lt_succ_iff.1 l.2).lt_or_eq with h | h
      · exact ⟨some ⟨l.1, h⟩, rfl⟩
      · exact ⟨none, (hrk h).symm⟩
  obtain ⟨N, hN⟩ := (Set.finite_range rk).bddAbove
  have := profinitePathMap_forget_eq_one_of_range _ (Function.Embedding.refl I)
    (fun l => ⟨⟨l, Nat.lt_succ_of_le (hN ⟨l, rfl⟩)⟩, rfl⟩) (main (N + 1))
  have hid : fg (Function.Embedding.refl I) = ContinuousMap.id _ := by ext ⟨a⟩; rfl
  rwa [hid, gmap_id_apply] at this

end PadicSections.GrothendieckTeichmullerTheory
