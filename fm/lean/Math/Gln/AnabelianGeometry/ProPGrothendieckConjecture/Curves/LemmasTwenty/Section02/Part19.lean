import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part18

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup ProPGrothendieck.CurveTowers.A ProPGrothendieck.CurveTowers.A.P
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {P : Type} [Group P] [TopologicalSpace P] [Pf P] {N : ℕ} {y : Fin (N + 2) → P} (h : CurveTowers.A.IsFreeProPOn₂ p y)
include h
theorem exists_isProPSurfaceGroup_genus_one_cusps : ∃ T : CuspidalExtension.ProPSurfaceGroup p 1 (N + 1) P, ∀ i : Fin N, T.c i.succ (ofAdd 1) = y i.succ.succ := by
  choose c hc using fun x => ((padicPowersInProPGroups_holds p).2.2 P h.1 x).exists
  refine ⟨⟨fun _ => y 0, fun _ => y 1, Fin.cons (c ((y 0 * y 1 * (y 0)⁻¹ * (y 1)⁻¹)⁻¹ * (List.ofFn fun i : Fin N => y i.succ.succ).prod⁻¹)) fun i => c (y i.succ.succ), h.1, (m2_rel ..).2 (by simp [hc]), fun G _ _ o u v w e => ?_⟩,
    fun i => hc _⟩
  obtain ⟨t, ⟨t1, t2⟩, s⟩ := h.2 G o (Fin.cons (u 0) (Fin.cons (v 0) fun i => w i.succ))
  have t0 : t (y 0) = u 0 := congrFun t2 0
  have t3 : t (y 1) = v 0 := congrFun t2 1
  have t4 : ∀ i : Fin N, t (y i.succ.succ) = w i.succ := fun i => congrFun t2 _
  refine ⟨t, ⟨t1, Fin.forall_fin_one.2 t0, Fin.forall_fin_one.2 t3, Fin.cases ?_ (by simp [hc, t4])⟩, fun x ⟨x1, x2, x3, x4⟩ => s x ⟨x1, funext (Fin.cases (x2 0) (Fin.cases (x3 0) fun i => ?_))⟩⟩
  · simp [(m2_rel ..).1 e, hc, t0, t3, t4, map_list_prod, List.map_ofFn, Function.comp_def]
  · simpa [hc] using x4 i.succ
end
section
variable {P : Type} [Group P] [TopologicalSpace P] (τ s : P →* Multiplicative ℤ_[p]) (C : Set P) (t : P) (e w : ℕ → P → ℤ_[p])
def k1A : Prop := (∀ k, Continuous (e k) ∧ Continuous (w k) ∧ (∀ a b, (p : ℤ_[p]) ^ k ∣ (τ a).toAdd → ((p : ℤ_[p]) ^ 1 ∣ (s a).toAdd → e k (a * b) = e k a + e k b) ∧ w k (a * b) = w k a + w k b) ∧
  (∀ d ∈ Subgroup.normalClosure C, τ d = 1 ∧ s d = 1 ∧ e k d = 0 ∧ w k d = 0) ∧ ∀ d, (p : ℤ_[p]) ^ 1 ∣ (s d).toAdd → ((p : ℤ_[p]) ^ k ∣ (τ d).toAdd → (p : ℤ_[p]) ∣ w k d - (e k (t⁻¹ * d * t) - e k d)) ∧
    ((p : ℤ_[p]) ^ (k + 1) ∣ (τ d).toAdd → e k d = ∑ i ∈ Finset.range p, e (k + 1) ((t ^ (i * p ^ k))⁻¹ * d * t ^ (i * p ^ k)))) ∧
  ∀ d g, s d = 1 → (p : ℤ_[p]) ∣ e 0 (g⁻¹ * d * g) - (e 0 d + 2 * (s g).toAdd * (τ d).toAdd)
end
section
variable {Y : Su p} {r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q)
theorem exists_character_pair_data {τ s : Y.Q →* Multiplicative ℤ_[p]} (c : Continuous τ) (c' : Continuous s) (z : ∀ i : Fin r, τ (S.c i.succ (ofAdd 1)) = 1 ∧ s (S.c i.succ (ofAdd 1)) = 1) {t} (t1 : τ t = ofAdd 1) (t2 : (p : ℤ_[p]) ^ 1 ∣ (s t).toAdd) :
    ∃ e w, k1A τ s (Set.range fun i : Fin r => S.c i.succ (ofAdd 1)) t e w := by
  let ρ : Y.Q → ℤ_[p] × ℤ_[p] := fun g => (toAdd (τ g), toAdd (s g))
  have cρ : Continuous ρ := (continuous_toAdd.comp c).prodMk (continuous_toAdd.comp c')
  obtain ⟨F, f, f1, -⟩ := k1_grp S (ρ := ρ) (fun g h => by simp [ρ]) cρ fun i => by simp [ρ, z]
  choose W w1 w2 using fun k => (f k).2.2 1
  have tn : ∀ k d (n : ℕ), ρ d ∈ padicPairSubgroup p k 1 → F k ((t ^ n)⁻¹ * d * t ^ n) 0 = F k d (0 + ((n : ℤ_[p]), 0)) := fun k d n o => by
    rw [cocycle_conj_eq_translate (f k).1 o, ← (f k).1.2.2.1 d (0 + ((n : ℤ_[p]), 0)) (0, n * (s t).toAdd) (k1_m.2 ⟨dvd_zero _, t2.mul_left _⟩)]
    simp [ρ, t1]
  have ad : ∀ {F H}, K1e S ρ F H → ∀ a b, ρ a ∈ H → F (a * b) 0 = F a 0 + F b 0 := fun f a b o => by rw [f.1, sub_eq_add_neg, f.2.2.1 _ _ _ (neg_mem o)]
  have kl : ∀ {F H}, K1e S ρ F H → ∀ d ∈ Subgroup.normalClosure (Set.range fun i : Fin r => S.c i.succ (ofAdd 1)), (τ d = 1 ∧ s d = 1) ∧ F d 0 = 0 := fun {F H} f d m => by
    obtain ⟨A, -, a⟩ := exists_closed_subgroup_mem_iff_forall_dvd (n := 0) (ρ := ρ) (F := F) (fun g h x => by rw [f.1, sub_self]) f.2.1
    have : ((τ.ker ⊓ s.ker) ⊓ A).Normal := ⟨fun d m g => ⟨(inferInstance : (τ.ker ⊓ s.ker).Normal).conj_mem d m.1 g, (a _).2 fun x => by
      have := cocycle_conj_eq_translate f (d := d) (by simp only [ρ, show τ d = 1 from m.1.1, show s d = 1 from m.1.2]; exact H.zero_mem) g⁻¹ x
      rw [inv_inv] at this
      exact this ▸ (a d).1 m.2 _⟩⟩
    have := Subgroup.normalClosure_le_normal (N := (τ.ker ⊓ s.ker) ⊓ A) (Set.range_subset_iff.2 fun i => ⟨z i, (a _).2 fun x => by rw [f.2.2.2]⟩) m
    exact ⟨this.1, zero_dvd_iff.1 ((a d).1 this.2 0)⟩
  refine ⟨fun k g => F k g 0, fun k g => W k g 0, fun k => ⟨(f k).1.2.1 0, (w1 k).2.1 0, fun a b o => ⟨fun o' => ad (f k).1 a b (k1_m.2 ⟨o, o'⟩), ad (w1 k) a b (k1_m.2 ⟨o, by simp⟩)⟩,
    fun d m => ⟨(kl (w1 k) d m).1.1, (kl (w1 k) d m).1.2, (kl (f k).1 d m).2, (kl (w1 k) d m).2⟩, fun d o => ⟨fun o' => ?_, fun o' => ?_⟩⟩, fun d g o => ?_⟩
  · have := tn k d 1 (k1_m.2 ⟨o', o⟩)
    rw [pow_one, Nat.cast_one] at this
    beta_reduce
    rw [this]
    exact w2 k d (k1_m.2 ⟨o', o⟩)
  · beta_reduce
    rw [(f k).2.1, Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => (tn _ d _ (k1_m.2 ⟨o', o⟩)).symm
  · have := f1 g (g⁻¹ * d * g)
    rw [← mul_assoc, mul_inv_cancel_left] at this
    convert dvd_sub (f1 d g) this using 1
    simp [ρ, o]
    ring
theorem k1_ab (H : Subgroup Y.Q) (c : IsClosed (H : Set Y.Q)) (h : ∀ i q, cu S i q ∈ H) (g d) : g⁻¹ * d * g * d⁻¹ ∈ H := by
  have := H.normalCore_isClosed c
  let π := QuotientGroup.mk' H.normalCore
  have cπ : Continuous π := QuotientGroup.continuous_mk
  have z : ∀ i, π (S.c i (ofAdd 1)) = 1 := fun i => (QuotientGroup.eq_one_iff _).2 (h i)
  have k : ∀ g, π (S.a 0) * π g = π g * π (S.a 0) → π (S.b 0) * π g = π g * π (S.b 0) → ∀ d, π d * π g = π g * π d := fun g a b d =>
    Subgroup.mem_centralizer_singleton_iff.1 (m2_top S ((Subgroup.centralizer {π g}).comap π) (by
      convert isClosed_eq (cπ.mul_const (π g)) (cπ.const_mul (π g)) using 1
      exact Set.ext fun _ => Subgroup.mem_centralizer_singleton_iff) (Subgroup.mem_centralizer_singleton_iff.2 a) (Subgroup.mem_centralizer_singleton_iff.2 b) (fun i => Subgroup.mem_comap.2 (z _ ▸ one_mem _)) d)
  have e := congrArg π ((m2_rel _ _ _).1 S.one)
  simp only [map_mul, map_inv, map_list_prod, List.map_ofFn, Function.comp_def, z, List.ofFn_const, List.prod_replicate, one_pow, inv_one, mul_one] at e
  rw [eq_comm, inv_eq_one, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at e
  refine H.normalCore_le ((QuotientGroup.eq_one_iff _).1 (show π _ = 1 from ?_))
  rw [map_mul, map_mul, map_mul, mul_assoc (π g⁻¹), k g (k _ rfl e.symm g).symm (k _ e rfl g).symm d]
  simp
open Classical in
def extendFromSubgroup {U : Subgroup Y.Q} (f : U → ℤ_[p]) (d : Y.Q) : ℤ_[p] := if h : d ∈ U then f ⟨d, h⟩ else 0
theorem k1_x {U : Subgroup Y.Q} (f : U → ℤ_[p]) (d : U) : extendFromSubgroup f d = f d := dif_pos d.2
theorem k1_gl {U K O : Subgroup Y.Q} {f : U → ℤ_[p]} (u : ℤ_[p]) (c : Continuous f) (le : O ≤ U) (a : ∀ a b : U, a.1 ∈ O → f (a * b) = f a + f b) (z : ∀ d ∈ K, ∃ m : d ∈ U, d ∈ O ∧ f ⟨d, m⟩ = 0) :
    IsClassKillingSubgroup K O (extendFromSubgroup fun d => u * f d) := by
  refine ⟨fun d m => (z d m).2.1, ⟨ContinuousOn.mono (s := U) (continuousOn_iff_continuous_domRestrict.2 ((c.const_mul u).congr fun d => (k1_x (fun d => u * f d) d).symm)) le, fun x m y n => ?_⟩, fun d m => ?_⟩
  · exact Eq.trans (k1_x (fun d => u * f d) (⟨x, le m⟩ * ⟨y, le n⟩)) (by rw [k1_x _ ⟨x, le m⟩, k1_x _ ⟨y, le n⟩, a _ _ m, mul_add])
  · obtain ⟨m, -, o⟩ := z d m
    rw [k1_x _ ⟨d, m⟩, o, mul_zero]
end
omit hp in
theorem k1_of : B.GenusOneAuxiliaryLemma → CurveTowers.A.P.ClassesWithTwoPoles → B.K1 := by
  intro bs _ p hp Y r S l u t t1 t2
  have : Pf Y.Q := {}
  have := ((finite_quotients_auxiliary_lemma_holds p Y.Q S.pro l.U.toSubgroup).2 l.U.isClosed).1
  have fe := bs p Y r S l
  obtain ⟨c1, c2, x1, -, x3, x4, cl⟩ := l.cl
  have lk : ∀ (τ : l.U.toSubgroup →* Multiplicative ℤ_[p]) k (d : l.U.toSubgroup), d.1 ∈ CharacterLevelSubgroup₂ τ k ↔ (p : ℤ_[p]) ^ k ∣ (τ d).toAdd := fun τ k d => (mem_Lk_iff τ k d).trans ⟨fun h => h.2, fun h => ⟨d.2, h⟩⟩
  have le : ∀ (τ : l.U.toSubgroup →* Multiplicative ℤ_[p]) k, CharacterLevelSubgroup₂ τ k ≤ l.U.toSubgroup := fun τ k => Subgroup.map_subtype_le _
  choose κ k0 k1 k2 using cl
  have xm : ∀ m : Fin l.ν, l.x m.succ.succ = κ (l.G m.succ).1 (l.G m.succ).2 := fun m => Subtype.ext ((l.cs.1 m).trans (k0 _ _).symm)
  obtain ⟨e, w, A, B⟩ : ∃ e w, k1A l.τ l.s (Set.range fun m : Fin l.ν => l.x m.succ.succ) t e w := by
    obtain ⟨T, h⟩ := exists_isProPSurfaceGroup_genus_one_cusps fe
    rw [← funext h]
    exact exists_character_pair_data (Y := ⟨l.U.toSubgroup, 1, fun _ => 2, Y.odd, fe.1, fun _ => le_rfl, (unitriangular_CU_holds p _ _ _ T (by omega)).1, exists_finset_dense_closure_of_surjective T (.id _) Function.surjective_id⟩) T c1 c2
      (fun i => ⟨(congrArg l.τ ((h i).trans (xm i))).trans (k1 _ _), (congrArg l.s ((h i).trans (xm i))).trans (k2 _ _)⟩) t1 ((lk _ _ _).1 t2)
  have kr : ∀ k, ∀ d ∈ l.CuspPowerSubgroup 0 0, ∃ g : l.U.toSubgroup, (l.τ g = 1 ∧ l.s g = 1 ∧ e k g = 0 ∧ w k g = 0) ∧ g.1 = d := fun k => closure_minimal (by
      rintro _ ⟨g, m, rfl⟩
      exact ⟨g, (A k).2.2.2.1 g (Subgroup.normalClosure_le_normal (Set.range_subset_iff.2 (Fin.cases (by simp) (Fin.cases (by simp) fun m => pow_mem (Subgroup.subset_normalClosure (Set.mem_range_self m)) _))) m), rfl⟩)
    (l.U.isClosed.isClosedMap_subtype_val _ ((isClosed_eq c1 continuous_const).inter ((isClosed_eq c2 continuous_const).inter ((isClosed_eq (A k).1 continuous_const).inter (isClosed_eq (A k).2.1 continuous_const)))))
  have a0 : ∀ a b, (p : ℤ_[p]) ^ 1 ∣ (l.s a).toAdd → e 0 (a * b) = e 0 a + e 0 b := fun a b => ((A 0).2.2.1 a b (by simp)).1
  have cc : ∀ y y', CuspRelationOverLayer l.U.toSubgroup y y' → (p : ℤ_[p]) ∣ e 0 (κ y.1 y.2) - e 0 (κ y'.1 y'.2) := fun y y' h => by
    have := B (κ y'.1 y'.2) ⟨_, h.2⟩⁻¹ (k2 _ _)
    rwa [k1, toAdd_one, mul_zero, add_zero, show _ * _ * _ = κ y.1 y.2 from Subtype.ext (by simp [k0, cu, h.1, mul_assoc])] at this
  obtain ⟨c, hc⟩ := (padicInt_isUnit_of_not_prime_dvd (x := e 0 (κ (l.G 0).1 (l.G 0).2)) fun o => by
    have e1 : e 0 1 = 0 := by simpa using a0 1 1 (by simp)
    let H : Subgroup l.U.toSubgroup :=
      { carrier := {d | l.s d = 1 ∧ (p : ℤ_[p]) ∣ e 0 d}
        mul_mem' := fun {a b} m n => ⟨by rw [map_mul, m.1, n.1, mul_one], by rw [a0 a b (by simp [m.1])]; exact dvd_add m.2 n.2⟩
        one_mem' := ⟨map_one _, by simp [e1]⟩
        inv_mem' := fun {a} m => ⟨by rw [map_inv, m.1, inv_one], by
          have := a0 a a⁻¹ (by simp [m.1])
          rw [mul_inv_cancel, e1] at this
          rw [eq_neg_of_add_eq_zero_right this.symm]
          exact m.2.neg_right⟩ }
    have cp : IsClosed {z : ℤ_[p] | (p : ℤ_[p]) ∣ z} := by
      convert (isCompact_range (continuous_const_mul (p : ℤ_[p]))).isClosed using 1
      exact Set.ext fun _ => exists_congr fun _ => eq_comm
    obtain ⟨g, m, q⟩ := k1_ab S (H.map l.U.toSubgroup.subtype) (l.U.isClosed.isClosedMap_subtype_val _ ((isClosed_eq c2 continuous_const).inter (cp.preimage (A 0).1))) (fun i q => ⟨κ i q, ⟨k2 _ _, by
      obtain ⟨m, h, -⟩ := l.cs.2.1 (i, q)
      refine (dvd_iff_dvd_of_dvd_sub (cc _ _ h)).2 (Fin.cases o (fun m => ?_) m)
      rw [← xm, ((A 0).2.2.2.1 _ (Subgroup.subset_normalClosure ⟨m, rfl⟩)).2.2.1]
      exact dvd_zero _⟩, k0 _ _⟩) (l.x 1) (l.x 0)
    have b := B (l.x 0) (l.x 1) x3
    rw [show _ * _ * _ = g * l.x 0 from Subtype.ext (eq_mul_of_mul_inv_eq q.symm), a0 g _ (by simp [m.1]), x1, x4] at b
    refine PadicInt.prime_p.not_dvd_one (k1_2 Y ?_)
    convert dvd_sub m.2 b using 1
    rw [toAdd_ofAdd]
    ring).exists_left_inv
  refine ⟨fun k => extendFromSubgroup fun d => u * c * e k d, fun k => extendFromSubgroup fun d => u * c * w k d, ⟨k1_gl _ (A 0).1 (le _ _) (fun a b m => a0 a b ((lk _ _ _).1 m)) fun d m => ?_, fun y h => ?_⟩, fun k =>
    ⟨k1_gl _ (A k).1 (inf_le_left.trans (le _ _)) (fun a b m => ((A k).2.2.1 a b ((lk _ _ _).1 m.1)).1 ((lk _ _ _).1 m.2)) fun d m => ?_,
      k1_gl _ (A k).2.1 (le _ _) (fun a b m => ((A k).2.2.1 a b ((lk _ _ _).1 m)).2) fun d m => ?_, fun d m => ?_⟩⟩
  · obtain ⟨g, o, rfl⟩ := kr 0 d m
    exact ⟨g.2, (lk _ _ _).2 (by simp [o.2.1]), o.2.2.1⟩
  · simp only [← k0, k1_x]
    convert (cc _ _ h).mul_left (u * c) using 1
    linear_combination u * hc
  · obtain ⟨g, o, rfl⟩ := kr k d m
    exact ⟨g.2, ⟨(lk _ _ _).2 (by simp [o.1]), (lk _ _ _).2 (by simp [o.2.1])⟩, o.2.2.1⟩
  · obtain ⟨g, o, rfl⟩ := kr k d m
    exact ⟨g.2, (lk _ _ _).2 (by simp [o.1]), o.2.2.2⟩
  obtain ⟨d, rfl⟩ : ∃ g : l.U.toSubgroup, g.1 = d := ⟨⟨d, le _ _ m⟩, rfl⟩
  have q := (A k).2.2.2.2 d ((lk _ _ _).1 m)
  simp only [← Subgroup.coe_pow, ← Subgroup.coe_inv, ← Subgroup.coe_mul, k1_x, lk, ← mul_sub, ← Finset.mul_sum]
  exact ⟨fun o => (q.1 o).mul_left _, fun o => congrArg _ (q.2 o)⟩
end ProPGrothendieck.CurveTowers.T.B
