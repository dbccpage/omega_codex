import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.IntegralSeries

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.M
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {V σ : Type} [Group V] [TopologicalSpace V]
theorem s3_fam (rv : FamiliesFromGenerators) [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [Finite σ] {a b : Fin g → V} (hP : ProP p V) (sf : IsProPSurfaceGroup p a b)
    (A B : V →* PS p σ) {c d : V → PS p σ} (x y : Fin g ⊕ Fin g → σ) (e : Fin g → PS p σ) (u : PS p σ) (e1 : ∀ i, e i = 0 ∨ e i = 1) (u1 : u ∈ s3O p σ)
    (k : ∀ I, (Continuous fun v => A v I) ∧ (Continuous fun v => B v I) ∧ (Continuous fun v => c v I) ∧ Continuous fun v => d v I)
    (hc : ∀ v w, c (v * w) = c v + A v * c w) (hd : ∀ v w, d (v * w) = d v + B v * d w) (h : ∀ i, A (Sum.elim a b i) = 1 + X (x i) ∧ B (Sum.elim a b i) = 1 + X (y i) ∧
      c (Sum.elim a b i) = e (i.elim id id) * X (x i) ∧ d (Sum.elim a b i) = e (i.elim id id) * X (y i)) : ∃ (ρ : V →* Matrix (Fin 3) (Fin 3) (PS p σ)) (f : V → PS p σ), F1 ρ ∧
    (∀ v, ρ v = s3N (A v) (B v) (c v) (d v) (f v)) ∧ ∀ i, f (Sum.elim a b i) = e (i.elim id id) * (u * ((1 + X (x i)) * (1 + X (y i)) - 1) - X (y i)) := by
  have e2 : ∀ i, e i * e i = e i := fun i => by rcases e1 i with o | o <;> simp [o]
  have e3 : ∀ i, e i ∈ s3O p σ := fun i => by rcases e1 i with o | o <;> simp [o]
  obtain ⟨m, m0, m2⟩ : ∃ m : Fin g → V →* GL (Fin 3) (PS p σ), (∀ i v, (m i v).1 = s3M (e i) u (e2 i) (A v, B v)) ∧ ∀ i v w, Commute (m i v) (m i w) :=
    ⟨fun i => (Units.map (s3M (e i) u (e2 i))).comp (A.prod B).toHomUnits, fun _ _ => rfl, fun i _ _ => (Commute.all _ _).map (Units.map (s3M (e i) u (e2 i)))⟩
  have m1 : ∀ i, (Sum.elim (fun i => m i (a i)) (fun i => m i (b i)) i).1 = s3N (1 + X (x i)) (1 + X (y i)) (e (i.elim id id) * X (x i)) (e (i.elim id id) * X (y i))
      (e (i.elim id id) * (u * ((1 + X (x i)) * (1 + X (y i)) - 1) - X (y i))) := fun i => by
    rw [← apply_one_add_eq_upperTriangularThree _ _ _ _ (e2 _), ← (h i).1, ← (h i).2.1]
    cases i <;> exact m0 _ _
  have o1 := fun i => add_mem (one_mem (s3O p σ)) (s3_X i)
  obtain ⟨ρ, r1, r2⟩ := rv p V g a b hP sf σ (Fin 3) (fun i => m i (a i)) (fun i => m i (b i)) (List.prod_eq_one fun z o => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 o
    exact commutatorElement_eq_one_iff_commute.2 (m2 _ _ _)) fun i k l I => by
      rw [m1]
      exact ⟨upperTriangularThree_entry_of_entries (V := Unit) (P := fun F => F () ∈ s3O p σ) (fun _ => _) (fun _ => _) (fun _ => _) (fun _ => _) (fun _ => _) ⟨mul_mem (o1 _) (o1 _),
        mul_mem (mul_mem (e3 _) (s3_X _)) (o1 _), mul_mem (e3 _) (sub_mem (mul_mem u1 (sub_mem (mul_mem (o1 _) (o1 _)) (one_mem _))) (s3_X _)), o1 _, mul_mem (e3 _) (s3_X _),
        zero_mem _, one_mem _⟩ k l I, mk_c0 (by rw [map_upperTriangularThree_sub_one]; simp [upperTriangularThree_one₂])⟩
  have c1 : c 1 = 0 := by simpa using hc 1 1
  have d1 : d 1 = 0 := by simpa using hd 1 1
  refine ⟨ρ, (ρ · 0 2), r1, mk_ind hP sf ⟨⟨{v | ρ v = s3N (A v) (B v) (c v) (d v) (ρ v 0 2)}, fun {v w} s t => ?_⟩, ?_⟩ ?_ fun i => ?_,
    fun i => by simp only [r2, m1]; rfl⟩
  · rw [Set.mem_ofPred_eq, map_mul ρ] at *
    generalize ρ v 0 2 = s' at s
    generalize ρ w 0 2 = t' at t
    rw [s, t, upperTriangularThree_mul₂, map_mul, map_mul, hc, hd]; rfl
  · simp [c1, d1, upperTriangularThree_one₂]
  · convert isClosed_iInter fun k' => isClosed_iInter fun l => mk_cl (fun I => (r1 k' l I).1) (upperTriangularThree_entry_of_entries (P := fun F : V → PS p σ => ∀ I, Continuous fun v => F v I) A B c d (ρ · 0 2)
      ⟨mk_cm (fun I => (k I).1) fun I => (k I).2.1, mk_cm (fun I => (k I).2.2.1) fun I => (k I).2.1, fun I => (r1 0 2 I).1, fun I => (k I).2.1, fun I => (k I).2.2.2,
        fun _ => continuous_const, fun _ => continuous_const⟩ k' l)
    exact Set.ext fun v => by simp only [Set.mem_iInter]; exact Matrix.ext_iff.symm
  · show ρ _ = _
    simp only [r2, m1, h]; rfl
theorem s3_of (rv : FamiliesFromGenerators) : S3 := by
  classical
  intro p _ V _ _ _ _ _ _ g a b hP sf ch c T s β ⟨u1, u2, u3⟩ iv _ lb hs m l hl I J dg
  have := NoZeroDivisors.to_isCancelMulZero (PS p ((Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g)))
  obtain ⟨o, o', ne⟩ := (Fin.nontrivial_iff_two_le.2 sf.1).exists_pair_ne
  obtain ⟨i1, i2, x1, x2, tn⟩ : ∃ i1 i2 : PS p (Fin g ⊕ Fin g) →+* PS p ((Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g)), (∀ i, i1 (X i) = X (.inl i)) ∧ (∀ i, i2 (X i) = X (.inr i)) ∧
      ∀ f h I J, (i1 f * i2 h) (I.sumElim J) = f I * h J := ⟨(rename Sum.inl).toRingHom, (rename Sum.inr).toRingHom, rename_X _, rename_X _, rename_inl_mul_rename_inr_apply_sumElim⟩
  obtain ⟨Δ, x3, hΔ⟩ := s3_sub (p := p) (fun i : Fin g ⊕ Fin g => (1 + X (Sum.inl i)) * (1 + X (Sum.inr i)) - 1) fun i => by simp
  have al : ∀ {P : _ → Prop}, (∀ I J : Fin g ⊕ Fin g →₀ ℕ, P (I.sumElim J)) → ∀ K, P K := fun h K => Finsupp.comapDomain_sumElim_comapDomain K ▸ h _ _
  have t1 : ∀ f I J, i1 f (Finsupp.sumElim I J) = f I * (1 : PS p _) J := fun f I J => by rw [← tn, map_one, mul_one]
  have t2 : ∀ f I J, i2 f (Finsupp.sumElim I J) = (1 : PS p _) I * f J := fun f I J => by rw [← tn, map_one, one_mul]
  have k1 : ∀ f : V → PS p _, (∀ I, Continuous fun v => f v I) → ∀ K, (Continuous fun v => i1 (f v) K) ∧ (Continuous fun v => i2 (f v) K) ∧ Continuous fun v => Δ (f v) K :=
    fun f h => al fun I J => by
      obtain ⟨S, x, -, e⟩ := hΔ (I.sumElim J)
      simp only [t1, t2, e]
      exact ⟨(h I).mul_const _, (h J).const_mul _, continuous_finsetSum _ fun _ _ => (h _).const_mul _⟩
  have k2 := k1 ch fun I => (u2 I).1
  obtain ⟨v1, v2, v3⟩ := u3 (.inl o) (.inr o)
  replace lb := lb (.inl o) (.inr o)
  replace hs := hs (.inl o) (.inr o)
  generalize c (.inl o) (.inr o) = c, β (.inl o) (.inr o) = β at v1 v2 v3 lb hs
  have k3 := k1 c fun I => (v2 I).1
  replace v3 : ∀ k, c (Sum.elim a b k) = if k.elim id id = o then X k else 0 := fun k => by
    rw [v3]; rcases k with k | k <;> by_cases e : k = o <;> simp [e, fx]
  have dc : ∀ v, Δ (ch v) = i1 (ch v) * i2 (ch v) := mk_ind hP sf ⟨⟨{v | Δ (ch v) = i1 (ch v) * i2 (ch v)}, fun {v w} s t => by
    rw [Set.mem_ofPred_eq] at *
    simp only [map_mul, s, t]; ring⟩, by simp⟩ (mk_cl (fun K => (k2 K).2.2) (mk_cm (fun K => (k2 K).1) fun K => (k2 K).2.1)) fun i => by
      show Δ _ = _
      simp [u1, x1, x2, x3]
  have l1 : ∀ v, cf T (fun v => i1 (c v) * i2 (ch v)) v = i1 (cf T c v) * i2 (ch v) := fun v => funext (al fun I J => by rw [tn]; simp only [cf, tn, lb])
  have l2 : ∀ v, cf T (fun v => i2 (c v)) v = i2 (cf T c v) := fun v => funext (al fun I J => by
    rw [t2]; simp only [cf, t2]; exact congrFun (T.map_smul _ (c · J)) v)
  have l3 : ∀ v, cf T (fun v => Δ (c v)) v = Δ (cf T c v) := fun v => funext fun K => by
    obtain ⟨S, x, -, e⟩ := hΔ K
    rw [e]; simp only [cf, e]
    rw [show (fun y => ∑ I ∈ S, x I * c y I) = ∑ I ∈ S, x I • (c · I) from funext fun y => by rw [Finset.sum_apply]; rfl, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun I _ => by rw [map_smul]; rfl
  have n1 : ∀ i, (1 + X i : PS p ((Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g))) - 1 ≠ 0 := fun i => by simpa using mk_ne i
  have n2 : ∀ i, (1 + X i : PS p ((Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g))) ≠ 0 := fun i e => by simpa using congrArg constantCoeff e
  have n3 : ∀ i, ((1 + X (.inl i)) * (1 + X (.inr i)) : PS p ((Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g))) - 1 ≠ 0 := fun i e =>
    not_X_dvd_X_of_ne (C := ℂ_[p]) (Sum.inl_ne_inr (a := i) (b := i)) ⟨-(1 + X (.inl i)), by linear_combination e⟩
  have key : ∀ u ∈ s3O p _, ∃ f : V → PS p _, (∀ K, Continuous fun v => f v K) ∧ (∀ v w, f (v * w) = Δ (ch v) * f w + i1 (c v) * i2 (ch v) * i2 (c w) + f v) ∧
      (∀ i, f (Sum.elim a b i) = u * Δ (c (Sum.elim a b i)) - i2 (c (Sum.elim a b i))) ∧ Δ (X (.inl o')) * (cf T f (a o) - (i1 s + i2 s) * f (a o) + i1 β * (1 + X (.inr (.inl o)) - 1) -
        i2 β * (1 + X (.inl (.inl o)) - 1) * (1 + X (.inr (.inl o)))) = Δ (X (.inl o)) * cf T f (a o') := fun u w => by
    obtain ⟨ρ, f, r1, r2, r3⟩ := s3_fam rv hP sf (i1.toMonoidHom.comp ch) (i2.toMonoidHom.comp ch) (c := fun v => i1 (c v)) (d := fun v => i2 (c v)) .inl .inr
      (fun i => if i = o then 1 else 0) u (fun i => by split_ifs <;> simp) w (fun K => ⟨(k2 K).1, (k2 K).2.1, (k3 K).1, (k3 K).2.1⟩) (by simp [v1]) (by simp [v1]) fun i => by
        simp only [v3]; split_ifs <;> simp [u1, x1, x2]
    replace r2 : ∀ v, ρ v = !![i1 (ch v) * i2 (ch v), i1 (c v) * i2 (ch v), f v; 0, i2 (ch v), i2 (c v); 0, 0, 1] := r2
    obtain ⟨t, Z, t0, z⟩ := iv _ (Fin 3) ρ r1
    have q : ((ρ · 0 1) = fun v => i1 (c v) * i2 (ch v)) ∧ ((ρ · 1 2) = fun v => i2 (c v)) ∧ (ρ · 0 2) = f ∧ ((ρ · 1 0) = fun _ => 0) ∧ (ρ · 2 1) = fun _ => 0 := by
      simp [r2]
    have a1 := u1 (.inl o)
    have a2 := u1 (.inl o')
    have a3 := v3 (.inl o)
    have a4 := v3 (.inl o')
    have a5 := r3 (.inl o')
    simp only [Sum.elim_inl, id, ne.symm, ↓reduceIte, zero_mul] at a1 a2 a3 a4 a5
    refine ⟨f, fun K => q.2.2.1 ▸ (r1 0 2 K).1, fun v w => ?_, fun i => ?_, ?_⟩
    · simpa [r2, dc, mul_fin_three, add_assoc] using congrFun₂ (map_mul ρ v w) 0 2
    · rw [r3, v3]; split_ifs <;> simp [x2, x3]
    rw [x3, x3]
    refine s3_alg (Z := Z) t0 (n1 _) (n1 _) (n2 _) (n1 _) (n1 _) (n2 _) (M := ρ (a o)) (M' := ρ (a o')) (by simp [r2, a1, a3, x1, x2]) (by simp [r2, a2, a4, a5, x1, x2])
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [← z] <;> simp only [q, l1, l2, hs, mk_0, a1, a2, a3, a4, map_add, map_mul, map_sub, map_one, map_zero, x1, x2] <;> ring
  obtain ⟨f, f1, f2, f3, f4⟩ := key 1 (one_mem _)
  obtain ⟨h, h1, h2, h3, h4⟩ := key 0 (zero_mem _)
  obtain rfl : f = h + fun v => Δ (c v) := funext fun v => sub_eq_zero.1 (congrFun (mk_zero hP sf (Δ.toMonoidHom.comp ch) (c := fun v => f v - (h v + Δ (c v)))
    (fun x y => by simp [f2, h2, v1]; ring) (fun K => (f1 K).sub ((h1 K).add (k3 K).2.2)) fun i => by rw [f3, h3]; ring) v)
  have ad : ∀ v, cf T (h + fun v => Δ (c v)) v = cf T h v + cf T (fun v => Δ (c v)) v := congrFun ((mkL T).map_add _ _)
  have a1 := u1 (.inl o)
  have a2 := u1 (.inl o')
  have a3 := v3 (.inl o)
  have a4 := v3 (.inl o')
  simp only [Sum.elim_inl, id, ne.symm, ↓reduceIte] at a1 a2 a3 a4
  simp only [ad, l3, hs, a1, a2, a3, a4, Pi.add_apply, map_add, map_mul, add_sub_cancel_left, map_zero] at f4
  have e : Δ s = i1 s + i2 s := mul_left_cancel₀ (mul_ne_zero (x3 (.inl o') ▸ n3 _ : Δ (X (.inl o')) ≠ 0) (x3 (.inl o) ▸ n3 _ : Δ (X (.inl o)) ≠ 0)) (by linear_combination f4 - h4)
  obtain ⟨S, x, le, w⟩ := hΔ (I.sumElim J)
  rw [← t1, ← t2, show i1 s _ + i2 s _ = Δ s (I.sumElim J) from (congrFun e _).symm, w]
  simp only [← tn, ← dc, w, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K n => ?_
  rw [← hl K ((le K n).trans (by simpa [Finsupp.sumElim_eq_add, Finsupp.degree_mapDomain] using dg)), Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
end ProPGrothendieck.SurfaceGroupOuterActions.M
