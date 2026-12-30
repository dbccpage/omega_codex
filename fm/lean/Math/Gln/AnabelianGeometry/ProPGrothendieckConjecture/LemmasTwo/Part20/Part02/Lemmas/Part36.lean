import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part09

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open Filter Topology ProPGrothendieck.IR ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open scoped Pointwise
theorem exists_mem_forall_ne_zero_of_add_closed {J R : Type} [Finite J] [CommRing R] [IsDomain R] [CharZero R] {S : Set (J → R)} (ne : S.Nonempty) (ad : ∀ u ∈ S, ∀ v ∈ S, u + v ∈ S) (h : ∀ j, ∃ v ∈ S, v j ≠ 0) : ∃ v ∈ S, ∀ j, v j ≠ 0 := by
  suffices ∀ F : Set J, F.Finite → ∃ v ∈ S, ∀ j ∈ F, v j ≠ 0 from (this _ Set.finite_univ).imp fun v a => ⟨a.1, fun j => a.2 j trivial⟩
  refine fun F f => f.induction_on _ (ne.imp fun v m => ⟨m, by simp⟩) fun {i F} _ f ⟨u, a, b⟩ => ?_
  obtain ⟨v, c, d⟩ := h i
  have m : ∀ n : ℕ, u + n • v ∈ S := fun n => n.rec (by simpa using a) fun n q => by rw [succ_nsmul, ← add_assoc]; exact ad _ q _ c
  obtain ⟨n, q⟩ := ((eventually_all_finite (f.insert i)).2 fun j o => eventually_cofinite.2 (Set.Subsingleton.finite fun x y z w => by
    simp only [Set.mem_setOf, not_not, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul] at y w
    refine Nat.cast_injective (mul_right_cancel₀ (fun e : v j = 0 => ?_) (add_left_cancel (y.trans w.symm)))
    exact o.elim (fun t => d (t ▸ e)) fun t => b j t (by simpa [e] using y)) : ∀ᶠ n : ℕ in cofinite, ∀ j ∈ insert i F, (u + n • v) j ≠ 0).exists
  exact ⟨_, m n, q⟩
section
variable {p : ℕ} [hp : Fact p.Prime]
theorem eventually_not_pow_dvd_of_ne_zero₂ {x : ℤ_[p]} (h : x ≠ 0) : ∀ᶠ m in atTop, ¬ (p : ℤ_[p]) ^ m ∣ x := eventually_atTop.2 ⟨x.valuation + 1, fun m l o => by
  have := (PadicInt.mem_span_pow_iff_le_valuation x h m).1 (Ideal.mem_span_singleton.2 o)
  omega⟩
theorem exists_sk_le_of_finite {I : Type} [Finite I] {K : I → Subgroup (padicAbsGaloisGroup p)} (h : ∀ i, Sk (K i)) : ∃ L, Sk L ∧ ∀ i, L ≤ K i := by
  suffices ∀ F : Set I, F.Finite → ∃ L, Sk L ∧ ∀ i ∈ F, L ≤ K i from (this _ Set.finite_univ).imp fun v a => ⟨a.1, fun j => a.2 j trivial⟩
  exact fun F f => f.induction_on _ ⟨⊤, ⟨isClosed_univ, fun B s _ => by rwa [inf_top_eq]⟩, by simp⟩ fun {i F} _ _ ⟨L, a, b⟩ => ⟨L ⊓ K i, ⟨a.1.inter (h i).1, fun B s o => inf_assoc B L (K i) ▸ (h i).2 _ (a.2 B s o) (o.inter a.1)⟩,
    fun j o => o.elim (fun t => t ▸ inf_le_right) fun t => inf_le_left.trans (b j t)⟩
theorem gi_mul₂ {F : ClosedCurveField p} {W : CurveWithCusps F} {g g'} (a : AutomorphismAuxCondition W g) (b : AutomorphismAuxCondition W g') : AutomorphismAuxCondition W (g * g') := ⟨⟨fun s => by rw [← b.1.1 s, ← a.1.1 (g' * s * _)]; simp [mul_assoc], fun V => by rw [mul_smul, a.1.2, b.1.2]⟩, map_mul F.res g g' ▸ mul_mem a.2.1 b.2.1,
  fun m => by rw [map_mul, AlgEquiv.mul_apply, b.2.2.1, a.2.2.1], fun e z => funext fun s => by
    have := (congrFun (b.2.2.2 e z) (g⁻¹ * s * g)).trans (congrFun (a.2.2.2 e z) s)
    simpa [cj, mul_assoc] using this⟩
variable {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] (α : E →* MulAut Q) (P : Set (E × padicAbsGaloisGroup p)) {O : Subgroup Q}
variable (p O) in
def Tq (s : E) : Prop := ∀ y : O, ∃ m : α s y ∈ O, ∀ l : O →* Multiplicative ℤ_[p], Continuous l → l ⟨_, m⟩ = l y
omit [IsTopologicalGroup Q] in
theorem exists_mem_to_iff_tq {s} : (∃ c ∈ HomologyTrivialStabilizer₂ p {⇑(α s)} O, ∀ y, (c y).1 = α s y) ↔ Tq p α O s := ⟨fun ⟨c, a, b⟩ y => ⟨b y ▸ (c y).2, fun l o => (congrArg l (Subtype.ext (b y).symm)).trans (a.2 l o y)⟩,
  fun h => ⟨fun y => ⟨_, (h y).1⟩, ⟨⟨_, rfl, fun _ => rfl⟩, fun l o y => (h y).2 l o⟩, fun _ => rfl⟩⟩
variable {ι : Type} {F : ι → ClosedCurveField p} (W : ∀ b, CurveWithCusps (F b)) (h : ∀ b, (F b).Au → Q)
def Tr (s : E) (g : ∀ b, (F b).Au) (q : ι → O) : Prop := Tq p α O s ∧ ∀ b, AutomorphismAuxCondition (W b) (g b) ∧ ActsUpToConjugation α P (W b) (h b) (g b) s (q b)
variable {α P W h} (c : ∀ a ∈ P, ∀ b ∈ P, a * b ∈ P) {l : O →* Multiplicative ℤ_[p]} (cl : Continuous l)
include c cl
omit [IsTopologicalGroup Q]
theorem exists_transport_mul_padic_hom_add {s s' g g'} {q q' : ι → O} (a : Tr α P W h s g q) (b : Tr α P W h s' g' q') : ∃ r : ι → O, Tr α P W h (s * s') (g * g') r ∧ ∀ i, (l (r i)).toAdd = (l (q i)).toAdd + (l (q' i)).toAdd :=
  ⟨fun i => q i * ⟨_, (a.1 (q' i)).1⟩, ⟨fun y => by
    obtain ⟨m, u⟩ := b.1 y
    obtain ⟨n, v⟩ := a.1 ⟨_, m⟩
    exact ⟨by rwa [map_mul], fun l o => by simpa only [map_mul α, MulAut.mul_apply] using (v l o).trans (u l o)⟩, fun i => ⟨gi_mul₂ (a.2 i).1 (b.2 i).1, (gi_mul₂ (a.2 i).1 (b.2 i).1).1, by simpa using c _ (a.2 i).2.2.1 _ (b.2 i).2.2.1, fun t m => by
      have := (a.2 i).2.2.2 _ (((b.2 i).1.1.1 t).2 m)
      rw [(b.2 i).2.2.2 t m] at this
      simpa [mul_assoc] using this⟩⟩, fun i => by rw [map_mul, (a.1 (q' i)).2 l cl, toAdd_mul]⟩
theorem exists_transport_pow_padic_hom_mul {s g} {q : ι → O} (a : Tr α P W h s g q) (k : ℕ) : ∃ r : ι → O, Tr α P W h (s ^ (k + 1)) (g ^ (k + 1)) r ∧ ∀ i, (l (r i)).toAdd = (k + 1 : ℕ) * (l (q i)).toAdd := by
  induction k with
  | zero => exact ⟨q, by simpa using a, by simp⟩
  | succ k i =>
    obtain ⟨r, u, v⟩ := i
    obtain ⟨t, x, y⟩ := exists_transport_mul_padic_hom_add c cl u a
    exact ⟨t, by rwa [pow_succ, pow_succ g], fun i => by rw [y, v]; push_cast; ring⟩
end
set_option maxHeartbeats 800000 in
theorem allTailsOnBall_of_valuesVaryContinuously (ze : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ η : ℕ → Qb p, CurvesOverTowers.IsCompatibleRootsOfUnity₃ 2 η) (vh : CurvesOverTowers.VH) (rp : FinitelyManyGraphClasses) (xz : GraphClassExtensionByZero) (nb : GraphAuxiliaryStatement) (cl : LevelsConjugatesClasses) (hh : SmallGroupLiftsToVertices) (ve : ValuesExistUnitValueOnto) (ov : ValuesVaryContinuously) (tw : TailsForPower) (st : ST) : AllTailsOnBall := by
  intro p hp Y k G k0 gd rg K Ω E _ _ _ _ _ _ _ _ X ι α a1 a2 a3 a4 N v
  classical
  have p2 := Y.odd
  obtain ⟨η, hη⟩ := ze p p2
  obtain ⟨O, le, l₀, n₀, gn⟩ := st p Y k G k0 gd rg K Ω E X ι α a1 a2 a3 a4 η N v hη
  replace cl := cl p Y k G k0 gd rg K Ω E X ι α a1 a2 a3 a4
  obtain ⟨pm, hh⟩ := hh p Y k G k0 gd rg K Ω E X ι α a1 a2 a3 a4
  generalize MotivicMarkedExtensions.PairsOverPlace X.π.toMonoidHom ι = P at *
  obtain ⟨T, t1, t2, t3⟩ := rp p Y k G k0 gd rg O
  have dv : O.toSubgroup ⊓ G.D v ∈ LayerVertexGroups G O.toSubgroup := ⟨v, 1, congrArg _ (by ext; simp)⟩
  refine ⟨O, le, ?_⟩
  generalize O.toSubgroup ⊓ G.D v = D at *
  have := (t2.inter_of_left (OtherVertexGroups G O.toSubgroup D)).to_subtype
  obtain ⟨A, A0, A1⟩ : ∃ A : Option ↥(T ∩ OtherVertexGroups G O.toSubgroup D) → Subgroup Y.Q, A none = D ∧ ∀ b, A (some b) = b := ⟨(·.elim D (·.1)), rfl, fun _ => rfl⟩
  have Av : ∀ b, A b ∈ LayerVertexGroups G O.toSubgroup := fun b => b.rec (by rwa [A0]) fun b => by rw [A1]; exact b.2.2.1
  have AO : ∀ b, A b ≤ O.toSubgroup := fun b => let ⟨_, _, e⟩ := Av b; e.le.trans inf_le_left
  choose F W h r c e₀ d₀ cu ev z₀ k₀ f₀ s₀ nv using fun b => gn _ (Av b)
  have hA : ∀ b, ∀ s ∈ (W b).J, h b s ∈ A b := fun b s m => (cu b).2.2.1.le ⟨s, m, rfl⟩
  obtain ⟨e, e1, e2⟩ : ∃ e : (O.toSubgroup →* Multiplicative ℤ_[p]) → ∀ b, (F b).Au → ℤ_[p], (∀ l b, ∀ s ∈ (W b).J, ∀ y : O.toSubgroup, y = h b s → e l b s = (l y).toAdd) ∧ ∀ l b, ∀ s ∉ (W b).J, e l b s = 0 :=
    ⟨fun l b s => if m : s ∈ (W b).J then (l ⟨_, AO b (hA b s m)⟩).toAdd else 0, fun l b s m y o => (dif_pos m).trans (congrArg (fun y => (l y).toAdd) (Subtype.ext o.symm)), fun l b s m => dif_neg m⟩
  have ez : ∀ (l : _ →* _) b, Continuous l → (W b).IsPadicClass p (e l b) := fun l b o => ((cl _ _ _ _ (cu b)).2.2.2 _).2 ⟨e2 l b, l.comp (Subgroup.inclusion (AO b)), o.comp (continuous_subtype_val.subtype_mk _), fun s m y u => e1 l b s m _ u⟩
  have eu : ∀ (l : _ →* _) b (x : (F b).Au → ℤ_[p]), (∀ s ∉ (W b).J, x s = 0) → (∀ s (m : s ∈ (W b).J), x s = (l ⟨_, AO b (hA b s m)⟩).toAdd) → x = e l b := fun l b x u w => funext fun s => (em _).elim (fun m => (w s m).trans (e1 l b s m _ rfl).symm) fun m => (u s m).trans (e2 l b s m).symm
  have ed : ∀ (l l' : _ →* _) b (a : ℤ_[p]), (∀ y, a ∣ (l y).toAdd - (l' y).toAdd) → ∀ u, a ∣ e l b u - e l' b u := fun l l' b a o u => (em _).elim (fun m => by rw [e1 l b u m ⟨_, AO b (hA b u m)⟩ rfl, e1 l' b u m ⟨_, AO b (hA b u m)⟩ rfl]; exact o _) fun m => by simp [e2 _ b u m]
  obtain rfl : e₀ = e l₀ := funext fun b => eu _ b _ (z₀ b).2.1 fun s m => k₀ b s m _ rfl
  obtain ⟨j, β, S₀, K₀, b1, b2, b3, nv⟩ := nv none A0
  choose μ m1 m2 m3 using fun t => show ∃ l : O.toSubgroup →* Multiplicative ℤ_[p], Continuous l ∧ β t = e l none ∧ ∀ b, 0 = e l (some b) by
    obtain ⟨u, f, x, y⟩ := ((cl _ _ _ _ (cu none)).2.2.2 _).1 (b1 t).1
    obtain ⟨l, i1, i2, i3⟩ := xz p Y k G k0 gd rg O _ (Av none) f x fun i g z o => by
      obtain ⟨V, w, s, m, q, a⟩ := ((cu none).2.2.2.2.1 _ z.2).1 ⟨i, g, o⟩
      exact (y s m z a.symm).symm.trans ((b1 t).2 V w s m q)
    exact ⟨l, i1, eu _ _ _ u fun s m => (y s m ⟨_, hA _ s m⟩ rfl).trans (congrArg toAdd (i2 _ _ rfl).symm), fun b => eu _ _ _ (fun _ _ => rfl) fun s m => (congrArg toAdd (i3 b.1 (by rw [A0]; exact b.2.2) _ (A1 b ▸ hA _ s m))).symm⟩
  choose S K' s1 s2 s3 using fun (z : Σ b, Fin (r b)) => (ve p _ p2 (W z.1)).1 η _ _ hη (f₀ z.1 z.2).1
  obtain ⟨L, l1, l2⟩ := exists_sk_le_of_finite (K := fun o : Option (Σ b, Fin (r b)) => o.elim K₀ K') fun o => o.rec b3 s2
  choose θ θ1 θ2 using fun b => show ∃ t, Transcendental (Qb p) t ∧ (W b).J ≤ (F b).PointwiseFixingSubgroup {t} from let ⟨_, _, e, t, m, a⟩ := (W b).lv; ⟨t, a, e.le.trans (Fx_le_Fx_of_subset (Set.singleton_subset_iff.2 (.inl m)))⟩
  obtain ⟨N₀, n1, n2, n3⟩ := hh O _ F W h A (fun b => {θ b} ∪ b.rec S₀ fun b => ⋃ i, S ⟨some b, i⟩) fun b => ⟨cu b, (Set.finite_singleton _).union (b.rec b2 fun b => Set.finite_iUnion fun i => s1 ⟨some b, i⟩)⟩
  choose s w0 g w1 q w2 w3 w4 w5 using fun σ : (N₀ ⊓ L :) => n3 σ σ.2.1
  choose x hx using fun σ (z : Σ b : ↥(T ∩ OtherVertexGroups G O.toSubgroup D), Fin (r (some b))) => s3 ⟨some z.1, z.2⟩ (g σ _) (Fx_le_Fx_of_subset (X := F (some z.1)) (fun _ m => .inr (Set.mem_iUnion.2 ⟨z.2, m⟩)) (w1 σ (some z.1))) (w4 σ _) ((w3 σ _).symm ▸ l2 (some _) σ.2.2)
  obtain ⟨n, nn⟩ := nb p Y k G k0 gd rg O l₀ n₀
  obtain ⟨a, ⟨d₁, x₁, f₁, y₁⟩, sa⟩ := ((nv _ _ (g · none) _ (fun σ z => x σ z + (l₀ ⟨_, w2 σ none⟩).toAdd - (l₀ ⟨_, w2 σ (some z.1)⟩).toAdd) (fun σ z t => (μ t ⟨_, w2 σ none⟩).toAdd - (μ t ⟨_, w2 σ (some z.1)⟩).toAdd) (l1.2 _ n1 n2)
    (fun σ m => ⟨⟨σ, m⟩, w3 _ _⟩) fun σ => ⟨w4 σ _, Fx_le_Fx_of_subset Set.subset_union_right (w1 σ none), (w3 σ _).symm ▸ l2 none σ.2.2⟩).and_eventually (eventually_all.2 fun t => ((continuous_apply t).tendsto 0).eventually
      (mem_of_superset (Metric.closedBall_mem_nhds 0 (zpow_pos (Nat.cast_pos.2 hp.1.pos) (-(n + 1 : ℕ) : ℤ))) fun y o => Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow ..).1 (mem_closedBall_zero_iff.1 o))))).exists
  obtain ⟨l₁, c₁, u₁⟩ : ∃ l : O.toSubgroup →* Multiplicative ℤ_[p], Continuous l ∧ ∀ y, (l y).toAdd = (l₀ y).toAdd + ∑ t, a t * (μ t y).toAdd := ⟨.mk' (fun y => ofAdd ((l₀ y).toAdd + ∑ t, a t * (μ t y).toAdd)) fun y z => by
    simp only [map_mul, toAdd_mul, mul_add, Finset.sum_add_distrib, ← ofAdd_add, add_add_add_comm], (continuous_toAdd.comp n₀.1).add (continuous_finsetSum _ fun t _ => continuous_const.mul (continuous_toAdd.comp (m1 t))), fun _ => rfl⟩
  have e3 : ∀ b, e l₀ b + ∑ t, a t • e (μ t) b = e l₁ b := fun b => eu _ _ _ (fun s m => by simp [e2 _ b s m]) fun s m => by simp [u₁, e1 _ b s m ⟨_, AO b (hA b s m)⟩ rfl]
  simp only [m2, e3] at f₁ y₁
  have e4 : ∀ b, e l₀ (some b) = e l₁ (some b) := fun b => by simp [← e3, ← m3]
  obtain ⟨d, z, f, y, σ, ne⟩ : ∃ (d : ∀ b, Fin (r b) → _) (z : ∀ b, Fin (r b) → _ → ℤ_[p]), (∀ b, CurvesOverTowers.IsZeroFamilyOffCusps (W b) (e l₁ b) (d b)) ∧ (∀ b i σ, CurvesOverTowers.HasValuesAtZero (W b) η (e l₁ b) 0 (d b i) (g σ b) (z b i σ) 0) ∧ ∃ σ : Option (Fin (r none) × Σ b, Fin (r (some b))) → _, ∀ u,
      z none u.1 (σ (some u)) - (l₁ ⟨_, w2 (σ (some u)) none⟩).toAdd - (z _ u.2.2 (σ (some u)) - (l₁ ⟨_, w2 (σ (some u)) (some u.2.1)⟩).toAdd) ≠ 0 := by
    choose τ t using fun i => (y₁ i).2
    exact ⟨fun b => b.rec d₁ fun b => d₀ _, fun b => b.rec x₁ fun b i σ => x σ ⟨b, i⟩, fun b => b.rec f₁ fun b => e4 b ▸ f₀ _, fun b => b.rec (fun i => (y₁ i).1) fun b i σ => e4 b ▸ hx σ ⟨b, i⟩, (·.elim 1 fun u => τ u.1 u.2), fun u o => t u.1 u.2 (by
      simp only [u₁, mul_sub, Finset.sum_sub_distrib, Option.elim] at o ⊢; linear_combination o)⟩
  obtain ⟨κ, hκ⟩ := (eventually_all.2 fun u => eventually_not_pow_dvd_of_ne_zero₂ (ne u)).exists
  choose ν hν using fun b => ov p _ p2 (W b) η _ _ (d b) _ (fun u => g (σ u) b) (fun i u => z b i (σ u)) κ hη (f b) fun u => ⟨w4 _ b, fun i => y b i _⟩
  obtain ⟨M, hM⟩ := ((eventually_all.2 fun b => eventually_ge_atTop (ν b)).and ((eventually_ge_atTop κ).and (eventually_ge_atTop (n + 1)))).exists
  refine ⟨l₁, M, c₁, fun l c₂ u₂ => ?_⟩
  have u₃ : ∀ y, (p : ℤ_[p]) ^ (n + 1) ∣ (l y).toAdd - (l₀ y).toAdd := fun y => by
    convert dvd_add ((pow_dvd_pow _ hM.2.2).trans (u₂ y)) (Finset.dvd_sum fun t (_ : t ∈ Finset.univ) => Dvd.dvd.mul_right (sa t) (μ t y).toAdd) using 1
    rw [u₁]; ring
  refine ⟨(nn l c₂ fun y => (pow_dvd_pow _ n.le_succ).trans (u₃ y)).2, fun B B0 => ?_⟩
  have sj : ∀ b, (e l b).Surjective := fun b => (s₀ b 1).elim fun u o => (ve p _ p2 _).2 _ u (ez l b c₂) (by_contra fun i => PadicInt.prime_p.not_dvd_one (by
    simpa [o] using dvd_sub ((PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.not_isUnit_iff.1 i)) ((dvd_pow_self _ n.succ_ne_zero).trans (ed l l₀ b _ u₃ u))))
  choose d' f' z' y' x' using fun b => hν b _ (ez l b c₂) (ed l l₁ b _ fun y => (pow_dvd_pow _ (hM.1 b)).trans (u₂ y))
  have tr : ∀ σ, Tr α P W h (s σ) (g σ) fun b => (⟨_, w2 σ b⟩ : O.toSubgroup) := fun σ => ⟨(exists_mem_to_iff_tq α).1 (w0 σ), fun b => ⟨w4 σ b, w5 σ b⟩⟩
  have iw : ∀ {b g}, AutomorphismAuxCondition (W b) g → CurvesOverTowers.IsInertiaFixingClasses (W b) (e l b) (l := 2) 0 g := fun o => ⟨o.1, o.2.1, o.2.2.1, o.2.2.2 _ (ez l _ c₂), map_zero _⟩
  obtain ⟨_, ⟨s, g, q, x, ⟨tr, fx⟩, y, rfl⟩, ne⟩ := exists_mem_forall_ne_zero_of_add_closed (S := {w | ∃ s g, ∃ (q : _ → O.toSubgroup) (x : ∀ b, Fin (r b) → ℤ_[p]), (Tr α P W h s g q ∧ ∀ b, g b ∈ (F b).PointwiseFixingSubgroup {θ b}) ∧ (∀ b i, CurvesOverTowers.HasValuesAtZero (W b) η (e l b) 0 (d' b i) (g b) (x b i) 0) ∧
      w = fun u : Fin (r none) × Σ b, Fin (r (some b)) => x none u.1 - (l (q none)).toAdd - (x _ u.2.2 - (l (q (some u.2.1))).toAdd)}) ⟨_, _, _, _, _, ⟨tr (σ none), fun b => Fx_le_Fx_of_subset Set.subset_union_left (w1 _ b)⟩, fun b i => y' b i none, rfl⟩ (by
      rintro _ ⟨s, g, q, x, ⟨t, j⟩, y, rfl⟩ _ ⟨s', g', q', x', ⟨t', j'⟩, y', rfl⟩
      obtain ⟨u, a, b⟩ := exists_transport_mul_padic_hom_add pm c₂ t t'
      exact ⟨_, _, u, x + x', ⟨a, fun b => mul_mem (j b) (j' b)⟩, fun b i => by simpa using ((vh p _ p2 (W b) 2 η _ 0 _ p2.symm hη ((f' b i).1.1 η hη)).2 _ _ _ _ _ _ (iw (t.2 b).1) (iw (t'.2 b).1) (y b i) (y' b i)).1, funext fun u => by simp [b]; ring⟩)
    fun u => ⟨_, ⟨_, _, _, _, ⟨tr (σ (some u)), fun b => Fx_le_Fx_of_subset Set.subset_union_left (w1 _ b)⟩, fun b i => y' b i (some u), rfl⟩, fun o => hκ u (by
      have i := fun y => (pow_dvd_pow _ hM.2.1).trans (u₂ y)
      convert dvd_sub (dvd_sub (x' _ u.2.2 (some u)) (i ⟨_, w2 (σ (some u)) (some u.2.1)⟩)) (dvd_sub (x' _ u.1 (some u)) (i ⟨_, w2 (σ (some u)) none⟩)) using 1
      linear_combination o)⟩
  choose ξ ξ0 hξ using fun b => tw p _ p2 (W b) η _ _ (d' b) (g b) (x b) hη (f' b) (tr.2 b).1 (y b)
  have := Fintype.ofFinite (Option ↥(T ∩ OtherVertexGroups G O.toSubgroup D))
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.prod_ne_zero_iff.2 fun b (_ : b ∈ Finset.univ) => ξ0 b)
  obtain ⟨q', tr', u'⟩ := exists_transport_pow_padic_hom_mul pm c₂ tr i
  filter_upwards [eventually_all.2 fun b => hξ b (i + 1) (hi ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ b) :), eventually_all.2 fun u => eventually_not_pow_dvd_of_ne_zero₂ (mul_ne_zero (Nat.cast_ne_zero.2 B0) (mul_ne_zero (Nat.cast_ne_zero.2 i.succ_ne_zero) (ne u)))] with m H nd
  have key : ∀ b (w : O.toSubgroup) S, (∀ j, (i + 1 : ℕ) * (x b j - (l (q b)).toAdd) ∈ S) → AllTailsMovedAsDeckMaps α P (W b) (MulAut.conj w.1 ∘ h b) l m (s ^ (i + 1)) S := fun b w S o => by
    let ρ := (ZMod.ringEquivCongr (pow_succ p m)).toRingHom.comp (PadicInt.toZModPow (m + 1))
    have r1 : ∀ (u : ℤ_[p]) (a : ℤ), ρ u = a ↔ (p : ℤ_[p]) ^ (m + 1) ∣ u - a := fun u a => by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, ← map_intCast ρ, ← sub_eq_zero, ← map_sub]; exact map_eq_zero_iff _ (RingEquiv.injective _)
    have r2 : ∀ s ∈ (W b).J, ∀ y : O.toSubgroup, y = (MulAut.conj w.1 ∘ h b) s → e l b s = (l y).toAdd := fun s m y o => by
      rw [e1 l b s m (w⁻¹ * y * w) (by simp [o, mul_assoc])]; simp
    have r3 : ∀ y, ∃ u ∈ (W b).J, e l b u = y := fun y => (sj b y).elim fun u o => (em _).elim (fun m => ⟨u, m, o⟩) fun m => ⟨1, one_mem _, by simpa [← o, e2 l b u m] using (ez l b c₂).1 1 (one_mem _) 1 (one_mem _)⟩
    obtain ⟨v, t⟩ := H b (ρ ∘ e l b) fun s _ => r1 _
    obtain ⟨m', t'⟩ := tr'.1 w
    refine ⟨_, _, _, w * q' b * (⟨_, m'⟩ : O.toSubgroup)⁻¹, ρ ∘ e l b, v, ev b, ⟨(tr'.2 b).2.1, (tr'.2 b).2.2.1, fun s m => by rw [Function.comp, (tr'.2 b).2.2.2 s m]; simp [-map_pow, mul_assoc]⟩, (tr'.2 b).1.2.1, (r3 1).imp fun u a => ⟨a.1, (congrArg ρ a.2).trans (map_one ρ)⟩, ⟨_, θ1 b, θ2 b, mem_Fx_iff_forall_apply_eq.1 (pow_mem (fx b) (i + 1)) _ rfl⟩,
      fun s m y a o => r2 s m y o ▸ r1 _ a, fun j => ⟨(t j).1, fun j' s m V a c => (f' b j).2 j' s m V ((t j).2.1 a) ((t j').2.1 c), (r3 _).imp fun u a => ⟨a.1, (t j).2.2 u a.1 a.2, fun y c => ?_⟩⟩⟩
    convert o j using 1
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, t' l c₂, u', ← r2 u a.1 y c, a.2]; ring
  refine ⟨_, Set.range fun j => (i + 1 : ℕ) * (x none j - (l (q none)).toAdd), Set.range fun u : Σ b, Fin (r (some b)) => (i + 1 : ℕ) * (x _ u.2 - (l (q (some u.1))).toAdd), (exists_mem_to_iff_tq α).2 tr'.1, ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩ _ ⟨u, rfl⟩ o
    exact nd (j, u) ((pow_dvd_pow _ m.le_succ).trans (by rwa [mul_sub]))
  rintro C _ (⟨rfl, rfl⟩ | ⟨o, rfl⟩)
  · exact ⟨_, _, _, by rw [← A0]; exact cu none, by simpa [Function.comp_def] using key none 1 _ fun j => Set.mem_range_self j⟩
  obtain ⟨C', a, w, b, rfl⟩ := t3 C o.1
  have : C' ∈ T ∩ OtherVertexGroups G O.toSubgroup D := ⟨a, t1 a, fun u c t => o.2 _ (mul_mem b c) (by rw [t, Subgroup.map_map]; congr 1; ext; simp [mul_assoc])⟩
  exact ⟨_, _, _, (cl _ _ _ _ (A1 ⟨_, this⟩ ▸ cu (some ⟨_, this⟩))).2.1 w, key _ ⟨w, b⟩ _ fun j => ⟨⟨_, j⟩, rfl⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
