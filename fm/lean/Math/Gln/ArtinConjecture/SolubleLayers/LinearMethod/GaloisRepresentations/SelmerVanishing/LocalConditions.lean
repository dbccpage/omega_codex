import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisNumbers
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.SelmerConditions.Point
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.SelmerVanishing
noncomputable section
namespace ArtinSoluble.L.Rep.SelmerVanishing
open Matrix Lines Tate Module
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A k ν σ κ : Type} [CommRing A] [CA.IsCNL A] [Field k] [Algebra A k]
  [Fintype ν] [DecidableEq ν] [Fintype σ] {S : Set (Place p)} {W : MatRep K.toSubgroup ν k} {E : ImagQuad p}
  {𝒞 : Set (Marked p)} {l : ν → k}

omit [Fact p.Prime] in
theorem exists_reps (hS : IsPrimeSet K S) {v : κ → Place p} (hv : ∀ i, v i ∈ S) (h : ∀ i j, v j ∈ (v i).prime K → v j = v i) :
    ∃ (n : ℕ) (u : Fin n → Place p) (j : κ → Fin n), IsReps K S u ∧ v = fun i => u (j i) := by
  obtain ⟨n, u, hu⟩ := hS.exists_reps
  have this (j) : ∃ g ∈ K.toSubgroup, ∀ i, v i ∈ (u j).prime K → v i = g • u j := by
    by_cases e : ∃ i, v i ∈ (u j).prime K
    · obtain ⟨i, hi⟩ := e
      obtain ⟨g, hg, e⟩ := id hi
      exact ⟨g, hg, fun i' m => (h i i' (by rwa [Place.prime_eq_of_mem hi])).trans e.symm⟩
    · exact ⟨1, one_mem _, fun i m => (e ⟨i, m⟩).elim⟩
  choose g hg e using this
  choose j hj using fun i => hu.surj _ (hv i)
  refine ⟨n, fun j => g j • u j, j, ⟨fun j => hS.stable _ (hg j) _ (hu.mem j), fun w hw => ?_, fun i j x hx a => ?_⟩,
    funext fun i => e _ i (hj i)⟩
  · obtain ⟨j, x, hx, rfl⟩ := hu.surj w hw
    exact ⟨j, x * (g j)⁻¹, mul_mem hx (inv_mem (hg j)), by simp [mul_smul]⟩
  · exact hu.inj i j ((g j)⁻¹ * (x * g i)) (mul_mem (inv_mem (hg j)) (mul_mem hx (hg i))) (by simp [mul_smul, a])

variable (A W S 𝒞 l) in
def Killable (P : (K.toSubgroup → ν → k) → Prop) : Prop :=
  ∃ (n : ℕ) (Q : Fin n → Marked p), (∀ i, Q i ∈ 𝒞) ∧ IsNew K S Q ∧ (∀ i, IsLineMat 1 (W (inK K (Q i).φ)) l 0 0) ∧
    ∀ h ∈ W.cocycles A (S ∪ primes K Q), P h → (∀ i, l ⬝ᵥ h (inK K (Q i).φ) = 0) → h ∈ LinearMap.range (cobd W.lin)

variable (h𝒞 : W.SeesPairs A S 𝒞 l) (hp : p ≠ 2) (hE : K ≤ E.E) (hS : IsLevel K S) (hW : W.IsRep A S)
  (inv : W.lin.invariants = ⊥)
include h𝒞 hp hE hS hW inv

omit h𝒞 hp in
theorem classes_le {U U' : Submodule k _} (a : U ≤ W.cocycles A S) (b : U' ≤ (W.tate A).cocycles A S)
    (c : LinearMap.range (cobd W.lin) ≤ U) (d : finrank k U ≤ finrank k U') :
    finrank k (classes W.lin U) ≤ finrank k (classes (W.tate A).lin U') := by
  have := Bundle.finiteDim hE hS hW a
  have := Bundle.finiteDim hE hS (hW.tate hS.pPlaces_subset) b
  have d1 := Bundle.finrank_classes W U
  have d2 := Bundle.finrank_classes (W.tate A) U'
  have d3 := Submodule.finrank_mono (inf_le_right : U' ⊓ LinearMap.range (cobd (W.tate A).lin) ≤ _)
  have d4 := D.Cond.finrank_cobd (W.tate A)
  rw [inf_eq_right.2 c, D.Cond.finrank_cobd' inv] at d1
  omega

theorem of_cond {v : σ → Place p} (hv : IsReps K S v) (L : Submodule k (∀ i, W.localOneCocycles A (v i)))
    (hL : ∀ x : ∀ i, W.localOneCocycles A (v i), (∀ i, (x i).1 ∈ W.localOneCoboundaries (v i)) → x ∈ L)
    (hd : finrank k L ≤ Fintype.card σ * Fintype.card ν + half K ν) {P : _ → Prop}
    (hP : ∀ h : W.cocycles A .univ, P h.1 → locAll .univ A v W h ∈ L) : Killable A S W 𝒞 l P := by
  have hK := E.complex.mono hE
  have count := Nat.le_of_add_le_add_right ((finrank_condition hK hS hv hW L hL).trans_le
    (Nat.add_le_add_left (hd.trans_eq (by rw [half]; ring)) _))
  rw [← Submodule.finrank_map_subtype_eq, ← Submodule.finrank_map_subtype_eq ((W.tate A).cocycles A S)] at count
  obtain ⟨n, Q, e, hQ, hI, hl, he, h1, h2⟩ := Bundle.exists_lines h𝒞 hp (.xi hE hS) hW
    (Submodule.map_subtype_le _ (L.comap (locAll S A v W)))
    (Submodule.map_subtype_le _ ((L.map (pairAll hW v)).dualCoannihilator.comap (locAll S A v (W.tate A)))) (by
      refine classes_le hE hS hW inv (Submodule.map_subtype_le _ _) (Submodule.map_subtype_le _ _) ?_ count
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨_, hW.cobd x⟩, hL _ fun i => ⟨x, rfl⟩, rfl⟩)
  refine ⟨n, Q, hQ, hl.new, hl.line, fun h hh a hf => ?_⟩
  have m := hP ⟨h, MatRep.cocycles_mono (Set.subset_univ _) hh⟩ a
  refine h1 h ⟨⟨h, Bundle.mem_cocycles_of_s hl hh fun i => ?_⟩, m, rfl⟩ hf
  obtain ⟨_, ⟨⟨b, hb⟩, o, rfl⟩, fb⟩ := h2 (Pi.single i 1)
  replace fb : ∀ j, e j ⬝ᵥ b (inK K (Q j).φ) = _ := fb
  obtain ⟨ψ⟩ := padicHom_nonempty hW.p_mem
  have hb' : b ∈ (W.tate A).cocycles A (S ∪ primes K Q) := MatRep.cocycles_mono Set.subset_union_left hb
  have r := Bundle.isReps_iUnion hl.new.inj
  have s := sum_pair hK (Bundle.level hS Q) (v := Sum.elim v fun i => (Q i).w)
    ⟨Sum.rec (fun i => .inl (hv.mem i)) fun j => .inr (r.mem j), fun w hw => Sum.exists.2 (hw.imp (hv.surj w) (r.surj w)),
      Bundle.inj_sum hl.new hS.stable hv.mem hv.inj⟩ (hW.mono Set.subset_union_left) hh hb'
  have s1 : ∑ j, pair A (loc (v j) h) (loc (v j) b) = 0 := by
    have := (Submodule.mem_dualCoannihilator _).1 (Submodule.mem_comap.1 o) _ (Submodule.mem_map_of_mem m)
    rw [pairAll_apply] at this
    simp only [IsTate.form_apply] at this
    exact this
  have s2 (j) := Point.pair_line' hW hS.pPlaces_subset (hl.new.deep j) (hI j) (hl.new.not_mem j) (hl.line j) (he j).2 ψ hh hb'
  obtain ⟨F, hF⟩ : ∃ F : Place p → k, ∀ w, pair A (loc w h) (loc w b) = F w := ⟨_, fun _ => rfl⟩
  simp only [hF, D.Cond.atLine, hf, fb, (he _).1, zero_mul, sub_zero, mul_one, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr] at s s1 s2
  rw [s1, zero_add, Fintype.sum_eq_single i fun j hj =>
    (((Bundle.isUnit_tame (hl.new.deep j) (hI j)).map ψ).map (algebraMap A k)).mul_right_eq_zero.1 (by simp [s2, hj])] at s
  simpa [s] using (s2 i).symm

theorem of_indep (reg : ∀ v ∈ S, localInv (W.tate A).lin v = ⊥) {c : Fin (half K ν) → Chain K k ν} (hc : Indep A W c) :
    Killable A S W 𝒞 l fun h => ∀ i, Point.ev (c i) h = 0 := by
  obtain ⟨v, c1, c2, c3⟩ := hc
  obtain ⟨n, v, j, hv, rfl⟩ := exists_reps hS.toIsPrimeSet (fun i => hS.pPlaces_subset (c1 i).1) c2
  let Φ : (∀ i, W.localOneCocycles A (v i)) →ₗ[k] Fin (half K ν) → k := .pi fun i => Point.ev (c i) ∘ₗ
    ⟨⟨fun x g => (x (j i)).1 (inK _ g), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hΦ (x i) : Φ x i = (c i).sum fun g a => a ⬝ᵥ (x (j i)).1 (inK _ g) := Point.ev_apply _ _
  have glob (x : ∀ i, W.localOneCocycles A (v i)) (i h) (e : (x (j i)).1 = loc _ h) : Φ x i = Point.ev (c i) h := by
    rw [hΦ, Point.ev_apply, e]
    refine Finsupp.sum_congr fun g hg => ?_
    rw [inK_of_mem (K := (v (j i)).D ⊓ K.toSubgroup) ⟨(c1 i).2.mem g hg, g.2⟩]; rfl
  have fd (i) : FiniteDimensional k (W.localOneCocycles A (v i)) := (hW.isTate (v i)).finrank_contCocycles.1
  refine of_cond h𝒞 hp hE hS hW inv hv (LinearMap.ker Φ) (fun x hx => funext fun i => ?_) ?_
    fun h a => funext fun i => (glob _ i h rfl).trans (a i)
  · obtain ⟨y, hy⟩ := hx (j i)
    exact (glob x i (cobd W.lin y) hy.symm).trans (Point.mem_closed.1 (Point.mem_closed'.2 (c1 i).2.zero) y)
  have onto : LinearMap.range Φ = ⊤ := (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun k _)).2 fun i => by
    obtain ⟨h, hh, e⟩ := c3 i
    refine ⟨Pi.single (j i) ⟨h, hh⟩, funext fun i' => ?_⟩
    rw [hΦ, Pi.basisFun_apply]
    by_cases a : j i' = j i
    · rw [a, Pi.single_eq_same, Pi.single_apply]; exact e i' (congrArg v a)
    · rw [Pi.single_eq_of_ne a, Pi.single_eq_of_ne (ne_of_apply_ne j a)]; simp
  have d := Φ.finrank_range_add_finrank_ker
  have d1 (i) : finrank k (W.localOneCocycles A (v i)) = (1 + Dual.pDeg K (v i)) * Fintype.card ν := by
    rw [(hW.isTate (v i)).finrank_contCocycles.2, invariants_loc, reg _ (hv.mem i), finrank_bot, zero_add]
  rw [onto, finrank_top, finrank_fin_fun, finrank_pi_fintype] at d
  have even : K.toSubgroup.index / 2 * 2 = K.toSubgroup.index :=
    Nat.div_mul_cancel (E.index_eq ▸ Subgroup.index_dvd_of_le (H := K.toSubgroup) (K := E.E) hE)
  simp only [d1, ← Finset.sum_mul, Finset.sum_add_distrib, Selmer.sum_pDeg_level hS hv] at d
  rw [← even, ← Fintype.card_eq_sum_ones] at d
  have : half K ν = Fintype.card ν * (K.toSubgroup.index / 2) := rfl
  linarith

theorem of_map {w} (hw : w ∈ S) (C : Submodule k _) (hC : C ≤ W.cocycles A .univ) {V : Type} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (Φ : C →ₗ[k] V) (hΦ : ∀ h, Φ h = 0 → h.1 ∈ trivialOn W.lin S)
    (hd : finrank k V ≤ half K ν + finrank k (localInv W.lin w)) : Killable A S W 𝒞 l (· ∈ C) := by
  obtain ⟨n, v, j, hv, e⟩ := exists_reps hS.toIsPrimeSet (v := fun _ : Unit => w) (fun _ => hw) fun _ _ _ => rfl
  obtain rfl : w = v (j ()) := congrFun e ()
  obtain ⟨s, hs⟩ := Φ.rangeRestrict.exists_rightInverse_of_surjective Φ.range_rangeRestrict
  have fd (i) : FiniteDimensional k (W.localOneCocycles A (v i)) := (hW.isTate (v i)).finrank_contCocycles.1
  let f := locAll .univ A v W ∘ₗ Submodule.inclusion hC
  refine of_cond h𝒞 hp hE hS hW inv hv (LinearMap.range (f ∘ₗ s) ⊔ LinearMap.ker (pairAll hW v))
    (fun x hx => Submodule.mem_sup_right ((mem_ker_pairAll hW).2 hx)) ?_ fun h m => ?_
  · refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
    have d1 := (f ∘ₗ s).finrank_range_le.trans (Submodule.finrank_le _)
    let g : LinearMap.ker (pairAll hW v) →ₗ[k] ∀ i, W.localOneCoboundaries (v i) :=
      ⟨⟨fun x i => ⟨_, (mem_ker_pairAll hW).1 x.2 i⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have d2 := g.finrank_le_finrank_of_injective fun x y h =>
      Subtype.ext (funext fun i => Subtype.ext (congrArg Subtype.val (congrFun h i) :))
    have d3 : ∑ i, (finrank k (W.localOneCoboundaries (v i)) + finrank k (localInv W.lin (v i))) = ∑ _ : Fin n, Fintype.card ν :=
      Finset.sum_congr rfl fun i _ => by rw [← invariants_loc]; exact D.Cond.finrank_cobd _
    have d4 := Finset.single_le_sum (f := fun i => finrank k (localInv W.lin (v i))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (j ()))
    rw [finrank_pi_fintype] at d2
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at d3
    linarith
  · let x : C := ⟨h, m⟩
    refine Submodule.mem_sup.2 ⟨f (s (Φ.rangeRestrict x)), ⟨_, rfl⟩, f (x - s (Φ.rangeRestrict x)), (mem_ker_pairAll hW).2
      ((mem_trivialOn_iff (hC (x - s (Φ.rangeRestrict x)).2) hv).1 (hΦ _ ?_)), by rw [← map_add, add_sub_cancel]; rfl⟩
    rw [map_sub, sub_eq_zero]
    exact (congrArg Subtype.val (LinearMap.congr_fun hs (Φ.rangeRestrict x))).symm

end ArtinSoluble.L.Rep.SelmerVanishing
