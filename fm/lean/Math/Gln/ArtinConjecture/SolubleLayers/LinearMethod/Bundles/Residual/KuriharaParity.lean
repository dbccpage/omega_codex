import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Signs.AnticyclotomicSystem
namespace ArtinSoluble.L.LagrangianBundles.Tr
open Charts Function
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {B : D.Layer} {Q : Finset D.Probe} {O K A : Type} [CommRing O] [CommRing A]
  [Field K] [IsAlgClosed K] [CharZero K] {F : Forms D O} {j : O →+* K} {lam : ℤ_[p]ˣ} {w : Lifts D K}

namespace Par
open Matrix Module
variable {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] [Fintype G] [DecidableEq G]

theorem sel_eq_zero_of_lagrangian_of_odd {w : (ι → ι ⊕ ι) → K} (h : IsLagrangianPlucker id w) {J I : Finset ι} (o : Odd (J.card + I.card)) (ne : w (sel J) ≠ 0) : w (sel I) = 0 := by
  have one : ∀ i k, cols w (sel J) (sel J i) k = if i = k then w (sel J) else 0 := fun i k => by
    split_ifs with e
    exacts [by simp [cols, e], h.isPlucker.alt _ i k e]
  have fm : ∀ u v : ι ⊕ ι → K, form id u v = ∑ i, (u (sel J i) * v (complementCoordinate J i) + u (complementCoordinate J i) * v (sel J i)) := fun u v =>
    Finset.sum_congr rfl fun i _ => by by_cases m : i ∈ J <;> simp [sel, complementCoordinate, m, add_comm]
  have skew : (chart w J)ᵀ = -chart w J := Matrix.ext fun i k => by
    have := h.iso (sel J) i k
    simp [fm, one, Finset.sum_add_distrib] at this
    simp [chart, mul_left_cancel₀ ne (show _ * cols w (sel J) (complementCoordinate J k) i = _ * -cols w (sel J) (complementCoordinate J i) k by linear_combination this)]
  replace o : Odd (symmDiff J I).card := by
    have a := J.card_sdiff_add_card_inter I
    have b := I.card_sdiff_add_card_inter J
    rw [Finset.inter_comm] at b
    rw [Nat.odd_iff] at o ⊢
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]; omega
  rw [← symmDiff_symmDiff_cancel_left J I, ← h.isPlucker.mul_principalMinor_chart ne.isUnit]
  refine mul_eq_zero_of_right _ (CharZero.eq_neg_self_iff.1 ((det_transpose _).symm.trans ?_))
  rw [transpose_submatrix, skew]
  exact (det_neg ((chart w J).submatrix (Subtype.val : ↥(symmDiff J I) → ι) Subtype.val)).trans (by rw [Fintype.card_coe, o.neg_one_pow, neg_one_mul]; rfl)

variable (K) in
theorem exists_dual {c : ι → ι} (h : Involutive c) : ∃ F : (ι ⊕ ι → K) ≃ₗ[K] Dual K (ι ⊕ ι → K), ∀ u v, F u v = form c u v :=
  ⟨(LinearEquiv.funCongrLeft K K ((Equiv.sumComm ι ι).trans (h.toPerm.sumCongr h.toPerm))).trans (dotProductEquiv K _), fun u v => by
    rw [form, Finset.sum_add_distrib, ← h.bijective.sum_comp]; simp [dotProduct, h _, add_comm]⟩

theorem block {W : Submodule K (ι × G ⊕ ι × G → K)} (rk : finrank K W = Fintype.card (ι × G)) (st : ∀ g, ∀ u ∈ W, LagrangianSigns.tr g u ∈ W)
    (iso : ∀ u ∈ W, ∀ v ∈ W, form (Prod.map id (·⁻¹)) u v = 0) (η : G →* K) :
    ∃ v : ι → _, (∀ i, v i ∈ W) ∧ IsLagrangianPlucker id (pluckerVector₂ (LagrangianSigns.mat η v)) ∧ ∃ a, pluckerVector₂ (LagrangianSigns.mat η v) a ≠ 0 := by
  have adj : ∀ u (v : ι × G ⊕ ι × G → K), form id u (LagrangianSigns.proj η v) = form (Prod.map id (·⁻¹)) (LagrangianSigns.emb η u) v := fun u v => by
    rw [form, form, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_add_distrib, ← Equiv.sum_comp (Equiv.inv G)]; simp [LagrangianSigns.proj_apply, Finset.mul_sum, mul_assoc, mul_left_comm]
  obtain ⟨F, eF⟩ := exists_dual K (ι := ι × G) (c := Prod.map id (·⁻¹)) fun _ => by simp [Prod.map]
  obtain ⟨E, eE⟩ := exists_dual K (ι := ι) (c := id) fun _ => rfl
  have perp : W.map F.toLinearMap = W.dualAnnihilator := Submodule.eq_of_le_of_finrank_eq
    (Submodule.map_le_iff_le_comap.2 fun u a => (W.mem_dualAnnihilator _).2 fun v b => (eF u v).trans (iso u a v b)) (by
      have := Subspace.finrank_add_finrank_dualAnnihilator_eq W
      rw [finrank_pi, Fintype.card_sum] at this; rw [F.finrank_map_eq]; omega)
  let P := W.map (LagrangianSigns.proj η)
  have le := Submodule.finrank_mono (s := P.dualAnnihilator) (t := P.map E.toLinearMap) (E.surjective.forall.2 fun u h => by
    obtain ⟨v, m, e⟩ := perp.ge ((W.mem_dualAnnihilator (F (LagrangianSigns.emb η u))).2 fun v m => by rw [eF, ← adj, ← eE, (P.mem_dualAnnihilator _).1 h _ ⟨v, m, rfl⟩])
    obtain rfl := F.injective e
    refine ⟨u, (P.smul_mem_iff (s := (Fintype.card G : K)) (by simp)).1 ⟨_, m, ?_⟩, rfl⟩
    ext (k | k) <;> simp [LagrangianSigns.proj_apply, ((Group.isUnit _).map η).ne_zero])
  have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq P
  rw [E.finrank_map_eq] at le; rw [finrank_pi, Fintype.card_sum] at dim
  obtain ⟨x, ind⟩ := exists_linearIndependent_of_le_finrank (R := K) (M := P) (n := Fintype.card ι) (by omega)
  choose v m e using fun i => Submodule.mem_map.1 (x (Fintype.equivFin ι i)).2
  replace ind : LinearIndependent K (LagrangianSigns.mat η v)ᵀ.row := by
    rw [show (LagrangianSigns.mat η v)ᵀ.row = _ from funext e]; exact (ind.map' P.subtype P.ker_subtype).comp _ (Equiv.injective _)
  obtain ⟨a, ha⟩ : ∃ a, IsUnit (pluckerVector₂ (LagrangianSigns.mat η v) a) := by
    have := Submodule.exists_fun_fin_finrank_span_eq K (Set.range (LagrangianSigns.mat η v).row)
    rw [← rank_eq_finrank_span_row, ← rank_transpose, ind.rank_matrix] at this
    obtain ⟨r, mem, -, ind⟩ := this
    choose a e using mem
    obtain rfl := funext e
    exact ⟨a ∘ Fintype.equivFin ι, (isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (ind.comp _ (Fintype.equivFin ι).injective))⟩
  have sub : colSpan (LagrangianSigns.mat η v) ≤ P := by
    rw [colSpan, range_mulVecLin]; exact Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ⟨_, m i, rfl⟩)
  refine ⟨v, m, ⟨isPlucker_pluckerVector₂ _, fun _ => rfl, fun b i k => ?_, fun _ => ⟨.refl _, rfl, by simp⟩⟩, a, ha.ne_zero⟩
  have : ∀ i, ∃ u ∈ W, LagrangianSigns.proj η u = fun k => cols (pluckerVector₂ (LagrangianSigns.mat η v)) b k i := fun i => sub ⟨fun k => ((LagrangianSigns.mat η v).submatrix b id).adjugate k i, by rw [cols_pluckerVector₂]; rfl⟩
  choose u mu e using this
  rw [← e, ← e, adj, LagrangianSigns.emb_proj]
  exact iso _ (sum_mem fun g _ => W.smul_mem _ (st g _ (mu i))) _ (mu k)

theorem transfer {G : Type} [CommGroup G] [Fintype G] (inj : Injective j) {a b : G → O} {n : ℕ} (hn : Injective fun g : G => g ^ n)
    (h : ∀ η : G →* K, (∑ g, j (a g) * η g ^ n) * ∑ g, j (b g) * η g ^ n = 0) (f : O →+* A) (η : G →* A) : (∑ g, f (a g) * η g) * ∑ g, f (b g) * η g = 0 := by
  obtain ⟨c, e⟩ : ∃ c : G → O, ∀ {A : Type} [CommRing A] (f : O →+* A) (η : G →* A), (∑ g, f (a g) * η g) * ∑ g, f (b g) * η g = ∑ g, f (c g) * η g :=
    ⟨fun g => ∑ x, a x * b (x⁻¹ * g), fun f η => by
      rw [Finset.sum_mul_sum]; simp only [map_sum, Finset.sum_mul]
      exact .trans (Finset.sum_congr rfl fun x _ => Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun y => by simp; ring) Finset.sum_comm⟩
  have ind := (linearIndependent_monoidHom (G →* K) K).comp (fun g => MonoidHom.eval (g ^ n)) fun x y e => hn <|
    (CommGroup.forall_apply_eq_apply_iff G (M := K)).1 fun χ => Units.ext (DFunLike.congr_fun e ((Units.coeHom K).comp χ))
  have := Fintype.linearIndependent_iff.1 ind (fun g => j (c g)) (funext fun χ => by simpa using (e j (χ ^ n)).symm.trans (h χ))
  simp [e, (map_eq_zero_iff j inj).1 (this _)]

end Par

theorem parity (inj : Injective j) (a : B.IsAnticyclotomic₂) (s : Solves B Q (F.map j) lam w) {t} (ne : F.lay B Q t ≠ 0) (f : O →+* A) (η : B.Gal →* A)
    {J J' : Finset Q} (o : Odd (J.card + J'.card)) : (∑ g, f (F.blk B Q t J g) * η g) * ∑ g, f (F.blk B Q t J' g) * η g = 0 := by
  let _ : CommGroup B.Gal := { mul_comm := a.abelian.mul_comm }
  refine Par.transfer inj (n := expOf lam B) (R.Relabel.bijective_pow ..).1 (fun χ => ?_) f η
  have vec : IsVec (w B Q t) := ⟨s.pluck t, fun e => ne (funext fun J => inj ((s.form t J).symm.trans (by simp [e])))⟩
  obtain ⟨v, m, lag, _, n⟩ := Par.block vec.finrank_space (fun g v hv => by
    have e : ∀ a, w B Q t (two (galMulPlaces g) ∘ a) = ((galPerm B Q g).sign : ℤ) * w B Q t a := fun a => by
      rw [← vec.perm, ← s.inv t g (a ∘ galPerm B Q g)]
      congr 2; ext1 ⟨q, x⟩; simp [galPerm]
    have := (vec.isVec_and_space_monomialTensorAction (π := two (galMulPlaces g)) ((galPerm B Q g).sumCongr (galPerm B Q g)).surjective fun _ => isUnit_one).2.ge ⟨v, hv, rfl⟩
    rw [← SignedPerm.space_unit_mul (isUnit_sign (galPerm B Q g).sign).unit]
    unfold monomialTensorAction mono at this
    simp only [e, Finset.prod_const_one, one_mul] at this
    exact this) (by simpa only [← a.cGal_eq] using s.iso t) χ
  obtain ⟨I, n⟩ := lag.exists_ne_zero_field n
  have key := fun J h => left_ne_zero_of_mul ((s.block a.abelian t χ v m J I).trans_ne (mul_ne_zero n h))
  by_contra h
  exact key J' (right_ne_zero_of_mul h) (Par.sel_eq_zero_of_lagrangian_of_odd lag o (key J (left_ne_zero_of_mul h)))

end ArtinSoluble.L.LagrangianBundles.Tr
