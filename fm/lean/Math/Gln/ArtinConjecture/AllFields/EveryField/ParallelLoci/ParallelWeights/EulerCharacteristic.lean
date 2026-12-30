import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate
noncomputable section
namespace ArtinAllFields.EF.ParallelLoci.ParallelWeights
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S : Set (Place p)} {σ : Type} [Fintype σ] {v : σ → Place p} [Fintype (𝔾 p ⧸ K.toSubgroup)]
  (odd : p ≠ 2) (real : ∀ g, g⁻¹ * (complexConjugation p * g) ∈ K.toSubgroup) (hS : IsLevel K S) (hv : IsReps K S v)

section
open ArtinSoluble.PoitouTate₃ Filter
variable {M M' A : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A] {ρ : 𝔾 p → M →+ M} {ρ' : 𝔾 p → M' →+ M'} {B : M →+ M' →+ A}

include odd hS hv in
theorem ev_aLevel : ∀ᶠ i in ApproximationUltrafilter p, ALevel p (fld K.toSubgroup i) fun k => pl (v k) i := by
  refine eventually_approximationUltrafilter_of <| (ev_le K).mono fun N l => ?_
  have h2 : ∀ᶠ m in NatHyperfilter, ∀ a b, (∃ g ∈ fld K.toSubgroup (N, m), g • placeSeq N (v a) m = placeSeq N (v b) m) → a = b :=
    eventually_all.2 fun a => eventually_all.2 fun b => Ultrafilter.eventually_imp.2 fun h =>
      let ⟨g, hg, e⟩ := exists_smul_eq_of_eventually_placeSeq l h; .of_forall fun _ => hv.inj a b g hg e
  have h3 : ∀ᶠ m in NatHyperfilter, ∀ w : QPlace, w.char = p → ∃ a, ∃ g ∈ fld K.toSubgroup (N, m), g • placeSeq N (v a) m = w :=
    los fun u => Ultrafilter.eventually_imp.2 fun h => by
      obtain ⟨a, h⟩ := hv.surj (Place.ofSeq p u) (hS.pPlaces_subset ((Place.char_ofSeq u).trans (Germ.coe_eq.2 h)))
      exact ((orbit_seq l _ _).2 h).mono fun _ h => ⟨a, h⟩
  filter_upwards [h2, h3] with m h2 h3
  exact ⟨isOpen_fld _ _, .inr odd, fun a b g hg e => h2 a b ⟨g, hg, e⟩, h3⟩

def conjugationFixedCard (ρ : 𝔾 p → M →+ M) (g : 𝔾 p) : ℕ := Nat.card {m // ρ (g⁻¹ * (complexConjugation p * g)) m = m}

variable (K) in
theorem ev_index : ∀ᶠ i in ApproximationUltrafilter p, (fld K.toSubgroup i).index = K.toSubgroup.index := ((sub_fld ⊤).relIndex K).mono fun i ix => by
  rwa [OpenSubgroup.toSubgroup_top, fld_top, Subgroup.relIndex_top_right, Subgroup.relIndex_top_right] at ix

include real in
theorem ev_fix (m : IsMod ρ K p) : ∀ᶠ i in ApproximationUltrafilter p,
    Nat.card {f // GreenbergWiles₃.ind (fun x : fld K.toSubgroup i => ρ (sec i x)) Qb.conj f = f} = ∏ q : 𝔾 p ⧸ K.toSubgroup, conjugationFixedCard ρ q.out := by
  have := m.1
  have le (a b : 𝔾 p) (e : (b : 𝔾 p ⧸ K.toSubgroup) = a) : conjugationFixedCard ρ a ≤ conjugationFixedCard ρ b := by
    have k := QuotientGroup.eq.1 e
    refine Nat.card_le_card_of_injective _ (Subtype.map_injective (f := ρ (b⁻¹ * a)) (fun x h => ?_)
      (Function.LeftInverse.injective (g := ρ (b⁻¹ * a)⁻¹) fun x => by rw [← m.act.mul _ (inv_mem k) _ k, inv_mul_cancel, m.act.one]))
    conv_rhs => rw [← h, ← m.act.mul _ k _ (real a)]
    rw [← m.act.mul _ (real b) _ k]; simp only [mul_assoc, mul_inv_cancel_left]
  have ev : ∀ᶠ i : Idx p in ApproximationUltrafilter p, i.1.toSubgroup ≤ K.toSubgroup ∧ IsRightInvariantOneCochain i.1 ρ ∧ quoSeq i.1 i.2 Qb.conj = complexConjugation p := eventually_approximationUltrafilter_of <|
    ((ev_le K).and m.sm.ev).mono fun N h => ((quoSeq_spec N).2 fun _ => Qb.conj).mono fun _ e => ⟨h.1, h.2, e⟩
  filter_upwards [ev, ev_index K] with i ⟨l, f, c⟩ ix
  have mem := @mem_fld _ _ _ l
  generalize fld K.toSubgroup i = U at *
  have := U.fintypeOfIndexNeZero (ix.trans_ne Subgroup.index_ne_zero_of_finite)
  have qc (y : GQ) : quoSeq i.1 i.2 (y⁻¹ * (Qb.conj * y)) = ↑((sec i y)⁻¹ * (complexConjugation p * sec i y)) := by simp [mk_sec, c]
  have fx (x : GQ ⧸ U) : (Qb.conj : GQ)⁻¹ • x = x := QuotientGroup.induction_on x fun y => inv_smul_eq_iff.2 (QuotientGroup.eq.2 ((mem (qc y)).2 (real _)))
  have e (F : GQ ⧸ U → M) (x) : GreenbergWiles₃.ind (fun x : U => ρ (sec i x)) Qb.conj F x = ρ ((sec i (GreenbergWiles₃.sec x))⁻¹ * (complexConjugation p * sec i (GreenbergWiles₃.sec x))) (F x) := by
    simp only [GreenbergWiles₃.ind, GreenbergWiles₃.sectionCocycle₂, AddMonoidHom.mk'_apply, fx, f.eq ((mk_sec i _).trans (qc _))]
  simp only [funext_iff, e]
  refine (Nat.card_congr (Equiv.subtypePiEquivPi (p := fun (x : GQ ⧸ U) m => ρ ((sec i (GreenbergWiles₃.sec x))⁻¹ * (complexConjugation p * sec i (GreenbergWiles₃.sec x))) m = m))).trans
    (Nat.card_pi.trans (Fintype.prod_bijective (fun x => QuotientGroup.mk (sec i (GreenbergWiles₃.sec x))) ?_ _ _ fun x => (le _ _ (Quotient.out_eq _)).antisymm (le _ _ (Quotient.out_eq _).symm)))
  refine (Nat.bijective_iff_injective_and_card _).2 ⟨fun x y e => ?_, ix⟩
  rw [← GreenbergWiles₃.mk_sec x, ← GreenbergWiles₃.mk_sec y, QuotientGroup.eq]
  exact (mem (by simp [mk_sec])).2 (QuotientGroup.eq.1 e)

attribute [local irreducible] ApproximationUltrafilter sec fld pl
include odd real hS hv in
theorem wiles (d : PoitouTate₃.IsDual (epsL p) K ρ ρ' B) (u : Triv ρ (Out K v)) (u' : Triv ρ' (Out K v)) :
    Nat.card (resSet K.toSubgroup (SelmerCocycles₃ ρ K (Out K v) (fun k => (v k).D ⊓ K) ∅)) * ∏ q : 𝔾 p ⧸ K.toSubgroup, conjugationFixedCard ρ q.out = Nat.card M ^ K.toSubgroup.index *
      (Nat.card (resSet K.toSubgroup (SelmerCocycles₃ ρ' K (Out K v) (fun k => (v k).D ⊓ K) .univ)) * ∏ k, Nat.card (H0 ρ' ((v k).D ⊓ K))) := by
  classical
  have t := sub_fld K
  have s := sub_out K v
  have := d.1.1; have := d.2.1
  have pos (H) : 0 < Nat.card (H0 ρ H) := have : Nonempty (H0 ρ H) := ⟨0, fun _ _ => map_zero _⟩; Nat.card_pos
  have : Nonempty (H0 ρ' K.toSubgroup) := ⟨0, fun _ _ => map_zero _⟩
  have cm : ∀ᶠ i in ApproximationUltrafilter p, Qb.conj ∈ fld K.toSubgroup i :=
    eventually_approximationUltrafilter_of <| (ev_le K).mono fun N l => (seq_mem_fld l fun _ => Qb.conj).2 (show complexConjugation p ∈ K.toSubgroup by simpa using real 1)
  obtain ⟨inv, br⟩ := ClassicalResults.brauer p
  refine of_eventually_approximationUltrafilter p ?_
  filter_upwards [ev_aLevel odd hS hv, ev_isDual t d.1.sm.app d.2.sm.app d,
    (tr_all (U := fun _ => ⊤) s (fun _ _ _ => trivial) d.1.sm.app fun f => ∀ m, f m = m).1 u,
    (tr_all (U := fun _ => ⊤) s (fun _ _ _ => trivial) d.2.sm.app fun f => ∀ m, f m = m).1 u',
    ev_card t s (fun _ _ h => h.1) d.1 (fun k => sub_loc K (v k)) ∅ (bdd_global K v),
    ev_card t s (fun _ _ h => h.1) d.2 (fun k => sub_loc K (v k)) .univ (bdd_global K v),
    ev_H0 t d.1.sm.app, ev_H0 t d.2.sm.app, eventually_all.2 fun k => ev_H0 (sub_loc K (v k)) d.1.sm.app,
    eventually_all.2 fun k => ev_H0 (sub_loc K (v k)) d.2.sm.app, eventually_all.2 fun k => ev_pDeg K (v k),
    ev_index K, ev_fix real d.1, cm] with i q d u u' c c' g g' l l' dg ix fx cm
  have W := br.base.greenberg_wiles_formula q d u ∅ (br.count q d u)
  have := d.finiteA; have := d.cyclic; have := Subgroup.quotient_finite_of_isOpen _ q.isOpen
  have ar := (GreenbergWiles₃.archimedeanFactor_dual q.complex d.tors (GreenbergWiles₃.dual_res d u (GreenbergWiles₃.out_eps q)) d.card_eq).1
  have ker {N : Type} [AddCommGroup N] (a : N →+ N) : Nat.card {x // a x = x} * GreenbergWiles₃.part (-a) = Nat.card N := by
    rw [GreenbergWiles₃.part, ← AddSubgroup.index_ker, ← (AddMonoidHom.id N + -a).ker.card_mul_index]
    exact congrArg (· * _) (Nat.card_congr (.subtypeEquivRight fun x => eq_comm.trans add_neg_eq_zero.symm))
  rw [Subgroup.index, ← Nat.card_fun, ← ker (GreenbergWiles₃.ind (fun x : fld K.toSubgroup i => ρ (sec i x)) Qb.conj), fx] at ar
  conv at ar => lhs; rhs; rw [GreenbergWiles₃.ar, if_neg (not_forall.2 ⟨1, by simpa using cm⟩)]
  replace ar := Nat.eq_of_mul_eq_mul_right GreenbergWiles₃.part_pos ar
  have a := numClasses_selmer_mul_card d.1 u (fun k => (pl (v k) i).D ⊓ fld K i) ∅
  have b := numClasses_selmer_mul_card d.2 u' (fun k => (pl (v k) i).D ⊓ fld K i) .univ
  rw [c, g] at a
  rw [c', g', d.card_eq] at b
  simp only [fun k => ClassicalResults.localEuler (isOpen_fld K.toSubgroup i) (pl (v k) i) (d.mono inf_le_right), g, g', l, l', dg, ar, Finset.compl_empty,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Selmer.sum_pDeg_level hS hv] at W
  have arith {x x' m y y' g g' r r' e f : ℕ} (a : x * m = y * g) (b : x' * m = y' * g') (W : x * g' * f * r = x' * g * (r * r' * e))
      (h : 0 < g * g' * r) : y * f = e * (y' * r') := Nat.eq_of_mul_eq_mul_right h (by linear_combination m * W + g' * f * r * a.symm + g * r * r' * e * b)
  exact arith a b W (mul_pos (mul_pos (pos _) Nat.card_pos) (Finset.prod_pos fun _ _ => pos _))

end

open ArtinSoluble.Model ArtinSoluble.Net Module

def eqns {G Q : Type} [Group G] (J : Set G) (c : Q → G) : Eqns G (G ⊕ Q) :=
  ⟨List.map (fun q => (q.1, q.2.1, .inl q.2.2)) '' (Eqns.cocycle J).eqs ∪ .range fun q => [(1, c q, .inr q), (-1, 1, .inr q)], {.inl}⟩

theorem sol_eqns {G Q A R X : Type} [Group G] [TopologicalSpace G] [CommRing A] [CommRing R] [AddCommGroup X] [Module A X] [Module R X]
    {π : Representation R G X} {J : Set G} {c : Q → G} {b} : (eqns J c).Sol A (fun g => π g) b ↔
      (Eqns.cocycle J).Sol A (fun g => π g) (b ∘ .inl) ∧ ∀ q, π (c q) (b (.inr q)) = b (.inr q) := by
  simp [Eqns.Sol, eqns, or_imp, forall_and, show (Eqns.cocycle J).paths = {id} from rfl, Function.comp_def, add_neg_eq_zero, and_right_comm]

abbrev cc (q : 𝔾 p ⧸ K.toSubgroup) : K.toSubgroup := ⟨_, real q.out⟩

include odd hS hv
theorem counts {H : Subgroup K.toSubgroup} (hI : inertiaOff K.toSubgroup S ⊆ H) : Counts H (epsOn K.toSubgroup)
    (eqns (inertiaOff K.toSubgroup S) (cc real)) (Eqns.symbol (inertiaOff K.toSubgroup S) S) 0 (K.toSubgroup.index + 1) := by
  classical
  have h1 : S.Nonempty := Selmer.pPlaces_nonempty.mono hS.pPlaces_subset
  have E {X : Type} [AddCommGroup X] (π : Representation ℤ K.toSubgroup X) : {b // (eqns (inertiaOff K.toSubgroup S) (cc real)).Sol ℤ (fun g => π g) b} ≃
      {b // (Eqns.cocycle (inertiaOff K.toSubgroup S)).Sol ℤ (fun g => π g) b} × ∀ q, {m // π (cc real q) m = m} :=
    ⟨fun b => (⟨_, (sol_eqns.1 b.2).1⟩, fun q => ⟨_, (sol_eqns.1 b.2).2 q⟩), fun x => ⟨Sum.elim x.1.1 fun q => (x.2 q).1, sol_eqns.2 ⟨x.1.2, fun q => (x.2 q).2⟩⟩,
      fun b => Subtype.ext (Sum.elim_comp_inl_inr b.1), fun _ => rfl⟩
  refine ⟨fun s X _ π m => ?_, finSol_symbol hS.1 hI hS.stable le_rfl h1, fun s X X' _ _ π π' B h => ?_⟩
  · have := m.finite
    exact (E π).finite_iff.2 (@Finite.instProd _ _ (finSol_cocycle hS.1 s X π m) _)
  obtain ⟨e⟩ := symbols_equiv h.right hI hS.stable le_rfl h1 hv (F := .univ) (by simp [hv.mem])
  have c := wiles odd real hS hv h.isDual.pt (PoitouTate₃.triv_amb_of_trivialOn_inertia hS.stable hv fun w hw g hg => h.left.trivial g (s.le (hI ⟨w, hw, hg⟩)))
    (PoitouTate₃.triv_amb_of_trivialOn_inertia hS.stable hv fun w hw g hg => h.right.trivial g (s.le (hI ⟨w, hw, hg⟩)))
  have e' : {x // x ∈ Dual.Z1S π S} ≃ Dual.Pairs π S v ∅ := ⟨fun x => ⟨(x, 0), x.2, by simp⟩, fun x => ⟨x.1.1, x.2.1⟩,
    fun _ => rfl, fun _ => Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))⟩
  have z := PoitouTate₃.card_pairs_eq (ρ := π) hS.stable hv ∅
  rw [Finset.prod_empty, mul_one] at z
  rw [← PoitouTate₃.card_pairs_eq hS.stable hv, ← z, ← Nat.card_congr e, ← Nat.card_congr e', Nat.card_prod, ← h.card_eq] at c
  have f (q) : Nat.card {m // π (cc real q) m = m} = conjugationFixedCard (PoitouTate₃.amb π) q.out := by rw [conjugationFixedCard, PoitouTate₃.amb, dif_pos (real _)]; rfl
  rw [Nat.card_congr (E π), Nat.card_prod, Nat.card_pi]
  simp only [Eqns.sol_cocycle, ← mem_Z1S_iff_isContCocycle_of_compact, f, c]
  ring

theorem finrank_real {A κ ι : Type} [CommRing A] [CA.IsCNL A] [Field κ] [Algebra A κ] [Fintype ι] [DecidableEq ι] {ρ : MatRep K.toSubgroup ι κ}
    (hρ : ρ.IsRep A S) : FiniteDimensional κ (ρ.cocycles A S) ∧ finrank κ (ρ.cocycles A S) + ∑ q, finrank κ (LinearMap.ker (ρ.lin (cc real q) - 1)) =
      finrank κ ((ρ.tate A).selmerCocyclesTrivialOn A S S) + ∑ i, finrank κ (localInv (ρ.tate A).lin (v i)) + K.toSubgroup.index * Fintype.card ι := by
  let F : Families A κ (K.toSubgroup ⊕ 𝔾 p ⧸ K.toSubgroup) ι := fun M _ _ _ _ => (ρ.Z1 A S M).comap (LinearMap.funLeft κ _ Sum.inl) ⊓
    (Submodule.pi .univ fun q => LinearMap.ker (ρ.tensor M (cc real q) - 1)).comap (LinearMap.funLeft κ _ Sum.inr)
  obtain ⟨m, n, D, u, u', P, P', e⟩ := (counts odd real hS hv (inertiaOff_le (H := MonoidHom.ker ρ) hS.2 hρ.unr)).presents continuous_epsOn
    ⟨{.inl}, le_rfl, Set.finite_singleton _, _, Set.finite_range .inr, fun _ _ _ _ _ _ _ _ a b => funext (Sum.forall.2 ⟨a _ rfl, fun q => b _ ⟨q, rfl⟩⟩)⟩
    (bounded_of_primeSet _ hS.1) hρ.p_mem hρ.cont (hρ.tate hS.2).cont (tate_eq hρ.p_mem ρ) F ((ρ.tate A).H1 A S S)
    (fun _ _ _ _ _ _ => sol_eqns.trans (Eqns.sol_cocycle.and ⟨fun h q _ => sub_eq_zero.2 (h q), fun h q => sub_eq_zero.1 (h q trivial)⟩)) fun _ _ _ _ _ _ => Eqns.sol_symbol
  have E : F κ ≃ₗ[κ] ρ.cocycles A S × ∀ q, LinearMap.ker (ρ.lin (cc real q) - 1) :=
    { toFun b := (⟨b.1 ∘ .inl, b.2.1⟩, fun q => ⟨b.1 (.inr q), b.2.2 q trivial⟩)
      invFun x := ⟨Sum.elim x.1.1 fun q => (x.2 q).1, x.1.2, fun q _ => (x.2 q).2⟩
      left_inv b := Subtype.ext (Sum.elim_comp_inl_inr b.1)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have := ((P.equiv κ).trans E).finiteDimensional
  have fd : FiniteDimensional κ (ρ.cocycles A S) := Module.Finite.of_surjective (hM := this) (.fst κ _ _) LinearMap.fst_surjective
  have h1 := Selmer.finrank_of_presents P
  have h2 := Selmer.finrank_of_presents P'
  rw [E.finrank_eq, finrank_prod, finrank_pi_fintype] at h1
  rw [Matrix.rank_transpose] at h2
  rw [Selmer.finrank_H1 hS.stable (Selmer.pPlaces_nonempty.mono hS.2) (hρ.tate hS.2) hv (P'.equiv κ).finiteDimensional]
  exact ⟨fd, by linarith⟩

end ArtinAllFields.EF.ParallelLoci.ParallelWeights
