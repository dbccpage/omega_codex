import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.AnticyclotomicUnfolding
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.SelmerVanishing
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.ReducedPolynomials
namespace ArtinSoluble.G.Base
open R Iwasawa

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {ι : Type} {w : ι → Place p} {c : ι → ι} {W : Set (Place p)}

theorem Test.nondeg {z₀ χ} (h : Test C z₀) (t : C.Through D.K χ z₀) : C.Nondeg D.K χ := by
  have hφ := (C.isDeep h.line).isFrob
  refine ⟨C.φ z₀, hφ.mem, h.K1, h.line.deep.2 ⟨hφ.mem_D, hφ.mem⟩, fun e => h.prod (idx C z₀) (θ_injective C (Units.ext ?_))⟩
  have : (rt C z₀ : C.κ) * C.red (χ (C.φ z₀)) = 1 := by simpa [rt] using congrArg (fun u : C.Oˣ => C.red u) t.eq
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card] at e
  rw [map_pow, (isIdx C h.line).val, Units.val_pow_eq_pow_val, ← mul_one (_ ^ p), ← e, ← mul_assoc, ← mul_pow, this]
  simp [xi_eq]

def Pt.Unit (P : Pt C) (x : Bool × Bool) : Prop := IsUnit (P.f (C.X.Θ x.1 x.2 P.S))

set_option maxHeartbeats 600000 in
theorem Pt.step (P : Pt C) (hW : IsCStablePrimeSet D D.K W) (th : ∀ v ∈ W, C.Through D.K P.χ v) (h₀ : P.z₀ ∈ W) (x₀ : Bool × Bool) :
    ∃ P' : Pt C, (∀ v ∈ W, C.Through D.K P'.χ v) ∧ P'.z₀ ∈ W ∧ P'.Unit x₀ ∧ ∀ x, P.Unit x → P'.Unit x := by
  obtain ⟨σ, _, _, z, c, few, hΔ⟩ := P.exists_galVec x₀.2 x₀.1 hW.finite
  have n := few.norm
  have dp := fun i => C.isDeep (n.line i)
  obtain ⟨F, hF, sub⟩ := CharacterDominance.bdd_level (bdd_union hW.finite (bdd_range z))
  obtain ⟨Q, cQ, o, hQ⟩ := CharacterDominance.exists_aux (isFld_K D) (χ := fun _ : _root_.Unit => P.χ) (fun _ => ⟨P.twist.isChar, P.nondeg⟩) (hF ⊤)
  obtain ⟨T, cT, mT⟩ : ∃ T, IsCStablePrimeSet D D.K T ∧ ∀ v, v ∈ T ↔ v ∈ P.S ∪ Q ∨ ∃ i, v ∈ (z i).prime D.K :=
    ⟨_, CharacterDominance.cSet_union (CharacterDominance.cSet_union ⟨P.level.toIsPrimeSet, P.cStable⟩ cQ) (n.lines.cSet (isFld_K D)), fun v => or_congr_right mem_primesOf_range⟩
  have k : P.S ⊆ T := fun v h => (mT v).mpr (.inl (.inl h))
  have zT : ∀ i, z i ∈ T := fun i => (mT _).mpr (.inr ⟨i, Place.mem_prime_self _ _⟩)
  have hT : IsLevel D.K T := ⟨cT.toIsPrimeSet, P.level.pPlaces_subset.trans k⟩
  have old : ∀ v ∈ P.S ∪ Q, v ∉ pPlaces p → v.IsDeep D.K ∧ D.Good v := by
    rintro v (((h | h) | h) | h) hp
    exacts [(hp h).elim, ⟨D.R_deep v h, D.isGoodModulus_basePlaces.good v (.inr h) hp⟩,
      ⟨isDeep_of_ram P.twist hp h, by_contra fun g => h (P.good v hp g)⟩, ⟨(hQ v h).2.1, (hQ v h).2.2.1⟩]
  have := System.zpFinite hT
  obtain ⟨y, hy⟩ : ∃ y : σ → ℤ, ∀ i, c i ≠ i → ((y i - y (c i) : ℤ) : C.κ) ≠ 0 := by
    obtain ⟨m, hm⟩ := exists_injective_nat σ
    refine ⟨fun i => if m i < m (c i) then 1 else 0, fun i h => ?_⟩
    rcases (hm.ne h).lt_or_gt with e | e <;> simp [n.invol i, e, e.not_gt]
  choose a ka av using fun d : Bool => exists_add C n o (fun i => sub (.inr ⟨i, rfl⟩)) cT hW.cStable
    (fun i v h => (mT v).mpr (h.elim (.inr ⟨i, ·⟩) (.inl <| .inr ·)))
    (fun i v h => ⟨sub (.inl h), fun ⟨g, _, e⟩ => few.new i v h (by simp [← e])⟩) (fun _ => cond d 1 0) fun i => cond d 0 (y i)
  obtain ⟨A, hA⟩ : ∃ A : Cl D.K.toSubgroup T →* Bool → Multiplicative ℤ_[p], ∀ g ∈ D.K, ∀ d, A (cl D.K.toSubgroup T g) d = .ofAdd (a d g) := by
    choose A hA using fun d => Aux.exists_cl (S := T) (ka d).hom fun v hv x hx => (ka d).unr v hv x hx x.2
    exact ⟨Pi.monoidHom fun d => (A d).toMonoidHom, fun g hg d => hA d g hg⟩
  obtain ⟨f, u, small, fG, arcs⟩ := exists_twisted C (P.f.comp (System.lower D.K.toSubgroup C.X.Λ k))
    (let ⟨R, s, m⟩ := P.point.small; ⟨R, s, fun _ => m _⟩) A
  choose Φ un Φ0 ΦA Φ1 ΦG using arcs
  simp only [AlgHom.comp_apply] at fG Φ0 ΦA Φ1 ΦG
  have arc : ∀ d, System.IsArc (marks C z) (C.red.comp P.f.toRingHom) k (Φ d) (fun _ => cond d 2 0) fun i => cond d 0 (-(y i - y (c i) : ℤ)) := fun d => by
    refine ⟨Φ0 d, fun l => by simpa using ΦA d l, fun i => ?_, fun i => ?_⟩
    · rw [ΦG d _ _ fun d => (hA _ (dp i).isTau.1.2 d).trans (congrArg _ (av d i).1), System.lower_of]
      cases d <;> simp
    · rw [ΦG d _ _ fun d => (hA _ (dp i).isFrob.mem d).trans (congrArg _ (av d i).2), System.lower_of, ← mul_neg]
      cases d <;> simp
  have ts := fun x : Bool × Bool => Pt.through_sys (b := x.2) n.distinct few.thr x.1
  have lead : ∀ (x : Bool × Bool) d, Expansion.form ((C.X.sys x.1 x.2).kurihara P.S (marks C z) (C.red.comp P.f.toRingHom))
      (fun _ => cond d 2 0) (fun i => cond d 0 (-(y i - y (c i) : ℤ))) ≠ 0 → Φ d (C.X.Θ x.1 x.2 T) ≠ 0 := fun x d h e => by
    obtain ⟨r, r1, r2⟩ := (ts x).isKurihara.lead (ts x) hT zT (arc d)
    obtain rfl := (mul_eq_zero.mp (r1.symm.trans e)).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
    refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ((ts x).simple i).ne_zero)
      (System.isUnit_eul _ _ fun v hv φ hφ => ?_).ne_zero) h (r2.symm.trans (map_zero _))
    have vS : v ∉ P.S := fun h => hv.2 (.inl h)
    have vQ := (((mT v).mp hv.1).resolve_right fun h => hv.2 (.inr (Set.mem_iUnion.mpr h))).resolve_left vS
    have := (isPoint_mul_boolCharacter P.point x.2).isUnit_euler .K vS ((P.moves_mul_boolCharacter_iff _).mpr ((hQ v vQ).2.2.2 ())) hφ x.1
    rw [sys_K] at this
    exact this.map C.red
  have new : Φ true (C.X.Θ x₀.1 x₀.2 T) ≠ 0 := lead x₀ true (by
    obtain ⟨u, hu⟩ := C.I.laws.kurihara_truth (f := C.red.comp P.f.toRingHom) (W := P.U x₀.2) (b := x₀.2) P.modulus (.id C.κ) (.id P.A)
      (fun r => (P.alg_mapCoeff r).symm) rfl (ts x₀) ((P.tw _).lined n.distinct few.thr _)
    rw [Expansion.form_eq_single _ .univ (by simp) (by simp)]
    exact mul_ne_zero ((hu _).trans_ne (mul_ne_zero u.ne_zero hΔ)) (by simp [Expansion.mono_eq_prod, two_ne C]))
  have gz : ∀ i, D.Good (z i) := fun i => by_contra fun ng => new (by
    obtain ⟨q, hq⟩ := (n.line i).kind.resolve_right (ng ·.1)
    have s := C.I.sign x₀.1 x₀.2 T q ⟨hT, P.modulus.R_subset.trans k, cT.cStable, fun v hv hp => ((mT v).mp hv).elim (old v · hp |>.1)
        fun ⟨j, g, hg, e⟩ => e ▸ ((n.line j).smul (D.setting_le_conjugationFixedField hg)).deep⟩
      ((mT _).mpr (.inr ⟨i, prime_eq hq ▸ Place.mem_prime_self _ _⟩)) fun v hv iv => by
        have nv : ¬ D.Good v := fun h => not_inert le_rfl (.inr h) iv
        obtain ⟨j, g, hg, rfl⟩ := ((mT v).mp hv).resolve_left fun h => nv (old v h fun h => not_inert le_rfl (.inl h) iv).2
        rw [← prime_eq hq, few.one i j ng (mt (D.good_smul (D.K_le_F hg)).mpr nv)]
        exact ⟨g, hg, rfl⟩
    have := D.zpFinite_T hT.toIsPrimeSet
    refine (Ideal.span_le (I := RingHom.ker (Φ true))).mpr ?_ ((ker_push (p := p) (D.classGroupToMinusQuotient T)).le s)
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨g, rfl⟩ := toCl_surjective _ _ g
    change Φ true (_ - 1) = 0
    rw [map_sub, ← cl_coe, Φ1, System.lower_of, P.point.eq g g.2, cond_false, ← P.coe_η, P.η_eq_one k (g := g) hg, map_one, map_one, sub_self]
    refine funext fun d => (hA g g.2 d).trans (toTor_eq_one.mp hg (a d ·) ⟨(ka d).cont, fun x y => (ka d).mul x x.2 y y.2,
      fun v hv x hx => (ka d).unr v hv x hx x.2, fun x y e => by rw [e]; exact (ka d).anti trivial x x.2⟩))
  have gT : ∀ v ∈ T, v ∉ pPlaces p → D.Good v := fun v hv hp => ((mT v).mp hv).elim (old v · hp |>.2)
    fun ⟨j, g, hg, e⟩ => e ▸ (D.good_smul (D.K_le_F hg)).mpr (gz j)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : C.UnitValuedFunctions, ∀ g, ψ g = P.χ g * u (A (cl D.K.toSubgroup T g)) := ⟨_, fun _ => rfl⟩
  have pt : C.IsPoint D.K false T ψ f := ⟨hT, P.modulus.R_subset.trans k, nofun, small, fun g hg => by
    rw [fG, System.lower_of, P.point.eq g hg]; simp [hψ]⟩
  have unr : ∀ v ∉ T, C.Unr D.K ψ v := fun v hv g hI hg => by
    simp [hψ, cl_eq_one_of_mem_I hv hI, unr_of_notMem (hv <| k ·) g hI hg]
  have k' : cond' C ψ ⊆ T := fun v h => h.elim (k <| .inl ·) fun h => by_contra fun n => h (unr v n)
  have th' : ∀ v ∈ W, C.Through D.K ψ v := fun v hv => by
    have e : ∀ g ∈ v.D, g ∈ D.K → ψ g = P.χ g := fun g hD hg => by
      rw [hψ, show A _ = 1 from funext fun d => (hA g hg d).trans ((ka d).triv v hv g hD hg), map_one, mul_one]
    have t := th v hv
    exact ⟨t.line, t.unram, fun g hI hg => (e g (v.I_le_D hI) hg).trans (t.unr g hI hg),
      by simpa [e _ (C.isDeep t.line).isFrob.mem_D (φ_mem C t.line)] using t.eq⟩
  have mv : ∀ v ∈ T, C.Moves D.K ψ v := fun v hv => by
    rcases (mT v).mp hv with h | ⟨i, g, hg, rfl⟩
    · obtain ⟨g, hD, hg, h1, ne⟩ : C.Moves D.K P.χ v := h.elim (P.moves v) fun h => (hQ v h).2.2.2 ()
      refine ⟨g, hD, hg, h1, fun j => ?_⟩
      obtain ⟨l, hl⟩ : ∃ l, C.red (algebraMap C.X.Λ C.O l) = C.xi j g :=
        (Ideal.Quotient.mk_surjective (C.X.axis₀ (D.θ₀ (D.ξ j g)))).imp fun _ => congrArg C.bar
      have u := un true (of _ (cl D.K.toSubgroup T g) * algebraMap _ _ l - 1) fun e => ne j (by
        simpa only [map_sub, map_mul, map_one, map_zero, AlgHom.commutes, System.lower_of, P.point.eq g hg, hl, sub_eq_zero, cond_false]
          using (Φ0 _ _).symm.trans (congrArg PowerSeries.constantCoeff e))
      simpa [pt.eq g hg, C.isUnit_iff, hl, sub_eq_zero] using u
    · obtain ⟨hI, hK⟩ := (dp i).isTau.1
      refine .smul ⟨_, (z i).I_le_D hI, hK, D.K1_unram _ ⟨hI, D.K_le_F hK⟩, fun j => ?_⟩ le_rfl (.inl ⟨T, f, pt⟩) hg
      rw [xi_eq, D.ξ_unram j _ (gz i).1 _ hI hK]
      have u := un true (of _ (cl D.K.toSubgroup T (C.τ (z i))) - 1) fun e => by
        obtain ⟨r, r1, r2⟩ := (arc true).lead_tau (i := i) (dp i) (few.thr (b := false) i).notMem
        obtain rfl := (mul_eq_zero.mp (r1.symm.trans e)).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
        exact two_ne C (r2.symm.trans (map_zero _))
      simpa [pt.eq _ hK, C.isUnit_iff, sub_eq_zero] using u
  have tw : C.IsTwist D.K ψ := by
    obtain ⟨S, hS, h⟩ := P.twist.torus
    refine ⟨⟨T, f, pt⟩, ⟨_, hS.union hT.toIsPrimeSet, fun g hg e => ?_⟩, fun v iv => unr v fun h => not_inert le_rfl (or_iff_not_imp_left.mpr (gT v h)) iv⟩
    rw [hψ, h g hg (Char.torsion_map le_rfl Set.subset_union_left hg e),
      (A.isOfFinOrder (Char.torsion_map le_rfl Set.subset_union_right hg e)).eq_one', map_one, mul_one]
  let P' : Pt C := ⟨ψ, tw, fun g hg => by
      rw [hψ, hψ, P.anti g hg, mul_inv, ← map_inv u]
      congr 2; funext d
      rw [Pi.inv_apply, hA g hg, hA _ (D.conj_mem_K D.c_mem_F hg), (ka d).anti trivial g hg]; rfl,
    fun v hp ng => unr v fun h => ng (gT v h hp), P.test.nondeg (th' _ h₀), fun v h => mv v (k' h), P.z₀, P.test, th' _ h₀⟩
  replace k' : P'.S ⊆ T := k'
  have down : ∀ x : Bool × Bool, IsUnit (f (C.X.Θ x.1 x.2 T)) → P'.Unit x := fun x h => by
    have e := RingHom.congr_fun (red_point P'.point pt k' fun _ => rfl) ((C.X.sys x.1 x.2).meas T)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e
    rw [((C.I.laws.Z1 x.1 x.2).mono P'.level Set.subset_union_left).lower_meas hT, map_mul, map_mul] at e
    exact (C.isUnit_iff _).mpr (right_ne_zero_of_mul (e.symm.trans_ne ((C.isUnit_iff _).mp h)))
  refine ⟨P', th', h₀, down _ (un _ _ new), fun x h => down _ (un _ _ (lead x false ?_))⟩
  rw [Expansion.form_eq_single _ ∅ (by simp) (by simp), (ts x).kurihara_empty, Expansion.mono_eq_prod]
  refine mul_ne_zero ((C.isUnit_iff _).mp h) (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
  rw [if_neg (Finset.notMem_empty i)]
  exact neg_ne_zero.mpr (hy i fun e => not_inert le_rfl (.inr (gz i)) ((n.lines.inert_iff i).mpr e))

variable (C) in
theorem exists_regular [Fintype ι] (hw : Lines D D.K w c) : ∃ P : Pt C, P.Regular ∧ ∀ i, C.Through D.K P.χ (w i) := by
  classical
  obtain ⟨z₀, test, new⟩ := exists_test C (bdd_range w)
  obtain ⟨u, c, hu, uw, u₀⟩ : ∃ (u : ι ⊕ Unit ⊕ Unit → Place p) (c : _), Lines D D.K u c ∧ (∀ i, u (.inl i) = w i) ∧ u (.inr (.inl ())) = z₀ :=
    ⟨_, _, hw.sum (norm_pairs (z := fun _ => z₀) (fun _ => test.line) (fun _ => test.good) fun _ _ _ => rfl).lines (new_pairs fun _ => new), fun _ => rfl, rfl⟩
  obtain ⟨χ, tw, val, ram, an, -⟩ := Ctx.exists_twist (C := C) (isFld_K D) hu (fun i => C.root (D.c • u i))
    (fun i => C.root_oneUnit ((hu.line i).smul D.conjugation_mem_conjugationFixedField)) (bdd_range w) (χ := Empty.elim) (·.elim)
  have th : ∀ i, C.Through D.K χ (u i) := fun i => ⟨hu.line i, hu.unram i, (val i).1, by rw [(val i).2]; simp [C.root_c (hu.line i)]⟩
  obtain ⟨ψ, tw', nd, dom, an', gd, m1, m2, -⟩ := Ctx.exists_dominates (isFld_K D) hu (χ := fun _ : Unit => χ) (fun _ => ⟨tw, test.nondeg (u₀ ▸ th _), th⟩)
    D.isGoodModulus_basePlaces.finite (fun v hv => ⟨not_inert le_rfl (or_iff_not_imp_left.mpr (D.isGoodModulus_basePlaces.good v hv)),
      fun i ⟨g, hg, e⟩ => notMem_exceptionalPlaces_of_line ((hu.line i).smul (D.setting_le_conjugationFixedField hg)) (e ▸ hv)⟩) (bdd_range w)
  have key : ∀ s : Finset (Bool × Bool), ∃ P : Pt C, (∀ v ∈ primesOf D.K.toSubgroup (Set.range u), C.Through D.K P.χ v) ∧
      P.z₀ ∈ primesOf D.K.toSubgroup (Set.range u) ∧ ∀ x ∈ s, P.Unit x := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      have t : ∀ v ∈ primesOf D.K.toSubgroup (Set.range u), C.Through D.K ψ v := fun v hv => by
        have := (dom ()).through (η := 1) le_rfl le_rfl hv
        obtain ⟨i, g, hg, rfl⟩ := mem_primesOf_range.mp hv
        rw [mul_one, mul_one] at this
        exact this.mpr ((th i).smul le_rfl (.inl tw.isChar) hg)
      refine ⟨⟨ψ, tw', an' fun _ => an fun i => ?_, gd fun _ v _ n => (ram v).resolve_right (n ·.1), nd,
        fun v h => h.elim (m1 v) (m2 v).resolve_left, z₀, test, t _ (u₀ ▸ self_mem_primesOf _)⟩, t, (u₀ ▸ self_mem_primesOf _ : z₀ ∈ _), by simp⟩
      obtain ⟨g, hg, e⟩ := hu.conj i
      rw [C.root_c (hu.line _), ← e, C.root_smul (hu.line _) g hg]
    | insert x s _ ih =>
      obtain ⟨P, t, h₀, h⟩ := ih
      obtain ⟨P', t', h₀', a, b⟩ := P.step (hu.cSet (isFld_K D)) t h₀ x
      exact ⟨P', t', h₀', Finset.forall_mem_insert _ _ _ |>.mpr ⟨a, fun x hx => b x (h x hx)⟩⟩
  obtain ⟨P, t, -, h⟩ := key .univ
  exact ⟨P, fun b => ⟨.K, (Ctx.IsChar'.nondeg_iff (.inl P.twist.isChar) le_rfl (isFin_boolCharacter b)).mpr P.nondeg, b, _, _, isPoint_mul_boolCharacter P.point b,
    fun e => by rw [C.I.Θ_K]; exact h (e, b) (Finset.mem_univ _)⟩, fun i => t _ (uw i ▸ self_mem_primesOf _)⟩

end ArtinSoluble.G.Base
