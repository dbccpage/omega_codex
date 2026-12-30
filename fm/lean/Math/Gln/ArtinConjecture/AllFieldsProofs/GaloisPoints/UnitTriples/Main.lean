import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.UnitTriples.WildLocalTerm
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YUnit
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module ArtinAllFields ArtinAllFields.Gal Topology Filter
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z : Point (Y n b S)}

theorem mem_of_forall_open {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {J : Subgroup G} (hJ : IsClosed (J : Set G))
    {x : G} (h : ∀ U : OpenSubgroup G, (J : Set G) ⊆ U → x ∈ U) : x ∈ J := by
  haveI : IsClosed (J : Set G) := hJ
  rw [← QuotientGroup.eq_one_iff]
  refine IsFiniteZpModule.eq_one (p := p) fun U => ?_
  exact h ⟨U.toSubgroup.comap (QuotientGroup.mk' J), U.isOpen.preimage continuous_quot_mk⟩
    fun y hy => show ((y : G ⧸ J)) ∈ U by rw [(QuotientGroup.eq_one_iff y).2 hy]; exact one_mem U

theorem map_toCl (l : S ≤ T) (g : F.G) : Cl.map le_rfl l (T.toCl g) = S.toCl g := by
  show S.toCl _ = S.toCl g
  congr 1
  exact Subtype.ext (by simp)

theorem exists_hom_ne {k V : Type} [Field k] [CharP k p] [AddCommGroup V] (hV : ∀ x : V, p • x = 0) (W : AddSubgroup V) {x : V} (hx : x ∉ W) :
    ∃ f : V →+ k, f x ≠ 0 ∧ ∀ w ∈ W, f w = 0 := by
  have : Module (ZMod p) V := AddCommGroup.zmodModule hV
  obtain ⟨f, hf, hW⟩ : ∃ f : V →ₗ[ZMod p] ZMod p, f x ≠ 0 ∧ (AddSubgroup.toZModSubmodule p W).map f = ⊥ :=
    Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨(ZMod.castHom dvd_rfl k).toAddMonoidHom.comp f.toAddMonoidHom, fun e => hf ?_, fun w hw => ?_⟩
  · exact (ZMod.castHom dvd_rfl k).injective (e.trans (map_zero _).symm)
  · have : f w = 0 := (Submodule.eq_bot_iff _).1 hW _ (Submodule.mem_map_of_mem hw)
    show ZMod.castHom dvd_rfl k (f w) = 0
    rw [this, map_zero]

theorem exists_hom_extend {k V P : Type} [Field k] [CharP k p] [AddCommGroup V] [AddCommGroup P] (hV : ∀ x : V, p • x = 0)
    (ψ : P →+ V) (L : P →+ k) (h : ∀ a, ψ a = 0 → L a = 0) : ∃ f : V →+ k, ∀ a, f (ψ a) = L a := by
  have : Module (ZMod p) V := AddCommGroup.zmodModule hV
  have : Algebra (ZMod p) k := ZMod.algebra k p
  have le : ψ.rangeRestrict.ker ≤ L.ker := by rw [AddMonoidHom.ker_rangeRestrict]; exact h
  let W : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p ψ.range
  let L' : ψ.range →+ k := ψ.rangeRestrict.liftOfSurjective ψ.rangeRestrict_surjective ⟨L, le⟩
  obtain ⟨f, hf⟩ := LinearMap.exists_extend (AddMonoidHom.toZModLinearMap p
    (AddMonoidHom.mk' (fun w : W => L' ⟨w.1, w.2⟩) fun w w' => map_add L' ⟨w.1, w.2⟩ ⟨w'.1, w'.2⟩))
  refine ⟨f.toAddMonoidHom, fun a => (LinearMap.congr_fun hf ⟨_, ⟨a, rfl⟩⟩).trans ?_⟩
  exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ (Function.rightInverse_surjInv ψ.rangeRestrict_surjective) ⟨L, le⟩ a

theorem nsmul_classGroupModPowers_eq_zero (S : F.Lev) (x : Additive (ClassGroupModPowers S)) : p • x = 0 := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul x)
  apply Additive.toMul.injective
  rw [toMul_nsmul, ← ha, ← map_pow]
  exact (QuotientGroup.eq_one_iff _).2 ⟨a, rfl⟩

variable (h0 : I0 n b S ≤ z.ker) (j : Fin n)

def lift (η : Additive (ClassGroupModPowers S) →+ z.k) (g : F.G) : z.k := η (Additive.ofMul (classModPthPowers S g))

include h0
open Classical in
theorem eventually_sees (hs : z.pt.Spans) : ∀ᶠ T in big F, ∀ (c : z.k) (η : Additive (ClassGroupModPowers S) →+ z.k),
    (∀ w ∈ T.primes, Fresh w S → F.ε (frob w) = 1 → cR z.pt j (frob w) ≠ 1 → c * theta z.pt j (frob w) = lift η (frob w)) →
    c = 0 ∧ ∀ g, F.ε g = 1 → lift η g = 0 := by
  haveI : Finite (Additive (ClassGroupModPowers S)) := inferInstanceAs (Finite (ClassGroupModPowers S))
  let inc : (Additive (ClassGroupModPowers S) →+ z.k) →ₗ[z.k] (Additive (ClassGroupModPowers S) → z.k) :=
    { toFun := fun η => η, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  haveI : FiniteDimensional z.k (Additive (ClassGroupModPowers S) →+ z.k) := FiniteDimensional.of_injective inc DFunLike.coe_injective
  let res : (Additive (ClassGroupModPowers S) →+ z.k) →ₗ[z.k] ({g : F.G // F.ε g = 1} → z.k) :=
    { toFun := fun η g => lift η g.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let K : F.G → Submodule z.k (z.k × LinearMap.range res) := fun g =>
    { carrier := {y | ∀ hg : F.ε g = 1, cR z.pt j g ≠ 1 → y.1 * theta z.pt j g = y.2.1 ⟨g, hg⟩}
      add_mem' := fun {a c} ha hc hg hR => by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, add_mul, ha hg hR, hc hg hR]
      zero_mem' := fun hg _ => by simp
      smul_mem' := fun r a ha hg hR => by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ha hg hR] }
  have conjR (g h : F.G) : cR z.pt j (h * g * h⁻¹) = cR z.pt j g := by
    have := cR_ne_zero (j := j) h0 h
    simp only [cR_map_mul h0, cR_map_inv h0]; field_simp
  have inert (g h : F.G) (hh : h ∈ inertiaOff F.G S.set) : cR z.pt j (g * h) = cR z.pt j g ∧
      theta z.pt j (g * h) = theta z.pt j g ∧ classModPthPowers S (g * h) = classModPthPowers S g := by
    have e := (Point.isPt z).unr h hh
    have e1 : cR z.pt j h = 1 := by simp [cR, GPt.χ, e]
    refine ⟨by rw [cR_map_mul h0, e1, mul_one], ?_, ?_⟩
    · have a1 : cB z.pt j h = 0 := by simp [cB, e, j.castSucc_lt_succ.ne]
      have a2 : cC z.pt j h = 0 := by simp [cC, e, j.castSucc_lt_succ.ne']
      have a3 : cE z.pt j h = 0 := by simp [cE, e]
      simp [theta, cE_mul_eq_add h0, cC_mul h0, offDiagonalCocycle_mul h0, cR_map_mul h0, e1, a1, a2, a3]
    · obtain ⟨w, hw, hI⟩ := hh
      have : S.toCl h = 1 := toCl_inertia hw hI
      rw [map_mul, show classModPthPowers S h = 1 from (congrArg (QuotientGroup.mk' _) this).trans (map_one _), mul_one]
  have qconj (g h : F.G) : classModPthPowers S (h * g * h⁻¹) = classModPthPowers S g := by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  have test : ∀ y : z.k × LinearMap.range res, y ≠ 0 → ∃ U, ArtinAllFields.Gal.IsTest S U ∧ ∀ g ∈ U, F.ε g = 1 → y ∉ K g := by
    intro y hy
    obtain ⟨η, hη⟩ := LinearMap.mem_range.1 y.2.2
    have hadd (g h : F.G) : lift η (g * h) = lift η g + lift η h := by simp [lift, map_mul]
    by_cases hc : y.1 = 0
    · refine ⟨{g | cR z.pt j g ≠ 1 ∧ lift η g ≠ 0}, ⟨?_, ?_, ?_, ?_⟩, fun g hg hε hy' => hg.2 ?_⟩
      · have := (isOpen_ne z (co_thetaDenominatorLift (b := b) (S := S) j)).inter ((isLocallyConstant_classModPthPowers S) {q | η (Additive.ofMul q) ≠ 0})
        convert this using 1
        ext g; simp [lift, map_thetaDenominatorLift h0, sub_eq_zero]
      · intro g hg h; simpa [lift, conjR, qconj] using hg
      · intro g hg h hh; obtain ⟨a, -, c⟩ := inert g h hh; simpa [lift, a, c] using hg
      · by_contra hn
        push Not at hn
        have h2 : y.2 ≠ 0 := fun e => hy (Prod.ext hc e)
        refine h2 (Subtype.ext (funext fun g => ?_))
        rw [← hη]
        show lift η g.1 = 0
        by_contra he
        obtain ⟨r, hr, hrR⟩ := exists_reg (j := j) h0 hs
        have hg1 : cR z.pt j g.1 = 1 := by_contra fun hR => hn g.1 ⟨hR, he⟩ g.2
        have hr0 : lift η r = 0 := by_contra fun e => hn r ⟨hrR, e⟩ hr
        exact hn (r * g.1) ⟨by rwa [cR_map_mul h0, hg1, mul_one], by rwa [hadd, hr0, zero_add]⟩ (by simp [hr, g.2])
      · have := hy' hε hg.1
        rw [hc, zero_mul, ← hη] at this
        exact this.symm
    · refine ⟨{g | cR z.pt j g ≠ 1 ∧ theta z.pt j g ≠ lift η g / y.1}, ⟨?_, ?_, ?_, ?_⟩, fun g hg hε hy' => hg.2 ?_⟩
      · have : {g | cR z.pt j g ≠ 1 ∧ theta z.pt j g ≠ lift η g / y.1} = ⋃ q : ClassGroupModPowers S, (classModPthPowers S ⁻¹' {q}) ∩
            {g | z.f (thetaDenominatorLift n b S j g) ≠ 0 ∧ z.f (thetaNumeratorLift n b S j g) ≠ η (Additive.ofMul q) / y.1 * z.f (thetaDenominatorLift n b S j g)} := by
          ext g
          simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, exists_eq_left',
            Set.mem_ofPred_eq, map_thetaDenominatorLift h0, sub_ne_zero]
          exact and_congr_right fun hR => by
            rw [map_thetaNumeratorLift h0 g hR]
            exact not_congr ⟨fun e => congrArg (· * (cR z.pt j g - 1)) e, fun e => mul_right_cancel₀ (sub_ne_zero.2 hR) e⟩
        rw [this]
        exact isOpen_iUnion fun q => (isLocallyConstant_classModPthPowers S {q}).inter
          (isOpen_ne_mul z (co_thetaNumeratorLift j) (co_thetaDenominatorLift j) _)
      · intro g hg h; simpa [lift, conjR, qconj, theta_conj h0 g h hg.1] using hg
      · intro g hg h hh; obtain ⟨a, a', c⟩ := inert g h hh; simpa [lift, a, a', c] using hg
      · obtain ⟨g, hg, hR, ne⟩ := exists_theta_ne (j := j) h0 hs (fun g => lift η g / y.1) fun g h => by rw [hadd, add_div]
        exact ⟨g, ⟨hR, ne⟩, hg⟩
      · have := hy' hε hg.1
        rw [← hη] at this
        exact eq_div_of_mul_eq hc (by rw [mul_comm]; exact this)
  refine (eventually_detects K test).mono fun T hT c η H => ?_
  have := hT (c, ⟨res η, LinearMap.mem_range_self res η⟩) fun w hw hf hε hR => H w hw hf hε hR
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at this
  exact ⟨this.1, fun g hg => congrFun (congrArg Subtype.val this.2) ⟨g, hg⟩⟩

open Classical in
set_option maxHeartbeats 400000 in
theorem exists_unit (hT : T.Full) (l : S ≤ T) (ok : Ok n b S) (sp : ∀ v ∈ T.primes, v ∉ S.primes → Deep v ∧ z.pt.Apart v)
    (det : ∀ (c : z.k) (η : Additive (ClassGroupModPowers S) →+ z.k),
      (∀ w ∈ T.primes, Fresh w S → F.ε (frob w) = 1 → cR z.pt j (frob w) ≠ 1 → c * theta z.pt j (frob w) = lift η (frob w)) →
      c = 0 ∧ ∀ g, F.ε g = 1 → lift η g = 0) :
    ∃ a ∈ T.U₀, (∀ v : T.primes, v.1 ∈ S.primes → T.proj v a = 1) ∧ z.pt.tripleAt T j a ≠ 0 := by
  have hp : (p : z.k) = 0 := by
    simpa using (RingHom.mem_ker.1 (I0_le_iff.1 h0).1 : z.f (p : Y n b S) = 0)
  haveI : CharP z.k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  have ndeep {v : T.primes} (h : v.1 ∉ S.primes) := (sp v.1 v.2 h).1
  have nR {v : T.primes} (h : v.1 ∉ S.primes) : cR z.pt j (frob v.1) - 1 ≠ 0 := by
    rw [← ratio_eq h0]; exact ratio_ne_one h0 (ndeep h) (sp v.1 v.2 h).2 j
  let P : Subgroup T.H :=
    { carrier := {h | ∀ v : T.primes, v.1 ∈ S.primes → T.proj v h = 1}
      mul_mem' := fun ha hc v hv => by rw [map_mul, ha v hv, hc v hv, one_mul]
      one_mem' := fun v _ => map_one _
      inv_mem' := fun ha v hv => by rw [map_inv, ha v hv, inv_one] }
  have Pc : IsClosed (P : Set T.H) := by
    show IsClosed {h : T.H | ∀ v : T.primes, v.1 ∈ S.primes → T.proj v h = 1}
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_singleton.preimage (T.proj v).continuous
  let trmC (v : T.primes) (x : v.1.H) : z.k :=
    if v.1 ∈ S.primes then 0 else trm z.pt j v.1 (rep v.1 (Function.surjInv (QuotientGroup.mk_surjective (s := clKer v.1.D Set.univ)) x))
  have trmC_eq {v : T.primes} (h : v.1 ∉ S.primes) (g : ↥v.1.D) : trmC v (toCl v.1.D Set.univ g) = trm z.pt j v.1 (rep v.1 g) := by
    simp only [trmC, if_neg h]
    have e : toCl v.1.D Set.univ (Function.surjInv (QuotientGroup.mk_surjective (s := clKer v.1.D Set.univ)) (toCl v.1.D Set.univ g)) =
        toCl v.1.D Set.univ g := Function.surjInv_eq _ _
    rw [localTerm_of_not_wild h0 (ndeep h).not_wild, localTerm_of_not_wild h0 (ndeep h).not_wild]
    simp only [cE, cC, GPt.χ, pt_x_eq_of_cl (z := z) (ndeep h) e]
  have trmC_mul (v : T.primes) (x y : v.1.H) : trmC v (x * y) = trmC v x + trmC v y := by
    by_cases h : v.1 ∈ S.primes
    · simp [trmC, h]
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective y
      show trmC v (toCl _ _ g * toCl _ _ g') = trmC v (toCl _ _ g) + trmC v (toCl _ _ g')
      rw [← map_mul, trmC_eq h, trmC_eq h, trmC_eq h]
      show trm z.pt j v.1 (rep v.1 g * rep v.1 g') = _
      exact localTerm_mul_of_mem_decomposition h0 (ndeep h) (nR h) g'.2.1
  let L : T.H → z.k := fun a => ∑ v : T.primes, trmC v (T.proj v a)
  have L_mul (a c : T.H) : L (a * c) = L a + L c := by simp only [L, map_mul, trmC_mul, Finset.sum_add_distrib]
  have trmC_one (v : T.primes) : trmC v 1 = 0 := by simpa using trmC_mul v 1 1
  have L_pow (a : T.H) : L (a ^ p) = 0 := by
    have (m : ℕ) : L (a ^ m) = m * L a := by
      induction m with
      | zero => simp [L, trmC_one]
      | succ m ih => rw [pow_succ, L_mul, ih]; push_cast; ring
    rw [this, hp, zero_mul]
  let A : T.H →* S.LevelClassGroup := (Cl.map le_rfl l).toMonoidHom.comp T.art.toMonoidHom
  have A_cont : Continuous A := (Cl.map le_rfl l).continuous.comp T.art.continuous
  obtain ⟨c, chom, -, -, czero, -⟩ := F.exists_cyc
  obtain ⟨γ, hγ⟩ := S.mem_homs_iff.1 (chom S)
  let Γ : Subgroup S.LevelClassGroup := γ.ker
  have Γ_iff (g : F.G) : S.toCl g ∈ Γ ↔ F.ε g = 1 := by
    rw [← czero, hγ, MonoidHom.mem_ker, toAdd_eq_zero]
  have single (v : T.primes) (g : ↥v.1.D) : A (T.incl v.1 (toCl v.1.D Set.univ g)) = S.toCl (rep v.1 g) := by
    have e : T.loc v.1.place (rep v.1 g : F.G) = T.incl v.1 (toCl v.1.D Set.univ g) := by
      rw [T.loc_place]; exact congrArg _ (cl_of_mem g.2)
    rw [← e]
    show Cl.map le_rfl l (T.art _) = _
    rw [T.artin_loc (T.mem_primes.1 v.2) (rep v.1 g) g.2.1, map_toCl]
  have AP (a : T.H) (ha : a ∈ P) : A a ∈ Γ := by
    rw [← T.prod_incl_proj a, map_prod]
    refine prod_mem fun v _ => ?_
    by_cases h : v.1 ∈ S.primes
    · rw [ha v h, map_one, map_one]; exact one_mem _
    · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (T.proj v a)
      rw [← hg, show (QuotientGroup.mk g : v.1.H) = toCl v.1.D Set.univ g from rfl, single, Γ_iff]
      exact (ndeep h).2 ⟨g.2.1, g.2.2⟩
  let N : Subgroup S.LevelClassGroup := P.map A
  have Nc : IsClosed (N : Set S.LevelClassGroup) := (Pc.isCompact.image A_cont).isClosed
  have NΓ : N ≤ Γ := by rintro _ ⟨a, ha, rfl⟩; exact AP a ha
  have frobP {v : T.primes} (h : v.1 ∉ S.primes) : ∃ a ∈ P, A a = S.toCl (frob v.1) ∧ L a = theta z.pt j (frob v.1) := by
    let g : ↥v.1.D := ⟨(frob v.1 : 𝔾 p), frob_mem v.1, (frob v.1).2⟩
    refine ⟨T.incl v.1 (toCl v.1.D Set.univ g), fun u hu => T.proj_incl_of_ne (fun e : u.1 = v.1 => h (e ▸ hu)) _, single v g, ?_⟩
    show ∑ u : T.primes, _ = _
    rw [Fintype.sum_eq_single v fun u ne => by rw [T.proj_incl_of_ne (fun e => ne (Subtype.ext e)), trmC_one], T.proj_incl,
      trmC_eq h]
    exact localTerm_frob_eq_theta h0 (ndeep h).not_wild
  have split (x : S.LevelClassGroup) (hx : x ∈ Γ) : ∃ m ∈ N, ∃ y ∈ Γ, x = m * y ^ p := by
    let q : S.LevelClassGroup →* ClassGroupModPowers S := QuotientGroup.mk' _
    suffices h : q x ∈ N.map q by
      obtain ⟨m, hm, e⟩ := h
      obtain ⟨y, hy⟩ := QuotientGroup.eq.1 e
      have hy' : γ (y ^ p) = 1 := by
        rw [show y ^ p = m⁻¹ * x from hy]; exact Γ.mul_mem (Γ.inv_mem (NΓ hm)) hx
      refine ⟨m, hm, y, ?_, by rw [show y ^ p = m⁻¹ * x from hy, mul_inv_cancel_left]⟩
      rw [map_pow] at hy'
      exact (pow_eq_one_iff_left (Fact.out : p.Prime).ne_zero).1 hy'
    by_contra hn
    obtain ⟨f, hf, hfW⟩ := exists_hom_ne (k := z.k) (nsmul_classGroupModPowers_eq_zero S) (N.map q).toAddSubgroup (x := Additive.ofMul (q x)) hn
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    refine hf ((det 0 f fun w hw hfr _ _ => ?_).2 g ((Γ_iff g).1 hx))
    obtain ⟨a, ha, e, -⟩ := frobP (v := ⟨w, hw⟩) hfr.notMem
    rw [zero_mul]
    exact (hfW (Additive.ofMul (classModPthPowers S (frob w))) ⟨A a, ⟨a, ha, rfl⟩, congrArg q e⟩).symm
  have all (x : S.LevelClassGroup) (hx : x ∈ Γ) : x ∈ N := by
    refine mem_of_forall_open (p := p) Nc fun U hU => ?_
    obtain ⟨m, hm⟩ := IsFiniteZpModule.exists_pow_mem (p := p) U
    suffices ∀ k, ∀ x ∈ Γ, ∃ a ∈ N, ∃ y ∈ Γ, x = a * y ^ p ^ k by
      obtain ⟨a, ha, y, -, rfl⟩ := this m x hx
      exact mul_mem (hU ha) (hm y)
    intro k
    induction k with
    | zero => exact fun x hx => ⟨1, one_mem _, x, hx, by simp⟩
    | succ k ih =>
      intro x hx
      obtain ⟨a, ha, y, hy, rfl⟩ := ih x hx
      obtain ⟨a', ha', y', hy', rfl⟩ := split y hy
      exact ⟨a * a' ^ p ^ k, mul_mem ha (pow_mem ha' _), y', hy', by rw [mul_pow, ← pow_mul, pow_succ', mul_assoc]⟩
  obtain ⟨a0, a0P, a0A, a0L⟩ : ∃ a ∈ P, A a = 1 ∧ L a ≠ 0 := by
    by_contra hn
    push Not at hn
    let q : S.LevelClassGroup →* ClassGroupModPowers S := QuotientGroup.mk' _
    let Ψ : Additive P →+ Additive (ClassGroupModPowers S) := ((q.comp A).comp P.subtype).toAdditive
    let Λ : Additive P →+ z.k := AddMonoidHom.mk' (fun a => L (Additive.toMul a).1) fun a c => L_mul _ _
    have le : ∀ a, Ψ a = 0 → Λ a = 0 := by
      intro a ha
      obtain ⟨y, hy⟩ := (QuotientGroup.eq_one_iff _).1 (congrArg Additive.toMul ha : q (A (Additive.toMul a).1) = 1)
      have hyΓ : γ (y ^ p) = 1 := by rw [show y ^ p = A (Additive.toMul a).1 from hy]; exact AP _ (Additive.toMul a).2
      rw [map_pow] at hyΓ
      obtain ⟨c, hc, e⟩ := all y ((pow_eq_one_iff_left (Fact.out : p.Prime).ne_zero).1 hyΓ)
      show L (Additive.toMul a).1 = 0
      have h1 := hn _ (P.mul_mem (Additive.toMul a).2 (P.inv_mem (P.pow_mem hc p)))
        (by rw [map_mul, map_inv, map_pow, e, show A (Additive.toMul a).1 = y ^ p from hy.symm, mul_inv_cancel])
      have h2 := L_mul ((Additive.toMul a).1 * (c ^ p)⁻¹) (c ^ p)
      rwa [inv_mul_cancel_right, h1, L_pow, add_zero] at h2
    obtain ⟨f, hf⟩ := exists_hom_extend (nsmul_classGroupModPowers_eq_zero S) Ψ Λ le
    refine one_ne_zero (det 1 f fun w hw hfr _ _ => ?_).1
    obtain ⟨a, ha, e, eL⟩ := frobP (v := ⟨w, hw⟩) hfr.notMem
    have h := hf (Additive.ofMul ⟨a, ha⟩)
    rw [one_mul, ← eL]
    rw [show Ψ (Additive.ofMul ⟨a, ha⟩) = Additive.ofMul (classModPthPowers S (frob w)) from congrArg (fun x => Additive.ofMul (q x)) e] at h
    exact h.symm
  let J (v : T.primes) : Subgroup v.1.H := (v.1.place.I.subgroupOf v.1.D).map (toCl v.1.D Set.univ).toMonoidHom
  let JH : Subgroup T.H :=
    { carrier := {h | ∀ v : T.primes, (v.1 ∈ S.primes → T.proj v h = 1) ∧ T.proj v h ∈ J v}
      mul_mem' := fun ha hc v => ⟨fun hv => by rw [map_mul, (ha v).1 hv, (hc v).1 hv, one_mul],
        by rw [map_mul]; exact mul_mem (ha v).2 (hc v).2⟩
      one_mem' := fun v => ⟨fun _ => map_one _, by rw [map_one]; exact one_mem _⟩
      inv_mem' := fun ha v => ⟨fun hv => by rw [map_inv, (ha v).1 hv, inv_one], by rw [map_inv]; exact inv_mem (ha v).2⟩ }
  have Jc (v : T.primes) : IsClosed (J v : Set v.1.H) := by
    haveI : CompactSpace ↥v.1.D := isCompact_iff_compactSpace.1 (v.1.place.isClosed_D.inter F.K.isClosed).isCompact
    exact ((v.1.place.isClosed_I.preimage continuous_subtype_val).isCompact.image (toCl v.1.D Set.univ).continuous).isClosed
  have JHc : IsClosed (JH : Set T.H) := by
    show IsClosed {h : T.H | ∀ v : T.primes, (v.1 ∈ S.primes → T.proj v h = 1) ∧ T.proj v h ∈ J v}
    simp only [Set.setOf_forall, Set.setOf_and]
    exact isClosed_iInter fun v => (isClosed_iInter fun _ => isClosed_singleton.preimage (T.proj v).continuous).inter
      ((Jc v).preimage (T.proj v).continuous)
  let JC : Subgroup T.LevelClassGroup := JH.map T.art.toMonoidHom
  have JCc : IsClosed (JC : Set T.LevelClassGroup) := (JHc.isCompact.image T.art.continuous).isClosed
  have a0J : T.art a0 ∈ JC := by
    refine mem_of_forall_open (p := p) JCc fun U hU => ?_
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (T.art a0)
    rw [← hg]
    have hgS : g ∈ clKer F.G S.set := by
      refine (QuotientGroup.eq_one_iff _).1 ?_
      have : Cl.map le_rfl l (T.toCl g) = 1 := (congrArg (Cl.map le_rfl l) hg).trans a0A
      rwa [map_toCl] at this
    refine clKer_le_comap_open T.toCl U (IsFiniteZpModule.exists_pow_mem U) (fun w hw x hx => ?_) hgS
    by_cases hwT : w ∈ T.set
    · set v : T.primes := ⟨F.prime w, T.prime_mem_primes.2 hwT⟩
      have hv : v.1 ∉ S.primes := mt S.prime_mem_primes.1 hw
      have m := F.mover_mem w
      let x' : F.G := ⟨F.mover w, m⟩ * x * ⟨F.mover w, m⟩⁻¹
      have hx' : (x' : 𝔾 p) ∈ v.1.place.I := by
        show F.mover w * (x : 𝔾 p) * (F.mover w)⁻¹ ∈ (F.prime w).place.I
        rw [← F.mover_smul, Place.Aux.mem_I_smul]
        simpa [mul_assoc] using hx
      have e : T.toCl x = T.toCl x' := by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
      rw [e]
      have hD : (x' : 𝔾 p) ∈ v.1.place.D := v.1.place.I_le_D hx'
      rw [← T.artin_loc (T.mem_primes.1 v.2) x' hD]
      refine hU ⟨_, fun u => ?_, rfl⟩
      rw [T.loc_place]
      by_cases hu : u = v
      · subst hu
        refine ⟨fun h => absurd h hv, ?_⟩
        rw [T.proj_incl]
        exact ⟨⟨(x' : 𝔾 p), hD, x'.2⟩, hx', (cl_of_mem _).symm⟩
      · rw [T.proj_incl_of_ne fun e => hu (Subtype.ext e)]
        exact ⟨fun _ => rfl, one_mem _⟩
    · show T.toCl x ∈ U
      rw [toCl_inertia hwT hx]; exact one_mem U
  obtain ⟨c0, c0J, c0e⟩ := a0J
  have Lc0 : L c0 = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases h : v.1 ∈ S.primes
    · simp [trmC, h]
    · obtain ⟨g, hg, e⟩ := (c0J v).2
      rw [← e]
      refine (trmC_eq h g).trans (localTerm_eq_zero (ndeep h).not_wild ?_)
      exact (Point.isPt z).unr _ ⟨v.1.place, mt S.mem_primes.2 h, hg⟩
  let a : T.H := a0 * c0⁻¹
  have aU : a ∈ T.U := T.mem_U.2 (by rw [map_mul, map_inv, show T.art c0 = T.art a0 from c0e, mul_inv_cancel])
  have aold (v : T.primes) (hv : v.1 ∈ S.primes) : T.proj v a = 1 := by
    rw [map_mul, map_inv, a0P v hv, (c0J v).1 hv, inv_one, one_mul]
  have La : L a ≠ 0 := by
    have := L_mul a c0
    rw [show a * c0 = a0 by simp [a], Lc0, add_zero] at this
    rwa [← this]
  refine ⟨a, ⟨aU, fun g hg => ?_⟩, aold, ?_⟩
  · have hU := BaseChange₃.hypU_of_full hT
    obtain ⟨hk, -⟩ := BaseChange₃.isKummer_kummerClass_of_hypU hU aU
    obtain ⟨η, hη, ηk⟩ := BaseChange₃.exists_lift hT hk fun w hw hd g hgD _ => by
      have hv : F.prime w ∈ S.primes := by
        by_contra hn
        have : (F.prime w).place.IsDeep F.G := (sp _ (T.prime_mem_primes.2 hw) hn).1
        rw [← F.mover_smul] at this
        exact hd (by simpa using this.smul (inv_mem (F.mover_mem w)))
      have van := (BaseChange₃.van_kummerClass_iff_of_hypU hU aU ⟨F.prime w, T.prime_mem_primes.2 hw⟩).2 ⟨1, by rw [one_pow, aold _ hv]⟩
      let x : F.G := ⟨F.mover w, F.mover_mem w⟩
      have := van (x * g * x⁻¹) (show F.mover w * (g : 𝔾 p) * (F.mover w)⁻¹ ∈ (F.prime w).place.D by
        rw [← F.mover_smul]; exact Place.conj_mem_D_smul.2 hgD)
      rw [hk.1, hk.1] at this
      have e := hk.1 x x⁻¹
      have e0 := hk.1 1 1
      rw [mul_inv_cancel] at e
      rw [mul_one] at e0
      linear_combination this + e + e0
    obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hg
    rw [← map_pow] at e
    have h1 : η (g ^ m) = 0 := hη.2 _ ((QuotientGroup.eq_one_iff _).1 e)
    obtain ⟨f, hf⟩ := T.mem_homs_iff.1 hη
    rw [hf, map_pow, map_pow, toAdd_pow, nsmul_eq_mul, ← hf, mul_eq_zero] at h1
    rw [← ηk]
    show PadicInt.toZMod (η g) = 0
    rw [h1.resolve_left (Nat.cast_ne_zero.2 hm.ne'), map_zero]
  · rw [tripleAt_eq]
    refine fun e => La (Eq.trans (Finset.sum_congr rfl fun v _ => ?_) e)
    obtain ⟨g, eg, hg⟩ := locRep_spec a v
    rw [eg, ← hg]
    by_cases h : v.1 ∈ S.primes
    · have hk : g ∈ clKer v.1.D Set.univ := (QuotientGroup.eq_one_iff g).1 (hg.trans (aold v h))
      simp only [trmC, if_pos h]
      by_cases hw : Wild v.1
      · exact (localTerm_eq_zero_of_wild h0 hw j hk).symm
      · exact (localTerm_eq_zero hw (pt_x_eq_one ((ok.deep _ (S.mem_primes.1 h)).resolve_left hw) hk)).symm
    · exact trmC_eq h g

end ArtinAllFieldsProofs.YUnit
