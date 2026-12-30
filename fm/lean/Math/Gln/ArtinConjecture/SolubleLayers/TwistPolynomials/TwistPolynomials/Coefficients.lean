import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.TwistPolynomials.EulerFactors
import Gln.ForMathlib.Compatibility.MemLp
namespace ArtinSoluble.G
open R Iwasawa
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' : LimitField p} {ι : Type} {χ χ' η : C.UnitValuedFunctions} {w : ι → Place p}
  {c : ι → ι} {v : Place p}
namespace Calc
variable {b : Bool} {S T : Set (Place p)} {f : Iwasawa C.X.Λ (Cl L.toSubgroup S) →ₐ[C.X.Λ] C.O} {g : 𝔾 p}
theorem up (h : C.IsPoint L b S χ f) (hT : IsLevel L T) (k : S ⊆ T) : C.IsPoint L b T χ (f.comp (System.lower L.toSubgroup C.X.Λ k)) :=
  ⟨hT, h.R_subset.trans k, h.branch, h.small.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩, fun g hg => by rw [AlgHom.comp_apply, System.lower_of, h.eq g hg]⟩
theorem meet {b' f'} (h : C.IsPoint L b S χ f) (h' : C.IsPoint L b' T χ f') : b' = b ∧ ∃ f₀, C.IsPoint L b (S ∩ T) χ f₀ ∧
    f = f₀.comp (System.lower L.toSubgroup C.X.Λ Set.inter_subset_left) ∧ f' = f₀.comp (System.lower L.toSubgroup C.X.Λ Set.inter_subset_right) := by
  obtain ⟨f₀, k⟩ := h.exists_level (S' := S ∩ T) ⟨⟨fun g hg v => .imp (h.level.stable g hg v) (h'.level.stable g hg v),
    h.level.finite.subset (Set.image_mono Set.inter_subset_left)⟩, Set.subset_inter h.level.2 h'.level.2⟩ (Set.subset_inter h.2 h'.2)
    fun v n => (not_and_or.1 n).elim (unr h) (unr h')
  have := h'.unique (up k h'.level Set.inter_subset_right)
  exact ⟨this.1, f₀, k, (h.unique (up k h.level _)).2, this.2⟩
theorem meas_up (h : C.IsPoint L b S χ f) (hL : Reached D L) (hT : IsLevel L T) (k : S ⊆ T) (e) :
    f.comp (System.lower L.toSubgroup C.X.Λ k) (C.I.Θ e b L T) = f ((C.I.sys e b L hL.le_K).eul S (T \ S)) * f (C.I.Θ e b L S) :=
  (congrArg f ((normRel h hL e).lower_meas hT k)).trans (map_mul f _ _)
theorem point_congr (e : ∀ g ∈ L, χ g = χ' g) : C.IsPoint L b S χ f ↔ C.IsPoint L b S χ' f := by
  constructor <;> exact fun h => ⟨h.1, h.2, h.3, h.4, fun g hg => by rw [h.eq g hg]; cases b <;> simp [e g hg]⟩
theorem mem_primesOf {J : Set ι} : v ∈ primesOf L (w '' J) ↔ ∃ i ∈ J, v ∈ (w i).prime L := Set.exists_mem_image
theorem mark_smul (hL : L ≤ D.K) (t : C.Through L χ v) (hg : g ∈ L) : C.mark L (g • v) = g • C.mark L v :=
  have k := D.setting_le_conjugationFixedField (hL hg)
  Marked.ext rfl (C.τ_smul t.line g (hL hg)) (Char.mark_φ_smul hL t.line (t.line.smul k) t.unram k (Char.conj_iff hg)).2
theorem ram_hom {Δ : Type} [Group Δ] (γ : L.toSubgroup →* Δ) (hS : Bdd S) (u : ∀ v ∉ S, ∀ g ∈ v.I, ∀ h, γ ⟨g, h⟩ = 1) :
    IsPrimeSet L {v : Place p | ¬ ∀ g ∈ v.I, ∀ h, γ ⟨g, h⟩ = 1} :=
  ⟨fun g hg v => mt fun k x a b => by
    have : γ (⟨g, hg⟩ * ⟨x, b⟩ * ⟨g, hg⟩⁻¹) = 1 := k _ (Place.conj_mem_I_smul.2 a) _
    rwa [map_mul, map_mul, map_inv, conj_eq_one_iff] at this, Set.Finite.subset hS (Set.image_mono fun v h => by_contra fun n => h (u v n))⟩
theorem ram (h : C.IsPoint L b S χ f) : IsPrimeSet L {v | ¬ C.Unr L χ v} :=
  ram_hom (Char.hom (Char.mul' (isChar' h))) h.level.finite fun _ => unr h
end Calc

variable [Fintype ι] [DecidableEq ι]
namespace Ctx
theorem A_congr_prime {w₁ : ι → Place p} (h : ∀ i, w₁ i ∈ (w i).prime L) : C.A L χ w₁ = C.A L χ w := by
  funext e J
  have : primesOf L (w₁ '' J) = primesOf L (w '' J) := by ext v; simp only [Calc.mem_primesOf, Place.prime_eq_of_mem (h _)]
  simp only [A, coef, this]
theorem coef_congr (h : ∀ g ∈ L, χ g = χ' g) : C.coef L χ = C.coef L χ' := by
  unfold coef IsCoeff; simp only [Calc.point_congr h]
theorem Reg.congr (r : C.Reg L χ) (h : ∀ g ∈ L, χ g = χ' g) : C.Reg L χ' :=
  ⟨r.1, r.2.imp fun g k => by rwa [← h g k.1], by simpa only [Calc.point_congr h] using r.unit⟩
theorem Reg.isUnit (r : C.Reg L χ) {b S f} (h : C.IsPoint L b S χ f) (m : ∀ v ∈ S, v ∉ D.pR → C.Unr L χ v → C.Moves L χ v) (e) :
    IsUnit (f (C.I.Θ e b L S)) := by
  obtain ⟨b', T, f', h', u⟩ := r.unit
  obtain ⟨rfl, f, k, rfl, rfl⟩ := Calc.meet h h'
  specialize u e
  rw [Calc.meas_up k r.1 h'.level] at u
  rw [Calc.meas_up k r.1 h.level]
  exact (System.isUnit_eul _ f.toRingHom fun v hv φ hφ =>
    k.isUnit_euler r.1 hv.2 (m v hv.1 (fun a => hv.2 (Calc.subset_of_isPoint k a)) (Calc.unr k hv.2)) hφ e).mul (isUnit_of_mul_isUnit_right u)
end Ctx

namespace Calc
variable {b : Bool} {S W : Set (Place p)} {f : Iwasawa C.X.Λ (Cl L.toSubgroup S) →ₐ[C.X.Λ] C.O}
theorem point (r : C.Reg L χ) (hW : IsPrimeSet L W) (m : ∀ v ∈ W, v ∉ D.pR → C.Moves L χ v) :
    ∃ b S f, C.IsPoint L b S χ f ∧ (∀ e, IsUnit (f (C.I.Θ e b L S))) ∧ W ⊆ S ∧ ∀ {v}, v ∉ D.pR → C.Unr L χ v → v ∉ W → v ∉ S := by
  obtain ⟨b, _, _, h, -⟩ := r.unit
  obtain ⟨f, k⟩ := h.exists_level ((D.isGoodModulus_basePlaces.toIsLevel.mono (L := L.toSubgroup) r.1.le_K).union ((ram h).union hW)) (fun _ h => .inl (.inr h))
    fun v n => by_contra fun k => n (.inr (.inl k))
  exact ⟨b, _, f, k, r.isUnit k fun v a n u => m v ((a.resolve_left n).neg_resolve_left u) n, fun _ h => .inr (.inr h),
    fun n u k a => k ((a.resolve_left n).neg_resolve_left u)⟩

theorem kurihara_eq (r : C.Reg L χ) (h : C.IsPoint L b S χ f) (d : Distinct L w) (t : ∀ i, C.Through L χ (w i)) (hS : ∀ i, w i ∉ S) (e J) :
    (C.I.sys e b L r.1.le_K).kurihara S (fun i => C.mark L (w i)) f.toRingHom J = f (C.I.Θ e b L S) * C.A L χ w e J := by
  have spec : C.IsCoeff L e χ (primesOf L (w '' J)) (C.A L χ w e J) := Classical.epsilon_spec (by
    obtain ⟨b, S, f, h, u, -, n⟩ := point r (isPrimeSet_empty _) nofun
    replace n := fun i => n (line_notMem (t i).line) (t i).unr id
    have th := through (w := fun k => w (J.equivFin.symm k)) h r.1 r.2 (fun i j k => by simpa using d _ _ k) (fun _ => t _) (fun _ => n _) e
    obtain ⟨Dn, k⟩ := th.exists_isKurihara
    obtain ⟨x, hx⟩ := (u e).dvd (a := Dn .univ)
    refine ⟨x, r.1.le_K, b, S, f, _, _, Dn, h, u e, ⟨fun k => mem_primesOf.2 ⟨_, (J.equivFin.symm k).2, Place.mem_prime_self _ _⟩,
      fun v hv => ?_, th.inj⟩, Set.disjoint_right.2 fun v hv => ?_, k, hx⟩ <;> obtain ⟨i, hi, g, hg, rfl⟩ := mem_primesOf.1 hv
    exacts [⟨J.equivFin ⟨i, hi⟩, g, hg, by simp⟩, mt (h.level.stable.smul_mem_iff hg).1 (n i)])
  obtain ⟨_, b', T, f', n, z, Dn, h', u, rep, dj, ku, eq⟩ := spec
  obtain ⟨rfl, f, k, rfl, rfl⟩ := meet h h'
  choose a aJ ha using fun i => mem_primesOf.1 (rep.mem i)
  have inj : Function.Injective a := fun i j e => let ⟨g, x, y⟩ := Fld.tr (ha j) (e ▸ Fld.sy (ha i)); rep.inj i j g x y
  have im : Finset.univ.map ⟨a, inj⟩ = J := Finset.ext fun i => ⟨fun h => by obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h; exact aJ j, fun hi =>
    let ⟨j, k⟩ := rep.surj _ (mem_primesOf.2 ⟨i, hi, Place.mem_prime_self _ _⟩)
    Finset.mem_map.2 ⟨j, Finset.mem_univ _, d _ _ (Fld.tr k (ha j))⟩⟩
  have nT : ∀ i, w (a i) ∉ T := fun i m => Set.disjoint_right.1 dj (rep.mem i) (System.prime_subset h'.level.stable m (ha i))
  rw [System.isKurihara_conj (Q := (fun i => C.mark L (w i)) ∘ a) (normRel h' r.1 e) nT fun i =>
    let ⟨g, hg, e⟩ := ha i; ⟨g, hg, (congrArg _ e.symm).trans (mark_smul r.1.le_K (t _) hg)⟩] at ku
  have th := through k r.1 r.2 d t (fun i m => hS i m.1) e
  have e1 := (th.comp inj).kurihara_level h'.level Set.inter_subset_right nT .univ
  have e2 := th.kurihara_comp ⟨a, inj⟩ .univ
  rw [im, Function.Embedding.coeFn_mk] at e2
  rw [meas_up k r.1 h'.level] at u eq
  rw [((th.comp inj).level h'.level Set.inter_subset_right nT).eq ku, eq, e2, mul_assoc] at e1
  rw [meas_up k r.1 h.level, mul_assoc, (isUnit_of_mul_isUnit_left u).mul_left_cancel e1]
  exact th.kurihara_level h.level Set.inter_subset_left hS J

theorem exists_list (C : Ctx D) (L : LimitField p) (h : W.Finite) : ∃ (n : ℕ) (z : Fin n → Place p), Distinct L z ∧ (∀ i, z i ∈ W) ∧
    ∀ χ e, C.coef L χ e W = C.A L χ z e .univ := by
  obtain ⟨n, y, r⟩ := (isPrimeSet_primesOf L.toSubgroup (h.image _)).exists_reps
  choose z hz k using r.mem
  refine ⟨n, z, fun i j m => let ⟨g, a, b⟩ := Fld.tr (k j) (Fld.tr m (Fld.sy (k i))); r.inj i j g a b, hz, fun χ e => ?_⟩
  have : primesOf L (z '' (Finset.univ : Finset (Fin n))) = primesOf L W := Set.ext fun v => mem_primesOf.trans
    ⟨fun ⟨i, _, h⟩ => ⟨_, hz i, h⟩, fun h => (r.surj v h).imp fun i h => ⟨by simp, Fld.tr h (k i)⟩⟩
  simp only [Ctx.A, Ctx.coef, this]

theorem point_mul (h : C.IsPoint L b S χ f) (hη : C.IsChar L η) (u : ∀ v ∉ S, C.Unr L η v) :
    ∃ f', C.IsPoint L b S (χ * η) f' := by
  obtain ⟨T, hT, l⟩ := Char.isChar_iff.1 hη
  obtain ⟨x, sx, hx⟩ := Char.Lev.of_point h
  obtain ⟨y, sy, hy⟩ := l.of_unr hT h.level.1 u
  exact Char.Lev.exists_point ⟨x * y, sx.mul sy, fun g hg => by cases b <;> simp [hx g hg, hy g hg, mul_right_comm]⟩ h.1 h.2 h.3

theorem point_cong {f'} (h : C.IsPoint L b S χ f) (h' : C.IsPoint L b S χ' f') {I : Ideal C.O}
    (e : ∀ g ∈ L, Ideal.Quotient.mk I (χ g) = Ideal.Quotient.mk I (χ' g)) (x) : Ideal.Quotient.mk I (f x) = Ideal.Quotient.mk I (f' x) := by
  obtain ⟨R, s, m, m'⟩ : ∃ R, C.Small R ∧ (∀ x, f x ∈ R) ∧ ∀ x, f' x ∈ R :=
    let ⟨_, a, m⟩ := h.small; let ⟨_, b, m'⟩ := h'.small
    (C.directed a b).imp fun _ k => ⟨k.1, fun x => k.2.1 (m x), fun x => k.2.2 (m' x)⟩
  have := C.cnl s
  have := System.zpFinite h.level
  nontriviality (C.O ⧸ I)
  obtain ⟨B, _, _, q, sq, k⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (q : R →+* B), Function.Surjective q ∧
      ∀ x y, q x = q y ↔ Ideal.Quotient.mk I x.1 = Ideal.Quotient.mk I y.1 :=
    let j := (Ideal.Quotient.mk I).comp R.val.toRingHom
    ⟨j.range, inferInstance, inferInstance, j.rangeRestrict, j.rangeRestrict_surjective, fun _ _ => Subtype.ext_iff⟩
  have := IsLocalRing.of_surjective' q sq
  have := IsLocalHom.of_surjective q sq
  have := isNoetherianRing_of_surjective _ _ q sq
  refine (k _ _).1 (RingHom.congr_fun (ringHom_ext' (p := p) (F := q.comp (f.codRestrict R m).toRingHom) (F' := q.comp (f'.codRestrict R m').toRingHom)
    (IsLocalRing.maximalIdeal B) ?_ (fun g => ?_) (fun a => by simp) ((toCl_surjective _ _).forall.2 fun g => (k _ _).2 ?_)) x)
  · rw [← map_natCast q]; exact mt (IsUnit.of_map q _) (Char.p_nonunit s)
  · have := mt (IsUnit.of_map q _) (Char.of_sub_one s (f.codRestrict R m) g)
    rwa [map_sub, map_one] at this
  · show Ideal.Quotient.mk I (f _) = Ideal.Quotient.mk I (f' _)
    rw [← cl_coe, h.eq g g.2, h'.eq g g.2]; cases b <;> simp [e g g.2]

theorem isUnit_groupRing {Δ : Type} [CommGroup Δ] [Finite Δ] (hΔ : IsPGroup p Δ) {x : MonoidAlgebra C.O Δ}
    (h : IsUnit (MonoidAlgebra.lift C.O C.O Δ 1 x)) : IsUnit x := by
  by_contra n
  obtain ⟨M, hM, m⟩ := exists_max_ideal_of_mem_nonunits n
  have : (p : C.O) ∈ M.comap (algebraMap C.O _) := by
    rw [IsLocalRing.eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := C.O) M)]; simp [C.isUnit_iff]
  rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast, map_natCast, ← CharP.charP_iff_prime_eq_zero hp.out] at this
  have e : Ideal.Quotient.mkₐ C.O M = (Algebra.ofId _ _).comp (MonoidAlgebra.lift C.O C.O Δ 1) :=
    (MonoidAlgebra.lift C.O _ Δ).symm.injective (MonoidHom.ext fun g => by
      obtain ⟨k, hk⟩ := hΔ g
      apply iterateFrobenius_inj _ p k
      rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← map_pow, hk, map_one, map_one])
  exact (h.map (Algebra.ofId C.O (_ ⧸ M))).ne_zero ((AlgHom.congr_fun e x).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 m))

theorem exists_taut (h : C.IsPoint L b S χ f) {Δ : Type} [CommGroup Δ] [Fintype Δ] (hΔ : IsPGroup p Δ) (γ : L.toSubgroup →* Δ)
    (o : IsOpen (γ.ker : Set L.toSubgroup)) (u : ∀ v ∉ S, ∀ g : L.toSubgroup, g.1 ∈ v.I → γ g = 1) :
    ∃ F : Iwasawa C.X.Λ (Cl L.toSubgroup S) →ₐ[C.X.Λ] MonoidAlgebra C.O Δ,
      (∀ g : L.toSubgroup, F (of _ (cl L.toSubgroup S g)) = .single (γ g) (f (of _ (cl L.toSubgroup S g)))) ∧ ∀ (ν : Δ →* C.O) (η : C.UnitValuedFunctions),
      (∀ g : L.toSubgroup, η g = ν (γ g)) → C.IsPoint L b S (χ * η) (((MonoidAlgebra.lift C.O C.O Δ ν).restrictScalars _).comp F) := by
  obtain ⟨R, s, m⟩ := h.small
  have := C.cnl s
  have := System.zpFinite h.level
  let _ : TopologicalSpace Δ := ⊥
  have : DiscreteTopology Δ := ⟨rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, ∀ d : Δ, d ^ p ^ n = 1 := (IsPGroup.iff_card.1 hΔ).imp fun _ e _ => e ▸ pow_card_eq_one'
  obtain ⟨δ, hδ⟩ := Cl.exists_lift (A := Δ) (S := S) (fun a ha => ⟨⟨⊥, isOpen_discrete _⟩, ha, n, hn⟩)
    ⟨γ, continuous_of_continuousAt_one γ (Filter.EventuallyEq.continuousAt (y := 1) (o.mem_nhds γ.map_one))⟩ u
  obtain ⟨t, ht⟩ := Iwasawa.exists_twist (IsLocalRing.maximalIdeal R) (Char.p_nonunit s) ((f.codRestrict R m).toMonoidHom.comp (of _)).toHomUnits
    (.of_sub_one_mem (Char.p_nonunit s) (Char.of_sub_one s (f.codRestrict R m)))
  obtain ⟨G, G1, G2⟩ : ∃ G : Iwasawa C.X.Λ (Cl L.toSubgroup S) →+* MonoidAlgebra R Δ,
      (∀ a : C.X.Λ, G (algebraMap _ _ a) = .single 1 (algebraMap _ _ a)) ∧ ∀ g, G (of _ g) = .single (δ g) (f.codRestrict R m (of _ g)) :=
    ⟨((toGroupRing R δ.toMonoidHom ((isOpen_discrete {1}).preimage δ.continuous)).comp t.toAlgHom).toRingHom.comp (mapCoeff _ (algebraMap _ R)),
      fun a => by simp, fun g => by simp [ht]⟩
  let F : _ →ₐ[C.X.Λ] _ := ⟨(MonoidAlgebra.mapRingHom Δ R.val.toRingHom).comp G, fun a => by simp [G1]⟩
  have e : ∀ g : L.toSubgroup, F (of _ (cl L.toSubgroup S g)) = .single (γ g) (f (of _ (cl L.toSubgroup S g))) := fun g => by
    simp [F, G2, show δ (toCl _ S g) = γ g from hδ g]
  refine ⟨F, e, fun ν η k => ⟨h.1, h.2, h.3, ?_, fun g hg => ?_⟩⟩
  · obtain ⟨R', s', m'⟩ := Char.HasSmallOneUnitValues.of_pow (V := C.toValues) (u := ν.toHomUnits) (k := n) fun d => by rw [← map_pow, hn, map_one]
    obtain ⟨R'', s'', a, b⟩ := C.directed s s'
    refine ⟨R'', s'', fun x => ?_⟩
    rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, MonoidAlgebra.lift_apply]
    refine sum_mem fun d _ => R''.mul_mem (a (by simp [F])) (b ?_)
    obtain ⟨y, -, e : ν d = _⟩ := m' d
    exact e ▸ (1 + y).2
  · rw [AlgHom.comp_apply, e ⟨g, hg⟩, h.eq g hg]; cases b <;> simp [← k, mul_right_comm]
end Calc

namespace Ctx
theorem Reg.isKurihara_iff (r : C.Reg L χ) {b S f} (h : C.IsPoint L b S χ f) (d : Distinct L w) (t : ∀ i, C.Through L χ (w i)) (hS : ∀ i, w i ∉ S) (e) (Dn) :
    (C.I.sys e b L r.reached.le_K).IsKurihara S (fun i => C.mark L (w i)) f.toRingHom Dn ↔ ∀ J, Dn J = f (C.I.Θ e b L S) * C.A L χ w e J := by
  have th := Calc.through h r.1 r.2 d t hS e
  simp only [← Calc.kurihara_eq r h d t hS]
  exact ⟨fun k => congrFun (th.eq k).symm, fun k => funext k ▸ th.isKurihara⟩
theorem Reg.A_empty (r : C.Reg L χ) (w : ι → Place p) (e) : C.A L χ w e ∅ = 1 := by
  obtain ⟨b, S, f, h, u⟩ := r.unit
  simpa [A] using (u e).mul_eq_left.1 ((Calc.kurihara_eq (w := Empty.elim) r h nofun nofun nofun e ∅).symm.trans
    (Calc.through (w := Empty.elim) h r.1 r.2 nofun nofun nofun e).kurihara_empty)

theorem Reg.mul (r : C.Reg L χ) (hη : C.IsChar L η) {I : Ideal C.O} (hI : I ≠ ⊤) (h1 : ∀ g ∈ L, (η g : C.O) - 1 ∈ I)
    (m : ∀ v ∉ D.pR, C.Unr L η v ∨ C.Moves L χ v) : C.Reg L (χ * η) ∧
    ∀ e (J : Set (Place p)), J.Finite → (∀ v ∈ J, C.Through L χ v ∧ C.Through L (χ * η) v) → C.coef L (χ * η) e J - C.coef L χ e J ∈ I := by
  obtain ⟨b, S, f, h, u, sub, n⟩ := Calc.point r (Calc.ram hη.choose_spec.choose_spec) fun v a b => (m v b).resolve_left a
  obtain ⟨f', h'⟩ := Calc.point_mul h hη fun v n => by_contra fun k => n (sub k)
  replace h1 := fun g hg => Ideal.Quotient.eq.2 (h1 g hg)
  have k := Calc.point_cong (I := I) h' h fun g hg => by simp [h1 g hg]
  have red : ∀ {x y}, Ideal.Quotient.mk I x = Ideal.Quotient.mk I y → C.red x = C.red y := fun e => by
    simpa [C.isUnit_iff, sub_eq_zero] using IsLocalRing.le_maximalIdeal hI (Ideal.Quotient.eq.1 e)
  have r' : C.Reg L (χ * η) := ⟨r.1, r.2.imp fun g k => by simpa [red (h1 g k.1)] using k, b, S, f', h', fun e => by
    rw [C.isUnit_iff, red (k _), ← C.isUnit_iff]; exact u e⟩
  refine ⟨r', fun e J fin t => ?_⟩
  obtain ⟨_, z, d, hz, eq⟩ := Calc.exists_list C L fin
  choose t1 t2 using fun i => t _ (hz i)
  replace n := fun i => n (Calc.line_notMem (t1 i).line) (t1 i).unr (not_not.2 fun g a b => by simpa [(t1 i).unr g a b] using (t2 i).unr g a b)
  have := (Calc.through h' r.1 r'.2 d t2 n e).kurihara_map (Ideal.Quotient.mk I) .univ
  rw [show (Ideal.Quotient.mk I).comp f'.toRingHom = (Ideal.Quotient.mk I).comp f.toRingHom from RingHom.ext k,
    (Calc.through h r.1 r.2 d t1 n e).kurihara_map, Calc.kurihara_eq r h d t1 n, Calc.kurihara_eq r' h' d t2 n, map_mul, map_mul, k] at this
  rw [eq, eq, ← Ideal.Quotient.eq]
  exact ((u e).map (Ideal.Quotient.mk I)).mul_left_cancel this.symm

theorem Reg.exists_groupRing (r : C.Reg L χ) {Δ : Type} [CommGroup Δ] [Fintype Δ] (hΔ : IsPGroup p Δ) (γ : L.toSubgroup →* Δ)
    (hγ : ∀ g : L.toSubgroup, (g : 𝔾 p) ∈ L' → γ g = 1) (m : C.MovesOn L L' χ) (t : ∀ i, C.Through L χ (w i) ∧ (w i).Split L L') (e J) :
    ∃ a : Δ → C.O, ∀ (ν : Δ →* C.Oˣ) (η : C.UnitValuedFunctions), (∀ g : L.toSubgroup, η g = ν (γ g)) → C.A L (χ * η) w e J = ∑ d, a d * ν d := by
  obtain ⟨T, hT, un⟩ := L'.exists_level
  obtain ⟨b, S, f, h, u, sub, n⟩ := Calc.point r (Calc.ram_hom γ hT.finite fun v a g b _ => hγ _ (un v a b))
    fun v a b => (m v b).resolve_left fun k => a fun g x y => hγ _ (k ⟨x, y⟩)
  obtain ⟨F, F1, F2⟩ := Calc.exists_taut h hΔ γ (Subgroup.isOpen_mono (H₁ := L'.toSubgroup.subgroupOf L) hγ (L'.isOpen.preimage continuous_subtype_val))
    fun v n g a => by_contra fun k => n (sub fun x => k (x g a g.2))
  obtain ⟨_, z, d, hz, eq⟩ := Calc.exists_list C L ((Finset.finite_toSet J).image w)
  have : ∀ i, C.Through L χ (z i) ∧ ∀ g ∈ (z i).D, ∀ h, γ ⟨g, h⟩ = 1 := fun i => by
    obtain ⟨j, -, e⟩ := hz i; rw [← e]; exact ⟨(t j).1, fun g a b => hγ _ ((t j).2 ⟨a, b⟩)⟩
  choose t1 sp using this
  replace n := fun i => n (Calc.line_notMem (t1 i).line) (t1 i).unr (not_not.2 fun g a => sp i g (Place.I_le_D _ a))
  have th := Calc.through h r.1 r.2 d t1 n e
  have fr := fun i => (th.deep i).isFrob
  have lift : ∀ x, IsUnit (f x) → IsUnit (F x) := fun x k => Calc.isUnit_groupRing hΔ (by
    have := F2 1 1 fun _ => rfl
    rw [mul_one] at this
    rwa [(h.unique this).2] at k)
  have tF := th.of_isUnit (f' := F.toRingHom) lift fun i => by
    have a : F (of _ (cl L.toSubgroup S (C.mark L (z i)).φ)) = algebraMap C.O _ (f (of _ (cl L.toSubgroup S (C.mark L (z i)).φ))) := by
      rw [F1 ⟨_, (fr i).1⟩, sp i _ (fr i).mem_D]; rfl
    show F _ = 0
    rw [System.euler, ← Polynomial.aeval_algHom_apply, a, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_algHom_apply]
    exact (congrArg _ (th.root i)).trans (map_zero _)
  obtain ⟨Dn, ku⟩ := tF.exists_isKurihara
  obtain ⟨a, ha⟩ := (lift _ (u e)).dvd (a := Dn .univ)
  refine ⟨a.coeff, fun ν η k => ?_⟩
  let j := MonoidAlgebra.lift C.O C.O Δ ((Units.coeHom _).comp ν)
  have h' := F2 ((Units.coeHom _).comp ν) η fun g => congrArg Units.val (k g)
  have red : ∀ g ∈ L, C.red (η g) = 1 := fun g hg => by
    obtain ⟨n, hn⟩ := hΔ (γ ⟨g, hg⟩)
    apply iterateFrobenius_inj _ p n
    rw [iterateFrobenius_def, k ⟨g, hg⟩, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, hn]; simp
  have r' : C.Reg L (χ * η) := ⟨r.1, r.2.imp fun g k => by simpa [red g k.1] using k, b, S, _, h', fun e => (lift _ (u e)).map j⟩
  have one : ∀ i, ∀ g ∈ (z i).D, g ∈ L → (χ * η) g = χ g := fun i g a b => by simp [k ⟨g, b⟩, sp i g a]
  have := (r'.isKurihara_iff h' d (fun i => ⟨(t1 i).1, (t1 i).2, fun g a b => (one i g (Place.I_le_D _ a) b).trans ((t1 i).unr g a b),
    by rw [one i _ (fr i).mem_D (fr i).1, (t1 i).eq]⟩) n e _).1 (ku.map j.toRingHom) .univ
  rw [ha, map_mul] at this
  rw [A, eq, ← ((lift _ (u e)).map j).mul_left_cancel this]
  simp [j, MonoidAlgebra.lift_apply, Finsupp.sum_fintype]
end Ctx
end ArtinSoluble.G
