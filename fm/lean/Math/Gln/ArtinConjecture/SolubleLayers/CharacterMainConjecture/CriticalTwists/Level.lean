import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Main

noncomputable section
namespace ArtinSoluble.C.Crit
open Mix Wt0 Iwasawa System Filter Topology Lines
open Z (Twist Coords)
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {fr : Frame t K} {z : P.Roots p} {k : GQ → ℤ} {χ : Twist K} {σ : Type} [Fintype σ]
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W]
  {fr' : Frame t.bar K} {u u' : (GQ → ℤ) → ℂ_[p]} {T₀ T₀' : Set (Place p)}

theorem exists_seq (K : LimitField p) (w : Place p) : ∃ v, Place.ofSeq p v ∈ w.prime K ∧ True := by simpa using Z.exists_ofSeq_mem_prime K w

theorem etale_union (hS : IsLevel K S) (le : S ⊆ T) : etale t S ∪ T \ S = etale t T := Set.ext fun v => by
  have a : v ∈ above p t.conn → v ∈ S := fun h => hS.pPlaces_subset (conn_subset h)
  have b := @le v
  simp only [Set.mem_union, Set.mem_diff]; clear * - a b; tauto

section
variable {u₀ : 𝕌 p} {F Δ : ∀ T, fr.Form T W} {d : ∀ T, Iwasawa W (Cl K.toSubgroup T)}

theorem ascend (E : Setup S W fr u₀) (hΔ : AllXi Δ) (hF : IsZ S u₀ F d) (hT : IsLevel K T) (k : S ⊆ T) (h : IsPt T χ) (fin : IsOfFinOrder χ)
    (hw : w ∉ T) (nd : ¬ w.IsDeep K) (e : HasEq True χ (F T) (d T • Δ T)) :
    HasEq True χ (F (T ∪ w.prime K)) (d (T ∪ w.prime K) • Δ (T ∪ w.prime K)) := by
  have hU := hT.union (w.isPrimeSet_prime K)
  have le : T ⊆ T ∪ w.prime K := Set.subset_union_left
  have := zpFinite hT
  have := zpFinite hU
  obtain ⟨φ, hφ⟩ := w.exists_isFrob K
  obtain ⟨u, hu, e1⟩ := hF.normed T hT k w hw ⟨φ, hφ.mem⟩ hφ
  obtain ⟨v, hv, e2⟩ := hΔ.normed E.H E.le E.wide T hT k w hw ⟨φ, hφ.mem⟩ hφ
  obtain ⟨r, rfl⟩ := hv.dvd (a := u)
  obtain ⟨μ, m, un, root⟩ := e
  obtain ⟨ν, eν, -, mν⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := (lower K.toSubgroup W le).toRingHom)
    (Polynomial.map_surjective _ (lower_surjective hU hT le) _) ((Polynomial.monic_scaleRoots_iff r).2 (m.map (.id _)))
  have : IsLocalHom (lower K.toSubgroup W le).toRingHom := local_push _
  obtain ⟨𝔽, _, tw, b, G⟩ := E.gen hU (k.trans le) (pt_mono h le) fin
  have h1 := hF.form _ hU (k.trans le)
  have h2 := isForm_smul (E.form hΔ hU (k.trans le)) (d _)
  refine ⟨ν, mν, fun _ => this.1 _ ?_, G.root h1 h2 (G.hm_tw_eq_zero_of_forall (x := 1) h1 h2 (by simp) fun ψ c a br _ => ?_)⟩
  · rw [← Polynomial.coeff_map, eν, Polynomial.map_id, Polynomial.coeff_scaleRoots]; exact (un trivial).mul ((isUnit_of_mul_isUnit_right hu).pow _)
  have eq : ∀ g, IsOfFinOrder (toCl _ T g) → ψ g = χ g := fun g f => br.eq g (by
    obtain ⟨n, n0, f⟩ := f.exists_pow_eq_one
    let π := Cl.map (le_refl K.toSubgroup) (Set.diff_subset (s := T ∪ w.prime K) (t := w.prime K))
    have : Finite π.toMonoidHom.ker := finite_ker hU (fun e => hw (hT.pPlaces_subset e)) nd
    exact .of_pow (π.toMonoidHom.ker.subtype.isOfFinOrder (isOfFinOrder_of_finite ⟨toCl _ _ g ^ n, by
      simpa [π] using congrArg (Cl.map le_rfl (show (T ∪ w.prime K) \ w.prime K ⊆ T from fun _ h => h.1.resolve_right h.2)) f⟩)) n0.ne')
  have a' : Fin0 T fr ψ c := ⟨⟨fun v hv g hg => (eq g (by simp [Z.unrOut_toCl v hv g hg])).trans (h.unr v hv g hg), a.pro⟩, a.fin, a.sen⟩
  have s := fun x y => hm_scaleRoots (f := (ev T W ψ).toRingHom) (x := x) (y := y) mν (lower K.toSubgroup W le).toRingHom 1
  simp only [Polynomial.scaleRoots_one, map_one, one_mul, eν, hm_scaleRoots m, RingHom.comp_id] at s
  rw [← show (ev T W ψ).toRingHom.comp (lower K.toSubgroup W le).toRingHom = _ from congrArg AlgHom.toRingHom (ev_comp a'.toIsPt hT hU le), ← s, e1 ψ c a']
  refine .trans (congrArg _ ?_) (homogenization_mul_mul.trans (mul_eq_zero_of_right _ (root _ ψ c ⟨a'.toIsPt, eq⟩ (G.bk a).toBK)))
  rw [Wt0.val_smul, Wt0.val_smul, e2 ψ c a', ← Wt0.ev_lower a'.toIsPt hT hU le, hF.low]
  simp only [map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; ring

theorem hasEq (I : Imports W fr z u T₀) (I' : Imports W fr' z u' T₀') (wide : Wide t K T₀) (hΔ : AllXi Δ) (hF : IsZ T₀ (algebraMap ℂ_[p] _ (u 0)) F d)
    (hT : IsLevel K T) (k : T₀ ⊆ T) (h : IsPt T χ) (fin : IsOfFinOrder χ) : HasEq True χ (F T) (d T • Δ T) := by
  let J := {w | w ∉ T₀ ∧ ¬ w.IsDeep K ∧ TrivOn (up χ) w.I}
  have st : IsStable K J := fun g hg w ⟨a, b, c⟩ => ⟨fun e => a (by simpa using wide.level.stable _ (inv_mem hg) _ e),
    fun e => b (by simpa using e.smul (inv_mem hg)), fun x hx => by simpa using c (⟨g, hg⟩⁻¹ * x * ⟨g, hg⟩) (Place.mem_I_smul.1 hx)⟩
  have k0 : T₀ ⊆ T \ J := fun w h => ⟨k h, fun e => e.1 h⟩
  have hS : IsLevel K (T \ J) := ⟨hT.toIsPrimeSet.diff st, wide.level.pPlaces_subset.trans k0⟩
  have pt : IsPt (T \ J) χ := ⟨fun w hw g hg => by
    by_cases c : w ∈ J
    exacts [up_one.1 (congrArg Units.val (c.2.2 g hg)), h.unr w (fun e => hw ⟨e, c⟩) g hg], h.pro⟩
  have wS := wide_mono wide hS k0
  have E := I.setup wS k0
  obtain ⟨U, a, wU, dU, cr⟩ := E.H.cross W I.le hS
  obtain rfl := I.C8_4 I' wS k0 cr wU.level dU
  have := MixedFunctionalEquation.induct (fun U => T \ J ⊆ U ∧ HasEq True χ (F U) (d U • Δ U)) (Q := fun _ => True) hS.toIsPrimeSet (hT.toIsPrimeSet.diff hS.stable)
    (fun w _ => exists_seq K w) ⟨le_rfl, E.C9_3 hΔ cr wU.level dU (hF.mono k0) pt fin fun w hw n e => hw.1.2 ⟨fun a => n (I.zeta.deep w ⟨a, hw.2⟩), n, e⟩⟩
    fun U v hU _ m n _ e => ⟨e.1.trans Set.subset_union_left, ascend E hΔ (hF.mono k0) ⟨hU, hS.pPlaces_subset.trans e.1⟩ e.1 (pt_mono pt e.1) fin n
      (fun a => m.2 ⟨m.1, fun b => b.2.1 a⟩) e.2⟩
  rw [Set.union_diff_cancel Set.diff_subset] at this
  exact this.2

end

theorem rebase (ht : t.Good) (hK : t.Over K) (hT : IsLevel K T) {Z x x'} (hZ : IsStable K Z) (hx : x ∈ Z) (hx' : x' ∈ Z) {Δ Δ' : fr.Form T W}
    (h : Gal.IsGal (Iwasawa W (Cl K.toSubgroup T)) (.ofChar (universalChar W K.toSubgroup T)) U Z x Δ)
    (h' : Gal.IsGal (Iwasawa W (Cl K.toSubgroup T)) (.ofChar (universalChar W K.toSubgroup T)) U Z x' Δ') :
    ∃ v, IsUnit v ∧ ∀ I χ c, IsPt T χ → fr.BK I χ c → val Δ' χ c = ev T W χ v * val Δ χ c := by
  have := zpFinite hT
  obtain ⟨v, H⟩ := GaloisFormGerms.compare p h h' (.refl _)
  refine ⟨v, v.isUnit, fun I χ c pt bk => ?_⟩
  have := H (𝕌 p) (ev T W χ).toRingHom c c (fun _ => 1) fun M _ _ _ _ hM b hb i => by
    have e : ∀ g : K.toSubgroup, b (x', g • x') () = b (x, g • x) () + emb ((χ g).1 - 1) • b (x, x') () := fun g => by
      have := congrFun ((IsSymbol.add hb x hx (g • x) (hZ g g.2 x hx) (g • x') (hZ g g.2 x' hx')).trans
        (IsSymbol.add hb x hx x' hx' (g • x') (hZ g g.2 x' hx')).symm) ()
      rw [Pi.add_apply, Pi.add_apply, GaloisFormGerms.sym_equiv hb, hM _ (emb (χ g).1) (by simp [pt.ev_of hT, up])] at this
      rw [map_sub, map_one, sub_smul, one_smul, add_sub, this, add_sub_cancel_left]
    have z := congrArg (· • b (x, x') ()) (bk.kill i (fun g => (χ (inK _ g)).1 - 1) ((Loc.cut B.odd ht hK bk i).2 ⟨1, by simp [P.ofChar, P.twist, Frame.loc]⟩))
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_smul, smul_assoc, Function.comp, zero_smul] at z
    simp only [e, Finsupp.linearCombination_apply, Finsupp.sum, smul_add, Finset.sum_add_distrib, Equiv.refl_symm, Equiv.refl_apply, z, add_zero, one_smul]
  rwa [GaloisFormGerms.ap_eq, GaloisFormGerms.ap_eq, Finset.prod_const_one, mul_one] at this

variable (W fr z u χ T) in
def CritEq : Prop := ∀ Δ : fr.Form T W, fr.IsXi Δ → ∃ (μ : Polynomial _) (x : _), μ.Monic ∧ IsUnit (μ.coeff 0) ∧ ev T W χ x ≠ 0 ∧
  ∀ ψ k c v, OnBranch T χ ψ → t.Crit k → k 1 + k Qb.conj ≠ 0 → fr.IsStar z ψ c → fr.BK .univ ψ c → HasVal t T k ψ t.conn v → ev T W ψ x ≠ 0 →
    hm (ev T W ψ).toRingHom μ (algebraMap ℂ_[p] _ (u k / ∏ i, ((-k (embOf fr i)).toNat.factorial : ℂ_[p])) * v) (val Δ ψ c) = 0

theorem HasVal.norm (ht : t.Good) (fixed : IsFixedField K.toSubgroup) (hT : IsLevel K T) {v} (hv : Place.ofSeq p v ∉ T) :
    ∃ φ : K.toSubgroup, (Place.ofSeq p v).IsFrob K φ ∧ ∀ k χ y, t.Crit k → HasVal t T k χ t.conn y →
      HasVal t (T ∪ (Place.ofSeq p v).prime K) k χ t.conn ((1 - up χ φ) * y) := by
  obtain ⟨φ, φ1, hφ⟩ := (MixedFunctionalEquation.fieldSeq fixed).exists_frob v
  have add := MixedFunctionalEquation.sq_add fixed hT.1 v
  refine ⟨⟨_, hφ.mem⟩, hφ, fun k χ y crit ⟨X, al, lv, lim⟩ => ⟨X, al, ?_, ?_⟩⟩
  · filter_upwards [lv, add] with m h e using { h with unr := fun w n => h.unr w fun a => n (e.ge (.inl a)) }
  have := (Ultra.hasLim_const_iff.2 ((al.lim φ hφ.mem).const_sub 1)).mul lim
  rw [map_sub, map_one] at this
  refine this.congr ?_
  filter_upwards [lv, add, φ1, al.alg, MixedFunctionalEquation.sq_lev fixed hT, ((MixedFunctionalEquation.sq_spec hT.1).not_mem v).1 hv] with m h e f a l n
  rw [e, ht.val_norm a crit l h (fun w c => by obtain ⟨g, -, rfl⟩ := (B.placesOf_eq _).le (show w ∈ t.conn from c); exact l.above _ (by simp)) n f]

theorem CritEq.down (ht : t.Good) (hK : t.Over K) (fixed : IsFixedField K.toSubgroup) (hT : IsLevel K T) (pt : IsPt T χ) {v} (hw : Place.ofSeq p v ∉ T)
    (n : ¬ TrivOn (up χ) (Place.ofSeq p v).D) (H : CritEq (T ∪ (Place.ofSeq p v).prime K) fr z χ W u) : CritEq T fr z χ W u := by
  obtain ⟨φ, hφ, nm⟩ := HasVal.norm ht fixed hT hw
  generalize Place.ofSeq p v = w at *
  rintro Δ ⟨y, hy, h⟩
  have hU := hT.union (w.isPrimeSet_prime K)
  have le : T ⊆ T ∪ w.prime K := Set.subset_union_left
  have := zpFinite hT
  have := zpFinite hU
  obtain ⟨Δ', xi⟩ := fr.exists_isXi W B.odd ht hK hU ⟨y, .inl hy.1, hy.2⟩
  obtain ⟨μ, x, m, un, x0, H⟩ := H Δ' xi
  obtain ⟨y', hy', h'⟩ := xi
  have st := (Mix.primeSet_etale ht hK hU).stable
  let j := (lower K.toSubgroup W le).toRingHom
  have : IsLocalHom j := local_push _
  have a := h.level hT.stable hU.stable (Mix.primeSet_etale ht hK hT).stable (fun _ h => h.1) le hy (isRep_universalChar W hT)
    (v := fun _ : Unit => w) ⟨fun _ => ⟨.inr ⟨1, one_mem _, one_smul _ _⟩, hw⟩, fun v k => ⟨(), k.1.resolve_left k.2⟩, by simp⟩ fun _ => hφ
  have b := h'.map hU.toIsPrimeSet st (isRep_universalChar W hU) j j fun _ => rfl
  rw [show (MatRep.ofChar (universalChar W K.toSubgroup _)).map j = .ofChar (universalChar W K.toSubgroup T) from
    MonoidHom.ext fun g => Matrix.ext fun _ _ => by simp [j]] at b
  rw [etale_union hT le] at a
  obtain ⟨r, hr, e⟩ := rebase ht hK hT st ⟨.inl hy.1, hy.2⟩ hy' a b
  refine ⟨(μ.map j).scaleRoots r, lower K.toSubgroup W le x * (1 - of W (toCl _ T φ)), (Polynomial.monic_scaleRoots_iff _).2 (m.map _), ?_, ?_,
    fun ψ k c v br cr wt star bk hv ne => ?_⟩
  · rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_map]; exact (un.map _).mul (hr.pow _)
  · rw [map_mul, Wt0.ev_lower pt hT hU]
    exact mul_ne_zero x0 (euler_ne pt hT fun e => n fun g hg => Units.ext (up_one.2
      ((Subgroup.mem_map_iff_mem K.toSubgroup.subtype_injective).1 (hφ.D_le (H := χ.toMonoidHom.ker.map K.toSubgroup.subtype)
        (K.isClosed.isClosedMap_subtype_val _ (isClosed_eq χ.continuous continuous_const))
        (fun x hx => ⟨⟨x, hx.2⟩, pt.unr w hw _ hx.1, rfl⟩) ⟨_, e, rfl⟩ ⟨hg, g.2⟩))))
  have q := br.toIsPt
  rw [map_mul, Wt0.ev_lower q hT hU, mul_ne_zero_iff, map_sub, map_one, q.ev_of hT] at ne
  replace H := H ψ k c _ (branch_mono br le) cr wt star bk (nm k ψ v cr hv) ne.1
  replace e : val Δ' ψ c = ev T W ψ r * ((1 - up ψ φ) * val Δ ψ c) := by
    simpa [val, Function.comp_def, j, Wt0.ev_lower q hT hU, q.ev_of hT, Gal.app_mul] using e _ ψ c q bk
  rw [e, mul_left_comm, mul_left_comm (ev T W ψ r), homogenization_mul_mul] at H
  rw [hm_scaleRoots m, show (ev T W ψ).toRingHom.comp j = _ from congrArg AlgHom.toRingHom (ev_comp q hT hU le)]
  exact (mul_eq_zero.1 H).resolve_left (pow_ne_zero _ ne.2)

theorem critEq (I : Imports W fr z u T₀) (I' : Imports W fr' z u' T₀') (wide : Wide t K T₀) (avoid : ∀ w ∈ T₀ \ pPlaces p, ¬ TrivOn (up χ) w.D)
    {a b : Fin fr.n → K.toSubgroup} (loc : ∀ i, ↑(a i) ∈ (fr.place i).D ∧ ↑(b i) ∈ (fr.place i).D)
    (nd : ∀ i, χ (a i) ≠ 1 ∧ (up χ (b i) : 𝕌 p) ≠ Z.ofZp p (eps p (b i))) (hT : IsLevel K T) (pt : IsPt T χ) : CritEq T fr z χ W u := by
  refine (MixedFunctionalEquation.induct (fun U => T ⊆ U ∧ (CritEq U fr z χ W u → CritEq T fr z χ W u)) (Q := fun _ => True) hT.toIsPrimeSet wide.level.toIsPrimeSet
    (fun w _ => exists_seq K w) ⟨le_rfl, id⟩ fun U v hU _ m n _ e => ⟨e.1.trans Set.subset_union_left, fun h => e.2
      (h.down I.good I.le I.fixed ⟨hU, hT.pPlaces_subset.trans e.1⟩ (pt_mono pt e.1) n (avoid _ ⟨m, fun a => n (e.1 (hT.pPlaces_subset a))⟩))⟩).2 ?_
  have hS := hT.union wide.level.toIsPrimeSet
  replace pt := pt_mono pt (Set.subset_union_left (t := T₀))
  have le : T₀ ⊆ T ∪ T₀ := Set.subset_union_right
  generalize T ∪ T₀ = S at *
  intro Δ xi
  obtain ⟨Δ, hΔ, rfl⟩ : ∃ Δ' : ∀ T, fr.Form T W, AllXi Δ' ∧ Δ' S = Δ := by
    classical
    choose! Δ' hΔ using fun T => fr.exists_isXi (T := T) W I.odd I.good I.le
    refine ⟨Function.update Δ' S Δ, fun T a b => ?_, by simp⟩
    obtain rfl | n := eq_or_ne T S
    exacts [by simpa, by simpa [n] using hΔ T a b]
  obtain ⟨N, -, hF⟩ := I.zeta.ex a b loc
  choose! F hF using hF
  obtain ⟨χ₀, h₀, fin, b0⟩ := exists_fin_branch hS pt
  obtain ⟨μ, m, un, root⟩ := hasEq I I' wide hΔ (I.isZ wide loc hF) hS le h₀ fin
  refine ⟨μ, fr.den W a b S, m, un trivial, ?_, fun ψ k c v br cr wt star bk ⟨X, al, lv, lim⟩ ne => ?_⟩
  · simp only [Frame.den, map_prod, Finset.prod_ne_zero_iff, map_mul, map_sub, map_one, AlgHom.commutes, Coef.zp, pt.ev_of hS, mul_ne_zero_iff, sub_ne_zero]
    exact fun i _ => ⟨mt up_one.1 (nd i).1, (nd i).2⟩
  have e := (hF S hS le).val ψ k _ X c br.toIsPt cr (al.isAlgSeq hS lv) star (by simp [ne]) (absurd · wt)
  simp only [mul_div_right_comm (u k)] at e
  rw [((Ultra.hasLim_const_iff.2 tendsto_const_nhds).mul lim).unique e]
  refine (mul_eq_zero.1 (homogenization_mul_mul.symm.trans (.trans (congrArg₂ _ ?_ ?_)
    (show hm (ev S W ψ).toRingHom μ _ _ = 0 from root _ ψ c ⟨br.toIsPt, fun g h => (br.eq g h).trans (b0.eq g h)⟩ bk)))).resolve_left (pow_ne_zero _ (pow_ne_zero (N + 1) ne))
  · rw [Wt0.val_smul, map_pow, pow_succ', mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ ne)]
  · rw [Wt0.val_smul, map_pow]

end ArtinSoluble.C.Crit
