import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AnticyclotomicBase.InitialPoints
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AnticyclotomicBase.TameRamifiedCharacters
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Measures
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.LocalRank
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p}

namespace Tm
variable {F M : Subgroup GQ} {C N : ℕ}

theorem los {P Q : ℕ → GQ → Prop} (h : ∀ s : ℕ → GQ, (∀ᶠ m in NatHyperfilter, P m (s m)) → ∀ᶠ m in NatHyperfilter, Q m (s m)) : ∀ᶠ m in NatHyperfilter, ∀ x, P m x → Q m x := by
  by_contra n
  obtain ⟨s, k⟩ := ((Ultrafilter.eventually_not.2 n).mono fun _ => not_forall.1).choice
  obtain ⟨m, a, b⟩ := ((h s (k.mono fun _ => of_not_imp)).and k).exists
  exact b fun _ => a

structure Ok (F M : Subgroup GQ) (C : ℕ) (v : QPlace) (b : GQ → ZMod N) : Prop where
  off : ∀ x ∉ M, b x = 0
  add : ∀ x ∈ M, ∀ y ∈ M, b (x * y) = b x + b y
  cont : ∀ᶠ x in 𝓝 1, b x = 0
  anti : ∀ c ∈ F, c ∉ M → ∀ x ∈ M, c * x * c⁻¹ ∈ M → b (c * x * c⁻¹) = -b x
  unr : ∀ w : QPlace, (∀ s ∈ F, s • v ≠ w) → ∀ x ∈ w.I, b x = 0
  ram : ∃ g ∈ v.I, b g = C

theorem exists_anticyclotomic_ramified_at_one (hM : IsOpen (M : Set GQ)) (le : M ≤ F) (two : M.relIndex F = 2) (hc : ∀ c : GQ, GQ.IsComplexConjugation c → c ∈ F ∧ c ∉ M) :
    ∃ C ≠ 0, ∀ v : QPlace, v.D ≤ M → ∃ b : GQ → ℕ, ∀ N, N ∣ v.char - 1 → Ok (N := N) F M C v fun g => b g := open ComplementsTheory in by
  classical
  obtain ⟨F, _, rfl⟩ := GQ.exists_field (Subgroup.isOpen_mono le hM)
  obtain ⟨k, _, rfl⟩ := GQ.exists_field hM
  have := FrobeniusInertiaGalois₂.nf F
  have := FrobeniusInertiaGalois₂.nf k
  refine ⟨_, mul_ne_zero (NumberField.Units.torsionOrder_ne_zero k) (mul_ne_zero (CFT0.classNo_ne (k := k)) two_ne_zero), fun v sp => ?_⟩
  have : Fact v.char.Prime := ⟨v.char_prime⟩
  have : NeZero (v.char - 1) := ⟨Nat.sub_ne_zero_of_lt v.char_prime.one_lt⟩
  rw [v.D_eq] at sp
  obtain ⟨g, a, I, e, an, un⟩ := CFT0.Tame.exists_anti (k := k) (F := F) le two hc v.isMaximal v.char_mem (inf_le_left.trans sp)
  obtain ⟨b, on, off⟩ : ∃ b : GQ → ℕ, (∀ x m, b x = (a ⟨x, m⟩).toAdd.val) ∧ ∀ x ∉ k.fixingSubgroup, b x = 0 :=
    ⟨fun x => if m : x ∈ k.fixingSubgroup then (a ⟨x, m⟩).toAdd.val else 0, fun _ m => dif_pos m, fun _ m => dif_neg m⟩
  refine ⟨b, fun N d => ?_⟩
  obtain ⟨π, on⟩ : ∃ π : ZMod (v.char - 1) →+* ZMod N, ∀ x m, (b x : ZMod N) = π (a ⟨x, m⟩).toAdd := ⟨ZMod.castHom d _, fun x m => by rw [on x m, ZMod.natCast_val]; rfl⟩
  have z (x) (h : ∀ m, a ⟨x, m⟩ = 1) : (b x : ZMod N) = 0 := by
    by_cases m : x ∈ k.fixingSubgroup
    · rw [on x m, h m]; exact map_zero π
    · simp [off x m]
  refine ⟨fun x n => z x (n · |>.elim), fun x m y m' => ?_, ?_, fun c f n x m m' => ?_,
    fun w h x i => z x fun _ => un w.ideal w.isMaximal (fun s m e => h s m (QPlace.ext e)) _ i, g, I, ?_⟩
  · rw [on x m, on y m', on _ (mul_mem m m'), ← map_add, ← toAdd_mul, ← map_mul]; rfl
  · have := ((IsLocallyConstant.iff_continuous _).2 a.continuous).eventually_eq 1
    rw [nhds_subtype, eventually_comap] at this
    exact this.mono fun x h => z x fun _ => (h _ rfl).trans (map_one a)
  · rw [on _ m, on _ m', an c f n ⟨x, m⟩ ⟨_, m'⟩ rfl, toAdd_inv, map_neg]
  · rw [on _ g.2, e, toAdd_pow, toAdd_ofAdd, nsmul_one, map_natCast]

theorem exists_seq (hM : IsOpen (M : Set GQ)) {n} {v : ℕ → QPlace} {b : ℕ → GQ → ZMod (p ^ n)} (h : ∀ᶠ m in NatHyperfilter, Ok F M C (v m) (b m)) :
    ∃ X : GaloisSeq p, ∀ᶠ m in NatHyperfilter, ∀ g ∈ X.U m, g ∈ M ∧ b m g = 0 := by
  obtain ⟨X, hX⟩ := Cheb.exists_le (Cheb.fixed p M hM)
  obtain ⟨m₀, le⟩ : ∃ m, X.U m ≤ M := Eventually.exists (f := NatHyperfilter.1) (Tm.los fun s k => Cheb.ofSeq_mem_fixed.1 (hX ((X.ofSeq_mem_field s).2 k)))
  obtain ⟨T, -, hT⟩ := X.bdd_ram.choose_spec m₀
  suffices k : ∀ m, ∃ U : Subgroup GQ, U.Normal ∧ IsOpen (U : Set GQ) ∧ U.index ≤ (p ^ n * M.index).factorial ∧
      (∃ T' : Finset ℕ, T'.card ≤ T.card + 1 ∧ ∀ v : QPlace, v.char ∉ T' → v.I ≤ U) ∧
      (∀ g ∈ X.U m₀, ∃ n : ℕ, g ^ p ^ n ∈ U) ∧ (Ok F M C (v m) (b m) → ∀ g ∈ U, g ∈ M ∧ b m g = 0) by
    choose U h1 h2 h3 h4 h5 h6 using k
    exact ⟨⟨U, h1, h2, ⟨_, h3⟩, ⟨_, h4⟩, _, X.isOpen m₀, h5⟩, h.mono h6⟩
  intro m
  by_cases o : Ok F M C (v m) (b m)
  swap; · exact ⟨⊤, inferInstance, isOpen_univ, Subgroup.index_top.trans_le (Nat.factorial_pos _), ⟨∅, by simp⟩, by simp [o]⟩
  let f : M →* Multiplicative (ZMod (p ^ n)) := .mk' (fun g => .ofAdd (b m g)) fun x y => o.add x x.2 y y.2
  let V := f.ker.map M.subtype
  have op : IsOpen (V : Set GQ) := V.isOpen_of_mem_nhds (g := 1) (by filter_upwards [o.cont, hM.mem_nhds M.one_mem] with x a b using ⟨⟨x, b⟩, a, rfl⟩)
  have := V.quotient_finite_of_isOpen op
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨V.normalCore, inferInstance, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (V.normalCore_isClosed (V.isClosed_of_isOpen op)), ?_,
    ⟨insert (v m).char T, Finset.card_insert_le .., fun w n g hg a => ?_⟩, fun g hg => ⟨n, fun a => ?_⟩, fun _ g hg => ?_⟩
  · rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker]
    refine (Subgroup.card_le_card_group _).trans (Nat.card_perm.trans_le (Nat.factorial_le ((Subgroup.index_map_subtype f.ker).trans_le ?_)))
    rw [Subgroup.index_ker]; exact Nat.mul_le_mul_right _ ((Subgroup.card_le_card_group _).trans (Nat.card_zmod _).le)
  · rw [Finset.mem_insert, not_or] at n
    exact ⟨⟨_, le ((X.normal m₀).conj_mem g (hT w n.2 hg) a)⟩, o.unr (a • w) (fun s _ e => n.1 (by simpa [QPlace.char_smul] using congrArg QPlace.char e.symm)) _
      (by simpa [QPlace.mem_I_smul, mul_assoc]), rfl⟩
  · exact ⟨⟨_, le ((X.normal m₀).conj_mem _ hg a)⟩ ^ p ^ n, (map_pow f _ _).trans (Multiplicative.toAdd.injective (by
      rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl)), by simp⟩
  · obtain ⟨g, e, rfl⟩ := V.normalCore_le hg
    exact ⟨g.2, e⟩

theorem deep {v : ℕ → QPlace} (mv : (Place.ofSeq p v).IsMoving) (h : (Place.ofSeq p v).D ≤ epsKer p) (n) : ∀ᶠ m in NatHyperfilter, p ^ n ∣ (v m).char - 1 := by
  choose φ hφ using fun m => (v m).exists_isFrob
  obtain ⟨ζ, pr⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ n)
  have e : cyclotomicCharacter Qb p (toAbsoluteGalois p (ofSeq p φ⁻¹)).toRingEquiv = 1 :=
    h (x := ofSeq p φ⁻¹) (by rw [Place.D_ofSeq]; exact ofSeq_mem_limSub (.of_forall fun m => inv_mem (hφ m).mem_D))
  have : ofSeq p φ⁻¹ ∈ Cheb.fixed p (MulAction.stabilizer GQ ζ) (stabilizer_isOpen_of_isIntegral ζ) :=
    (cyclotomicCharacter.spec p (toAbsoluteGalois p (ofSeq p φ⁻¹)).toRingEquiv ζ pr.pow_eq_one).trans (by
      rw [e, Units.val_one, map_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ pr.pow_eq_one, pow_one])
  filter_upwards [Cheb.ofSeq_mem_fixed.1 this, Cheb.isMoving_iff.1 mv p] with m e lt
  refine pr.dvd_of_pow_eq_one _ (mul_right_cancel₀ (pr.ne_zero (NeZero.ne _)) ?_)
  rw [pow_sub_one_mul (by omega), one_mul, ← (hφ m).inv_apply_root (((Nat.coprime_primes hp.1 (v m).char_prime).2 lt.ne).pow_left n) pr.pow_eq_one]
  exact e

theorem exists_rep (K : LimitField p) (w : Place p) : ∃ h ∈ K, ∃ v, w = h • Place.ofSeq p v := by
  obtain ⟨g, v, rfl⟩ := w.exists_eq_smul_ofSeq
  obtain ⟨s, m⟩ := K.exists_ofSeq g⁻¹
  exact ⟨_, m, fun m => s⁻¹ m • v m, by rw [← Place.ofSeq_smul, smul_smul]; simp⟩

theorem mem_iff {K : LimitField p} (h : IsFixedField K.toSubgroup) {s} : ofSeq p s ∈ K ↔ ∀ᶠ m in NatHyperfilter, s m ∈ K.toSubgroup.comap (ofAbsGaloisRat p) :=
  (FixedSeq.ofAbsGaloisRat_mem h).symm.trans (Cheb.ofSeq_mem_fixed (hN := FixedSeq.isOpen_comap h))
end Tm

theorem exists_anti {F : LimitField p} (le : D.F ≤ F) {w : Place p} (mv : w.IsMoving) (sp : w.D ≤ D.Γ) :
    ∃ γ, IsAnti D F (w.prime F) γ ∧ Continuous γ ∧ (∀ u ∉ w.prime F, ∀ g ∈ F ⊓ D.E.E, g ∈ u.I → γ g = 0) ∧ ∀ τ, w.IsTau D.K.G τ → γ τ ≠ 0 := by
  let k := F ⊓ D.E.E
  have lk : D.L₀ ≤ k := le_inf (fun _ m => le (D.galois.le m)) D.L₀_le_E
  have fk : IsFixedField k.toSubgroup := fun g h => lk (D.fixed g h)
  have fF : IsFixedField F.toSubgroup := fun g h => (fk g h).1
  have cF : complexConjugation p ∈ F := le D.c_mem
  have cE : complexConjugation p ∉ D.E.E := by simpa using D.E.complex 1
  obtain ⟨C, ne, H⟩ := Tm.exists_anticyclotomic_ramified_at_one (F := F.toSubgroup.comap (ofAbsGaloisRat p)) (FixedSeq.isOpen_comap fk) (fun _ m => m.1)
    (Subgroup.relIndex_eq_two_iff.2 ⟨Qb.conj, cF, fun b m => by
      show Xor' (ofAbsGaloisRat p (b * _) ∈ F ∧ ofAbsGaloisRat p (b * _) ∈ D.E.E.toSubgroup) (_ ∈ F ∧ ofAbsGaloisRat p b ∈ D.E.E.toSubgroup)
      have m : ofAbsGaloisRat p b ∈ F := m
      rw [map_mul, ← complexConjugation, Subgroup.mul_mem_iff_of_index_two D.E.index_eq]
      simp [m, mul_mem m cF, cE, Xor', em']⟩)
    fun c h => by
      obtain ⟨s, rfl⟩ := ArtinSoluble.R.Setting.Aux.isComplexConjugation_iff.1 h
      simp only [Subgroup.mem_comap, map_mul, map_inv]
      exact ⟨le (D.real _), fun m => D.E.complex _ m.2⟩
  obtain ⟨h, hk, v, rfl⟩ := Tm.exists_rep k w
  have sp' {x} (m : x ∈ (Place.ofSeq p v).D) : x ∈ k ∧ x ∈ epsKer p := by
    obtain ⟨a, b⟩ := sp (x := h * x * h⁻¹) (by simpa [Place.mem_D_smul, mul_assoc])
    exact ⟨(mul_mem_cancel_left hk).1 ((mul_mem_cancel_right (inv_mem hk)).1 (lk a)), by simpa [epsKer] using b⟩
  choose! b H using H
  have ok (n) := ((Tm.los fun s m => (Tm.mem_iff fk).1 (sp' (by rw [Place.D_ofSeq]; exact ofSeq_mem_limSub m)).1 :
    ∀ᶠ m in NatHyperfilter, ∀ x ∈ (v m).D, x ∈ k.toSubgroup.comap (ofAbsGaloisRat p)).and
    (Tm.deep (v := v) (by simpa [Place.IsMoving, Place.IsFixed] using mv) (fun _ m => (sp' m).2) n)).mono fun m a => H (v m) a.1 _ a.2
  have lc (n) : IsLocallyConstant (PadicInt.toZModPow (p := p) n) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    filter_upwards [Metric.closedBall_mem_nhds x (zpow_pos (Nat.cast_pos.2 hp.1.pos) (-n : ℤ))] with y d
    rwa [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
  obtain ⟨c, e⟩ := limFun_spec (p := p) (fun m g => (b (v m) g : ℤ_[p])) (fun n => PadicInt.toZModPow n) lc (fun _ _ => PadicInt.ext_of_toZModPow.1) fun n => by
    obtain ⟨X, hX⟩ := Tm.exists_seq (FixedSeq.isOpen_comap fk) (ok n)
    refine ⟨X, (hX.and (ok n)).mono fun m ⟨u, o⟩ x y mem => ?_⟩
    obtain ⟨a, z⟩ := u _ mem
    simp only [map_natCast]
    by_cases hx : x ∈ k.toSubgroup.comap (ofAbsGaloisRat p)
    · simpa only [mul_inv_cancel_left, z, add_zero] using (o.add x hx _ a).symm
    · exact (o.off x hx).trans (o.off y fun m => hx (inv_mem_iff.1 ((mul_mem_cancel_right m).1 a))).symm
  generalize limFun p (fun m g => (b (v m) g : ℤ_[p])) = γ at c e
  replace e (s n) : ∀ᶠ m in NatHyperfilter, (γ (ofSeq p s)).toZModPow n = b (v m) (s m) := by
    rw [e]; exact (eventually_apply_ultralimit (lc n) _).mono fun m h => h.symm.trans (map_natCast ..)
  have dense {f g : 𝔾 p → ℤ_[p]} (cf : Continuous f) (cg : Continuous g) (h : ∀ s, ofSeq p s ∈ k → f (ofSeq p s) = g (ofSeq p s)) (x) : x ∈ k → f x = g x :=
    (denseRange_ofSeq p).induction_on x (isClosed_imp k.isOpen (isClosed_eq cf cg)) h
  have ext {x y : ℤ_[p]} (h : ∀ n, ∀ᶠ _ in NatHyperfilter.1, x.toZModPow n = y.toZModPow n) : x = y := PadicInt.ext_of_toZModPow.1 fun n => eventually_const.1 (h n)
  have add (x) (hx : x ∈ k) (y) (hy : y ∈ k) : γ (x * y) = γ x + γ y := by
    refine dense (f := fun x => γ (x * y)) (g := (γ · + γ y)) (by fun_prop) (by fun_prop) (fun s hs => ?_) x hx
    refine dense (f := fun y => γ (ofSeq p s * y)) (g := (γ (ofSeq p s) + γ ·)) (by fun_prop) (by fun_prop) (fun t ht => ext fun n => ?_) y hy
    filter_upwards [ok n, e s n, e t n, e (s * t) n, (Tm.mem_iff fk).1 hs, (Tm.mem_iff fk).1 ht] with m o e₁ e₂ e₃ a b
    rw [← map_mul, map_add, e₁, e₂, e₃]; exact o.add _ a _ b
  have cj {a x} (ha : a ∈ k) (hx : x ∈ k) : γ (a * x * a⁻¹) = γ x := by
    have := add _ (mul_mem (mul_mem ha hx) (inv_mem ha)) a ha
    rw [inv_mul_cancel_right, add a ha x hx] at this; linear_combination -this
  have unr (u) (n : u ∉ (h • Place.ofSeq p v).prime F) (g) (hg : g ∈ k) (I : g ∈ u.I) : γ g = 0 := by
    obtain ⟨a, ha, u, rfl⟩ := Tm.exists_rep k u
    have ap : ∀ᶠ m in NatHyperfilter, ∀ s, s ∈ F.toSubgroup.comap (ofAbsGaloisRat p) → s • v m ≠ u m := Tm.los fun s m => Ultrafilter.eventually_not.2 fun e =>
      n ⟨a * ofSeq p s * h⁻¹, mul_mem (mul_mem ha.1 ((Tm.mem_iff fF).2 m)) (inv_mem hk.1), by
        rw [mul_smul, inv_smul_smul, mul_smul, Place.ofSeq_smul, Place.ofSeq_congr e]⟩
    rw [Place.mem_I_smul, Place.I_ofSeq] at I
    rw [← cj (inv_mem ha) hg, inv_inv]
    refine limSub_subset (C := {x | γ x = 0}) (isClosed_eq c continuous_const) (fun s I => ext fun n => ?_) I
    filter_upwards [ok n, e s n, ap] with m o e ap
    rw [e, map_zero]; exact o.unr _ ap _ (I m)
  refine ⟨γ, ⟨add, c.continuousOn, dense (by fun_prop) c.neg fun s hs => ext fun n => ?_, fun u n => unr u fun m => n (.inr m)⟩, c, unr, fun τ t z => ?_⟩
  · have eq : complexConjugation p * ofSeq p s * (complexConjugation p)⁻¹ = ofSeq p ((fun _ => Qb.conj) * s * (fun _ => Qb.conj)⁻¹) := by rw [map_mul, map_mul, map_inv]; rfl
    have m : complexConjugation p * ofSeq p s * (complexConjugation p)⁻¹ ∈ k :=
      ⟨F.mul_mem (F.mul_mem cF hs.1) (F.inv_mem cF), (Subgroup.normal_of_index_eq_two D.E.index_eq).conj_mem _ hs.2 _⟩
    rw [eq] at m ⊢
    filter_upwards [ok n, e s n, e ((fun _ => Qb.conj) * s * (fun _ => Qb.conj)⁻¹) n, (Tm.mem_iff fk).1 hs, (Tm.mem_iff fk).1 m] with m o e₁ e₂ a b
    rw [map_neg, e₁, e₂]; exact o.anti Qb.conj cF (fun m => cE m.2) _ a b
  · obtain ⟨s, hs⟩ := ((ok C).mono fun _ o => o.ram).choice
    have I : ofSeq p s ∈ (Place.ofSeq p v).I := by rw [Place.I_ofSeq]; exact ofSeq_mem_limSub (hs.mono fun _ => And.left)
    have I' : h * ofSeq p s * h⁻¹ ∈ (h • Place.ofSeq p v).I := by simpa [Place.mem_I_smul, mul_assoc]
    let f : k.toSubgroup →* Multiplicative ℤ_[p] := .mk' (fun g => .ofAdd (γ g)) fun x y => add x x.2 y y.2
    obtain ⟨x, (z : γ x = 0), (ex : x.1 = _)⟩ := t.I_le mv (H := f.ker.map k.toSubgroup.subtype)
      (k.isClosed.isClosedMap_subtype_val {x | γ x = 0} (isClosed_eq (by fun_prop) continuous_const))
      ⟨⟨τ, lk (sp (Place.I_le_D _ t.1.1)).1⟩, z, rfl⟩ ⟨I', D.Γ_le_K (sp (Place.I_le_D _ I'))⟩
    rw [ex, cj hk (sp' (Place.I_le_D _ I)).1] at z
    obtain ⟨m, a, -, b⟩ := ((e s C).and hs).exists
    have := (a.trans b).symm
    rw [z, map_zero, ZMod.natCast_eq_zero_iff] at this
    exact ne (Nat.eq_zero_of_dvd_of_lt this (Nat.lt_pow_self hp.1.one_lt))

theorem Seeds.exists_anticyclotomic_tau_ne_zero (s : Seeds D) {v} (m : v ∈ s.S.primes) (t : ¬ Gal.Wild v) : ∃ γ, IsAnti D s.F' (v.place.prime s.F') γ ∧ γ (Gal.tau v) ≠ 0 := by
  have a := (s.level.mem v.place (by simpa [Fld.Lev.primes] using m)).resolve_left t
  obtain ⟨γ, h, -, -, ne⟩ := exists_anti s.galois.le (D.all.moving _ a) (D.all.split _ a)
  exact ⟨γ, h, ne _ (Gal.isTau_tau t).1⟩

end ArtinAllFields.EF.LocalAtP
