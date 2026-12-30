import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.GaloisForms.SquareModel
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms
noncomputable section
set_option synthInstance.maxSize 1000
namespace ArtinSoluble.C.Gal.Koszul₄
open ArtinSoluble.Lines
section
open DiscreteCohomology Dual Function
variable {p : ℕ} [Fact p.Prime] {d : ℕ} {K : LimitField p} {S Z : Set (Place p)} {ι M N C : Type} [Fintype ι]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup C] {Q : ι → Marked p} {σ : Representation ℤ K.toSubgroup M}
  {θ : Representation ℤ K.toSubgroup N} {z : Place p}

theorem relaxed (h : Defect K S Z z d) (Q : ι → Marked p) : Defect K (S ∪ primes K Q) Z z d :=
  { h with level := h.level.union (isPrimeSet_primes K Q), subset := h.subset.trans Set.subset_union_left }

theorem primeSet (h : Defect K S Z z d) : IsPrimeSet K Z := ⟨h.stable, h.level.finite.subset (Set.image_mono h.subset)⟩

theorem counts (h : Defect K S Z z d) {H : Subgroup K.toSubgroup} (hI : inertiaOff K.toSubgroup S ⊆ H) :
    Model.Counts H (Model.epsOn K.toSubgroup) (.symbol (inertiaOff K.toSubgroup S) Z) (.symbol (inertiaOff K.toSubgroup S) (S \ Z))
      (K.toSubgroup.index / 2 - d) (d + (K.toSubgroup.index / 2 - d)) := by
  obtain ⟨ne, _, _, v, hv, e⟩ := h.exists_reps
  convert Model.counts_H1 h.complex h.level hI h.stable h.subset ⟨z, h.mem⟩ ne hv using 1 <;> omega

theorem card_symbols' (hb : Defect K S Z z d) {n : ℕ} {B : M →+ N →+ ZMod (p ^ n)} (hB : IsDual σ θ B)
    (hu : ∀ g ∈ inertiaOff K.toSubgroup S, ∀ x, σ g x = x) :
    Nat.card (symbols ℤ σ (inertiaOff K S) Z) = Nat.card (symbols ℤ θ (inertiaOff K S) (S \ Z)) * Nat.card M ^ d := by
  let U : OpenNormalSubgroup K.toSubgroup := ⟨⟨_, isOpen_ker hB.left⟩, MonoidHom.normal_ker _⟩ ⊓
    ⟨⟨(Model.epsMod (Model.epsOn K.toSubgroup) n).ker,
      (isOpen_discrete {1}).preimage (Model.continuous_epsMod Model.continuous_epsOn n)⟩, MonoidHom.normal_ker _⟩
  have hI : inertiaOff K.toSubgroup S ⊆ U.toSubgroup := fun g hg => ⟨LinearMap.ext (hu g hg), by
    obtain ⟨w, hw, hg⟩ := hg
    change PadicInt.toZModPow n (eps p g : ℤ_[p]) = 1
    simp [Place.eps_eq_one_of_mem_I (fun a => hw (hb.level.pPlaces_subset a)) hg]⟩
  have e : ∀ g x y, B (σ g x) (θ g y) = Model.epsMod (Model.epsOn K.toSubgroup) n g * B x y :=
    fun g x y => (hB.equiv g x y).trans (pmul_zmod _ _)
  have t : ∀ a : ZMod (p ^ n), p ^ n • a = 0 := fun a => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have u : ∀ g ∈ U, ∀ x, σ g x = x := fun g hg => LinearMap.congr_fun (show σ g = 1 from hg.1)
  have := hB.left.finite
  have c := (counts hb hI).card ⟨n, U, le_rfl⟩ M N σ θ B ⟨fun _ hg => hg.2,
    ⟨this, fun x => hB.sepLeft _ fun y => by rw [map_nsmul]; exact t _, u⟩,
    ⟨hB.right.finite, fun y => hB.sepRight _ fun x => by rw [map_nsmul]; exact t _,
      fun g hg y => sub_eq_zero.1 (hB.sepRight _ fun x => by
        simpa [u g hg, show Model.epsMod (Model.epsOn K.toSubgroup) n g = 1 from hg.2, sub_eq_zero] using e g x y)⟩,
    e, hB.sepLeft, hB.sepRight⟩
  simp only [Net.Eqns.sol_symbol] at c
  rw [pow_add, ← mul_assoc] at c
  exact Nat.eq_of_mul_eq_mul_right (pow_pos Nat.card_pos _) c

theorem finite_symbols' (hb : Defect K S Z z d) (hσ : IsFin p σ) (hu : ∀ g ∈ inertiaOff K.toSubgroup S, ∀ x, σ g x = x) :
    Finite (symbols ℤ σ (inertiaOff K S) Z) := by
  obtain ⟨n, hn⟩ := hσ.torsion
  have c := (counts (H := MonoidHom.ker σ) hb fun g hg => LinearMap.ext (hu g hg)).left
    ⟨n, ⟨⟨_, isOpen_ker hσ⟩, MonoidHom.normal_ker _⟩, le_rfl⟩ M σ
    ⟨hσ.finite, hn, fun g hg => LinearMap.congr_fun (show σ g = 1 from hg)⟩
  simp only [Net.Eqns.sol_symbol] at c
  exact c

theorem sum_pair_lines' (hb : Defect K S Z z d) (hQ : IsNew K S Q) {B : M →+ N →+ C} (hB : IsPairing σ θ B) {h h'}
    (a : h ∈ Z1S σ (S ∪ primes K Q)) (a' : h' ∈ Z1S θ (S ∪ primes K Q)) (t : h ∈ trivialOn σ Z)
    (t' : h' ∈ trivialOn θ (S \ Z)) : ∑ i, pair (Q i).w B h h' = 0 := by
  obtain ⟨n, v, hv⟩ := hb.level.exists_reps
  have r : IsReps K (S ∪ primes K Q) (Sum.elim v fun i => (Q i).w) := by
    refine ⟨Sum.forall.2 ⟨fun i => .inl (hv.mem i), fun i => .inr (hQ.isReps.mem i)⟩,
      fun w a => Sum.exists.2 (a.imp (hv.surj w) (hQ.isReps.surj w)), ?_⟩
    rintro (i | i) (j | j) g hg e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
    · rw [hv.inj i j g hg e]
    · exact (hQ.not_mem j (e ▸ hb.level.stable g hg _ (hv.mem i))).elim
    · exact (hQ.not_mem i ((hb.level.stable.smul_mem_iff hg).1 (e ▸ hv.mem j))).elim
    · rw [hQ.inj i j g hg e]
  have := sum_pair hb.complex (relaxed hb Q).level r hB a a'
  rwa [Fintype.sum_sum_type, Finset.sum_eq_zero fun i _ => ?_, zero_add] at this
  by_cases hz : v i ∈ Z
  · exact pair_eq_zero_left hB (t _ hz) (Z1_anti le_top a'.1)
  · exact pair_eq_zero_right hB (Z1_anti le_top a.1) (t' _ ⟨hv.mem i, hz⟩)

theorem card_lifted' (hb : Defect K S Z z d) (hQ : IsNew K S Q) (hz : z ∈ Z) (hσ : IsFin p σ) (hθ : IsFin p θ)
    (uσ : ∀ g ∈ inertiaOff K.toSubgroup (S ∪ primes K Q), ∀ x, σ g x = x)
    (uθ : ∀ g ∈ inertiaOff K.toSubgroup (S ∪ primes K Q), ∀ x, θ g x = x) (π : M →+ N) (hs : Surjective π)
    (hπ : ∀ g x, π (σ g x) = θ g (π x)) :
    Nat.card (lifted S Z Q σ θ z π) * Nat.card π.ker ^ d ≤
      Nat.card (symbols ℤ σ (inertiaOff K (S ∪ primes K Q)) Z) * Nat.card (ι → π.ker) := by
  obtain ⟨n, hM, hN⟩ := IsTorsionKilledByPow.both hσ.torsion hθ.torsion
  have hC : FinModel.Dualises (ZMod (p ^ n)) (p ^ n) := Model.dualises _
  obtain ⟨σ', dσ⟩ := exists_dual hσ hM
  obtain ⟨θ', dθ⟩ := exists_dual hθ hN
  have := hσ.finite
  have b1 := relaxed hb Q
  have dj := fun w => hQ.disjoint (w := w) hb.level.stable
  have b2 := hb.mono b1.level Set.subset_union_left
  rw [Set.union_diff_cancel_left fun w h => dj w h.2 h.1] at b2
  have ZS : Z ⊆ S := hb.subset
  have c1 := card_symbols' b1 dσ uσ
  have c2 := card_symbols' b2 dθ uθ
  rw [show (S ∪ primes K Q) \ Z = S \ Z ∪ primes K Q by clear * - dj ZS; generalize primes K Q = T at *; grind] at c1
  rw [show (S ∪ primes K Q) \ (Z ∪ primes K Q) = S \ Z by clear * - dj ZS; generalize primes K Q = T at *; grind] at c2
  have f1 := finite_symbols' b1 hσ uσ
  have f2 := finite_symbols' b2 hθ uθ
  have f3 := Nat.finite_of_card_ne_zero (left_ne_zero_of_mul (c1.symm.trans_ne Nat.card_pos.ne'))
  have sZ : IsStable K (S \ Z) := (hb.level.diff hb.stable).stable
  obtain ⟨z', hz'⟩ : (S \ Z).Nonempty := hb.exists_reps.1
  have eσ : ∀ g y x, σ' g y (σ g x) = pmul (eps p g : ℤ_[p]) (y x) := fun g y x => dσ.equiv g x y
  have uσ' : ∀ g ∈ inertiaOff K.toSubgroup (S ∪ primes K Q), ∀ y, σ' g y = y := fun g hg y => by
    ext x
    have := eσ g y x
    obtain ⟨w, hw, hI⟩ := id hg
    rwa [uσ g hg, Place.eps_eq_one_of_mem_I (fun a => hw (b1.level.pPlaces_subset a)) hI, Units.val_one,
      pmul_one dσ.tors] at this
  have hj : ∀ g y, (θ' g y).comp π = σ' g (y.comp π) := fun g y => by
    ext x
    obtain ⟨x, rfl⟩ := (σ.apply_bijective g).2 x
    rw [eσ, AddMonoidHom.comp_apply, hπ]; exact dθ.equiv g _ y
  let G' := symbols ℤ θ' (inertiaOff K (S ∪ primes K Q)) (S \ Z)
  let loc (i) : G' →+ Z1 σ' (Q i).w.D := .mk' (fun b => ⟨fun g => (b.1 (z', g • z')).comp π, Z1_anti le_top
    (mem_Z1S_iff_isContCocycle_int.2 ((IsSymbol.cocycle b.2 (stable sZ) hz').map (AddMonoidHom.compHom' π).toIntLinearMap hj)).1⟩) fun _ _ => rfl
  choose P P0 P1 using fun i => exists_kosPair hC hM dσ (hQ.deep i)
  let f : lifted S Z Q σ θ z π × (ι → M) →+ ∀ i, (kos (Q i) σ).ker :=
    .mk' (fun x i => x.1.1.2 i - kos₀ σ (hQ.deep i) (x.2 i)) fun x y => funext fun i => by simp [add_sub_add_comm]
  let f' : G' →+ (∀ i, (kos (Q i) σ).ker) →+ ZMod (p ^ n) :=
    .mk' (fun b => ∑ i, (P i (loc i b)).comp (Pi.evalAddMonoidHom _ i)) (by simp [AddMonoidHom.add_comp, Finset.sum_add_distrib])
  have hf' : ∀ b x, f' b x = ∑ i, P i (loc i b) (x i) := by simp [f']
  have key := LineModel.card_orth hC (fun w => by ext i <;> simp [hM]) f f' (by
    rintro ⟨⟨⟨b, x⟩, hx⟩, a⟩ b'
    have m := mem_Z1S_iff_isContCocycle_int.2 (IsSymbol.cocycle b.2 (stable hb.stable) hz)
    have m' := mem_Z1S_iff_isContCocycle_int.2 (IsSymbol.cocycle b'.2 (stable sZ) hz')
    rw [hf', ← sum_pair_lines' hb hQ dθ.1 m m' (IsSymbol.mem_trivialOn b.2 (stable hb.stable) hz)
      (IsSymbol.mem_trivialOn b'.2 (stable sZ) hz')]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨k, hk, k1, k2, k3⟩ := P1 i (x i)
    obtain ⟨l, hl, l1, l2, l3⟩ := P1 i (kos₀ σ (hQ.deep i) (a i))
    change P i _ (x i - kos₀ σ (hQ.deep i) (a i)) = _
    rw [map_sub, l3, pair_eq_zero_left dσ.1 ⟨a i, cocycle_ext_of_isDeep (h' := cobd σ (a i)) (hQ.deep i) hl
      (B1_le_Z1 hσ.smooth ⟨_, fun _ _ => rfl⟩) l1 l2⟩ (loc i b').2, sub_zero, k3]
    refine pair_map dθ.1 (Z1_anti le_top m.1) (Z1_anti le_top m'.1) dθ.tors (.id _) _ _ _ fun g g' hg _ =>
      congrArg (b'.1 (z', g' • z')) ?_
    exact cocycle_ext_of_isDeep (h := fun g => π (k g)) (hQ.deep i) ⟨hk.1.comp₂ hk.1 fun x _ => π x, fun a b ha hb => by
      simp [hk.2 a b ha hb, hπ]⟩ (Z1_anti le_top m.1) (by rw [k1]; exact (hx i).1.symm) (by rw [k2]; exact (hx i).2.symm) g hg)
  have k1 : Nat.card f.ker ≤ Nat.card G' * Nat.card N ^ d * Nat.card (ι → π.ker) := by
    obtain ⟨r, hr⟩ := LineModel.exists_retract π
    have e : ∀ (x : f.ker) i, x.1.1.1.2 i = kos₀ σ (hQ.deep i) (x.1.2 i) := fun x i => sub_eq_zero.1 (congrFun x.2 i)
    choose F hF eF using fun x : f.ker => (bijOn_strict (cobd_fin hθ uθ) hb.stable hz (hQ.anti ZS)).surjOn
      (a := (x.1.1.1.1.1, fun i => π (x.1.2 i))) ⟨x.1.1.1.1.2, fun i => by simp [x.1.1.2 i, e, kos₀, hπ]⟩
    rw [← c2, ← Nat.card_prod]
    refine Nat.card_le_card_of_injective (fun x => (⟨F x, hF x⟩, fun i => r (x.1.2 i))) fun x y h => ?_
    have h1 := eF x
    rw [show F x = F y from congrArg (·.1.1) h, eF y] at h1
    have h2 : x.1.2 = y.1.2 := funext fun i => hr _ _ (congrArg (·.2 i) h1.symm) (congrArg (·.2 i) h)
    exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (Subtype.ext (congrArg (·.1) h1.symm))
      (funext fun i => by rw [e, e, h2]))) h2)
  have k2 : Nat.card f'.ker * Nat.card (∀ i, Z0 σ' (Q i).w.D) ≤ Nat.card (symbols ℤ σ' (inertiaOff K (S ∪ primes K Q)) (S \ Z ∪ primes K Q)) := by
    classical
    have : ∀ (b : f'.ker) i, ∃ y, ∀ g : K.toSubgroup, ↑g ∈ (Q i).w.D → (b.1.1 (z', g • z')).comp π = σ' g y - y :=
      fun b i => P0 i (loc i b) (AddMonoidHom.ext fun x => by
        have := hf' b (Pi.single i x)
        rw [Fintype.sum_eq_single i fun j hj => by simp [hj], show f' b = 0 from b.2, Pi.single_eq_same] at this
        exact this.symm)
    choose y hy using this
    choose F hF eF using fun x : f'.ker × ∀ i, Z0 σ' (Q i).w.D =>
      (bijOn_strict (cobd_fin dσ.right uσ') sZ hz' (hQ.anti fun _ a => a.1)).surjOn
      (a := (fun t => (x.1.1.1 t).comp π, fun i => y x.1 i + x.2 i))
      ⟨IsSymbol.map x.1.1.2 (AddMonoidHom.compHom' π).toIntLinearMap hj, fun i => by
        have a := τ_mem_D (hQ.deep i)
        have b := φ_mem_D (hQ.deep i)
        simp [hy _ i _ a, hy _ i _ b, (x.2 i).2 _ a, (x.2 i).2 _ b]⟩
    rw [← Nat.card_prod]
    refine Nat.card_le_card_of_injective (fun x => ⟨F x, hF x⟩) fun x x' h => ?_
    have h1 := eF x
    rw [show F x = F x' from congrArg (·.1) h, eF x'] at h1
    have h2 : x.1 = x'.1 := Subtype.ext (Subtype.ext (funext fun t =>
      (AddMonoidHom.cancel_right hs).1 (congrArg (·.1 t) h1.symm)))
    exact Prod.ext h2 (funext fun i => by simpa [h2] using congrArg (·.2 i) h1.symm)
  have k3 : Nat.card (∀ i, (kos (Q i) σ).ker) ≤ Nat.card (ι → M) * Nat.card (∀ i, Z0 σ' (Q i).w.D) := by
    rw [Nat.card_pi, Nat.card_pi, Nat.card_pi, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' fun i _ => (kos_surj hC hM dσ (hQ.deep i)).1
  rw [Nat.card_prod] at key
  refine (Nat.mul_le_mul_right _ (arith key (k1.trans_eq (mul_assoc ..)) k2 k3 Nat.card_pos
    (Nat.pos_of_mul_pos_right (Nat.card_pos.trans_eq c2)))).trans_eq ?_
  rw [c1, π.ker.card_eq_card_quotient_mul_card_addSubgroup, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hs).toEquiv]
  ring

end

open Matrix
variable {p : ℕ} {A R N ι ι' ν m n m' n' : Type} [CommRing A] [CommRing R] [Algebra A R] [AddCommGroup N] [Module R N]
  [Fintype ν] [DecidableEq ν] [Fintype n] [Fintype n'] {d : ℕ} {K : LimitField p} {ρ : MatRep K.toSubgroup ν R}
  {S T Z : Set (Place p)} {Q : ι → Marked p} {ℓ : ι → ν → R} {z z' : Place p}
  [Fact p.Prime] [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [Fintype ι]

section Stage
open Net Model
open scoped Lovasz

variable {κ Λ Λ' : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Ring Λ] [Ring Λ']

theorem exists_stageModel' (l : Type) [Fintype l] (hl : Nat.card κ = Nat.card l + d) (hb : Defect K S Z z d) (hQ : IsNew K S Q) (hz : z ∈ Z) {H : Subgroup K.toSubgroup}
    (hI : inertiaOff K.toSubgroup (S ∪ primes K Q) ⊆ H) (s : Stage H) (t : κ → Place p × Place p) {e}
    (he : e = Eqns.symbol (inertiaOff K.toSubgroup (S ∪ primes K Q)) Z)
    (ht : ∀ (X : Type) [AddCommGroup X] (π : Representation ℤ K.toSubgroup X), s.Mod p π →
      ∀ b, e.Sol ℤ (fun g => π g) b → (∀ j, b (t j) = 0) → b = 0) :
    ∃ (B : Matrix (l ⊕ ι) _ _) (u : _), ∀ (X : Type) [AddCommGroup X] (π : Representation ℤ K.toSubgroup X), s.Mod p π →
      ModelsOn π {b | e.Sol ℤ (fun g => π g) b} (fromRows B (kosRows Q κ (MonoidAlgebra.of ℤ K.toSubgroup))) u ∧
      ModelsOn π {b | e.Sol ℤ (fun g => π g) b}
        (fromRows (fromRows B (kosRows Q κ (MonoidAlgebra.of ℤ K.toSubgroup))) (of (u ∘ kosIdx K Q z t) - 1)) u := by
  obtain ⟨Λ, _, _, f, hf⟩ := exists_stageRing p s
  have hF : ∀ (M : Type) [AddCommGroup M] [Module Λ M],
      fam e (onG f) M = symbols ℤ (act M (onG f)) (inertiaOff K (S ∪ primes K Q)) Z := fun M _ _ => by
    subst he; ext b; exact Eqns.sol_symbol (π := act M (onG f))
  obtain ⟨B, u, P, hu⟩ := LineModel.exists_relations (l := l ⊕ ι)
    (hf.isLE (e := e) (t := kosIdx K Q z t) fun X _ π hπ b a h0 => ht X π hπ b a fun j => h0 (.inl (.inl j)))
    (kosRows Q κ (onG f)) (fun M _ _ _ b a => (mvec_koszulRows_eq_zero_iff _ _).2 fun i =>
      mem_kos.2 (rel (IsSymbol.cocycle ((hF M).le a) (stable hb.stable) hz) (hQ.deep i)).symm) fun M _ _ _ T => by
    have u2 := fun g hg => (hf.mod (M ⧸ T)).trivial g (s.le (hI hg))
    have := finite_symbols' (relaxed hb Q) (isFin_of_mod (hf.mod (M ⧸ T))) u2
    have c := card_lifted' hb hQ hz (isFin_of_mod (hf.mod M)) (isFin_of_mod (hf.mod (M ⧸ T)))
      (fun g hg => (hf.mod M).trivial g (s.le (hI hg))) u2 T.mkQ.toAddMonoidHom T.mkQ_surjective fun _ _ => rfl
    obtain ⟨r, hr⟩ := LineModel.exists_retract T.mkQ.toAddMonoidHom
    refine le_trans ?_ ((Nat.mul_le_mul_right (Nat.card (l → T.mkQ.toAddMonoidHom.ker)) c).trans_eq ?_)
    · rw [Nat.card_fun, mul_assoc, ← pow_add, add_comm d, ← hl, ← Nat.card_fun, ← Nat.card_prod]
      refine Nat.card_le_card_of_injective (fun x => (⟨(⟨x.2.2.choose, (hF (M ⧸ T)).le x.2.2.choose_spec.1⟩,
        fun i => ⟨_, (mvec_koszulRows_eq_zero_iff _ _).1 x.2.1 i⟩), fun i => ⟨x.2.2.choose_spec.2 (.inl (.inr i)),
        x.2.2.choose_spec.2 (.inr i)⟩⟩, fun j => r (x.1 (.inl (.inl j))))) fun x y h => ?_
      ext ((j | i) | i)
      · exact hr _ _ ((x.2.2.choose_spec.2 _).symm.trans (Eq.trans (congrArg (·.1.1.1.1 (t j)) h)
          (y.2.2.choose_spec.2 (.inl (.inl j))))) (congrArg (·.2 j) h)
      · exact congrArg (fun v => (v.1.1.2 i).1.1) h
      · exact congrArg (fun v => (v.1.1.2 i).1.2) h
    · have : Nat.card T.mkQ.toAddMonoidHom.ker = Nat.card T :=
        Nat.card_congr (Equiv.subtypeEquivRight fun _ => Submodule.Quotient.mk_eq_zero T)
      rw [hF, Nat.card_fun, Nat.card_fun, this, Nat.card_sum]; ring
  have P' : FinModel.FinPresents (fam e (onG f))
      (fromRows (fromRows B (kosRows Q κ (onG f))) (u.submatrix (kosIdx K Q z t) id - 1)) u := fun M _ _ _ => by
    convert P M using 1
    refine Set.ext fun x => (rows_eq_zero _ _ x).trans (and_iff_left_of_imp fun hx j => ?_)
    simpa [mvec, sub_smul, Matrix.one_apply, -Fintype.sum_sum_type, sub_eq_zero] using hu M x hx j
  obtain ⟨i, hi⟩ := hf.surj.hasRightInverse
  refine ⟨B.map i, fun t j => i (u t j), fun X _ π hπ => ⟨hf.modelsOn P ?_ (fun _ _ => hi _) hπ,
    hf.modelsOn P' ?_ (fun _ _ => hi _) hπ⟩⟩
  · rintro (a | a) j
    exacts [hi _, map_kosRows f _ a j]
  · rintro ((a | a) | a) j
    exacts [hi _, map_kosRows f _ a j, by simp [hi _, Matrix.one_apply]]

end Stage

theorem exists_koszulModel' (hb : Defect K S Z z d) (hρ : ρ.IsRep A (S ∪ primes K Q)) (hQ : IsNew K S Q) (hz : z ∈ Z) :
    ∃ (l k : Type) (_ : Fintype l) (_ : Fintype k) (s f : ι → k) (D : Matrix ((l ⊕ ι) × ν) (k × ν) R) (u : _),
      Fintype.card l + (d + Fintype.card ι) = Fintype.card k ∧
      Presents (ρ.H1 A (S ∪ primes K Q) Z) D u ∧
      (∀ i (x : k × ν → R), (fun a => (D *ᵥ x) (.inr i, a)) =
        (ρ (inK K (Q i).τ) - 1) *ᵥ (fun a => x (f i, a)) - (ρ (inK K (Q i).φ) - 1) *ᵥ fun a => x (s i, a)) ∧
      ∀ (N : Type) [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower A R N] (x : k × ν → N), mvec D x = 0 → ∀ i,
        mvec (u (z, inK K (Q i).τ • z)) x = (fun a => x (s i, a)) ∧
        mvec (u (z, inK K (Q i).φ • z)) x = fun a => x (f i, a) := by
  classical
  have hI : inertiaOff K.toSubgroup (S ∪ primes K Q) ⊆ MonoidHom.ker ρ := hρ.unr
  obtain ⟨T, hT⟩ := Net.Eqns.exists_determining _ (hρ.cont.virtProP hρ.p_mem)
    (counts (relaxed hb Q) hI).left
  choose B u h1 h2 using fun s => exists_stageModel' (κ := T ⊕ Fin d) T (by simp) hb hQ hz hI s (Sum.elim (fun t : T => t.1) fun _ : Fin d => (z, z)) rfl
    fun X _ π hπ b a h0 => hT s X π hπ b a fun t ht => h0 (.inl ⟨t, ht⟩)
  have P := Net.Eqns.IsModel.presents (F := ρ.H1 A (S ∪ primes K Q) Z) h1 (Model.bounded_of_primeSet _ (primeSet hb))
    hρ.cont hρ.p_mem le_rfl fun _ _ _ _ _ _ => Net.Eqns.sol_symbol
  have P' := Net.Eqns.IsModel.presents (F := ρ.H1 A (S ∪ primes K Q) Z) h2 (Model.bounded_of_primeSet _ (primeSet hb))
    hρ.cont hρ.p_mem le_rfl fun _ _ _ _ _ _ => Net.Eqns.sol_symbol
  refine ⟨T ⊕ ι, ((T ⊕ Fin d) ⊕ ι) ⊕ ι, inferInstance, inferInstance, fun i => .inl (.inr i), .inr, _, _, by simp; omega, P, fun i x => ?_,
    fun N _ _ _ _ x hx i => ?_⟩
  · have o : ∀ g, ρ.alg (.of ℤ _ g) = ρ g := fun g => by simp [MatRep.alg]
    ext a
    simp only [mulVec, dotProduct, MatRep.limMat, of_apply, fromRows_apply_inr, MatRep.lim_const, map_kosRows, o, Pi.sub_apply]
    simp only [kosRows, of_apply]
    generalize ρ (inK K (Q i).τ) - 1 = α, ρ (inK K (Q i).φ) - 1 = β
    have k : ∀ (c : Prop) [Decidable c] (α : Matrix ν ν R) b, (if c then α else 0) a b = if c then α a b else 0 := by
      intros; split_ifs <;> rfl
    simp [Fintype.sum_prod_type, sub_mul, k, -Fintype.sum_sum_type]
  obtain ⟨y, hy, e⟩ := (P' N).surjOn ((P N).mapsTo hx)
  obtain rfl : y = x := (P N).injOn (funext fun j => congrFun hy (.inl j.1, j.2)) hx e
  suffices ∀ j, mvec (ρ.limRow A (Net.stages _) fun s => u s (kosIdx K Q z (Sum.elim (fun t : T => t.1) fun _ : Fin d => (z, z)) j)) y = fun a => y (j, a) from
    ⟨this (.inl (.inr i)), this (.inr i)⟩
  intro j; funext a
  have k : ∀ (v : Net.Stage (MonoidHom.ker ρ) → MonoidAlgebra ℤ K.toSubgroup) (j' : (((T ⊕ Fin d) ⊕ ι) ⊕ ι) × ν),
      ρ.lim A (Net.stages _) (fun s => v s - (1 : Matrix _ _ (MonoidAlgebra ℤ K.toSubgroup)) j j'.1) a j'.2 =
        ρ.lim A (Net.stages _) v a j'.2 - if (j, a) = j' then 1 else 0 := fun v j' => by
    have : ∀ c, ρ.lim A (Net.stages _) (fun s => v s - c) = ρ.lim A (Net.stages _) v - ρ.lim A (Net.stages (MonoidHom.ker ρ)) fun _ => c :=
      fun c => (hρ.cont.limHom hρ.p_mem _).map_sub v fun _ => c
    rw [this, MatRep.lim_const]
    by_cases h : j = j'.1 <;> simp [Matrix.one_apply, Prod.ext_iff, h]
  simpa [mvec, MatRep.limMat, MatRep.limRow, k, sub_smul, sub_eq_zero] using congrFun hy (.inr j, a)

end ArtinSoluble.C.Gal.Koszul₄
