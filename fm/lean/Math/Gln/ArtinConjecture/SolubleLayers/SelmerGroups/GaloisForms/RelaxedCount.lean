import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.GaloisForms.Koszul
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.GaloisForms.Plucker
import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.PrescribedRelations
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Models.CocycleCount

noncomputable section

namespace ArtinSoluble.Lines
open DiscreteCohomology Dual Function

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : LimitField p} {S Z : Set (Place p)} {ι M N C : Type} [Fintype ι]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup C] {Q : ι → Marked p} {σ : Representation ℤ K.toSubgroup M}
  {θ : Representation ℤ K.toSubgroup N} {z : Place p}

theorem isOpen_ker (hσ : IsFin p σ) : IsOpen (MonoidHom.ker σ : Set K.toSubgroup) := by
  have := hσ.finite
  obtain ⟨U, hU⟩ := hσ.smooth.trivialOn
  exact Subgroup.isOpen_mono (H₁ := U.toSubgroup.subgroupOf K.toSubgroup) (fun g hg => LinearMap.ext (hU g hg))
    (U.isOpen.preimage continuous_subtype_val)

theorem card_symbols (hb : IsBalanced E K S Z) {n : ℕ} {B : M →+ N →+ ZMod (p ^ n)} (hB : IsDual σ θ B)
    (hu : ∀ g ∈ inertiaOff K.toSubgroup S, ∀ x, σ g x = x) :
    Nat.card (symbols ℤ σ (inertiaOff K S) Z) = Nat.card (symbols ℤ θ (inertiaOff K S) (S \ Z)) := by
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
  have c := (Model.counts_balanced hb hI).card ⟨n, U, le_rfl⟩ M N σ θ B ⟨fun _ hg => hg.2,
    ⟨this, fun x => hB.sepLeft _ fun y => by rw [map_nsmul]; exact t _, u⟩,
    ⟨hB.right.finite, fun y => hB.sepRight _ fun x => by rw [map_nsmul]; exact t _,
      fun g hg y => sub_eq_zero.1 (hB.sepRight _ fun x => by
        simpa [u g hg, show Model.epsMod (Model.epsOn K.toSubgroup) n g = 1 from hg.2, sub_eq_zero] using e g x y)⟩,
    e, hB.sepLeft, hB.sepRight⟩
  simp only [Net.Eqns.sol_symbol] at c
  exact Nat.eq_of_mul_eq_mul_right (pow_pos Nat.card_pos _) c

theorem finite_symbols (hb : IsBalanced E K S Z) (hσ : IsFin p σ) (hu : ∀ g ∈ inertiaOff K.toSubgroup S, ∀ x, σ g x = x) :
    Finite (symbols ℤ σ (inertiaOff K S) Z) := by
  obtain ⟨n, hn⟩ := hσ.torsion
  have c := (Model.counts_balanced (H := MonoidHom.ker σ) hb fun g hg => LinearMap.ext (hu g hg)).left
    ⟨n, ⟨⟨_, isOpen_ker hσ⟩, MonoidHom.normal_ker _⟩, le_rfl⟩ M σ
    ⟨hσ.finite, hn, fun g hg => LinearMap.congr_fun (show σ g = 1 from hg)⟩
  simp only [Net.Eqns.sol_symbol] at c
  exact c

theorem mem_Z1S_iff_isContCocycle_int {h} : h ∈ Z1S σ S ↔ IsContCocycle ℤ σ (inertiaOff K S) h := Model.mem_Z1S_iff_isContCocycle_of_compact

theorem cobd_fin (hσ : IsFin p σ) (hu : ∀ g ∈ inertiaOff K.toSubgroup S, ∀ x, σ g x = x) (x : M) :
    IsContCocycle ℤ σ (inertiaOff K S) (cobd σ x) :=
  mem_Z1S_iff_isContCocycle_int.1 ⟨B1_le_Z1 hσ.smooth ⟨x, fun _ _ => rfl⟩, fun w hw g hg => sub_eq_zero.2 (hu g ⟨w, hw, hg⟩ x)⟩

theorem sum_pair_lines (hb : IsBalanced E K S Z) (hQ : IsNew K S Q) {B : M →+ N →+ C} (hB : IsPairing σ θ B) {h h'}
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
  have := sum_pair (E.complex.mono hb.le) (balanced_relaxed hb Q).level r hB a a'
  rwa [Fintype.sum_sum_type, Finset.sum_eq_zero fun i _ => ?_, zero_add] at this
  by_cases hz : v i ∈ Z
  · exact pair_eq_zero_left hB (t _ hz) (Z1_anti le_top a'.1)
  · exact pair_eq_zero_right hB (Z1_anti le_top a.1) (t' _ ⟨hv.mem i, hz⟩)

variable (S Z Q σ θ z) in
def lifted (π : M →+ N) : AddSubgroup (symbols ℤ θ (inertiaOff K (S ∪ primes K Q)) Z × ∀ i, (kos (Q i) σ).ker) where
  carrier := {x | ∀ i, x.1.1 (z, inK K (Q i).τ • z) = π (x.2 i).1.1 ∧ x.1.1 (z, inK K (Q i).φ • z) = π (x.2 i).1.2}
  zero_mem' := by simp
  add_mem' a b i := by simp [a i, b i]
  neg_mem' a i := by simp [a i]

theorem arith {l m g a b w t h s : ℕ} (h0 : l * m * g ≤ a * b * w) (h1 : a ≤ g * t) (h2 : b * h ≤ s) (h3 : w ≤ m * h)
    (hm : 0 < m) (hg : 0 < g) : l ≤ s * t := by
  refine Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right (h0.trans ?_) hg) hm
  grw [h1, h3, ← h2]
  exact le_of_eq (by ring)

theorem card_lifted (hb : IsBalanced E K S Z) (hQ : IsNew K S Q) (hz : z ∈ Z) (hσ : IsFin p σ) (hθ : IsFin p θ)
    (uσ : ∀ g ∈ inertiaOff K.toSubgroup (S ∪ primes K Q), ∀ x, σ g x = x)
    (uθ : ∀ g ∈ inertiaOff K.toSubgroup (S ∪ primes K Q), ∀ x, θ g x = x) (π : M →+ N) (hs : Surjective π)
    (hπ : ∀ g x, π (σ g x) = θ g (π x)) :
    Nat.card (lifted S Z Q σ θ z π) ≤
      Nat.card (symbols ℤ σ (inertiaOff K (S ∪ primes K Q)) Z) * Nat.card (ι → π.ker) := by
  obtain ⟨n, hM, hN⟩ := IsTorsionKilledByPow.both hσ.torsion hθ.torsion
  have hC : FinModel.Dualises (ZMod (p ^ n)) (p ^ n) := Model.dualises _
  obtain ⟨σ', dσ⟩ := exists_dual hσ hM
  obtain ⟨θ', dθ⟩ := exists_dual hθ hN
  have := hσ.finite
  have b1 := balanced_relaxed hb Q
  have dj := fun w => hQ.disjoint (w := w) hb.level.stable
  have b2 := balanced_union hb (isPrimeSet_primes K Q) dj
  have ZS : Z ⊆ S := fun _ a => (hb.upper a).1
  have c1 := card_symbols b1 dσ uσ
  have c2 := card_symbols b2 dθ uθ
  rw [show (S ∪ primes K Q) \ Z = S \ Z ∪ primes K Q by clear * - dj ZS; generalize primes K Q = T at *; grind] at c1
  rw [show (S ∪ primes K Q) \ (Z ∪ primes K Q) = S \ Z by clear * - dj ZS; generalize primes K Q = T at *; grind] at c2
  have f1 := finite_symbols b1 hσ uσ
  have f2 := finite_symbols b2 hθ uθ
  have f3 := Nat.finite_of_card_ne_zero (c1 ▸ Nat.card_pos.ne')
  have sZ : IsStable K (S \ Z) := (hb.level.diff hb.stable).stable
  obtain ⟨z', hz'⟩ : (S \ Z).Nonempty :=
    E.P_nonempty.mono fun w a => ⟨hb.level.pPlaces_subset (E.P_subset a), fun b => (hb.upper b).2 a⟩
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
    rw [hf', ← sum_pair_lines hb hQ dθ.1 m m' (IsSymbol.mem_trivialOn b.2 (stable hb.stable) hz)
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
  have k1 : Nat.card f.ker ≤ Nat.card G' * Nat.card (ι → π.ker) := by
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
  have k2 : Nat.card f'.ker * Nat.card (∀ i, Z0 σ' (Q i).w.D) ≤ Nat.card (symbols ℤ σ (inertiaOff K (S ∪ primes K Q)) Z) := by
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
    rw [c1, ← Nat.card_prod]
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
  exact arith key k1 k2 k3 Nat.card_pos (c2 ▸ Nat.card_pos)

end ArtinSoluble.Lines
