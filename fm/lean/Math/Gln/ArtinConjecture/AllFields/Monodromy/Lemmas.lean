import Gln.ArtinConjecture.AllFields.Monodromy.PrincipalUnitPowers
import Gln.ArtinConjecture.AllFields.Monodromy.FiniteGeneration
noncomputable section
namespace ArtinAllFields.Fld
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} (F : Fld E) {F' F'' : Fld E} {w : Place p} {g a b : 𝔾 p} {M : Type} [CommGroup M]

theorem q_spec' : ∃ n, F.q = p ^ n ∧ ∀ m, (∀ g ∈ F.K, (p : ℤ_[p]) ^ m ∣ eps p g - 1) ↔ m ≤ n := by
  have bdd : BddAbove {n : ℕ | ∀ g ∈ F.K, (p : ℤ_[p]) ^ n ∣ eps p g - 1} := by
    obtain ⟨u, hu⟩ : IsUnit ((p + 1 : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simp))
    obtain ⟨g, rfl⟩ := eps_surjective u
    obtain ⟨k, hk, -, hg⟩ := F.G.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero g
    have : (eps p (g ^ k) : ℤ_[p]) - 1 ≠ 0 := by
      rw [map_pow, Units.val_pow_eq_pow_val, hu, sub_ne_zero, ← Nat.cast_pow, Nat.cast_ne_one]
      simp [hk.ne', NeZero.ne p]
    exact ⟨_, fun n h => (PadicInt.mem_span_pow_iff_le_valuation _ this n).1 (Ideal.mem_span_singleton.2 (h _ hg))⟩
  exact ⟨_, rfl, fun m => ⟨fun h => le_csSup bdd h, fun h g hg => (pow_dvd_pow _ h).trans (Nat.sSup_mem ⟨0, by simp⟩ bdd g hg)⟩⟩
theorem cast_q_ne_zero : (F.q : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne p))
theorem q_spec : ∃ n, 0 < n ∧ F.q = p ^ n := F.q_spec'.imp fun _ h => ⟨(h.2 1).1 (by simpa using F.mu), h.1⟩
theorem ε_eq (g : F.G) : (F.ε g : ℤ_[p]) = 1 + F.q * F.dε g := by
  obtain ⟨n, e, h⟩ := F.q_spec'
  obtain ⟨c, hc⟩ := (h n).2 le_rfl g g.2
  exact Classical.epsilon_spec (p := fun c => (F.ε g : ℤ_[p]) = 1 + F.q * c) ⟨c, by rw [e, Nat.cast_pow, ← hc, add_sub_cancel]; rfl⟩
theorem dε_mul (g h : F.G) : F.dε (g * h) = F.dε g + F.ε g * F.dε h := by
  have := F.ε_eq (g * h)
  rw [map_mul, Units.val_mul, F.ε_eq h] at this
  exact mul_left_cancel₀ F.cast_q_ne_zero (by linear_combination F.ε_eq g - this)
theorem continuous_dε : Continuous F.dε := by
  have : Topology.IsClosedEmbedding fun c : ℤ_[p] => 1 + F.q * c :=
    Continuous.isClosedEmbedding (by fun_prop) fun _ _ h => mul_left_cancel₀ F.cast_q_ne_zero (add_left_cancel h)
  exact this.continuous_iff.2 ((Units.continuous_val.comp ((eps p).continuous.comp continuous_subtype_val)).congr F.ε_eq)
theorem σ_eq_zero_iff (g : F.G) : F.σ g = 0 ↔ (F.q * p : ℤ_[p]) ∣ eps p g - 1 := by
  rw [show (eps p g : ℤ_[p]) = _ from F.ε_eq g, add_sub_cancel_left, mul_dvd_mul_iff_left F.cast_q_ne_zero, σ, ← RingHom.mem_ker,
    PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
theorem σ_ne_zero : F.σ ≠ 0 := fun h0 => by
  obtain ⟨n, e, h⟩ := F.q_spec'
  refine n.not_succ_le_self ((h (n + 1)).1 fun g hg => ?_)
  simpa only [e, Nat.cast_pow, pow_succ] using (F.σ_eq_zero_iff ⟨g, hg⟩).1 (congrFun h0 _)
theorem exists_cyc : ∃ c : F.G → ℤ_[p], (∀ S : F.Lev, c ∈ S.homs ℤ_[p]) ∧ Function.Surjective c ∧ (∀ g, PadicInt.toZMod (c g) = F.σ g) ∧
    (∀ g, c g = 0 ↔ F.ε g = 1) ∧ ∀ g (n : ℕ), c g = n → (F.ε g : ℤ_[p]) = (1 + F.q) ^ n := by
  obtain ⟨P, cont, inj, nat, key, surj⟩ := OnePow.exists_pow F.odd
    (F.q_spec.elim fun n h => Nat.cast_dvd_cast (h.2 ▸ dvd_pow_self p h.1.ne')) F.cast_q_ne_zero
  choose c hc using fun g => surj (F.dε g)
  have cc : Continuous c := (cont.isClosedEmbedding inj).continuous_iff.2
    ((continuous_const.add (continuous_const.mul F.continuous_dε)).congr fun g => (hc g).symm)
  have red : ∀ g, PadicInt.toZMod (c g) = F.σ g := fun g => by
    obtain ⟨y, hy⟩ := key (c g)
    rw [hc, mul_assoc] at hy
    rw [σ, mul_left_cancel₀ F.cast_q_ne_zero (add_left_cancel hy)]
    simp
  simp only [← F.ε_eq] at hc
  have mul : ∀ g h, c (g * h) = c g + c h := fun g h => inj (by rw [P.map_add_eq_mul, hc, hc, hc, map_mul, Units.val_mul])
  have zero : ∀ g, c g = 0 ↔ F.ε g = 1 := fun g => by rw [← inj.eq_iff, hc, P.map_zero_eq_one, Units.val_eq_one]
  let f : F.G →ₜ* Multiplicative ℤ_[p] := ⟨.mk' (fun g => .ofAdd (c g)) mul, cc⟩
  refine ⟨c, fun S => ⟨mul, fun g hg => ?_⟩, fun x => ?_, red, zero, fun g n h => by rw [← hc, h, nat]⟩
  · refine IsFiniteZpModule.eq_one (g := f g) fun U => clKer_le_comap_open f U (IsFiniteZpModule.exists_pow_mem U) (fun w hw x hx => ?_) hg
    rw [show f x = 1 from (zero x).2 (Place.eps_eq_one_of_mem_I (fun h => hw (S.isLevel.pPlaces_subset h)) hx)]
    exact one_mem U
  · obtain ⟨g, hg⟩ := Function.ne_iff.1 F.σ_ne_zero
    rw [← red, Pi.zero_apply, Ne, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.notMem_maximalIdeal] at hg
    obtain ⟨y, rfl⟩ := hg.dvd (a := x)
    exact PadicInt.denseRange_natCast.induction_on (p := fun y => c g * y ∈ Set.range c) y
      ((isCompact_range cc).isClosed.preimage (continuous_const_mul _)) fun n => ⟨g ^ n, by rw [← nsmul_eq_mul']; exact map_pow f g n⟩
@[simp] theorem prime_smul (hg : g ∈ F.G) : F.prime (g • w) = F.prime w := F.prime_eq_iff.2 ⟨g, hg, rfl⟩

variable {F}
theorem locDeg_smul_of_mem (hg : g ∈ F.G) : (g • w).locDeg F.G = w.locDeg F.G := by
  rw [Place.locDeg, Place.locDeg, ← Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj g).toMonoidHom) F.G w.D (MulAut.conj g).injective,
    ← Place.Aux.eq_map (Place.Aux.conj_iff hg), ← Place.Aux.eq_map fun _ => Place.conj_mem_D_smul]
theorem locDeg_of_le (h : F' ≤ F) : w.locDeg F'.G = F'.G.relIndex (w.D ⊓ F.G) * w.locDeg F.G := by
  rw [Place.locDeg, Place.locDeg, inf_comm, Subgroup.relIndex_inf_mul_relIndex, inf_of_le_left (show F'.G ≤ F.G from h)]
theorem exists_degOn_eq {B : Set (Place p)} (hB : IsPrimeSet F.G B) :
    ∃ s : Finset F.Prime, (∀ w, F.prime w ∈ s ↔ w ∈ B) ∧ F.degOn B = ∑ v ∈ s, v.place.locDeg F.G := by
  have : {v : F.Prime | v.place ∈ B}.Finite := (Lev.finite_primes ⟨_, (isLevel_pPlaces F.G).union hB⟩).subset fun _ => Or.inr
  refine ⟨this.toFinset, fun w => ?_, finsum_mem_eq_finite_toFinset_sum _ this⟩
  rw [← hB.stable.smul_mem_iff (F.mover_mem w), F.mover_smul]
  exact this.mem_toFinset
theorem degOn_of_le (h : F' ≤ F) {B : Set (Place p)} (hB : IsPrimeSet F.G B) : F'.degOn B = F'.G.relIndex F.G * F.degOn B := by
  obtain ⟨s, hs, e⟩ := exists_degOn_eq hB
  obtain ⟨t, ht, e'⟩ := exists_degOn_eq (F := F') (hB.mono h)
  rw [e, e', Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (t := s) (g := fun u : F'.Prime => F.prime u.place)
    fun u hu => by rwa [hs, ← ht, prime_place]]
  refine Finset.sum_congr rfl fun v hv => ?_
  have up : ∀ w, F.prime w = v ↔ w ∈ v.place.prime F.G := fun w => by
    conv_lhs => rw [← F.prime_place v]
    exact F.prime_eq_iff
  have reps : IsReps F'.G (v.place.prime F.G) fun u : t.filter fun u => F.prime u.place = v => u.1.place := by
    refine ⟨fun u => (up _).1 (Finset.mem_filter.1 u.2).2, fun w hw => ?_, fun i j g hg e => ?_⟩
    · obtain rfl := (up w).2 hw
      exact ⟨⟨F'.prime w, Finset.mem_filter.2 ⟨by rwa [ht, ← hs], by rw [← F'.mover_smul, F.prime_smul (h (F'.mover_mem w))]⟩⟩,
        F'.prime_eq_iff.1 (F'.prime_place _).symm⟩
    · exact Subtype.ext (by simpa only [F'.prime_smul hg, prime_place] using congrArg F'.prime e)
  rw [← IsReps.sum_relIndex (L := F'.K) (K := F.G) h reps, Finset.sum_mul, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun u _ => ?_
  obtain ⟨g, hg, e⟩ := reps.mem u
  rw [locDeg_of_le h, ← locDeg_smul_of_mem (w := v.place) hg, e]

theorem Lev.has_iff_continuous (S : F.Lev) [TopologicalSpace M] [IsFiniteZpModule p M] (χ : F.G →* M) :
    S.Has χ ↔ Continuous χ ∧ ∀ w ∉ S, ∀ g : F.G, ↑g ∈ w.I → χ g = 1 :=
  ⟨fun h => ⟨(IsFiniteZpModule.continuous (G := S.LevelClassGroup) (QuotientGroup.lift (clKer F.G S.set) χ h)).comp S.toCl.continuous,
    fun w hw g hg => h g (Subgroup.mem_sInf.2 fun _ h => h.2.2.2 w hw hg)⟩,
   fun h _ hg => IsFiniteZpModule.eq_one fun U => clKer_le_comap_open ⟨χ, h.1⟩ U (IsFiniteZpModule.exists_pow_mem U)
    (fun w hw x hx => show χ x ∈ U from h.2 w hw x hx ▸ one_mem U) hg⟩
theorem Lev.mem_homs_iff_continuous (S : F.Lev) {A : Type} [CommRing A] [TopologicalSpace A] (hA : IsFiniteZpModule p (Multiplicative A)) {η : F.G → A} :
    η ∈ S.homs A ↔ (∀ g h, η (g * h) = η g + η h) ∧ Continuous η ∧ ∀ w ∉ S, ∀ g : F.G, ↑g ∈ w.I → η g = 0 :=
  and_congr_right fun h => S.has_iff_continuous (M := Multiplicative A) (.mk' η h)
theorem zpFinite_zmod : IsFiniteZpModule p (Multiplicative (ZMod p)) := .of_isPGroup (IsPGroup.of_card (n := 1) (by simp))

theorem IsWitness.smul (h : F.IsWitness w) (hg : g ∈ F.G) : F.IsWitness (g • w) := by
  obtain ⟨x, hx, h⟩ := h
  refine ⟨⟨g * x * g⁻¹, (Place.Aux.conj_iff hg _).2 x.2⟩, Place.conj_mem_D_smul.2 hx, ?_⟩
  rw [Ne, σ_eq_zero_iff] at h ⊢
  simpa only [map_mul, map_inv, mul_inv_cancel_comm] using h
namespace IsStep
variable {ψ : F.G → ZMod p}
def toHom (h : F.IsStep F' ψ) : F.G →* Multiplicative (ZMod p) := .mk' (fun g => .ofAdd (ψ g)) h.map_mul
theorem ker_toHom (h : F.IsStep F' ψ) : h.toHom.ker = F'.G.subgroupOf F.G := Subgroup.ext fun g => (h.ker g).symm
theorem galois (h : F.IsStep F' ψ) : IsGalPExt p F.G F'.G := by
  refine ⟨F'.K.isOpen, h.le, fun g hg u hu => ?_, 1, fun g hg => ?_⟩
  · exact (h.ker_toHom ▸ h.toHom.normal_ker).conj_mem ⟨u, h.le hu⟩ hu ⟨g, hg⟩
  · refine h.ker_toHom.le (x := ⟨g, hg⟩ ^ p ^ 1) ?_
    rw [MonoidHom.mem_ker, map_pow]
    exact Multiplicative.toAdd.injective (by simp)
theorem relIndex (h : F.IsStep F' ψ) : F'.G.relIndex F.G = p := by
  rw [Subgroup.relIndex, ← h.ker_toHom]
  refine ((Nat.dvd_prime Fact.out).1 ?_).resolve_left fun e => h.ne_zero (funext fun g => (Subgroup.index_eq_one.1 e).ge (Subgroup.mem_top g))
  rw [Subgroup.index_ker]
  exact h.toHom.range.card_subgroup_dvd_card.trans (by simp)
theorem q_eq (h : F.IsStep F' ψ) : F'.q = F.q := by
  obtain ⟨n, e, hn⟩ := F.q_spec'
  obtain ⟨n', e', hn'⟩ := F'.q_spec'
  obtain ⟨g, -, h1, h2⟩ := h.witness _ E.v_mem
  rw [Ne, σ_eq_zero_iff, e, Nat.cast_pow, ← pow_succ] at h1
  rw [e, e', le_antisymm ((hn' n).1 fun g hg => (hn n).2 le_rfl g (h.le hg)) (not_lt.1 fun l => h1 ((hn' _).2 l g ((h.ker g).2 h2)))]
theorem dε_eq (h : F.IsStep F' ψ) (g : F'.G) : F'.dε g = F.dε (res h.le g) := by
  have := (F'.ε_eq g).symm.trans (F.ε_eq (res h.le g))
  rw [h.q_eq] at this
  exact mul_left_cancel₀ F.cast_q_ne_zero (add_left_cancel this)
theorem f1 (h : F.IsStep F' ψ) : F.F1 ∧ F'.F1 := by
  refine ⟨fun w hw => (h.witness w hw).imp fun _ h => ⟨h.1, h.2.1⟩, fun w hw => ?_⟩
  obtain ⟨g, h1, h2, h3⟩ := h.witness w hw
  exact ⟨⟨g, (h.ker g).2 h3⟩, h1, by rw [σ, h.dε_eq]; exact h2⟩
theorem isBase (h : F.IsStep F' ψ) {N A} (hF : F.IsBase N A) : F'.IsBase N A := by
  have hd : F'.d = p * F.d := by rw [d, d, ← Subgroup.relIndex_mul_relIndex F'.G F.G E.E h.le F.le, h.relIndex]
  have deg : ∀ B, IsPrimeSet F.G B → F'.degOn (A ∩ B) = p * F.degOn (A ∩ B) := fun B hB => by
    rw [degOn_of_le h.le (B := A ∩ B) ⟨fun g hg w hw => ⟨hF.stable g hg w hw.1, hB.stable g hg w hw.2⟩,
      hB.finite.subset (Set.image_mono Set.inter_subset_right)⟩, h.relIndex]
  have h1 := deg _ (E.isPrimeSet_P F.le)
  refine ⟨h.f1.2, fun w hw => (hF.deg_ge w hw).trans ?_, fun w hw => ?_, hF.subset, hF.stable.mono h.le,
    by rw [h1, deg _ (E.isPrimeSet_conjugatePlaces F.le), hF.half_eq], ?_, ?_⟩
  · rw [locDeg_of_le h.le]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
  · rw [locDeg_of_le h.le, hd, mul_left_comm]
    exact Nat.mul_le_mul ((Subgroup.relIndex_le_of_le_right inf_le_right Subgroup.FiniteIndex.index_ne_zero).trans h.relIndex.le) (hF.deg_le w hw)
  · rw [hd, h1]; linarith [Nat.mul_le_mul_left p hF.half_ge]
  · rw [hd, h1]; linarith [Nat.mul_le_mul_left p hF.half_le]
theorem exists_level (h : F.IsStep F' ψ) : ∃ S : F.Lev, S.IsDeep ∧ ψ ∈ S.homs (ZMod p) := by
  obtain ⟨T, hT, un⟩ := F'.K.exists_level
  refine ⟨⟨pPlaces p ∪ {w ∈ T | w.IsDeep F.G}, (isLevel_pPlaces _).union
    ⟨fun g hg w hw => ⟨hT.stable g trivial w hw.1, hw.2.smul hg⟩, hT.finite.subset (Set.image_mono fun _ h => h.1)⟩⟩,
    fun w hw => Or.imp_right And.right hw, (Lev.mem_homs_iff_continuous _ zpFinite_zmod).2 ⟨h.map_mul, ?_, fun w hw g hg => (h.ker g).1 ?_⟩⟩
  · refine continuous_of_continuousAt_one h.toHom (Filter.EventuallyEq.continuousAt (y := 1) ?_)
    exact Filter.eventually_of_mem ((F'.K.isOpen.preimage continuous_subtype_val).mem_nhds (one_mem F'.K)) fun g => (h.ker g).1
  · by_cases m : w ∈ T
    · exact (((h.ram w).resolve_left fun a => hw (.inl a)).resolve_left fun a => hw (.inr ⟨m, a⟩)) ⟨hg, g.2⟩
    · exact un w m hg
end IsStep

namespace Lev
variable (S'' : F''.Lev) (S' : F'.Lev) (S : F.Lev) {T V : F.Lev} {A : Type} [CommRing A]
theorem le_add (w : Place p) : S ≤ S.add w := fun _ => Or.inl
theorem mem_add_self (w : Place p) : w ∈ S.add w := .inr (w.mem_prime_self _)
theorem smul_mem_iff (hg : g ∈ F.G) : g • w ∈ S ↔ w ∈ S := S.isLevel.stable.smul_mem_iff hg
@[simp] theorem prime_mem_primes : F.prime w ∈ S.primes ↔ w ∈ S := by rw [mem_primes, ← F.mover_smul, S.smul_mem_iff (F.mover_mem w)]
theorem primes_add (w : Place p) : (S.add w).primes = insert (F.prime w) S.primes := by
  ext v
  have := F.prime_eq_iff (v := v.place) (w := w)
  rw [prime_place] at this
  rw [Finset.mem_insert, mem_primes, mem_primes, this]
  exact or_comm
theorem DeepLE.refl : S.DeepLE S := ⟨le_rfl, fun _ a b => (b a).elim⟩
theorem DeepLE.trans {S : F.Lev} (h : S.DeepLE T) (h' : T.DeepLE V) : S.DeepLE V :=
  ⟨h.le.trans h'.le, fun w a b => (em (w ∈ T)).elim (h.deep w · b) (h'.deep w a)⟩
theorem IsDeep.deepLE {S : F.Lev} (h : T.IsDeep) (le : S ≤ T) : S.DeepLE T :=
  ⟨le, fun w a b => (h w a).resolve_left fun c => b (S.isLevel.pPlaces_subset c)⟩
theorem IsDeep.of_deepLE {S : F.Lev} (h : S.IsDeep) (le : S.DeepLE T) : T.IsDeep := fun w a => (em (w ∈ S)).elim (h w) (.inr ∘ le.deep w a)
theorem deepLE_add (h : w.IsDeep F.G) : S.DeepLE (S.add w) :=
  ⟨S.le_add w, fun _ a b => let ⟨_, hg, e⟩ := Or.resolve_left a b; e ▸ h.smul hg⟩
theorem induction_add {P : F.Lev → Prop} (h : S ≤ T) (h0 : P S) (step : ∀ V, S ≤ V → V ≤ T → ∀ w ∈ T, w ∉ V → P V → P (V.add w)) : P T := by
  have : ∀ s ⊆ T.primes, ∃ V, S ≤ V ∧ V ≤ T ∧ s ⊆ V.primes ∧ P V := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨S, le_rfl, h, by simp, h0⟩
    | insert v s _ ih =>
      intro hs
      rw [Finset.insert_subset_iff, mem_primes] at hs
      obtain ⟨V, h1, h2, h3, h4⟩ := ih hs.2
      by_cases hv : v.place ∈ V
      · exact ⟨V, h1, h2, Finset.insert_subset (V.mem_primes.2 hv) h3, h4⟩
      refine ⟨V.add v.place, h1.trans (V.le_add _), ?_, ?_, step V h1 h2 _ hs.1 hv h4⟩
      · rintro w (hw | ⟨g, hg, rfl⟩)
        exacts [h2 hw, (T.smul_mem_iff hg).2 hs.1]
      · rw [primes_add, prime_place]; exact Finset.insert_subset_insert _ h3
  obtain ⟨V, -, h2, h3, h4⟩ := this _ subset_rfl
  exact le_antisymm h2 (fun w hw => V.prime_mem_primes.1 (h3 (T.prime_mem_primes.2 hw))) ▸ h4
theorem clKer_anti (h : S ≤ T) : clKer F.G T.set ≤ clKer F.G S.set :=
  sInf_le_sInf fun _ k => ⟨k.1, k.2.1, k.2.2.1, fun w hw => k.2.2.2 w fun a => hw (h a)⟩

@[simp] theorem toCl_out (c : S.LevelClassGroup) : S.toCl (S.out c) = c := Function.surjInv_eq _ _
theorem homs_mono (h : S ≤ T) : S.homs A ≤ T.homs A := fun _ k => ⟨k.1, fun g hg => k.2 g (S.clKer_anti h hg)⟩
theorem mem_homs_iff {η : F.G → A} : η ∈ S.homs A ↔ ∃ f : S.LevelClassGroup →* Multiplicative A, ∀ g, η g = (f (S.toCl g)).toAdd := by
  refine ⟨fun h => ⟨QuotientGroup.lift (clKer F.G S.set) (.mk' (fun g => Multiplicative.ofAdd (η g)) h.1) h.2, fun _ => rfl⟩,
    fun ⟨f, h⟩ => ⟨fun a b => by rw [h, h, h, map_mul, map_mul, toAdd_mul], fun g hg => ?_⟩⟩
  rw [h, show S.toCl g = 1 from (QuotientGroup.eq_one_iff g).2 hg, map_one, toAdd_one]
theorem mem_homs_zmod {η : F.G → ZMod p} : η ∈ S.homs (ZMod p) ↔
    (∀ g h, η (g * h) = η g + η h) ∧ Continuous η ∧ ∀ w ∉ S, ∀ g : F.G, ↑g ∈ w.I → η g = 0 := S.mem_homs_iff_continuous zpFinite_zmod
theorem mem_homs_padic {η : F.G → ℤ_[p]} : η ∈ S.homs ℤ_[p] ↔
    (∀ g h, η (g * h) = η g + η h) ∧ Continuous η ∧ ∀ w ∉ S, ∀ g : F.G, ↑g ∈ w.I → η g = 0 := S.mem_homs_iff_continuous inferInstance
theorem finite_homs_of [TopologicalSpace A] [IsNoetherianRing A] (hA : IsFiniteZpModule p (Multiplicative A)) : Module.Finite A (S.homs A) := by
  obtain ⟨s, hs⟩ := IsFiniteZpModule.fg (G := S.LevelClassGroup)
  refine .of_injective (LinearMap.funLeft A A (fun c : s => S.out c) ∘ₗ (S.homs A).subtype) ((injective_iff_map_eq_zero _).2 fun η h => ?_)
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 η.2
  have : Subgroup.closure (s : Set S.LevelClassGroup) ≤ f.ker := (Subgroup.closure_le _).2 fun c hc => by
    have := (hf _).symm.trans (congrFun h ⟨c, hc⟩)
    rw [toCl_out] at this
    exact this
  exact Subtype.ext (funext fun g => (hf g).trans (closure_minimal (t := f ⁻¹' {1}) this (isClosed_singleton.preimage (IsFiniteZpModule.continuous f)) (hs _)))
instance : Module.Finite ℤ_[p] (S.homs ℤ_[p]) := S.finite_homs_of inferInstance
instance : Finite (S.homs (ZMod p)) := have := S.finite_homs_of zpFinite_zmod; Module.finite_of_finite (ZMod p)
theorem σ_mem : F.σ ∈ S.homs (ZMod p) := by
  obtain ⟨c, h, -, e, -⟩ := F.exists_cyc
  exact ⟨fun a b => by rw [← e, (h S).1, map_add, e, e], fun g hg => by rw [← e, (h S).2 g hg, map_zero]⟩
theorem has_ε : S.Has F.ε := fun g hg => let ⟨_, h, _, _, e, _⟩ := F.exists_cyc; (e g).1 ((h S).2 g hg)
theorem Has.mono {S : F.Lev} {χ : F.G → M} (h : S.Has χ) (le : S ≤ T) : T.Has χ := fun g hg => h g (S.clKer_anti le hg)
theorem desc_toCl {χ : F.G →* M} (h : S.Has χ) (g : F.G) : S.desc χ (S.toCl g) = χ g := DFunLike.congr_fun (dif_pos h : S.desc χ = _) (S.toCl g)
theorem has_of_adic (J : Ideal A) [IsHausdorff J A] (hp : (p : A) ∈ J) {χ : F.G →* Aˣ} (h : ∀ g, (χ g : A) - 1 ∈ J)
    (hc : ∀ n : ℕ, ∀ᶠ g in nhds 1, (χ g : A) - 1 ∈ J ^ n) (hu : ∀ w ∉ S, ∀ g : F.G, ↑g ∈ w.I → χ g = 1) : S.Has χ := by
  intro g hg
  rw [← Units.val_eq_one, IsHausdorff.eq_iff_smodEq (I := J)]
  intro n
  obtain ⟨U, k⟩ : ∃ U : Subgroup Aˣ, ∀ u, u ∈ U ↔ (u : A) - 1 ∈ J ^ n :=
    ⟨((Ideal.Quotient.mk (J ^ n)).toMonoidHom.comp (Units.coeHom A)).ker, fun u => Ideal.Quotient.eq (x := u.1) (y := 1)⟩
  rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem]
  refine (k _).1 (Subgroup.mem_sInf.1 hg (U.comap χ) ⟨Subgroup.isOpen_of_mem_nhds _ ((hc n).mono fun g => (k (χ g)).2),
    (Abelianization.commutator_subset_ker χ).trans (Subgroup.ker_le_comap _ _), ⟨n, fun x => (k _).2 ?_⟩,
    fun w hw x hx => (k _).2 (by simp [hu w hw x hx])⟩)
  simpa using Ideal.pow_le_pow_right n.le_succ (SModEq.sub_mem.1 (SModEq.pow_pow_add_one hp (SModEq.sub_mem.2 (h x)) n))

theorem mover_conj_mem : F.mover w * a * (F.mover w)⁻¹ ∈ (F.prime w).D ↔ a ∈ w.D ⊓ F.G := by
  rw [Subgroup.mem_inf, ← F.mover_smul, Place.conj_mem_D_smul, Place.Aux.conj_iff (F.mover_mem w), Subgroup.mem_inf]
theorem loc_eq_incl (v : F.Prime) (hg : g ∈ F.G) (e : g • w = v.place) : S.loc w a = S.incl v (cl _ _ (g * a * g⁻¹)) := by
  obtain rfl : F.prime w = v := by rw [← F.prime_smul hg, e, prime_place]
  have key : ∀ (K : Subgroup (𝔾 p)) (x : 𝔾 p), ∀ d ∈ K, cl K .univ (d * x * d⁻¹) = cl K .univ x := fun K x d hd => by
    by_cases hx : x ∈ K
    · rw [cl_mul (mul_mem hd hx) (inv_mem hd), mul_comm, ← cl_mul (inv_mem hd) (mul_mem hd hx), inv_mul_cancel_left]
    · rw [cl, cl, dif_neg hx, dif_neg (mt (Place.Aux.conj_iff hd x).1 hx)]
  rw [loc, ← key (F.prime w).D _ (g * (F.mover w)⁻¹) (Subgroup.mem_inf.2 ⟨Place.mem_D.2 ?_, mul_mem hg (inv_mem (F.mover_mem w))⟩)]
  · refine congrArg (fun x => S.incl (F.prime w) (cl _ _ x)) ?_; group
  · conv_lhs => rw [← F.mover_smul, mul_smul, inv_smul_smul, e]
private theorem proj_incl' (v : S.primes) (h : v.1.H) : S.proj v (S.incl v h) = h := Pi.mulSingle_eq_same (M := fun v : F.Prime => v.H) v.1 h
theorem loc_mul (ha : a ∈ w.D ⊓ F.G) (hb : b ∈ w.D ⊓ F.G) : S.loc w (a * b) = S.loc w a * S.loc w b := by
  rw [loc, loc, loc, ← map_mul, ← cl_mul (mover_conj_mem.2 ha) (mover_conj_mem.2 hb), conj_mul]
theorem continuous_loc : Continuous fun a : ↥(w.D ⊓ F.G) => S.loc w a :=
  (S.incl (F.prime w)).continuous.comp (((ArtinSoluble.toCl (F.prime w).D .univ).continuous.comp
    (((IsTopologicalGroup.continuous_conj (F.mover w)).comp continuous_subtype_val).subtype_mk
      fun a : ↥(w.D ⊓ F.G) => mover_conj_mem.2 a.2)).congr fun a => (cl_of_mem (mover_conj_mem.2 a.2)).symm)
def locHom (w : Place p) : ↥(w.D ⊓ F.G) →ₜ* S.H := ⟨.mk' (fun a => S.loc w a) fun a b => S.loc_mul a.2 b.2, S.continuous_loc⟩
@[simp] theorem locHom_apply (a : ↥(w.D ⊓ F.G)) : S.locHom w a = S.loc w a := rfl
theorem loc_of_not_mem (h : w ∉ S) : S.loc w a = 1 :=
  funext fun u => Pi.mulSingle_eq_of_ne (M := fun v : F.Prime => v.H) (fun e : u.1 = F.prime w => h (S.prime_mem_primes.1 (e ▸ u.2))) _
theorem loc_of_not_mem_D (h : a ∉ w.D ⊓ F.G) : S.loc w a = 1 := by rw [loc, cl, dif_neg (mt mover_conj_mem.1 h), map_one]
theorem loc_eq_one_iff (h : w ∈ S) : S.loc w a = 1 ↔ cl (w.D ⊓ F.G) Set.univ a = 1 := by
  by_cases ha : a ∈ w.D ⊓ F.G
  swap
  · exact iff_of_true (S.loc_of_not_mem_D ha) (dif_neg ha)
  rw [loc, map_eq_one_iff (S.incl (F.prime w)) (Function.LeftInverse.injective (proj_incl' S ⟨_, S.prime_mem_primes.2 h⟩))]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := Cl.conj_cl (g := (F.mover w)⁻¹) (L := (F.prime w).D) (K := w.D ⊓ F.G) (S := .univ) (T := .univ)
      (fun x hx => mover_conj_mem.1 (by simpa only [mul_assoc, inv_inv, mul_inv_cancel_left, mul_inv_cancel, mul_one] using hx))
      (fun _ _ => trivial) (mover_conj_mem.2 ha)
    rw [e, map_one] at this
    rw [this]; congr 1; group
  · rw [← Cl.conj_cl (T := .univ) (fun _ => mover_conj_mem.2) (fun _ _ => Set.mem_univ _) ha, e, map_one]
theorem loc_smul (hg : g ∈ F.G) : S.loc (g • w) (g * a * g⁻¹) = S.loc w a := by
  rw [S.loc_eq_incl (F.prime w) (mul_mem (F.mover_mem w) (inv_mem hg)) (by rw [mul_smul, inv_smul_smul, F.mover_smul]), loc]
  refine congrArg (fun x => S.incl (F.prime w) (cl _ _ x)) ?_; group
theorem loc_place (v : F.Prime) : S.loc v.place a = S.incl v (cl _ _ a) := by
  rw [S.loc_eq_incl v (one_mem _) (one_smul _ _), one_mul, inv_one, mul_one]
@[simp] theorem proj_incl (v : S.primes) (h : v.1.H) : S.proj v (S.incl v h) = h := proj_incl' S v h
theorem proj_incl_of_ne {u : S.primes} {v : F.Prime} (ne : u.1 ≠ v) (h : v.H) : S.proj u (S.incl v h) = 1 :=
  Pi.mulSingle_eq_of_ne (M := fun v : F.Prime => v.H) ne h
theorem ext_proj {h h' : S.H} (e : ∀ v, S.proj v h = S.proj v h') : h = h' := funext e
theorem lift_eq_prod [TopologicalSpace M] [IsTopologicalGroup M] (f : ∀ v : S.primes, v.1.H →ₜ* M) (h : S.H) :
    S.lift f h = ∏ v, f v (S.proj v h) := map_prod (MonoidHom.mk' (fun f : S.H →ₜ* M => f h) fun _ _ => rfl) _ _
theorem prod_incl_proj (h : S.H) : ∏ v : S.primes, S.incl v (S.proj v h) = h := S.ext_proj fun v => by
  rw [map_prod, Fintype.prod_eq_single v fun u ne => S.proj_incl_of_ne (Subtype.coe_ne_coe.2 ne.symm) _, proj_incl]
theorem exists_prod_loc (h : S.H) : ∃ a : S.primes → 𝔾 p, (∀ v, a v ∈ v.1.D) ∧ h = ∏ v : S.primes, S.loc v.1.place (a v) := by
  choose a ha using fun v => toCl_surjective _ _ (S.proj v h)
  exact ⟨fun v => a v, fun v => (a v).2, by simp only [loc_place, cl_coe, ha, prod_incl_proj]⟩
theorem hom_ext {f f' : S.H →* M} (h : ∀ w ∈ S, ∀ a ∈ w.D ⊓ F.G, f (S.loc w a) = f' (S.loc w a)) : f = f' := by
  ext x
  obtain ⟨a, ha, rfl⟩ := S.exists_prod_loc x
  rw [map_prod, map_prod]
  exact Finset.prod_congr rfl fun v _ => h _ (S.mem_primes.1 v.2) _ (ha v)
theorem eq_of_loc [TopologicalSpace M] (f f' : S.H →ₜ* M) (h : ∀ w ∈ S, ∀ a ∈ w.D ⊓ F.G, f (S.loc w a) = f' (S.loc w a)) (x : S.H) :
    f x = f' x := DFunLike.congr_fun (S.hom_ext (f := f.toMonoidHom) (f' := f'.toMonoidHom) h) x
theorem lift_incl [TopologicalSpace M] [IsTopologicalGroup M] (f : ∀ v : S.primes, v.1.H →ₜ* M) (v : S.primes) (h : v.1.H) :
    S.lift f (S.incl v h) = f v h := by
  rw [lift_eq_prod, Fintype.prod_eq_single v fun u ne => by rw [S.proj_incl_of_ne (Subtype.coe_ne_coe.2 ne), map_one], proj_incl]
open Classical in
theorem proj_part (W : Set S.primes) (v : S.primes) (h : S.H) : S.proj v (S.part W h) = if v ∈ W then S.proj v h else 1 := by
  rw [part, lift_eq_prod, map_prod, Fintype.prod_eq_single v fun u ne => ?_] <;> split_ifs
  exacts [S.proj_incl _ _, rfl, S.proj_incl_of_ne (Subtype.coe_ne_coe.2 ne.symm) _, rfl]
@[simp] theorem part_univ (h : S.H) : S.part Set.univ h = h := S.ext_proj fun v => by rw [proj_part, if_pos (Set.mem_univ v)]
@[simp] theorem part_empty (h : S.H) : S.part ∅ h = 1 := S.ext_proj fun v => by rw [proj_part, if_neg (Set.notMem_empty v), map_one]
theorem torusElementOfFamily_const {N : ℕ} (I : Finset (Fin N)) (h : S.H) : S.torusElementOfFamily (fun _ => I) h = fun i => if i ∈ I then h else 1 := by
  funext i
  change S.part {_v | i ∈ I} h = _
  by_cases hi : i ∈ I <;> simp [hi]
theorem artin_loc (hw : w ∈ S) (g : F.G) (hg : ↑g ∈ w.D) : S.art (S.loc w g) = S.toCl g := by
  have m := F.mover_mem w
  rw [art, loc, S.lift_incl _ ⟨_, S.prime_mem_primes.2 hw⟩, Cl.map_cl _ _ (mover_conj_mem.2 ⟨hg, g.2⟩), cl_mul (mul_mem m g.2) (inv_mem m),
    mul_comm, ← cl_mul (inv_mem m) (mul_mem m g.2), inv_mul_cancel_left, cl_coe]
theorem art_loc_eq_cl_of_mem (hw : w ∈ S) (ha : a ∈ w.D ⊓ F.G) : S.art (S.loc w a) = cl F.G S.set a :=
  (S.artin_loc hw ⟨a, ha.2⟩ ha.1).trans (cl_of_mem ha.2).symm
theorem mem_U {h : S.H} : h ∈ S.U ↔ S.art h = 1 := .rfl
instance : IsFiniteZpModule p S.U := IsFiniteZpModule.subgroup _ (isClosed_singleton.preimage S.art.continuous)
theorem levelConjugationHom_loc (h : ∀ x ∈ F'.G, g * x * g⁻¹ ∈ F.G) (hw : w ∈ S') (ha : a ∈ F'.G) :
    S'.levelConjugationHom S g h (S'.loc w a) = S.loc (g • w) (g * a * g⁻¹) := by
  by_cases hD : a ∈ w.D
  swap
  · rw [S'.loc_of_not_mem_D fun k => hD k.1, S.loc_of_not_mem_D fun k => hD (Place.conj_mem_D_smul.1 k.1), map_one]
  have key : ∀ (v : S'.primes), ∀ x ∈ v.1.D, S'.levelConjugationHom S g h (S'.incl v (cl _ _ x)) = S.loc (g • v.1.place) (g * x * g⁻¹) := fun v x hx => by
    rw [levelConjugationHom, lift_incl, ContinuousMonoidHom.comp_toFun, loc]
    refine congrArg (S.incl _) ((Cl.conj_cl _ _ hx).trans ?_)
    simp only [mul_assoc, mul_inv_rev]
  refine (key ⟨_, S'.prime_mem_primes.2 hw⟩ _ (mover_conj_mem.2 ⟨hD, ha⟩)).trans ?_
  rw [← S.loc_smul (w := g • w) (h _ (F'.mover_mem w)), mul_smul, inv_smul_smul, mul_smul, F'.mover_smul]
  exact congrArg (S.loc _) (by group)
theorem levelNormHom_loc (h : F' ≤ F) (hw : w ∈ S') (ha : a ∈ F'.G) : S'.mapH S h (S'.loc w a) = S.loc w a := by
  rw [mapH, S'.levelConjugationHom_loc S _ hw ha, one_smul, one_mul, inv_one, mul_one]
@[simp] theorem levelNormHom_self : S.mapH S le_rfl = .id _ :=
  ContinuousMonoidHom.ext (S.eq_of_loc _ _ fun _ hw _ ha => S.levelNormHom_loc S le_rfl hw ha.2)
theorem levelNormHom_levelNormHom (h' : F'' ≤ F') (h : F' ≤ F) (hS : S''.set ∩ S.set ⊆ S'.set) (a : S''.H) :
    S'.mapH S h (S''.mapH S' h' a) = S''.mapH S (h'.trans h) a := by
  refine S''.eq_of_loc ((S'.mapH S h).comp (S''.mapH S' h')) _ (fun w hw a ha => ?_) a
  rw [ContinuousMonoidHom.comp_toFun, S''.levelNormHom_loc _ _ hw ha.2, S''.levelNormHom_loc _ _ hw ha.2]
  by_cases k : w ∈ S'
  · exact S'.levelNormHom_loc _ _ k (h' ha.2)
  · rw [S'.loc_of_not_mem k, S.loc_of_not_mem fun m => k (hS ⟨hw, m⟩), map_one]
theorem art_conjH_eq_conj_art (h : ∀ x ∈ F'.G, g * x * g⁻¹ ∈ F.G) (hS : ∀ w : Place p, g • w ∈ S ↔ w ∈ S') (a : S'.H) :
    S.art (S'.levelConjugationHom S g h a) = Cl.conj g h (fun w => (hS w).1) (S'.art a) := by
  refine S'.eq_of_loc (S.art.comp (S'.levelConjugationHom S g h)) ((Cl.conj g h fun w => (hS w).1).comp S'.art) (fun w hw a ha => ?_) a
  refine Eq.trans ?_ ((congrArg _ (S'.art_loc_eq_cl_of_mem hw ha)).trans (Cl.conj_cl (S := S.set) (T := S'.set) h (fun w => (hS w).1) ha.2)).symm
  rw [ContinuousMonoidHom.comp_toFun, S'.levelConjugationHom_loc S h hw ha.2, S.art_loc_eq_cl_of_mem ((hS w).2 hw) ⟨Place.conj_mem_D_smul.2 ha.1, h a ha.2⟩]
theorem art_mapH_eq_map_art (h : F' ≤ F) (hS : S.set = S'.set) (a : S'.H) : S.art (S'.mapH S h a) = Cl.map h hS.le (S'.art a) :=
  S'.art_conjH_eq_conj_art S _ (fun w => by rw [one_smul]; exact Set.ext_iff.1 hS w) a
theorem map_art_mapH_eq_art (h : S ≤ T) (a : S.H) : Cl.map le_rfl h (T.art (S.mapH T le_rfl a)) = S.art a := by
  refine S.eq_of_loc ((Cl.map (S := S.set) (T := T.set) le_rfl h).comp (T.art.comp (S.mapH T le_rfl))) _ (fun w hw a ha => ?_) a
  rw [ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.comp_toFun, S.levelNormHom_loc _ _ hw ha.2, S.art_loc_eq_cl_of_mem hw ha, T.art_loc_eq_cl_of_mem (h hw) ha]
  exact Cl.map_cl _ _ ha.2

end Lev
end ArtinAllFields.Fld
