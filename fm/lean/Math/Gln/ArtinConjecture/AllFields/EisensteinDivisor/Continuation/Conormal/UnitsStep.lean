import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.UnitsCyclicAlgebra
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.UnitsKummer
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Statement
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.SU
open ArtinSoluble Function BaseChange₃.UnitsAndCharacters Finset
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev} {S' : F'.Lev} {ψ : F.G → ZMod p} {w : Place p}
  (h : S.HasStep S' ψ) {g : F.G} {a : S'.H}
include h

theorem psi_mem_supportedChains : ψ ∈ Ch F.G (ZMod p) := h.step.map_mul
theorem mem_lev : w ∈ S' ↔ w ∈ S := (Set.ext_iff.1 h.set_eq w).symm
theorem σ_res (x) : F.σ (Fld.res h.step.le x) = F'.σ x := by rw [Fld.σ, Fld.σ, h.step.dε_eq]

theorem cj (g : F.G) : S'.ConjBy S' g := by
  refine ⟨F.le g.2, fun a => ?_, fun w => by rw [mem_lev h, mem_lev h, S.smul_mem_iff g.2]⟩
  by_cases m : a ∈ F.G
  · exact (h.step.ker (g * ⟨a, m⟩ * g⁻¹)).trans (.trans (by simp [additiveCharacter_mul (psi_mem_supportedChains h), additiveCharacter_inv (psi_mem_supportedChains h)]) (h.step.ker ⟨a, m⟩).symm)
  · exact iff_of_false (fun e => m ((Place.Aux.conj_iff g.2 a).1 (h.step.le e))) fun e => m (h.step.le e)

def act (g : F.G) : S'.H →ₜ* S'.H := (cj h g).onH
def nm : S'.H →ₜ* S.H := S'.mapH S h.step.le
def nu (g : F.G) : S'.H →* S'.H := ∏ i ∈ range p, (act h (g ^ i)).toMonoidHom

theorem nu_apply (g a) : nu h g a = ∏ i ∈ range p, act h (g ^ i) a := MonoidHom.finset_prod_apply ..
theorem act_loc (s : w ∈ S') {x} (m : x ∈ F'.G) : act h g (S'.loc w x) = S'.loc (g.1 • w) (g * x * g.1⁻¹) := S'.levelConjugationHom_loc S' (fun a => ((cj h g).fld a).2) s m
theorem norm_loc₂ (s : w ∈ S') {x} (m : x ∈ F'.G) : nm h (S'.loc w x) = S.loc w x := S'.levelNormHom_loc S _ s m
theorem act_mem (m : a ∈ S'.U) : act h g a ∈ S'.U := (cj h g).onH_mem_U m
theorem norm_mem_units₂ (m : a ∈ S'.U) : nm h a ∈ S.U := by rw [S.mem_U, nm, S'.art_mapH_eq_map_art S _ h.set_eq, S'.mem_U.1 m, map_one]
theorem nu_mem (m : a ∈ S'.U) : nu h g a ∈ S'.U := by rw [nu_apply]; exact prod_mem fun _ _ => act_mem h m

theorem act_mul (g k a) : act h (g * k) a = act h g (act h k a) := S'.eq_of_loc _ ((act h g).comp (act h k)) (fun w s x m => by
  change _ = act h g (act h k _)
  rw [act_loc h s m.2, act_loc h s m.2, act_loc h (((cj h k).lev w).2 s) (((cj h k).fld x).2 m.2), Subgroup.coe_mul, mul_smul]
  simp only [mul_assoc, mul_inv_rev]) a

theorem act_ker (e : ψ g = 0) (a) : act h g a = a :=
  S'.eq_of_loc _ (.id _) (fun _ s _ m => (act_loc h s m.2).trans (S'.loc_smul ((h.step.ker g).2 e))) a

theorem act_congr {k} (e : ψ g = ψ k) (a) : act h g a = act h k a := by
  obtain ⟨g, rfl⟩ := mul_left_surjective k g
  rw [act_mul, act_ker h (g := g) (by simpa [additiveCharacter_mul (psi_mem_supportedChains h)] using e)]

theorem act_pow (i a) : act h (g ^ i) a = (act h g)^[i] a := by
  induction i with
  | zero => exact act_ker h (by simp [additiveCharacter_one (psi_mem_supportedChains h)]) a
  | succ i ih => rw [pow_succ', act_mul, ih, iterate_succ_apply']

theorem act_p (a) : act h (g ^ p) a = a := act_ker h (by simp [additiveCharacter_pow (psi_mem_supportedChains h)]) a

theorem norm_act₂ (g a) : nm h (act h g a) = nm h a := S'.eq_of_loc ((nm h).comp (act h g)) _ (fun w s x m => by
  change nm h (act h g _) = _
  rw [act_loc h s m.2, norm_loc₂ h s m.2, norm_loc₂ h (((cj h g).lev w).2 s) (((cj h g).fld x).2 m.2), S.loc_smul g.2]) a

section
variable (hg : ψ g = 1)
include hg

theorem act_nu (k a) : act h k (nu h g a) = nu h g a := by
  rw [act_congr h (k := g ^ (ψ k).val) (by simp [additiveCharacter_pow (psi_mem_supportedChains h), hg]), act_pow]
  refine iterate_fixed ?_ _
  have := prod_range_succ' (fun i => act h (g ^ i) a) p
  rw [prod_range_succ, act_p, act_pow h 0] at this
  simpa only [nu_apply, map_prod, pow_succ', act_mul] using (mul_right_cancel this).symm

theorem exists_incl : ∃ ι : S.H →ₜ* S'.H, ∀ a, ι (nm h a) = nu h g a := by
  have inv (k a) : nu h g (act h k a) = nu h g a := by
    rw [← act_nu h hg k a]
    simp only [nu_apply, map_prod, ← act_mul]
    exact prod_congr rfl fun _ _ => act_congr h (by simp only [additiveCharacter_mul (psi_mem_supportedChains h), add_comm]) a
  have (v : S.primes) : ∃ f : v.1.H →ₜ* S'.H, ∀ x : v.1.D, ↑x ∈ F'.G → f (toCl _ _ x) = nu h g (S'.loc v.1.place x) := by
    have s := (mem_lev h).2 (S.mem_primes.1 v.2)
    let j : v.1.D →* F.G := Subgroup.inclusion inf_le_right
    have k {x : v.1.D} : ↑x ∈ F'.G ↔ ψ (j x) = 0 := h.step.ker (j x)
    have cn (π x : v.1.D) (e : ψ (j x) = 0) : act h (j π) (S'.loc v.1.place x) = S'.loc v.1.place ↑(π * x * π⁻¹) := by
      rw [act_loc h s (k.2 e), show (j π).1 • v.1.place = _ from Place.mem_D.1 π.2.1]; rfl
    obtain ⟨f, hf⟩ := extend (comp_mem_additiveCharacters (psi_mem_supportedChains h) j) (fun x => nu h g (S'.loc v.1.place x))
      (fun x y a b => by rw [← map_mul, ← S'.loc_mul ⟨x.2.1, k.2 a⟩ ⟨y.2.1, k.2 b⟩]; rfl) (fun π x e => by rw [← cn π x e, inv])
      fun π e => ⟨S'.loc v.1.place ↑(π ^ p), by
        rw [nu_apply, prod_eq_pow_card fun i _ => (act_pow h i _).trans (iterate_fixed ?_ i), card_range]
        rw [act_congr h (hg.trans e.symm), cn π _ (by simp [additiveCharacter_pow (psi_mem_supportedChains h)]), ← pow_succ', pow_succ, mul_inv_cancel_right]⟩
    have ct : Continuous f := by
      have c : Continuous (nu h g) := by rw [funext (nu_apply h g)]; fun_prop
      have o : IsOpen {x : v.1.D | ↑x ∈ F'.G} := F'.K.isOpen.preimage continuous_subtype_val
      refine continuous_of_continuousAt_one f (ContinuousOn.continuousAt ?_ (o.mem_nhds F'.G.one_mem))
      have i : Continuous fun x : {x : v.1.D | x.1 ∈ F'.G} => (⟨x.1.1, x.1.2.1, x.2⟩ : ↥(v.1.place.D ⊓ F'.G)) := by fun_prop
      exact continuousOn_iff_continuous_restrict.2 ((c.comp (S'.continuous_loc.comp i)).congr fun x => (hf x.1 (k.1 x.2)).symm)
    obtain ⟨f', e⟩ := Cl.exists_lift (K := v.1.D) (S := Set.univ) (A := S'.H)
      (fun a ne => (not_forall.1 (mt IsFiniteZpModule.eq_one ne)).imp fun U h => ⟨h, IsFiniteZpModule.exists_pow_mem U⟩) ⟨f, ct⟩ fun _ h => (h trivial).elim
    exact ⟨f', fun x m => (e x).trans (hf x (k.1 m))⟩
  choose f hf using this
  refine ⟨S.lift f, DFunLike.congr_fun (S'.hom_ext (f := ((S.lift f).comp (nm h)).toMonoidHom) (f' := nu h g) fun w s x m => ?_)⟩
  change S.lift f (nm h _) = _
  let v : S.primes := ⟨F.prime w, S.prime_mem_primes.2 ((mem_lev h).1 s)⟩
  rw [norm_loc₂ h s m.2, ← inv ⟨_, F.mover_mem w⟩, act_loc h s m.2, F.mover_smul, Fld.Lev.loc, cl_of_mem (Fld.Lev.mover_conj_mem.2 ⟨m.1, h.step.le m.2⟩)]
  exact (S.lift_incl f v _).trans (hf v _ (((cj h ⟨_, F.mover_mem w⟩).fld x).2 m.2))

theorem kummer_nu_eq_nm_comp_res (ha : a ∈ S'.U) : S'.kummerClass (nu h g a) = S.kummerClass (nm h a) ∘ Fld.res h.step.le := by
  have s := onto h.large.toFull; have s' := onto h.large'.toFull
  obtain ⟨m, ct, un⟩ := S.mem_homs_zmod.1 (isKummer_kummerClass s (norm_mem_units₂ h ha)).1
  refine homs_ext (isKummer_kummerClass s' (nu_mem h ha)).1 (S'.mem_homs_zmod.2 ⟨fun _ _ => by simp only [comp_apply, map_mul, m], ct.comp (map_continuous _),
    fun w n x => un w (mt (mem_lev h).2 n) (Fld.res _ x)⟩) fun w n mv d φ hφ => ?_
  obtain ⟨η', χ', o', r', e'⟩ := exists_symbol s' n mv (w.I_le_D.trans d) hφ
  obtain ⟨η, χ, o, r, e⟩ := exists_symbol s (mt (mem_lev h).2 n) mv ((w.I_le_D.trans d).trans h.step.le) (φ := Fld.res h.step.le φ)
    ((Place.Split.isFrob_iff (K := F.G) (L := F'.G) (fun _ m => d m.1) h.step.le).1 hφ)
  rw [comp_apply, e _ (norm_mem_units₂ h ha), e' _ (nu_mem h ha)]
  have O (i : ℕ) := o'.conj (cj h (g ^ i))
  refine IsRestrictionToH.eq (η := fun x => ∑ i ∈ range p, η' ((cj h (g ^ i)).onG x)) (η' := fun x => η (Fld.res h.step.le x))
    (χ := fun a => χ' (nu h g a)) (χ' := fun a => χ (nm h a))
    ⟨fun x y => by simp only [map_mul, additiveCharacter_mul o'.hom, sum_add_distrib], continuous_finset_sum _ fun i _ => (O i).cont, comp_mem_additiveCharacters o'.ch _,
      fun u s x d => by rw [nu_apply, additiveCharacter_prod o'.ch]; exact sum_congr rfl fun i _ => (O i).loc u s x d⟩
    ⟨comp_mem_additiveCharacters o.hom _, o.cont.comp (map_continuous _), comp_mem_additiveCharacters o.ch _, fun u s x d => by
      rw [norm_loc₂ h s x.2]; exact o.loc u ((mem_lev h).1 s) (Fld.res _ x) d⟩ (fun u n x i => ?_) ha
  have t (k : F.G) : η' ((cj h k).onG x) = if F'.prime (k.1 • u) = F'.prime w then PadicInt.toZMod (w.tame x) else 0 := by
    rw [r' _ (mt ((cj h k).lev u).1 n) ((cj h k).onG x) (Place.conj_mem_I_smul.2 i), Fld.Lev.ConjBy.coe_onG, tame_conj k n i]
  simp only [t]
  rw [r u (mt (mem_lev h).2 n) (Fld.res _ x) i]
  split_ifs with e
  · obtain ⟨k, hk, rfl⟩ := F.prime_eq_iff.1 e
    lift k to F.G using hk
    have (k : F.G) : F'.prime (k.1 • w) = F'.prime w ↔ ψ k = 0 := by
      rw [← h.step.ker]
      refine ⟨fun e => ?_, F'.prime_smul⟩
      obtain ⟨l, m, e⟩ := F'.prime_eq_iff.1 e.symm
      exact (mul_mem_cancel_left m).1 (d (Place.mem_D.2 (by rwa [mul_smul])))
    simp only [← mul_smul, ← Subgroup.coe_mul, this, additiveCharacter_mul (psi_mem_supportedChains h), additiveCharacter_pow (psi_mem_supportedChains h), hg, mul_one, add_eq_zero_iff_eq_neg]
    exact (sum_eq_single_of_mem (-ψ k).val (mem_range.2 (ZMod.val_lt _)) fun i m ne =>
      if_neg fun e => ne (by rw [← e, ZMod.val_cast_of_lt (mem_range.1 m)])).trans (if_pos (ZMod.natCast_zmod_val _))
  · exact sum_eq_zero fun i _ => if_neg fun z => e ((F.prime_smul (g ^ i).2).symm.trans
      (F.prime_eq_iff.2 ((F'.prime_eq_iff.1 z).imp fun _ a => ⟨h.step.le a.1, a.2⟩)))
end

theorem exists_norm_eq_of_local_hasse {b} (hb : b ∈ S.U) (z : ∀ v, BaseChange₃.comp S ψ v b = 0) : ∃ a : S'.U, nm h a = b := by
  obtain ⟨y, rfl⟩ : b ∈ (nm h).toMonoidHom.range := by
    rw [← S.prod_incl_proj b]
    refine prod_mem fun v _ => ?_
    obtain ⟨x, d, e⟩ := (chosenPlaceAbove₃ v.1).lc_surj (S.proj v b)
    rw [← e, ← (chosenPlaceAbove₃ v.1).loc_eq]
    exact ⟨_, norm_loc₂ h ((mem_lev h).2 (S.mem_primes.1 v.2)) ((h.step.ker x).2 ((comp_eq h.mem d e).symm.trans (z v)))⟩
  have le := h.step.le
  obtain rfl : S.above le = S' := SetLike.coe_injective h.set_eq
  obtain ⟨χ, m, k⟩ : ∃ χ ∈ S.homs (ZMod (p ^ 1)), ∀ g : F.G, ↑g ∈ F'.G ↔ χ g = 0 := by rw [pow_one]; exact ⟨ψ, h.mem, h.step.ker⟩
  obtain ⟨a, m, e⟩ := BaseChange₃.exists_unit_norm le (BaseChange₃.hypU_of_full h.large'.toFull) m k (x := y) hb
  exact ⟨⟨a, m⟩, e⟩

theorem comp_root (v) : BaseChange₃.comp S ψ v (root S) = 0 := by
  rcases h.deep _ (S.mem_primes.1 v.2) with w | w
  · obtain ⟨x, e⟩ := toCl_surjective _ _ (rt v.1)
    rw [comp_eq h.mem (x := ⟨x, x.2.2⟩) (a := root S) x.2.1 ((lc_ov_eq_toCl x).trans e)]
    exact h.step.torsion _ w _ x.2.1 (((cl_coe x).trans e).symm ▸ isOfFinOrder_rt v.1)
  · obtain ⟨ξ, c, e⟩ := exists_additiveCharacter_comp_toCl h.mem
    rw [e, comp_toCl_eq_art_incl_proj c, proj_root, rt_eq_one_of_isDeep w, map_one, map_one, additiveCharacter_one c]

theorem exists_D (n : ¬ BaseChange₃.Van ψ w) (c) : ∃ g : F.G, ↑g ∈ w.D ∧ ψ g = c := by
  simp only [BaseChange₃.Van, not_forall] at n
  obtain ⟨x, d, n⟩ := n
  exact ⟨x ^ (c / ψ x).val, pow_mem d _, by simp [additiveCharacter_pow (psi_mem_supportedChains h), n]⟩

theorem prime_inj (n : ¬ BaseChange₃.Van ψ w) {u} (e : F.prime w = F.prime u) : F'.prime w = F'.prime u := by
  obtain ⟨k, m, rfl⟩ := F.prime_eq_iff.1 e.symm
  obtain ⟨g, d, e⟩ := exists_D h n (-ψ ⟨k, m⟩)
  rw [← F'.prime_smul (w := w) ((h.step.ker (⟨k, m⟩ * g)).2 (by rw [h.step.map_mul, e, add_neg_cancel])), Subgroup.coe_mul, mul_smul, Place.mem_D.1 d]

variable (inert : ∀ w ∈ pPlaces p, ¬ BaseChange₃.Van ψ w)
include inert

theorem nm_mem_U0_iff (ha : a ∈ S'.U) : nm h a ∈ S.U₀ ↔ a ∈ S'.U₀ := by
  have dp : S'.IsDeep := fun w s => (h.deep w ((mem_lev h).1 s)).imp_right (·.mono h.step.le)
  rw [mem_U₀ h.large.toFull h.deep h.step.f1.1 (norm_mem_units₂ h ha), mem_U₀ h.large'.toFull dp h.step.f1.2 ha]
  have key (w) (v : S.primes) (v' : S'.primes) (e : F.prime w = v) (e' : F'.prime w = v') : BaseChange₃.comp S F.σ v (nm h a) = BaseChange₃.comp S' F'.σ v' a := by
    refine character_ext_of_local (comp_mem_additiveCharacters (comp_mem_characters₂ S.σ_mem v) (nm h)) (comp_mem_characters₂ S'.σ_mem v') (fun u x d => ?_) a
    have s := S'.mem_primes.1 u.2
    rw [norm_loc₂ h s x.2, BaseChange₃.comp_loc S'.σ_mem v' d]
    refine (BaseChange₃.comp_loc S.σ_mem v (g := Fld.res h.step.le x) d).trans ?_
    rw [σ_res h, ← e, ← e']
    rcases dp _ s with w | w
    · exact if_congr ⟨fun e => (prime_inj h (inert _ w) e.symm).symm, fun z =>
        F.prime_eq_iff.2 ((F'.prime_eq_iff.1 z).imp fun _ a => ⟨h.step.le a.1, a.2⟩)⟩ rfl rfl
    · rw [Fld.σ, isDeep_iff_dε.1 w x d, map_zero, ite_self, ite_self]
  exact ⟨fun H v => (key _ ⟨_, S.prime_mem_primes.2 ((mem_lev h).1 (S'.mem_primes.1 v.2))⟩ v rfl (F'.prime_place _)).symm.trans (H _),
    fun H v => (key _ v ⟨_, S'.prime_mem_primes.2 ((mem_lev h).2 (S.mem_primes.1 v.2))⟩ (F.prime_place _) rfl).trans (H _)⟩

theorem act_ne (hg : ψ g = 1) (ha : a ∈ S'.U) (k : S.kummerClass (nm h a) = ψ) : act h g a ≠ a := fun fix => by
  obtain ⟨v', wild⟩ : ∃ v' : S'.primes, v'.1.place ∈ pPlaces p :=
    ⟨⟨F'.prime E.v, S'.prime_mem_primes.2 (S'.isLevel.2 E.v_mem)⟩, F'.mover_smul E.v ▸ Place.smul_mem_pPlaces.2 E.v_mem⟩
  obtain ⟨π, dπ, e⟩ := exists_D h (inert _ wild) 1
  rw [act_congr h (hg.trans e.symm)] at fix
  obtain ⟨v, ev⟩ : ∃ v : S.primes, F.prime v'.1.place = v := ⟨⟨_, S.prime_mem_primes.2 (S.isLevel.2 wild)⟩, rfl⟩
  let o : Ov v.1 := ⟨_, ev⟩
  refine inert _ wild (van_of_prime (psi_mem_supportedChains h) ((F.prime_place v).trans ev.symm) ?_)
  rw [← k, van_kummerClass_iff_exists_pow_eq (onto h.large.toFull) (norm_mem_units₂ h ha) v, exists_pow_iff]
  intro χ c
  obtain ⟨n, ι, u, inj, ⟨U, sm⟩, hu⟩ := exists_cochain (w := v'.1.place) (h.step.f1.1 _ wild) (o.mem c) (DiscreteCohomology.Z1_anti le_top (homs_iff.1 h.mem).1)
  let r := Fld.res h.step.le
  have mul (x : F.G) (y : F'.G) (dx : ↑x ∈ v'.1.place.D) (dy : ↑y ∈ v'.1.place.D) : u (x * r y) = u x + u (r y) := by
    have := hu x (r y) dx dy
    rw [(h.step.ker (r y)).1 y.2, mul_zero, map_zero] at this
    linear_combination this
  obtain ⟨X, cX, hX⟩ := (chosenPlaceAbove₃ v'.1).exists_additiveCharacter_comp_lc (y := fun x => u (r x)) ⟨⟨U, fun x y => sm (r x) (r y)⟩, fun x => mul (r x)⟩
  suffices X (S'.proj v' (act h π a)) = X (S'.proj v' a) + ι (χ (S.proj v (nm h (act h π a)))) by rw [fix] at this; exact inj _ (left_eq_add.1 this)
  refine character_ext_of_local (χ' := fun a => X (S'.proj v' a) + ι (χ (S.proj v (nm h (act h π a))))) (comp_mem_additiveCharacters (comp_mem_additiveCharacters cX (S'.proj v')) (act h π))
    (fun x y => by simp only [map_mul, additiveCharacter_mul cX, additiveCharacter_mul c, map_add]; ring) (fun t x d => ?_) a
  have s := S'.mem_primes.1 t.2
  rcases eq_or_ne v' t with rfl | ne
  · have d' : ↑((cj h π).onG x) ∈ v'.1.place.D := mul_mem (mul_mem dπ d) (inv_mem dπ)
    have H := hu (r ((cj h π).onG x)) π d' dπ
    rw [show r ((cj h π).onG x) * π = π * r x from inv_mul_cancel_right (π * r x) π, mul π x dπ d, e, mul_one, hX x d, hX _ d'] at H
    have P (y : F'.G) : S.proj v (nm h (S'.loc v'.1.place y)) = o.lc (r y) := by
      rw [norm_loc₂ h s y.2, show S.loc v'.1.place y = _ from o.loc_eq S (r y), S.proj_incl]
    rw [act_loc h s x.2, Place.mem_D.1 dπ, ← (cj h π).coe_onG, P, proj_loc, proj_loc]
    simp only [comp_apply] at H
    linear_combination -H
  have n1 : v.1 ≠ F.prime t.1.place := fun e => ne (by simpa using prime_inj h (inert _ wild) (ev.trans e))
  have n2 : v'.1 ≠ F'.prime (π.1 • t.1.place) := fun e => by
    obtain ⟨l, m, e⟩ := F'.prime_eq_iff.1 ((F'.prime_place _).trans e)
    exact n1 (by rw [← ev, ← e, F.prime_smul (h.step.le m), F.prime_smul π.2])
  rw [norm_act₂, act_loc h s x.2, norm_loc₂ h s x.2, S'.loc_place, S'.proj_incl_of_ne (Subtype.coe_ne_coe.2 ne)]
  simp only [Fld.Lev.loc]
  rw [S'.proj_incl_of_ne n2, S.proj_incl_of_ne n1, additiveCharacter_one c, map_zero, add_zero]

end ArtinAllFields.EisensteinContinuation₃.SU
