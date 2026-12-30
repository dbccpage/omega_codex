import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Models.CocycleCount
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Defs
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.MC.ParallelDensity.GreenbergWilesCount
open ArtinSoluble Module

variable {p : ℕ} [Fact p.Prime]

theorem tors (a : ZMod p) : p ^ 1 • a = 0 := by
  rw [pow_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem pTorsion_zmod : IsTorsionKilledByPow p (ZMod p) := ⟨1, tors⟩

def om (u : ℤ_[p]) : ZMod p := ((PadicInt.toZModPow 1 u).val : ZMod p)

theorem padicMul_eq_reductionModP_mul (u : ℤ_[p]) (a : ZMod p) : pmul u a = om u * a := by
  rw [pmul_eq tors, nsmul_eq_mul, om]

theorem om_eq_cast_toZModPow_one (u : ℤ_[p]) : om u = (PadicInt.toZModPow 1 u).cast := ZMod.natCast_val _

theorem reductionModP_one : om (1 : ℤ_[p]) = 1 := by
  rw [om_eq_cast_toZModPow_one, map_one, ZMod.cast_one (dvd_pow_self p one_ne_zero)]

theorem reductionModP_mul (u v : ℤ_[p]) : om (u * v) = om u * om v := by
  rw [om_eq_cast_toZModPow_one, om_eq_cast_toZModPow_one, om_eq_cast_toZModPow_one, map_mul, ZMod.cast_mul (dvd_pow_self p one_ne_zero)]

theorem om_eq_one_of_dvd_sub_one {u : ℤ_[p]} (h : (p : ℤ_[p]) ∣ u - 1) : om u = 1 := by
  have hk : u - 1 ∈ RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
    rw [PadicInt.ker_toZModPow, pow_one]; exact Ideal.mem_span_singleton.2 h
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hk
  rw [om_eq_cast_toZModPow_one, hk, ZMod.cast_one (dvd_pow_self p one_ne_zero)]

theorem reductionModP_neg_one : om (-1 : ℤ_[p]) = -1 := by
  rw [om_eq_cast_toZModPow_one, map_neg, map_one, ZMod.cast_neg (dvd_pow_self p one_ne_zero), ZMod.cast_one (dvd_pow_self p one_ne_zero)]

theorem two_ne_zero' (odd : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h2
  exact odd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h2)

abbrev triv (K : Subgroup (𝔾 p)) : Representation (ZMod p) K (ZMod p) := Representation.trivial (ZMod p) K (ZMod p)

def mu (K : Subgroup (𝔾 p)) : Representation (ZMod p) K (ZMod p) where
  toFun g := { toFun := fun y => om (eps p g : ℤ_[p]) * y, map_add' := fun x y => mul_add _ _ _,
               map_smul' := fun c y => by simp only [smul_eq_mul, RingHom.id_apply]; ring }
  map_one' := by ext; simp [reductionModP_one]
  map_mul' a b := by ext; simp [reductionModP_mul]

theorem mu_apply (K : Subgroup (𝔾 p)) (g : K) (y : ZMod p) : mu K g y = om (eps p g : ℤ_[p]) * y := rfl

theorem smooth_mu (K : Subgroup (𝔾 p)) : DiscreteCohomology.Smooth (mu K) := fun m => by
  have hc : Continuous fun g : K => PadicInt.toZModPow (p := p) 1 (eps p g : ℤ_[p]) :=
    Model.continuous_epsMod (Model.continuous_epsOn (K := K)) 1
  have hV : {g : K | om (eps p g : ℤ_[p]) = 1} ∈ nhds (1 : K) := by
    refine IsOpen.mem_nhds ?_ (by simp [reductionModP_one])
    have : {g : K | om (eps p g : ℤ_[p]) = 1} = (fun g : K => PadicInt.toZModPow (p := p) 1 (eps p g : ℤ_[p])) ⁻¹' {x | (x.val : ZMod p) = 1} := rfl
    rw [this]; exact (isOpen_discrete _).preimage hc
  obtain ⟨N, hN⟩ := Model.exists_normal_sub hV
  exact ⟨N, fun g hg => by rw [mu_apply, show om _ = 1 from hN g hg, one_mul]⟩

theorem isDual (K : Subgroup (𝔾 p)) : Dual.IsDual (triv K) (mu K) (AddMonoidHom.mul : ZMod p →+ ZMod p →+ ZMod p) where
  tors := pTorsion_zmod
  equiv g x y := by
    rw [padicMul_eq_reductionModP_mul, mu_apply]; simp only [AddMonoidHom.mul_apply]; rw [Representation.trivial_apply]; ring
  left := ⟨inferInstance, fun m => let ⟨N, _⟩ := Model.exists_normal_sub (K := K) (V := Set.univ) Filter.univ_mem; ⟨N, fun g _ => rfl⟩, ⟨1, tors⟩⟩
  right := ⟨inferInstance, smooth_mu K, ⟨1, tors⟩⟩
  cyclic := inferInstance
  sepLeft x h := by simpa using h 1
  sepRight y h := by simpa using h 1


theorem mem_cocycles_trivial_iff {K : Subgroup (𝔾 p)} {S : Set (Place p)} (η : K → ZMod p) :
    η ∈ Dual.Z1S (triv K) S ↔
      (∀ a b, η (a * b) = η a + η b) ∧ IsLocallyConstant η ∧ ∀ w ∉ S, ∀ a : K, ↑a ∈ w.I → η a = 0 := by
  constructor
  · rintro ⟨⟨⟨N, hN⟩, hm⟩, hu⟩
    have hm' : ∀ a b, η (a * b) = η a + η b := fun a b => hm a b trivial trivial
    refine ⟨hm', (IsLocallyConstant.iff_exists_open _).2 fun a => ⟨(fun b : K => ((a⁻¹ * b : K) : 𝔾 p)) ⁻¹' N,
      N.isOpen.preimage (by fun_prop), by simp, fun b hb => ?_⟩, hu⟩
    simpa using hN a (a⁻¹ * b) trivial trivial hb
  · rintro ⟨hm, hl, hu⟩
    have h1 : η 1 = 0 := by simpa using hm 1 1
    obtain ⟨N, hN⟩ := Model.exists_normal_sub (K := K) (V := η ⁻¹' {0}) ((hl.isOpen_fiber 0).mem_nhds h1)
    exact ⟨⟨⟨N, fun a u _ _ hu => by rw [hm, show η u = 0 from hN u hu, add_zero]⟩, fun a b _ _ => hm a b⟩, hu⟩

theorem cobd_mem {K : Subgroup (𝔾 p)} {S : Set (Place p)} (hS : pPlaces p ⊆ S) (y : ZMod p) :
    cobd (mu K) y ∈ Dual.Z1S (mu K) S :=
  ⟨DiscreteCohomology.B1_le_Z1 (smooth_mu K) ⟨y, fun _ _ => rfl⟩, fun w hw g hg => by
    rw [cobd_apply, mu_apply, Place.eps_eq_one_of_mem_I (fun h => hw (hS h)) hg, Units.val_one, reductionModP_one, one_mul, sub_self]⟩

theorem D_le_E {E : ImagQuad p} {w : Place p} (h : w ∈ E.P) : w.D ≤ E.E := by
  obtain ⟨g, hg, rfl⟩ := h
  intro x hx
  rw [Place.mem_D_smul] at hx
  simpa [mul_assoc] using mul_mem (mul_mem hg (E.split hx)) (inv_mem hg)

def cc (b : Bool) : 𝔾 p := bif b then complexConjugation p else 1

theorem cc_mul_cc (b : Bool) : cc (p := p) b * cc b = 1 := by cases b <;> simp [cc, complexConjugation_sq₂]

theorem cc_inv (b : Bool) : (cc (p := p) b)⁻¹ = cc b := inv_eq_of_mul_eq_one_left (cc_mul_cc b)

variable {D : Setting p}

theorem cc_mem (b : Bool) : cc b ∈ D.F := by cases b; exacts [one_mem _, D.c_mem]

def pl {I : Type} (bs : I → Place p) (t : Bool × I) : Place p := cc (p := p) t.1 • bs t.2

theorem sep {I : Type} {bs : I → Place p} (hinj : ∀ i i', ∀ g ∈ D.F, g • bs i = bs i' → i = i')
    (hD : ∀ i, ∀ x ∈ D.F, x ∈ (bs i).D → x ∈ D.k) (t t' : Bool × I) (g : 𝔾 p) (hg : g ∈ D.k)
    (e : g • pl bs t = pl bs t') : t = t' := by
  obtain ⟨b, i⟩ := t
  obtain ⟨b', i'⟩ := t'
  have hgF : g ∈ D.F := D.k_le_F hg
  have hxF : cc b' * g * cc b ∈ D.F := mul_mem (mul_mem (cc_mem b') hgF) (cc_mem b)
  have ex : (cc b' * g * cc b) • bs i = bs i' := by
    simp only [pl] at e
    rw [mul_smul, mul_smul, e, smul_smul, cc_mul_cc, one_smul]
  obtain rfl := hinj i i' _ hxF ex
  have hx := hD i _ hxF (Place.mem_D.2 ex)
  have hc := D.c_notMem
  cases b <;> cases b'
  · rfl
  · exfalso; apply hc
    have : complexConjugation p * g ∈ D.k := by simpa [cc] using hx
    simpa using mul_mem this (inv_mem hg)
  · exfalso; apply hc
    have : g * complexConjugation p ∈ D.k := by simpa [cc] using hx
    simpa using mul_mem (inv_mem hg) this
  · rfl

theorem eps_conj (g x : 𝔾 p) : eps p (g * x * g⁻¹) = eps p x := by
  rw [map_mul, map_mul, map_inv, mul_comm (eps p g), mul_inv_cancel_right]

theorem loc_eps {I : Type} {bs : I → Place p} (hE : ∀ i, ∀ x ∈ D.F, x ∈ (bs i).D → (p : ℤ_[p]) ∣ (eps p x : ℤ_[p]) - 1)
    (t : Bool × I) (x : 𝔾 p) (hx : x ∈ D.F) (h : x ∈ (pl bs t).D) : (p : ℤ_[p]) ∣ (eps p x : ℤ_[p]) - 1 := by
  have h' : (cc t.1)⁻¹ * x * cc t.1 ∈ (bs t.2).D := Place.mem_D_smul.1 (by simpa only [pl] using h)
  have := hE t.2 _ (mul_mem (mul_mem (inv_mem (cc_mem t.1)) hx) (cc_mem t.1)) h'
  rwa [show (cc t.1)⁻¹ * x * cc t.1 = (cc t.1)⁻¹ * x * (cc t.1)⁻¹⁻¹ by rw [inv_inv], eps_conj] at this


section Mark
variable {S : D.K.Lev} {A : D.Cls}

theorem mem_k {g : 𝔾 p} : g ∈ D.k ↔ g ∈ D.F ∧ g ∈ D.E.E := Iff.rfl

theorem isLevel_k (M : Mark D S) : ArtinSoluble.IsLevel (D.k : Subgroup (𝔾 p)) S.set :=
  ⟨⟨fun g hg => M.stable g (D.k_le_F hg), S.isLevel.finite⟩, S.isLevel.pPlaces_subset⟩

def bs (M : Mark D S) : M.V ⊕ M.Q → Place p := Sum.elim M.w fun i => Place.ofSeq p (M.q i)

theorem markedPlace_mem (M : Mark D S) (i : M.V ⊕ M.Q) : bs M i ∈ S.set := by
  rcases i with i | i
  · exact S.isLevel.pPlaces_subset (D.E.P_subset (M.up i))
  · exact (M.tame.mem i).1

theorem index_eq_of_smul_markedPlace_eq (M : Mark D S) (i i' : M.V ⊕ M.Q) (g : 𝔾 p) (hg : g ∈ D.F) (e : g • bs M i = bs M i') : i = i' := by
  rcases i with i | i <;> rcases i' with i' | i' <;> simp only [bs, Sum.elim_inl, Sum.elim_inr] at e
  · rw [M.wild.inj i i' g hg e]
  · exact absurd (e ▸ Place.smul_mem_pPlaces.2 (D.E.P_subset (M.up i))) (M.tame.mem i').2
  · exact absurd (Place.smul_mem_pPlaces.1 (e ▸ D.E.P_subset (M.up i'))) (M.tame.mem i).2
  · rw [M.tame.inj i i' g hg e]

theorem tame_D (lev : D.IsLevel A.set S) (M : Mark D S) (i : M.Q) : (Place.ofSeq p (M.q i)).D ≤ D.Γ :=
  A.split _ (((lev.mem _ (M.tame.mem i).1)).resolve_left (M.tame.mem i).2)

theorem mem_of_mem_markedPlace_decomposition (lev : D.IsLevel A.set S) (M : Mark D S) (i : M.V ⊕ M.Q) (x : 𝔾 p) (hx : x ∈ D.F) (h : x ∈ (bs M i).D) :
    x ∈ D.k := by
  rcases i with i | i
  · exact mem_k.2 ⟨hx, D_le_E (M.up i) h⟩
  · exact D.L₀_le_k (tame_D lev M i h).1

theorem dvd_eps_sub_one_of_mem_bs (lev : D.IsLevel A.set S) (M : Mark D S) (i : M.V ⊕ M.Q) (x : 𝔾 p) (hx : x ∈ D.F) (h : x ∈ (bs M i).D) :
    (p : ℤ_[p]) ∣ (eps p x : ℤ_[p]) - 1 := by
  rcases i with i | i
  · obtain ⟨g, -, e⟩ := D.B.exists_place (D.E.P_subset (M.up i))
    have h' : x ∈ (D.B.place g).D := by rw [e]; exact h
    obtain ⟨s, rfl⟩ := D.B.mem_D.1 h'
    exact (dvd_pow_self _ D.a_pos.ne').trans ((D.eps_loc g _).2 ⟨s, hx, rfl⟩)
  · rw [(D.mem_Γ.1 (tame_D lev M i h)).2, Units.val_one, sub_self]; exact dvd_zero _

theorem reps_P (M : Mark D S) : IsReps (D.k : Subgroup (𝔾 p)) D.E.P M.w where
  mem := M.up
  surj u hu := by
    obtain ⟨i, g, hg, e⟩ := M.wild.surj u (D.E.P_subset hu)
    by_cases hgE : g ∈ D.E.E
    · exact ⟨i, g, mem_k.2 ⟨hg, hgE⟩, e⟩
    · have := (D.E.smul_mem_conjugatePlaces_iff hgE).2 (M.up i)
      rw [e] at this
      exact absurd this (Set.disjoint_left.1 D.E.disjoint hu)
  inj i j g hg e := M.wild.inj i j g (D.k_le_F hg) e

theorem card_U (M : Mark D S) : Fintype.card M.U = (D.k : Subgroup (𝔾 p)).index / 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [D.E.sum_locDeg D.k_le_E (reps_P M), ← Subgroup.relIndex_mul_index (show (D.k : Subgroup (𝔾 p)) ≤ D.E.E from D.k_le_E),
    D.E.index_eq, Nat.mul_div_cancel _ two_pos]

end Mark


section Count
variable {S : D.K.Lev} {A : D.Cls}

theorem card_pairs_ge (lev : D.IsLevel A.set S) (M : Mark D S) {ι : Type} [Fintype ι] {v : ι → Place p}
    (hv : IsReps (D.k : Subgroup (𝔾 p)) S.set v) :
    p ^ (1 + 2 * (Fintype.card M.V + Fintype.card M.Q)) ≤
      Nat.card (Dual.Pairs (mu (D.k : Subgroup (𝔾 p))) S.set v Finset.univ) := by
  classical
  have hS := isLevel_k M
  set K : Subgroup (𝔾 p) := (D.k : Subgroup (𝔾 p)) with hK
  have hpl : ∀ t : Bool × (M.V ⊕ M.Q), pl (bs M) t ∈ S.set := fun t =>
    M.stable _ (cc_mem t.1) _ (markedPlace_mem M t.2)
  choose jj gg hgg egg using fun t => hv.surj (pl (bs M) t) (hpl t)
  have hjj : Function.Injective jj := fun t t' e => by
    have e1 := egg t
    have e2 := egg t'
    rw [e] at e1
    refine sep (D := D) (index_eq_of_smul_markedPlace_eq M) (mem_of_mem_markedPlace_decomposition lev M) t t' (gg t' * (gg t)⁻¹) (mul_mem (hgg t') (inv_mem (hgg t))) ?_
    rw [mul_smul, ← e1, inv_smul_smul, e2]
  have hloc : ∀ t, ∀ g : K, (g : 𝔾 p) ∈ (v (jj t)).D → om (eps p g : ℤ_[p]) = 1 := fun t g hg => by
    have hgk : (g : 𝔾 p) ∈ D.k := g.2
    have hx : gg t * g * (gg t)⁻¹ ∈ (pl (bs M) t).D := by
      rw [Place.mem_D, ← egg t, mul_smul, mul_smul, inv_smul_smul, Place.mem_D.1 hg]
    have hxF : gg t * g * (gg t)⁻¹ ∈ D.F :=
      D.k_le_F (mul_mem (mul_mem (hgg t) hgk) (inv_mem (hgg t)))
    have := loc_eps (dvd_eps_sub_one_of_mem_bs lev M) t _ hxF hx
    rw [eps_conj] at this
    exact om_eq_one_of_dvd_sub_one this
  obtain ⟨g0, hg0, e0⟩ := D.eps_onto (-1)
  have hg0k : g0 ∈ K := D.L₀_le_k hg0
  have om0 : om (eps p (⟨g0, hg0k⟩ : K) : ℤ_[p]) = -1 := by
    show om (eps p g0 : ℤ_[p]) = -1
    rw [e0, Units.val_neg, Units.val_one, reductionModP_neg_one]
  have hfin : Finite (Dual.Pairs (mu K) S.set v Finset.univ) := by
    have := Dual.finite_Z1S (isDual K).right hS.toIsPrimeSet
    exact (((Set.toFinite (Dual.Z1S (mu K) S.set : Set (K → ZMod p))).prod
      (Set.finite_univ (α := (↥(Finset.univ : Finset ι) → ZMod p)))).subset fun x h => ⟨h.1, trivial⟩).to_subtype
  let Φ : ZMod p × (Bool × (M.V ⊕ M.Q) → ZMod p) → Dual.Pairs (mu K) S.set v Finset.univ := fun yz =>
    ⟨(cobd (mu K) yz.1, fun i => yz.1 + Function.extend jj yz.2 0 i.1), cobd_mem S.isLevel.pPlaces_subset yz.1,
      fun i g hg => by
        have key : om (eps p g : ℤ_[p]) * Function.extend jj yz.2 0 i.1 = Function.extend jj yz.2 0 i.1 := by
          by_cases h : ∃ t, jj t = i.1
          · obtain ⟨t, ht⟩ := h
            rw [hloc t g (ht ▸ hg), one_mul]
          · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, mul_zero]
        simp only [cobd_apply, mu_apply]
        linear_combination -key⟩
  have hΦ : Function.Injective Φ := by
    rintro ⟨y, z⟩ ⟨y', z'⟩ e
    have e1 := congrArg (fun x => x.1.1 ⟨g0, hg0k⟩) e
    have e2 := fun t => congrArg (fun x => x.1.2 ⟨jj t, Finset.mem_univ _⟩) e
    simp only [Φ, cobd_apply, mu_apply, om0] at e1 e2
    have hy : y = y' := by
      have : (2 : ZMod p) * (y - y') = 0 := by linear_combination -e1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (two_ne_zero' D.B.odd)
      · exact sub_eq_zero.1 h
    subst hy
    refine Prod.ext rfl (funext fun t => ?_)
    have := e2 t
    rwa [hjj.extend_apply, hjj.extend_apply, add_right_inj] at this
  have := Nat.card_le_card_of_injective Φ hΦ
  rwa [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := Bool × (M.V ⊕ M.Q)),
    Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, ← pow_succ', Nat.add_comm] at this

theorem card_le_finrank_cocycles_trivial (lev : D.IsLevel A.set S) (M : Mark D S) :
    1 + Fintype.card M.U + 2 * (Fintype.card M.V + Fintype.card M.Q) ≤
      finrank (ZMod p) (Dual.Z1S (triv (D.k : Subgroup (𝔾 p))) S.set) := by
  classical
  have hS := isLevel_k M
  obtain ⟨n, v, hv⟩ := hS.toIsPrimeSet.exists_reps
  have c := Dual.card_pairs D.complex_k hS hv (isDual _) (fun _ _ _ _ _ => rfl) ∅
  rw [Finset.sum_empty, pow_zero, mul_one, Finset.compl_empty] at c
  have e' : Nat.card (Dual.Z1S (triv (D.k : Subgroup (𝔾 p))) S.set) =
      Nat.card (Dual.Pairs (triv (D.k : Subgroup (𝔾 p))) S.set v ∅) :=
    Nat.card_congr ⟨fun x => ⟨(x, 0), x.2, by simp⟩, fun x => ⟨x.1.1, x.2.1⟩, fun _ => rfl,
      fun _ => Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))⟩
  have := Dual.finite_Z1S (isDual (D.k : Subgroup (𝔾 p))).left hS.toIsPrimeSet (S := S.set)
  have : Module.Finite (ZMod p) (Dual.Z1S (triv (D.k : Subgroup (𝔾 p))) S.set) := Module.Finite.of_finite
  rw [← e', Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, ← card_U M] at c
  have hge := card_pairs_ge lev M hv
  have : p ^ (1 + Fintype.card M.U + 2 * (Fintype.card M.V + Fintype.card M.Q)) ≤
      p ^ finrank (ZMod p) (Dual.Z1S (triv (D.k : Subgroup (𝔾 p))) S.set) := by
    rw [c, show 1 + Fintype.card M.U + 2 * (Fintype.card M.V + Fintype.card M.Q) =
      Fintype.card M.U + (1 + 2 * (Fintype.card M.V + Fintype.card M.Q)) by ring, pow_add]
    exact Nat.mul_le_mul_left _ hge
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 this

end Count

end ArtinAllFields.EF.MC.ParallelDensity.GreenbergWilesCount
