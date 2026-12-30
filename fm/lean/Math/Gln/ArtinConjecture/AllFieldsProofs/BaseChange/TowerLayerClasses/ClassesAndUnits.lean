import Gln.ArtinConjecture.AllFields.BaseChange.Main.Defs
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.Main
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
noncomputable section
namespace ArtinAllFieldsProofs.TowerLayerClassesUnits
open ArtinAllFields ArtinAllFields.BaseChange₃ ArtinSoluble Iwasawa Fld ArtinSoluble.Aux ArtinSoluble.Aux.AuxiliaryPrimeExistence₃ ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev} {ψ ξ : F.G → ℤ_[p]} {ψ' : F'.G → ℤ_[p]} {n : ℕ}

theorem hom_pow {G A : Type} [Group G] [AddCommGroup A] {η : G → A} (h : ∀ a b, η (a * b) = η a + η b) (g : G) (k : ℕ) :
    η (g ^ k) = k • η g :=
  map_pow (MonoidHom.mk' (fun g => Multiplicative.ofAdd (η g)) h) g k

theorem hom_one {G A : Type} [Group G] [AddCommGroup A] {η : G → A} (h : ∀ a b, η (a * b) = η a + η b) : η 1 = 0 := by
  simpa using hom_pow h 1 0

theorem hom_inv {G A : Type} [Group G] [AddCommGroup A] {η : G → A} (h : ∀ a b, η (a * b) = η a + η b) (g : G) : η g⁻¹ = - η g :=
  eq_neg_of_add_eq_zero_left (by rw [← h, inv_mul_cancel, hom_one h])

theorem mem_clKer {w : Place p} (hw : w ∉ S) {g : F.G} (hg : ↑g ∈ w.I) : g ∈ clKer F.G S.set :=
  Subgroup.mem_sInf.2 fun _ h => h.2.2.2 w hw hg

theorem van_layer (h : IsTowers S ψ ξ) (l : IsLayer ψ n ψ') {w : Place p} (hw : w ∈ S) (hv : Van ψ w) :
    Van ψ' w ∧ Van (ξ ∘ Fld.res l.le) w := by
  refine ⟨fun g hg => ?_, fun g hg => h.split w hw hv _ hg⟩
  have := (l.eq g).trans (hv _ hg)
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p)))

theorem detect (h : IsTowers S ψ ξ) (l : IsLayer ψ n ψ') (W : Subgroup F'.G) (ho : IsOpen (W : Set F'.G))
    (hpow : ∃ m, ∀ g : F'.G, g ^ p ^ m ∈ W) (hI : ∀ w ∉ S, ∀ g : F'.G, ↑g ∈ w.I → g ∈ W)
    (hD : ∀ w ∈ S, w.IsDeep F.G → Van ψ w → ∀ g : F'.G, ↑g ∈ w.D → g ∈ W)
    {g : F'.G} (h1 : F'.ε g = 1) (h2 : ψ' g = 0) (h3 : ξ (Fld.res l.le g) = 0) : g ∈ W := by
  let W₀ : Subgroup (𝔾 p) := W.map F'.G.subtype
  let K₁ : Subgroup F.G := W₀.subgroupOf F.G
  have mem : ∀ x : F.G, (∃ hx : ↑x ∈ F'.G, (⟨↑x, hx⟩ : F'.G) ∈ W) → x ∈ K₁ := fun x ⟨hx, hxW⟩ => ⟨⟨↑x, hx⟩, hxW, rfl⟩
  have o : IsOpen (K₁ : Set F.G) := (F'.K.isOpen.isOpenMap_subtype_val _ ho).preimage continuous_subtype_val
  have : K₁.FiniteIndex :=
    have := Subgroup.quotient_finite_of_isOpen K₁ o
    Subgroup.finiteIndex_of_finite_quotient
  have hc : IsClosed (K₁.normalCore : Set F.G) := by
    have : (K₁.normalCore : Set F.G) = ⋂ b : F.G, (fun a => b * a * b⁻¹) ⁻¹' (K₁ : Set F.G) := by
      ext a; simp only [Set.mem_iInter]; rfl
    rw [this]
    exact isClosed_iInter fun b => (Subgroup.isClosed_of_isOpen _ o).preimage (by fun_prop)
  have hψ := h.hom
  obtain ⟨m, hm⟩ := hpow
  have pg : IsPGroup p (F.G ⧸ K₁.normalCore) := by
    refine fun x => QuotientGroup.induction_on x fun a => ⟨n + m, ?_⟩
    refine (QuotientGroup.eq_one_iff _).2 fun b => ?_
    rw [← conj_pow, pow_add, pow_mul]
    have hy : ↑((b * a * b⁻¹) ^ p ^ n) ∈ F'.G := by
      rw [l.mem_iff, hom_pow hψ.1, nsmul_eq_mul, Nat.cast_pow]; exact dvd_mul_right _ _
    exact mem _ ⟨pow_mem hy _, hm ⟨_, hy⟩⟩
  have key := h.generate (F.G ⧸ K₁.normalCore) (QuotientGroup.mk' _) pg
    (by rw [QuotientGroup.ker_mk']; exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ hc)
    (by
      rintro x ⟨w, hw, hx⟩
      refine (QuotientGroup.eq_one_iff _).2 fun b => ?_
      have hw' : (b : 𝔾 p) • w ∉ S := mt (S.smul_mem_iff b.2).1 hw
      have hx' : ↑(b * x * b⁻¹) ∈ ((b : 𝔾 p) • w).I := Place.conj_mem_I_smul.2 hx
      have hy : ↑(b * x * b⁻¹) ∈ F'.G := by rw [l.mem_iff, hψ.2 _ (mem_clKer hw' hx')]; exact dvd_zero _
      exact mem _ ⟨hy, hI _ hw' _ hx'⟩)
    (fun w hw hd hv x hx => by
      refine (QuotientGroup.eq_one_iff _).2 fun b => ?_
      have hw' : (b : 𝔾 p) • w ∈ S := (S.smul_mem_iff b.2).2 hw
      have hv' : Van ψ ((b : 𝔾 p) • w) := fun y hy => by
        have e : ψ (b⁻¹ * y * b) = 0 := hv _ (by simpa using Place.mem_D_smul.1 hy)
        rw [hψ.1, hψ.1, hom_inv hψ.1] at e
        linear_combination e
      have hx' : ↑(b * x * b⁻¹) ∈ ((b : 𝔾 p) • w).D := Place.conj_mem_D_smul.2 hx
      have hy : ↑(b * x * b⁻¹) ∈ F'.G := by rw [l.mem_iff, hv' _ hx']; exact dvd_zero _
      exact mem _ ⟨hy, hD _ hw' (hd.smul b.2) hv' _ hx'⟩)
    (Fld.res l.le g) h1 (by rw [← l.eq, h2, mul_zero]) h3
  obtain ⟨y, hy, e⟩ := Subgroup.normalCore_le _ ((QuotientGroup.eq_one_iff _).1 key)
  exact (Subtype.ext e : y = g) ▸ hy

theorem lin_zmod {f : ℤ_[p] → ZMod p} (hf : ∀ a b, f (a + b) = f a + f b) (x : ℤ_[p]) : f x = PadicInt.toZMod x * f 1 := by
  let φ : ℤ_[p] →+ ZMod p := AddMonoidHom.mk' f hf
  obtain ⟨y, hy⟩ : (p : ℤ_[p]) ∣ x - ((PadicInt.toZMod x).val : ℤ_[p]) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  show φ x = _ * φ 1
  rw [show x = (PadicInt.toZMod x).val • (1 : ℤ_[p]) + p • y by simp only [nsmul_eq_mul, mul_one]; linear_combination hy,
    map_add, map_nsmul, map_nsmul]
  simp

theorem eq_comb (h : IsTowers S ψ ξ) (l : IsLayer ψ n ψ') (t : IsTwin (S.above l.le) ψ' (ξ ∘ Fld.res l.le))
    {η : F'.G → ZMod p} (hη : η ∈ (S.above l.le).homs (ZMod p)) (hV : ∀ w ∈ S, w.IsDeep F.G → Van ψ w → Van η w) :
    ∃ c a b : ZMod p, η = c • F'.σ + a • bar ψ' + b • bar (ξ ∘ Fld.res l.le) := by
  set ξ' := ξ ∘ Fld.res l.le
  obtain ⟨c, hc, csurj, cσ, c0, -⟩ := F'.exists_cyc
  have hc := (hc (S.above l.le)).1
  obtain ⟨h1, hcont, hI⟩ := (Lev.mem_homs_iff_continuous _ zpFinite_zmod).1 hη
  let W : Subgroup F'.G :=
    { carrier := {g | η g = 0}
      one_mem' := hom_one h1
      mul_mem' := fun {a b} ha hb => (h1 a b).trans (by rw [show η a = 0 from ha, show η b = 0 from hb, add_zero])
      inv_mem' := fun {a} ha => by simp_all [hom_inv h1] }
  have van : ∀ g, c g = 0 → ψ' g = 0 → ξ' g = 0 → η g = 0 := fun g a b d =>
    detect h l W ((isOpen_discrete {(0 : ZMod p)}).preimage hcont) ⟨1, fun g => (hom_pow h1 g _).trans (by simp)⟩
      (fun w hw g hg => hI w hw g hg) hV ((c0 g).1 a) b d
  have congr' : ∀ g g', c g = c g' → ψ' g = ψ' g' → ξ' g = ξ' g' → η g = η g' := fun g g' a b d => by
    have := van (g⁻¹ * g') (by rw [hc, hom_inv hc, a, neg_add_cancel]) (by rw [t.hom.1, hom_inv t.hom.1, b, neg_add_cancel])
      (by rw [t.hom'.1, hom_inv t.hom'.1, d, neg_add_cancel])
    rw [h1, hom_inv h1, neg_add_eq_zero] at this
    exact this
  obtain ⟨w, hw, hd, hnv⟩ := t.v₀
  have onto : ∀ x a b, ∃ g, c g = x ∧ ψ' g = a ∧ ξ' g = b := fun x a b => by
    obtain ⟨g, rfl⟩ := csurj x
    obtain ⟨d, hd', e1, e2⟩ := t.onto w hw hnv (a - ψ' g) (b - ξ' g)
    have : c d = 0 := (c0 d).2 (hd.2 ⟨hd', d.2⟩)
    exact ⟨g * d, by rw [hc, this, add_zero], by rw [t.hom.1, e1, add_sub_cancel], by rw [t.hom'.1, e2, add_sub_cancel]⟩
  choose G G1 G2 G3 using onto
  have add : ∀ x a b x' a' b', η (G (x + x') (a + a') (b + b')) = η (G x a b) + η (G x' a' b') := fun x a b x' a' b' => by
    rw [← h1]
    refine congr' _ _ ?_ ?_ ?_
    · rw [hc, G1, G1, G1]
    · rw [t.hom.1, G2, G2, G2]
    · rw [t.hom'.1, G3, G3, G3]
  refine ⟨η (G 1 0 0), η (G 0 1 0), η (G 0 0 1), funext fun g => ?_⟩
  rw [congr' g (G (c g) (ψ' g) (ξ' g)) (G1 ..).symm (G2 ..).symm (G3 ..).symm]
  have e : η (G (c g) (ψ' g) (ξ' g)) = η (G (c g) 0 0) + η (G 0 (ψ' g) 0) + η (G 0 0 (ξ' g)) := by
    rw [← add, ← add]; simp
  rw [e, lin_zmod (f := fun x => η (G x 0 0)) (fun a b => by simpa using add a 0 0 b 0 0) (c g),
    lin_zmod (f := fun x => η (G 0 x 0)) (fun a b => by simpa using add 0 a 0 0 b 0) (ψ' g),
    lin_zmod (f := fun x => η (G 0 0 x)) (fun a b => by simpa using add 0 0 a 0 0 b) (ξ' g)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, bar, cσ]
  ring

theorem l1 (h : IsTowers S ψ ξ) (l : IsLayer ψ n ψ') (t : IsTwin (S.above l.le) ψ' (ξ ∘ Fld.res l.le)) :
    (S.above l.le).L1 := fun η hη hv => by
  obtain ⟨c, a, b, rfl⟩ := eq_comb h l t hη fun w hw hd _ => hv w hw ⟨hd.1, (inf_le_inf_left _ l.le).trans hd.2⟩
  obtain ⟨w, hw, hd, hnv⟩ := t.v₀
  obtain ⟨cy, -, -, cσ, c0, -⟩ := F'.exists_cyc
  have σ0 : ∀ g : F'.G, ↑g ∈ w.D → F'.σ g = 0 := fun g hg => by
    rw [← cσ, (c0 g).2 (hd.2 ⟨hg, g.2⟩), map_zero]
  obtain ⟨g, hg, e1, e2⟩ := t.onto w hw hnv 1 0
  obtain ⟨g', hg', e1', e2'⟩ := t.onto w hw hnv 0 1
  have ha := hv w hw hd g hg
  have hb := hv w hw hd g' hg'
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, bar, σ0 g hg, σ0 g' hg', e1, e2, e1', e2', map_one, map_zero, mul_one, mul_zero, add_zero, zero_add] at ha hb
  exact ⟨c, by rw [ha, hb, zero_smul, zero_smul, add_zero, add_zero]⟩

theorem full (h : IsTowers S ψ ξ) (l : IsLayer ψ n ψ') (t : IsTwin (S.above l.le) ψ' (ξ ∘ Fld.res l.le)) :
    (S.above l.le).Full := by
  refine ⟨⟨E.v, Place.mem_prime_self _ _, ?_⟩, ?_, l1 h l t⟩
  · obtain ⟨g, hg, e, -⟩ := t.witness _ E.v_mem
    exact ⟨g, hg, e⟩
  · obtain ⟨w, hw⟩ := E.nonempty_Pbar
    obtain ⟨g, hg, e, -⟩ := t.witness w hw.1
    exact ⟨w, hw, g, hg, e⟩

theorem span (h : IsTowers S ψ ξ) (l : IsLayer ψ n ψ') (t : IsTwin (S.above l.le) ψ' (ξ ∘ Fld.res l.le))
    (η : F'.G → ZMod p) (hη : η ∈ (S.above l.le).homs (ZMod p))
    (hl : ∀ w ∈ S.above l.le, ∃ a b : ZMod p, Van (η - a • bar ψ' - b • bar (ξ ∘ Fld.res l.le)) w) :
    ∃ a b : ZMod p, η = a • bar ψ' + b • bar (ξ ∘ Fld.res l.le) := by
  obtain ⟨c, a, b, rfl⟩ := eq_comb h l t hη fun w hw _ hv g hg => by
    obtain ⟨a, b, hab⟩ := hl w hw
    have := hab g hg
    simp only [Pi.sub_apply, Pi.smul_apply, bar, (van_layer h l hw hv).1 g hg, (van_layer h l hw hv).2 g hg, map_zero,
      smul_zero, sub_zero] at this
    exact this
  refine ⟨a, b, ?_⟩
  obtain ⟨a', b', hab⟩ := hl E.v (S.isLevel.pPlaces_subset E.v_mem)
  obtain ⟨g, hg, hs, e1, e2⟩ := t.witness _ E.v_mem
  have := hab g hg
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bar, e1, e2, map_zero, mul_zero, sub_zero, add_zero] at this
  rw [(mul_eq_zero.1 this).resolve_right hs, zero_smul, zero_add]

theorem kills (h : IsTowers S ψ ξ) (l : IsLayer ψ n ψ') (t : IsTwin (S.above l.le) ψ' (ξ ∘ Fld.res l.le)) {T : Set (Place p)}
    (hpT : pPlaces p ⊆ T) (hTS : T ⊆ S.set) (k : ℕ) (η : F'.K.toSubgroup → ZMod (p ^ k)) (hη : η ∈ Z1S (mu F'.K k) T)
    (hV : ∀ w ∈ S, w.IsDeep F.G → Van ψ w → η ∈ B1 (mu F'.K k) w.D) (g : F'.K.toSubgroup) (hg : eps p g = 1) :
    F'.q • η g = 0 := by
  have coc := mu_cocycle hη.1
  have one : η 1 = 0 := Z1.map_one hη.1
  let W : Subgroup F'.G :=
    { carrier := {g | epsMod p k g = 1 ∧ η g = 0}
      one_mem' := ⟨map_one _, one⟩
      mul_mem' := fun {a b} ha hb => ⟨by rw [Subgroup.coe_mul, map_mul, ha.1, hb.1, one_mul], by rw [coc, ha.2, hb.2, mul_zero, add_zero]⟩
      inv_mem' := fun {a} ha => by
        have e : epsMod p k (a⁻¹ : F'.G) = 1 := by
          have := map_mul (epsMod p k) (a : 𝔾 p) (a : 𝔾 p)⁻¹
          rw [mul_inv_cancel, map_one, ha.1, one_mul] at this
          simpa using this.symm
        refine ⟨e, ?_⟩
        have := coc a⁻¹ a
        rwa [inv_mul_cancel, one, ha.2, mul_zero, add_zero, eq_comm] at this }
  have ho : IsOpen (W : Set F'.G) :=
    ((locConst_epsMod (K := F'.K) k) {1}).inter ((locConst hη.1.1) {0})
  have hpow : ∃ m, ∀ x : F'.G, x ^ p ^ m ∈ W := by
    refine ⟨k + k, fun x => ?_⟩
    have e1 : ∀ x : F'.G, epsMod p k (x ^ p ^ k : F'.G) = 1 := fun x => by
      rw [Subgroup.coe_pow, map_pow, epsMod_apply, ← map_pow, ← sub_eq_zero, ← map_one (PadicInt.toZModPow (p := p) k), ← map_sub,
        toZModPow_eq_zero]
      have := dvd_sub_pow_of_dvd_sub (F'.mu _ x.2) k
      rw [one_pow] at this
      exact (pow_dvd_pow _ k.le_succ).trans this
    rw [pow_add, pow_mul]
    refine ⟨e1 _, ?_⟩
    generalize hy : x ^ p ^ k = y
    have ey : epsMod p k y = 1 := hy ▸ e1 x
    have : ∀ j : ℕ, η (y ^ j) = j • η y := fun j => by
      induction j with
      | zero => simp [one]
      | succ j ih => rw [pow_succ, coc, ih, Subgroup.coe_pow, map_pow, ey, one_pow, one_mul, succ_nsmul]
    rw [this, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have van : ∀ x : F'.G, F'.ε x = 1 → ψ' x = 0 → ξ (Fld.res l.le x) = 0 → η x = 0 := fun x a b c => by
    refine (detect h l W ho hpow (fun w hw x hx => ⟨?_, hη.2 w (fun e => hw (hTS e)) x hx⟩) (fun w hw hd hv x hx => ?_) a b c).2
    · rw [epsMod_apply, Place.eps_eq_one_of_mem_I (fun e => hw (hTS (hpT e))) hx, Units.val_one, map_one]
    · obtain ⟨m, hm⟩ := hV w hw hd hv
      have e : epsMod p k x = 1 := by
        rw [epsMod_apply, mem_epsKer.1 (hd.2 ⟨hx, l.le x.2⟩), Units.val_one, map_one]
      exact ⟨e, by rw [hm x hx, mu_apply, e, one_mul, sub_self]⟩
  have eg : epsMod p k g = 1 := by rw [epsMod_apply, hg, Units.val_one, map_one]
  obtain ⟨a, ha⟩ := Function.ne_iff.1 F'.σ_ne_zero
  obtain ⟨u, hu⟩ : IsUnit (F'.dε a) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]; exact ha
  have c1 : η (a * g * a⁻¹) = epsMod p k a * η g := by
    have e := coc a a⁻¹
    rw [mul_inv_cancel, one] at e
    rw [coc, coc, Subgroup.coe_mul, map_mul, eg, mul_one]
    linear_combination -e
  have c2 : η (a * g * a⁻¹ * g⁻¹) = 0 := by
    refine van _ ?_ ?_ ?_
    · rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, mul_inv_cancel]
    · simp only [t.hom.1, hom_inv t.hom.1]; ring
    · show (ξ ∘ Fld.res l.le) _ = 0
      simp only [t.hom'.1, hom_inv t.hom'.1]; ring
  have c3 : η (a * g * a⁻¹) = η g := by
    have e : epsMod p k (a * g * a⁻¹ * g⁻¹ : F'.G) = 1 := by
      rw [epsMod_apply]
      simp [hg]
    have := coc (a * g * a⁻¹ * g⁻¹) g
    rwa [inv_mul_cancel_right, c2, e, zero_add, one_mul] at this
  rw [c3] at c1
  have e : epsMod p k a = 1 + (F'.q : ZMod (p ^ k)) * PadicInt.toZModPow k (F'.dε a) := by
    rw [epsMod_apply, show (eps p a : ℤ_[p]) = _ from F'.ε_eq a, map_add, map_mul, map_one, map_natCast]
  rw [nsmul_eq_mul]
  refine ((u.isUnit.map (PadicInt.toZModPow (p := p) k)).mul_left_eq_zero).1 ?_
  rw [hu]
  linear_combination -c1 - η g * e

theorem eq_torsion {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (x : G)
    (hx : ∀ f : G →ₜ* Multiplicative ℤ_[p], f x = 1) : IsOfFinOrder x := by
  obtain ⟨m, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) G
  have h2 : (e x).2 = 1 := Multiplicative.toAdd.injective (funext fun i =>
    congrArg Multiplicative.toAdd (hx ((IsFiniteZpModule.coord i).comp ((ContinuousMonoidHom.snd _ _).comp (⟨e.toMulEquiv.toMonoidHom, e.continuous⟩ : G →ₜ* CommGroup.torsion G × Multiplicative (Fin m → ℤ_[p]))))))
  have : x = (e x).1 := by
    conv_lhs => rw [← e.symm_apply_apply x, ← Prod.mk.eta (p := e x), h2, he]
  exact this ▸ (e x).1.2

theorem fin_pi {ι : Type} [Finite ι] {G : ι → Type} [∀ i, CommGroup (G i)] (x : ∀ i, G i) (h : ∀ i, IsOfFinOrder (x i)) : IsOfFinOrder x := by
  have := Fintype.ofFinite ι
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨∏ i, orderOf (x i), Finset.prod_pos fun i _ => (h i).orderOf_pos, funext fun i => ?_⟩
  exact orderOf_dvd_iff_pow_eq_one.1 (Finset.dvd_prod_of_mem (fun i => orderOf (x i)) (Finset.mem_univ i))

theorem prod_apply {ι G M : Type} [Fintype ι] [Group G] [TopologicalSpace G] [CommGroup M] [TopologicalSpace M]
    [IsTopologicalGroup M] (f : ι → G →ₜ* M) (x : G) : (∏ i, f i) x = ∏ i, f i x :=
  map_prod ({ toFun := fun φ => φ x, map_one' := rfl, map_mul' := fun _ _ => rfl } : (G →ₜ* M) →* M) f _

theorem indep (h : IsTowers S ψ ξ) (l : IsLayer ψ n ψ') (t : IsTwin (S.above l.le) ψ' (ξ ∘ Fld.res l.le))
    (a : (S.above l.le).H) (ha : a ∈ (S.above l.le).U)
    (hl : ∀ v, IsOfFinOrder ((S.above l.le).proj v a) ∨ v.1.place.IsDeep F'.G ∧ ¬ Van ψ' v.1.place) : IsOfFinOrder a := by
  classical
  let S' : F'.Lev := S.above l.le
  let V : Set (Place p) := {w | w ∈ S ∧ w.IsDeep F.G ∧ Van ψ w}
  have stV : IsStable F'.G V := fun g hg w ⟨a, b, c⟩ => ⟨(S.smul_mem_iff (l.le hg)).2 a, b.smul (l.le hg), fun y hy => by
    have e : ψ ((⟨g, l.le hg⟩ : F.G)⁻¹ * y * ⟨g, l.le hg⟩) = 0 := c _ (by simpa using Place.mem_D_smul.1 hy)
    rw [h.hom.1, h.hom.1, hom_inv h.hom.1] at e
    linear_combination e⟩
  have hpV : ∀ w ∈ pPlaces p, w ∉ V := fun w hw a => a.2.1.1.not_mem_pPlaces hw
  have lT : IsLevel F'.G (S.set \ V) :=
    { stable := fun g hg w a => ⟨S'.isLevel.stable g hg w a.1, mt (stV.smul_mem_iff hg).1 a.2⟩
      finite := S.isLevel.finite.subset (Set.image_mono Set.sdiff_subset)
      pPlaces_subset := fun w hw => ⟨S.isLevel.pPlaces_subset hw, hpV w hw⟩ }
  have pQ : IsPrimeSet F'.G V := ⟨stV, S.isLevel.finite.subset (Set.image_mono fun _ a => a.1)⟩
  let ι := {v : S'.primes // v.1.place ∉ V}
  have reps : IsReps F'.G (S.set \ V) fun i : ι => i.1.1.place := by
    refine ⟨fun i => ⟨Lev.mem_primes _ |>.1 i.1.2, i.2⟩, fun w hw => ?_, fun i j g hg e => ?_⟩
    · refine ⟨⟨⟨F'.prime w, (S'.prime_mem_primes).2 hw.1⟩, ?_⟩, F'.prime_eq_iff.1 (F'.prime_place (F'.prime w)).symm⟩
      show (F'.prime w).place ∉ V
      rw [← F'.mover_smul, stV.smul_mem_iff (F'.mover_mem w)]; exact hw.2
    · exact Subtype.ext (Subtype.ext (by simpa only [F'.prime_smul hg, prime_place] using congrArg F'.prime e))
  refine fin_pi (G := fun v : S'.primes => v.1.H) a fun v₀ => ?_
  by_cases hv₀ : v₀.1.place ∈ V
  · exact (hl v₀).resolve_right fun a => a.2 (van_layer h l hv₀.1 hv₀.2.2).1
  refine eq_torsion (p := p) _ fun χ₀ => ?_
  let χ : ∀ v : S'.primes, v.1.H →ₜ* Multiplicative ℤ_[p] := Pi.mulSingle v₀ χ₀
  obtain ⟨f, hf, hun⟩ := extend_padic (K := F'.K) F'.odd (E.complex.mono F'.le) lT pQ Set.disjoint_sdiff_left reps
    (fun _ => .univ) F'.q (fun k η hη hB _ => kills h l t lT.pPlaces_subset Set.sdiff_subset k η hη
      fun w a b c => hB w ⟨a, b, c⟩) fun i => (χ i.1).comp (ArtinSoluble.toCl _ _)
  have has : S'.Has f.toMonoidHom := (S'.has_iff_continuous f.toMonoidHom).2 ⟨f.continuous, fun w hw g hg =>
    hun w (fun e => hw (e.elim And.left And.left)) g hg⟩
  let Φ : S'.LevelClassGroup →* Multiplicative ℤ_[p] := QuotientGroup.lift (clKer F'.G S'.set) f.toMonoidHom has
  have hΦ : ∏ v : S'.primes, Φ (Cl.map inf_le_right (Set.subset_univ _) (S'.proj v a)) = 1 := by
    have e : S'.art a = 1 := ha
    rw [Lev.art, Lev.lift, prod_apply] at e
    rw [← map_prod]
    exact (congrArg Φ e).trans (map_one Φ)
  rw [Finset.prod_eq_single v₀] at hΦ
  rotate_left
  · intro v _ hv
    by_cases hvV : v.1.place ∈ V
    · have ht : IsOfFinOrder (S'.proj v a) := (hl v).resolve_right fun a => a.2 (van_layer h l hvV.1 hvV.2.2).1
      exact ((Φ.comp (Cl.map inf_le_right (Set.subset_univ S'.set)).toMonoidHom).isOfFinOrder ht).eq_one'
    · obtain ⟨x, hx⟩ := ArtinSoluble.toCl_surjective _ _ (S'.proj v a)
      rw [← hx]
      refine Eq.trans ?_ ((hf ⟨v, hvV⟩ ⟨x, x.2.2⟩ x.2.1 trivial).trans ?_)
      · exact congrArg f (Subtype.ext (by simp))
      · simp [χ, Pi.mulSingle_eq_of_ne hv]
  · simp
  obtain ⟨x, hx⟩ := ArtinSoluble.toCl_surjective _ _ (S'.proj v₀ a)
  rw [← hx] at hΦ
  have e := (hf ⟨v₀, hv₀⟩ ⟨x, x.2.2⟩ x.2.1 trivial).symm.trans ((congrArg f (Subtype.ext (by simp))).trans hΦ)
  show χ₀ (S'.proj v₀ a) = 1
  rw [← hx]
  have e' : χ₀ (ArtinSoluble.toCl _ _ x) ^ F'.q = 1 := by simpa [χ] using e
  refine Multiplicative.toAdd.injective ?_
  have := congrArg Multiplicative.toAdd e'
  rw [toAdd_pow, toAdd_one, nsmul_eq_mul] at this
  exact (mul_eq_zero.1 this).resolve_left F'.cast_q_ne_zero

end ArtinAllFieldsProofs.TowerLayerClassesUnits
