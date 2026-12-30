import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Tower.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
noncomputable section
namespace ArtinSoluble.R.LayerTower
open Setting
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S Z Q : Set (Place p)} {w : Place p} {q n : ℕ}

omit [Fact p.Prime] in
theorem exists_level (h : (Place.char '' S).Finite) : ∃ T, IsLevel ⊤ T ∧ S ⊆ T :=
  ⟨pPlaces p ∪ Place.char ⁻¹' (Place.char '' S), (isLevel_pPlaces _).union
    ⟨fun g _ w hw => by simpa using hw, h.subset (Set.image_preimage_subset _ _)⟩, fun w hw => .inr ⟨w, hw, rfl⟩⟩

theorem gw {U : LimitField p} (hU : U ≤ D.K) (hS : IsLevel U S) (hq : q = p ^ n) :
    ∃ Q, IsPrimeSet U Q ∧ (∀ w ∈ Q, D.Good w ∧ w.IsMoving ∧ w ∉ S) ∧ Aux.Onto U (ZMod q) S Q := by
  subst hq
  obtain ⟨Q, hQ, h⟩ := Aux.grunwald_wang (𝒜 := {g | D.IsNontrivialInGamma g}) D.p_ne_two (D.K_complex.mono hU) hS n
    ((Aux.Generates.compl (M := D.toΓ.toMonoidHom.ker.map (Subgroup.subtype _)) fun h => by
      obtain ⟨x, hx, -, he, hg⟩ := D.exists_goodElt (one_mem _) U
      obtain ⟨y, hy, rfl⟩ := @h x ⟨hx, by simp [Aux.epsMod, he]⟩
      rw [one_mul] at hg
      exact hg.2 hy).mono fun g hg hN => ⟨hU hN.1, fun e => hg ⟨_, e, rfl⟩⟩)
  refine ⟨Q, hQ.primeSet, fun w hw => ⟨?_, hQ.isMoving hw, by simpa using hQ.avoid w hw 1⟩, h⟩
  obtain ⟨r, -, ⟨g, hg, rfl⟩, hr, -, -, ho⟩ := hQ.frob w hw
  exact (D.good_smul (D.K_le_F (hU hg))).2 ⟨hr.moving.not_mem_pPlaces, _, hr.isFrob.mem_D, ho D.isOpen_goodElt⟩

structure IsAnticyclotomicSplit (Z : Set (Place p)) (C : D.Layer) : Prop where
  isAnticyclotomic : C.IsAnticyclotomic₂
  split : ∀ v ∈ Z, v.Split D.Kω C.U

theorem anti_conj {A : Type} [CommGroup A] (ν : D.GK →* A) (hν : ∀ g, ν (D.cK g) = (ν g)⁻¹) {g : 𝔾 p}
    (hg : g ∈ D.Kc) (x : D.GK) : ν (D.conjGaloisGroupK g (D.basicData_Kc_le_F hg) x) = 1 ↔ ν x = 1 := by
  rcases D.mem_Kc.1 hg with h | h
  · rw [show D.conjGaloisGroupK g (D.basicData_Kc_le_F hg) x = ⟨g, h⟩ * x * (⟨g, h⟩ : D.GK)⁻¹ from rfl]; simp
  · rw [show D.conjGaloisGroupK g (D.basicData_Kc_le_F hg) x = D.cK (⟨_, h⟩ * x * (⟨_, h⟩ : D.GK)⁻¹) by
      ext; simp only [coe_conjGaloisGroupK, coe_conj_complexConjugation, Subgroup.coe_mul, Subgroup.coe_inv]; group, hν]
    simp

theorem exists_layer (hq : q = p ^ n) (ν : D.GK →ₜ* Multiplicative (ZMod q)) (hν : ∀ g, ν (D.cK g) = (ν g)⁻¹)
    (hu : ∀ v ∉ pPlaces p, ¬ D.Good v → ∀ x : D.GK, (x : 𝔾 p) ∈ v.I → ν x = 1) :
    ∃ C : D.Layer, C.IsAnticyclotomic₂ ∧ ∀ x : D.GK, (x : 𝔾 p) ∈ C.U ↔ (x : 𝔾 p) ∈ D.Kω ∧ ν x = 1 := by
  let U : LimitField p := D.Kω ⊓ ⟨ν.toMonoidHom.ker.map (Subgroup.subtype _),
    D.K.isOpen.isOpenMap_subtype_val _ ((isOpen_discrete {1}).preimage ν.continuous)⟩
  have hU : ∀ x : D.GK, (x : 𝔾 p) ∈ U ↔ (x : 𝔾 p) ∈ D.Kω ∧ ν x = 1 := fun x =>
    and_congr_right fun _ => Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)
  have hc : ∀ g ∈ D.Kc, ∀ x ∈ U, g * x * g⁻¹ ∈ U := by
    rintro g hg _ ⟨h1, x, hx, rfl⟩
    exact (hU (D.conjGaloisGroupK g (D.basicData_Kc_le_F hg) x)).2 ⟨D.conj_mem_Kω (D.basicData_Kc_le_F hg) h1, (anti_conj ν.toMonoidHom hν hg x).2 hx⟩
  have hG : IsGalPExt p D.Kω.toSubgroup U.toSubgroup := ⟨U.isOpen, fun _ h => h.1,
    fun g hg => hc g (D.setting_le_conjugationFixedField (D.Kω_le_K hg)), n, fun g hg => (hU ((⟨g, D.Kω_le_K hg⟩ : D.GK) ^ p ^ n)).2
      ⟨pow_mem hg _, by rw [map_pow, ← hq]; apply Multiplicative.toAdd.injective; simp⟩⟩
  refine ⟨⟨U, inf_le_left, hG.proPKer_le, hc, fun v hv hg x hx =>
    (hU ⟨x, hx.2⟩).2 ⟨(⊤ : D.Layer).unram v hv hg hx, hu v hv hg _ hx.1⟩⟩, ⟨fun g hg h hh => ?_, fun g hg => ?_⟩, hU⟩
  · exact (hU (⟨g, hg⟩ * ⟨h, hh⟩ * (⟨g, hg⟩ : D.GK)⁻¹ * (⟨h, hh⟩ : D.GK)⁻¹)).2
      ⟨(Layer.isAnticyclotomic_top (D := D)).abelian g hg h hh, by simp only [map_mul, map_inv]; simp⟩
  · exact (hU (D.cK ⟨g, D.Kω_le_K hg⟩ * (⟨g, D.Kω_le_K hg⟩ : D.GK))).2
      ⟨(Layer.isAnticyclotomic_top (D := D)).inverts g hg, by simp [hν]⟩

theorem exists_char (hq : q = p ^ n) (hZ : IsPrimeSet D.Kc Z) (hw : w ∈ pPlaces p ∨ D.Good w) (hwZ : w ∉ Z)
    (f : ↥(w.D ⊓ D.K) →ₜ* Multiplicative (ZMod q)) :
    ∃ (ν : D.GK →ₜ* Multiplicative (ZMod q)) (C : D.Layer), IsAnticyclotomicSplit Z C ∧
      (∀ x : D.GK, (x : 𝔾 p) ∈ C.U ↔ (x : 𝔾 p) ∈ D.Kω ∧ ν x = 1) ∧
      ∀ (x : D.GK) (hx : (x : 𝔾 p) ∈ w.D), ν x = f ⟨x, hx, x.2⟩ := by
  obtain ⟨S, hS, hs⟩ := exists_level (S := insert w Z) (by rw [Set.image_insert_eq]; exact hZ.finite.insert _)
  obtain ⟨Q, -, hQ, h⟩ := gw (le_refl D.K) (hS.mono le_top) hq
  obtain ⟨F, h1, h2, h3⟩ := h (fun _ : Unit => w) (fun _ => hs (.inl rfl)) (fun _ _ _ _ _ => rfl) fun _ => f
  have hFu : ∀ v ∉ pPlaces p, ¬ D.Good v → ∀ x : D.GK, (x : 𝔾 p) ∈ v.I → F x = 1 := by
    intro v hv hg x hx
    by_cases e : v ∈ S
    · refine h2 v e ?_ x (v.I_le_D hx)
      rintro _ ⟨g, hgK, rfl⟩
      rw [D.good_smul (D.K_le_F hgK)] at hg
      exact hw.elim (by simpa using hv) hg
    · exact h3 v (fun k => k.elim e fun k => hg (hQ v k).1) x hx
  have hFZ : ∀ v ∈ Z, ∀ x : D.GK, (x : 𝔾 p) ∈ v.D → F x = 1 := fun v hv => h2 v (hs (.inr hv)) (by
    rintro _ ⟨g, hg, rfl⟩
    exact hwZ ((hZ.stable.smul_mem_iff (D.setting_le_conjugationFixedField hg)).1 hv))
  obtain ⟨ν, hν⟩ : ∃ ν : D.GK →ₜ* Multiplicative (ZMod q), ∀ x, ν x = F x * (F (D.cK x))⁻¹ :=
    ⟨F * (F.comp D.cK)⁻¹, fun _ => rfl⟩
  obtain ⟨C, hC, hU⟩ := exists_layer hq ν (fun g => by
      have hc := D.N_le_K D.c_sq
      rw [hν, hν, show D.cK (D.cK g) = ⟨_, hc⟩ * g * (⟨_, hc⟩ : D.GK)⁻¹ by
        ext; simp only [coe_conj_complexConjugation, Subgroup.coe_mul, Subgroup.coe_inv]; group]
      simp)
    (fun v hv hg x hx => by
      simp [hν, hFu v hv hg x hx, hFu (D.c • v) (by simpa using hv) (by rwa [D.good_smul D.c_mem_F])
        (D.cK x) (by simpa using hx)])
  refine ⟨ν, C, ⟨hC, fun v hv x hx => (hU ⟨x, D.Kω_le_K hx.2⟩).2 ⟨hx.2, ?_⟩⟩, hU, fun x hx => ?_⟩
  · rw [hν, hFZ v hv _ hx.1, hFZ _ (hZ.stable _ D.conjugation_mem_conjugationFixedField v hv) _ (by simpa using hx.1)]; simp
  · rw [hν, h1 () x hx, h2 (D.c • w) (hS.stable _ trivial _ (hs (.inl rfl)))
      (fun _ => hw.elim D.c_notMem_prime_of_mem_pPlaces Good.c_notMem_prime) _ (by simpa using hx)]
    simp

theorem exists_kill (hq : q = p ^ n) (hZ : IsPrimeSet D.Kc Z) (hw : w ∈ pPlaces p ∨ D.Good w) (hwZ : w ∉ Z)
    (f : ↥(w.D ⊓ D.K) →ₜ* Multiplicative (ZMod q)) : ∃ C : D.Layer, IsAnticyclotomicSplit Z C ∧ ∀ x, x.1 ∈ C.U → f x = 1 :=
  let ⟨_, C, hC, hU, h⟩ := exists_char hq hZ hw hwZ f
  ⟨C, hC, fun x hx => (h ⟨x, x.2.2⟩ x.2.1).symm.trans ((hU ⟨x, x.2.2⟩).1 hx).2⟩

theorem IsAnticyclotomicSplit.exists_le {ι : Type} [Fintype ι] {C : ι → D.Layer} (h : ∀ i, IsAnticyclotomicSplit Z (C i)) :
    ∃ C', IsAnticyclotomicSplit Z C' ∧ ∀ i, C' ≤ C i :=
  ⟨Finset.univ.inf C, Finset.inf_induction ⟨Layer.isAnticyclotomic_top, fun _ _ => inf_le_right⟩
    (fun _ a _ b => ⟨a.1.inf b.1, fun v hv _ hx => ⟨a.2 v hv hx, b.2 v hv hx⟩⟩) fun i _ => h i,
    fun i => Finset.inf_le (Finset.mem_univ i)⟩

theorem IsAnticyclotomicSplit.exists_forall (hQ : (Place.char '' Q).Finite) (P : Place p → D.Layer → Prop)
    (hP : ∀ w ∈ Q, ∀ g ∈ D.K, ∀ C, ∀ C' ≤ C, P (g • w) C → P w C')
    (h : ∀ w ∈ Q, ∃ C, IsAnticyclotomicSplit Z C ∧ P w C) : ∃ C, IsAnticyclotomicSplit Z C ∧ ∀ w ∈ Q, P w C := by
  obtain ⟨m, v, hv⟩ := (isPrimeSet_primesOf D.K.toSubgroup hQ).exists_reps
  choose u hu g hg e using hv.mem
  choose C hC hPC using fun i => h _ (hu i)
  obtain ⟨C', hC', hle⟩ := IsAnticyclotomicSplit.exists_le hC
  refine ⟨C', hC', fun w hw => ?_⟩
  obtain ⟨i, k, hk, rfl⟩ := hv.surj w ⟨w, hw, 1, one_mem _, one_smul _ _⟩
  refine hP _ hw (k * g i)⁻¹ (inv_mem (mul_mem hk (hg i))) _ _ (hle i) ?_
  rw [← e, ← mul_smul k, inv_smul_smul]
  exact hPC i

theorem continuous_toZModPow (n : ℕ) : Continuous (PadicInt.toZModPow (p := p) n) := by
  refine continuous_of_continuousAt_zero _ (tendsto_nhds_of_eventually_eq ?_)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℤ_[p]) (zpow_pos hp (-n : ℤ))] with x hx
  rw [map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  simpa using hx

theorem I_le_K (hw : w.IsMoving) : w.I ≤ D.K := fun g hg => D.K_fixed g (hw.toAbsoluteGalois_eq_one_of_mem_inertia hg)

theorem eps_mod {g : 𝔾 p} (hg : g ∈ D.K) : PadicInt.toZModPow 1 (eps p g : ℤ_[p]) = 1 := by
  have : (eps p g : ℤ_[p]) - 1 ∈ RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
    rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    simp [D.eps_K g hg]
  simpa [sub_eq_zero] using this

def tameChar (w : Place p) (n : ℕ) (H : Subgroup (𝔾 p))
    (h : ∀ g ∈ H, PadicInt.toZModPow n (eps p g : ℤ_[p]) = 1) : H →ₜ* Multiplicative (ZMod (p ^ n)) :=
  ⟨MonoidHom.mk' (fun x => .ofAdd (PadicInt.toZModPow n (w.tame x))) fun a b => by
    simp [w.tame_mul, h a a.2],
    continuous_ofAdd.comp ((continuous_toZModPow n).comp (w.continuous_tame.comp continuous_subtype_val))⟩

theorem exists_ramified (hZ : IsPrimeSet D.Kc Z) (hQ : (Place.char '' Q).Finite) (n : ℕ)
    (h : ∀ w ∈ Q, D.Good w ∧ w ∉ Z ∧ ∀ g ∈ w.D ⊓ D.K, PadicInt.toZModPow n (eps p g : ℤ_[p]) = 1) :
    ∃ C : D.Layer, IsAnticyclotomicSplit Z C ∧ ∀ w ∈ Q, ∀ x ∈ w.I, x ∈ C.U → PadicInt.toZModPow n (w.tame x) = 0 := by
  refine IsAnticyclotomicSplit.exists_forall hQ _ (fun w hw g hg C C' l k x hx hC => ?_) fun w hw => ?_
  · have := k (g * x * g⁻¹) (by simpa using hx) (C.conj_mem g (D.setting_le_conjugationFixedField hg) x (l hC))
    rwa [Place.tame_smul, w.tame_conj g (Place.eps_eq_one_of_mem_I (h w hw).1.1 hx), map_mul,
      ((eps p g).isUnit.map _).mul_right_eq_zero] at this
  · obtain ⟨C, hC, k⟩ := exists_kill rfl hZ (.inr (h w hw).1) (h w hw).2.1 (tameChar w n _ (h w hw).2.2)
    exact ⟨C, hC, fun x hx e => k ⟨x, w.I_le_D hx, C.le_K e⟩ e⟩

theorem tame_pow (hw : w ∉ pPlaces p) {y : 𝔾 p} (hy : y ∈ w.I) (k : ℕ) : w.tame (y ^ k) = k * w.tame y := by
  induction k with
  | zero => simpa using w.tame_mul 1 1
  | succ k ih => rw [pow_succ', w.tame_mul, ih, Place.eps_eq_one_of_mem_I hw hy]; push_cast; ring

theorem exists_root (hw : w.IsMoving) {x : 𝔾 p} (hx : x ∈ w.I) (h : PadicInt.toZModPow 1 (w.tame x) = 0) :
    ∃ y ∈ w.I, y ^ p = x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one, Ideal.mem_span_singleton] at h
  obtain ⟨a, ha⟩ := h
  obtain ⟨y, hy, rfl⟩ := Place.tame_surjOn hw.not_mem_pPlaces a
  exact ⟨y, hy, hw.tame_injOn (pow_mem hy p) hx (by rw [tame_pow hw.not_mem_pPlaces hy, ha])⟩

theorem exists_char_ne {G : Type} [CommGroup G] [Finite G] {a : G} (ha : a ≠ 1) {k : ℕ} (hk : a ^ p ^ k = 1) :
    ∃ (n : ℕ) (f : G →* Multiplicative (ZMod (p ^ n))), f a ≠ 1 := by
  obtain ⟨ι, _, l, hl, e, ⟨φ⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (Additive G)
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 (φ.map_ne_zero_iff.2 (show Additive.ofMul a ≠ 0 from ha))
  let f : G →* Multiplicative (ZMod (l i ^ e i)) := MonoidHom.mk' (fun x => .ofAdd (φ (.ofMul x) i)) (by simp)
  have hf : f a ≠ 1 := hi
  obtain rfl : p = l i := by
    by_contra hne
    refine hf ((pow_eq_one_iff_of_coprime (Nat.coprime_pow_primes k (e i) Fact.out (hl i) hne)).1
      ⟨by rw [← map_pow, hk, map_one], Multiplicative.toAdd.injective ?_⟩)
    rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl
  exact ⟨_, f, hf⟩

theorem exists_absorb_abelian (hZ : IsPrimeSet D.Kc Z) {L : D.Layer} (hL : L.Abelian) :
    ∃ C : D.Layer, IsAnticyclotomicSplit Z C ∧ ∀ w ∉ pPlaces p, w ∉ Z → w.I ⊓ C.U ≤ L.U := by
  obtain ⟨S, hS, hu⟩ := L.U.exists_level
  obtain ⟨C, hC, h⟩ := IsAnticyclotomicSplit.exists_forall (Z := Z) (Q := {w ∈ S | D.Good w ∧ w ∉ Z})
    (hS.finite.subset (Set.image_mono fun _ h => h.1)) (fun w (C : D.Layer) => w.I ⊓ C.U ≤ L.U)
    (fun w _ g hg C C' l k x hx => by
      have := @k (g * x * g⁻¹) ⟨by simpa using hx.1, C.conj_mem g (D.setting_le_conjugationFixedField hg) x (l hx.2)⟩
      simpa [mul_assoc] using L.conj_mem g⁻¹ (D.setting_le_conjugationFixedField (inv_mem hg)) _ this)
    (fun w hw => by
      obtain ⟨k, hk⟩ := (Layer.isGalPExt (le_top : L ≤ ⊤)).pow_mem
      have : ∀ a : {a : L.Gal // a ≠ 1 ∧ a ^ p ^ k = 1}, ∃ C : D.Layer, IsAnticyclotomicSplit Z C ∧
          ∀ x : D.GK, (x : 𝔾 p) ∈ w.D → (x : 𝔾 p) ∈ C.U → L.toGal x ≠ a := fun a => by
        let _ : CommGroup L.Gal := { (inferInstance : Group L.Gal) with mul_comm := hL.mul_comm }
        obtain ⟨n, f, hf⟩ := exists_char_ne a.2.1 a.2.2
        have hc : Continuous (f.comp L.toGal) := by
          refine continuous_of_continuousAt_one _ (tendsto_nhds_of_eventually_eq ?_)
          filter_upwards [(L.U.isOpen.preimage (continuous_subtype_val (p := (· ∈ D.K.toSubgroup)))).mem_nhds
            (x := 1) (one_mem L.U)] with x hx
          simp [L.toGal_eq_one.2 hx]
        obtain ⟨C, hC, h⟩ := exists_kill rfl hZ (.inr hw.2.1) hw.2.2
          ⟨(f.comp L.toGal).comp (Subgroup.inclusion inf_le_right), hc.comp (continuous_subtype_val.subtype_mk _)⟩
        exact ⟨C, hC, fun x hx hxC e => hf (e ▸ h ⟨x, hx, x.2⟩ hxC)⟩
      choose C hC h using this
      obtain ⟨C', hC', l⟩ := IsAnticyclotomicSplit.exists_le hC
      refine ⟨C', hC', fun x hx => by_contra fun hn => ?_⟩
      exact h ⟨L.toGal ⟨x, C'.le_K hx.2⟩, mt L.toGal_eq_one.1 hn, by
        rw [← map_pow, L.toGal_eq_one]; exact hk x (C'.le_Kω hx.2)⟩ ⟨x, C'.le_K hx.2⟩ (w.I_le_D hx.1) (l _ hx.2) rfl)
  refine ⟨C, hC, fun w hw hwZ x hx => ?_⟩
  by_cases h1 : w ∈ S
  · by_cases h2 : D.Good w
    · exact h w ⟨h1, h2, hwZ⟩ hx
    · exact L.unram w hw h2 ⟨hx.1, C.le_K hx.2⟩
  · exact hu w h1 hx.1

end ArtinSoluble.R.LayerTower
