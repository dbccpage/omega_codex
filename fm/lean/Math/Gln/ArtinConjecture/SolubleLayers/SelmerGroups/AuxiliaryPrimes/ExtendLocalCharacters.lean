import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes.DetectingPrimes
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes.CyclicVanishing
noncomputable section
namespace ArtinSoluble.Aux.AuxiliaryPrimeExistence₃
open DiscreteCohomology Dual Filter Topology
set_option linter.unusedSectionVars false

theorem mem_of_ker_le {X : Type} [AddCommGroup X] [Finite X] {N : ℕ} [NeZero N]
    (L : AddSubgroup (X →+ ZMod N)) (ψ : X →+ ZMod N) (h : ∀ x, (∀ l ∈ L, l x = 0) → ψ x = 0) : ψ ∈ L := by
  classical
  have := Fintype.ofFinite X
  have : Finite (X →+ ZMod N) := .of_injective _ DFunLike.coe_injective
  have := Fintype.ofFinite L
  let e := ZMod.stdAddChar (N := N)
  have orth {Y : Type} [AddCommGroup Y] [Fintype Y] (f : Y →+ ZMod N) (hf : f ≠ 0) : ∑ y, e (f y) = 0 :=
    (AddChar.sum_eq_zero_iff_ne_zero (ψ := e.compAddMonoidHom f)).2 fun h0 =>
      hf (AddMonoidHom.ext fun y => ZMod.injective_stdAddChar (by simpa using congr($h0 y)))
  by_contra hc
  have h1 : ∑ l : L, ∑ x, e ((l.1 - ψ) x) = 0 :=
    Finset.sum_eq_zero fun l _ => orth _ (sub_ne_zero.2 fun e => hc (e ▸ l.2))
  have h2 (x : X) : ∑ l : L, e ((l.1 - ψ) x) = ((if ∀ l ∈ L, l x = 0 then Fintype.card L else 0 : ℕ) : ℂ) := by
    split_ifs with hx
    · simp [h x hx, fun l : L => hx l l.2]
    · have : ∑ l : L, e (l.1 x) = 0 :=
        orth ((AddMonoidHom.eval x).comp L.subtype) fun e => hx fun l hl => congr($e ⟨l, hl⟩)
      simp [sub_eq_add_neg, AddChar.map_add_eq_mul, ← Finset.sum_mul, this]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ => h2 x, ← Nat.cast_sum, Nat.cast_eq_zero,
    Finset.sum_eq_zero_iff] at h1
  simpa using h1 0 (Finset.mem_univ _)

variable {p : ℕ} [hp : Fact p.Prime] {K : LimitField p} {S T Q : Set (Place p)} {H : Subgroup (𝔾 p)}
  {n : ℕ} {w : Place p} {ι : Type} {v : ι → Place p} {h : K.toSubgroup → ZMod (p ^ n)}

variable (K n) in
def triv : Representation ℤ K.toSubgroup (ZMod (p ^ n)) := 1

@[simp] theorem triv_apply (g : K.toSubgroup) (x : ZMod (p ^ n)) : triv K n g x = x := rfl

theorem isPairing : IsPairing (triv K n) (mu K n) AddMonoidHom.mul :=
  ⟨.zmod n, fun g x y => by simp [pmul_zmod, epsMod_apply, mul_left_comm]⟩

theorem isDual : IsDual (triv K n) (mu K n) AddMonoidHom.mul :=
  ⟨isPairing, ⟨inferInstance, fun _ => ⟨default, fun _ _ => rfl⟩, IsTorsionKilledByPow.zmod n⟩, isFin_mu, inferInstance,
    fun x h => by simpa using h 1, fun x h => by simpa using h 1⟩

open Classical in
def localCharCocycle (f : ↥(H ⊓ K) →ₜ* Multiplicative (ZMod (p ^ n))) (g : K.toSubgroup) : ZMod (p ^ n) :=
  if hg : ↑g ∈ H then (f ⟨g, hg, g.2⟩).toAdd else 0

theorem coc_apply_eq_toAdd (f : ↥(H ⊓ K) →ₜ* Multiplicative (ZMod (p ^ n))) {g : K.toSubgroup} (hg : ↑g ∈ H) :
    localCharCocycle f g = (f ⟨g, hg, g.2⟩).toAdd := dif_pos hg

theorem coc_mem_Z1_triv (f : ↥(H ⊓ K) →ₜ* Multiplicative (ZMod (p ^ n))) : localCharCocycle f ∈ Z1 (triv K n) H := by
  have e (a b : K.toSubgroup) (ha : ↑a ∈ H) (hb : ↑b ∈ H) : localCharCocycle f (a * b) = localCharCocycle f a + localCharCocycle f b := by
    rw [coc_apply_eq_toAdd f ha, coc_apply_eq_toAdd f hb, coc_apply_eq_toAdd f (g := a * b) (H.mul_mem ha hb), ← toAdd_mul, ← map_mul]; rfl
  obtain ⟨U, hU⟩ := exists_open (((IsLocallyConstant.iff_continuous f).2 f.continuous).eventually_eq 1)
  refine ⟨⟨U, fun a u ha hu h => ?_⟩, e⟩
  rw [e a u ha hu, coc_apply_eq_toAdd f hu, show f _ = f 1 from hU ⟨u, hu, u.2⟩ h, map_one, toAdd_one, add_zero]

theorem reps_sum {κ : Type} {u : κ → Place p} (hv : IsReps K T v) (hu : IsReps K Q u) (hT : IsStable K T)
    (hd : Disjoint T Q) : IsReps K (T ∪ Q) (Sum.elim v u) := by
  refine ⟨Sum.rec (fun i => .inl (hv.mem i)) fun j => .inr (hu.mem j),
    fun w hw => Sum.exists.2 (hw.imp (hv.surj w) (hu.surj w)), ?_⟩
  rintro (i | i) (j | j) g hg e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
  · rw [hv.inj i j g hg e]
  · exact (Set.disjoint_left.1 hd (e ▸ hT g hg _ (hv.mem i)) (hu.mem j)).elim
  · exact (Set.disjoint_left.1 hd ((hT.smul_mem_iff hg).1 (e ▸ hv.mem j)) (hu.mem i)).elim
  · rw [hu.inj i j g hg e]

def Orth (w : Place p) (E : Set (𝔾 p)) (h : K.toSubgroup → ZMod (p ^ n)) : Prop :=
  ∀ y ∈ Z1 (triv K n) w.D, (∀ g : K.toSubgroup, ↑g ∈ E → y g = 0) → pair w AddMonoidHom.mul y h = 0

theorem extend_cocycle [Finite ι] (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hv : IsReps K S v)
    (E : ι → Set (𝔾 p)) (x : ∀ i, Z1 (triv K n) (v i).D)
    (h0 : ∀ h ∈ Z1S (mu K n) S, (∀ i, Orth (v i) (E i) h) → ∀ i, pair (v i) AddMonoidHom.mul (x i).1 h = 0) :
    ∃ F ∈ Z1S (triv K n) S, ∀ i (g : K.toSubgroup), ↑g ∈ (v i).D → ↑g ∈ E i → F g = (x i).1 g := by
  classical
  have := Fintype.ofFinite ι
  have := finite_Z1S (isFin_mu (n := n)) hS.toIsPrimeSet
  have loc (h : Z1S (mu K n) S) (i) : h.1 ∈ Z1 (mu K n) (v i).D := Z1_anti le_top h.2.1
  let ψ : (∀ i, Z1 (triv K n) (v i).D) →+ Z1S (mu K n) S →+ ZMod (p ^ n) :=
    .mk' (fun y => .mk' (fun h => ∑ i, pair (v i) AddMonoidHom.mul (y i).1 h.1) fun a b =>
      (Finset.sum_congr rfl fun i _ => pair_add_right isPairing (y i).2 (loc a i) (loc b i)).trans
        Finset.sum_add_distrib) fun a b => AddMonoidHom.ext fun h =>
      (Finset.sum_congr rfl fun i _ => pair_add_left isPairing (a i).2 (b i).2 (loc h i)).trans
        Finset.sum_add_distrib
  have hψ (y h) : ψ y h = ∑ i, pair (v i) AddMonoidHom.mul (y i).1 h.1 := rfl
  let L : AddSubgroup (∀ i, Z1 (triv K n) (v i).D) :=
    { carrier := {y | ∀ i (g : K.toSubgroup), ↑g ∈ E i → (y i).1 g = 0}
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun a b i g hg => by simp [a i g hg, b i g hg]
      neg_mem' := fun a i g hg => by simp [a i g hg] }
  obtain ⟨y, hy, e⟩ := mem_of_ker_le (L.map ψ) (ψ x) fun h hh =>
    Finset.sum_eq_zero fun i _ => h0 h h.2 (fun i y hy hE => by
      have := hh _ ⟨Pi.single i ⟨y, hy⟩, fun j g hg => by
        rcases eq_or_ne j i with rfl | hj
        · rw [Pi.single_eq_same]; exact hE g hg
        · rw [Pi.single_eq_of_ne hj]; rfl, rfl⟩
      rwa [hψ, Fintype.sum_eq_single i fun j hj => by
        rw [Pi.single_eq_of_ne hj]; exact pair_eq_zero_left isPairing (zero_mem _) (loc h j),
        Pi.single_eq_same] at this) i
  obtain ⟨F, hF, hB⟩ := exists_global hK hS hv isDual (fun _ _ _ _ _ => rfl) (fun i => ((x - y) i).1)
    (fun i => ((x - y) i).2) fun h hh => by rw [← hψ _ ⟨h, hh⟩, map_sub, e, sub_self]; rfl
  refine ⟨F, hF, fun i g hg hE => ?_⟩
  obtain ⟨m, hm⟩ := hB i
  simpa [hy i g hE, sub_eq_zero] using hm g hg

theorem extend_mod [Finite ι] (hK : TotallyComplex K.toSubgroup) (hT : IsLevel K T) (hQ : IsPrimeSet K Q)
    (hd : Disjoint T Q) (hv : IsReps K T v) (E : ι → Set (𝔾 p))
    (f : ∀ i, ↥((v i).D ⊓ K) →ₜ* Multiplicative (ZMod (p ^ n)))
    (h0 : ∀ h ∈ Z1S (mu K n) T, (∀ w ∈ Q, h ∈ B1 (mu K n) w.D) → (∀ i, Orth (v i) (E i) h) →
      ∀ i, pair (v i) AddMonoidHom.mul (localCharCocycle (f i)) h = 0) :
    ∃ F ∈ Z1S (triv K n) (T ∪ Q), ∀ i (g : K.toSubgroup) (hg : ↑g ∈ (v i).D), ↑g ∈ E i →
      F g = (f i ⟨g, hg, g.2⟩).toAdd := by
  obtain ⟨k, u, hu⟩ := hQ.exists_reps
  obtain ⟨F, hF, e⟩ := extend_cocycle (n := n) hK (hT.union hQ) (reps_sum hv hu hT.stable hd)
    (Sum.elim E fun _ => ∅) (Sum.rec (fun i => ⟨_, coc_mem_Z1_triv (f i)⟩) fun _ => 0) (by
      rintro h hh ho (i | j)
      swap; exact pair_eq_zero_left isPairing (zero_mem _) (Z1_anti le_top hh.1)
      have hB (w) (hw : w ∈ Q) : h ∈ B1 (mu K n) w.D := by
        obtain ⟨j, g, hg, rfl⟩ := hu.surj w hw
        lift g to K.toSubgroup using hg
        have hl : h ∈ Z1 (mu K n) (u j).D := Z1_anti le_top hh.1
        obtain ⟨m, hm⟩ := mem_B1_of_pair isDual.flip hl fun y hy => by
          rw [pair_flip isPairing hy hl, neg_eq_zero]; exact ho (.inr j) y hy fun _ e => e.elim
        refine ⟨epsMod p n g * m - h g, fun a ha => ?_⟩
        have e1 := hm (g⁻¹ * a * g) (Place.mem_D_smul.1 ha)
        have e2 := mu_cocycle hh.1 g (g⁻¹ * a * g)
        have e3 : epsMod p n (g⁻¹ * a * g : K.toSubgroup) = epsMod p n a := by
          rw [epsMod_apply, epsMod_apply]; congr 2; simp
        rw [e1, show g * (g⁻¹ * a * g) = a * g by group, mu_cocycle hh.1, mu_apply, e3] at e2
        rw [mu_apply]; linear_combination e2
      refine h0 h ⟨hh.1, fun w hw g hg => ?_⟩ hB (fun i => ho (.inl i)) i
      by_cases hwQ : w ∈ Q
      · obtain ⟨m, hm⟩ := hB w hwQ
        simpa [epsMod_apply, Place.eps_eq_one_of_mem_I (fun e => hw (hT.pPlaces_subset e)) hg] using
          hm g (w.I_le_D hg)
      · exact hh.2 w (not_or_intro hw hwQ) g hg)
  exact ⟨F, hF, fun i g hg hE => (e (.inl i) g hg hE).trans (coc_apply_eq_toAdd (f i) hg)⟩

theorem exists_limit (hS : IsPrimeSet K S) (F : ∀ n, K.toSubgroup → ZMod (p ^ n))
    (hF : ∀ n, F n ∈ Z1S (triv K n) S) : ∃ E : K.toSubgroup →ₜ* Multiplicative ℤ_[p],
      ∀ g (a : ℤ_[p]), (∀ n, F n g = PadicInt.toZModPow n a) → E g = .ofAdd a := by
  choose l hl using fun n => ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) n)
  have big (k : ℕ) : ∀ᶠ n in NatHyperfilter, k ≤ n := Nat.hyperfilter_le_atTop (eventually_ge_atTop k)
  have cast {k n} (hk : k ≤ n) (x) :
      PadicInt.toZModPow k (l n x) = ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k)) x := by
    rw [← PadicInt.zmod_cast_comp_toZModPow _ _ hk, RingHom.comp_apply, hl]
  let E (g) := ulim fun n => l n (F n g)
  have hE (k g) : ∀ᶠ n in NatHyperfilter, PadicInt.toZModPow k (l n (F n g)) = PadicInt.toZModPow k (E g) :=
    (tendsto_ultralimit _).eventually (((IsLocallyConstant.iff_continuous _).2 (continuous_red k)).eventually_eq _)
  have mem (k) : (fun g => PadicInt.toZModPow k (E g)) ∈ Z1S (triv K k) S := by
    have := finite_Z1S (isDual (n := k)).left hS
    refine (Set.toFinite (Z1S (triv K k) S : Set (K.toSubgroup → ZMod (p ^ k)))).isClosed.mem_of_tendsto
      (f := fun n g => PadicInt.toZModPow k (l n (F n g))) (b := NatHyperfilter)
      (tendsto_pi_nhds.2 fun g => tendsto_nhds_of_eventually_eq (hE k g)) ((big k).mono fun n hk => ?_)
    simp only [cast hk]
    exact ⟨⟨(hF n).1.1.comp₂ (hF n).1.1 fun x _ => ZMod.castHom _ _ x, fun a b ha hb => by
      simp only [(hF n).1.2 a b ha hb, triv_apply, map_add]⟩, fun w hw g hg => by
      simp only [(hF n).2 w hw g hg, map_zero]⟩
  have add (a b) : E (a * b) = E a + E b := PadicInt.ext_of_toZModPow.1 fun k => by
    simpa using (mem k).1.2 a b trivial trivial
  have cont : Continuous E := Metric.continuous_iff'.2 fun a δ hδ => by
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hδ
    exact ((locConst (mem k).1.1).eventually_eq a).mono fun b hb => (toZModPow_eq_iff.1 hb).trans_lt hk
  refine ⟨⟨MonoidHom.mk' (fun g => .ofAdd (E g)) add, cont⟩, fun g a ha =>
    (PadicInt.ext_of_toZModPow (x := E g) (y := a)).1 fun k => ?_⟩
  obtain ⟨n, hk, e⟩ := ((big k).and (hE k g)).exists
  rw [← e, cast hk, ha, ← RingHom.comp_apply, PadicInt.zmod_cast_comp_toZModPow _ _ hk]

theorem pair_red (h2 : p ≠ 2) (hh : h ∈ Z1 (mu K n) ⊤) {c : ℕ}
    (h0 : ∀ g : K.toSubgroup, eps p g = 1 → c • h g = 0) (f : ↥(w.D ⊓ K) →ₜ* Multiplicative ℤ_[p]) :
    pair w AddMonoidHom.mul (localCharCocycle ((red p n).comp (f ^ c))) h = 0 := by
  have one (m) (g : K.toSubgroup) : epsMod p m g = 1 ↔ (p : ℤ_[p]) ^ m ∣ eps p g - 1 := by
    rw [← toZModPow_eq_zero, map_sub, map_one, sub_eq_zero, epsMod_apply]
  have anti {k m} (hk : k ≤ m) {g : K.toSubgroup} (e : epsMod p m g = 1) : epsMod p k g = 1 :=
    (one _ _).2 ((pow_dvd_pow _ hk).trans ((one _ _).1 e))
  obtain ⟨e, he⟩ := ((isClosed_discrete {x | c • x ≠ 0}).preimage (locConst hh.1).continuous).isCompact.elim_directed_cover
    (fun m => {g : K.toSubgroup | epsMod p m g ≠ 1}) (fun m => locConst_epsMod m {1}ᶜ)
    (fun g hg => Set.mem_iUnion.2 (not_forall.1 fun e => hg (h0 g (Units.ext
      (PadicInt.ext_of_toZModPow.1 fun m => (e m).trans (map_one _).symm)))))
    (Monotone.directed_le fun k m hk g hg e => hg (anti hk e))
  obtain ⟨j, hj⟩ : ∃ j : ZMod (p ^ n) →+ ZMod (p ^ (n + e)), Function.Injective j := by
    have k (m : ℤ) : zmultiplesHom _ ((p : ZMod (p ^ (n + e))) ^ e) m = 0 ↔ (m : ZMod (p ^ n)) = 0 := by
      rw [show zmultiplesHom _ ((p : ZMod (p ^ (n + e))) ^ e) m = ((m * p ^ e : ℤ) : ZMod (p ^ (n + e))) by simp,
        ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, Nat.cast_pow, pow_add]
      exact mul_dvd_mul_iff_right (by simp [hp.out.ne_zero])
    exact ⟨ZMod.lift _ ⟨_, (k _).2 (by rw [Int.cast_natCast, ZMod.natCast_self])⟩,
      (ZMod.lift_injective _).2 fun m => (k m).1⟩
  have lin (a : ℤ_[p]) (x) : j (PadicInt.toZModPow n a * x) = PadicInt.toZModPow (n + e) a * j x := by
    rw [← pmul_zmod, ← pmul_zmod, map_pmul (.zmod _) (.zmod _)]
  obtain ⟨m, hm⟩ := coboundary_of_vanish h2 ((epsMod p (n + e)).comp K.toSubgroup.subtype)
    (h := fun g => j (c • h g)) (fun a b => by
      simp only [mu_cocycle hh, map_nsmul, map_add, MonoidHom.comp_apply, Subgroup.subtype_apply,
        epsMod_apply, lin]; ring)
    fun g hg => (map_eq_zero_iff j hj).2 (by_contra fun hc => he hc (anti (Nat.le_add_left e n) hg))
  rw [← map_eq_zero_iff j hj, ← pair_map isPairing (coc_mem_Z1_triv _) (Z1_anti le_top hh) (.zmod _) j AddMonoidHom.mul
    (localCharCocycle ((red p (n + e)).comp f)) (fun g => j (c • h g))]
  · exact pair_eq_zero_right isPairing (coc_mem_Z1_triv _) ⟨m, fun g _ => by rw [mu_apply]; exact hm g⟩
  · intro a b ha _
    rw [coc_apply_eq_toAdd _ ha, coc_apply_eq_toAdd _ ha]
    change PadicInt.toZModPow _ (f _).toAdd * _ = j (PadicInt.toZModPow _ ((f ^ c) _).toAdd * _)
    rw [lin, ContinuousMonoidHom.pow_apply, toAdd_pow, map_nsmul, map_nsmul]; ring

theorem extend_padic [Finite ι] (h2 : p ≠ 2) (hK : TotallyComplex K.toSubgroup) (hT : IsLevel K T)
    (hQ : IsPrimeSet K Q) (hd : Disjoint T Q) (hv : IsReps K T v) (E : ι → Set (𝔾 p)) (c : ℕ)
    (h0 : ∀ n, ∀ h ∈ Z1S (mu K n) T, (∀ w ∈ Q, h ∈ B1 (mu K n) w.D) → (∀ i, Orth (v i) (E i) h) →
      ∀ g : K.toSubgroup, eps p g = 1 → c • h g = 0) (f : ∀ i, ↥((v i).D ⊓ K) →ₜ* Multiplicative ℤ_[p]) :
    ∃ F : K.toSubgroup →ₜ* Multiplicative ℤ_[p],
      (∀ i (g : K.toSubgroup) (hg : ↑g ∈ (v i).D), ↑g ∈ E i → F g = f i ⟨g, hg, g.2⟩ ^ c) ∧
      ∀ w ∉ T ∪ Q, ∀ g : K.toSubgroup, ↑g ∈ w.I → F g = 1 := by
  choose F hF e using fun n => extend_mod hK hT hQ hd hv E (fun i => (red p n).comp (f i ^ c))
    fun h hh hB ho i => pair_red h2 hh.1 (h0 n h hh hB ho) (f i)
  obtain ⟨G, hG⟩ := exists_limit (hT.union hQ).toIsPrimeSet F hF
  refine ⟨G, fun i g hg hE => ?_, fun w hw g hg => hG g 0 fun n => by rw [(hF n).2 w hw g hg, map_zero]⟩
  rw [← ContinuousMonoidHom.pow_apply]
  exact hG g ((f i ^ c) _).toAdd fun n => e n i g hg hE

end ArtinSoluble.Aux.AuxiliaryPrimeExistence₃
