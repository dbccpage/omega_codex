import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
noncomputable section
namespace ArtinSoluble.L.Fam.LimitFieldTwists
open Filter Topology
open Z (IsFieldSeq IsSetSeq los los_eventually_forall los_eventually_imp)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} {L : LimitField p} {G : ℕ → Subgroup GQ} {S : Set (Place p)} {S' : ℕ → Set QPlace}
  {s : ℕ → GQ} {v : ℕ → QPlace} {n : ℕ} {X Y : Type}

theorem finite_roots (n0 : 0 < n) : {z : ℂ_[p] | z ^ n = 1}.Finite :=
  (Polynomial.nthRootsFinset n (1 : ℂ_[p])).finite_toSet.subset fun _ h => (Polynomial.mem_nthRootsFinset n0 _).2 h

theorem near_one (n0 : 0 < n) : ∀ᶠ z : ℂ_[p] in 𝓝 1, z ^ n = 1 → z = 1 :=
  mem_of_superset (((finite_roots n0).diff (t := {1})).isClosed.compl_mem_nhds (by simp)) fun _ h e => by_contra fun k => h ⟨e, k⟩

theorem roots_eq {l : Filter X} {a b : X → ℂ_[p]} (c : ℂ_[p]ˣ) (ha : Tendsto a l (𝓝 c)) (hb : Tendsto b l (𝓝 c)) (n0 : 0 < n)
    (e : ∀ᶠ m in l, a m ^ n = b m ^ n) : ∀ᶠ m in l, a m = b m := by
  have := ha.div hb c.ne_zero
  rw [div_self c.ne_zero] at this
  filter_upwards [this.eventually (near_one n0), e, hb.eventually_ne c.ne_zero] with m h e k
  exact eq_of_div_eq_one (h (by simp [div_pow, e, k]))

theorem exists_pow [Monoid X] [TopologicalSpace X] {χ : X →ₜ* ℂ_[p]ˣ} (f : IsOfFinOrder χ) : ∃ n > 0, ∀ x, (χ x : ℂ_[p]) ^ n = 1 :=
  f.exists_pow_eq_one.imp fun n h => ⟨h.1, fun x => by simpa using congrArg (fun χ : X →ₜ* ℂ_[p]ˣ => (χ x).1) h.2⟩

theorem lc [Monoid X] [TopologicalSpace X] {χ : X →ₜ* ℂ_[p]ˣ} (f : IsOfFinOrder χ) : IsLocallyConstant fun x => (χ x : ℂ_[p]) :=
  let ⟨_, n0, e⟩ := exists_pow f
  (IsLocallyConstant.iff_eventually_eq _).2 fun x => roots_eq (χ x) ((Units.continuous_val.comp χ.continuous).tendsto x) tendsto_const_nhds n0 (by simp [e])

theorem diagonal {P : ℕ → ℕ → X → Prop} (h : ∀ n, ∀ᶠ m in NatHyperfilter, ∃ x, ∀ j ≤ n, P j m x) : ∃ x : ℕ → X, ∀ n, ∀ᶠ m in NatHyperfilter, P n m (x m) := by
  classical
  have : Nonempty X := (h 0).exists.choose_spec.nonempty
  let Q := fun m n => ∃ x, ∀ j ≤ n, P j m x
  choose! x hx using fun m (h : Q m (Nat.findGreatest (Q m) m)) => h
  exact ⟨x, fun n => ((h n).and (Nat.hyperfilter_le_atTop (eventually_ge_atTop n))).mono fun m h =>
    hx m (Nat.findGreatest_spec h.2 h.1) n (Nat.le_findGreatest h.2 h.1)⟩

theorem near {P : 𝔾 p → Prop} (h : ∀ᶠ x in 𝓝 (ofSeq p s), P x) : ∀ᶠ m in NatHyperfilter, ∃ x, P x ∧ toAbsoluteGalois p x = s m := by
  have o : IsOpenMap (toAbsoluteGalois p) := (toAbsoluteGalois p).toMonoidHom.isOpenMap_of_sigmaCompact (fun g => ⟨ofAbsGaloisRat p g, by simp⟩) (toAbsoluteGalois p).continuous
  exact tendsto_ultralimit s (toAbsGaloisRat_ofSeq (p := p) s ▸ o.image_mem_nhds h)

theorem near_coset {a : 𝔾 p} (h : a⁻¹ * ofSeq p s ∈ L) : ∀ᶠ m in NatHyperfilter, ∃ x : L.toSubgroup, s m = toAbsoluteGalois p (a * x) :=
  (near (P := fun x => a⁻¹ * x ∈ L) ((L.isOpen.preimage (continuous_const.mul continuous_id)).mem_nhds h)).mono fun _ ⟨_, h, e⟩ => ⟨⟨_, h⟩, by simp [e]⟩

theorem near_mem (h : ofSeq p s ∈ L.toSubgroup) : ∀ᶠ m in NatHyperfilter, ∃ x : L.toSubgroup, s m = toAbsoluteGalois p x := by
  simpa only [one_mul] using near_coset (L := L) (a := 1) (s := s) (by simpa)

theorem tendsto_ofAbsGaloisRat {u : QPlace} (h : ∀ᶠ m in NatHyperfilter, s m ∈ u.D) : Tendsto (fun m => ofAbsGaloisRat p (s m)) NatHyperfilter (𝓝 (ofSeq p s)) := by
  have t := tendsto_ultralimit fun m => ofAbsGaloisRat p (s m)
  rwa [← Place.ofAbsGaloisRat_toGQ_of_mem_decomposition (v := u) (Z.ofSeq_mem_D (p := p) (v := fun _ => u) h), toAbsGaloisRat_ofSeq,
    tendsto_nhds_unique (tendsto_ultralimit s) ((((map_continuous (toAbsoluteGalois p)).tendsto _).comp t).congr (by simp)),
    Place.ofAbsGaloisRat_toGQ_of_mem_decomposition ((Place.ofQ p u).isClosed_D.mem_of_tendsto t (h.mono fun _ => Place.ofAbsGaloisRat_mem_D_ofQ.2))]

theorem moving_or (hs : ofSeq p s ∈ L.toSubgroup) (h : ∀ᶠ m in NatHyperfilter, s m ∈ (v m).I) :
    Tendsto v NatHyperfilter Z.almostAll ∨ ∀ᶠ m in NatHyperfilter, ∃ x y : L.toSubgroup, x.1 ∈ (Place.ofSeq p v).I ∧ s m = toAbsoluteGalois p (y⁻¹ * x * y).1 := by
  refine or_iff_not_imp_left.2 fun k => ?_
  simp only [Z.almostAll, tendsto_comap_iff, tendsto_atTop, not_forall, ← Ultrafilter.eventually_not, not_le] at k
  obtain ⟨b, hb⟩ := k
  obtain ⟨l, -, hl⟩ := (Ultrafilter.eventually_exists_mem_iff (P := fun l m => (v m).char = l) (Set.finite_Iio b)).1 (hb.mono fun _ h => ⟨_, h, rfl⟩)
  obtain ⟨i, rfl⟩ := hl.exists
  obtain ⟨a, ha⟩ := (hl.mono fun _ h => QPlace.exists_smul_eq h).choice
  have hI : ∀ᶠ m in NatHyperfilter, (a * s * a⁻¹) m ∈ (v i).I := (h.and ha).mono fun m h => by simpa [← h.2, QPlace.mem_I_smul, mul_assoc] using h.1
  have t := ((tendsto_ofAbsGaloisRat (p := p) (hI.mono fun _ h => (v i).I_le_D h)).const_mul (ofSeq p a)⁻¹).mul_const (ofSeq p a)
  rw [show (ofSeq p a)⁻¹ * ofSeq p (a * s * a⁻¹) * ofSeq p a = ofSeq p s by simp [mul_assoc]] at t
  filter_upwards [t (L.isOpen.mem_nhds hs), hI, near_coset (L := L) (a := ofSeq p a) (s := a) (by simp)] with m h1 h2 ⟨y, e⟩
  refine ⟨⟨_, h1⟩, y, Place.mem_I_smul.1 ?_, by simp [e, mul_assoc]⟩
  rw [Place.ofSeq_smul, Place.ofSeq_congr ha]; exact Place.ofAbsGaloisRat_mem_I_ofQ.2 h2

theorem ae_char {T : Set ℕ} (h : T.Finite) : ∀ᶠ v in Z.almostAll, v.char ∉ T :=
  tendsto_comap.eventually (p := (· ∉ T)) (Nat.cofinite_eq_atTop ▸ h.eventually_cofinite_notMem)

theorem ae_out (hS : IsPrimeSet L.toSubgroup S) : ∀ᶠ v in Z.almostAll, Place.ofQ p v ∉ S :=
  (ae_char (hS.finite.preimage (f := fun n : ℕ => (Germ.const n : Germ (NatHyperfilter : Filter ℕ) ℕ)) fun _ _ _ _ => Germ.const_inj.1)).mono
    fun _ h k => h ⟨_, k, Place.char_ofSeq _⟩

def App (f : L.toSubgroup → X) (f' : ℕ → GQ → X) : Prop := ∀ s (h : ofSeq p s ∈ L.toSubgroup), ∀ᶠ m in NatHyperfilter, f' m (s m) = f ⟨_, h⟩

theorem App.eq {f : L.toSubgroup → X} {f'} (a : App f f') (s) (x : L.toSubgroup) (e : ofSeq p s = x) : ∀ᶠ m in NatHyperfilter, f' m (s m) = f x := by
  obtain ⟨x, h⟩ := x; subst e; exact a s h

theorem App.mul [Monoid X] {f : L.toSubgroup →* X} {f'} (a : App f f') (hG : IsFieldSeq L.toSubgroup G) :
    ∀ᶠ m in NatHyperfilter, ∀ x ∈ G m, ∀ y ∈ G m, f' m (x * y) = f' m x * f' m y := los_eventually_forall fun x hx => los_eventually_forall fun y hy => by
  rw [← hG] at hx hy
  filter_upwards [a x hx, a y hy, a.eq (x * y) (⟨_, hx⟩ * ⟨_, hy⟩) (map_mul ..)] with m h1 h2 h3
  rwa [h1, h2, ← map_mul]

theorem ofSeq_dec₀ (s : ℕ → PadicAbsoluteGaloisGroup₂ p) : ofSeq p (fun m => toAbsoluteGalois p (B.dec₀ (s m))) = B.dec₀ (ulim s) := by
  refine tendsto_nhds_unique (tendsto_ofAbsGaloisRat (u := B.toZ.inducedPlace 1) (.of_forall fun m => (B.toZ.mem_D_inducedPlace 1).2 ⟨s m, ?_⟩))
    ((((map_continuous B.dec₀).tendsto _).comp (tendsto_ultralimit s)).congr fun m => ?_) <;> simp [B.dec₀_eq, Z.Base.dec_apply]

variable {a : 𝔾 p} {γ : ℕ → GQ}

theorem ofSeq_dec (a) (s : ℕ → PadicAbsoluteGaloisGroup₂ p) : ofSeq p (fun m => (γ m)⁻¹ * toAbsoluteGalois p (B.dec₀ (s m)) * γ m) =
    (a⁻¹ * ofSeq p γ)⁻¹ * B.dec a (ulim s) * (a⁻¹ * ofSeq p γ) := by
  change ofSeq p (γ⁻¹ * (fun m => toAbsoluteGalois p (B.dec₀ (s m))) * γ) = _ * (a⁻¹ * B.dec₀ _ * a) * _
  rw [map_mul, map_mul, map_inv, ofSeq_dec₀]; group

theorem dec_mem (B : Base p) (hG : IsFieldSeq L.toSubgroup G) (h : a⁻¹ * ofSeq p γ ∈ L.toSubgroup) :
    ∀ᶠ m in NatHyperfilter, ∀ s, (γ m)⁻¹ * toAbsoluteGalois p (B.dec₀ s) * γ m ∈ G m ↔ B.dec a s ∈ L.toSubgroup := los fun s => by
  have t := ((map_continuous (B.dec a)).tendsto _).comp (tendsto_ultralimit s)
  have e := hG fun m => (γ m)⁻¹ * toAbsoluteGalois p (B.dec₀ (s m)) * γ m
  rw [ofSeq_dec a, mul_mem_cancel_right h, mul_mem_cancel_left (inv_mem h)] at e
  simp only [iff_def]
  exact (los_eventually_imp fun k => t (L.isOpen.mem_nhds (e.2 k))).and (los_eventually_imp fun k => e.1 (L.isClosed.mem_of_tendsto t k))

theorem App.dec [CommMonoid X] {f : L.toSubgroup →* X} {f'} (ap : App f f') (lc : IsLocallyConstant f) (B : Base p) (h : a⁻¹ * ofSeq p γ ∈ L.toSubgroup) :
    ∀ᶠ m in NatHyperfilter, ∀ s (x : L.toSubgroup), B.dec a s = x → f' m ((γ m)⁻¹ * toAbsoluteGalois p (B.dec₀ s) * γ m) = f x := los fun s => los_eventually_forall fun x e => by
  have : B.dec a (ulim s) = (ulim x).1 := tendsto_nhds_unique_of_eventuallyEq (((map_continuous (B.dec a)).tendsto _).comp (tendsto_ultralimit s))
    (tendsto_subtype_rng.1 (tendsto_ultralimit x)) e
  filter_upwards [ap.eq _ (⟨_, h⟩⁻¹ * ulim x * ⟨_, h⟩) ((ofSeq_dec (B := B) (γ := γ) a s).trans (by rw [this]; rfl)),
    (tendsto_ultralimit x).eventually (lc.eventually_eq _)] with m h1 h2
  rw [h1, h2, map_mul, mul_comm, ← map_mul, mul_inv_cancel_left]

theorem dec_rep (hG : IsFieldSeq L.toSubgroup G) {γ : B.PrimesAboveP L → ℕ → GQ} (h : ∀ v, B.pr L (ofSeq p (γ v)) = v) :
    ∀ᶠ m in NatHyperfilter, ∀ x : GQ, ∃! v, ∃ s, ∃ g ∈ G m, x = toAbsoluteGalois p (B.dec₀ s) * γ v m * g := los fun x => by
  have u : ∀ᶠ m in NatHyperfilter, ∀ v s, ∀ g ∈ G m, x m = toAbsoluteGalois p (B.dec₀ s) * γ v m * g → v = B.pr L (ofSeq p x) :=
    eventually_all.2 fun v => los fun s => los_eventually_forall fun g hg => los_eventually_imp fun e => .of_forall fun _ => (h v).symm.trans (B.pr_eq_iff_exists_mul.2 ⟨ulim s, _, (hG g).2 hg, by
      rw [← ofSeq_dec₀, ← map_mul, ← map_mul]; exact ofSeq_congr e⟩)
  obtain ⟨s, g, hg, e⟩ := B.pr_eq_iff_exists_mul.1 (h (B.pr L (ofSeq p x)))
  generalize B.pr L (ofSeq p x) = v at *
  filter_upwards [u, (hG (((fun _ => toAbsoluteGalois p (B.dec₀ s)) * γ v)⁻¹ * x)).1 (by
    rwa [map_mul, map_inv, map_mul, ofSeq_dec₀, tendsto_nhds_unique (tendsto_ultralimit fun _ => s) tendsto_const_nhds, e, inv_mul_cancel_left])] with m u k
  exact ⟨v, ⟨s, _, k, (mul_inv_cancel_left ..).symm⟩, fun w ⟨s, g, hg, e⟩ => u w s g hg e⟩

variable (B) in
theorem ae_le [o : B.Over L.toSubgroup] (hG : IsFieldSeq L.toSubgroup G) : ∀ᶠ m in NatHyperfilter, G m ≤ B.E ∧ G m ≤ B.F₀.fixingSubgroup :=
  .and (los_eventually_forall fun s h => (Z.toGQ_ofSeq_mem_iff_eventually B.E s).1 (o.le_E ((hG s).2 h)))
    (los_eventually_forall fun s h => (Z.toGQ_ofSeq_mem_iff_eventually ⟨_, B.F₀.fixingSubgroup_isOpen⟩ s).1 (o.le_E₀ ((hG s).2 h)))

end ArtinSoluble.L.Fam.LimitFieldTwists
