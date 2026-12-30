import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicCharacters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.Characters
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.TrivialCharacter
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.CentralCharacter
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.LimitFields.Sequences
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Characters
noncomputable section
namespace ArtinSoluble.L.Fam
open Filter Ultra Topology
open Z (Form IsFieldSeq IsSetSeq)
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {L L₁ : LimitField p} [B.Over L.toSubgroup] {χ ψ ν : Ch L}
  {χ' ψ' : ℕ → GQ → ℂ_[p]} {k l : GQ → ℤ} {G : ℕ → Subgroup GQ} {S S₀ : Set (Place p)} {S' : ℕ → Set QPlace} {π π₁ : ℕ → Form} {C : Coef p}
  {t : Bool}

open LimitFieldTwists
open ArtinSoluble.C.Zeta.LimitFieldCharacters (exists_fields ae_open)

theorem LimitFieldTwists.fin_comp {X Y : Type} [Monoid X] [Monoid Y] [TopologicalSpace X] [TopologicalSpace Y] {χ : X →ₜ* ℂ_[p]ˣ} (f : IsOfFinOrder χ)
    (j : Y →ₜ* X) : IsOfFinOrder (χ.comp j) := (MonoidHom.mk' (fun χ : X →ₜ* ℂ_[p]ˣ => χ.comp j) fun _ _ => rfl).isOfFinOrder f

theorem LimitFieldTwists.toCl_inertia {w} (n : w ∉ S) (g : L.toSubgroup) (m : g.1 ∈ w.I) : toCl _ S g = 1 :=
  (cl_coe ..).symm.trans (cl_eq_one_of_mem_ramKer (ArtinSoluble.I_le_ramKer _ n ⟨m, g.2⟩))

theorem LimitFieldTwists.ae_inertia {H : Subgroup GQ} (o : IsOpen (H : Set GQ)) : ∀ᶠ v in Z.almostAll, v.I ≤ H := by
  obtain ⟨S, hS, u⟩ := LimitField.exists_level (OpenSubgroup.comap (toAbsoluteGalois 2).toMonoidHom (toAbsoluteGalois 2).continuous ⟨H, o⟩)
  exact (ae_out (L := ⊤) hS.toIsPrimeSet).mono fun v n g m => by simpa using u _ n (Place.ofAbsGaloisRat_mem_I_ofQ.2 m)

theorem LimitFieldTwists.conj_res {H H₁ : Subgroup GQ} {α} (le : H ≤ B.E) (h : HasWt B H α k) (a : GQ) (m : ∀ g ∈ H₁, a * g * a⁻¹ ∈ H)
    (o : IsOpen (H₁ : Set GQ)) : HasWt B H₁ (fun g => α (a * g * a⁻¹)) fun g => k (g * a⁻¹) :=
  (h.conj (G₁ := H.comap (MulAut.conj a).toMonoidHom) le a fun _ => .rfl).res
    (fun g m => by simpa [mul_assoc] using (Subgroup.normal_of_index_eq_two B.index).conj_mem _ (le m) a⁻¹) m o

theorem IsLift.eqOn (h : IsLift B χ χ' k) (hG : IsFieldSeq L.toSubgroup G)
    (lim : ∀ s (h : ofSeq p s ∈ L.toSubgroup), Tendsto (fun m => ψ' m (s m)) NatHyperfilter (𝓝 (χ ⟨_, h⟩))) {n : ℕ} (n0 : 0 < n)
    (pw : ∀ᶠ m in NatHyperfilter, ∀ x : L.toSubgroup, toAbsoluteGalois p x ∈ G m → ψ' m (toAbsoluteGalois p x) ^ n = (χ x : ℂ_[p]) ^ n) :
    ∀ᶠ m in NatHyperfilter, Set.EqOn (χ' m) (ψ' m) (G m) := Z.los_eventually_forall fun s hs => by
  obtain ⟨a, a0, ha⟩ := h.pow
  have mem := (hG s).2 hs
  refine roots_eq _ (h.lim s mem) (lim s mem) (mul_pos a0 n0) ?_
  filter_upwards [ha G hG, pw, hs, near_mem mem] with m h1 h2 h3 ⟨x, e⟩
  rw [e] at h3 ⊢
  rw [pow_mul, pow_mul', h1 x h3, h2 x h3, pow_right_comm]

theorem IsLift.wt_mul (h : IsLift B χ χ' k) (y : L.toSubgroup) (g) : k (g * (toAbsoluteGalois p y)⁻¹) = k g := by
  obtain ⟨G, hG⟩ : ∃ G, IsFieldSeq L.toSubgroup G := let ⟨_, _, h⟩ := exists_fields L; ⟨_, h⟩
  obtain ⟨n, n0, pw⟩ := h.pow
  have up : ∀ᶠ m in NatHyperfilter, ∀ g ∈ G m, ∃ x : L.toSubgroup, g = toAbsoluteGalois p x := Z.los_eventually_forall fun s m => near_mem ((hG s).2 m)
  obtain ⟨m, up, ⟨le, -⟩, o, w, pw⟩ := (up.and ((ae_le B hG).and ((ae_open hG).and ((h.alg G hG).and (pw G hG))))).exists
  replace w := w.zpow le n
  have o' : IsOpen ((G m ⊓ (G m).comap (MulAut.conj (toAbsoluteGalois p y)).toMonoidHom : Subgroup GQ) : Set GQ) :=
    o.inter (o.preimage (IsTopologicalGroup.continuous_conj _))
  have := (conj_res le w (toAbsoluteGalois p y) (fun _ h => (Subgroup.mem_inf.1 h).2) o').unique (inf_le_left.trans le) ((w.res le inf_le_left o').congr fun g hg => by
    obtain ⟨x, rfl⟩ := up g hg.1
    have := pw (y * x * y⁻¹) (by simpa using hg.2)
    rw [map_mul χ, map_mul χ, map_inv χ, mul_inv_cancel_comm, ← pw x hg.1] at this
    simpa using this)
  simpa [n0.ne'] using congrFun this g

variable (B) in
theorem LimitFieldTwists.exists_app (f : IsOfFinOrder χ) : ∃ χ', App (fun x => (χ x).1) χ' ∧ IsLift B χ χ' 0 := by
  obtain ⟨χ', c, ap : App (fun x => (χ x).1) χ'⟩ := Z.exists_locallyConstant_seq (LimitFieldTwists.lc f)
  obtain ⟨n, n0, e⟩ := LimitFieldTwists.exists_pow f
  have pw : ∀ G, IsFieldSeq L.toSubgroup G → ∀ᶠ m in NatHyperfilter, ∀ g ∈ G m, χ' m g ^ n = 1 := fun G hG =>
    Z.los_eventually_forall fun s m => (ap s ((hG s).2 m)).mono fun _ h => by rw [h, e]
  refine ⟨χ', ap, fun s m => EventuallyEq.tendsto (ap s m), fun G hG => ?_, n, n0, fun G hG => (pw G hG).mono fun m h x k => by rw [h _ k, e]⟩
  filter_upwards [ae_le B hG, ae_open hG, pw G hG, ap.eq 1 1 (map_one _), App.mul (f := (Units.coeHom _).comp χ.toMonoidHom) ap hG] with m a o pw h1 h2
  exact (hasWt_zero_iff a.1 o).2 ⟨⟨(c m).continuous.continuousOn, by simpa using h1, h2, by simp⟩, n, n0, pw⟩

theorem LimitFieldTwists.unr_of_lim (st : IsStable L.toSubgroup S) (lim : ∀ s (h : ofSeq p s ∈ L.toSubgroup), Tendsto (fun m => χ' m (s m)) NatHyperfilter (𝓝 (χ ⟨_, h⟩)))
    (h : ∀ v s, Place.ofSeq p v ∉ S → ofSeq p s ∈ L.toSubgroup → (∀ m, s m ∈ (v m).I) → ∀ᶠ m in NatHyperfilter, χ' m (s m) = 1) : Z.UnrOut S χ := fun w n g hg => by
  obtain ⟨v, a, ha, (e : a • w = _)⟩ := Z.exists_ofSeq_mem_prime L w
  have : a * g * a⁻¹ ∈ (a • w).I := by simpa [Place.mem_I_smul, mul_assoc]
  rw [e, Place.I_ofSeq] at this
  by_contra ne
  refine limSub_subset (C := (Subtype.val '' {x | χ x ≠ 1})ᶜ) (L.isOpen.isOpenMap_subtype_val _ (isOpen_ne.preimage χ.continuous)).isClosed_compl ?_ this
    ⟨⟨a, ha⟩ * g * ⟨a, ha⟩⁻¹, by simpa, rfl⟩
  rintro s I ⟨⟨_, m⟩, k, ⟨⟩⟩
  exact k (Units.ext (tendsto_nhds_unique (lim s m) (EventuallyEq.tendsto (h v s (by rwa [← e, st.smul_mem_iff ha]) m I))))

theorem LimitFieldTwists.cc_unique {π : Form} {ω ω'} (h : IsCC B π ω) (h' : IsCC B π ω') : ∀ g ∈ π.G, ω g = ω' g :=
  Z.PadicHeckeCharacter.eq_of_frob (K := π.K) h.1.cont h'.1.cont ((h.2.and h'.2).mono fun _ a φ f => (a.1 φ f).trans (a.2 φ f).symm)

theorem LimitFieldTwists.unr_one {x n} {V : LocalCorrespondence.WD x n} (u : V.Unr) {w} (d : LocalCorrespondence.LF.deg w = 0) : V.ρ w = 1 :=
  Matrix.ext_iff_mulVec.2 fun y => (Form.FC.mem_inv.1 (u.2.ge trivial) w d).trans (Matrix.one_mulVec y).symm

theorem IsFix.one : IsFix (1 : Ch L) := ⟨.one, ⟨0, fun _ _ _ => one_pow _⟩, _, isLevel_pPlaces _, fun _ _ _ _ => rfl⟩
theorem IsFix.mul (h : IsFix χ) (h' : IsFix ψ) : IsFix (χ * ψ) := by
  obtain ⟨f, ⟨a, ha⟩, S, hS, u⟩ := h
  obtain ⟨f', ⟨b, hb⟩, T, hT, u'⟩ := h'
  refine ⟨f.mul f', ⟨a + b, fun w g m => ?_⟩, _, hS.union hT.toIsPrimeSet, fun w n g m =>
    (congrArg₂ (· * ·) (u w (mt .inl n) g m) (u' w (mt .inr n) g m)).trans (one_mul 1)⟩
  change (χ g * ψ g) ^ _ = 1
  rw [mul_pow, pow_add, pow_mul, pow_mul', ha w g m, hb w g m]; simp
theorem IsFix.conj (h : IsFix χ) (a : 𝔾 p) (ha) : IsFix (Ch.conj (L₁ := L₁) χ a ha) := by
  obtain ⟨f, ⟨e, he⟩, S, hS, u⟩ := h
  have I : ∀ {w : Place p} {g}, g ∈ w.I → a * g * a⁻¹ ∈ (a • w).I := by simp [Place.mem_I_smul, mul_assoc]
  exact ⟨fin_comp f _, ⟨e, fun w g m => he _ _ (I m)⟩, Place.char ⁻¹' (Place.char '' S),
    ⟨⟨fun g _ w h => by simpa [Place.char_smul] using h, hS.finite.subset (Set.image_preimage_subset ..)⟩, fun w h => ⟨w, hS.pPlaces_subset h, rfl⟩⟩,
    fun w n g m => u (a • w) (fun h => n ⟨_, h, by simp [Place.char_smul]⟩) _ (I m)⟩
theorem IsFix.res (h : IsFix χ) (le : L₁ ≤ L) : IsFix (Ch.res χ le) := by
  convert h.conj (L₁ := L₁) 1 fun g m => by simpa using le m
  exact DFunLike.ext _ _ fun g => congrArg χ (Subtype.ext (show g.1 = 1 * g * 1⁻¹ by simp))
theorem IsFix.tw [Fact (IsLevel L.toSubgroup S)] (h : IsFix ν) {ξ : Chars (Cl L.toSubgroup S) ℂ_[p]} (f : IsOfFinOrder ξ) : IsFix (tw ν ξ) :=
  h.mul ⟨fin_comp f _, ((Chars.isOfFinOrder_iff (p := p)).1 f).imp fun _ e _ g _ => by simpa using DFunLike.congr_fun e (toCl _ S g),
    S, Fact.out, fun w n g m => (congrArg ξ (LimitFieldTwists.toCl_inertia n g m)).trans (map_one ξ)⟩

theorem IsLift.unique (h : IsLift B χ χ' k) (h' : IsLift B χ ψ' l) (hG : IsFieldSeq L.toSubgroup G) :
    k = l ∧ ∀ᶠ m in NatHyperfilter, Set.EqOn (χ' m) (ψ' m) (G m) := by
  obtain ⟨n, n0, pw⟩ := h'.pow
  have e := h.eqOn hG h'.lim n0 (pw G hG)
  obtain ⟨m, a, b, c, d⟩ := (e.and ((ae_le B hG).and ((h.alg G hG).and (h'.alg G hG)))).exists
  exact ⟨c.unique b.1 (d.congr a), e⟩
theorem IsLift.mul (h : IsLift B χ χ' k) (h' : IsLift B ψ ψ' l) : IsLift B (χ * ψ) (χ' * ψ') (k + l) := by
  obtain ⟨a, a0, ha⟩ := h.pow
  obtain ⟨b, b0, hb⟩ := h'.pow
  refine ⟨fun s m => (h.lim s m).mul (h'.lim s m), fun G hG => ?_, _, mul_pos a0 b0, fun G hG => ?_⟩
  · filter_upwards [ae_le B hG, h.alg G hG, h'.alg G hG] with m a b c using b.mul a.1 c
  filter_upwards [ha G hG, hb G hG] with m h1 h2 x hx
  change (χ' m _ * ψ' m _) ^ _ = ((χ x).1 * (ψ x).1) ^ _
  rw [mul_pow, pow_mul, pow_mul', h1 x hx, h2 x hx]; ring
theorem IsLift.zpow (h : IsLift B χ χ' k) (n : ℤ) : IsLift B (χ ^ n) (χ' ^ n) (n • k) := by
  have e : ∀ x, ((χ ^ n) x).1 = (χ x).1 ^ n := fun x => map_zpow ((Units.coeHom ℂ_[p]).comp (.mk' (fun χ : Ch L => χ x) fun _ _ => rfl)) χ n
  refine ⟨fun s m => e _ ▸ (h.lim s m).zpow₀ n (.inl (Units.ne_zero _)), fun G hG => ((ae_le B hG).and (h.alg G hG)).mono fun _ a => a.2.zpow a.1.1 n,
    h.pow.imp fun a ha => ⟨ha.1, fun G hG => (ha.2 G hG).mono fun m k x hx => ?_⟩⟩
  simp only [← zpow_natCast, Pi.pow_apply, e] at k ⊢
  rw [zpow_comm, k x hx, zpow_comm]
theorem IsLift.res (h : IsLift B χ χ' k) (le : L₁ ≤ L) : IsLift B (Ch.res χ le) χ' k := by
  obtain ⟨F, _, hF⟩ := exists_fields L
  refine ⟨fun s m => h.lim s (le m), fun G hG => ?_, h.pow.imp fun n a => ⟨a.1, fun G hG => ?_⟩⟩
  · filter_upwards [ae_le B hF, h.alg _ hF, hF.le hG le, ae_open hG] with m a b c d using b.res a.1 c d
  · filter_upwards [a.2 _ hF, hF.le hG le] with m a b x hx using a ⟨x, le x.2⟩ (b hx)
theorem IsLift.conj (h : IsLift B χ χ' k) (a : 𝔾 p) (ha) (a' : ℕ → GQ) (e : a⁻¹ * ofSeq p a' ∈ L₁) :
    IsLift B (Ch.conj (L₁ := L₁) χ a ha) (fun m g => χ' m (a' m * g * (a' m)⁻¹)) fun g => k (g * (toAbsoluteGalois p a)⁻¹) := by
  obtain ⟨F, _, hF⟩ := exists_fields L
  have le : ∀ G, IsFieldSeq L₁.toSubgroup G → ∀ᶠ m in NatHyperfilter, ∀ g ∈ G m, a' m * g * (a' m)⁻¹ ∈ (F m).fixingSubgroup := fun G hG =>
    Z.los_eventually_forall fun s m => (hF (a' * s * a'⁻¹)).1 (by simpa [mul_assoc] using ha _ (mul_mem (mul_mem e ((hG s).2 m)) (inv_mem e)))
  have val : ∀ y x : L₁.toSubgroup, ∃ z : L.toSubgroup, z.1 = a * (y * x * y⁻¹).1 * a⁻¹ ∧ χ z = Ch.conj χ a ha x := fun y x =>
    ⟨⟨_, ha _ (y * x * y⁻¹).2⟩, rfl, show Ch.conj χ a ha (y * x * y⁻¹) = _ by simp⟩
  refine ⟨fun s m => ?_, fun G hG => ?_, h.pow.imp fun n k => ⟨k.1, fun G hG => ?_⟩⟩
  · obtain ⟨⟨z, hz⟩, e1, e2⟩ := val ⟨_, e⟩ ⟨_, m⟩
    obtain rfl : z = ofSeq p (a' * s * a'⁻¹) := by simpa [mul_assoc] using e1
    exact e2 ▸ h.lim _ hz
  · filter_upwards [ae_le B hF, h.alg _ hF, le G hG, ae_open hG, near_coset e] with m h1 h2 h3 o ⟨y, hy⟩
    convert conj_res h1.1 h2 _ h3 o using 2 with g
    simpa [hy, mul_assoc] using (h.wt_mul ⟨_, ha _ y.2⟩ (g * (toAbsoluteGalois p a)⁻¹)).symm
  · filter_upwards [k.2 _ hF, le G hG, near_coset e] with m h1 h2 ⟨y, hy⟩ x hx
    obtain ⟨z, e1, e2⟩ := val y x
    have : a' m * toAbsoluteGalois p x * (a' m)⁻¹ = toAbsoluteGalois p z := by simp [hy, e1, mul_assoc]
    rw [this, ← e2]; exact h1 z (this ▸ h2 _ hx)
theorem IsLift.eventually_eq (h : IsLift B χ χ' k) (f : IsOfFinOrder χ) (s) (hs : ofSeq p s ∈ L.toSubgroup) :
    ∀ᶠ m in NatHyperfilter, χ' m (s m) = χ ⟨_, hs⟩ := by
  obtain ⟨F, _, hF⟩ := exists_fields L
  obtain ⟨ψ', ap, l⟩ := exists_app B f
  filter_upwards [(h.unique l hF).2, ap s hs, (hF s).1 hs] with m a b c using (a c).trans b
theorem IsLift.isChar (h : IsLift B χ χ' k) (hG : IsFieldSeq L.toSubgroup G) (hS : IsSetSeq S S') (hp : pPlaces p ⊆ S)
    (u : Z.UnrOut S χ) : ∀ᶠ m in NatHyperfilter, Z.IsChar (G m) (S' m) (χ' m) := by
  suffices k : ∀ᶠ m in NatHyperfilter, ∀ v ∉ S' m, ∀ i ∈ G m, i ∈ v.I → χ' m i = 1 from ((h.alg G hG).and k).mono fun _ a => { a.1.isChar with unr := a.2 }
  refine Z.los_eventually_forall fun v hv => Z.los_eventually_forall fun s hs => Z.los_eventually_imp fun hI => ?_
  replace u := u _ ((hS.not_mem v).2 hv)
  obtain ⟨n, n0, pw⟩ := h.pow
  have mem := (hG s).2 hs
  refine roots_eq 1 (u ⟨_, mem⟩ (Z.ofSeq_mem_I hI) ▸ h.lim s mem) tendsto_const_nhds n0 ?_
  obtain t | k := moving_or mem hI
  · obtain ⟨i, ⟨α, eα, av, -⟩, pi⟩ := ((h.alg G hG).and (pw G hG)).exists
    filter_upwards [t.eventually ((ArtinSoluble.Z.PartialLFunctionIdentity.ae_unr av).and (ae_inertia α.K.fixingSubgroup_isOpen)), pw G hG, hs, hI, near_mem mem] with m a b c d ⟨x, e⟩
    rw [e] at c d ⊢
    rw [b x c, ← pi x (eα.le (a.2 d)), a.1 _ (a.2 d) d]
  · filter_upwards [k, pw G hG, hs] with m ⟨x, y, hx, e⟩ b c
    rw [e] at c ⊢
    rw [b _ c]; simp [u x hx]

variable (B) in
theorem exists_isLift (f : IsOfFinOrder χ) : ∃ χ', IsLift B χ χ' 0 := (exists_app B f).imp fun _ h => h.2

theorem HasWt.isLift {H : Subgroup GQ} {α : GQ → ℂ_[p]} (h : HasWt B H α k) (hH : H ≤ B.E)
    (e : ∀ g : L.toSubgroup, toAbsoluteGalois p g ∈ H ∧ α (toAbsoluteGalois p g) = χ g) : IsLift B χ (fun _ => α) k := by
  have o : IsOpen (H : Set GQ) := by obtain ⟨α, rfl, -⟩ := h; exact α.K.fixingSubgroup_isOpen
  refine ⟨fun s m => ?_, fun G hG => ?_, 1, one_pos, fun _ _ => .of_forall fun _ x _ => by rw [(e x).2]⟩
  · rw [← (e _).2]
    exact (h.isChar.cont.continuousAt (o.mem_nhds (e ⟨_, m⟩).1)).tendsto.comp (by rw [toAbsGaloisRat_ofSeq]; exact tendsto_ultralimit s)
  · have : ∀ᶠ m in NatHyperfilter, G m ≤ H := Z.los_eventually_forall fun s m => (Z.toGQ_ofSeq_mem_iff_eventually ⟨H, o⟩ s).1 (e ⟨_, (hG s).2 m⟩).1
    filter_upwards [this, ae_open hG] with m using h.res hH

theorem IsCrit.mul (h : IsCrit B W t χ) (f : IsOfFinOrder ψ) : IsCrit B W t (χ * ψ) :=
  let ⟨_, _, a, c⟩ := h; let ⟨_, b⟩ := exists_isLift B f; ⟨_, _, a.mul b, by rwa [add_zero]⟩

variable (B W L S) in
theorem exists_isCriticalTwistSequence [Fact (IsLevel L.toSubgroup S)] : ∃ (δ : Bool → ℕ → Chars (Cl L.toSubgroup S) ℂ_[p])
    (δ₀ : Chars (Cl L.toSubgroup S) ℂ_[p]), IsCriticalTwistSequence B W (fun t i => tw 1 (δ t i)) (tw 1 δ₀) := by
  classical
  have ov := ‹B.Over L.toSubgroup›
  let F : Subgroup GQ := B.F₀.fixingSubgroup
  have mF : ∀ g, ofAbsGaloisRat p g ∈ B.E₀ ↔ g ∈ F := fun g => show toAbsoluteGalois p (ofAbsGaloisRat p g) ∈ F ↔ _ by simp
  have iF : F.index = 2 := (F.index_comap_of_surjective (f := (toAbsoluteGalois p).toMonoidHom) fun g => ⟨ofAbsGaloisRat p g, by simp⟩).symm.trans B.index_E₀
  have cF : Qb.conj ∉ F := by simpa [← mF, B.mem_E₀] using B.conj_root_ne
  have ex : ∀ a : Bool → ℤ, ∃ (ξ : Chars (Cl L.toSubgroup S) ℂ_[p]) (χ' : _), IsLift B (tw 1 ξ) χ' fun g => a (B.side (ofAbsGaloisRat p g)) := fun a => by
    have o : IsOpen ((B.E.toSubgroup ⊓ F : Subgroup GQ) : Set GQ) := B.E.isOpen.inter B.F₀.fixingSubgroup_isOpen
    obtain ⟨α, ch, wt, nr⟩ := Z.PadicHeckeCharacter.exists_alg (B := B.toZ) (k := fun g => a (B.side (ofAbsGaloisRat p g))) (w := a true + a false) o
      (fun g => by simp only [Subgroup.mem_inf, Subgroup.mul_mem_iff_of_index_two iF, Subgroup.mul_mem_iff_of_index_two B.index, inv_mem_iff]; tauto)
      (fun g x m => by simp only [Base.side, mF, F.mul_mem_cancel_right m.2])
      fun g => by simp only [Base.side, mF, Subgroup.mul_mem_iff_of_index_two iF, cF]; by_cases m : g ∈ F <;> simp [m, add_comm]
    let j : L.toSubgroup →ₜ* ↥(B.E.toSubgroup ⊓ F) := ⟨.mk' (fun x => ⟨toAbsoluteGalois p x, ov.le_E x.2, ov.le_E₀ x.2⟩) fun _ _ => Subtype.ext (map_mul ..),
      ((toAbsoluteGalois p).continuous.comp continuous_subtype_val).subtype_mk _⟩
    have ch' := Z.PadicHeckeCharacter.char_coe.2 ch
    obtain ⟨ξ, e⟩ := LimitFieldTwists.exists_cl (S := S) ((LimitFieldTwists.hom ch').comp j)
      (fun g => by have := nr (toAbsoluteGalois p g); rwa [← norm_algebraMap' ℂ_[p], map_sub, map_one] at this)
      (unr_of_lim (χ' := fun _ g => α g) (Fact.out : IsLevel L.toSubgroup S).stable
        (fun s m => (ch'.cont.continuousAt (o.mem_nhds (j ⟨_, m⟩).2)).tendsto.comp (show Tendsto s _ (𝓝 (toAbsoluteGalois p _)) by rw [toAbsGaloisRat_ofSeq]; exact tendsto_ultralimit s))
        fun v s n m I => by
          have : ∀ᶠ m in NatHyperfilter, (v m).char ≠ p := Ultrafilter.eventually_not.2 fun e =>
            n ((Fact.out : IsLevel L.toSubgroup S).pPlaces_subset ((Place.char_ofSeq v).trans (Germ.coe_eq.2 e)))
          filter_upwards [this, (Z.toGQ_ofSeq_mem_iff_eventually ⟨_, o⟩ s).1 (j ⟨_, m⟩).2] with m a b using ch'.unr _ a _ b (I m))
    exact ⟨ξ, _, HasWt.isLift (α := fun g => α g) (Z.PadicHeckeCharacter.isAlg_iff.2 ⟨o, α, { ch with unr := by simp }, wt, fun _ _ => rfl⟩) inf_le_left
      fun g => ⟨(j g).2, congrArg Units.val ((one_mul _).trans (e g)).symm⟩⟩
  obtain ⟨δ₀, χ₀, l₀⟩ := ex fun _ => W.top + 1
  choose η η' l using fun t => ex fun s => if s = t then 0 else -1
  obtain ⟨n, big, dv, lim⟩ : ∃ n : ℕ → ℕ, (∀ i, 2 * W.top < n i) ∧ (∀ i, p - 1 ∣ n i) ∧ ∀ d > 0, ∀ᶠ i in atTop, d ∣ n i :=
    have := (Fact.out : p.Prime).two_le
    ⟨fun i => (i + p + 2 * W.top).factorial, fun _ => lt_of_lt_of_le (by omega) (Nat.self_le_factorial _), fun _ => Nat.dvd_factorial (by omega) (by omega),
      fun d h => (eventually_ge_atTop d).mono fun _ _ => Nat.dvd_factorial h (by omega)⟩
  refine ⟨fun t i => δ₀ * η t ^ n i, δ₀, fun t g => ?_, _, _, l₀, fun t i => ⟨_, _, (?_ : tw 1 δ₀ * tw 1 (η t) ^ (n i : ℤ) = tw 1 (δ₀ * η t ^ n i)) ▸
    l₀.mul ((l t).zpow (n i)), ⟨fun g (m : _ = t) => by simp [m], fun g (m : ¬ _ = t) => ?_⟩, fun g (m : _ = t) => by simp [m], fun g => ?_⟩⟩
  · have : Tendsto (fun i => toCl _ S g ^ n i) atTop (𝓝 1) := fun s hs => by
      obtain ⟨U, hU⟩ := IsFiniteZpModule.exists_openSubgroup hs
      exact (lim U.toSubgroup.index (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)).mono fun i ⟨c, e⟩ => hU (by
        dsimp only; rw [e, pow_mul']; exact U.toSubgroup.pow_index_mem _)
    simpa [tw] using (((Units.continuous_val.comp (map_continuous (η t))).tendsto 1).comp this).const_mul (δ₀ (toCl _ S g)).1
  · have := big i; simp [m]; omega
  · rw [Pi.add_apply, add_sub_cancel_left, ← Nat.cast_pred (NeZero.pos p)]; exact (Int.natCast_dvd_natCast.2 (dv i)).mul_right _
  · ext; simp [tw]

variable (B L) in
theorem exists_trivial (C : Coef p) : ∃ π, IsLim B .one L π (pPlaces p) C ∧ ∀ m, (π m).IsPadicAvatar B.ι 1 := by
  obtain ⟨F, _, hF⟩ := exists_fields L
  choose π e av using fun m => ArtinSoluble.C.exists_trivial (ι := B.ι) ⟨_, (F m).fixingSubgroup_isOpen⟩
  have field : IsFieldSeq L.toSubgroup fun m => (π m).G := by simp only [e]; exact hF
  have eu := fun m => ArtinSoluble.C.trivial_euler (av m)
  have H : ∀ m v, (π m).H B.ι v = 1 - .X := fun m v => by simp [Form.H, (eu m v).2]
  refine ⟨π, ⟨field, (ae_le B field).mono fun m h => ⟨h.1, h.2, (av m).rank, fun g => ?_⟩, isLevel_pPlaces _, fun v _ => .of_forall fun m => (eu m _).1,
    fun v _ => .of_forall fun m i => ?_, ⟨0, .of_forall fun m v => ?_⟩, ⊤, .of_forall fun m ω h g hg _ => ?_⟩, av⟩
  · obtain ⟨η, k, hk, -⟩ := (av m).exists_hecke
    have := congrFun (HasWt.unique h.1 ⟨π m, rfl, av m, fun g => hk.weights _⟩
      ((hasWt_zero_iff h.1 (π m).K.fixingSubgroup_isOpen).2 ⟨(av m).char, 1, one_pos, by simp⟩)) g
    exact (hk.weights _).trans ((congrArg _ this).trans (show ({0} : Finset ℤ) = _ by decide))
  · rw [H, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]; split_ifs <;> simp
  · obtain ⟨V, hV, u⟩ := (eu m v).1
    exact ⟨V, hV, u.1, fun w i j n => (n (by have : (π m).f.n = 1 := (av m).rank; omega)).elim, fun w d => by rw [unr_one u d, one_pow]⟩
  · rw [cc_unique h (ω' := 1) ⟨(av m).char, .of_forall fun v _ _ => by simp [H, (av m).rank, Polynomial.coeff_one]⟩ g hg]; simp

theorem isLev_seq (hS : IsLevel L.toSubgroup S) (hG : IsFieldSeq L.toSubgroup G) (h : IsSetSeq S S') :
    ∀ᶠ m in NatHyperfilter, IsLev p (G m) (S' m) :=
  (h.isFinPl hG hS.toIsPrimeSet).and (Z.los_eventually_forall fun v e => (h v).1 (hS.pPlaces_subset ((Place.char_ofSeq v).trans (Germ.coe_eq.2 e))))

variable (h : IsLim B W L π S₀ C)
include h

theorem IsLim.mono {C' : Coef p} (hS : IsLevel L.toSubgroup S) (k : S₀ ⊆ S) (le : C ≤ C') : IsLim B W L π S C' :=
  { h with level := hS, unr := fun v n => h.unr v (mt (k ·) n), rat := fun v n => (h.rat v (mt (k ·) n)).mono fun _ a i => Coef.Oc_le_Oc_of_le le (a i) }
theorem IsLim.exists_cen : ∃ ϰ : Ch L, IsFix ϰ ∧ ∃ ω, IsLift B ϰ ω 0 ∧ ∀ᶠ m in NatHyperfilter, IsCC B (π m) (ω m) := by
  classical
  obtain ⟨ω, hω⟩ := (h.basic.mono fun _ b => b.exists_cc).choice
  obtain ⟨N, hN⟩ := h.proP
  obtain ⟨e, he⟩ := h.toral
  have ps := h.level.toIsPrimeSet
  obtain ⟨T, hT⟩ := h.field.exists_setSeq ps
  have unr : ∀ v, Place.ofSeq p v ∉ S₀ → ∀ᶠ m in NatHyperfilter, ∀ g ∈ (π m).G, g ∈ (v m).I → ω m g = 1 := fun v n => by
    filter_upwards [hω, h.unr v n] with m c ⟨V, hV, u⟩ g a b
    obtain ⟨w, d, e⟩ := Form.CentralCharacterDeterminant.inertia (B := B.toZ) c.2 c.1.2 hV a b
    rw [e, unr_one u d, Matrix.det_one, map_one]
  have fin : {z ∈ (C.IntegersInComplexPadic : Set ℂ_[p]) | IsOfFinOrder z}.Finite := by
    have := FiniteDimensional.proper ℚ_[p] C.E
    refine (finite_torsion ((isCompact_closedBall (0 : C.E) 1).image ((continuous_algebraMap (PadicAlgCl p) ℂ_[p]).comp continuous_subtype_val))).subset ?_
    rintro _ ⟨⟨z, m, rfl⟩, f⟩
    exact ⟨⟨⟨z, m.1⟩, mem_closedBall_zero_iff.2 m.2, rfl⟩, f⟩
  have rat : ∀ᶠ m in NatHyperfilter, ∀ v ∉ T m, ∀ i, ((π m).H B.ι v).coeff i ∈ C.IntegersInComplexPadic := Z.los_eventually_forall fun v n => h.rat v ((hT.not_mem v).2 n)
  obtain ⟨ϰ, one, ap⟩ := LimitFieldTwists.exists_limit (ω := ω) fin (fun _ a => a.2) h.field ps N (by
    filter_upwards [hω, hN, h.basic, rat, hT.isFinPl h.field ps] with m c pp b rat f
    obtain ⟨ch, n, n0, pw⟩ := (hasWt_zero_iff b.le_E (π m).K.fixingSubgroup_isOpen).1 c.2
    refine ⟨ch, fun g hg => ⟨⟨?_, isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, pw g hg⟩⟩, pp _ c.1 g hg⟩⟩
    have lc := LimitFieldTwists.lc (χ := LimitFieldTwists.hom ch) (isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, by ext x; rw [ContinuousMonoidHom.pow_apply]; exact pw x x.2⟩)
    simpa using Z.PadicHeckeCharacter.eq_of_frob (K := (π m).K) (χ := fun g => if ω m g ∈ C.IntegersInComplexPadic then (0 : ℂ_[p]) else 1) (ψ := fun _ => 0)
      (continuousOn_iff_continuous_restrict.2 (lc.comp fun z => if z ∈ C.IntegersInComplexPadic then (0 : ℂ_[p]) else 1).continuous) continuousOn_const
      ((c.1.2.and (LimitFieldTwists.ae_char f.finite)).mono fun v a φ hφ => if_pos (by rw [a.1 φ hφ]; exact neg_mem (rat v (fun k => a.2 ⟨v, k, rfl⟩) _))) g hg) unr
  have := ϰ.toMonoidHom.ker.quotient_finite_of_isOpen (Subgroup.isOpen_of_mem_nhds _ one)
  have f : IsOfFinOrder ϰ := isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.pos_of_ne_zero ϰ.toMonoidHom.ker.index_ne_zero_of_finite,
    DFunLike.ext _ _ fun x => (ContinuousMonoidHom.pow_apply ..).trans ((map_pow ϰ x _).symm.trans (ϰ.toMonoidHom.ker.pow_index_mem x))⟩
  obtain ⟨n, n0, pw⟩ := LimitFieldTwists.exists_pow f
  have lim := fun s m => EventuallyEq.tendsto (ap s m)
  refine ⟨ϰ, ⟨f, ⟨e, fun w g m => ?_⟩, S₀, h.level, unr_of_lim h.level.stable lim fun v s n m I =>
    ((unr v n).and ((h.field s).1 m)).mono fun m a => a.1 _ a.2 (I m)⟩, ω,
    ⟨lim, fun G hG => (hω.and (h.field.unique hG)).mono fun _ a => a.2 ▸ a.1.2, n, n0, fun G hG => Z.los_eventually_forall fun x m =>
      (ap _ ((hG _).2 m)).mono fun _ a => by rw [a, pw, pw]⟩, hω.mono fun _ a => a.1⟩
  rw [← ContinuousMonoidHom.pow_apply]
  refine unr_of_lim (S := ∅) (χ' := ω ^ p ^ e) (fun _ _ _ => id) (fun s m => by simpa using (lim s m).pow (p ^ e)) (fun v s _ m I => ?_) w id g m
  filter_upwards [hω, he, (h.field s).1 m] with m c t a
  obtain ⟨V, hV, -, -, t⟩ := t (v m)
  obtain ⟨w, d, e⟩ := Form.CentralCharacterDeterminant.inertia (B := B.toZ) c.2 c.1.2 hV a (I m)
  rw [Pi.pow_apply, Pi.pow_apply, e, ← map_pow, ← Matrix.det_pow, t w d, Matrix.det_one, map_one]

theorem IsLim.cen_spec : ∃ ω, IsLift B (cen B L π) ω 0 ∧ ∀ᶠ m in NatHyperfilter, IsCC B (π m) (ω m) :=
  Classical.epsilon_spec (p := fun ϰ => ∃ ω, IsLift B ϰ ω 0 ∧ ∀ᶠ m in NatHyperfilter, IsCC B (π m) (ω m)) (h.exists_cen.imp fun _ a => a.2)
theorem IsLim.cen_eq (l : IsLift B χ χ' k) (cc : ∀ᶠ m in NatHyperfilter, IsCC B (π m) (χ' m)) : cen B L π = χ := by
  obtain ⟨ω, l', cc'⟩ := h.cen_spec
  refine DFunLike.ext' (Continuous.ext_on (_root_.Dense.preimage (denseRange_ofSeq p) L.isOpen.isOpenMap_subtype_val) (cen B L π).continuous χ.continuous ?_)
  rintro ⟨x, m⟩ ⟨s, rfl : _ = x⟩
  refine Units.ext (tendsto_nhds_unique_of_eventuallyEq (l'.lim s m) (l.lim s m) ?_)
  filter_upwards [cc, cc', (h.field s).1 m] with m a b using cc_unique b a _
theorem IsLim.isFix_cen : IsFix (cen B L π) := by
  obtain ⟨ϰ, f, ω, l, cc⟩ := h.exists_cen
  rwa [h.cen_eq l cc]
theorem IsLim.hasL_iff_hasLim (hχ : IsLift B χ χ' k) (hS : IsSetSeq S S') {per v} :
    HasL B π per S χ v ↔ HasLim (fun m => NormalizedLValue B per (twist B (π m) (χ' m)) (S' m)) v :=
  ⟨fun H => H _ _ _ hχ hS, fun H _ _ _ a b => H.congr (by
    filter_upwards [(hχ.unique a h.field).2, hS.unique b] with m a b; rw [twist_congr a, b])⟩

end ArtinSoluble.L.Fam

