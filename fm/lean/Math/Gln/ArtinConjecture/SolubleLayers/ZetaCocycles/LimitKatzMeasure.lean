import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer

noncomputable section

namespace ArtinSoluble.Z

open Filter Ultra Topology Pointwise

section
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W] {G G₁ : Subgroup GQ}
  {S T : Set QPlace} {f : GQ → X} {k : GQ → Y}

theorem IsFn.comp₂ (hf : IsFn G S f) (hk : IsFn G S k) (F : X → Y → W) (hF : Continuous fun z : X × Y => F z.1 z.2) :
    IsFn G S fun a => F (f a) (k a) :=
  ⟨hF.comp_continuousOn (hf.cont.prodMk hk.cont), fun g h a i b j => by rw [hf.comm g h a i b j, hk.comm g h a i b j],
    fun v h g i a j l => by rw [hf.unr v h g i a j l, hk.unr v h g i a j l]⟩

theorem IsFn.mono (hf : IsFn G S f) (hG : G₁ ≤ G) (h : S ⊆ T) : IsFn G₁ T f :=
  ⟨hf.cont.mono hG, fun g h a i b j => hf.comm g (hG h) a (hG i) b (hG j),
    fun v hv g i a j => hf.unr v (mt (@h v) hv) g (hG i) a (hG j)⟩

theorem IsFn.shift (hf : IsFn G S f) {φ : GQ} (hφ : φ ∈ G) : IsFn G S fun g => f (φ * g) :=
  ⟨hf.cont.comp (by fun_prop) fun _ h => mul_mem hφ h,
    fun g h a i b j => by simpa only [mul_assoc] using hf.comm _ (mul_mem hφ h) a i b j,
    fun v hv g i a j l => by simpa only [mul_assoc] using hf.unr v hv _ (mul_mem hφ i) a j l⟩

theorem IsFn.conj {a : GQ} (hf : IsFn G₁ (a • S) f) (ha : ∀ g ∈ G, a * g * a⁻¹ ∈ G₁) :
    IsFn G S fun g => f (a * g * a⁻¹) :=
  ⟨hf.cont.comp (by fun_prop) ha,
    fun g h x i y j => by simpa only [conj_mul] using hf.comm _ (ha _ h) _ (ha _ i) _ (ha _ j),
    fun v hv g i x j l => by
      simpa only [conj_mul] using hf.unr (a • v) (by simpa) _ (ha _ i) _ (ha _ j)
        (QPlace.mem_I_smul.2 (by simpa [mul_assoc]))⟩

theorem IsChar.isFn [CommMonoid X] (hf : IsChar G S f) : IsFn G S f :=
  ⟨hf.cont, fun g h a i b j => by
    rw [hf.mul g h _ (mul_mem i j), hf.mul g h _ (mul_mem j i), hf.mul a i b j, hf.mul b j a i, mul_comm (f a)],
    fun v h g i a j l => by rw [hf.mul g i a j, hf.unr v h a j l, mul_one]⟩

theorem IsChar.mul' [CommMonoid X] [ContinuousMul X] {k : GQ → X} (hf : IsChar G S f) (hk : IsChar G S k) :
    IsChar G S (f * k) :=
  ⟨hf.cont.mul hk.cont, by simp [hf.one, hk.one], fun a i b j => by
    simp only [Pi.mul_apply, hf.mul a i b j, hk.mul a i b j]; exact mul_mul_mul_comm ..,
    fun v h a j l => by simp [hf.unr v h a j l, hk.unr v h a j l]⟩
end

variable {p : ℕ} {S T : Set (Place p)}

section
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W] {L : Subgroup (𝔾 p)}
  {f f₁ : L → X} {k : L → Y}

theorem IsLimFn.comp₂ (hf : IsLimFn S f) (hk : IsLimFn S k) (F : X → Y → W)
    (hF : Continuous fun z : X × Y => F z.1 z.2) : IsLimFn S fun a => F (f a) (k a) :=
  ⟨hf.toIsAb.comp₂ hk.toIsAb F, hF.comp (hf.cont.prodMk hk.cont)⟩

theorem IsLimFn.comp (hf : IsLimFn S f) {F : X → Y} (hF : Continuous F) : IsLimFn S fun a => F (f a) :=
  ⟨hf.toIsAb.comp F, hF.comp hf.cont⟩

theorem IsLimFn.const (c : X) : IsLimFn S fun _ : L => c := ⟨⟨by simp, by simp⟩, continuous_const⟩

theorem IsLimFn.mul [Mul X] [ContinuousMul X] (hf : IsLimFn S f) (h : IsLimFn S f₁) : IsLimFn S fun a => f a * f₁ a :=
  hf.comp₂ h _ continuous_mul

theorem IsLimFn.sum [AddCommMonoid X] [ContinuousAdd X] {ι : Type} (s : Finset ι) {f : ι → L → X}
    (h : ∀ i, IsLimFn S (f i)) : IsLimFn S fun a => ∑ i ∈ s, f i a :=
  ⟨⟨fun _ _ _ => Finset.sum_congr rfl fun i _ => (h i).comm .., fun w hw _ _ k =>
    Finset.sum_congr rfl fun i _ => (h i).unr w hw _ _ k⟩, continuous_finsetSum _ fun i _ => (h i).cont⟩

theorem IsLimFn.mono (hf : IsLimFn S f) (h : S ⊆ T) : IsLimFn T f :=
  ⟨⟨hf.comm, fun w hw => hf.unr w (mt (@h w) hw)⟩, hf.cont⟩

omit [TopologicalSpace X] in
theorem UnrOut.mono [One X] (hf : UnrOut S f) (h : S ⊆ T) : UnrOut T f := fun w hw => hf w (mt (@h w) hw)

theorem UnrOut.isLimFn [CommMonoid X] {γ : L →ₜ* X} (h : UnrOut S γ) : IsLimFn S γ :=
  ⟨⟨fun g a b => by simp only [map_mul, mul_comm], fun w hw g i k => by rw [map_mul, h w hw i k, mul_one]⟩,
    γ.continuous⟩
end

def incl {L L₁ : LimitField p} (h : L₁ ≤ L) : L₁.toSubgroup →ₜ* L.toSubgroup :=
  ⟨Subgroup.inclusion h, continuous_inclusion h⟩

def conjHom {L L₁ : LimitField p} (a : 𝔾 p) (h : ∀ g ∈ L, a * g * a⁻¹ ∈ L₁) : L.toSubgroup →ₜ* L₁.toSubgroup where
  toFun g := ⟨a * g * a⁻¹, h g g.2⟩
  map_one' := by simp
  map_mul' _ _ := by simp
  continuous_toFun := by fun_prop

variable [Fact p.Prime] {B : Base p} {L L₁ : LimitField p} {π π₁ : ℕ → Form} {star : Bool}

def Base.lim (B : Base p) (star : Bool) {L : Subgroup (𝔾 p)} (π : ℕ → Form) (S : Set (Place p))
    (f : L → Ultra ℂ_[p]) : Ultra ℂ_[p] := Classical.epsilon (B.HasKatz star π S f)

structure Seq (B : Base p) (L : LimitField p) (π : ℕ → Form) (S : Set (Place p)) : Prop where
  z : OneFormMeasureTheorem B
  le_E : ∀ g ∈ L, toAbsoluteGalois p g ∈ B.E
  field : IsFieldSeq L.toSubgroup fun m => (π m).G
  level : IsLevel L S

theorem IsFnSeq.of_eq {f : L.toSubgroup → Ultra ℂ_[p]} {f'} (h : IsFnSeq f f') (s) (g : L.toSubgroup)
    (e : ofSeq p s = g) : HasLim (fun m => f' m (s m)) (f g) := by
  obtain ⟨g, hg⟩ := g; cases e; exact h s hg

theorem smul_mem_placesOf {ι : ℂ →+* ℂ_[p]} {Φ Ψ : Set GQ} {v : QPlace} {a : GQ} (h : v ∈ placesOf ι Φ)
    (k : ∀ g ∈ Φ, g * a⁻¹ ∈ Ψ) : a • v ∈ placesOf ι Ψ := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨_, k g hg, fun x => by rw [QPlace.smul_ideal, Ideal.mem_pointwise_smul_iff_inv_smul_mem, h]; rfl⟩

theorem Base.smul_P (B : Base p) {a : GQ} {star star' : Bool} (h : a ∈ B.E ↔ star' = star) :
    a • B.P star = B.P star' := by
  have e : ∀ x y, x * y ∈ B.E ↔ (x ∈ B.E ↔ y ∈ B.E) := fun _ _ => Subgroup.mul_mem_iff_of_index_two B.index
  refine Set.Subset.antisymm (Set.smul_set_subset_iff.2 fun v hv => smul_mem_placesOf hv ?_)
    fun v hv => Set.mem_smul_set_iff_inv_smul_mem.2 (smul_mem_placesOf hv ?_)
  all_goals cases star <;> cases star' <;> simp_all [Base.type]

structure IsFinChar {L : Subgroup (𝔾 p)} (S : Set (Place p)) (χ : L →* ℂ_[p]) : Prop where
  lc : IsLocallyConstant χ
  unr : UnrOut S χ

abbrev up {α : Type} (f : α → ℂ_[p]) (a : α) : Ultra ℂ_[p] := algebraMap ℂ_[p] _ (f a)

theorem IsFnSeq.of_exact {f : L.toSubgroup → ℂ_[p]} {f' : ℕ → GQ → ℂ_[p]}
    (h : ∀ s (g : L.toSubgroup), ofSeq p s = g → ∀ᶠ m in NatHyperfilter, f' m (s m) = f g) : IsFnSeq (up f) f' :=
  fun s hs => (HasLim.const _).congr ((h s ⟨_, hs⟩ rfl).mono fun _ h => h.symm)

structure IsSeqChar (S : Set (Place p)) (χ : L.toSubgroup →* ℂ_[p]) : Prop where
  cont : Continuous χ
  seq : ∀ G S', IsFieldSeq L.toSubgroup G → IsSetSeq S S' →
    ∃ χ' : ℕ → GQ → ℂ_[p], (∀ᶠ m in NatHyperfilter, IsChar (G m) (S' m) (χ' m)) ∧ IsFnSeq (up χ) χ'

theorem IsFinChar.isSeqChar {χ : L.toSubgroup →* ℂ_[p]} (h : IsFinChar S χ) : IsSeqChar S χ :=
  ⟨h.lc.continuous, fun _ _ a b => (exists_charSeq χ h.lc h.unr a b).imp fun _ h => ⟨h.1, .of_exact h.2⟩⟩

theorem IsSeqChar.mul {χ η : L.toSubgroup →* ℂ_[p]} (h : IsSeqChar S χ) (k : IsSeqChar S η) : IsSeqChar S (χ * η) := by
  refine ⟨h.cont.mul k.cont, fun G S' a b => ?_⟩
  obtain ⟨f, f1, f2⟩ := h.seq G S' a b
  obtain ⟨g, g1, g2⟩ := k.seq G S' a b
  exact ⟨f * g, (f1.and g1).mono fun _ h => h.1.mul' h.2, fun s hs => by simpa [up] using (f2 s hs).mul (g2 s hs)⟩

namespace Seq

variable (h : Seq B L π S) {S' : ℕ → Set QPlace} {f k : L.toSubgroup → Ultra ℂ_[p]} {f' : ℕ → GQ → ℂ_[p]}
include h

theorem of_level (hT : IsLevel L T) : Seq B L π T := ⟨h.z, h.le_E, h.field, hT⟩

theorem exists_set : ∃ S', IsSetSeq S S' := h.field.exists_setSeq h.level.toIsPrimeSet

theorem ae_le : ∀ᶠ m in NatHyperfilter, (π m).G ≤ B.E :=
  los_eventually_forall fun s hs => (toGQ_ofSeq_mem_iff_eventually _ s).1 (h.le_E _ ((h.field s).2 hs))

theorem modulus (star) (hS : IsSetSeq S S') : ∀ᶠ m in NatHyperfilter, B.IsModulus star (π m).G (S' m) (B.P star) := by
  have : ∀ᶠ m in NatHyperfilter, ∀ v : QPlace, v.char = p → v ∈ S' m := los_eventually_forall fun v hv =>
    (hS v).1 (h.level.pPlaces_subset ((Place.char_ofSeq v).trans (Germ.coe_eq.2 hv)))
  filter_upwards [this, h.ae_le, hS.isFinPl h.field h.level.toIsPrimeSet] with m a b c
  exact B.isModulus star b c a

theorem ae_bound (hS : IsSetSeq S S') (e : IsFnSeq f f') (hf : ∀ᶠ m in NatHyperfilter, IsFn (π m).G (S' m) (f' m)) {r : ℝ}
    (hr : ∀ g, ‖f g‖ < r) : ∀ᶠ m in NatHyperfilter, ‖B.katz star (π m) (S' m) (f' m)‖ ≤ r := by
  have : ∀ᶠ m in NatHyperfilter, ∀ g ∈ (π m).G, ‖f' m g‖ < r := los_eventually_forall fun s hs => (e s ((h.field s).2 hs)).eventually_lt (hr _)
  filter_upwards [this, h.ae_le, h.modulus star hS, hf] with m a b c d
  exact (h.z.isKatz _ _ _ _ b c).bound _ d r fun g hg => (a g hg).le

theorem hasLim_of_hasKatz {z} (hz : B.HasKatz star π S f z) (hS : IsSetSeq S S') (e : IsFnSeq f f')
    (hf : ∀ᶠ m in NatHyperfilter, IsFn (π m).G (S' m) (f' m)) : HasLim (fun m => B.katz star (π m) (S' m) (f' m)) z := by
  obtain ⟨T', k', hT, e', hk, hz⟩ := hz
  refine .of_approx fun r hr => ⟨_, _, hz, by simp [hr.le], ?_⟩
  have := h.ae_bound (star := star) (f := f - f) (f' := f' - k') hS (fun s hs => (e s hs).sub (e' s hs))
    (by filter_upwards [hf, hk, hT.unique hS] with m a b c; exact a.comp₂ (c ▸ b) _ continuous_sub) (r := r) (by simp [hr])
  filter_upwards [this, hT.unique hS] with m a c
  simpa [c] using a

theorem hasLim (star) (hc : Continuous f) (hS : IsSetSeq S S') (e : IsFnSeq f f')
    (hf : ∀ᶠ m in NatHyperfilter, IsFn (π m).G (S' m) (f' m)) :
    HasLim (fun m => B.katz star (π m) (S' m) (f' m)) (B.lim star π S f) := by
  obtain ⟨r, -, hr⟩ := (isCompact_range hc).isBounded.exists_pos_norm_lt
  obtain ⟨z, hz⟩ := exists_hasLim (h.ae_bound (star := star) hS e hf fun g => hr _ ⟨g, rfl⟩)
  exact h.hasLim_of_hasKatz (Classical.epsilon_spec ⟨z, S', f', hS, e, hf, hz⟩) hS e hf

theorem hasKatz_iff (hf : IsLimFn S f) {z} : B.HasKatz star π S f z ↔ z = B.lim star π S f := by
  refine ⟨fun ⟨_, _, a, b, c, d⟩ => d.unique (h.hasLim star hf.cont a b c), ?_⟩
  rintro rfl
  obtain ⟨S', hS⟩ := h.exists_set
  obtain ⟨f', e, k⟩ := hf.exists_seq h.field hS
  exact ⟨S', f', hS, e, k, h.hasLim star hf.cont hS e k⟩

theorem norm_le (hf : IsLimFn S f) {r : ℝ} (hr : ∀ g, ‖f g‖ ≤ r) : ‖B.lim star π S f‖ ≤ r := by
  obtain ⟨S', f', a, b, c, d⟩ := (h.hasKatz_iff (star := star) hf).2 rfl
  exact le_of_forall_gt_imp_ge_of_dense fun t ht => d.norm_le (h.ae_bound a b c fun g => (hr g).trans_lt ht)

theorem add (hf : IsLimFn S f) (hk : IsLimFn S k) :
    B.lim star π S (fun g => f g + k g) = B.lim star π S f + B.lim star π S k := by
  obtain ⟨S', f', a, b, c, d⟩ := (h.hasKatz_iff (star := star) hf).2 rfl
  obtain ⟨k', b', c'⟩ := hk.exists_seq h.field a
  refine (h.hasLim star (f' := f' + k') (hf.cont.add hk.cont) a (fun s hs => (b s hs).add (b' s hs))
    ((c.and c').mono fun m h => h.1.comp₂ h.2 _ continuous_add)).unique ?_
  simpa using d.add (h.hasLim star hk.cont a b' c')

theorem smul (hf : IsLimFn S f) (z) : B.lim star π S (fun g => z * f g) = z * B.lim star π S f := by
  obtain ⟨S', f', a, b, c, d⟩ := (h.hasKatz_iff (star := star) hf).2 rfl
  obtain ⟨t, ht⟩ := Ultra.exists_seq z
  refine (h.hasLim star (f' := fun m => t m • f' m) (hf.cont.const_mul z) a (fun s hs => ht.mul (b s hs))
    (c.mono fun m h => h.comp₂ h (fun _ y => t m * y) (by fun_prop))).unique ?_
  simpa using ht.mul d

theorem sub (hf : IsLimFn S f) (hk : IsLimFn S k) :
    B.lim star π S (fun g => f g - k g) = B.lim star π S f - B.lim star π S k := by
  rw [eq_sub_iff_add_eq, ← h.add (hf.comp₂ hk _ continuous_sub) hk]; simp

theorem sum {ι : Type} (s : Finset ι) (z : ι → Ultra ℂ_[p]) {f : ι → L.toSubgroup → Ultra ℂ_[p]}
    (hf : ∀ i, IsLimFn S (f i)) :
    B.lim star π S (fun g => ∑ i ∈ s, z i * f i g) = ∑ i ∈ s, z i * B.lim star π S (f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using h.smul (.const 0) 0
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    rw [h.add ((IsLimFn.const _).mul (hf i)) (.sum s fun i => (IsLimFn.const _).mul (hf i)), ih, h.smul (hf i)]

theorem norm_rel {N : ℕ} (hN : ∀ᶠ m in NatHyperfilter, (π m).N = N) {v : ℕ → QPlace} (hv : Place.ofSeq p v ∉ S)
    {H : ℕ → Ultra ℂ_[p]} (hH : ∀ i, HasLim (fun m => ((π m).H B.ι (v m)).coeff i) (H i))
    {φ : L.toSubgroup} (hφ : (Place.ofSeq p v).IsFrob L φ) {χ : L.toSubgroup →ₜ* Ultra ℂ_[p]} (hχ : UnrOut S χ) :
    B.lim star π (S ∪ (Place.ofSeq p v).prime L) χ =
      (∑ i ∈ Finset.range (N + 1), H i * χ φ ^ i) * B.lim star π S χ := by
  obtain ⟨S', f', a, b, c, -⟩ := (h.hasKatz_iff (star := star) hχ.isLimFn).2 rfl
  obtain ⟨t, ht, ht'⟩ := h.field.exists_frob v
  have e : χ ⟨_, ht'.1⟩ = χ φ := by
    simpa using hχ.isLimFn.unr _ hv φ (φ⁻¹ * ⟨_, ht'.1⟩) (hφ.isFrob_iff.1 ht').1
  have l : ∀ i : ℕ, HasLim (fun m => B.katz star (π m) (S' m) fun g => f' m (t m ^ i * g))
      (χ φ ^ i * B.lim star π S χ) := fun i => by
    rw [← h.smul hχ.isLimFn]
    refine h.hasLim star (hχ.isLimFn.cont.const_mul _) a (fun s hs => ?_)
      ((c.and ht).mono fun m h => h.1.shift (pow_mem h.2.1 i))
    have := b.of_eq (t ^ i * s) (⟨_, ht'.1⟩ ^ i * ⟨_, hs⟩) (by simp)
    rwa [map_mul, map_pow, e] at this
  refine ((h.of_level (h.level.union (Place.isPrimeSet_prime _ _))).hasLim star hχ.isLimFn.cont
    (a.union (h.field.prime v)) b (c.mono fun m h => h.mono le_rfl Set.subset_union_left)).unique ?_
  rw [Finset.sum_mul, Finset.sum_congr rfl fun i _ => mul_assoc (H i) _ _]
  refine (HasLim.sum _ fun i _ => (hH i).mul (l i)).congr ?_
  filter_upwards [h.ae_le, h.modulus star a, (a.not_mem v).1 hv, ht, c, hN] with m h1 h2 h3 h4 h5 h6
  exact h6 ▸ (h.z.norm _ _ _ _ h1 h2 _ h3 _ h4 _ h5).symm

theorem of_field (e : ∀ᶠ m in NatHyperfilter, (π₁ m).G = (π m).G) : Seq B L π₁ S :=
  ⟨h.z, h.le_E, fun s => (h.field s).trans (eventually_congr (e.mono fun m e => by simp only [e])), h.level⟩

theorem twist (hS : IsSetSeq S S') (hc : Continuous k) {k'} (e : IsFnSeq k k')
    (hk : ∀ᶠ m in NatHyperfilter, IsChar (π m).G (S' m) (k' m)) (ht : ∀ᶠ m in NatHyperfilter, (π m).IsTwist B.ι (k' m) (π₁ m))
    (hf : IsLimFn S f) : B.lim star π₁ S f = B.lim star π S fun g => k g * f g := by
  obtain ⟨f', b, c⟩ := hf.exists_seq h.field hS
  refine ((h.of_field (ht.mono fun _ h => h.field)).hasLim star hf.cont hS b
    ((c.and ht).mono fun m h => h.2.field ▸ h.1)).unique ?_
  refine (h.hasLim star (f' := k' * f') (hc.mul hf.cont) hS (fun s hs => (e s hs).mul (b s hs))
    ((hk.and c).mono fun m h => h.1.isFn.comp₂ h.2 _ continuous_mul)).congr ?_
  filter_upwards [h.ae_le, h.modulus star hS, hk, ht, c] with m h1 h2 h3 h4 h5
  exact (h.z.twist _ _ _ _ h1 h2 _ _ h3 h4 _ h5).symm

theorem conj {a : ℕ → GQ} (h₁ : Seq B L₁ π₁ T) (hT : ∀ w, ofSeq p a • w ∈ T ↔ w ∈ S)
    (ha : ∀ᶠ m in NatHyperfilter, (π m).IsConj (a m) (π₁ m)) (hL : ∀ g ∈ L, ofSeq p a * g * (ofSeq p a)⁻¹ ∈ L₁)
    {star' : Bool} (hs : ∀ᶠ m in NatHyperfilter, a m ∈ B.E ↔ star' = star) {f : L₁.toSubgroup → Ultra ℂ_[p]} (hf : IsLimFn T f) :
    B.lim star' π₁ T f = B.lim star π S fun g => f (conjHom _ hL g) := by
  obtain ⟨S', hS⟩ := h.exists_set
  have hT' : IsSetSeq T fun m => a m • S' m := fun v => by
    simp only [Set.mem_smul_set_iff_inv_smul_mem]
    rw [← hS, ← hT, Place.ofSeq_smul]; simp
  obtain ⟨f', b, c⟩ := hf.exists_seq h₁.field hT'
  refine (h₁.hasLim star' hf.cont hT' b c).unique ?_
  refine (h.hasLim star (f' := fun m g => f' m (a m * g * (a m)⁻¹)) (hf.cont.comp (conjHom _ hL).continuous) hS
    (fun s hs => b.of_eq (a * s * a⁻¹) _ (by rw [map_mul, map_mul, map_inv]; rfl))
    ((c.and ha).mono fun m h => h.1.conj fun g => (h.2.field g).2)).congr ?_
  filter_upwards [h.ae_le, h.modulus star hS, ha, hs, c] with m h1 h2 h3 h4 h5
  have := h.z.conj _ _ _ _ h1 h2 _ _ _ h3 h4 _ h5
  rw [B.smul_P h4] at this
  exact this.symm

theorem extension (h₁ : Seq B L₁ π₁ T) (hL : L₁ ≤ L) (star) : ∃ u : ℂ_[p], u ^ 4 = 1 ∧
    ((∀ g ∈ L, ∀ x ∈ L₁, g * x * g⁻¹ ∈ L₁) → Odd (L₁.toSubgroup.relIndex L) → u = 1) ∧
    ∀ (π π₁ : ℕ → Form) S N (χ : L.toSubgroup →* ℂ_[p]), Seq B L π S → Seq B L₁ π₁ S → IsSeqChar S χ →
      ((∀ᶠ m in NatHyperfilter, (π₁ m).N = N) → (∀ᶠ m in NatHyperfilter, (π m).IsInd (π₁ m)) →
        B.lim star π₁ S (fun g => up χ (incl hL g)) = algebraMap _ _ (u ^ N) * B.lim star π S (up χ)) ∧
      ((∀ᶠ m in NatHyperfilter, (π m).N = N) → (∀ᶠ m in NatHyperfilter, (π m).IsBC (π₁ m)) →
        ∀ (I : Type) [Fintype I] (α : I → L.toSubgroup →* ℂ_[p]), Fintype.card I = L₁.toSubgroup.relIndex L →
        (∀ i, IsFinChar S (α i)) → (∀ i g, α i (incl hL g) = 1) → Function.Injective α →
        B.lim star π₁ S (fun g => up χ (incl hL g)) =
          algebraMap _ _ (u ^ N) * ∏ i, B.lim star π S fun g => up χ g * up (α i) g) := by
  have hle := h.field.le h₁.field hL
  obtain ⟨t, ht⟩ := ((h.ae_le.and hle).mono fun m k => h.z.extension star _ _ (B.P star) k.1 k.2).choice
  obtain ⟨u, -, hu⟩ := (Ultrafilter.eventually_exists_mem_iff (f := NatHyperfilter) (P := fun u m => t m = u)
    (Polynomial.nthRootsFinset 4 (1 : ℂ_[p])).finite_toSet).1 (ht.mono fun m h => ⟨_, by simpa using h.1, rfl⟩)
  refine ⟨u, ?_, fun hn ho => ?_, fun σ σ₁ S N χ k k₁ hχ => ?_⟩
  · obtain ⟨m, a, rfl⟩ := (ht.and hu).exists; exact a.1
  · have : ∀ᶠ m in NatHyperfilter, ∀ g ∈ (π m).G, ∀ x ∈ (π₁ m).G, g * x * g⁻¹ ∈ (π₁ m).G := los_eventually_forall fun g hg => los_eventually_forall fun x hx =>
      (h₁.field (g * x * g⁻¹)).1 (by simpa using hn _ ((h.field g).2 hg) _ ((h₁.field x).2 hx))
    obtain ⟨m, ⟨a, rfl⟩, b, c⟩ := ((ht.and hu).and (this.and (h.field.relIndex h₁.field))).exists
    exact a.2.1 b (c ▸ ho)
  obtain ⟨S', hS⟩ := k.exists_set
  obtain ⟨χ', c, e⟩ := hχ.seq _ _ k.field hS
  have cont : ∀ {χ : L.toSubgroup →* ℂ_[p]}, IsSeqChar S χ → Continuous (up χ) :=
    fun h => (continuous_algebraMap ℂ_[p] _).comp h.cont
  have l := k₁.hasLim star (f := fun g => up χ (incl hL g)) (f' := χ') ((cont hχ).comp (incl hL).continuous) hS
    (fun s hs => e s (hL hs)) ((c.and (k.field.le k₁.field hL)).mono fun m h => h.1.isFn.mono h.2 le_rfl)
  have main := (ht.and <| (h.field.unique k.field).and <| (h₁.field.unique k₁.field).and <| (k.modulus star hS).and c).mono
    fun m h => h.1.2.2 (σ m) (σ₁ m) (S' m) (χ' m) h.2.1 h.2.2.1 (h.2.1 ▸ h.2.2.2.1) (h.2.1 ▸ h.2.2.2.2)
  refine ⟨fun hN hi => l.unique ?_, fun hN hb I _ α hI hα h1 hinj => l.unique ?_⟩
  · refine ((HasLim.const _).mul (k.hasLim star (cont hχ) hS e (c.mono fun _ h => h.isFn))).congr ?_
    filter_upwards [main, hN, hi, hu] with m a b c d
    subst b d; exact (a.1 c).symm
  choose α' c' e' using fun i => exists_charSeq (α i) (hα i).lc (hα i).unr k.field hS
  refine ((HasLim.const _).mul (HasLim.prod _ fun i _ => k.hasLim star (f' := χ' * α' i) ((cont hχ).mul (cont (hα i).isSeqChar)) hS
    (fun s hs => (e s hs).mul (IsFnSeq.of_exact (e' i) s hs)) ((c.and (c' i)).mono fun _ h => (h.1.mul' h.2).isFn))).congr ?_
  have x : ∀ᶠ m in NatHyperfilter, ∀ i, IsChar (σ m).G (S' m) (α' i m) ∧ ∀ g ∈ (σ₁ m).G, α' i m g = 1 := eventually_all.2 fun i =>
    (c' i).and <| los_eventually_forall fun s hs => (e' i s (incl hL ⟨_, (k₁.field s).2 hs⟩) rfl).mono fun m h => h.trans (h1 _ _)
  have y : ∀ᶠ m in NatHyperfilter, ∀ i j, i ≠ j → ∃ g ∈ (σ m).G, α' i m g ≠ α' j m g := eventually_all.2 fun i =>
    eventually_all.2 fun j => eventually_imp_distrib_left.2 fun ne => by
      obtain ⟨s, g, hg, eg⟩ := (denseRange_ofSeq p).exists_mem_open
        (L.isOpen.isOpenMap_subtype_val _ (isOpen_ne_fun (hα i).lc.continuous (hα j).lc.continuous))
        (Set.Nonempty.image _ (DFunLike.ne_iff.1 (hinj.ne ne)))
      filter_upwards [e' i s g eg.symm, e' j s g eg.symm, (k.field s).1 (eg ▸ g.2)] with m a b c
      exact ⟨_, c, by rw [a, b]; exact hg⟩
  filter_upwards [main, hN, hb, hu, x, y, k.field.relIndex k₁.field, h.field.unique k.field,
    h₁.field.unique k₁.field] with m a b c d x y r e e₁
  rw [← e, ← e₁] at a
  subst b d; exact (a.2 c I (α' · m) (hI.trans r.symm) x y).symm

end Seq

end ArtinSoluble.Z
