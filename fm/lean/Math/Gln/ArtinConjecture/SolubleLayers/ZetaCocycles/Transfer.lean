import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.StatementOneForm
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main

noncomputable section

namespace ArtinSoluble.Z

open Filter Ultra Topology

theorem los {α : Type} [Nonempty α] {P : ℕ → α → Prop} (h : ∀ s : ℕ → α, ∀ᶠ m in NatHyperfilter, P m (s m)) :
    ∀ᶠ m in NatHyperfilter, ∀ a, P m a :=
  (h fun m => Classical.epsilon fun a => ¬ P m a).mono fun m hm a => by
    by_contra k; exact Classical.epsilon_spec (p := fun a => ¬ P m a) ⟨a, k⟩ hm

theorem los_eventually_imp {P Q : ℕ → Prop} (h : (∀ᶠ m in NatHyperfilter, P m) → ∀ᶠ m in NatHyperfilter, Q m) : ∀ᶠ m in NatHyperfilter, P m → Q m :=
  Ultrafilter.eventually_imp.2 h

theorem los_eventually_forall {α : Type} [Nonempty α] {P Q : ℕ → α → Prop}
    (h : ∀ s : ℕ → α, (∀ᶠ m in NatHyperfilter, Q m (s m)) → ∀ᶠ m in NatHyperfilter, P m (s m)) : ∀ᶠ m in NatHyperfilter, ∀ a, Q m a → P m a :=
  los fun s => los_eventually_imp (h s)

variable {p : ℕ} {L L₁ : LimitField p} {G G₁ : ℕ → Subgroup GQ} {S T : Set (Place p)} {S' T' : ℕ → Set QPlace}

theorem IsFieldSeq.le (h : IsFieldSeq L.toSubgroup G) (h₁ : IsFieldSeq L₁.toSubgroup G₁) (k : L₁ ≤ L) :
    ∀ᶠ m in NatHyperfilter, G₁ m ≤ G m := los_eventually_forall fun s hs => (h s).1 (k ((h₁ s).2 hs))

theorem IsFieldSeq.unique (h : IsFieldSeq L.toSubgroup G) (h₁ : IsFieldSeq L.toSubgroup G₁) :
    ∀ᶠ m in NatHyperfilter, G₁ m = G m := ((h.le h₁ le_rfl).and (h₁.le h le_rfl)).mono fun _ h => h.1.antisymm h.2

theorem toGQ_ofSeq_mem_iff_eventually (E : OpenSubgroup GQ) (s : ℕ → GQ) : toAbsoluteGalois p (ofSeq p s) ∈ E ↔ ∀ᶠ m in NatHyperfilter, s m ∈ E := by
  rw [toAbsGaloisRat_ofSeq]
  exact ⟨fun h => tendsto_ultralimit s (E.isOpen.mem_nhds h), E.isClosed.mem_of_tendsto (tendsto_ultralimit s)⟩

theorem IsSetSeq.not_mem (h : IsSetSeq S S') (v) : Place.ofSeq p v ∉ S ↔ ∀ᶠ m in NatHyperfilter, v m ∉ S' m := by
  rw [h v, Ultrafilter.eventually_not]

theorem IsSetSeq.subset (h : IsSetSeq S S') (h₁ : IsSetSeq T T') (k : S ⊆ T) : ∀ᶠ m in NatHyperfilter, S' m ⊆ T' m :=
  los_eventually_forall fun s hs => (h₁ s).1 (k ((h s).2 hs))

theorem IsSetSeq.unique (h : IsSetSeq S S') (h₁ : IsSetSeq S T') : ∀ᶠ m in NatHyperfilter, S' m = T' m :=
  ((h.subset h₁ le_rfl).and (h₁.subset h le_rfl)).mono fun _ h => h.1.antisymm h.2

theorem IsSetSeq.union (h : IsSetSeq S S') (h₁ : IsSetSeq T T') : IsSetSeq (S ∪ T) fun m => S' m ∪ T' m :=
  fun v => (or_congr (h v) (h₁ v)).trans Ultrafilter.eventually_or.symm

theorem exists_ofSeq_mem_prime (L : LimitField p) (w : Place p) : ∃ v, Place.ofSeq p v ∈ w.prime L := by
  obtain ⟨g, v, rfl⟩ := w.exists_eq_smul_ofSeq
  obtain ⟨s, hs⟩ := L.exists_ofSeq g⁻¹
  refine ⟨fun m => s⁻¹ m • v m, _, inv_mem hs, ?_⟩
  rw [← Place.ofSeq_smul, smul_smul]; simp

theorem IsFieldSeq.prime (h : IsFieldSeq L.toSubgroup G) (v : ℕ → QPlace) :
    IsSetSeq ((Place.ofSeq p v).prime L) fun m => primeOf (G m) (v m) := by
  refine fun u => ⟨fun ⟨g, hg, e⟩ => ?_, fun k => ?_⟩
  · have := congrArg Place.char e
    rw [Place.char_smul, Place.char_ofSeq, Place.char_ofSeq, Germ.coe_eq] at this
    obtain ⟨s, hs⟩ := (this.mono fun m h => QPlace.exists_smul_eq h).choice
    have hD : (ofSeq p s)⁻¹ * g ∈ (Place.ofSeq p v).D := by
      rw [Place.mem_D, mul_smul, e, inv_smul_eq_iff, Place.ofSeq_smul, Place.ofSeq_congr hs]
    rw [Place.D_ofSeq] at hD
    obtain ⟨d, hd, k⟩ := exists_ofSeq_of_mem_limSub hD L
    have := (h (s * d)).1 (by simpa [mul_assoc] using L.toSubgroup.mul_mem hg k)
    filter_upwards [this, hs] with m h1 h2
    exact ⟨_, h1, by rw [Pi.mul_apply, mul_smul, QPlace.mem_D.1 (hd m), h2]⟩
  · obtain ⟨s, hs⟩ := Eventually.choice k
    exact ⟨ofSeq p s, (h s).2 (hs.mono fun _ h => h.1), by
      rw [Place.ofSeq_smul, Place.ofSeq_congr (hs.mono fun _ h => h.2)]⟩

theorem IsFieldSeq.exists_setSeq (h : IsFieldSeq L.toSubgroup G) (hS : IsPrimeSet L S) : ∃ S', IsSetSeq S S' := by
  obtain ⟨n, w, hw⟩ := hS.exists_reps
  choose v hv using fun i => exists_ofSeq_mem_prime L (w i)
  refine ⟨fun m => ⋃ i, primeOf (G m) (v i m), fun u => ?_⟩
  simp only [Set.mem_iUnion, Ultrafilter.eventually_exists_iff]
  rw [← exists_congr fun i => h.prime (v i) u]
  simp only [Place.prime_eq_of_mem (hv _)]
  exact ⟨hw.surj _, fun ⟨i, g, hg, e⟩ => e ▸ hS.stable g hg _ (hw.mem i)⟩

theorem IsSetSeq.isFinPl (k : IsSetSeq S S') (h : IsFieldSeq L.toSubgroup G) (hS : IsPrimeSet L S) :
    ∀ᶠ m in NatHyperfilter, IsFinitePlaceSet (G m) (S' m) := by
  have h1 : ∀ᶠ m in NatHyperfilter, ∀ g ∈ G m, ∀ v ∈ S' m, g • v ∈ S' m := los_eventually_forall fun s hs => los_eventually_forall fun v hv =>
    (k _).1 (Place.ofSeq_smul (p := p) s v ▸ hS.stable _ ((h s).2 hs) _ ((k v).2 hv))
  have h2 : ∀ᶠ m in NatHyperfilter, ∀ v ∈ S' m, v.char ∈ (fun c : Germ (NatHyperfilter : Filter ℕ) ℕ => Quot.out c m) '' (Place.char '' S) := los_eventually_forall fun v hv => by
    have : ((Quot.out (Place.ofSeq p v).char : ℕ → ℕ) : Germ (NatHyperfilter : Filter ℕ) ℕ) = ↑(fun m => (v m).char) :=
      (Quot.out_eq _).trans (Place.char_ofSeq v)
    exact (Germ.coe_eq.1 this).mono fun m e => ⟨_, ⟨_, (k v).2 hv, rfl⟩, e⟩
  filter_upwards [h1, h2] with m h1 h2
  exact ⟨h1, (hS.finite.image _).subset (Set.image_subset_iff.2 h2)⟩

theorem relIndex_seq {D H : Subgroup (𝔾 p)} {D' H' : ℕ → Subgroup GQ}
    (h1 : ∀ s : ℕ → GQ, (∀ᶠ m in NatHyperfilter, s m ∈ D' m) → ofSeq p s ∈ D)
    (h2 : ∀ g ∈ D, ∃ s : ℕ → GQ, (∀ᶠ m in NatHyperfilter, s m ∈ D' m) ∧ g⁻¹ * ofSeq p s ∈ H)
    (h3 : ∀ s : ℕ → GQ, (∀ᶠ m in NatHyperfilter, s m ∈ D' m) → (ofSeq p s ∈ H ↔ ∀ᶠ m in NatHyperfilter, s m ∈ H' m))
    (h0 : H.relIndex D ≠ 0) : ∀ᶠ m in NatHyperfilter, (H' m).relIndex (D' m) = H.relIndex D := by
  have : Finite (D ⧸ H.subgroupOf D) := Nat.finite_of_card_ne_zero h0
  have : ∀ c : D ⧸ H.subgroupOf D, ∃ (s : ℕ → GQ) (h : ∀ᶠ m in NatHyperfilter, s m ∈ D' m), c = ↑(⟨_, h1 s h⟩ : D) := by
    rintro ⟨g⟩
    obtain ⟨s, h, k⟩ := h2 g g.2
    exact ⟨s, h, QuotientGroup.eq.2 k⟩
  choose r hr e using this
  have key : ∀ c s (h : ∀ᶠ m in NatHyperfilter, s m ∈ D' m), c = ↑(⟨_, h1 s h⟩ : D) ↔ ∀ᶠ m in NatHyperfilter, (r c m)⁻¹ * s m ∈ H' m := by
    intro c s h
    refine Iff.trans ?_ (h3 ((r c)⁻¹ * s) (((hr c).and h).mono fun m h => mul_mem (inv_mem h.1) h.2))
    conv_lhs => rw [e c]
    rw [QuotientGroup.eq, map_mul, map_inv]; rfl
  have a : ∀ᶠ m in NatHyperfilter, ∀ c d, (r c m)⁻¹ * r d m ∈ H' m → c = d := eventually_all.2 fun c => eventually_all.2 fun d =>
    los_eventually_imp fun h => .of_forall fun _ => ((key c _ (hr d)).2 h).trans (e d).symm
  have b : ∀ᶠ m in NatHyperfilter, ∀ g ∈ D' m, ∃ c, (r c m)⁻¹ * g ∈ H' m := los_eventually_forall fun s h =>
    ((key _ s h).1 rfl).mono fun _ h => ⟨_, h⟩
  filter_upwards [a, b, eventually_all.2 hr] with m a b hr
  refine (Nat.card_eq_of_bijective (fun c => ((⟨r c m, hr c⟩ : D' m) : D' m ⧸ (H' m).subgroupOf (D' m)))
    ⟨fun c d h => a c d (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 h)), ?_⟩).symm
  rintro ⟨g⟩
  exact (b g g.2).imp fun c h => QuotientGroup.eq.2 h

theorem IsFieldSeq.relIndex (h : IsFieldSeq L.toSubgroup G) (h₁ : IsFieldSeq L₁.toSubgroup G₁) :
    ∀ᶠ m in NatHyperfilter, (G₁ m).relIndex (G m) = L₁.toSubgroup.relIndex L := by
  refine relIndex_seq (fun s => (h s).2) (fun g hg => ?_) (fun s _ => h₁ s) Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨s, hs⟩ := LimitField.exists_ofSeq (L ⊓ L₁) g
  exact ⟨s, (h s).1 (by simpa using L.toSubgroup.mul_mem hg hs.1), hs.2⟩

theorem mem_inf_sup {Γ : Type} [Group Γ] {D K I : Subgroup Γ} (hI : I ≤ D)
    (hn : ∀ g ∈ D, ∀ x ∈ I, g * x * g⁻¹ ∈ I) {x : Γ} (hx : x ∈ D) : x ∈ D ⊓ K ⊔ I ↔ ∃ i ∈ I, x * i ∈ K := by
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right (D ⊓ K) I
    (fun g hg => Subgroup.mem_normalizer_iff.2 fun y => ⟨hn g hg.1 y, fun h => by
      simpa [mul_assoc] using hn g⁻¹ (D.inv_mem hg.1) _ h⟩)]
  constructor
  · rintro ⟨a, ha, i, hi, rfl⟩; exact ⟨i⁻¹, I.inv_mem hi, by simpa using ha.2⟩
  · rintro ⟨i, hi, h⟩; exact ⟨x * i, ⟨D.mul_mem hx (hI hi), h⟩, i⁻¹, I.inv_mem hi, by simp⟩

theorem ofSeq_mem_I {v : ℕ → QPlace} {s : ℕ → GQ} (h : ∀ᶠ m in NatHyperfilter, s m ∈ (v m).I) :
    ofSeq p s ∈ (Place.ofSeq p v).I := Place.I_ofSeq (p := p) v ▸ ofSeq_mem_limSub h

theorem ofSeq_mem_D {v : ℕ → QPlace} {s : ℕ → GQ} (h : ∀ᶠ m in NatHyperfilter, s m ∈ (v m).D) :
    ofSeq p s ∈ (Place.ofSeq p v).D := Place.D_ofSeq (p := p) v ▸ ofSeq_mem_limSub h

theorem IsFieldSeq.mem_sup (h : IsFieldSeq L.toSubgroup G) {v : ℕ → QPlace} {s : ℕ → GQ}
    (hs : ∀ᶠ m in NatHyperfilter, s m ∈ (v m).D) :
    ofSeq p s ∈ (Place.ofSeq p v).D ⊓ L ⊔ (Place.ofSeq p v).I ↔ ∀ᶠ m in NatHyperfilter, ∃ i ∈ (v m).I, s m * i ∈ G m := by
  rw [mem_inf_sup (Place.I_le_D _) (fun _ h _ => Place.conj_mem_I h) (ofSeq_mem_D hs)]
  refine ⟨fun ⟨i, hi, k⟩ => ?_, fun k => ?_⟩
  · obtain ⟨t, ht, e⟩ := exists_ofSeq_of_mem_limSub (Place.I_ofSeq (p := p) v ▸ hi) L
    exact ((h (s * t)).1 (by simpa [mul_assoc] using L.toSubgroup.mul_mem k e)).mono fun m h => ⟨_, ht m, h⟩
  · obtain ⟨t, ht⟩ := k.choice
    exact ⟨_, ofSeq_mem_I (ht.mono fun _ h => h.1), map_mul (ofSeq p) s t ▸ (h _).2 (ht.mono fun _ h => h.2)⟩

theorem IsFieldSeq.resDeg (h : IsFieldSeq L.toSubgroup G) (v : ℕ → QPlace) :
    ∀ᶠ m in NatHyperfilter, resDeg (G m) (v m) = (Place.ofSeq p v).resDeg L := by
  refine relIndex_seq (fun _ => ofSeq_mem_D) (fun g hg => ?_) (fun s hs => ?_) (Place.resDeg_pos L _).ne'
  · obtain ⟨t, ht, e⟩ := exists_ofSeq_of_mem_limSub (Place.D_ofSeq (p := p) v ▸ hg) L
    exact ⟨t, .of_forall ht, Subgroup.mem_sup_left
      (Subgroup.mem_inf.2 ⟨mul_mem (inv_mem hg) (ofSeq_mem_D (.of_forall ht)), e⟩)⟩
  · exact (h.mem_sup hs).trans (eventually_congr (hs.mono fun m hs =>
      (mem_inf_sup (QPlace.I_le_D _) (fun _ h _ => QPlace.conj_mem_I h) hs).symm))

theorem IsFieldSeq.exists_frob (h : IsFieldSeq L.toSubgroup G) (v : ℕ → QPlace) :
    ∃ φ, (∀ᶠ m in NatHyperfilter, IsFrob (G m) (v m) (φ m)) ∧ (Place.ofSeq p v).IsFrob L (ofSeq p φ) := by
  choose s hs using fun m => (v m).exists_isFrob
  set w := Place.ofSeq p v
  have : ((w.D ⊓ L ⊔ w.I).subgroupOf w.D).Normal := ⟨fun n hn g => Subgroup.mem_subgroupOf.2 <| by
    simpa using mul_mem (Subgroup.mem_sup_right (S := w.D ⊓ L) (Place.commutator_mem_I g.2 n.2))
      (Subgroup.mem_subgroupOf.1 hn)⟩
  have k : ofSeq p s ^ w.resDeg L ∈ w.D ⊓ L ⊔ w.I := Subgroup.mem_subgroupOf.1 <|
    ((w.D ⊓ L ⊔ w.I).subgroupOf w.D).pow_index_mem ⟨_, ofSeq_mem_D (.of_forall fun m => (hs m).mem_D)⟩
  rw [← map_pow] at k
  obtain ⟨t, ht⟩ := ((h.mem_sup (s := s ^ w.resDeg L) (.of_forall fun m => pow_mem (hs m).mem_D _)).1 k).choice
  refine ⟨s ^ w.resDeg L * t, ?_, (h _).2 (ht.mono fun _ h => h.2), _, Place.isFrobQ_ofSeq hs, ?_⟩
  · filter_upwards [ht, h.resDeg v] with m ht e
    exact ⟨ht.2, _, hs m, by simpa [e, w] using ht.1⟩
  · simpa using ofSeq_mem_I (ht.mono fun _ h => h.1)

theorem exists_locallyConstant_seq {X : Type} {f : L.toSubgroup → X} (hf : IsLocallyConstant f) :
    ∃ f' : ℕ → GQ → X, (∀ m, IsLocallyConstant (f' m)) ∧
      ∀ s (h : ofSeq p s ∈ L.toSubgroup), ∀ᶠ m in NatHyperfilter, f' m (s m) = f ⟨_, h⟩ := by
  have : ∀ g : L.toSubgroup, ∃ M : GaloisSeq p, ∀ x : L.toSubgroup, g.1⁻¹ * x.1 ∈ M.field → f x = f g := fun g => by
    obtain ⟨V, hV, e⟩ := isOpen_induced_iff.1 (hf.isOpen_fiber (f g))
    have e := Set.ext_iff.1 e
    obtain ⟨M, hM⟩ := GaloisSeq.exists_field_subset (V := (g.1 * ·) ⁻¹' V)
      ((hV.preimage (by fun_prop)).mem_nhds (by simpa using e g))
    exact ⟨M, fun x hx => (e x).1 (by simpa using hM hx)⟩
  choose M hM using this
  choose r hr using fun g : L.toSubgroup => (M g).field.exists_ofSeq g.1
  obtain ⟨t, ht⟩ := finite_cover_nhds (U := fun g : L.toSubgroup => {x | g.1⁻¹ * x.1 ∈ (M g).field})
    fun g => continuous_subtype_val.continuousAt.eventually ((M g).field.eventually_mem g.1)
  refine ⟨fun m a => f (Classical.epsilon fun g => g ∈ t ∧ (r g m)⁻¹ * a ∈ (M g).U m), fun m => ?_, fun s h => ?_⟩
  · refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
    have : ∀ᶠ b in 𝓝 a, ∀ g ∈ t, a⁻¹ * b ∈ (M g).U m := (eventually_all_finset t).2 fun g _ =>
      (((M g).isOpen m).preimage (f := (a⁻¹ * ·)) (by fun_prop)).mem_nhds (by simp)
    filter_upwards [this] with b hb
    congr 2; ext g
    refine and_congr_right fun hg => ?_
    rw [← Subgroup.mul_mem_cancel_right _ (hb g hg) (y := (r g m)⁻¹ * a)]; simp [mul_assoc]
  · have : ∀ᶠ m in NatHyperfilter, ∀ g ∈ t, ((r g m)⁻¹ * s m ∈ (M g).U m ↔ g.1⁻¹ * ofSeq p s ∈ (M g).field) :=
      (eventually_all_finset t).2 fun g _ => by
        have e : g.1⁻¹ * ofSeq p s ∈ (M g).field ↔ ∀ᶠ m in NatHyperfilter, (r g m)⁻¹ * s m ∈ (M g).U m := by
          refine Iff.trans ?_ ((M g).ofSeq_mem_field ((r g)⁻¹ * s))
          rw [← mul_mem_cancel_left (hr g) (y := ofSeq p ((r g)⁻¹ * s))]; simp [mul_assoc]
        by_cases k : g.1⁻¹ * ofSeq p s ∈ (M g).field
        · exact (e.1 k).mono fun _ h => iff_of_true h k
        · exact (Ultrafilter.eventually_not.2 (mt e.2 k)).mono fun _ h => iff_of_false h k
    filter_upwards [this] with m e
    obtain ⟨g, hg, k⟩ := Set.mem_iUnion₂.1 (ht.ge (Set.mem_univ ⟨_, h⟩))
    have := Classical.epsilon_spec (p := fun g => g ∈ t ∧ (r g m)⁻¹ * s m ∈ (M g).U m) ⟨g, hg, (e g hg).2 k⟩
    exact (hM _ ⟨_, h⟩ ((e _ this.1).1 this.2)).symm

structure IsAb {X : Type} {L : Subgroup (𝔾 p)} (S : Set (Place p)) (f : L → X) : Prop where
  comm : ∀ g a b, f (g * (a * b)) = f (g * (b * a))
  unr : ∀ w ∉ S, ∀ g i : L, ↑i ∈ w.I → f (g * i) = f g

structure IsLimFn {X : Type} [TopologicalSpace X] {L : Subgroup (𝔾 p)} (S : Set (Place p)) (f : L → X) : Prop
    extends IsAb S f where
  cont : Continuous f

theorem IsAb.comp₂ {X Y W : Type} {L : Subgroup (𝔾 p)} {f : L → X} {g : L → Y} (hf : IsAb S f) (hg : IsAb S g)
    (F : X → Y → W) : IsAb S fun a => F (f a) (g a) :=
  ⟨fun _ _ _ => by rw [hf.comm, hg.comm], fun w h _ _ k => by rw [hf.unr w h _ _ k, hg.unr w h _ _ k]⟩

theorem IsAb.comp {X Y : Type} {L : Subgroup (𝔾 p)} {f : L → X} (hf : IsAb S f) (F : X → Y) :
    IsAb S fun a => F (f a) := hf.comp₂ hf fun _ => F

theorem IsAb.isFn {X Y : Type} [TopologicalSpace Y] {f : L.toSubgroup → X} (hf : IsAb S f)
    (h : IsFieldSeq L.toSubgroup G) (k : IsSetSeq S S') {f' : ℕ → GQ → X} (hl : ∀ m, IsLocallyConstant (f' m))
    (e : ∀ s (h : ofSeq p s ∈ L.toSubgroup), ∀ᶠ m in NatHyperfilter, f' m (s m) = f ⟨_, h⟩) :
    ∀ᶠ m in NatHyperfilter, ∀ F : X → Y, IsFn (G m) (S' m) fun a => F (f' m a) := by
  have e' : ∀ s (g : L.toSubgroup), ofSeq p s = g → ∀ᶠ m in NatHyperfilter, f' m (s m) = f g := by
    rintro s ⟨g, hg⟩ ⟨⟩; exact e s hg
  have h1 : ∀ᶠ m in NatHyperfilter, ∀ g ∈ G m, ∀ a ∈ G m, ∀ b ∈ G m, f' m (g * (a * b)) = f' m (g * (b * a)) :=
    los_eventually_forall fun g hg => los_eventually_forall fun a ha => los_eventually_forall fun b hb => by
      rw [← h] at hg ha hb
      filter_upwards [e' (g * (a * b)) (⟨_, hg⟩ * (⟨_, ha⟩ * ⟨_, hb⟩)) (by simp),
        e' (g * (b * a)) (⟨_, hg⟩ * (⟨_, hb⟩ * ⟨_, ha⟩)) (by simp)] with m x y
      exact x.trans ((hf.comm _ _ _).trans y.symm)
  have h2 : ∀ᶠ m in NatHyperfilter, ∀ v ∉ S' m, ∀ g ∈ G m, ∀ i ∈ G m, i ∈ v.I → f' m (g * i) = f' m g :=
    los_eventually_forall fun v hv => los_eventually_forall fun g hg => los_eventually_forall fun i hi => los_eventually_imp fun hI => by
      rw [← h] at hg hi
      filter_upwards [e' (g * i) (⟨_, hg⟩ * ⟨_, hi⟩) (by simp), e g hg] with m x y
      exact x.trans ((hf.unr _ ((k.not_mem v).2 hv) _ _ (ofSeq_mem_I hI)).trans y.symm)
  filter_upwards [h1, h2] with m h1 h2 F
  exact ⟨((hl m).comp F).continuous.continuousOn, fun g hg a ha b hb => congrArg F (h1 g hg a ha b hb),
    fun v hv g hg i hi hI => congrArg F (h2 v hv g hg i hi hI)⟩

variable [Fact p.Prime]

theorem IsLimFn.exists_seq' {f : L.toSubgroup → Ultra ℂ_[p]} (hf : IsLimFn S f) (h : IsFieldSeq L.toSubgroup G)
    (k : IsSetSeq S S') (c : L.toSubgroup → ℕ → ℂ_[p]) (hc : ∀ g, HasLim (c g) (f g)) :
    ∃ f', IsFnSeq f f' ∧ (∀ᶠ m in NatHyperfilter, IsFn (G m) (S' m) (f' m)) ∧ ∀ m a, ∃ g, f' m a = c g m := by
  let r (n : ℕ) (z : Ultra ℂ_[p]) : L.toSubgroup := Classical.epsilon fun g => f g ∈ Metric.ball z ((1 / 2) ^ n)
  have hr : ∀ n g, ‖f (r n (f g)) - f g‖ < (1 / 2) ^ n := fun n g => mem_ball_iff_norm.1 <|
    Classical.epsilon_spec (p := fun a => f a ∈ Metric.ball (f g) ((1 / 2) ^ n)) ⟨g, Metric.mem_ball_self (by positivity)⟩
  have hl : ∀ n, IsLocallyConstant (r n) := fun n => (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
    filter_upwards [Metric.ball_mem_nhds z (ε := (1 / 2) ^ n) (by positivity)] with y hy
    simp only [r, IsUltrametricDist.ball_eq_of_mem hy]
  choose F hF e using fun n => exists_locallyConstant_seq ((hl n).comp_continuous hf.cont)
  have lim : ∀ n s hs, HasLim (fun m => c (F n m (s m)) m) (f (r n (f ⟨ofSeq p s, hs⟩))) := fun n s hs =>
    (hc _).congr ((e n s hs).mono fun m h => by rw [h]; rfl)
  obtain ⟨j, hj⟩ := exists_diag (P := fun n m => IsFn (G m) (S' m) (fun a => c (F n m a) m) ∧
      ∀ i ∈ Finset.Iic n, ∀ a ∈ G m, ‖c (F n m a) m - c (F i m a) m‖ < 2 * (1 / 2) ^ i) fun n =>
    (((hf.toIsAb.comp (r n)).isFn h k (hF n) (e n)).mono fun m h => h (c · m)).and <|
      (eventually_all_finset _).2 fun i hi => los_eventually_forall fun s hs =>
        ((lim n s ((h s).2 hs)).sub (lim i s ((h s).2 hs))).eventually_lt <| by
          have a := hr n ⟨_, (h s).2 hs⟩
          have b := hr i ⟨_, (h s).2 hs⟩
          have : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_Iic.1 hi)
          rw [← sub_sub_sub_cancel_right _ _ (f ⟨_, (h s).2 hs⟩)]
          exact (norm_sub_le _ _).trans_lt (by linarith)
  refine ⟨fun m a => c (F (j m) m a) m, fun s hs => .of_approx fun d hd => ?_, (hj 0).mono fun _ h => h.2.1,
    fun _ _ => ⟨_, rfl⟩⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hd) (one_half_lt_one (α := ℝ))
  refine ⟨_, _, lim n s hs, ?_, ?_⟩
  · rw [norm_sub_rev]; linarith [hr n ⟨_, hs⟩]
  · filter_upwards [hj n, (h s).1 hs] with m a b
    linarith [a.2.2 n (Finset.mem_Iic.2 a.1) _ b]

theorem IsLimFn.exists_seq {f : L.toSubgroup → Ultra ℂ_[p]} (hf : IsLimFn S f) (h : IsFieldSeq L.toSubgroup G)
    (k : IsSetSeq S S') : ∃ f', IsFnSeq f f' ∧ ∀ᶠ m in NatHyperfilter, IsFn (G m) (S' m) (f' m) := by
  choose c hc using fun g => Ultra.exists_seq (f g)
  exact (hf.exists_seq' h k c hc).imp fun _ h => ⟨h.1, h.2.1⟩

theorem exists_charSeq (χ : L.toSubgroup →* ℂ_[p]) (hl : IsLocallyConstant χ) (hu : UnrOut S χ)
    (h : IsFieldSeq L.toSubgroup G) (k : IsSetSeq S S') : ∃ χ' : ℕ → GQ → ℂ_[p],
    (∀ᶠ m in NatHyperfilter, IsChar (G m) (S' m) (χ' m)) ∧ ∀ s (g : L.toSubgroup), ofSeq p s = g → ∀ᶠ m in NatHyperfilter, χ' m (s m) = χ g := by
  obtain ⟨f, hf, e⟩ := exists_locallyConstant_seq hl
  have e' : ∀ s (g : L.toSubgroup), ofSeq p s = g → ∀ᶠ m in NatHyperfilter, f m (s m) = χ g := by
    rintro s ⟨g, hg⟩ ⟨⟩; exact e s hg
  refine ⟨f, ?_, e'⟩
  have h1 : ∀ᶠ m in NatHyperfilter, ∀ a ∈ G m, ∀ b ∈ G m, f m (a * b) = f m a * f m b := los_eventually_forall fun a ha => los_eventually_forall fun b hb => by
    rw [← h] at ha hb
    filter_upwards [e' (a * b) (⟨_, ha⟩ * ⟨_, hb⟩) (by simp), e a ha, e b hb] with m x y z
    rw [y, z, ← map_mul]; exact x
  have h2 : ∀ᶠ m in NatHyperfilter, ∀ v ∉ S' m, ∀ i ∈ G m, i ∈ v.I → f m i = 1 :=
    los_eventually_forall fun v hv => los_eventually_forall fun i hi => los_eventually_imp fun hI => (e i ((h i).2 hi)).mono fun m x =>
      x.trans (hu _ ((k.not_mem v).2 hv) _ (ofSeq_mem_I hI))
  filter_upwards [h1, h2, e' 1 1 (by simp)] with m h1 h2 h3
  exact ⟨(hf m).continuous.continuousOn, h3.trans χ.map_one, h1, h2⟩

theorem norm_p_lt_one : ‖(p : ℂ_[p])‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one

theorem char_of_mem_placesOf {ι : ℂ →+* ℂ_[p]} {Φ : Set GQ} {v : QPlace} (h : v ∈ placesOf ι Φ) : v.char = p := by
  obtain ⟨g, -, h⟩ := h
  exact QPlace.char_eq_of_mem Fact.out ((h _).2 (by simpa using norm_p_lt_one (p := p)))

open Pointwise in
theorem Base.isModulus (B : Base p) (star : Bool) {G : Subgroup GQ} {S : Set QPlace} (hG : G ≤ B.E)
    (hS : IsFinitePlaceSet G S) (hp : ∀ v : QPlace, v.char = p → v ∈ S) : B.IsModulus star G S (B.P star) := by
  refine ⟨hS, ⟨?_, (Set.finite_singleton p).subset (Set.image_subset_iff.2 fun _ => char_of_mem_placesOf)⟩, le_rfl,
    fun v h => hp v (char_of_mem_placesOf h), fun v h => ⟨hp v (char_of_mem_placesOf h), ?_⟩⟩
  · rintro a ha v ⟨g, hg, h⟩
    refine ⟨g * a⁻¹, (mul_mem_cancel_right (inv_mem (show a ∈ B.E from hG ha))).trans hg, fun x => ?_⟩
    rw [QPlace.smul_ideal, Ideal.mem_pointwise_smul_iff_inv_smul_mem, h]; rfl
  · have hc := char_of_mem_placesOf h
    obtain ⟨g, hg, h⟩ := h
    rintro ⟨g', hg', h'⟩
    have : g'⁻¹ * g ∈ B.E := B.split v hc <| QPlace.mem_D.2 <| QPlace.ext <| Ideal.ext fun x => by
      rw [QPlace.smul_ideal, Ideal.mem_pointwise_smul_iff_inv_smul_mem, h, h']
      change ‖B.ι (Qb.toC ((g * (g'⁻¹ * g)⁻¹) x))‖ < 1 ↔ _
      rw [show g * (g'⁻¹ * g)⁻¹ = g' by group]
    have e := mul_mem_cancel_right this (y := g')
    cases star <;> simp_all [Base.type]

end ArtinSoluble.Z
