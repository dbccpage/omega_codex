import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part05

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.G
open Filter Topology Multiplicative Subgroup ProPGrothendieck.CurveTowers.X.E ProPGrothendieck.MotivicMarkedExtensions.T1.B
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] {H K : Subgroup P} {E G t : P → ℤ_[p]} {h h' : ℕ} {a b : Fin h → H} {a' b' : Fin h' → K}
variable (a b) in
def surfaceSymplecticPairing : (P → ℤ_[p]) →ₗ[ℤ_[p]] (P → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p] := LinearMap.mk₂ _ (fun E G => ∑ i, (E (a i) * G (b i) - E (b i) * G (a i)))
  (fun _ _ _ => (Finset.sum_congr rfl fun _ _ => by simp only [Pi.add_apply]; ring).trans Finset.sum_add_distrib) (fun _ _ _ => by simp [Finset.mul_sum, mul_sub, mul_assoc])
  (fun _ _ _ => (Finset.sum_congr rfl fun _ _ => by simp only [Pi.add_apply]; ring).trans Finset.sum_add_distrib) (fun _ _ _ => by simp [Finset.mul_sum, mul_sub, mul_left_comm])
theorem surfaceSymplecticPairing_apply (E G : P → ℤ_[p]) : surfaceSymplecticPairing a b E G = ∑ i, (E (a i) * G (b i) - E (b i) * G (a i)) := rfl
theorem surfaceSymplecticPairing_swap (E G : P → ℤ_[p]) : surfaceSymplecticPairing a b E G = - surfaceSymplecticPairing a b G E := by
  rw [surfaceSymplecticPairing_apply, surfaceSymplecticPairing_apply, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem dvd_surfaceSymplecticPairing (E : P → ℤ_[p]) {q} (d : ∀ x ∈ H, q ∣ G x) : q ∣ surfaceSymplecticPairing a b E G := by
  rw [surfaceSymplecticPairing_apply]; exact Finset.dvd_sum fun i _ => ((d _ (b i).2).mul_left _).sub ((d _ (a i).2).mul_left _)
variable [TopologicalSpace P]
variable (H E) in
def HfP : Submodule ℤ_[p] (P → ℤ_[p]) where
  carrier := {G | ∃ f : P → ℤ_[p], ContinuousOn f H ∧ ∀ a ∈ H, ∀ b ∈ H, f (a * b) = f a + f b + E a * G b}
  add_mem' := fun ⟨f, u⟩ ⟨g, v⟩ => ⟨f + g, u.1.add v.1, fun a m b n => by simp only [Pi.add_apply, u.2 a m b n, v.2 a m b n]; ring⟩
  zero_mem' := ⟨0, continuousOn_const, by simp⟩
  smul_mem' := fun c _ ⟨f, u⟩ => ⟨c • f, continuousOn_const.mul u.1, fun a m b n => by simp only [Pi.smul_apply, u.2 a m b n, smul_eq_mul]; ring⟩
theorem hf_pm (u : G ∈ HfP H E) (l : K ≤ H) : G ∈ HfP K E := u.imp fun _ v => ⟨v.1.mono l, fun a m b n => v.2 a (l m) b (l n)⟩
variable (p a b) in
def HfO : Prop := (∃ ι : (Fin h ⊕ Fin h → ℤ_[p]) →ₗ[ℤ_[p]] P → ℤ_[p], ∀ v, ι v ∈ HfA _ H ∧ ∀ i, ι v (Sum.elim a b i).1 = v i) ∧
  ∀ E ∈ HfA ℤ_[p] H, ((∀ i, E (Sum.elim a b i).1 = 0) → ∀ x ∈ H, E x = 0) ∧ ∀ G ∈ HfA _ H, G ∈ HfP H E ↔ surfaceSymplecticPairing a b E G = 0
theorem pairing_property_of_isProPSurfaceGroup (om : GoodReductionTowerFrames.ClassesAndPairing) [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] (o : IsOpen (H : Set P)) (p2 : p ≠ 2) (s : IsProPSurfaceGroup p a b) : HfO p a b := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen o).isCompact
  obtain ⟨u, w⟩ := om p H h a b p2 s
  have m {E} (e : E ∈ HfA ℤ_[p] H) : E ∘ Subtype.val ∈ GoodReductionTowerFrames.HomClassModule (P := H) p := Submodule.subset_span ⟨e.1.domRestrict, fun a b => e.2 a a.2 b b.2⟩
  choose φ φ1 φ2 φ3 using fun i : Fin h ⊕ Fin h => (u (fun j => Pi.single (M := fun _ => ℤ_[p]) i 1 (.inl j)) fun j => Pi.single (M := fun _ => ℤ_[p]) i 1 (.inr j)).exists
  have φ4 (i j) : φ i (Sum.elim a b j) = Pi.single (M := fun _ => ℤ_[p]) i 1 j := j.rec (congrFun (φ2 i)) (congrFun (φ3 i))
  refine ⟨⟨Fintype.linearCombination _ fun i => Function.extend Subtype.val (φ i) 0, fun v => ⟨?_, fun j => by
    simp [Fintype.linearCombination_apply, φ4, Pi.single_apply]⟩⟩, fun E e => ⟨fun v x n => congrFun ((u 0 0).unique ⟨m e, funext fun i => v (.inl i), funext fun i => v (.inr i)⟩ ⟨zero_mem _, rfl, rfl⟩) ⟨x, n⟩,
      fun G g => .trans ⟨fun ⟨f, c⟩ => ⟨f ∘ Subtype.val, c.1.domRestrict, fun a b => c.2 a a.2 b b.2⟩, fun ⟨f, c⟩ => ⟨Function.extend Subtype.val f 0, continuousOn_iff_continuous_domRestrict.2 (c.1.congr fun d => (hf_ev f d).symm),
        fun a m b n => (hf_ev f (⟨a, m⟩ * ⟨b, n⟩)).trans ((c.2 _ _).trans (by rw [← hf_ev f ⟨a, m⟩, ← hf_ev f ⟨b, n⟩]; rfl))⟩⟩ (w _ (m e) _ (m g))⟩⟩
  rw [Fintype.linearCombination_apply]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  have := (show GoodReductionTowerFrames.HomClassModule p ≤ HfA ℤ_[p] (⊤ : Subgroup H) from Submodule.span_le.2 fun E e => ⟨e.1.continuousOn, fun a _ b _ => e.2 a b⟩) (φ1 i)
  exact hf_ex (continuousOn_univ.1 this.1) fun x y => this.2 x trivial y trivial
theorem hf_is (o : HfO p a b) (o' : HfO p a' b') (l : K ≤ H) (t1 : t ∈ HfA _ H) (t2 : ¬ ∀ x ∈ H, (p : ℤ_[p]) ∣ t x) (t3 : ∀ x ∈ K, (p : ℤ_[p]) ∣ t x) (e : E ∈ HfA _ H) (g : G ∈ HfA _ H) : (p : ℤ_[p]) ∣ surfaceSymplecticPairing a' b' E G := by
  have k {E} (e : E ∈ HfA _ H) (u : ¬ (p : ℤ_[p]) ∣ surfaceSymplecticPairing a b E t) : (p : ℤ_[p]) ∣ surfaceSymplecticPairing a' b' E G := by
    have m := sub_mem (Submodule.smul_mem _ (surfaceSymplecticPairing a b E t) g) (Submodule.smul_mem _ (surfaceSymplecticPairing a b E G) t1)
    have := ((o'.2 E (continuousHomOn_mono e l)).2 _ (continuousHomOn_mono m l)).1 (hf_pm (((o.2 E e).2 _ m).2 (by simp [mul_comm])) l)
    rw [map_sub, map_smul, map_smul, sub_eq_zero] at this
    exact (PadicInt.prime_p.dvd_or_dvd (((dvd_surfaceSymplecticPairing E t3).mul_left _).trans this.symm.dvd)).resolve_left u
  obtain ⟨⟨ι, i⟩, o2⟩ := o
  obtain ⟨v, u⟩ : ∃ v, ¬ (p : ℤ_[p]) ∣ surfaceSymplecticPairing a b (ι v) t := by
    by_contra! u
    have ia (v j) : ι v (a j) = v (.inl j) := (i v).2 (.inl j)
    have ib (v j) : ι v (b j) = v (.inr j) := (i v).2 (.inr j)
    choose w hw using show ∀ j, (p : ℤ_[p]) ∣ t (Sum.elim a b j).1 from Sum.rec (fun j => by simpa [surfaceSymplecticPairing_apply, ia, ib, Pi.single_apply] using u (Pi.single (.inr j) 1)) fun j => by simpa [surfaceSymplecticPairing_apply, ia, ib, Pi.single_apply] using u (Pi.single (.inl j) 1)
    exact t2 fun x m => ⟨ι w x, sub_eq_zero.1 ((o2 _ (sub_mem t1 (Submodule.smul_mem _ (p : ℤ_[p]) (i w).1))).1 (fun j => by simp [hw, (i w).2]) x m)⟩
  by_cases n : (p : ℤ_[p]) ∣ surfaceSymplecticPairing a b E t
  · simpa using (k (add_mem e (i v).1) (by rwa [map_add, LinearMap.add_apply, dvd_add_right n])).sub (k (i v).1 u)
  exact k e n
theorem hf_tr [IsTopologicalGroup P] [K.Normal] (o : HfO p a b) (oK : IsOpen (K : Set P)) (l : K ≤ H) (n : ¬ p ∣ K.relIndex H) : ∃ φ : (P → ℤ_[p]) →ₗ[ℤ_[p]] Fin h ⊕ Fin h → ℤ_[p],
    ∀ E ∈ HfA _ K, φ E = 0 → ∀ x ∈ K, (∀ g ∈ H, (p : ℤ_[p]) ∣ E (g * x * g⁻¹) - E x) → (p : ℤ_[p]) ∣ E x := by
  have : (K.subgroupOf H).FiniteIndex := ⟨fun e => n ((show K.relIndex H = 0 from e) ▸ dvd_zero p)⟩
  let := (K.subgroupOf H).fintypeQuotientOfFiniteIndex
  obtain ⟨r, hr⟩ : ∃ r : H → H ⧸ K.subgroupOf H → K.subgroupOf H, ∀ g (φ : K.subgroupOf H →* Multiplicative ℤ_[p]), φ.transfer g = ∏ q, φ (r g q) := ⟨_, fun g φ => φ.transfer_def default g⟩
  refine ⟨LinearMap.pi fun i => ∑ q, LinearMap.proj (r (Sum.elim a b i) q).1.1, fun E e u x m v => hf_nz n ?_⟩
  let φ := (hf_hom e).comp (subgroupOfEquivOfLe l).toMonoidHom
  have := (o.2 _ (hf_ex (φ := toAdd ∘ φ.transfer) (continuous_toAdd.comp (CurveTowers.W.part19_lemma3 (oK.preimage continuous_subtype_val) ((hf_hc e).comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)))) φ.transfer.map_mul)).1
    (fun i => by rw [hf_ev, Function.comp, hr, toAdd_prod]; exact show ∑ q, E (r (Sum.elim a b i) q).1.1 = 0 by simpa using congrFun u i) x (l m)
  obtain ⟨s, f, s1, -, s3⟩ := CurveTowers.X.gr_tr φ ⟨⟨x, l m⟩, m⟩
  rw [hf_ev _ ⟨x, l m⟩, Function.comp, s3, Finset.eq_univ_of_forall s1, toAdd_prod] at this
  have w := Finset.dvd_sum (s := Finset.univ) fun q _ => v _ (f q)⁻¹.2
  rw [Finset.sum_sub_distrib, show ∑ q, E ((f q)⁻¹.1 * x * ((f q)⁻¹.1)⁻¹) = 0 from this, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, zero_sub, dvd_neg, nsmul_eq_mul] at w
  exact w
end ProPGrothendieck.MotivicMarkedExtensions.T1.G
