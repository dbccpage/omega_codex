import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.WideLevels.Tori
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.WideLevels.Weights
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.FreeLevels
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.GoodPrimes
noncomputable section
namespace ArtinSoluble.L.Crys.WideLevels
open Filter Topology
set_option linter.unusedSectionVars false
open ArtinSoluble.Aux
variable {p : ℕ} [hp : Fact p.Prime] {K : LimitField p} {D : Setting p} {S T Z Q : Set (Place p)} {w : Place p} {G : Type} [CommGroup G] [TopologicalSpace G]

def Has (P : K.toSubgroup → Prop) (w : Place p) : Prop := ∃ g : K.toSubgroup, g.1 ∈ w.D ∧ P g
def Cls (P : K.toSubgroup → Prop) : Prop := ∀ a g, P g → P (a * g * a⁻¹)
theorem Has.mono {P P' : K.toSubgroup → Prop} (h : Has P w) (k : ∀ g, P g → P' g) : Has P' w := h.imp fun g => .imp_right (k g)
theorem Has.conj {P : K.toSubgroup → Prop} (h : Has P w) (c : Cls P) {v} : v ∈ w.prime K → Has P v := by
  rintro ⟨a, m, rfl⟩; obtain ⟨g, d, k⟩ := h
  exact ⟨_, by simpa [Place.mem_D, mul_smul] using d, c ⟨a, m⟩ g k⟩
theorem cls_hom (f : K.toSubgroup →ₜ* G) (P : G → Prop) : Cls fun g => P (f g) := fun a g h => by simpa only [map_conj]
theorem ev_all {X : Type} {l : Filter X} {P : X → K.toSubgroup → Prop} (hT : IsPrimeSet K T) (c : ∀ x, Cls (P x)) (h : ∀ w ∈ T, Has (fun g => ∀ᶠ x in l, P x g) w) :
    ∀ᶠ x in l, ∀ w ∈ T, Has (P x) w := by
  obtain ⟨n, v, r⟩ := hT.exists_reps
  choose g m k using fun i => h _ (r.mem i)
  exact (eventually_all.2 k).mono fun x k w e => (r.surj w e).elim fun i => Has.conj ⟨g i, m i, k i⟩ (c x)
theorem tame_set (h : D.IsGoodModulus T) : IsPrimeSet D.K (T \ pPlaces p) := h.toIsPrimeSet.diff (isLevel_pPlaces _).stable
def Unr (T : Set (Place p)) (f : K.toSubgroup →ₜ* G) : Prop := ∀ w ∉ T, ∀ x : K.toSubgroup, x.1 ∈ w.I → f x = 1
def Triv (Z : Set (Place p)) (f : K.toSubgroup →ₜ* G) : Prop := ∀ w ∈ Z, ∀ x : K.toSubgroup, x.1 ∈ w.D → f x = 1
theorem Unr.mono {f : K.toSubgroup →ₜ* G} (h : Unr S f) (l : S ⊆ T) : Unr T f := fun w n => h w fun m => n (l m)
theorem Unr.ram [T2Space G] {f : K.toSubgroup →ₜ* G} (h : Unr T f) (s : IsStable K T) {x : K.toSubgroup} (m : x.1 ∈ ramKer K T) : f x = 1 := by
  obtain ⟨y, k, e⟩ := (ramKer_le_iff (L := f.toMonoidHom.ker.map (Subgroup.subtype _)) s
    ((isClosed_eq f.continuous continuous_const).isCompact.image continuous_subtype_val).isClosed).2 (fun w n x m => ⟨⟨x, m.2⟩, h w n _ m.1, rfl⟩) m
  exact Subtype.ext e ▸ k

theorem add_good (h : D.IsGoodModulus T) (s : IsPrimeSet D.K Q) (d : ∀ w ∈ Q, w.IsDeep D.K) (g : ∀ w ∈ Q, Has (D.toΓ · ≠ 1) w) : D.IsGoodModulus (T ∪ Q) :=
  ⟨⟨h.toIsLevel.union s, fun _ m => .inl (h.R_subset m)⟩, fun w m n => m.elim (h.good w · n) fun m => (g w m).elim fun x k => ⟨n, x, k.1, x.2, k.2⟩,
    fun w m n => m.elim (h.deep w · n) (d w)⟩
theorem exists_good (D : Setting p) : ∃ x : D.GK, eps p x = 1 ∧ D.toΓ x ≠ 1 := by
  obtain ⟨x, -, -, e, m, n⟩ := D.exists_goodElt (one_mem _) ⊤
  exact ⟨_, by simpa, n⟩

theorem widen (h : D.IsGoodModulus T) (hZ : IsPrimeSet D.K Z) {P : D.GK → Prop} (c : Cls P) (r : ∀ a k : D.GK, k.1 ∈ ramKer D.K T → P a → P (a * k))
    (τ : D.GK) (e : eps p τ = 1) (t : D.toΓ τ = 1) (ev : ∀ a, ∀ᶠ n : ℕ in atTop, P (a * τ ^ n)) :
    ∃ Q, D.IsGoodModulus (T ∪ Q) ∧ Onto D.K ℤ_[p] (T ∪ Z) Q ∧ Disjoint Q Z ∧ ∀ w ∈ Q, Has P w := by
  obtain ⟨Q, aux, deep, o⟩ := exists_onto (𝒜 := Subtype.val '' {a | D.toΓ a ≠ 1 ∧ P a}) D.B.odd D.K_complex (h.toIsLevel.union hZ) (.of_mul fun g m => by
    obtain ⟨m, eg : eps p g = 1⟩ := m
    obtain ⟨g, rfl⟩ : ∃ x : D.GK, x.1 = g := ⟨⟨g, m⟩, rfl⟩
    obtain ⟨x, ex, n⟩ := exists_good D
    have i := fun y => (ev_inf (x := y) (.inr (not_isOfFinOrder_of_isMulTorsionFree n))).mono fun _ k (e : _ = 1) => k ((congrArg IsOfFinOrder e).mpr .one)
    obtain ⟨k, a, b⟩ := ((i 1).and (i (D.toΓ g))).exists
    obtain ⟨n, u, v⟩ := ((ev (x ^ k)).and (ev (g * x ^ k))).exists
    exact ⟨(x ^ k * τ ^ n).1, ⟨Subtype.prop _, show eps p _ = 1 by simp [e, ex]⟩, ⟨_, ⟨by simpa [t] using a, u⟩, rfl⟩, _, ⟨by simpa [t] using b, v⟩, mul_assoc _ _ _⟩)
  have : ∀ w ∈ Q, Has (fun a => D.toΓ a ≠ 1 ∧ P a) w := fun w m => by
    obtain ⟨q, -, m, ov, le, ⟨_, ⟨a, k, rfl⟩, -, e⟩, -⟩ := aux.frob w m
    have d : q.φ ∈ q.w.D := ov.isFrob.mem_D
    replace e : (a⁻¹ * ⟨_, le d⟩).1 ∈ ramKer D.K T := ramKer_mono le_rfl Set.subset_union_left e
    refine Has.conj ⟨a * (a⁻¹ * ⟨_, le d⟩), by rwa [mul_inv_cancel_left], ?_, r _ _ e k.2⟩ (fun a g => .imp (cls_hom D.toΓ (· ≠ 1) a g) (c a g)) m
    rw [map_mul, (Unr.mono (f := D.toΓ) (fun _ n _ => toTor_inertia n) h.toIsLevel.2).ram h.stable e, mul_one]; exact k.1
  exact ⟨Q, add_good h aux.primeSet deep fun w m => (this w m).mono fun _ => And.left, o, aux.disjoint.symm.mono_right le_sup_right, fun w m => (this w m).mono fun _ => And.right⟩

theorem glue (o : Onto K ℤ_[p] T Q) {ι : Type} {v : ι → Place p} (r : IsReps K S v) (s : IsStable K S) (le : S ⊆ T) (f : ∀ i, ↥((v i).D ⊓ K) →ₜ* Multiplicative ℤ_[p]) :
    ∃ F, Unr (S ∪ Q) F ∧ Triv (T \ S) F ∧ ∀ i (x : K.toSubgroup) (m : x.1 ∈ (v i).D), F x = f i ⟨x, m, x.2⟩ := by
  have n : ∀ w ∉ S, ∀ i, w ∉ (v i).prime K := fun w n i ⟨a, m, e⟩ => n (e ▸ s a m _ (r.mem i))
  obtain ⟨F, a, b, c⟩ := o.exists_char v (fun i => le (r.mem i)) r.inj f
  exact ⟨F, fun w m => c w (m ∘ .inr) (n w (m ∘ .inl)), fun w m => b w m.1 (n w m.2), a⟩

theorem ramified (h : D.IsGoodModulus T) (o : Onto D.K ℤ_[p] (T ∪ Z) Q) (d : Disjoint T Z) : ∃ F : D.GK →ₜ* Multiplicative ℤ_[p],
    Unr (T ∪ Q) F ∧ Triv (pPlaces p ∪ Z) F ∧ ∀ w ∈ T \ pPlaces p, ∃ x : D.GK, x.1 ∈ w.I ∧ ¬ IsOfFinOrder (F x) := by
  obtain ⟨n, v, r⟩ := (tame_set h).exists_reps
  have : ∀ w : Place p, w.IsDeep D.K → ∃ (f : ↥(w.D ⊓ D.K) →ₜ* Multiplicative ℤ_[p]) (x : _), x.1 ∈ w.I ∧ f x = .ofAdd 1 := fun w d => by
    obtain ⟨q, rfl, o⟩ := d.1.exists_marked D.K
    obtain ⟨f, e⟩ := AuxiliaryPrimeExistence₃.exists_tau_char (K := D.K) (q := q) ⟨o, d⟩
    exact ⟨f, _, o.isTau.1.1, e ⟨q.w.I_le_D o.isTau.1.1, o.isTau.1.2⟩⟩
  choose f x m e using fun i => this _ (h.deep _ (r.mem i).1 (r.mem i).2)
  obtain ⟨F, u, t, k⟩ := glue o r (tame_set h).stable (fun _ m => .inl m.1) f
  refine ⟨F, u.mono fun _ => .imp_left And.left, fun w m => t w ⟨m.imp_left (h.toIsLevel.2 ·), fun k => m.elim k.2 (Set.disjoint_left.1 d k.1)⟩, fun w s => ?_⟩
  obtain ⟨i, a, ha, rfl⟩ := r.surj w s
  refine ⟨⟨a, ha⟩ * ⟨_, (x i).2.2⟩ * ⟨a, ha⟩⁻¹, Place.mem_I_smul.2 (by simpa [mul_assoc] using m i), not_isOfFinOrder_of_isMulTorsionFree ?_⟩
  rw [map_conj, (k i ⟨_, (x i).2.2⟩ (x i).2.1).trans (e i)]; simp

theorem first (hZ : IsPrimeSet D.K Z) (d : Disjoint D.pR Z) : ∃ (T : _) (F : D.GK →ₜ* Multiplicative ℤ_[p]) (τ : D.GK), D.IsGoodModulus T ∧ Onto D.K ℤ_[p] (pPlaces p ∪ Z) T ∧
    Unr T F ∧ Triv (pPlaces p ∪ Z) F ∧ (∃ w ∈ T \ D.pR, τ.1 ∈ w.I) ∧ ¬ IsOfFinOrder (F τ) ∧ ∀ w ∈ T \ pPlaces p, Has (fun g => ¬ IsOfFinOrder (F g)) w := by
  obtain ⟨S, h, d, l, m, n⟩ : ∃ S, D.IsGoodModulus S ∧ Disjoint S Z ∧ ∃ l ∈ S, l ∉ D.pR := by
    obtain ⟨x, ex, n⟩ := exists_good D
    have lv := D.isGoodModulus_basePlaces.toIsLevel.union hZ
    obtain ⟨q, o, le, -, av, r, e, -⟩ := chebotarev lv.1 x.2 Set.countable_empty
    have a := av 1; rw [one_smul] at a
    have k := (Unr.mono (f := D.toΓ) (fun _ n _ => toTor_inertia n) lv.2).ram lv.stable (x := x⁻¹ * ⟨_, le o.isFrob.mem_D⟩) r
    rw [map_mul, map_inv, inv_mul_eq_one] at k
    exact ⟨_, add_good D.isGoodModulus_basePlaces (Place.isPrimeSet_prime _ q.w) (fun _ ⟨_, m, k⟩ => k ▸ ((o.isFrob.isDeep_iff fun m => a (lv.2 m)).2 (e.trans ex)).smul m)
      fun _ => Has.conj ⟨⟨_, le o.isFrob.mem_D⟩, o.isFrob.mem_D, k ▸ n⟩ (cls_hom D.toΓ (· ≠ 1)), d.union_left (Set.disjoint_left.2 fun _ ⟨g, _, e⟩ m => av g (e ▸ .inr m)),
      q.w, .inr ⟨1, one_mem _, one_smul _ _⟩, a ∘ .inl⟩
  obtain ⟨Q, h₁, o, d₁, -⟩ := widen h hZ (P := fun _ => True) (fun _ _ => id) (by simp) 1 (by simp) (by simp) (by simp)
  obtain ⟨F, u, t, k⟩ := ramified h o d
  obtain ⟨τ, i, inf⟩ := k l ⟨m, n ∘ .inl⟩
  obtain ⟨Q', h₂, o', -, has⟩ := widen h₁ hZ (cls_hom F (¬ IsOfFinOrder ·)) (fun a k m => by simp [u.ram h₁.stable m]) τ (Place.eps_eq_one_of_mem_I (n ∘ .inl) i)
    (toTor_inertia (n ∘ .inl) i) fun a => by simpa only [map_mul, map_pow] using ev_inf (.inr inf)
  obtain ⟨F', u', t', k'⟩ := ramified h₁ o' (d.union_left d₁)
  have ap : ∀ (n : ℕ) g, (F' * F ^ n) g = F' g * F g ^ n := by simp
  obtain ⟨j, a, b⟩ := ((ev_inf (x := F' τ) (.inr inf)).and (ev_all (tame_set h₂) (fun n : ℕ => cls_hom (F' * F ^ n) (¬ IsOfFinOrder ·)) fun w m => by
    simp only [ap]
    exact m.1.elim (fun s => (k' w ⟨s, m.2⟩).imp fun _ k => ⟨w.I_le_D k.1, ev_inf (.inl k.2)⟩) fun s => (has w s).mono fun _ k => ev_inf (.inr k))).exists
  exact ⟨_, F' * F ^ j, τ, h₂, (o'.anti ((isLevel_pPlaces _).union hZ).stable fun _ => .imp_left (h₁.toIsLevel.2 ·)).mono Set.subset_union_right,
    fun w m x i => by simp [u' w m x i, u w (m ∘ .inl) x i], fun w m x i => by simp [t' w m x i, t w m x i], ⟨l, ⟨.inl (.inl m), n⟩, i⟩, by rwa [ap], b⟩

variable (K T) in
structure Tor (X : Set K.toSubgroup) where
  G : Type
  [group : CommGroup G] [topology : TopologicalSpace G] [zpFinite : IsFiniteZpModule p G] [torsionFree : IsMulTorsionFree G]
  tor : K.toSubgroup →ₜ* G
  onto : Function.Surjective tor
  ker : ∀ x, tor x = 1 ↔ ∀ f : K.toSubgroup →ₜ* Multiplicative ℤ_[p], Unr T f → (∀ y ∈ X, f y = 1) → f x = 1
attribute [instance] Tor.group Tor.topology Tor.zpFinite Tor.torsionFree

theorem nonempty_tor (h : IsLevel K T) (X) : Nonempty (Tor K T X) := by
  have := System.zpFinite h
  obtain ⟨H, _, _, _, _, π, s, k⟩ := exists_torus (p := p) {f | ∀ y ∈ X, f (toCl K.toSubgroup T y) = 1}
  refine ⟨⟨H, π.comp (toCl _ T), s.comp (toCl_surjective _ _), fun x => (k _).trans ⟨fun a f u t => ?_, fun a f => a (f.comp (toCl _ T)) fun w n x m => (congrArg f (toCl_inertia n m)).trans (map_one f)⟩⟩⟩
  obtain ⟨F, e⟩ := exists_cl f u
  replace e : ∀ x, F (toCl _ T x) = f x := fun x => by simpa [cl] using e x x.2
  exact e x ▸ a F fun y m => (e y).trans (t y m)

variable {X : Set K.toSubgroup} (Y : Tor K T X)
theorem Tor.lift [IsFiniteZpModule p G] [IsMulTorsionFree G] (f : K.toSubgroup →ₜ* G) (u : Unr T f) (t : ∀ y ∈ X, f y = 1) : ∃ φ : Y.G →ₜ* G, ∀ g, φ (Y.tor g) = f g :=
  BaseAux.descend _ Y.onto f fun x e => sep (p := p) fun l => (Y.ker x).1 e (l.comp f) (fun w n x m => by simp [u w n x m]) fun y m => by simp [t y m]

theorem Tor.wide (B : Base p) (h : IsLevel K T) (o : Onto K ℤ_[p] (pPlaces p ∪ Z) T) (z : ∀ x ∈ X, ∃ w ∈ Z \ pPlaces p, x.1 ∈ w.D)
    (f : ∀ u : B.PrimesAboveP K, u.K.fixingSubgroup →ₜ* Multiplicative ℤ_[p]) : ∃ F : Y.G →ₜ* Multiplicative ℤ_[p], ∀ (u : B.PrimesAboveP K) g, F (Y.tor (B.loc K u.emb g)) = f u g := by
  have : ∀ u : B.PrimesAboveP K, ∃ l : ↥((B.place u.emb).D ⊓ K) →ₜ* Multiplicative ℤ_[p], ∀ s, l ⟨_, B.mem_D.2 ⟨s.1, rfl⟩, (B.loc K _ s).2⟩ = f u s := fun u =>
    have : CompactSpace u.K.fixingSubgroup := isCompact_iff_compactSpace.1 u.K.fixingSubgroup_isClosed.isCompact
    BaseAux.descend ⟨((B.dec u.emb).toMonoidHom.comp u.K.fixingSubgroup.subtype).codRestrict ((B.place u.emb).D ⊓ K) fun s => ⟨B.mem_D.2 ⟨s.1, rfl⟩, (B.loc K _ s).2⟩,
      ((B.dec _).continuous.comp continuous_subtype_val).subtype_mk _⟩ (fun g => ((loc_range (B := B) (K := K) (g := u.emb) ⟨g.1, g.2.2⟩).1 g.2.1).imp fun _ e => by have := congrArg Subtype.val e; exact Subtype.ext this) (f u)
      fun x e => by rw [show x = 1 from Subtype.ext (B.dec_injective u.emb ((congrArg Subtype.val e).trans (map_one _).symm)), map_one]
  choose l e using this
  obtain ⟨F, u, t, k⟩ := glue o (B.isReps K) (isLevel_pPlaces _).stable Set.subset_union_left l
  exact (Y.lift F (u.mono (Set.union_subset h.2 subset_rfl)) fun x m => (z x m).elim fun w k => t w ⟨.inr k.1.1, k.1.2⟩ x k.2).imp fun φ q u g =>
    (q _).trans ((k u (B.loc K u.emb g) (B.mem_D.2 ⟨g.1, rfl⟩)).trans (e u g))
end ArtinSoluble.L.Crys.WideLevels
