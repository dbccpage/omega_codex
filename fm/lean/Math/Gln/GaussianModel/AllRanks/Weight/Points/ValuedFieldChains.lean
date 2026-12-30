import Gln.GaussianModel.AllRanks.Weight.Points.FactorExchange
import Gln.GaussianModel.Foundations.Lines.Closure.Chain
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Ultraproduct.Main

noncomputable section

namespace Grand.ConstantPreservingExtension

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Set Filter Topology

variable {E T : Type} [VField E] {B : ConstantPreservingExtension E}

variable (B) in
structure Ext where
  L : Type
  [field : VField L]
  hom : B.L →ᵥ L
  mem (x : L) : x ∈ served (hom.comp B.hom)

attribute [instance] Ext.field

structure Ext.Hom (K K' : B.Ext) where
  j : K.L →ᵥ K'.L
  comm (a) : j (K.hom a) = K'.hom a

abbrev Ext.Hom.comp {K K' K'' : B.Ext} (τ : K'.Hom K'') (σ : K.Hom K') : K.Hom K'' := ⟨τ.j.comp σ.j, by simp [σ.comm, τ.comm]⟩

theorem exists_lim_emb {U : Ultrafilter T} {K : T → Type} [∀ k, VField (K k)] {M : Type} [VField M] (Λ : Lim U K M) (t : E → ∀ k, K k)
    (lies : ∀ a, Lies univ (t a)) (h : ∀ᶠ k in U, ∃ j : E →ᵥ K k, ∀ a, t a k = j a) : ∃ f : E →ᵥ M, ∀ a, f a = Λ (t a) := by
  have law a : LawTo U.1 (t a) a := .of_rks_eq fun _ => h.mono fun k ⟨j, e⟩ => by simp [e]
  have u a := (law a).tight (lies a)
  have key {a b} (y : Tight U.1 b) (e : ∀ k (j : E →ᵥ K k), (∀ a, t a k = j a) → j a = b k) : Λ (t a) = Λ b :=
    Λ.congr (h.mono fun k ⟨j, q⟩ => (q a).trans (e k j q)) (lies a) y.lies
  have same a := (Λ.lawTo (u a)).rks_eq (law a)
  exact ⟨⟨⟨.mk' ⟨⟨fun a => Λ (t a), (key .one (by simp)).trans Λ.map_one⟩,
    fun a b => (key ((u a).mul (u b)) fun k j e => by simp [e]).trans (Λ.map_mul (u a) (u b))⟩
    fun a b => (key ((u a).add (u b)) fun k j e => by simp [e]).trans (Λ.map_add (u a) (u b)),
    fun g a => (key ((u a).smul g) fun k j e => by simp [e]).trans (Λ.map_smul g _), fun a => Limit.rank_eq (same a)⟩,
    fun a => Limit.v_eq (same a)⟩, fun _ => rfl⟩

theorem exists_ultra (U : Ultrafilter T) (K : T → B.Ext) :
    ∃ (Z : B.Ext) (lim : ∀ {L : B.Ext} {p : T → Prop}, (∀ᶠ k in U, p k) → (∀ k, p k → L.Hom (K k)) → L.Hom Z),
      ∀ {L L' : B.Ext} {p p' : T → Prop} (h : ∀ᶠ k in U, p k) (h' : ∀ᶠ k in U, p' k) (σ : ∀ k, p k → L.Hom (K k)) (σ' : ∀ k, p' k → L'.Hom (K k))
        (a a'), (∀ k m m', (σ k m).j a = (σ' k m').j a') → (lim h σ).j a = (lim h' σ').j a' := by
  classical
  obtain ⟨M, _, Λ, -⟩ := exists_lim U fun k => (K k).L
  let φ := Λ.emb fun k => (K k).hom
  obtain ⟨Z, ψ, r, e⟩ := exists_served (φ.comp B.hom)
  obtain ⟨χ, q⟩ := Limit.Chain.exists_through ψ φ fun a => r ▸ served_comp φ (B.mem a)
  let N : B.Ext := ⟨Z.L, χ, by rw [show χ.comp B.hom = Z.hom from ValuedFieldHom.ext fun a => ψ.toOpHom.injective (by simp [q, e])]; exact Z.mem⟩
  let t {L : B.Ext} {p : T → Prop} (σ : ∀ k, p k → L.Hom (K k)) (a k) := if m : p k then (σ k m).j a else 0
  have lies {L : B.Ext} {p : T → Prop} (σ : ∀ k, p k → L.Hom (K k)) (a) : Lies univ (t σ a) :=
    (Nominal.lies a).of fun g e => funext fun k => by by_cases m : p k <;> simp [t, m, ← map_smul, e]
  have (L : B.Ext) (p : T → Prop) (h : ∀ᶠ k in U, p k) (σ : ∀ k, p k → L.Hom (K k)) : ∃ τ : L.Hom N, ∀ a, ψ (τ.j a) = Λ (t σ a) := by
    obtain ⟨f, o⟩ := exists_lim_emb Λ (t σ) (lies σ) (h.mono fun k m => ⟨(σ k m).j, fun _ => dite_eq_left m⟩)
    have c a : f (L.hom a) = φ a := (o _).trans <|
      Λ.congr (h.mono fun k m => (dite_eq_left m).trans ((σ k m).comm a)) (lies σ _) (Tight.image (l := U.1) (fun k => (K k).hom) a).lies
    obtain ⟨j, k⟩ := Limit.Chain.exists_through ψ f fun a => by
      rw [r, show φ.comp B.hom = f.comp (L.hom.comp B.hom) from ValuedFieldHom.ext fun _ => (c _).symm]; exact served_comp f (L.mem a)
    exact ⟨⟨j, fun a => ψ.toOpHom.injective ((k _).trans ((c a).trans (q a).symm))⟩, fun a => (k a).trans (o a)⟩
  choose lim e using this
  refine ⟨N, lim _ _, fun h h' σ σ' a a' q => ψ.toOpHom.injective ((e ..).trans (.trans ?_ (e ..).symm))⟩
  exact Λ.congr ((h.and h').mono fun k m => by simp [t, m, q k m.1 m.2]) (lies σ a) (lies σ' a')

theorem exists_bound [LinearOrder T] (K : T → B.Ext) : ∃ (Z : B.Ext) (lim : ∀ i, (∀ k, i < k → (K i).Hom (K k)) → (K i).Hom Z),
    ∀ {i i'} (h : i < i') (σ : ∀ k, i < k → (K i).Hom (K k)) (σ' : ∀ k, i' < k → (K i').Hom (K k)) (a),
      (∀ k m, (σ' k m).j ((σ i' h).j a) = (σ k (h.trans m)).j a) → (lim i' σ').j ((σ i' h).j a) = (lim i σ).j a := by
  obtain _ | _ := isEmpty_or_nonempty T
  · exact ⟨⟨B.L, .id _, B.mem⟩, isEmptyElim, fun {i} => isEmptyElim i⟩
  obtain ⟨Z, lim, e⟩ := exists_ultra (.of atTop) K
  refine ⟨Z, fun i σ => lim (Ultrafilter.of_le _ (eventually_ge_atTop i)) fun k (m : i ≤ k) =>
    if q : i = k then q ▸ ⟨.id _, fun _ => rfl⟩ else σ k (m.lt_of_ne q), fun {i i'} h σ σ' a q => e _ _ _ _ _ _ fun k m _ => ?_⟩
  obtain rfl | m := eq_or_lt_of_le m
  · simp [h.ne]
  · simp [m.ne, (h.trans m).ne, q]

theorem exists_chain [LinearOrder T] [WellFoundedLT T] (P : T → ∀ K K' : B.Ext, K.Hom K' → Prop) (h : ∀ t K, ∃ K' σ, P t K K' σ) :
    ∃ (N K : T → B.Ext) (σ : ∀ t, (N t).Hom (K t)) (Z : B.Ext) (e : ∀ t, (K t).Hom Z), (∀ t, P t _ _ (σ t)) ∧
      ∀ {s t}, s < t → range (e s).j ⊆ range ((e t).comp (σ t)).j := by
  choose next h using h
  obtain ⟨K, k⟩ : ∃ K : T → B.Ext, ∀ t, K t = next t (exists_bound fun s : Iio t => K s).choose :=
    ⟨WellFoundedLT.fix fun t K => next t (exists_bound fun s : Iio t => K s s.2).choose, WellFoundedLT.fix_eq _⟩
  have (t : T) : ∃ σ, P t (exists_bound fun s : Iio t => K s).choose (K t) σ := k t ▸ h t _
  choose σ p using this
  choose lim q using fun t : T => (exists_bound fun s : Iio t => K s).choose_spec
  obtain ⟨e, he⟩ : ∃ e : ∀ t s, s < t → (K s).Hom (K t), ∀ t, e t = fun s l => (σ t).comp (lim t ⟨s, l⟩ fun k m => e k s m) :=
    ⟨WellFoundedLT.fix fun t e s l => (σ t).comp (lim t ⟨s, l⟩ fun k m => e k k.2 s m), WellFoundedLT.fix_eq _⟩
  have coh {r s} (l : r < s) (a t) (m : s < t) : (e t s m).j ((e s r l).j a) = (e t r (l.trans m)).j a := by
    induction t using WellFoundedLT.induction with | _ t ih
    rw [he t]
    exact congrArg (σ t).j (q t (i := ⟨r, l.trans m⟩) (i' := ⟨s, m⟩) l (fun k m => e k r m) (fun k m => e k s m) a fun k m => ih k k.2 m)
  obtain ⟨Z, top, q⟩ := exists_bound K
  refine ⟨_, K, σ, Z, fun s => top s fun k m => e k s m, p, fun {s t} l => range_subset_iff.2 fun a => ?_⟩
  rw [← q l (fun k m => e k s m) (fun k m => e k t m) a (coh l a), he t]
  exact ⟨_, rfl⟩

theorem exists_forall (P : T → B.Ext → Prop) (up : ∀ {t K K'}, Ext.Hom K K' → P t K → P t K') : ∃ K : B.Ext, ∀ t K', K.Hom K' → P t K' → P t K := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT T
  obtain ⟨N, K, σ, Z, e, p, -⟩ := exists_chain (fun t (N K : B.Ext) _ => ∀ K', N.Hom K' → P t K' → P t K) fun t N => by
    by_cases h : ∃ (K : _) (_ : N.Hom K), P t K
    · obtain ⟨K, σ, q⟩ := h; exact ⟨K, σ, fun _ _ _ => q⟩
    · exact ⟨N, ⟨.id _, fun _ => rfl⟩, fun K σ q => (h ⟨K, σ, q⟩).elim⟩
  exact ⟨Z, fun t K' τ q => up (e t) (p t K' (τ.comp ((e t).comp (σ t))) q)⟩

theorem exists_closed {J : Type} [Countable J] (Φ : T → ∀ {L : Type} [VField L], (E →ᵥ L) → (J → L) → Prop)
    (up : ∀ {t} {L M : Type} [VField L] [VField M] {φ : E →ᵥ L} {z} (ψ : L →ᵥ M), Φ t φ z → Φ t (ψ.comp φ) (ψ ∘ z)) :
    ∃ K : ConstantPreservingExtension E, ∀ t z (M : ConstantPreservingExtension E) (ψ : K.L →ᵥ M.L), ψ.comp K.hom = M.hom → Φ t M.hom (ψ ∘ z) → Φ t K.hom z := by
  obtain ⟨W, _, _, _, long⟩ := NewPoints.exists_long
  obtain ⟨N, K, σ, Z, e, solve, le⟩ := exists_chain (B := ⟨E, .id E, map_mem_served _⟩) (T := W) (fun _ N K σ =>
      ∀ t z (M : ConstantPreservingExtension E) (ψ : K.L →ᵥ M.L), ψ.comp K.hom = M.hom → Φ t M.hom (ψ ∘ σ.j ∘ z) → Φ t K.hom (σ.j ∘ z)) fun _ N => by
    obtain ⟨K, h⟩ := exists_forall (B := ⟨N.L, N.hom, N.mem⟩) (fun (t : T × (J → N.L)) K => Φ t.1 (K.hom.comp N.hom) (K.hom ∘ t.2))
      fun {t K K'} τ h => by rw [← show τ.j.comp K.hom = K'.hom from ValuedFieldHom.ext τ.comm]; exact up τ.j h
    refine ⟨⟨K.L, K.hom.comp N.hom, K.mem⟩, ⟨K.hom, fun _ => rfl⟩, ?_⟩
    rintro t z ⟨M, φ, m⟩ (ψ : K.L →ᵥ M) (rfl : ψ.comp (K.hom.comp N.hom) = φ)
    exact h (t, z) ⟨M, ψ.comp K.hom, m⟩ ⟨ψ, fun _ => rfl⟩
  let f t := ((e t).comp (σ t)).j
  have mono {s t} (l : s < t) : range (f s) ⊆ range (f t) := range_subset_iff.2 fun a => le l ⟨_, rfl⟩
  let S : Subring Z.L := ⨆ t, (f t).toRingHom.range
  have mem {x} : x ∈ S ↔ ∃ t a, f t a = x :=
    Subring.mem_iSup_of_directed (Monotone.directed_le (f := fun t => (f t).toRingHom.range) (monotone_iff_forall_lt.2 fun _ _ => mono))
  have seq {J : Type} [Countable J] (x : J → Z.L) (h : ∀ n, x n ∈ S) : ∃ t, ∀ n, x n ∈ range (f t) := by
    choose s h using fun n => mem.1 (h n)
    obtain ⟨g, r⟩ := countable_iff_exists_subset_range.1 (countable_range s)
    exact (long g).imp fun t l n => let ⟨k, q⟩ := r ⟨n, rfl⟩; mono (q ▸ l k) (h n)
  have stage t a : (e t).j a ∈ S := mem.2 ((long fun _ => t).imp fun _ l => le (l 0) ⟨a, rfl⟩)
  obtain ⟨L, j, r, c⟩ := exists_vExt (φ := Z.hom) S
    (IsSeqClosed.isClosed fun x _ h l => mem.2 ((seq x h).imp fun t h => (f t).toOpHom.isometry.isClosedEmbedding.isClosed_range.isSeqClosed h l))
    (fun g _ h => let ⟨t, a, q⟩ := mem.1 h; mem.2 ⟨t, g • a, by simp [q]⟩)
    (fun _ h => let ⟨t, a, q⟩ := mem.1 h; mem.2 ⟨t, _, q ▸ Completing.map_inverse (f t).toOpHom a⟩)
    (fun a => (e (Classical.arbitrary _)).comm a ▸ stage _ _) fun x _ => Z.mem x
  refine ⟨L, fun p z M ψ o h => ?_⟩
  choose t y q using seq (j ∘ z) fun n => r.le ⟨_, rfl⟩
  obtain ⟨i, k⟩ := Limit.Chain.exists_through j (e t).j fun a => r ▸ stage t a
  obtain rfl : z = i ∘ (σ t).j ∘ y := funext fun n => j.toOpHom.injective ((q n).symm.trans (k _).symm)
  rw [← show i.comp (K t).hom = L.hom from ValuedFieldHom.ext fun a => j.toOpHom.injective ((k _).trans (((e t).comm a).trans (c a).symm))] at o ⊢
  exact up i (solve t p y M (ψ.comp i) o h)

end Grand.ConstantPreservingExtension
