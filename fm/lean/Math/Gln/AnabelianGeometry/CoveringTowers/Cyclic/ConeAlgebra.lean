import Gln.AnabelianGeometry.CoveringTowers.Algebra.Koszul
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Acyclic
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Coresolution

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic.Coresolution

variable {S A M : Type} [CommRing S] [CommRing A] [AddCommGroup M] [Module S M] (q : S →+* A) {n m : ℕ}

def red : (Fin n → S) →ₛₗ[q] Fin n → A where
  toFun u := q ∘ u
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def redMap (d : (Fin n → S) →ₗ[S] Fin m → S) : (Fin n → A) →ₗ[A] Fin m → A :=
  Fintype.linearCombination A fun i => red q (d fun k => if i = k then 1 else 0)

theorem red_linearCombination (w : Fin n → Fin m → S) (u : Fin n → S) :
    red q (Fintype.linearCombination S w u) =
      Fintype.linearCombination A (fun i => red q (w i)) (red q u) := by
  simp only [Fintype.linearCombination_apply, map_sum, map_smulₛₗ]
  rfl

@[simp]
theorem redMap_red (d : (Fin n → S) →ₗ[S] Fin m → S) (u : Fin n → S) :
    redMap q d (red q u) = red q (d u) := by
  rw [redMap, ← red_linearCombination, d.pi_apply_eq_sum_univ u]
  rfl

@[simp]
theorem red_dotProduct (u w : Fin n → S) : red q u ⬝ᵥ red q w = q (u ⬝ᵥ w) :=
  (q.map_dotProduct u w).symm

variable {q}

theorem red_surjective (hq : Function.Surjective q) : Function.Surjective (red q (n := n)) :=
  hq.comp_left

theorem mem_iff_red {u : Fin n → S} : u ∈ RingHom.ker q • (⊤ : Submodule S _) ↔ red q u = 0 := by
  rw [Acyclic.mem_iff_repr (Pi.basisFun S _), funext_iff]
  simp [red]

theorem mem_range_sup_iff_red (hq : Function.Surjective q) {d : (Fin n → S) →ₗ[S] Fin m → S}
    {u : Fin m → S} : u ∈ LinearMap.range d ⊔ RingHom.ker q • ⊤ ↔ ∃ y, redMap q d y = red q u := by
  rw [(red_surjective hq).exists, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩
    exact ⟨y, by simp [mem_iff_red.1 hz]⟩
  · rintro ⟨y, hy⟩
    exact ⟨d y, ⟨y, rfl⟩, u - d y, mem_iff_red.2 (by simp [← hy]), by simp⟩

theorem comap_span_red (hq : Function.Surjective q) (a : Fin n → S) :
    (Ideal.span (Set.range (red q a))).comap q = Ideal.span (Set.range a) ⊔ RingHom.ker q := by
  rw [← Ideal.comap_map_of_surjective' q hq, Ideal.map_span, ← Set.range_comp]
  rfl

variable (F : Coresolution S M)

theorem torsion_of_retraction (hq : Function.Surjective q) {s : S}
    (hs : ∃ h : (Fin F.n₀ → S) →ₗ[S] M, ∀ m, h (F.ι m) = s • m) :
    (∀ u, redMap q F.d₀ u = 0 → ∃ m, red q (F.ι m) = q s • u) ∧
      (∀ y, redMap q F.d₁ y = 0 → ∃ u, redMap q F.d₀ u = q s • y) ∧
      (∀ z, redMap q F.d₂ z = 0 → ∃ y, redMap q F.d₁ y = q s • z) ∧
      Acyclic.IsSplit (q s) (redMap q F.d₂) := by
  obtain ⟨h, e⟩ := hs
  obtain ⟨h₀, e₀⟩ := F.dual₀.exists_comp (s • .id - F.ι ∘ₗ h) (by simp [e])
  obtain ⟨h₁, e₁⟩ := F.dual₁.exists_comp (s • .id - F.d₀ ∘ₗ h₀) (by simp [e₀, F.dual₀.comp])
  obtain ⟨h₂, e₂⟩ := F.dual₂.exists_comp (s • .id - F.d₁ ∘ₗ h₁) (by simp [e₁, F.dual₁.comp])
  refine ⟨?_, ?_, ?_, redMap q h₂, ?_⟩ <;> refine (red_surjective hq).forall.2 fun u => ?_
  · exact fun hu => ⟨h u, Eq.symm (by simpa [e₀, sub_eq_zero] using congrArg (redMap q h₀) hu)⟩
  · exact fun hu => ⟨red q (h₀ u), Eq.symm (by simpa [e₁, sub_eq_zero] using congrArg (redMap q h₁) hu)⟩
  · exact fun hu => ⟨red q (h₁ u), Eq.symm (by simpa [e₂, sub_eq_zero] using congrArg (redMap q h₂) hu)⟩
  · simp [e₂, F.dual₂.comp]

theorem exists_embedding (hq : Function.Surjective q) {M₀ : Type} [AddCommGroup M₀] [Module A M₀]
    (g : M →ₛₗ[q] M₀) {f : Fin 4 → S} (hf : IsRegularFamily A fun i => q (f i))
    (hs : ∃ h : (Fin F.n₀ → S) →ₗ[S] M, ∀ m, h (F.ι m) = f 0 • m)
    (onto : ∀ i m₀, ∃ m, g m = q (f i) • m₀)
    (hker : ∀ m, g m = 0 → f 0 • m ∈ RingHom.ker q • (⊤ : Submodule S M))
    (hM₀ : ∀ m₀ : M₀, q (f 0) • m₀ = 0 → m₀ = 0) :
    ∃ e : M₀ →ₗ[A] Fin F.n₀ → A, Function.Injective e ∧ (∀ m, e (g m) = red q (F.ι m)) ∧
      ∀ m₀, redMap q F.d₀ (e m₀) = 0 := by
  have reg {n} {u w : Fin n → A} (h : q (f 0) • u = q (f 0) • w) : u = w := (hf.pi _).isSMulRegular 0 h
  have key {m m'} (h : g m = g m') : red q (F.ι m) = red q (F.ι m') := reg <| by
    simpa [smul_sub, sub_eq_zero] using mem_iff_red.1 (map_mem_smul_top F.ι (hker (m - m') (by simp [h])))
  choose l hl using onto
  choose e he using fun m₀ => Koszul.cochain_one ((hf.pi (Fin F.n₀)).hasDepthGE (by simp))
    (a := fun i => red q (F.ι (l i m₀))) fun i k => by
      simpa using key (m := f i • l k m₀) (m' := f k • l i m₀) (by simp [hl, smul_comm (q (f i))])
  have spec {m₀} (m) (h : g m = q (f 0) • m₀) : q (f 0) • e m₀ = red q (F.ι m) := by
    rw [← he, key ((hl 0 m₀).trans h.symm)]
  refine ⟨⟨⟨e, fun x y => reg ?_⟩, hq.forall.2 fun s x => reg ?_⟩,
    (injective_iff_map_eq_zero _).2 fun x (hx : e x = 0) => hM₀ _ (hM₀ _ ?_), fun m => reg ?_,
    fun x => reg ?_⟩
  · exact (spec (l 0 x + l 0 y) (by simp [hl])).trans (by simp [he])
  · exact (spec (s • l 0 x) (by simp [hl, smul_comm (q s)])).trans (by simp [he, smul_comm (q s)])
  · obtain ⟨h, hh⟩ := hs
    have le : RingHom.ker q • (⊤ : Submodule S M) ≤ LinearMap.ker g :=
      Submodule.smul_le.2 fun s hs m _ => by simp [RingHom.mem_ker.1 hs]
    simpa [hh, hl] using le (map_mem_smul_top h (mem_iff_red.2 ((he x 0).trans (by simp [hx]))))
  · exact (spec (f 0 • m) (by simp)).trans (by simp)
  · simpa [F.dual₀.comp] using congrArg (redMap q F.d₀) (he x 0).symm

theorem exists_chainMap {d k : ℕ} {b : Fin d → A} (hb : HasDepthGE A (Ideal.span (Set.range b)) 3)
    (π : LinearMap.ker (Fintype.linearCombination A b) →ₗ[A] Fin n → A)
    (d₀ : (Fin n → A) →ₗ[A] Fin m → A) (d₁ : (Fin m → A) →ₗ[A] Fin k → A) (h₀ : ∀ c, d₀ (π c) = 0)
    (h₁ : ∀ u, d₁ (d₀ u) = 0) :
    ∃ (v : Fin d → Fin n → A) (x : Fin m → A), (∀ c, π c = Fintype.linearCombination A v c) ∧
      (∀ c, d₀ (Fintype.linearCombination A v c) = (c ⬝ᵥ b) • x) ∧ d₁ x = 0 := by
  let κ (i j : Fin d) : LinearMap.ker (Fintype.linearCombination A b) :=
    ⟨b i • Pi.single j 1 - b j • Pi.single i 1, by simp [mul_comm]⟩
  obtain ⟨v, hv⟩ := Koszul.cochain_two (hb.of_flat (Fin n → A)) (a := fun i j => π (κ i j))
    fun i j l => by
      have : b i • κ j l - b j • κ i l + b l • κ i j = 0 := Subtype.ext (by simp [κ]; module)
      simpa using congrArg π this
  obtain ⟨x, hx⟩ := Koszul.cochain_one ((hb.of_flat (Fin m → A)).of_le (by norm_num))
    (a := fun i => d₀ (v i)) fun i j => by simpa [hv, sub_eq_zero] using h₀ (κ i j)
  have zero {n} {u : Fin n → A} (h : ∀ i, b i • u = 0) : u = 0 :=
    Koszul.cochain_zero ((hb.of_flat (Fin n → A)).of_le (by norm_num)) h
  refine ⟨v, x, fun c => sub_eq_zero.1 (zero fun i => ?_), fun c => ?_,
    zero fun i => by simpa [hx] using h₁ (v i)⟩
  · have hc : ∑ j, c.1 j * b j = 0 := c.2
    have sum {n} (w : Fin d → Fin n → A) :
        ∑ j, c.1 j • (b i • w j - b j • w i) = b i • ∑ j, c.1 j • w j := by
      simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, hc, zero_smul, sub_zero,
        Finset.smul_sum, mul_comm (b i)]
    have : ∑ j, c.1 j • κ i j = b i • c := Subtype.ext <| by
      rw [Submodule.coe_sum]
      exact (sum fun j => Pi.single j 1).trans (by ext; simp [Pi.single_apply])
    rw [smul_sub, ← map_smul, ← this]
    simp only [map_sum, map_smul, hv, sum, Fintype.linearCombination_apply, sub_self]
  · simp [Fintype.linearCombination_apply, hx, dotProduct, Finset.sum_smul, mul_smul]

theorem nonempty_cone (hq : Function.Surjective q) {p : S} {I : Ideal S} {f : Fin 4 → S}
    (hf : IsRegularFamily A fun o : Option _ => o.elim (q p) fun i => q (f i)) (hI : ∀ i, f i ∈ I)
    (hs : ∀ i, ∃ h : (Fin F.n₀ → S) →ₗ[S] M, ∀ m, h (F.ι m) = f i • m) {d : ℕ} {a b : Fin d → A}
    (ha : (Ideal.span (Set.range a)).comap q = I) (hb : (Ideal.span (Set.range b)).comap q = I)
    (hab : a ⬝ᵥ b = 0) (π : LinearMap.ker (Fintype.linearCombination A b) →ₗ[A] Fin F.n₀ → A)
    (hker : ∀ c, π c = 0 ↔ ∃ s : A, c.1 = s • a) (hd : ∀ c, redMap q F.d₀ (π c) = 0)
    (onto : ∀ m, ∃ c, π c = red q (F.ι m)) : Nonempty (F.Cone p I (RingHom.ker q) d) := by
  have hf' : IsRegularFamily A fun i => q (f i) := by
    simpa only [Function.comp_def, Option.elim_some] using hf.comp (Option.some_injective (Fin 4))
  have c₁ : ∀ u, redMap q F.d₁ (redMap q F.d₀ u) = 0 :=
    (red_surjective hq).forall.2 (by simp [F.dual₁.comp])
  have c₂ : ∀ u, redMap q F.d₂ (redMap q F.d₁ u) = 0 :=
    (red_surjective hq).forall.2 (by simp [F.dual₂.comp])
  obtain ⟨w, x, hπ, hv, hx⟩ := exists_chainMap (b := b)
    (hf'.hasDepthGE_of_mem (fun i => hb.ge (hI i)) (by simp)) π _ _ hd c₁
  obtain ⟨v, hw⟩ : ∃ v : (Fin d → S) →ₗ[S] Fin F.n₀ → S, Fintype.linearCombination A w = redMap q v := by
    choose v hv using fun i => red_surjective hq (w i)
    exact ⟨Fintype.linearCombination S v,
      LinearMap.ext ((red_surjective hq).forall.2 (by simp [red_linearCombination, hv]))⟩
  rw [hw] at hπ hv
  have va : redMap q v a = 0 := (hπ ⟨a, hab⟩).symm.trans ((hker _).2 ⟨1, by simp⟩)
  have x₁ (c) (h : c ⬝ᵥ b = 0) (h' : redMap q v c = 0) : ∃ s : A, c = s • a :=
    (hker ⟨c, h⟩).1 ((hπ _).trans h')
  obtain ⟨δ₁, h₁⟩ : ∃ δ : (Fin d → A) →ₗ[A] A × (Fin F.n₀ → A), ∀ c, δ c = (c ⬝ᵥ b, redMap q v c) :=
    ⟨(Fintype.linearCombination A b).prod (redMap q v), fun _ => rfl⟩
  obtain ⟨δ₂, h₂⟩ : ∃ δ : A × (Fin F.n₀ → A) →ₗ[A] Fin F.n₁ → A, ∀ y, δ y = redMap q F.d₀ y.2 - y.1 • x :=
    ⟨redMap q F.d₀ ∘ₗ .snd A _ _ - (LinearMap.fst A _ _).smulRight x, fun _ => rfl⟩
  have t i := F.torsion_of_retraction hq (s := f i ^ 2) (by
    obtain ⟨h, hh⟩ := hs i
    exact ⟨f i • h, by simp [hh, sq, mul_smul]⟩)
  have t₂ (i y) (hy : δ₂ y = 0) : ∃ c, δ₁ c = q (f i ^ 2) • y := by
    obtain ⟨c, hc : c ⬝ᵥ b = q (f i)⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hb.ge (hI i))
    rw [h₂, sub_eq_zero] at hy
    obtain ⟨m, hm⟩ := (F.torsion_of_retraction hq (hs i)).1 (q (f i) • y.2 - y.1 • redMap q v c)
      (by simp [hy, hv, hc, smul_comm y.1])
    obtain ⟨⟨c', h : c' ⬝ᵥ b = 0⟩, hc'⟩ := onto m
    replace hc' : redMap q v c' = _ := (hπ _).symm.trans (hc'.trans hm)
    refine ⟨c' + (q (f i) * y.1) • c, (h₁ _).trans (Prod.ext ?_ ?_)⟩
    · simp [h, hc]; ring
    · simp [hc']; module
  obtain ⟨x₂, x₃, tf, sc⟩ := Acyclic.acyclic (p := q p) (f := fun i => q (f i ^ 2))
    (by convert hf.pow fun o => o.elim 1 fun _ => 2 using 2 with o; cases o <;> simp)
    (LinearMap.toSpanSingleton A _ a) δ₁ δ₂ (redMap q F.d₁) (redMap q F.d₂) (by simp [h₁, hab, va])
    (by simp [h₁, h₂, hv]) (by simp [h₂, c₁, hx]) c₂
    (fun y hy => Koszul.cochain_zero (x := a) (hf'.hasDepthGE_of_mem (fun i => ha.ge (hI i)) (by simp))
      fun i => by simpa [mul_comm] using congrFun hy i)
    (fun y hy => by rw [h₁, Prod.mk_eq_zero] at hy; exact (x₁ y hy.1 hy.2).imp fun _ => Eq.symm) t₂
    (fun i y hy => let ⟨u, hu⟩ := (t i).2.1 y hy; ⟨(0, u), by simp [h₂, hu]⟩)
    (fun i => (t i).2.2.1) fun i => (t i).2.2.2
  clear hπ hker hd onto π
  obtain ⟨a, rfl⟩ := red_surjective hq a
  obtain ⟨b, rfl⟩ := red_surjective hq b
  obtain ⟨x, rfl⟩ := red_surjective hq x
  rw [comap_span_red hq] at ha hb
  refine ⟨⟨a, b, v, x, ha, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp only [mem_iff_red, mem_range_sup_iff_red hq, RingHom.mem_ker, map_sub, map_smulₛₗ, sub_eq_zero,
      ← red_dotProduct, ← redMap_red]
  · exact hab
  · exact va
  · exact fun c => hv _
  · exact hx
  · exact fun c h h' => hq.exists.1 (x₁ _ h h')
  · intro s u h
    obtain ⟨c, hc⟩ := (red_surjective hq).exists.1 (x₂ (q s, red q u) (by rw [h₂, h, sub_self]))
    exact ⟨c, Prod.ext_iff.1 (hc.symm.trans (h₁ _))⟩
  · intro y h
    obtain ⟨⟨s, u⟩, hu⟩ := x₃ _ h
    obtain ⟨s, rfl⟩ := hq s
    exact ⟨-s, u, by simp [← hu, h₂]⟩
  · exact fun z ⟨y, h⟩ => tf _ y h
  · intro Φ₁ Φ₂ h
    obtain ⟨β, hβ⟩ := hq.exists.1 (sc (redMap q Φ₁) (redMap q Φ₂) ((red_surjective hq).forall.2 h))
    exact ⟨β, fun z => hβ _⟩

end MainClauses.AnabelianReciprocity.Tower.Cyclic.Coresolution
