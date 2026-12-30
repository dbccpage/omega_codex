import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local
noncomputable section
namespace ArtinAllFields.Cx.StandardResolution₂
open Ch Filter Topology
open ArtinSoluble.Z.K (cob_cons cob_map cob_mem cob_apply cob_congr cob_zero cob_add prism prism_mem map_prism cob_prism)

section
variable {G I J I' J' M Y : Type} [AddCommGroup M]

theorem prism_map {f g : I → J} (f' g' : I' → J') {α : I' → I} (β : J' → J) (hf : ∀ i, f (α i) = β (f' i)) (hg : ∀ i, g (α i) = β (g' i))
    (c : List J → M) (s : List I') : prism f g c (s.map α) = prism f' g' (fun t => c (t.map β)) s := by
  induction s generalizing c <;> simp [prism, Function.comp_def, *]

theorem prism_apply (f g : I → J) (c : List J → Y → M) (s y) : prism f g c s y = prism f g (c · y) s :=
  map_prism (Pi.evalAddMonoidHom (fun _ => M) y) f g c s

def con (o : J) (f g : I → J) (c : List J → M) (s : List I) : M := c (o :: s.map f) + prism f g c s

theorem con_apply (o : J) (f g : I → J) (c : List J → Y → M) (s y) : con o f g c s y = con o f g (c · y) s := by simp [con, prism_apply]

theorem con_mem {σ : Type} [SetLike σ M] [AddSubgroupClass σ M] {S : σ} {o : J} {f g : I → J} {c : List J → M} {s : List I}
    (h : ∀ t, t.length = s.length + 1 → c t ∈ S) : con o f g c s ∈ S := add_mem (h _ (by simp)) (prism_mem fun t _ => h t)

theorem cob_con (o : J) (f g : I → J) {c : List J → M} (h : ∀ t, cob c t = 0) (s) : cob (con o f g c) s = c (s.map g) := by
  have a : prism f g (cob c) s = 0 := prism_mem (S := (⊥ : AddSubgroup M)) fun t _ _ => h t
  have b := h (o :: s.map f)
  rw [cob_cons, sub_eq_zero, cob_map] at b
  unfold con
  rw [cob_add, cob_prism, a, ← b]
  abel

variable [TopologicalSpace G]

variable (Y M) in
def lcs [TopologicalSpace Y] : AddSubgroup (Y → M) := ⟨⟨⟨{f | IsLocallyConstant f}, fun a b => a.add b⟩, .const 0⟩, fun a => IsLocallyConstant.neg a⟩

def LC (c : List G → M) : Prop := ∀ (Y : Type) [TopologicalSpace Y] (l : List C(Y, G)), IsLocallyConstant fun y => c (l.map (· y))

theorem LC.cob {c : List G → M} (h : LC c) : LC (cob c) := fun Y _ l => by
  have : IsLocallyConstant _ := cob_mem (S := lcs M Y) (s := l) fun t _ _ => h Y t
  convert this using 2 with y
  rw [cob_map, cob_apply]

theorem LC.con {c : List G → M} (h : LC c) (o : G) (f g : C(G, G)) : LC (con o f g c) := fun Y _ l => by
  have : IsLocallyConstant _ := con_mem (S := lcs M Y) (o := .const Y o) (f := f.comp) (g := g.comp) (s := l) fun t _ => h Y t
  convert this using 2 with y
  rw [con_apply, StandardResolution₂.con, StandardResolution₂.con, prism_map (f := f) (g := g) f.comp g.comp (fun k : C(Y, G) => k y) (fun _ => rfl) fun _ => rfl]
  simp [Function.comp_def]

theorem LC.uniform {c : List G → M} (h : LC c) {C : Set G} (cp : IsCompact C) (o : G) (k : ℕ) :
    ∀ᶠ g in 𝓝 o, ∀ t : List G, t.length = k → (∀ x ∈ t, x ∈ C) → c (g :: t) = c (o :: t) := by
  have l : IsLocallyConstant fun y : G × (Fin k → G) => c (y.1 :: .ofFn y.2) := by
    simpa [Function.comp_def] using h (G × (Fin k → G)) (.fst :: .ofFn fun i => ⟨fun y => y.2 i, by fun_prop⟩)
  refine ((isCompact_univ_pi fun _ : Fin k => cp).eventually_forall_of_forall_eventually
    (P := fun g w => c (g :: .ofFn w) = c (o :: .ofFn w)) fun w _ => ?_).mono fun g a t e m => ?_
  · filter_upwards [l.eventually_eq (o, w), (l.comp_continuous (f := fun y : G × (Fin k → G) => (o, y.2)) (by fun_prop)).eventually_eq (o, w)]
      with y a b using a.trans b.symm
  · obtain ⟨w, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn e
    exact a w (by simpa using m)

theorem exists_retract [Group G] [IsTopologicalGroup G] (U : Subgroup G) (o : IsOpen (U : Set G)) :
    ∃ r : C(G, G), (∀ x, r x ∈ U) ∧ ∀ g ∈ U, ∀ x, r (g * x) = g * r x := by
  have := QuotientGroup.discreteTopology o
  refine ⟨⟨fun x => x * (QuotientGroup.mk x⁻¹ : G ⧸ U).out, continuous_id.mul
    ((continuous_of_discreteTopology (α := G ⧸ U) (f := fun q => q.out)).comp (QuotientGroup.continuous_mk.comp continuous_inv))⟩, fun x => ?_, fun g m x => ?_⟩
  · obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U x⁻¹
    simp [e]
  · simp [QuotientGroup.mk_mul_of_mem _ (inv_mem m), mul_assoc]

end

variable {N k : ℕ} {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] (S : Set (Pl K)) {U : Subgroup (GA K N)}
  (π : Submodule R (GA K N → W))

def val (F : GA K N → List (GA K N) → W) (s : List (GA K N)) (x : GA K N) : W := F x (s.map (x⁻¹ * ·))
def un (Φ : List (GA K N) → GA K N → W) (x : GA K N) (s : List (GA K N)) : W := Φ (s.map (x * ·)) x
def D (F : GA K N → List (GA K N) → W) (x : GA K N) : List (GA K N) → W := cob (F x)

@[simp] theorem val_uncurry (Φ : List (GA K N) → GA K N → W) : val (un Φ) = Φ := by ext; simp [val, un, Function.comp_def]
@[simp] theorem uncurry_val (F : GA K N → List (GA K N) → W) : un (val F) = F := by ext; simp [val, un, Function.comp_def]
theorem val_D (F : GA K N → List (GA K N) → W) : val (D F) = cob (val F) := by ext; simp only [val, D, cob_map, cob_apply]

structure Pre (k : ℕ) (Φ : List (GA K N) → GA K N → W) : Prop where
  len : ∀ s, s.length ≠ k → Φ s = 0
  loc : ∀ s : List (GA K N), Φ (s.map (part S)) = Φ s
  mem : ∀ s, Φ s ∈ π
  lc : LC Φ

structure Good (k : ℕ) (Φ : List (GA K N) → GA K N → W) : Prop extends Pre S π k Φ where
  sm : ∀ᶠ g in 𝓝 (1 : GA K N), ∀ (s : List (GA K N)) x, Φ (s.map (g * ·)) (g * x) = Φ s x
  cpt : ∃ C, IsCompact C ∧ ∀ x : GA K N, part Sᶜ x ∉ C → ∀ s, Φ s x = 0

def res (k : ℕ) : Submodule R (GA K N → List (GA K N) → W) where
  carrier := {F | Pre S π k (val F)}
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl, fun _ => π.zero_mem, fun _ _ _ => .const 0⟩
  add_mem' a b := ⟨fun s l => (congrArg₂ (· + ·) (a.len s l) (b.len s l)).trans (add_zero 0), fun s => congrArg₂ (· + ·) (a.loc s) (b.loc s),
    fun s => π.add_mem (a.mem s) (b.mem s), fun Y _ l => (a.lc Y l).add (b.lc Y l)⟩
  smul_mem' r _ a := ⟨fun s l => (congrArg (r • ·) (a.len s l)).trans (smul_zero r), fun s => congrArg (r • ·) (a.loc s),
    fun s => π.smul_mem r (a.mem s), fun Y _ l => (a.lc Y l).comp (r • ·)⟩

variable {S π} {Φ : List (GA K N) → GA K N → W}

section
variable (loc : ∀ s : List (GA K N), Φ (s.map (part S)) = Φ s)
include loc

theorem loc_congr {f g : GA K N → GA K N} (h : ∀ x, part S (f x) = part S (g x)) (s : List (GA K N)) : Φ (s.map f) = Φ (s.map g) := by
  rw [← loc, ← loc (s.map g)]
  simp only [List.map_map, Function.comp_def, h]

theorem val_fibre (x : GA K N) : val (fun a => un Φ (x * part S a)) = fun s a => Φ (s.map (x * ·)) (x * part S a) := by
  ext s a
  rw [val, un, List.map_map]
  exact congrFun (loc_congr loc (by simp [part_part, mul_assoc]) s) _

theorem un_mul_part_compl (a u : GA K N) (s) : un Φ (a * part Sᶜ u) s = Φ (s.map (a * ·)) (a * part Sᶜ u) :=
  congrFun (loc_congr loc (by simp [part_part, Lc.part_empty]) s) _

end

theorem Good.uncurry_mem_coef (h : Good S (coef S U π) k Φ) : un Φ ∈ coef S U (res S π k) := by
  refine ⟨fun x => ?_, fun u m a => funext fun s => (un_mul_part_compl h.loc a u s).trans ((h.mem _).2.1 u m a), h.sm.mono fun g e a => funext fun s => ?_,
    h.cpt.imp fun C c => ⟨c.1, fun a m => funext fun s => c.2 a m _⟩⟩
  · change Pre _ _ _ _
    rw [val_fibre h.loc]
    refine ⟨fun s l => by rw [h.len _ (by simpa)]; rfl, fun s => ?_, fun s => (h.mem _).1 x, fun Y _ l => ?_⟩
    · rw [List.map_map, loc_congr h.loc (g := (x * ·)) (by simp [part_part])]
    · simpa [Function.comp_def] using (h.lc Y (l.map (ContinuousMap.const Y x * ·))).comp fun f a => f (x * part S a)
  · simpa only [un, List.map_map, Function.comp_def, mul_assoc] using e (s.map (a * ·)) a

theorem good_val (o : IsOpen (U : Set (GA K N))) {F} (h : F ∈ coef S U (res S π k)) : Good S (coef S U π) k (val F) := by
  have P (x) : Pre S π k _ := h.1 x
  have len (s : List (GA K N)) (l : s.length ≠ k) : val F s = 0 := funext fun x => by
    simpa [val, Function.comp_def] using congrFun ((P x).len (s.map (x⁻¹ * ·)) (by simpa)) 1
  have loc (s : List (GA K N)) : val F (s.map (part S)) = val F s := funext fun x => by
    have e (t : List (GA K N)) : F x (t.map (part S)) = F x t := by simpa [val, Function.comp_def] using congrFun ((P x).loc t) 1
    refine (e _).symm.trans (Eq.trans ?_ (e _))
    simp [Function.comp_def, part_part]
  have sm : ∀ᶠ g in 𝓝 (1 : GA K N), ∀ (s : List (GA K N)) x, val F (s.map (g * ·)) (g * x) = val F s x :=
    h.2.2.1.mono fun g e s x => by simp [val, e, Function.comp_def, mul_assoc]
  obtain ⟨C, cp, z⟩ := h.2.2.2
  have rt (s) (u) (m : u ∈ U) (a) : val F s (a * part Sᶜ u) = val F s a := by
    have := un_mul_part_compl loc a u (s.map (a⁻¹ * ·))
    rw [uncurry_val, h.2.1 u m] at this
    refine Eq.trans ?_ this.symm
    simp [Function.comp_def]
  replace P (x : GA K N) : Pre S π k fun s a => val F (s.map (x * ·)) (x * part S a) := by rw [← val_fibre loc, uncurry_val]; exact P x
  have lc : LC (val F) := fun Y _ l => (IsLocallyConstant.iff_eventually_eq _).2 fun y => by
    obtain ⟨T, hT⟩ := Lc.coef_finite h o
    filter_upwards [(eventually_all_finset T).2 fun t _ => ((P t).lc Y (l.map (ContinuousMap.const Y t⁻¹ * ·))).eventually_eq y] with y' e
    ext a
    by_cases n : F a = 0
    · simp [val, n]
    obtain ⟨t, ht, m⟩ := hT a n
    have : t * part S (t⁻¹ * a) * part Sᶜ (t⁻¹ * part Sᶜ a) = a := Lc.ga_ext fun v => by by_cases hv : v ∈ S <;> simp [hv]
    rw [← this, rt _ _ m, rt _ _ m]
    simpa [Function.comp_def] using congrFun (e t ht) (t⁻¹ * a)
  refine ⟨⟨len, loc, fun s => ⟨fun x => ?_, rt s, ?_, C, cp, fun a m => congrFun (z a m) _⟩, lc⟩, sm, C, cp, fun a m _ => congrFun (z a m) _⟩
  · simpa [Function.comp_def] using (P x).mem (s.map (x⁻¹ * ·))
  · filter_upwards [sm, (lc (GA K N) (s.map ContinuousMap.mulRight)).eventually_eq 1] with g a b x
    rw [← a s x]
    simpa [Function.comp_def] using congrFun b.symm (g * x)

theorem Good.cob (h : Good S π k Φ) : Good S π (k + 1) (cob Φ) where
  len s l := (cob_congr fun t _ e => h.len t (by omega)).trans cob_zero
  loc s := by simp only [cob_map, h.loc]
  mem _ := cob_mem fun t _ _ => h.mem t
  lc := h.lc.cob
  sm := h.sm.mono fun g e s x => by simp only [cob_apply, cob_map, e]
  cpt := h.cpt.imp fun C c => ⟨c.1, fun x m s => by simp [cob_apply, c.2 x m]⟩

theorem Good.exact (h : Good S π (k + 1) Φ) :
    ∃ Ψ, Good S π k Ψ ∧ ∀ x, (∀ s, ArtinSoluble.Z.K.cob Φ s x = 0) → ∀ s, ArtinSoluble.Z.K.cob Ψ s x = Φ s x := by
  obtain ⟨r, mem, eqv⟩ := exists_retract (cong 1 K N) Lc.isOpen_cong
  let q : C(GA K N, GA K N) := ⟨part S, Lc.continuous_part S⟩
  refine ⟨con 1 (r.comp q) q Φ, ⟨⟨fun s l => con_mem (S := (⊥ : AddSubgroup (GA K N → W))) fun t e => h.len t (by omega), fun s => ?_,
    fun s => con_mem fun t _ => h.mem t, h.lc.con _ _ _⟩, ?_, h.cpt.imp fun C c => ⟨c.1, fun x m s => ?_⟩⟩, fun x c s => ?_⟩
  · rw [con, con, prism_map (r.comp q) q id (by simp [q, part_part]) (by simp [q, part_part])]
    simp [q, Function.comp_def, part_part]
  · have t : Tendsto q (𝓝 1) (𝓝 1) := q.continuous.tendsto' _ _ (map_one (part S))
    filter_upwards [h.sm, t.eventually (h.lc.uniform (Lc.isCompact_cong (p := 1)) 1 k),
      t.eventually_mem ((Lc.isOpen_cong (p := 1)).mem_nhds (one_mem _))] with g a b m s x
    have a (t : List (GA K N)) : Φ (t.map (q g * ·)) (g * x) = Φ t x := by rw [loc_congr h.loc (g := (g * ·)) (by simp [q, part_part]), a]
    have e₁ (y) : q (g * y) = q g * q y := map_mul (part S) g y
    have e₂ (y) : r.comp q (g * y) = q g * r.comp q y := (congrArg r (e₁ y)).trans (eqv _ m _)
    rw [con_apply, con_apply, con, con, prism_map (r.comp q) q (q g * ·) e₂ e₁]
    simp only [a, add_left_inj]
    by_cases l : s.length = k
    · rw [← b ((s.map (g * ·)).map (r.comp q)) (by simpa) (List.forall_mem_map.2 fun _ _ => mem _), ← a (1 :: _)]
      simp only [List.map_cons, mul_one, List.map_map, Function.comp_def, e₂]
    · rw [h.len _ (by simpa), h.len _ (by simpa)]; rfl
  · rw [con_apply]
    exact con_mem (S := (⊥ : AddSubgroup W)) fun t _ => c.2 x m t
  · simp only [cob_apply, con_apply] at c ⊢
    exact (cob_con _ _ _ c s).trans (congrFun (h.loc s) x)

end ArtinAllFields.Cx.StandardResolution₂
