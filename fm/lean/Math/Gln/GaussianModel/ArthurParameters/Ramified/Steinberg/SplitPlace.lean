import Gln.GaussianModel.ArthurParameters.BaseChange.Norm.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.Steinberg
open NumberField Chevalley Module Filter Topology Norms
open GaussianFoundations.Ideles (Place)
open DoubleCoset (doubleCoset mem_doubleCoset)
open scoped AdeleRing Pointwise
variable {ι n E F : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) [Field E] [NumberField E] [Field F] [NumberField F]
  {A B : Type} [Group A] [Group B] {m M : ℕ}

structure Factors (o : A →* A) (p : A →* B) : Prop where
  idem (g) : o (o g) = o g
  kill (g) : p (o g) = 1
  ker {g} : p g = 1 → o g = g
  onto : Function.Surjective p

theorem map_mem_double (f : A →* B) {L : Subgroup A} {I : Subgroup B} (le : L ≤ I.comap f) {a g} (h : g ∈ doubleCoset a L L) : f g ∈ doubleCoset (f a) I I :=
  let ⟨_, p, _, q, e⟩ := mem_doubleCoset.1 h; mem_doubleCoset.2 ⟨_, le p, _, le q, by simp [e]⟩

theorem mul_mem_double {I : Subgroup B} {a g x y} (p : x ∈ I) (h : g ∈ doubleCoset a I I) (q : y ∈ I) : x * g * y ∈ doubleCoset a I I :=
  let ⟨_, r, _, s, e⟩ := mem_doubleCoset.1 h; mem_doubleCoset.2 ⟨_, I.mul_mem p r, _, I.mul_mem s q, by simp [e, mul_assoc]⟩

namespace Factors
variable {o : A →* A} {p : A →* B} (h : Factors o p)
include h

theorem ext {a b} (e : o a = o b) (f : p a = p b) : a = b := mul_inv_eq_one.1 ((h.ker (by simp [f])).symm.trans (by simp [e]))

theorem mix (g b) : ∃ k, o k = o g ∧ p k = b := let ⟨k, e⟩ := h.onto b; ⟨o g * (k * (o k)⁻¹), by simp [h.idem, h.kill, e]⟩

theorem mem_double {L L₀ : Subgroup A} {I : Subgroup B} (le : L₀ ≤ L₀.comap o) (mem : ∀ g, g ∈ L ↔ o g ∈ L₀ ∧ p g ∈ I) {a g} :
    g ∈ doubleCoset a L L ↔ o g ∈ doubleCoset (o a) L₀ L₀ ∧ p g ∈ doubleCoset (p a) I I := by
  refine ⟨fun m => ⟨map_mem_double o (fun g m => ((mem g).1 m).1) m, map_mem_double p (fun g m => ((mem g).1 m).2) m⟩, ?_⟩
  simp only [mem_doubleCoset, SetLike.mem_coe, mem]
  rintro ⟨⟨x, a, y, b, e⟩, x', a', y', b', e'⟩
  choose k r s using h.mix
  exact ⟨k x x', by rw [r, s]; exact ⟨le a, a'⟩, k y y', by rw [r, s]; exact ⟨le b, b'⟩, h.ext (by simpa [r, h.idem] using congrArg o e) (by simp [s, e'])⟩

end Factors

section
variable (v : Place E) (s : Finset (Place E)) {u : Place E}
open Classical

theorem exists_off : ∃ f : G.points 𝔸[E] →* G.points 𝔸[E], ∀ g, toReal G E (f g) = toReal G E g ∧ ∀ u, G.component u (f g) = if u ∈ s then 1 else G.component u g := by
  have this (g) : ∃ k, toReal G E k = toReal G E g ∧ ∀ u, G.component u k = if u ∈ s then 1 else G.component u g := by
    induction s using Finset.induction with
    | empty => exact ⟨g, by simp⟩
    | insert v s _ ih =>
      obtain ⟨k, -, e⟩ := ih
      exact (exists_replace G v k _ 1).imp fun _ ⟨p, q, r⟩ => ⟨p, fun u => by obtain rfl | ne := eq_or_ne u v <;> simp [*]⟩
  choose f p q using this
  exact ⟨.mk' f fun _ _ => ext_points (by simp [p]) fun u => by by_cases m : u ∈ s <;> simp [q, m], fun g => ⟨p g, q g⟩⟩

@[irreducible] def off : G.points 𝔸[E] →* G.points 𝔸[E] := (exists_off G s).choose

@[simp] theorem toReal_off (g) : toReal G E (off G s g) = toReal G E g := by unfold off; exact ((exists_off G s).choose_spec g).1

@[simp] theorem component_off (u g) : G.component u (off G s g) = if u ∈ s then 1 else G.component u g := by unfold off; exact ((exists_off G s).choose_spec g).2 u

@[simp] theorem off_off (g) : off G s (off G s g) = off G s g := ext_points (by simp) (by simp +contextual)

theorem conj_off (g t) : g * off G s t * g⁻¹ = off G s (g * t * g⁻¹) := ext_points (by simp) fun u => by by_cases m : u ∈ s <;> simp [m]

theorem off_away (g) : off G s (away G v g) = away G v (off G s g) := ext_at v (by simp) (by simp) (by simp +contextual [component_away_ne])

@[simp] theorem off_ofReal (r) : off G s (ofReal G E r) = ofReal G E r := ext_points (by simp) (by simp)

@[simp] theorem off_place (x) : off G s (G.place v x) = if v ∈ s then 1 else G.place v x := by
  split_ifs with m <;> exact ext_at v (by simp) (by simp [m]) (by simp +contextual [component_place_ne])

theorem factors_place (u) : Factors (off G {u}) (G.component (E := E) u) :=
  ⟨by simp, by simp, fun e => ext_at u (by simp) (by simp [e]) (by simp +contextual), fun x => ⟨G.place u x, by simp⟩⟩

variable (M) in
def level₂ : Subgroup (G.points 𝔸[E]) := (level G v M).comap (off G s) ⊓ ⨅ u ∈ s, (radical G u).comap (G.component u)

variable {G v s}

theorem off_mem {g} (m : g ∈ Norms.principal G E M) : off G s g ∈ Norms.principal G E M := mem_principal.2 fun u => by
  rw [component_off]; split_ifs; exacts [one_mem _, mem_principal.1 m u]

theorem off_mem_level : level G v M ≤ (level G v M).comap (off G s) := fun g m =>
  mem_level.2 ⟨off_away G v s g ▸ off_mem (mem_level.1 m).1, by rw [component_off]; split_ifs; exacts [one_mem _, (mem_level.1 m).2]⟩

theorem off_map {f : E →+* F} {t : Finset (Place F)} (h : ∀ u, below f u ∈ s ↔ u ∈ t) (g) : off G t (G.mapPoints (adeleMap f) g) = G.mapPoints (adeleMap f) (off G s g) :=
  ext_points (by simp [toReal_map]) fun u => by by_cases m : u ∈ t <;> simp [component_map G rfl, h, m]

theorem mem_level₂ {g} : g ∈ level₂ G M v s ↔ off G s g ∈ level G v M ∧ ∀ u ∈ s, G.component u g ∈ radical G u := by simp [level₂]

theorem isLevel₂ (ne : M ≠ 0) (mem : u ∈ s ∨ u = v) : IsLevel G u (level₂ G M v s) := by
  have h := isLevel G v ne
  refine ⟨Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_, fun r => by simp [mem_level₂, h.real], fun g m x => ?_, fun g m => ?_, fun x m => mem_level₂.2 ⟨?_, fun y _ => ?_⟩⟩
  · filter_upwards [h.isOpen.mem_nhds (one_mem _), s.eventually_all.2 fun u _ => ((KatoIdentity.isOpen_radical G u).preimage (G.continuous_component u)).eventually_mem (x := 1)
      (by simp)] with g p q using mem_level₂.2 ⟨off_mem_level p, q⟩
  · by_cases k : x ∈ s
    exacts [(G.mem_integral_hyper x).2 (G.I_le_hyper _ (G.proUnipotentIwahori_le _ ((mem_level₂.1 m).2 x k))), by simpa [k] using h.integral _ (mem_level₂.1 m).1 x]
  · refine Classical.byCases ((mem_level₂.1 m).2 u) fun k => ?_
    obtain rfl := mem.resolve_left k
    simpa [k] using h.component _ (mem_level₂.1 m).1
  · rw [off_place]; split_ifs with k
    exacts [one_mem _, mem.resolve_left k ▸ (isLevel G u ne).place x m]
  · obtain rfl | k := eq_or_ne y u <;> simp [component_place_ne, *]

theorem relIndex_level₂ (out : v ∉ s) (mem : u ∈ s) (ne : M ≠ 0) (a b) : (ConjAct.toConjAct (G.place v a * G.place u b) • level₂ G M v s).relIndex (level₂ G M v s) =
    (ConjAct.toConjAct a • radical G v).relIndex (radical G v) * (ConjAct.toConjAct b • radical G u).relIndex (radical G u) := by
  have p := isLevel₂ (G := G) (s := s) ne (.inr (.refl v))
  have q := isLevel₂ (G := G) (v := v) ne (.inl mem)
  have k := ne_of_mem_of_not_mem mem out
  let f := (((G.component v).comp (level₂ G M v s).subtype).codRestrict _ fun g => p.component g g.2).prod
    (((G.component u).comp (level₂ G M v s).subtype).codRestrict _ fun g => q.component g g.2)
  simp only [Subgroup.relIndex]
  rw [← Subgroup.index_prod, ← Subgroup.index_comap_of_surjective (f := f) _ fun x => ⟨⟨_, mul_mem (p.place _ x.1.2) (q.place _ x.2.2)⟩, by simp [f, component_place_ne, k, k.symm]⟩]
  refine congrArg _ (Subgroup.ext fun g => ?_)
  have m := mem_level₂.1 g.2
  simp only [Subgroup.mem_comap, Subgroup.mem_prod, Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, mem_level₂, mem_level] at m ⊢
  refine and_congr (by simp [f, out, mem, m.1.1]) ⟨fun h => by simpa [f, component_place_ne, k] using h u mem, fun h x r => ?_⟩
  obtain rfl | l := eq_or_ne x u
  exacts [by simpa [f, component_place_ne, k] using h, by simpa [component_place_ne, l, ne_of_mem_of_not_mem r out] using m.2 x r]

end

variable [Algebra E F] {θ : Gal(F/E)} {u : Place E} {u' : Place F}

theorem exists_moved (ne : θ ≠ 1) (pos : M ≠ 0) : ∃ u : Place F, θ • u.asIdeal ≠ u.asIdeal ∧ (M : 𝓞 F) ∉ u.asIdeal := by
  obtain ⟨a, moves⟩ : ∃ a : 𝓞 F, θ • a ≠ a := not_forall.1 fun h => ne (AlgEquiv.ext (RingHom.congr_fun
    (IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 F)) (j := (θ : F →+* F)) (k := .id F) (RingHom.ext fun a => congr($(h a).1)))))
  obtain ⟨N, N0, dvd⟩ : ∃ N : ℕ, N ≠ 0 ∧ θ • a - a ∣ N :=
    ⟨(Ideal.span {θ • a - a}).absNorm, Ideal.absNorm_eq_zero_iff.not.2 (by simpa [sub_eq_zero]), Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _)⟩
  have a0 : a ≠ 0 := by rintro rfl; simp at moves
  obtain ⟨k, big⟩ := (eventually_all.2 fun w : InfinitePlace F => (tendsto_natCast_atTop_atTop.atTop_mul_const (InfinitePlace.pos_iff (w := w) (x := (M * N * a : F)) |>.2
    (by simp [*]))).eventually_gt_atTop 2).exists
  obtain ⟨P, _, le⟩ := Ideal.exists_le_maximal (.span {1 + (k * M * N : ℕ) * a}) (Ideal.span_singleton_ne_top fun h => by
    obtain ⟨y, e⟩ := h.exists_right_inv
    have (w : InfinitePlace F) : w y < 1 := by
      have p : w (1 + k * (M * N * a)) * w y = 1 := by simpa [mul_assoc] using congr(w (algebraMap _ F $e))
      have q : w (k * (M * N * a)) - w 1 ≤ w (k * (M * N * a) + 1) := w.1.le_add _ _
      rw [map_mul, InfinitePlace.map_natCast, map_one, add_comm] at q
      nlinarith [big w, apply_nonneg w (y : F)]
    exact (this Classical.ofNonempty).not_ge (InfinitePlace.one_le_of_lt_one (right_ne_zero_of_mul_eq_one e) fun w _ => this w))
  rw [Ideal.span_singleton_le_iff_mem] at le
  have out : ((k * M * N : ℕ) : 𝓞 F) ∉ P := fun m => P.one_notMem ((P.add_mem_iff_left (P.mul_mem_right a m)).1 le)
  refine ⟨⟨P, inferInstance, NeZero.ne P⟩, fun e => ?_, fun m => out (P.mem_of_dvd (Nat.cast_dvd_cast ((dvd_mul_left ..).mul_right _)) m)⟩
  have : (k * M * N : ℕ) * (θ • a - a) ∈ P := by
    convert P.sub_mem (e.le (Ideal.smul_mem_pointwise_smul θ _ _ le)) le using 1
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, smul_add, smul_one, smul_comm θ, smul_sub, add_sub_add_left_eq_sub]
  exact out ((Ideal.IsPrime.mem_or_mem inferInstance this).elim id (P.mem_of_dvd (dvd.trans (Nat.cast_dvd_cast (dvd_mul_left ..)))))

variable (m θ) in
structure Spread (b : below (algebraMap E F) u' = u) where
  s : Finset (Place F)
  map : G.points 𝔸[F] →* Fin (m + 1) → G.points (u.adicCompletion E)
  mem {x} : x ∈ s ↔ below (algebraMap E F) x = u
  onto : Function.Surjective (G.mapPoints (localMap _ b))
  factors : Factors (off G s) map
  off_twist (g) : off G s (twist G θ g) = twist G θ (off G s g)
  twist (g) : map (twist G θ g) = fun k => map g (k + 1)
  extend (g) : map (extend G E F g) = fun _ => G.component u g
  place (y) : map (G.place u' (G.mapPoints (localMap _ b) y)) = Pi.mulSingle (Fin.last m) y
  radical {g} : (∀ x ∈ s, G.component x g ∈ radical G x) ↔ ∀ k, map g k ∈ radical G u

theorem exists_spread (b : below (algebraMap E F) u' = u) (deg : finrank E F = m + 1) (prime : (finrank E F).Prime) (moved : θ • u'.asIdeal ≠ u'.asIdeal) :
    Nonempty (Spread G m θ b) := by
  classical
  obtain ⟨order, _, gen⟩ := generates (θ := θ) prime (by rintro rfl; simp at moved)
  have free (σ : Gal(F/E)) (ne : σ ≠ 1) : below (σ : F →+* F) u' ≠ u' := fun e =>
    let ⟨k, h⟩ := (generates prime ne).2.2 θ; moved (h ▸ (MulAction.stabilizer _ u'.asIdeal).pow_mem (below_aut_iff.1 e) k)
  have same (σ : Gal(F/E)) (x : Place F) : below (algebraMap E F) (below (σ : F →+* F) x) = below (algebraMap E F) x :=
    IsDedekindDomain.HeightOneSpectrum.ext (by rw [show (below (algebraMap E F) x).asIdeal = x.asIdeal.under (𝓞 E) from rfl, ← below_aut_iff.1 (.refl (below (σ : F →+* F) x)), Ideal.under_smul]; rfl)
  obtain ⟨σ, bij, last, next⟩ : ∃ σ : Fin (m + 1) → Gal(F/E), σ.Bijective ∧ σ (.last m) = 1 ∧ ∀ k, σ (k + 1) = σ k * θ := by
    have one : θ ^ (m + 1) = 1 := deg ▸ order ▸ pow_orderOf_eq_one θ
    refine ⟨fun k => θ ^ k.1 * θ, (Group.mulRight_bijective θ).comp ⟨fun j k e => Fin.ext (pow_injOn_Iio_orderOf (by simp [order, deg, j.is_le]) (by simp [order, deg, k.is_le]) e),
      fun τ => ?_⟩, one, fun k => ?_⟩
    · obtain ⟨k, e⟩ := gen τ
      exact ⟨⟨k % (m + 1), Nat.mod_lt _ m.succ_pos⟩, (pow_eq_pow_mod k one).symm.trans e⟩
    · simp only [Fin.val_add_one, mul_left_inj]; split_ifs with e <;> simp [e, ← pow_succ, one]
  have mem {x} : x ∈ Finset.univ.image (fun k => below (σ k : F →+* F) u') ↔ below (algebraMap E F) x = u := by
    refine Finset.mem_image.trans ⟨fun ⟨k, _, e⟩ => e ▸ (same ..).trans b, fun e => ?_⟩
    have : x.asIdeal.LiesOver u.asIdeal := ⟨congr($(e).asIdeal).symm⟩
    have : u'.asIdeal.LiesOver u.asIdeal := ⟨congr($(b).asIdeal).symm⟩
    exact (bij.2.exists.1 (Ideal.exists_smul_eq_of_isGaloisGroup u.asIdeal x.asIdeal u'.asIdeal Gal(F/E))).imp fun k e => ⟨by simp, below_aut_iff.2 e⟩
  have onto : Function.Surjective (G.mapPoints (localMap _ b)) := fun g => exists_mapPoints (localMap _ b).injective fun i j => by
    have := congr(GaussianFoundations.Ideles.ev u' $(adeleMap_trace E (adeleAt u' (g.1 i j))))
    rw [ev_adeleMap b, map_sum, Fintype.sum_eq_single 1 fun σ ne => by rw [ev_adeleMap rfl, Arithmetic.ev_adeleAt_ne (free σ ne), map_zero]] at this
    exact ⟨_, this.trans ((congrArg _ (adeleMap_id _)).trans (Arithmetic.ev_adeleAt _))⟩
  have inj := mapPoints_injective (G := G) (localMap _ b).injective
  obtain ⟨f, e⟩ : ∃ f : G.points 𝔸[F] →* Fin (m + 1) → G.points (u.adicCompletion E), ∀ g k, G.mapPoints (localMap _ b) (f g k) = G.component u' (twist G (σ k) g) :=
    ⟨MonoidHom.pi fun k => (MulEquiv.ofBijective _ ⟨inj, onto⟩).symm.toMonoidHom.comp ((G.component u').comp (twist G (σ k))),
      fun _ _ => (MulEquiv.ofBijective _ ⟨inj, onto⟩).apply_symm_apply _⟩
  have ker {g} : f g = 1 ↔ ∀ k, G.component (below (σ k : F →+* F) u') g = 1 := funext_iff.trans (forall_congr' fun k => by
    rw [Pi.one_apply, ← map_eq_one_iff _ inj, e, twist, component_map G rfl, map_eq_one_iff _ (mapPoints_injective (RingHom.injective _))])
  have single (k y) : f (twist G (σ k)⁻¹ (G.place u' (G.mapPoints (localMap _ b) y))) = Pi.mulSingle k y := funext fun j => inj (by
    rw [e, twist_twist]
    obtain rfl | ne := eq_or_ne j k
    · simp
    rw [twist, component_map G rfl, component_place_ne G _ (free _ (mul_inv_eq_one.not.2 (bij.1.ne ne)))]; simp [ne])
  refine ⟨_, f, mem, onto, ⟨by simp, by simp [ker], fun {g} h => ext_points (by simp) fun x => ?_, fun y => Subgroup.pi_mem_of_mulSingle_mem (H := f.range) y fun k => ⟨_, single ..⟩⟩,
    off_map fun x => by rw [mem, mem, same], fun g => funext fun k => inj (by rw [e, e, next, twist_twist]),
    fun g => funext fun k => inj (by rw [e, twist_extend, extend, component_map G b]), by simpa [last] using single (.last m), fun {g} => ?_⟩
  · rw [component_off]; split_ifs with m
    exacts [by obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 m; exact (ker.1 h k).symm, rfl]
  refine Finset.forall_mem_image.trans (forall_congr' fun k => ?_)
  rw [← map_mem_radical b, e, twist, component_map G rfl, map_mem_radical]; simp

end ArthurParameters.Change.Steinberg
