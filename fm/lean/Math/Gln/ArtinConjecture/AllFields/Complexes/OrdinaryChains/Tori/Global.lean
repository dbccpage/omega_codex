import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Tori.Main
import Gln.ArtinConjecture.AllFields.Chains.Homotopy
noncomputable section
open scoped Classical Pointwise
open Function Filter Topology
namespace ArtinAllFields.Cx.Tori
open Ch Lc
open Kron.EulerLocalisation hiding Z E O
open Kron (IsTest IsDist kuhn map_kuhn)
open ArtinSoluble.Z.K (map_cob cob_congr)
variable {p g : ℕ} [hp : Fact p.Prime] {Q : Type} [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [T2Space Q] {e : Q →+ Fin g → ℚ_[p]}
  {R W Δ I Y Y₀ : Type} [CommRing R] [AddCommGroup W] [Module R W] [CommGroup Δ] [MulAction Δ I] [TopologicalSpace Y₀]
  {Φ : Sys R Δ I (Y × Q → W)} {𝒮 : Submodule R (Y → W)} {Z : Set Y} {b : Y → Y₀} {τ : Δ → Y₀ → Q}

@[elab_as_elim] theorem schwartzTensor_induction {P : (Y × Q → W) → Prop} {h} (m : h ∈ schwartzTensor Q 𝒮) (gen : ∀ f ∈ 𝒮, ∀ U, IsTest .univ U → P (box R U f))
    (add : ∀ h ∈ schwartzTensor Q 𝒮, ∀ h' ∈ schwartzTensor Q 𝒮, P h → P h' → P (h + h')) : P h := by
  induction m using Submodule.closure_induction with
  | zero => simpa using gen 0 (zero_mem _) ∅ .empty
  | add x y a b => exact add x a y b ‹_› ‹_›
  | smul_mem r _ m => obtain ⟨f, m, U, u, rfl⟩ := m; have := gen _ (𝒮.smul_mem r m) U u; rwa [map_smul] at this

variable (k : IsAffSys p Φ 𝒮 Z b τ)
include k

theorem far {f} (m : f ∈ 𝒮) : ∀ᶠ V in (cocompact Y₀).smallSets, ∀ y, b y ∈ V → f y = 0 := by
  obtain ⟨C, c, le⟩ := k.compact f m
  exact (eventually_smallSets_subset.2 c.compl_mem_cocompact).mono fun V l y m => by_contra fun ne => l m (le ne)

theorem smul_mem {f} (m : f ∈ 𝒮) {u : Y₀ → R} (lc : IsLocallyConstant u) : (fun y => u (b y) • f y) ∈ 𝒮 := by
  simpa using glob k.basis (fun V => (b ⁻¹' V).indicator (fun y => u (b y) • f y) ∈ 𝒮)
    (fun U V _ _ dj x y => by rw [Set.preimage_union, Set.indicator_union_of_disjoint (dj.preimage b)]; exact add_mem x y)
    (fun y => (lc.eventually_eq y).smallSets.mono fun V e v => by
      rw [Set.indicator_congr (g := u y • f) fun x m => by simp [e _ m]]; exact k.cut _ (𝒮.smul_mem _ m) V v)
    ((far k m).mono fun V e _ => by rw [Set.indicator_congr (g := 0) fun x m => by simp [e _ m]]; simp)

theorem bounds_of_local {z : Φ.Ch} (h : ∀ y₀, ∃ x, ∃ w ∈ van Φ (comap b (𝓝 y₀) ⊓ 𝓟 Z), z = d x + w) : ∃ y, d y = z := by
  let ind (V : Set Y₀) : (Y × Q → W) → Y × Q → W := ((fun z => b z.1) ⁻¹' V).indicator
  have mem {V} (v : IsClopen V) {s h} (m : h ∈ Φ.sub s) : ind V h ∈ Φ.sub s := by
    rw [k.sub, mem_schwartzTensor] at m ⊢
    exact ⟨m.1.comp (b ⁻¹' V).indicator (by simp), fun x => k.cut _ (m.2 x) V v⟩
  have mp {V} (v : IsClopen V) : Φ.IsMap Φ id id (ind V) := ⟨fun _ _ => rfl,
    fun _ _ => ⟨fun _ _ _ _ => Set.indicator_add' .., fun r h _ => Set.indicator_const_smul _ r h⟩,
    fun _ _ _ _ _ => by ext; simp [ind, Set.indicator, k.ρ], fun _ _ _ m => by simpa using mem v m,
    fun _ _ _ _ n => by rw [k.null] at n ⊢; exact fun z m => Set.indicator_apply_eq_zero.2 fun _ => n z m⟩
  let cut (V) := Φ.map Φ id (ind V)
  have val {V} (v : IsClopen V) {s h} (m : h ∈ Φ.sub s) : cut V (Φ.of s h) = Φ.of s (ind V h) := by simpa using (mp v).map_of m
  have zero {V} (v : IsClopen V) {s h} (m : h ∈ Φ.sub s) (e : ∀ y, b y ∈ V → y ∈ Z → ∀ x, h (y, x) = 0) : cut V (Φ.of s h) = 0 :=
    (val v m).trans (Sys.of_null (by rw [k.null]; exact fun z m => Set.indicator_apply_eq_zero.2 fun n => e z.1 n m z.2))
  have one : cut .univ = .id := Sys.hom_ext fun s _ h m => by simp [val isClopen_univ m, ind]
  suffices cut .univ z ∈ LinearMap.range Φ.D by rwa [one] at this
  refine glob k.basis (cut · z ∈ LinearMap.range Φ.D) (fun U V u v dj x y => ?_) (fun y₀ => ?_) ?_
  · rw [show cut (U ∪ V) = cut U + cut V from Sys.hom_ext fun s _ h m => ?_]
    · exact add_mem x y
    rw [LinearMap.add_apply, val u m, val v m, val (u.union v) m, ← (Φ.isCo_of.lin s).add _ (mem u m) _ (mem v m)]
    exact congrArg _ (Set.indicator_union_of_disjoint (dj.preimage fun z : Y × Q => b z.1) h)
  · obtain ⟨x, w, m, rfl⟩ := h y₀
    suffices ∀ᶠ V in (𝓝 y₀).smallSets, IsClopen V → cut V w = 0 from this.mono fun V e v =>
      ⟨cut V x, by rw [map_add, e v, add_zero]; exact ((mp v).isHom k.valid k.valid).comm x⟩
    clear h
    induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨s, h, m, e, rfl⟩ := m
      exact (eventually_comap.1 (eventually_inf_principal.1 e)).smallSets.mono fun V e v => zero v m fun y n => e _ n y rfl
    | zero => simp
    | add _ _ _ _ a b => filter_upwards [a, b] with q a b v; simp [a v, b v]
    | smul _ _ _ a => filter_upwards [a] with q a v; simp [a v]
  · clear h
    induction z using Sys.Ch.ind with
    | add x y a b => filter_upwards [a, b] with q a b v; rw [map_add]; exact add_mem (a v) (b v)
    | of s h m =>
      suffices ∀ᶠ V in (cocompact Y₀).smallSets, ∀ y, b y ∈ V → ∀ x, h (y, x) = 0 from
        this.mono fun V e v => by rw [zero v m fun y n _ => e y n]; exact zero_mem _
      rw [k.sub] at m
      exact schwartzTensor_induction m (fun f m U _ => (far k m).mono fun V e y n => by simp [e y n])
        fun _ _ _ _ a b => by filter_upwards [a, b] with q a b y n; simp [a y n, b y n]

variable (ac : Φ.act = (· • ·)) (ad : IsAdic p e)
include ac ad

theorem exactAt {n : ℤ} (ne : n ≠ g) : ExactAt Φ.Ch n := fun z mz cl => by
  rcases isEmpty_or_nonempty I with _ | ⟨⟨i⟩⟩
  · exact ⟨z, LinearMap.congr_fun (Sys.hom_ext (f := Φ.D) (g := .id) fun s ne => (ne (Subsingleton.elim _ _)).elim) z⟩
  refine bounds_of_local k fun y₀ => ?_
  obtain ⟨L, t, st⟩ := exists_std (π := hom (k.dense y₀)) ad (k.dense y₀).dense
  obtain ⟨x, w, m, f, -, e⟩ := local_eq k ac ad (t₀ := Additive.toMul ∘ t) st i cl
  have dg := k.valid.isDifferentialGraded₂
  refine ⟨dg.part (n + 1) x, dg.part n w, Submodule.span_le (p := (van Φ _).comap (dg.part n)) |>.2 ?_ m, ?_⟩
  · intro z m
    obtain ⟨s, h, -, -, rfl⟩ := id m
    rw [SetLike.mem_coe, Submodule.mem_comap, dg.part_apply n (Sys.of_mem (n := s.length - 1) (by simp))]
    split_ifs; exacts [Submodule.subset_span m, zero_mem _]
  · rw [← dg.part_self mz, e, map_add, map_add, dg.d_part, torus, dg.part_apply n (i := g) (Kron.kuhn_mem fun s l _ => Sys.of_mem (by simp [l]))]
    simp [ne.symm]

theorem isTrace (c : Y₀ → List I → Set Q → R)
    (co : ∀ y, (transSite R (· • ·) (τ · y)).IsCocycle g (c y)) (sm : ∀ s U, IsTest .univ U → IsLocallyConstant (c · s U))
    (unit : ∀ y, ∃ (i : I) (t : Fin g → Δ) (U : _), IsTest .univ U ∧ (∀ j, (τ (t j) y + ·) '' U = U) ∧ IsUnit (torus (· • ·) i t (c y · U))) :
    Φ.IsTrace g (fun s f => (vanish R W Z).mkQ fun y => integ (c (b y) s) fun x => f (y, x)) (𝒮.map (vanish R W Z).mkQ) := by
  have v := k.valid
  have sub {s h} : h ∈ Φ.sub s ↔ h ∈ schwartzTensor Q 𝒮 := by rw [k.sub]
  have sc {s h} (m : h ∈ Φ.sub s) := isSch_section_of_mem_tests (sub.1 m)
  have di (y s) : IsDist .univ (c y s) := (co y).dist s trivial
  set q := (vanish R W Z).mkQ
  have q0 {f : Y → W} (h : ∀ y ∈ Z, f y = 0) : q f = 0 := (Submodule.Quotient.mk_eq_zero _).2 h
  set η := fun s (f : Y × Q → W) => q fun y => integ (c (b y) s) fun x => f (y, x)
  have ic : Φ.IsCo η := by
    refine ⟨fun _ => q0 fun y _ => by simp [(co _).nil, integ], fun s => .of_comb fun r h m h' m' => ?_, fun s h _ n => q0 fun y my => ?_,
      fun γ s h m _ => congrArg q (funext fun y => ?_)⟩
    · simp only [η, ← map_smul, ← map_add]
      exact congrArg q (funext fun y => (integ_add (di _ _) ((sc m y).const_smul r) (sc m' y)).trans (by rw [integ_smul (di _ _) (sc m y)]; rfl))
    · rw [k.null] at n
      exact (congrArg _ (funext fun x => n (y, x) my)).trans (integ_zero (di _ _).empty)
    · rw [← integ_image (add_left_surjective (τ γ (b y)))]
      simp only [k.ρ, add_sub_cancel_left, ac]
      exact integ_congr (sc m y) fun U u _ => (one_mul _).symm.trans ((co _).sym _ ⟨γ, rfl⟩ s U trivial u)
  have val (s U f) : η s (box R U f) = q fun y => c (b y) s U • f y := congrArg q (funext fun y => integ_ite (di _ _).empty U (f y))
  have closed (s h) (m : h ∈ Φ.sub s) : cob (η · h) s = 0 := (map_cob q _ _).symm.trans (q0 fun y _ => by
    rw [ArtinSoluble.Z.K.cob_apply, ← integ_cob (fun t _ => di _ t) (sc m y)]
    exact integ_eq_zero (sc m y) fun U u _ => (co _).closed s U trivial u)
  have std (y₀) : ∃ (i : I) (L : _) (t : Fin g → Δ) (u : Rˣ) (a : Y₀ → R), Std e L (hom (k.dense y₀)) (Additive.ofMul ∘ t) ∧ (∀ᶠ y in 𝓝 y₀, a y = u) ∧
      ∀ f ∈ 𝒮, Φ.desc η (torus (· • ·) i t (Φ.of · (box R L f))) = q fun y => a (b y) • f y := by
    obtain ⟨L, t, st⟩ := exists_std (π := hom (k.dense y₀)) ad (k.dense y₀).dense
    obtain ⟨i, t', U, u, fix, un⟩ := unit y₀
    obtain ⟨m, hm⟩ := k.nil
    obtain ⟨n, hn⟩ := st.dvd ad (isTr _ (co y₀)) (k.dense y₀).div.2 (m := m) (by simp [hm]) i u (ts := .ofFn (Additive.ofMul ∘ t'))
      (List.forall_mem_ofFn_iff.2 fix)
    simp only [torus_eq, ← hn, zsmul_eq_mul] at un
    refine ⟨i, L, Additive.toMul ∘ t, (isUnit_of_mul_isUnit_right un).unit, fun y => torus (· • ·) i (Additive.toMul ∘ t) (c y · L), st, ?_, fun f m => ?_⟩
    · suffices ∀ w : Finset (Fin g) → I, ∀ᶠ y in 𝓝 y₀, kuhn (c y · L) w = kuhn (c y₀ · L) w from
        (this _).mono fun y e => e.trans (torus_eq i (Additive.toMul ∘ t) _)
      exact fun w => (eventually_all.2 fun σ : Equiv.Perm (Fin g) =>
        (sm (.ofFn fun i : Fin (g + 1) => w {j | (σ.symm j).1 < i.1}) L st.lat).eventually_eq y₀).mono fun y e => by simp only [kuhn, e]
    · rw [torus, map_kuhn]; simp only [ic.desc_of (sub.2 (box_mem st.lat m)), val]
      rw [← map_kuhn]
      exact congrArg q (funext fun y => (Kron.kuhn_apply _ _ y).trans (map_kuhn _ _ (LinearMap.toSpanSingleton R W (f y))).symm)
  refine ⟨ic, fun s l _ _ => q0 fun y _ => by simp [(co _).deg s l, integ], fun s h m => ?_, closed, fun z cl e => bounds_of_local k fun y₀ => ?_, ?_⟩
  · exact schwartzTensor_induction (sub.1 m) (fun f m U u => ⟨_, smul_mem k m (sm s U u), (val ..).symm⟩)
      fun h m h' m' a b => (ic.lin s).add _ (sub.2 m) _ (sub.2 m') ▸ add_mem a b
  · obtain ⟨i, L, t, u, a, st, au, va⟩ := std y₀
    obtain ⟨x, w, m, f, mf, rfl⟩ := local_eq k ac ad st i cl
    set F := comap b (𝓝 y₀) ⊓ 𝓟 Z
    let G := (vanish R W Z).liftQ (⟨⟨Germ.ofFun, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : (Y → W) →ₗ[R] Germ F W)
      fun f m => Germ.coe_eq.2 (mem_inf_of_right m)
    have G0 {f} : G (q f) = 0 ↔ ∀ᶠ y in F, f y = 0 := Germ.coe_eq
    have e1 : Φ.desc η (d x) = 0 := LinearMap.congr_fun (Sys.hom_ext (f := Φ.desc η ∘ₗ Φ.D) (g := 0) fun s _ h m => (ic.desc_d v m).trans (closed s h m)) x
    have e2 : G (Φ.desc η w) = 0 := (Submodule.span_le (p := LinearMap.ker (G ∘ₗ Φ.desc η))).2 (by
      rintro _ ⟨s, h, m, e, rfl⟩
      exact (congrArg G (ic.desc_of m)).trans (G0.2 (e.mono fun y e => by simp only [e]; exact integ_zero (di _ _).empty))) m
    replace e := congrArg G e
    simp only [map_add, e1, e2, map_zero, zero_add, va f mf] at e
    refine ⟨x, _, add_mem m (Kron.kuhn_mem (S := (van Φ F).toAddSubgroup) fun s _ _ => ?_), add_assoc _ _ _⟩
    refine Submodule.subset_span ⟨s, _, sub.2 (box_mem st.lat mf), ?_, rfl⟩
    filter_upwards [G0.1 e, (au.comap b).filter_mono inf_le_left] with y a b
    rw [b, u.isUnit.smul_eq_zero] at a; simp [a]
  · rintro _ ⟨f, m, rfl⟩
    suffices q ((b ⁻¹' .univ).indicator f) ∈ (LinearMap.ker Φ.D).map (Φ.desc η) by simpa using this
    refine glob k.basis (fun V => q ((b ⁻¹' V).indicator f) ∈ (LinearMap.ker Φ.D).map (Φ.desc η)) (fun U V _ _ dj x y => ?_) (fun y₀ => ?_)
      ((far k m).mono fun V e _ => by rw [q0 fun y _ => Set.indicator_apply_eq_zero.2 (e y)]; exact zero_mem _)
    · rw [Set.preimage_union, Set.indicator_union_of_disjoint (dj.preimage b)]; exact add_mem x y
    obtain ⟨i, L, t, u, a, st, au, va⟩ := std y₀
    refine (au.and (eventually_all.2 fun j => (k.cont (t j)).continuousAt.eventually_mem (st.lat.2.mem_nhds (st.mem j)))).smallSets.mono fun V e cv => ?_
    have m' := k.cut _ (𝒮.smul_mem u⁻¹.val m) V cv
    have mb {s} := (sub (s := s)).2 (box_mem st.lat m')
    refine ⟨_, LinearMap.mem_ker.2 ?_, (va _ m').trans (congrArg q (funext fun y => ?_))⟩
    · rw [torus, map_kuhn]; simp only [Sys.D_apply, v.d_of mb]
      refine (torus_eq i t _).trans (Per.ω_D i (b := fun s => Φ.of s (box R L ((b ⁻¹' V).indicator (u⁻¹.val • f))))
        (S := Set.range (Additive.ofMul ∘ t)) ⟨Sys.of_nil, ?_⟩ (by simp))
      rintro _ ⟨j, rfl⟩; ext s
      rw [← v.of_act (t j) (s := s) mb, ac]
      refine congrArg (Φ.of _) (funext fun z => ?_)
      by_cases h : b z.1 ∈ V
      · simp [k.ρ, sub_eq_add_neg, L.add_mem_cancel_right (neg_mem ((e _ h).2 j))]
      · simp [k.ρ, h]
    · by_cases h : b y ∈ V
      · simp [h, (e _ h).1, smul_smul]
      · simp [h]

end ArtinAllFields.Cx.Tori
