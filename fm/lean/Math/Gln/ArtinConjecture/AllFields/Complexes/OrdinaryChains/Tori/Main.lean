import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Tori.Coboundary
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Tori.Periods
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Integration
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Euler.KuhnTriangulation
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.KuhnCube
import Gln.ArtinConjecture.AllFields.Chains.Orbits
noncomputable section
open scoped Classical Pointwise
open Function Filter Topology
namespace ArtinAllFields.Cx.Tori
open Ch Lc
open Kron.EulerLocalisation hiding Z E O
open Kron (IsTest IsDist kuhn)
open ArtinSoluble.Z.K (map_cob cob_congr)
variable {p g : ℕ} [hp : Fact p.Prime] {Q M : Type} [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [T2Space Q] [AddCommGroup M]
  {e : Q →+ Fin g → ℚ_[p]} {L L₀ : AddSubgroup Q}

section
variable {N V : Type} [AddCommGroup N] [AddAction N V] {π : N →+ Q} (ad : IsAdic p e)

variable (e π L₀) in
structure Std (t : Fin g → N) : Prop where
  lat : Lat L₀
  int : ∀ x ∈ L₀, ‖e x‖ ≤ 1
  mem : ∀ j, π (t j) ∈ L₀
  one : ‖dt e (π ∘ t)‖ = 1

include ad

theorem exists_lat {U : Set Q} (h : U ∈ 𝓝 0) : ∃ L : AddSubgroup Q, Lat L ∧ ↑L ⊆ U := by
  obtain ⟨C, c1, c2, c3⟩ := ad.compact.1 0 U h
  obtain ⟨L, le⟩ := ad.group.is_nonarchimedean C c1
  exact ⟨L, ⟨c3.of_isClosed_subset L.isClosed le, L.2, by simp⟩, le.trans c2⟩

theorem exists_std_of (de : DenseRange π) (l : Lat L₀) (h : e '' L₀ = {x | ‖x‖ ≤ 1}) : ∃ t, Std e L₀ π t := by
  choose x x1 x2 using fun j => (Set.ext_iff.1 h (Pi.single j 1)).2 (by simp [Pi.norm_single])
  have : dt e x = 1 := (congrArg Matrix.det (by ext; simp [x2, Matrix.one_eq_pi_single])).trans Matrix.det_one
  obtain ⟨t, t1, t2⟩ := exists_near ad de l x1 (by simp [this])
  exact ⟨t, l, fun x m => h.subset ⟨x, m, rfl⟩, t1, by simp [t2, this]⟩

theorem exists_std (de : DenseRange π) : ∃ L₀ t, Std e L₀ π t := by
  obtain ⟨L, l, -⟩ := exists_lat ad univ_mem
  obtain ⟨n, hn⟩ := exists_ball ad l
  have this (n : ℕ) : Lat (L.comap (nsmulAddMonoidHom (p ^ n))) := by
    show IsTest _ ((p ^ n • · : Q → Q) ⁻¹' L)
    induction n with
    | zero => simpa using l
    | succ n ih => simp only [pow_succ, mul_smul]; exact test_preimage ih ad.homeo.homeomorph
  refine ⟨_, exists_std_of ad de (lat_inf (this n) ((IsUltrametricDist.closedBall_openAddSubgroup _ one_pos).comap e ad.quot.continuous).2)
    (subset_antisymm (Set.image_subset_iff.2 fun x m => mem_closedBall_zero_iff.1 m.2) fun y m => ?_)⟩
  obtain ⟨x, x1, x2⟩ := hn ((p : ℚ_[p]) ^ n • y) (by rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) m)
  obtain ⟨x, rfl⟩ := ad.homeo.surjective.iterate n x
  simp only [smul_iterate] at x1 x2
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow] at x2
  obtain rfl := smul_right_injective _ (pow_ne n) x2
  exact ⟨x, ⟨x1, mem_closedBall_zero_iff.2 m⟩, rfl⟩

theorem Std.dvd {t₀} (st : Std e L₀ π t₀) {c : Set Q → List V → M} (h : IsTr π c) (div : Surjective fun x : N => p • x) {m : ℕ}
    (nil : ∀ b : M, p ^ m • b = 0) (v : V) {U} (u : IsTest .univ U) {ts : List N} (fix : ∀ t ∈ ts, π t +ᵥ U = U) :
    ω v ts (c U) ∈ AddSubgroup.zmultiples (ω v (.ofFn t₀) (c L₀)) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, mx⟩
  · simp [h.dist.empty]
  have o := AddSubgroup.isOpen_of_mem_nhds _ (stab_mem u)
  have l : Lat (AddAction.stabilizer Q U) := ⟨(test_preimage u (.addRight x)).1.of_isClosed_subset (AddSubgroup.isClosed_of_isOpen _ o)
    fun y m => (AddAction.mem_stabilizer_set.1 m x).2 mx, o, by simp⟩
  obtain ⟨s, hs⟩ := exists_cosets l u le_rfl
  rw [h.ω_cosets v l fix hs]
  refine nsmul_mem ?_ _
  induction ts using List.ofFnRec with | _ n t => ?_
  rw [List.forall_mem_ofFn_iff] at fix
  rcases ne_or_eq n g with ne | rfl
  · rw [ω_eq_zero v ad h div nil l ne t fix]; exact zero_mem _
  have := AddCommGroup.zmodModule nil
  let := Module.compHom M (PadicInt.toZModPow (p := p) m)
  obtain ⟨z, -, hz⟩ := period v ad h div nil st.lat st.int t₀ st.mem st.one l t fix
  exact hz ▸ ZMod.smul_mem (AddSubgroup.mem_zmultiples _) (PadicInt.toZModPow m z)
end

variable {R W Δ I Y Y₀ : Type} [CommRing R] [AddCommGroup W] [Module R W] [Module R M] [CommGroup Δ] [MulAction Δ I] [TopologicalSpace Y₀]

def hom {τ : Δ → Q} (de : IsDense p τ) : Additive Δ →+ Q := .mk' (τ ·.toMul) de.mul

theorem torus_eq (i : I) (t : Fin g → Δ) (c : List I → M) : torus (· • ·) i t c = ω i (.ofFn (Additive.ofMul ∘ t)) c := by
  rw [← Kron.EulerLocalisation.kuhn_eq]; simp only [torus, Finset.prod_map_toList]; rfl

theorem isTr {τ : Δ → Q} (de : IsDense p τ) {c : List I → Set Q → R} (h : (transSite R (· • ·) τ).IsCocycle g c) :
    IsTr (hom de) fun U s => c s U :=
  ⟨de.dense, fun U V u v d => funext fun s => h.dist s trivial U V u v d, fun U u => funext fun s => h.closed s U trivial u,
    fun t U u => funext fun s => Eq.trans ((congrArg _ (Set.image_preimage_eq U (add_left_surjective _)).symm).trans (one_mul _).symm)
      (h.sym _ ⟨t.toMul, rfl⟩ s _ trivial (test_preimage u (.addLeft (τ t.toMul))))⟩

theorem exists_period (h : IsAdic p e) [Algebra ℤ_[p] R] (nil : IsNilpotent (p : R)) {τ : Δ → Q} (de : IsDense p τ)
    {c : List I → _} (hc : (transSite R (· • ·) τ).IsCocycle g c) (l₀ : Lat L₀) (std : e '' L₀ = {x | ‖x‖ ≤ 1}) :
    ∃ r : R, ∀ (L : AddSubgroup Q) (t : Fin g → Δ), Lat L → (∀ j, τ (t j) ∈ L) → ∃ z : ℤ_[p],
      z * L.relIndex L₀ = dt e (τ ∘ t) * L₀.relIndex L ∧ ∀ i x, torus (· • ·) i t (c · ((x + ·) '' L)) = z • r := by
  obtain ⟨t₀, st⟩ := exists_std_of (π := hom de) h de.dense l₀ std
  obtain ⟨m, hm⟩ := nil
  have nil (b : R) : p ^ m • b = 0 := by simp [hm]
  let u := PadicInt.mkUnits st.one
  rcases isEmpty_or_nonempty I with _ | ⟨⟨v⟩⟩
  · refine ⟨0, fun L t l mt => ?_⟩
    obtain ⟨z, z1, -⟩ := period (c := 0) (π := hom de) (0 : Additive Δ) h ⟨de.dense, .zero, by simp, by simp⟩ de.div.2 nil l₀ st.int t₀ st.mem st.one l t mt
    exact ⟨z * u, z1, isEmptyElim⟩
  have tr := isTr de hc
  refine ⟨u⁻¹ • ω v (.ofFn t₀) (c · L₀), fun L t l mt => ?_⟩
  obtain ⟨z, z1, z2⟩ := period v h tr de.div.2 nil l₀ st.int t₀ st.mem st.one l (Additive.ofMul ∘ t) mt
  refine ⟨z * u, z1, fun i x => ?_⟩
  rw [mul_smul, ← Units.smul_def, smul_inv_smul, ← z2, torus_eq, show (x + ·) '' L = coset (x : Q ⧸ L) by
    ext y; simpa [coset] using QuotientAddGroup.eq.symm.trans eq_comm]
  exact (tr.ω_coset i l (List.forall_mem_ofFn_iff.2 mt) _).trans (ω_base i (tr.mem_Z l) (List.forall_mem_ofFn_iff.2 mt) v)

theorem glob (ba : TopologicalSpace.IsTopologicalBasis {U : Set Y₀ | IsClopen U}) (P : Set Y₀ → Prop)
    (add : ∀ U V, IsClopen U → IsClopen V → Disjoint U V → P U → P V → P (U ∪ V)) (loc : ∀ y, ∀ᶠ V in (𝓝 y).smallSets, IsClopen V → P V)
    (far : ∀ᶠ V in (cocompact Y₀).smallSets, IsClopen V → P V) : P .univ := by
  obtain ⟨C, cp, far⟩ := hasBasis_cocompact.smallSets.eventually_iff.1 far
  obtain ⟨U, u1, u2, u3⟩ : ∃ U, IsClopen U ∧ C ⊆ U ∧ ∀ V ⊆ U, IsClopen V → P V := by
    refine cp.induction_on ⟨∅, isClopen_empty, le_rfl, fun V le => far (le.trans (by simp))⟩ (fun _ _ le ⟨U, a, b, c⟩ => ⟨U, a, le.trans b, c⟩)
      (fun _ _ ⟨U, a, b, c⟩ ⟨U', a', b', c'⟩ => ⟨_, a.union a', Set.union_subset_union b b', fun V le v => ?_⟩) fun y _ => ?_
    · simpa using add _ _ (v.inter a) (v.diff a) Set.disjoint_sdiff_inter.symm (c _ (by simp) (v.inter a)) (c' _ (fun _ m => (le m.1).resolve_left m.2) (v.diff a))
    · obtain ⟨U, ⟨u1, u2⟩, u3⟩ := ba.nhds_hasBasis.smallSets.eventually_iff.1 (loc y)
      exact ⟨U, mem_nhdsWithin_of_mem_nhds (u1.2.mem_nhds u2), U, u1, le_rfl, u3⟩
  simpa using add _ _ u1 u1.compl disjoint_compl_right (u3 _ le_rfl u1) (far (Set.compl_subset_compl.2 u2) u1.compl)

variable {Φ : Sys R Δ I (Y × Q → W)} {𝒮 : Submodule R (Y → W)} {Z : Set Y} {b : Y → Y₀} {τ : Δ → Y₀ → Q} {h : Y × Q → W}

variable (R) in
@[simps] def box (U : Set Q) : (Y → W) →ₗ[R] Y × Q → W where
  toFun f z := if z.2 ∈ U then f z.1 else 0
  map_add' _ _ := by ext; simp [ite_add_zero]
  map_smul' _ _ := by ext; simp

theorem box_mem {U : Set Q} (u : IsTest .univ U) {f} (m : f ∈ 𝒮) : box R U f ∈ schwartzTensor Q 𝒮 := Submodule.subset_span ⟨f, m, U, u, rfl⟩

theorem periodic (m : h ∈ schwartzTensor Q 𝒮) : ∀ᶠ q in 𝓝 0, ∀ y x, h (y, q + x) = h (y, x) := by
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨f, -, U, u, rfl⟩ := m
    exact mem_of_superset (stab_mem u) fun q m y x => if_congr (AddAction.mem_stabilizer_set.1 m x) rfl rfl
  | zero => simp
  | add _ _ _ _ a b => filter_upwards [a, b] with q a b; simp [a, b]
  | smul _ _ _ a => filter_upwards [a] with q a; simp [a]

variable (Φ) in
def van (F : Filter Y) : Submodule R Φ.Ch := .span R {z | ∃ s, ∃ h ∈ Φ.sub s, (∀ᶠ y in F, ∀ x, h (y, x) = 0) ∧ Φ.of s h = z}

variable (k : IsAffSys p Φ 𝒮 Z b τ)

def gen (s : List I) : schwartzTensor Q 𝒮 →ₗ[R] Φ.Ch := LinOn.lm (f := Φ.of s) (k.sub s ▸ Φ.isCo_of.lin s)

def boxGenerator {U : Set Q} (u : IsTest .univ U) (s : List I) : 𝒮 →ₗ[R] Φ.Ch := gen k s ∘ₗ (box R U).restrict fun _ => box_mem u

theorem torus_boxGenerator {U : Set Q} (u : IsTest .univ U) (i : I) (t : Fin g → Δ) (f : 𝒮) :
    torus (· • ·) i t (boxGenerator k u) f = torus (· • ·) i t (Φ.of · (box R U f.1)) := Kron.map_kuhn _ _ (LinearMap.applyₗ (R := R) (M₂ := Φ.Ch) f)

theorem local_gen (ac : Φ.act = (· • ·)) (ad : IsAdic p e) {y₀ : Y₀} {F : Filter Y} (hF : Tendsto b F (𝓝 y₀)) (hZ : Z ∈ F) {t₀ : Fin g → Δ}
    (st : Std e L₀ (hom (k.dense y₀)) (Additive.ofMul ∘ t₀)) (i : I) (q : Φ.Ch →ₗ[R] M) (q1 : ∀ x, q (d x) = 0) (q2 : ∀ x ∈ van Φ F, q x = 0)
    (q3 : ∀ f, q (torus (· • ·) i t₀ (boxGenerator k st.lat) f) = 0) {z} (cl : d z = 0) : q z = 0 := by
  have v := k.valid
  have sub {s h} : h ∈ Φ.sub s ↔ h ∈ schwartzTensor Q 𝒮 := by rw [k.sub]
  have loc (s) (h h' : schwartzTensor Q 𝒮) (e : ∀ᶠ y in F, ∀ x, h.1 (y, x) = h'.1 (y, x)) : q (gen k s h) = q (gen k s h') := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    exact q2 _ (Submodule.subset_span ⟨s, _, sub.2 (h - h').2, e.mono fun y e x => sub_eq_zero.2 (e x), rfl⟩)
  have ρm (γ) {h} (m : h ∈ schwartzTensor Q 𝒮) : Φ.ρ γ h ∈ schwartzTensor Q 𝒮 := sub.1 (v.sub_act γ [] _ (sub.2 m))
  have shift (γ) {h} (m : h ∈ schwartzTensor Q 𝒮) : ∀ᶠ y in F, ∀ x, Φ.ρ γ h (y, x) = h (y, x - τ γ y₀) :=
    ((tendsto_sub_nhds_zero_iff.2 (((k.cont γ).tendsto y₀).comp hF)).eventually (periodic m)).mono fun y e x => by
      rw [k.ρ, ← e]; simp
  let B : AddSubgroup (𝒮 →ₗ[R] M) := .ofSub {φ | ∀ f f' : 𝒮, f.1 =ᶠ[F] f'.1 → φ f = φ f'} ⟨0, by simp⟩
    fun φ a ψ b f f' e => by simp [a f f' e, b f f' e]
  let ev (f : 𝒮) : B →+ M := .mk' (·.1 f) fun _ _ => rfl
  have ext {φ ψ : B} (h : ∀ f, ev f φ = ev f ψ) : φ = ψ := Subtype.ext (LinearMap.ext h)
  have this (U : Set Q) (u : IsTest .univ U) (s) : ∃ φ : B, ∀ f, ev f φ = q (Φ.of s (box R U f.1)) :=
    ⟨⟨q ∘ₗ boxGenerator k u s, fun f f' e => loc _ _ _ (e.mono fun y e x => by simp [e])⟩, fun _ => rfl⟩
  choose! c hc using this
  set π := hom (k.dense y₀)
  have tr : IsTr π c := by
    refine ⟨(k.dense y₀).dense, fun U V u w dj => funext fun s => ext fun f => ?_, fun U u => funext fun s => ext fun f => ?_,
      fun t U u => funext fun s => ext fun f => ?_⟩
    · rw [Pi.add_apply, map_add, hc _ u, hc _ w, hc _ (u.union w), ← map_add, ← (Φ.isCo_of.lin s).add _ (sub.2 (box_mem u f.2)) _ (sub.2 (box_mem w f.2))]
      congr 2; ext z
      exact congrFun (Set.indicator_union_of_disjoint dj fun _ => f.1 z.1) z.2
    · rw [D_apply, map_cob]; simp only [hc _ u]; rw [← map_cob, ← v.d_of (sub.2 (box_mem u f.2)), q1]; rfl
    · have w : IsTest .univ ((π t + ·) ⁻¹' U) := test_preimage u (.addLeft _)
      have m := box_mem w f.2
      rw [T_apply, hc _ u, hc _ w, ← v.of_act t.toMul (s := s) (sub.2 m), ac]
      exact loc _ ⟨_, box_mem u f.2⟩ ⟨_, ρm _ m⟩ ((shift t.toMul m).mono fun y e x => ((e x).trans (by simp [show π t = τ t.toMul y₀ from rfl])).symm)
  obtain ⟨m, hm⟩ := k.nil
  have nil (φ : B) : p ^ m • φ = 0 := ext fun f => by rw [map_nsmul, ← Nat.cast_smul_eq_nsmul R]; simp [hm]
  have z0 : ω i (.ofFn (Additive.ofMul ∘ t₀)) (c L₀) = 0 := ext fun f => by
    rw [map_zero, ← q3 f, torus_boxGenerator, ← torus_eq]; simp only [torus, Kron.map_kuhn, hc _ st.lat]
  obtain ⟨fr, hfr⟩ := v.exists_coord
  rw [ac] at hfr
  have tors (t : Additive Δ) (fo : IsOfFinAddOrder t) : ∃ n : ℕ, n • t = 0 ∧ ∀ φ : B, n • φ = φ := by
    obtain ⟨a, n, nd, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd fo.addOrderOf_pos.ne' p hp.1.ne_one
    have : n • t = 0 := Injective.iterate (f := fun x : Additive Δ => p • x) (k.dense y₀).div.1 a (by simp [smul_smul, ← e])
    obtain ⟨r, -, hr⟩ := Nat.exists_mul_mod_eq_of_coprime 1 (hp.1.coprime_pow_of_not_dvd (m := m) nd) (pow_ne_zero _ hp.1.ne_zero)
    exact ⟨n * r, by simp [mul_nsmul, this], fun φ => by rw [nsmul_eq_mod_nsmul _ (nil φ), hr, ← nsmul_eq_mod_nsmul _ (nil φ), one_smul]⟩
  choose β β1 β2 β3 using fun j : Finset (Additive Δ) × {L : AddSubgroup Q // Lat L} =>
    exact_of_tori (v := i) (fr := Additive.ofMul ∘ fr) hfr tors ((QuotientAddGroup.mk' j.2.1).comp π) (fun x => c (coset x))
      (fun x => ext fun f => by simp [hc _ (test_coset j.2.2 x)]) (fun x => tr.closed _ (test_coset j.2.2 x))
      (fun t x => (tr.trans _ _ (test_coset j.2.2 _)).trans (by simp [coset]))
      (fun x ts mt => by
        simpa [z0] using st.dvd ad tr (k.dense y₀).div.2 nil i (test_coset j.2.2 x) (ts := ts) fun t m => by
          have : (π t : Q ⧸ j.2.1) = 0 := mt t m
          ext; simp [Set.mem_vadd_set_iff_neg_vadd_mem, coset, this]) j.1
  let l : Filter (Finset (Additive Δ) × {L : AddSubgroup Q // Lat L}) := atTop ×ˢ comap (fun L => (L.1 : Set Q)) (𝓝 0).smallSets
  have : l.NeBot := NeBot.prod inferInstance (((hasBasis_smallSets _).comap _).neBot_iff.2 fun m =>
    let ⟨L, l, le⟩ := exists_lat ad m; ⟨⟨L, l⟩, le⟩)
  have per {h} (m : h ∈ schwartzTensor Q 𝒮) : ∀ᶠ j in l, ∀ y (x x' : Q), (x : Q ⧸ j.2.1) = x' → h (y, x) = h (y, x') :=
    (((eventually_smallSets_subset.2 (periodic m)).comap _).prod_inr _).mono fun j le y x x' e => by
      simpa using le (QuotientAddGroup.eq_iff_sub_mem.1 e) y x'
  have this (h) (m : h ∈ schwartzTensor Q 𝒮) (x) : ∃ f : 𝒮, ∀ y, f.1 y = h (y, x) := ⟨⟨_, (mem_schwartzTensor.1 m).2 x⟩, fun _ => rfl⟩
  choose! sl hs using this
  have fin {h} (m : h ∈ schwartzTensor Q 𝒮) (L : {L : AddSubgroup Q // Lat L}) : {x : Q ⧸ L.1 | sl h x.out ≠ 0}.Finite := by
    have := QuotientAddGroup.discreteTopology L.2.2
    exact ((mem_schwartzTensor.1 m).1.compact.image (QuotientAddGroup.continuous_mk (N := L.1))).finite_of_discrete.subset fun x ne =>
      ⟨x.out, subset_tsupport _ fun e => ne (Subtype.ext ((funext (hs h m _)).trans e)), x.out_eq⟩
  have supp (h) {L : AddSubgroup Q} (φ : Q ⧸ L → B) : support (fun x => ev (sl h x.out) (φ x)) ⊆ {x | sl h x.out ≠ 0} :=
    fun x ne e => ne (by simp [e, ev])
  let γ (s h) : Germ l M := ↑fun j => ∑ᶠ x, ev (sl h x.out) (β j x s)
  have co : Φ.IsCo γ := by
    refine ⟨fun h => by simp [γ, β1]; rfl, fun s => .of_comb fun r h m h' m' => congrArg Germ.ofFun (funext fun j => ?_), fun s h m n => ?_,
      fun δ s h m _ => Germ.coe_eq.2 ?_⟩ <;> rw [sub] at m
    · rw [sub] at m'
      show _ = r • ∑ᶠ x, _ + ∑ᶠ x, _
      have f1 := (fin m j.2).subset (supp h (β j · s))
      rw [smul_finsum' _ f1]
      erw [← finsum_add_distrib (f1.subset (support_const_smul_subset r _)) ((fin m' j.2).subset (supp h' _))]
      refine finsum_congr fun x => ?_
      rw [show sl (r • h + h') x.out = r • sl h x.out + sl h' x.out by ext; simp [hs, m, m', add_mem (Submodule.smul_mem _ r m) m']]
      simp [ev]
    · rw [k.null] at n
      exact congrArg Germ.ofFun (funext fun j => finsum_eq_zero_of_forall_eq_zero fun x =>
        ((β j x s).2 _ 0 (mem_of_superset hZ fun y my => (hs h m _ y).trans (n (y, _) my))).trans (map_zero _))
    · filter_upwards [per m, (eventually_ge_atTop {Additive.ofMul δ}).prod_inl _] with j pe mj
      refine (finsum_eq_of_bijective _ (AddGroup.addLeft_bijective (τ δ y₀ : Q ⧸ j.2.1)) fun x => ?_).symm
      rw [← β3 j x _ (Finset.singleton_subset_iff.1 mj), ac]
      exact (β j _ _).2 _ _ ((shift δ m).mono fun y e => by rw [hs _ m, hs _ (ρm δ m), e]; exact pe _ _ _ (by simp))
  have key (z) : Φ.desc γ (d z) = Germ.const (q z) := by
    induction z using Sys.Ch.ind with
    | add x y a b => simp only [map_add, a, b]; rfl
    | of s h m =>
      rw [co.desc_d v m]; rw [sub] at m
      refine (map_cob (Germ.coeAddHom (M := M) l) _ _).symm.trans (Germ.coe_eq.2 ((per m).mono fun j pe => ?_))
      simp only [ArtinSoluble.Z.K.cob_apply, finsum_eq_sum_of_support_subset_of_finite _ (supp h _) (fin m j.2), ArtinSoluble.Z.K.cob_sum, ← map_cob]
      have : (⟨h, m⟩ : schwartzTensor Q 𝒮) = ∑ x ∈ (fin m j.2).toFinset, ⟨_, box_mem (test_coset j.2.2 x) (sl h x.out).2⟩ := by
        ext ⟨y, x⟩
        have := (hs h m (x : Q ⧸ j.2.1).out y).trans (pe y _ x (by simp))
        by_cases z : sl h (x : Q ⧸ j.2.1).out = 0 <;> simp [coset, ← this, z]
      refine Eq.trans ?_ (congrArg (q ∘ₗ gen k s) this).symm
      rw [map_sum]
      exact Finset.sum_congr rfl fun x _ => (congrArg _ (congrFun (β2 j x) s)).trans (hc _ (test_coset j.2.2 x) _ _)
  exact Germ.const_inj.1 ((key z).symm.trans (by rw [cl, map_zero]; rfl))

theorem local_eq (ac : Φ.act = (· • ·)) (ad : IsAdic p e) {y₀ : Y₀} {t₀ : Fin g → Δ} (st : Std e L₀ (hom (k.dense y₀)) (Additive.ofMul ∘ t₀))
    (i : I) {z} (cl : d z = 0) : ∃ x, ∃ w ∈ van Φ (comap b (𝓝 y₀) ⊓ 𝓟 Z), ∃ f ∈ 𝒮, z = d x + w + torus (· • ·) i t₀ (Φ.of · (box R L₀ f)) := by
  let S := LinearMap.range Φ.D ⊔ van Φ (comap b (𝓝 y₀) ⊓ 𝓟 Z) ⊔ LinearMap.range (torus (· • ·) i t₀ (boxGenerator k st.lat))
  have ke {x} : S.mkQ x = 0 ↔ x ∈ S := Submodule.Quotient.mk_eq_zero S
  obtain ⟨_, m, _, ⟨f, rfl⟩, rfl⟩ := Submodule.mem_sup.1 <| ke.1 <| local_gen k ac ad (F := comap b (𝓝 y₀) ⊓ 𝓟 Z) (tendsto_inf_left tendsto_comap)
    (mem_inf_of_right (mem_principal_self _)) st i S.mkQ (fun x => ke.2 (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨x, rfl⟩)))
    (fun x m => ke.2 (Submodule.mem_sup_left (Submodule.mem_sup_right m))) (fun f => ke.2 (Submodule.mem_sup_right ⟨f, rfl⟩)) cl
  obtain ⟨_, ⟨x, rfl⟩, w, mw, rfl⟩ := Submodule.mem_sup.1 m
  exact ⟨x, w, mw, f, f.2, by rw [torus_boxGenerator]; rfl⟩

end ArtinAllFields.Cx.Tori
