import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.StableLatticeSupport
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Tower
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FormalGroup
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Basic
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Equivariant
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Join
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n]

def pull (K : Set (n → Af k)) : Set (n × X.Φ → ℂ) := emb X.Φ '' (X.co ⁻¹' K)

def Pair (L : Submodule ℤ (n × X.Φ → ℂ)) (W : Set (n × X.Φ → ℂ)) (U : Set (n → Af k)) : Prop :=
  tors L = X.M n ∧ ∃ c : Chart X.ι L, W = c.gen ∧ U = X.tube c

theorem subset_of_co {U U' : Set (n → Af k)} (ho : IsOpen U) (hc : IsClosed U') (h : ∀ x, X.co x ∈ U → X.co x ∈ U') : U ⊆ U' :=
  fun y hy => by_contra fun e => let ⟨x, hx⟩ := (denseRange_co X).exists_mem_open (ho.sdiff hc) ⟨y, hy, e⟩; hx.2 (h x hx.1)

theorem exists_co (t : n → Af k) {N : Set (n → Af k)} (h : N ∈ 𝓝 0) : ∃ a, X.co a - t ∈ N :=
  (denseRange_co X).mem_nhds ((continuous_sub_right t).tendsto' t 0 (sub_self t) h)

variable {X} {L L' : Submodule ℤ (n × X.Φ → ℂ)} {W W' : Set (n × X.Φ → ℂ)} {U U' : Set (n → Af k)}

theorem clopen (hL : tors L = X.M n) (c : Chart X.ι L) : IsClopen (X.tube c) := CMTypeData.IsTube.isClopen ⟨L, hL, c, rfl⟩

theorem Pair.inter : Pair X L W U → Pair X L W' U' → Pair X L (W ∩ W') (U ∩ U') := by
  rintro ⟨hL, c, rfl, rfl⟩ ⟨-, c', rfl, rfl⟩
  have h := (clopen hL c).inter (clopen hL c'); have h' := clopen hL (c.mul c')
  have e (x) : X.co x ∈ X.tube c ∩ X.tube c' ↔ X.co x ∈ X.tube (c.mul c') := by simp [CMTypeData.co_mem_tube hL]
  exact ⟨hL, c.mul c', by simp, (subset_of_co X h.2 h'.1 fun x => (e x).1).antisymm (subset_of_co X h'.2 h.1 fun x => (e x).2)⟩

theorem Pair.inf (h : Pair X L W U) (h' : Pair X L' W' U') : Pair X (L ⊓ L') (W ∩ W') (U ∩ U') := by
  have e : tors (L ⊓ L') = X.M n := by rw [tors_inf, h.1, h'.1, inter_self]
  have l := h.2.choose.pol.lat.inf (h.1.trans h'.1.symm)
  have down {L₁ W U} (le : L ⊓ L' ≤ L₁) : Pair X L₁ W U → Pair X (L ⊓ L') W U := fun ⟨hL, c, h1, h2⟩ =>
    ⟨e, c.down l le, h1, by rwa [CMTypeData.tube, c.tube_down _ _ (e.trans hL.symm)]⟩
  exact (down inf_le_left h).inter (down inf_le_right h')

theorem pair_meet {I : Type} {W : I → Set (n × X.Φ → ℂ)} {U : I → Set (n → Af k)} (h : ∀ i, Pair X L (W i) (U i)) :
    ∀ s, s ≠ [] → Pair X L (meet W s) (meet U s)
  | [i], _ => by simpa using h i
  | i :: j :: s, _ => by simpa using (h i).inter (pair_meet h (j :: s) (by simp))

theorem nil_mul {T : Type} [AddCommGroup T] (ν : T →₀ ℂ) (l : T →+ ℂ) {f : T → ℂ} (h : ∃ r : ℕ, (conv (A := ℂ) ν ^ r) f = 0) :
    ∃ r : ℕ, (conv (A := ℂ) ν ^ r) (f * l) = 0 := by
  let D : Module.End ℂ (T → ℂ) := ∑ a ∈ ν.support, (ν a * l a) • LinearMap.funLeft ℂ ℂ (· - a)
  have hD : Commute (conv ν) D := by
    refine LinearMap.ext fun f => funext fun z => ?_
    simp only [Module.End.mul_apply, conv_apply, D, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
      LinearMap.funLeft_apply, Finset.smul_sum]
    rw [Finset.sum_comm]; congr! 2; rw [sub_right_comm, smul_comm]
  obtain ⟨r, h⟩ := h
  refine ⟨r + 1, ?_⟩
  induction r generalizing f with
  | zero => simp [show f = 0 from h]
  | succ r ih =>
    have : conv ν (f * ⇑l) = conv ν f * ⇑l - D f := by
      ext z; simp [conv_apply, D, Finset.sum_mul]; rw [← Finset.sum_sub_distrib]; congr! 1; ring
    rw [pow_succ, Module.End.mul_apply, this, map_sub, ih h, ← Module.End.mul_apply, (hD.pow_left _).eq, Module.End.mul_apply, h]; simp

theorem uniform {Z : Set (n → Af k)} {φ} (h : IsSchwartz Z φ) : ∀ᶠ a in 𝓝 0, ∀ x, φ (x + a) = φ x := by
  have : ∀ᶠ a in 𝓝 0, ∀ x ∈ tsupport φ, φ (x + a) = φ x := h.compact.isCompact.eventually_forall_of_forall_eventually fun x _ => by
    filter_upwards [(h.const.comp_continuous (continuous_snd.add continuous_fst)).eventually_eq (0, x),
      (h.const.comp_continuous continuous_snd).eventually_eq ((0 : n → Af k), x)] with z h1 h2
    simp_all
  filter_upwards [this, (continuous_neg.tendsto' (0 : n → Af k) 0 neg_zero).eventually this] with a h1 h2 x
  by_cases e : x ∈ tsupport φ; · exact h1 x e
  by_cases e' : x + a ∈ tsupport φ; · simpa using (h2 _ e').symm
  rw [image_eq_zero_of_notMem_tsupport e, image_eq_zero_of_notMem_tsupport e']

variable [DecidableEq n] {G : Config k n}

theorem gl_emb (γ : G.Γ) (x : n → k) : (X.gl.comp G.ρ γ).val *ᵥ emb X.Φ x = emb X.Φ ((G.ρ γ).val *ᵥ x) := by
  ext a; simp [CMTypeData.gl, emb, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

theorem co_ad (γ : G.Γ) (x : n → k) : X.co ((G.ρ γ).val *ᵥ x) = G.ad γ (X.co x) := by
  funext i; simp [CMTypeData.co, Config.ad, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

namespace Frame
variable (S : Frame X G) {E : Type} [Finite E] (φ : E → (n → Af k) → ℂ)

def kill : Set ((n × X.Φ → ℂ) →₀ ℂ) :=
  {ν | ∃ (I : Type) (_ : Fintype I) (b : I → ℂ) (a : I → n → k), (∀ i, X.co (a i) ∈ S.A) ∧
    (∀ j γ x, ∑ i, b i * φ j (x - G.ad γ (X.co (a i))) = 0) ∧ ν = ∑ i, .single (emb X.Φ (a i)) (b i)}

structure Charts (K : Set (n → Af k)) where
  I : Type
  [act : MulAction G.Γ I]
  A : Atlas (X.gl.comp G.ρ) I
  U : I → Set (n → Af k)
  f : G.V →[G.Γ] I
  g : I →[G.Γ] G.V
  gf : ∀ v, g (f v) = v
  level : X.IsLevel A.L
  mem : ∀ x, emb X.Φ x ∈ A.L ↔ X.co x ∈ S.A
  pair : ∀ i, Pair X A.L (A.U i) (U i)
  tube : ∀ i, X.IsTube (U i) ∧ 0 ∈ U i ∧ Disjoint (U i) S.Z ∧ Smoothing.Stable ⟨G.w₂, G.Y, S.Λ⟩ (U i)
  smul : ∀ γ i, ∀ x ∈ U i, G.ad γ x ∈ U (γ • i)
  cover : ∃ s : Finset I, S.Zᶜ ⊆ ⋃ i ∈ s, U i
  ge : pull X K ⊆ A.Z
  le : A.Z ⊆ pull X S.Z
  kill : A.kill = S.kill φ

attribute [instance] Charts.act

variable {φ} (hφ : ∀ j, IsSchwartz S.Z (φ j) ∧ FourierSupp G.w₂ G.Y (φ j))
include hφ

theorem approx {I : Type} [Fintype I] {b : I → ℂ} {t} (h : Kills ⟨G.w₂, G.Y, S.Λ⟩ b t) {N : Set (n → Af k)} (hN : N ∈ 𝓝 0) :
    ∃ a : I → n → k, (∀ i, X.co (a i) ∈ S.A ∧ X.co (a i) - t i ∈ N) ∧ ∑ i, .single (emb X.Φ (a i)) (b i) ∈ S.kill φ := by
  obtain ⟨B, l, hB⟩ := exists_small G (inter_mem (inter_mem hN (S.lat.isOpen.mem_nhds S.A.zero_mem)) (eventually_all.2 fun j => uniform (hφ j).1))
  choose a ha using fun i => exists_co X (t i) (l.isOpen.mem_nhds B.zero_mem)
  have m (i) := (S.A.sub_mem_iff_left (S.trans _ (h.1 i))).1 (hB _ (ha i)).1.2
  refine ⟨a, fun i => ⟨m i, (hB _ (ha i)).1.1⟩, I, _, b, a, m, fun j γ x => ?_, rfl⟩
  rw [← h.sum (hφ j).2 γ x]; congr! 2 with i
  rw [← (hB _ (l.smul γ _ (ha i))).2 j]; simp [Config.ad, mulVec_sub]

theorem frac_mem {K} (D : S.Charts φ K) (j : E) (hK : ∀ x ∉ K, φ j x = 0) (e) : X.frac (φ j) e ∈ D.A.fracs := by
  obtain ⟨f, hf⟩ : ∃ f, f = Function.extend (emb X.Φ) (φ j ∘ X.co) 0 := ⟨_, rfl⟩
  have f1 (x) : f (emb X.Φ x) = φ j (X.co x) := hf ▸ X.emb_injective.extend_apply _ _ _
  have f2 (l) : (∃ x, emb X.Φ x = l) ∨ f l = 0 ∧ ∀ a, f (l + emb X.Φ a) = 0 := or_iff_not_imp_left.2 fun h => hf ▸
    ⟨Function.extend_apply' _ _ _ h, fun a => Function.extend_apply' _ _ _ fun ⟨x, e⟩ => h ⟨x - a, by simp [e]⟩⟩
  unfold CMTypeData.frac; rw [← hf]; clear hf
  obtain ⟨B, l, hB⟩ := exists_small G (uniform (hφ j).1)
  obtain ⟨L, hL, mem, -⟩ := X.exists_level B l.compact l.isOpen
  obtain ⟨m, hm, le⟩ := D.level.lat.exists_nsmul (D.level.tors.trans hL.tors.symm)
  refine Submodule.mem_inf.2 ⟨Submodule.subset_span ⟨f, m, _, _, hm, fun z a ha => ?_, fun z hz => ?_, rfl⟩, ?_⟩
  · obtain ⟨b, hb⟩ := hL.tors.le (mem_tors (le a ha))
    rw [← hb]; obtain ⟨x, rfl⟩ | h := f2 z
    · rw [← map_add, f1, f1, map_add]; exact hB _ ((mem _).1 (hb ▸ le a ha)) _
    · simp [h]
  · obtain ⟨x, rfl⟩ | h := f2 z; exacts [(f1 x).trans (hK _ fun h => hz (D.ge ⟨x, h, rfl⟩)), h.1]
  simp only [Submodule.mem_iInf, Module.End.mem_maxGenEigenspace, zero_smul, sub_zero, D.kill]
  intro ν hν
  have h0 : conv ν f = 0 := by
    obtain ⟨I, _, b, a, -, h, rfl⟩ := hν
    ext z; simp only [conv_apply, smul_eq_mul]; rw [sum_family]
    obtain ⟨x, rfl⟩ | h := f2 z
    · simp only [← map_sub, f1]; simpa using h j 1 (X.co x)
    · simp only [sub_eq_add_neg, ← map_neg, h]; simp
  let P : Submonoid ((n × X.Φ → ℂ) → ℂ) :=
    ⟨⟨{g | ∀ f, (∃ r : ℕ, (conv (A := ℂ) ν ^ r) f = 0) → ∃ r : ℕ, (conv (A := ℂ) ν ^ r) (f * g) = 0},
      fun h h' f hf => by rw [← mul_assoc]; exact h' _ (h _ hf)⟩, fun f hf => by rwa [mul_one]⟩
  obtain ⟨r, hr⟩ := P.prod_mem (t := .univ) (fun (a : n × X.Φ) _ => P.pow_mem (x := fun l => star (l a))
    (fun f => nil_mul ν (.mk' (fun l => star (l a)) (by simp))) (e a.1 (ComplexEmbedding.conjugate a.2.1))) f ⟨1, h0⟩
  have key (r : ℕ) (g q : (n × X.Φ → ℂ) → ℂ) :
      (conv (A := (n × X.Φ → ℂ) → ℂ) ν ^ r) (fun l => g l • q) = fun l => (conv (A := ℂ) ν ^ r) g l • q := by
    induction r with
    | zero => rfl
    | succ r ih => ext1 l; simp [pow_succ', ih, conv_apply, Finset.sum_smul, mul_smul]
  refine ⟨r, Eq.trans ?_ ((key r _ fun u => ∏ a, u a ^ e a.1 a.2).trans (funext fun l => smul_eq_zero_of_left (congrFun hr l) _))⟩
  congr 1; ext l u; simp [Finset.prod_mul_distrib]; ring

theorem nonempty_charts (v₀ : G.V) {K} (hK : IsCompact K) (hZ : K ⊆ S.Z) : Nonempty (S.Charts φ K) := by
  classical
  set ρ := X.gl.comp G.ρ
  obtain ⟨L, hL, mem, conn⟩ := X.exists_level S.A S.lat.compact S.lat.isOpen
  have rat {a} (ha : a ∈ L) : ∃ x, emb X.Φ x = a := hL.tors.le (mem_tors ha)
  have Ls (γ a) (ha : a ∈ L) : (ρ γ).val *ᵥ a ∈ L := by
    obtain ⟨x, rfl⟩ := rat ha; rw [gl_emb, mem, co_ad]; exact S.lat.smul _ _ ((mem _).1 ha)
  have A0 := S.lat.isOpen.mem_nhds S.A.zero_mem
  have add {x y} (hx : x ∈ S.Z) (h : y - x ∈ S.A) : y ∈ S.Z := by simpa using S.add x hx _ h
  have cl : IsClosed S.Z := ⟨isOpen_iff_mem_nhds.2 fun x hx =>
    mem_of_superset (f := 𝓝 x) ((continuous_sub_left x).tendsto' x 0 (sub_self x) A0) fun y e hy => hx (add hy e)⟩
  have z0 : X.co 0 ∉ S.Z := by rw [map_zero]; exact fun h => G.Z_zero (S.subset _ h)
  obtain ⟨Z₀, c₀, -, e₀⟩ := S.fin
  obtain ⟨B, lB, hB⟩ := exists_large G (hK.union (c₀.union S.lat.compact))
  have add' {x y} (hx : x ∈ S.Z ∩ B) (h : y - x ∈ S.A) : y ∈ S.Z ∩ B := ⟨add hx.1 h, (B.sub_mem_iff_left hx.2).1 (hB _ (.inr (.inr h)))⟩
  let Z := pull X (S.Z ∩ B)
  have Zs (γ z) : z ∈ Z → (ρ γ).val *ᵥ z ∈ Z := by
    rintro ⟨x, hx, rfl⟩; exact ⟨_, by rw [mem_preimage, co_ad]; exact ⟨S.Z_smul _ _ hx.1, lB.smul _ _ hx.2⟩, (gl_emb γ x).symm⟩
  have Z0 : 0 ∉ Z := fun ⟨x, hx, e⟩ => z0 (X.emb_injective (e.trans (map_zero _).symm) ▸ hx.1)
  obtain ⟨s, s1, s2⟩ : ∃ s : Finset (n → k), (∀ x ∈ s, X.co x ∈ S.Z) ∧ ∀ z, z ∈ Z ↔ ∃ x ∈ s, z - emb X.Φ x ∈ L := by
    choose a ha using fun t => exists_co X t A0
    obtain ⟨s, s1, s2⟩ := (lB.compact.inter_left cl).elim_nhds_subcover (fun t => (X.co (a t) - ·) ⁻¹' S.A)
      fun t _ => (S.lat.isOpen.preimage (continuous_sub_left _)).mem_nhds (ha t)
    have s1 : ∀ x ∈ s.image a, X.co x ∈ S.Z ∩ B := Finset.forall_mem_image.2 fun t ht => add' (s1 t ht) (ha t)
    refine ⟨_, fun x hx => (s1 x hx).1, fun z => ⟨?_, fun ⟨x, hx, e⟩ => ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩; obtain ⟨t, ht, e⟩ := mem_iUnion₂.1 (s2 hx)
      exact ⟨_, Finset.mem_image_of_mem a ht, by rw [← map_sub, mem, map_sub]; exact sub_mem_comm_iff.1 e⟩
    · obtain ⟨y, hy⟩ := rat e
      exact ⟨y + x, add' (s1 x hx) (by simpa [← mem, hy]), by simp [hy]⟩
  let C := {c : Chart X.ι L // 0 ∈ c.tube ∧ ∀ z ∈ Z, z ∉ c.gen}
  have ex (x z) (hx : X.co x ∉ S.Z) (hz : z ∉ Z) : ∃ c : C, emb X.Φ x ∈ c.1.tube ∧ z ∈ c.1.gen := by
    have nc (x) (hx : X.co x ∉ S.Z) : ∀ b ∈ s, ¬ X.IsConn L (x - b) := fun b hb h =>
      let ⟨a, ha, e⟩ := (conn _).1 h; hx (isFin_add S.fin (S.add _ (s1 b hb) a ha) (by rwa [map_sub, sub_sub] at e))
    obtain ⟨c, h1, h2, h3⟩ := X.exists_chart hL {0, x} s {z}
      (by simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]; exact ⟨nc 0 z0, nc x hx⟩) (by simpa [s2] using hz)
    exact ⟨⟨c, by simpa using h1 0, fun z hz h => let ⟨b, hb, e⟩ := (s2 z).1 hz; h3 b hb ((c.isAff.add_mem_iff e).1 (by simpa))⟩,
      h1 _ (by simp), h2 _ (by simp)⟩
  obtain ⟨g, hg⟩ := ArtinSoluble.Z.K.exists_frame G.free
  have mul (γ γ' z) : (ρ γ).val *ᵥ ((ρ γ').val *ᵥ z) = (ρ (γ * γ')).val *ᵥ z := by simp
  let I := Σ _ : C, G.V
  obtain ⟨c, c1, c2⟩ : ∃ c : I → Chart X.ι L, (∀ i z, z ∈ (c i).gen ↔ (ρ (g i.2)⁻¹).val *ᵥ z ∈ i.1.1.gen) ∧
      ∀ i x, X.co x ∈ X.tube (c i) ↔ (ρ (g i.2)⁻¹).val *ᵥ emb X.Φ x ∈ i.1.1.tube :=
    ⟨fun i => i.1.1.comap _ (mulVec_injective_of_isUnit (ρ (g i.2)⁻¹).isUnit) hL.lat (Ls _), fun _ _ => Iff.rfl, fun i x => by
      rw [CMTypeData.co_mem_tube hL.tors]
      exact and_congr (iff_of_true (hL.tors.ge ⟨_, rfl⟩) (hL.tors.ge ⟨_, (gl_emb _ x).symm⟩)) (by rw [← normalizedValue_comp_mulVec]; rfl)⟩
  have sm (γ : G.Γ) (i : I) : (g (γ • i).2)⁻¹ * γ = (g i.2)⁻¹ := by rw [show (γ • i).2 = γ • i.2 from rfl, hg]; group
  have miss (i z) (h : z ∈ (c i).gen) : z ∉ Z := fun hz => i.1.2.2 _ (Zs _ _ hz) ((c1 _ _).1 h)
  have cp (i) := clopen hL.tors (c i)
  have per (i x y) (hx : x ∈ X.tube (c i)) (h : y - x ∈ S.A) : y ∈ X.tube (c i) := by
    obtain ⟨x, hx, h⟩ := (denseRange_co X).exists_mem_open ((cp i).2.inter (S.lat.isOpen.preimage (continuous_sub_left y))) ⟨x, hx, h⟩
    refine subset_of_co X (S.lat.isOpen.preimage (continuous_sub_right (X.co x))) (cp i).1 (fun y h => ?_) h
    rw [CMTypeData.co_mem_tube hL.tors] at hx ⊢
    simpa using (c i).add_mem_tube hx ((mem (y - x)).2 (by simpa using h))
  refine ⟨⟨I, ⟨L, Ls, Z, ⟨s.image (emb X.Φ), Finset.forall_mem_image.2 fun x _ => hL.tors.ge ⟨x, rfl⟩, by ext; simp [s2]⟩, Z0, S.kill φ, ?_, ?_, ?_,
    fun γ i e => G.free γ i.2 (congrArg (fun i : I => i.2) e), fun i => (c i).gen, fun i => (c i).isAff,
    fun i => by rw [c1, mulVec_zero]; exact Chart.tube_subset_gen _ i.1.2.1, fun γ i z h => by rw [c1, mul, sm]; exact (c1 i z).1 h,
    (iUnion_subset miss).antisymm fun z hz => ?_⟩, fun i => X.tube (c i), ⟨fun v => ⟨(ex 0 0 z0 Z0).choose, v⟩, fun _ _ => rfl⟩,
    ⟨fun i => i.2, fun _ _ => rfl⟩, fun _ => rfl, hL, mem, fun i => ⟨hL.tors, _, rfl, rfl⟩,
    fun i => ⟨⟨L, hL.tors, _, rfl⟩, ?_, disjoint_left.2 fun x hx hz => ?_, fun x hx t ht => per i x _ hx (by simpa using S.trans t ht)⟩,
    fun γ i => subset_of_co X (cp i).2 ((cp _).1.preimage (continuous_ad G γ)) fun x h => ?_, ?_,
    image_mono fun x h => ⟨hZ h, hB _ (.inl h)⟩, image_mono fun x h => h.1, rfl⟩⟩
  · rintro _ ⟨J, _, b, a, h, -, rfl⟩ z hz; obtain ⟨i, rfl⟩ := mem_family hz; exact (mem _).2 (h i)
  · rintro γ _ ⟨J, i, b, a, h, h', rfl⟩
    refine ⟨J, i, b, fun i => (G.ρ γ).val *ᵥ a i, ?_⟩
    simp only [co_ad, ← ad_mul, Finsupp.mapDomain_finset_sum, Finsupp.mapDomain_single, gl_emb]
    exact ⟨fun i => S.lat.smul _ _ (h i), fun _ _ => h' _ _, trivial⟩
  · obtain ⟨J, _, b, t, h1, h2⟩ := exists_kills S.good
    obtain ⟨a, -, h⟩ := S.approx hφ h2 univ_mem
    exact ⟨_, h, by simpa only [Finsupp.sum, mul_one, h1] using sum_family b (fun i => emb X.Φ (a i)) fun _ => 1⟩
  · obtain ⟨d, -, h⟩ := ex 0 ((ρ (g v₀)⁻¹).val *ᵥ z) z0 fun h => hz (by have := Zs (g v₀) _ h; rw [mul] at this; simpa using this)
    exact mem_iUnion.2 ⟨⟨d, v₀⟩, (c1 _ _).2 h⟩
  · rw [← X.co.map_zero, c2, map_zero, mulVec_zero]; exact i.1.2.1
  · obtain ⟨z, z1, z2⟩ := e₀.le hz
    have z2 : z - x ∈ zeroAt X.connᶜ := mem_zeroAt.2 fun w hw => by rw [← neg_sub, map_neg, mem_zeroAt.1 z2 w hw, neg_zero]
    obtain ⟨a, ha⟩ := exists_co X z A0
    exact miss i _ ((c i).tube_subset_gen ((CMTypeData.co_mem_tube hL.tors _ a).1
      (per i z _ (by simpa using CMTypeData.IsTube.add_mem ⟨L, hL.tors, _, rfl⟩ hx z2) ha)))
      ⟨a, add' ⟨isFin_add S.fin hz z2, hB _ (.inr (.inl z1))⟩ ha, rfl⟩
  · change G.ad γ (X.co x) ∈ X.tube (c (γ • i))
    rw [← co_ad, c2, ← gl_emb, mul, sm]; exact (c2 i x).1 h
  · obtain ⟨u, hu⟩ := X.finite_subcover hL.tors c
    refine ⟨u, subset_of_co X cl.1 (isClosed_biUnion_finset fun i _ => (cp i).1) fun x hx => ?_⟩
    obtain ⟨d, h, -⟩ := ex ((G.ρ (g v₀)⁻¹).val *ᵥ x) 0 (fun h => hx (by
      have := S.Z_smul (g v₀) _ h; rwa [co_ad, ← ad_mul, mul_inv_cancel, ad_one] at this)) Z0
    rw [← gl_emb, ← c2 ⟨d, v₀⟩, CMTypeData.co_mem_tube hL.tors] at h
    simpa only [mem_iUnion, CMTypeData.co_mem_tube hL.tors] using hu.ge (mem_iUnion.2 ⟨_, h⟩)

end Frame
end ArtinSoluble.Z.K.Join
