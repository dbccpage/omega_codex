import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.HidaTheory.FiniteHomology
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.HidaTheory.IwahoriDecomposition
noncomputable section
open scoped Classical Pointwise
open Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.Cx.BorelIwasawa
variable {p N : ℕ} [Fact p.Prime] {K O C M M' M'' : Type} [Field K] [NumberField K] [CommRing O] [Field C] [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
  [AddCommGroup M''] [Module O M''] {T : Set (Pl K)} (X : Side p K) {a : GA K N}

variable (p N T O C) in
structure Dat where
  e : O →+* C
  inj : Injective e
  𝔄 : Submodule C (GA K N → C)
  fg : 𝔄.FG
  left : Left 𝔄
  ψ : standardFlagStabilizer p N T → C
  eig : ∀ α ∈ 𝔄, ∀ a (b : standardFlagStabilizer p N T), α (a * b) = ψ b * α a
  χ : standardFlagStabilizer p N T →* Oˣ
  near : ∃ V ∈ 𝓝 (1 : GA K N), ∀ b : standardFlagStabilizer p N T, part T b.1 ∈ V → ψ b = e (χ b)
  top : ∃ α ∈ 𝔄, ∀ l, Low l → α l = 1

variable (D : Dat p N O C T)

def Dat.al (l : Filter (GA K N)) : Submodule O (GA K N → O) where
  carrier := {f | ∃ α ∈ D.𝔄, ∀ᶠ a in l, D.e (f a) = α a}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  add_mem' := fun ⟨_, a, b⟩ ⟨_, a', b'⟩ => ⟨_, add_mem a a', (b.and b').mono (by simp +contextual)⟩
  smul_mem' := fun r _ ⟨_, a, b⟩ => ⟨_, D.𝔄.smul_mem (D.e r) a, b.mono (by simp +contextual)⟩

inductive LA (a : GA K N) : (GA K N → M) → Prop
  | base {f : GA K N → O} (m : M) : f ∈ D.al (𝓝 a) → LA a (f · • m)
  | add {F F'} : LA a F → LA a F' → LA a (F + F')
  | congr {F F'} : LA a F → (∀ᶠ x in 𝓝 a, F x = F' x) → LA a F'

namespace LA
variable {D} {F : GA K N → M}

theorem map (h : LA D a F) (L : GA K N → M →ₗ[O] M') (lc : ∀ m, ∀ᶠ x in 𝓝 a, L x m = L a m) : LA D a fun x => L x (F x) := by
  induction h with
  | base m h => exact (base (L a m) h).congr ((lc m).mono (by simp +contextual))
  | add _ _ x y => exact (x.add y).congr (by simp)
  | congr _ e x => exact x.congr (e.mono fun _ => congrArg _)

theorem al (h : LA D a F) (l : M →ₗ[O] O) : l ∘ F ∈ D.al (𝓝 a) := by
  induction h with
  | base m h => convert Submodule.smul_mem _ (l m) h; ext; simp [mul_comm]
  | add _ _ x y => convert Submodule.add_mem _ x y; ext; simp
  | congr _ e x => exact x.imp fun _ k => ⟨k.1, (k.2.and e).mono fun _ k => (congrArg (D.e ∘ l) k.2.symm).trans k.1⟩

theorem left {g} (h : LA D (g * a) F) : LA D a fun x => F (g * x) := by
  have t := (continuous_const_mul g).tendsto a
  induction h with
  | base m h => obtain ⟨α, x, y⟩ := h; exact base m ⟨_, D.left α x g, t.eventually y⟩
  | add _ _ x y => exact x.add y
  | congr _ e x => exact x.congr (t.eventually e)

theorem supp {ι : Type} {F : GA K N → ι →₀ O} (h : LA D a F) : ∃ s : Finset ι, ∀ᶠ x in 𝓝 a, ∀ i ∉ s, F x i = 0 := by
  induction h with
  | base m h => exact ⟨m.support, by simp +contextual⟩
  | add _ _ x y => obtain ⟨s, x⟩ := x; obtain ⟨t, y⟩ := y; exact ⟨s ∪ t, (x.and y).mono (by simp +contextual)⟩
  | congr _ e x => exact x.imp fun _ k => (k.and e).mono fun _ k => k.2 ▸ k.1

theorem radius {f : GA K N → O} (h : ∀ a, f ∈ D.al (𝓝 a)) {Y} (c : IsCompact Y) {m : GA K N × GA K N → GA K N} (cm : Continuous m) :
    ∃ V ∈ 𝓝 (1 : GA K N), ∀ y ∈ Y, ∃ α ∈ D.𝔄, ∀ u ∈ V, D.e (f (m (y, u))) = α (m (y, u)) := by
  refine c.induction_on ⟨_, univ_mem, by simp⟩ (fun _ _ le ⟨V, n, k⟩ => ⟨V, n, fun y m => k y (le m)⟩) (fun _ _ ⟨V, n, k⟩ ⟨V', n', k'⟩ => ⟨_, inter_mem n n', ?_⟩) fun y _ => ?_
  · rintro y (m | m)
    exacts [(k y m).imp fun _ k => ⟨k.1, fun u m => k.2 u m.1⟩, (k' y m).imp fun _ k => ⟨k.1, fun u m => k.2 u m.2⟩]
  · obtain ⟨α, x, e⟩ := h (m (y, 1))
    obtain ⟨U, n, V, n', k⟩ := mem_nhds_prod_iff.1 ((cm.tendsto _).eventually e)
    exact ⟨U, mem_nhdsWithin_of_mem_nhds n, V, n', fun y a => ⟨α, x, fun u b => @k (y, u) ⟨a, b⟩⟩⟩
end LA

def Dat.I (ρ : Representation O (standardFlagStabilizer p N T) M) : Submodule O (GA K N → M) where
  carrier := {F | (∀ a (b : standardFlagStabilizer p N T), F (a * b) = (D.χ b).val • ρ b⁻¹ (F a)) ∧ (∀ a, LA D a F) ∧ ∃ Y, IsCompact Y ∧ ∀ a, F a ≠ 0 → ∃ b : standardFlagStabilizer p N T, a * b ∈ Y}
  zero_mem' := ⟨by simp, fun _ => (LA.base (0 : M) (zero_mem _)).congr (by simp), ∅, by simp⟩
  add_mem' {F F'} := fun ⟨a, b, _, c, e⟩ ⟨a', b', _, c', e'⟩ => ⟨fun _ _ => by simp [a, a'], fun x => (b x).add (b' x), _, c.union c', fun x n =>
    (support_add F F' n).elim (fun n => (e x n).imp fun _ => .inl) fun n => (e' x n).imp fun _ => .inr⟩
  smul_mem' := fun r _ ⟨a, b, _, c, e⟩ => ⟨fun _ _ => by simp only [Pi.smul_apply, a, map_smul, smul_comm r], fun x => (b x).map (fun _ => r • .id) (by simp), _, c,
    fun x n => e x fun z => n (by simp [z])⟩

abbrev Dat.ps : Submodule O (GA K N → O) := D.I 1

variable {ρ : Representation O (standardFlagStabilizer p N T) M} {ρ' : Representation O (standardFlagStabilizer p N T) M'} {w : M →ₗ[O] M'}

theorem Dat.left_I : Left (D.I ρ) := fun _ ⟨a, b, _, c, e⟩ g => ⟨fun _ _ => by simp only [← mul_assoc, a], fun _ => (b _).left, _, c.image (continuous_const_mul g⁻¹),
  fun _ n => (e _ n).imp fun _ m => ⟨_, m, by simp [mul_assoc]⟩⟩

theorem Dat.mp (h : ∀ b x, w (ρ b x) = ρ' b (w x)) : IsCoefficientMap (D.I ρ) (D.I ρ') w := ⟨D.left_I, D.left_I, fun _ ⟨a, b, _, c, e⟩ =>
  ⟨fun _ _ => by simp [a, h], fun x => (b x).map (fun _ => w) (by simp), _, c, fun x n => e x fun z => n (by simp [z])⟩⟩

def Spl (w : M →ₗ[O] M') : Prop := ∃ s : M' →ₗ[O] M, ∀ x, w (s (w x)) = w x

theorem Dat.lift (sm : ∀ x, IsLocallyConstant (ρ · x)) (sm' : ∀ x, IsLocallyConstant (ρ' · x)) (h : ∀ b x, w (ρ b x) = ρ' b (w x)) (sp : Spl w) {G} (m : G ∈ D.I ρ')
    (r : ∀ a, ∃ x, w x = G a) : ∃ F ∈ D.I ρ, w ∘ F = G := by
  obtain ⟨β, c, e⟩ : ∃ β : GA K N → standardFlagStabilizer p N T, Continuous β ∧ ∀ a (b : standardFlagStabilizer p N T), β (a * b) = β a * b := by
    obtain ⟨σ, k⟩ := tower.exists_sec (H := standardFlagStabilizer p N T) isClosed_stb_coe
    exact ⟨fun a => ⟨_, k.mem a⟩, (k.cont.inv.mul continuous_id).subtype_mk _, fun a b => Subtype.ext (by simp [k.inv a b b.2, mul_assoc])⟩
  obtain ⟨s, hs⟩ := sp
  refine ⟨fun a => ρ (β a)⁻¹ (s (ρ' (β a) (G a))), ⟨fun a b => by simp [e, m.1], fun a => (m.2.1 a).map (fun a => ρ (β a)⁻¹ ∘ₗ s ∘ₗ ρ' (β a)) fun x => ?_,
    m.2.2.imp fun _ k => ⟨k.1, fun a n => k.2 a fun z => n (by simp [z])⟩⟩, funext fun a => ?_⟩
  · filter_upwards [((sm' x).comp_continuous c).eventually_eq a, ((sm (s (ρ' (β a) x))).comp_continuous c.inv).eventually_eq a] with y u v
    exact (congrArg (ρ (β y)⁻¹ ∘ s) u).trans v
  · obtain ⟨x, k⟩ := r a
    rw [comp_apply, h, ← k, ← h _ x, hs, h]; simp

variable [IsDomain O] [IsDiscreteValuationRing O]

theorem spl_of [Module.Projective O M''] {q : M' →ₗ[O] M''} (i : Injective w) (ex : Exact w q) (su : Surjective q) : Spl w ∧ Spl q := by
  obtain ⟨s, e⟩ := Module.projective_lifting_property q .id su
  have e (x) : q (s x) = x := LinearMap.congr_fun e x
  obtain ⟨r, k⟩ := factor w i (.id - s ∘ₗ q) fun x => (ex _).1 (by simp [e])
  exact ⟨⟨r, by simp [k, ex.apply_apply_eq_zero]⟩, s, fun _ => e _⟩

variable {A : Type} [CommRing A] [Algebra O A] (κ : standardFlagStabilizer p N T →* A)

variable (O M) in
def via [Module A M] [IsScalarTower O A M] : Representation O (standardFlagStabilizer p N T) M := (Algebra.lsmul O O M).toMonoidHom.comp κ

theorem Dat.devissage [IsNoetherianRing A] [Module.Free O A] (lc : IsLocallyConstant κ) (h : ∀ n, HasFiniteHomology O (X.sys (D.I (via O A κ)) ∅).Ch n) (n : ℤ)
    [Module A M] [IsScalarTower O A M] [Module.Finite A M] [Module.Projective O M] : HasFiniteHomology O (X.sys (D.I (via O M κ)) ∅).Ch n := by
  obtain ⟨k, lt⟩ := exists_nat_gt n
  induction k generalizing M n with
  | zero => exact ⟨⊥, Submodule.fg_bot, fun z m _ => ⟨0, by rw [(D.left_I.valid X).isDifferentialGraded₂.neg n lt] at m; simpa using m⟩⟩
  | succ k ih =>
  obtain ⟨r, q, su⟩ := Module.Finite.exists_fin' A M
  let i := q.ker.subtype.restrictScalars O
  have sp := spl_of (w := i) (q := q.restrictScalars O) Subtype.val_injective q.exact_subtype_ker_map su
  have : Module.Projective O q.ker := sp.1.elim fun s e => .of_split i s (LinearMap.ext fun x => Subtype.ext (e x))
  have a (b x) : i (via O _ κ b x) = via O _ κ b (i x) := rfl
  have b (b x) : q.restrictScalars O (via O _ κ b x) = via O _ κ b (q.restrictScalars O x) := q.map_smul ..
  refine (D.mp a).fin_coker X (D.mp b) Subtype.val_injective (·.2)
    (fun g m z => D.lift (fun x => lc.comp (· • x)) (fun x => lc.comp (· • x)) a sp.1 m fun a => ⟨⟨_, congrFun z a⟩, rfl⟩)
    (fun g m => D.lift (fun x => lc.comp (· • x)) (fun x => lc.comp (· • x)) b sp.2 m fun a => su _) (ih _ (by omega)) ?_
  exact fin_retract X (u := fun i : Fin r => LinearMap.proj (φ := fun _ => A) i) (w := LinearMap.single O fun _ => A) (fun _ => D.mp (by exact fun _ _ => rfl))
    (fun i => D.mp (by exact fun b x => Pi.single_smul' i (κ b) x)) Finset.univ_sum_single (h n)

end ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory
