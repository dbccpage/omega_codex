import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.Pontryagin
noncomputable section
namespace ArtinSoluble.LocEuler
open Filter Topology Function
variable {G σ M X Y Ω : Type} [Group G] [AddCommGroup M] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Ω] {H : Subgroup G}

structure Act (G M : Type) [Group G] [AddCommGroup M] where
  ρ : G → M →+ M
  one : ∀ m, ρ 1 m = m
  mul : ∀ a b m, ρ (a * b) m = ρ a (ρ b m)

namespace Act
instance : CoeFun (Act G M) fun _ => G → M →+ M := ⟨Act.ρ⟩
attribute [simp] one mul
variable (ρ : Act G M)
@[simp] theorem inv_apply (g m) : ρ g⁻¹ (ρ g m) = m := by rw [← mul, inv_mul_cancel, one]
@[simp] theorem apply_inv (g m) : ρ g (ρ g⁻¹ m) = m := by rw [← mul, mul_inv_cancel, one]
def res (H : Subgroup G) : Act H M := ⟨fun h => ρ h, ρ.one, fun _ _ => ρ.mul _ _⟩
def triv (G M : Type) [Group G] [AddCommGroup M] : Act G M := ⟨fun _ => .id _, fun _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem res_apply (h : H) : ρ.res H h = ρ h := rfl
@[simp] theorem triv_apply (g m) : triv G M g m = m := rfl
def hom (α : Act G Y) : Act G (M →+ Y) :=
  ⟨fun g => .mk' (fun f => (α g).comp (f.comp (ρ g⁻¹))) fun _ _ => by ext; simp, fun _ => by ext; simp,
    fun _ _ _ => by ext; simp⟩
@[simp] theorem hom_apply (α : Act G Y) (g f m) : ρ.hom α g f m = α g (f (ρ g⁻¹ m)) := rfl
def Stable (V : AddSubgroup M) : Prop := ∀ g, ∀ m ∈ V, ρ g m ∈ V
def sub {V} (h : ρ.Stable V) : Act G V :=
  ⟨fun g => ((ρ g).comp V.subtype).codRestrict V fun m => h g m m.2, fun _ => Subtype.ext (ρ.one _),
    fun _ _ _ => Subtype.ext (ρ.mul _ _ _)⟩
def quot {V} (h : ρ.Stable V) : Act G (M ⧸ V) :=
  ⟨fun g => QuotientAddGroup.map V V (ρ g) (h g),
    QuotientAddGroup.mk_surjective.forall.2 fun m => congrArg QuotientAddGroup.mk (ρ.one m),
    fun a b => QuotientAddGroup.mk_surjective.forall.2 fun m => congrArg QuotientAddGroup.mk (ρ.mul a b m)⟩
def toEnd : G →* Module.End ℤ M := ⟨⟨fun g => (ρ g).toIntLinearMap, by ext; simp⟩, fun _ _ => by ext; simp⟩
def ker : Subgroup G := ρ.toEnd.ker
instance : ρ.ker.Normal := MonoidHom.normal_ker _
theorem mem_ker {g} : g ∈ ρ.ker ↔ ∀ m, ρ g m = m := LinearMap.ext_iff (f := ρ.toEnd g) (g := 1)
end Act

def eqv (ρ : σ → M →+ M) (α : σ → Y →+ Y) : AddSubgroup (M →+ Y) where
  carrier := {f | ∀ g m, f (ρ g m) = α g (f m)}
  zero_mem' := by simp
  add_mem' a b g m := by simp [a g m, b g m]
  neg_mem' a g m := by simp [a g m]

theorem exists_lift (κ : X →+ Y) (hκ : Injective κ) (f : M →+ Y) (h : ∀ m, ∃ x, κ x = f m) :
    ∃ F : M →+ X, ∀ m, κ (F m) = f m := by
  choose F hF using h
  exact ⟨.mk' F fun a b => hκ (by simp [hF]), hF⟩

theorem card_eqv_congr (ρ : σ → M →+ M) {α : σ → X →+ X} {β : σ → Y →+ Y} (κ : X →+ Y) (hκ : Injective κ)
    (he : ∀ g x, κ (α g x) = β g (κ x)) (h : ∀ (f : M →+ Y) m, ∃ x, κ x = f m) :
    Nat.card (eqv ρ α) = Nat.card (eqv ρ β) := by
  refine Nat.card_eq_of_bijective (fun f => ⟨κ.comp f.1, fun g m => by simp [f.2 g m, he]⟩)
    ⟨fun f g e => Subtype.ext (AddMonoidHom.ext fun m => hκ congr($e.1 m)), fun f => ?_⟩
  obtain ⟨F, hF⟩ := exists_lift κ hκ f.1 (h f.1)
  exact ⟨⟨F, fun g m => hκ (by rw [hF, he, hF, f.2])⟩, Subtype.ext (AddMonoidHom.ext hF)⟩

theorem card_exact (f : M → X) (g : X →+ Y) (hf : Injective f) (h : ∀ x, g x = 0 ↔ ∃ m, f m = x) :
    Nat.card X = Nat.card M * Nat.card g.range := by
  rw [← g.ker.card_mul_index, AddSubgroup.index_ker, ← Nat.card_range_of_injective hf]
  exact congrArg (· * _) (Nat.card_congr (Equiv.subtypeEquivRight h))

theorem sum_out [Fintype (G ⧸ H)] (F : G → M) (hF : ∀ g, ∀ h ∈ H, F (g * h) = F g) (g : G) :
    ∑ q : G ⧸ H, F (g * q.out) = ∑ q : G ⧸ H, F q.out := by
  refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun q => ?_
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H (g * q.out)
  rw [← hF _ h h.2, ← e, MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out]; rfl

theorem exists_trace [Fintype (G ⧸ H)] (ρ : Act G M) (α : Act G Y) (f : M →+ Y)
    (hf : ∀ h ∈ H, ∀ m, f (ρ h m) = α h (f m)) : ∃ F ∈ eqv ρ α, ∀ m, F m = ∑ q : G ⧸ H, α q.out (f (ρ q.out⁻¹ m)) := by
  refine ⟨∑ q : G ⧸ H, ρ.hom α q.out f, fun g m => ?_, by simp⟩
  simpa using (sum_out (H := H) (fun a => α a (f (ρ a⁻¹ (ρ g m)))) (fun a h k => by simp [← hf h k]) g).symm

def coind (τ : H → M →+ M) : AddSubgroup (G → M) where
  carrier := {f | ∀ (h : H) g, f (h * g) = τ h (f g)}
  zero_mem' := by simp
  add_mem' a b g m := by simp [a g m, b g m]
  neg_mem' a g m := by simp [a g m]

def Act.ind (τ : Act H M) : Act G (coind τ.ρ) :=
  ⟨fun g => .mk' (fun f => ⟨fun a => f.1 (a * g), fun h a => by simp only [mul_assoc, f.2 h]⟩) fun _ _ => rfl,
    fun _ => by simp, fun _ _ _ => by simp [mul_assoc]⟩

@[simp] theorem Act.ind_apply (τ : Act H M) (g f a) : (τ.ind g f).1 a = f.1 (a * g) := rfl

theorem mul_out_mem (g : G) (q : G ⧸ H) : g * q.out ∈ H ↔ q = (g⁻¹ : G) := by
  conv_rhs => rw [eq_comm, ← q.out_eq, QuotientGroup.eq, inv_inv]

def retr (H : Subgroup G) (g : G) : H := ⟨_, (mul_out_mem g _).2 rfl⟩

theorem mk_mul_inv (h : H) (g : G) : (((h * g)⁻¹ : G) : G ⧸ H) = (g⁻¹ : G) := QuotientGroup.eq.2 (by simp)

theorem retr_mul (h : H) (g : G) : retr H (h * g) = h * retr H g :=
  Subtype.ext (by simp only [retr, mk_mul_inv, Subgroup.coe_mul, mul_assoc])

def coindEquiv (τ : Act H M) : coind τ.ρ ≃ (G ⧸ H → M) where
  toFun f q := f.1 q.out⁻¹
  invFun F := ⟨fun g => τ (retr H g) (F (g⁻¹ : G)), fun h g => by simp only [retr_mul, mk_mul_inv, τ.mul]⟩
  left_inv f := by ext g; exact (f.2 _ _).symm.trans (by simp [retr])
  right_inv F := by ext q; simp [show retr H q.out⁻¹ = 1 by simp [retr]]

theorem card_coind [H.FiniteIndex] (τ : Act H M) : Nat.card (coind τ.ρ) = Nat.card M ^ H.index := by
  rw [Nat.card_congr (coindEquiv τ), Nat.card_fun]; rfl

theorem card_eqv_ind [H.FiniteIndex] (τ : Act H M) (α : Act G Ω) :
    Nat.card (eqv τ.ind α) = Nat.card (eqv τ (α.res H)) := by
  classical
  have := Fintype.ofFinite (G ⧸ H)
  obtain ⟨δ, hδ⟩ : ∃ δ : M →+ coind τ.ρ, ∀ m g, (δ m).1 g = if h : g ∈ H then τ ⟨g, h⟩ m else 0 := by
    refine ⟨.mk' (fun m => ⟨fun g => if h : g ∈ H then τ ⟨g, h⟩ m else 0, fun h g => ?_⟩) fun a b => ?_, fun _ _ => rfl⟩
    · by_cases k : g ∈ H <;> simp [k, H.mul_mem_cancel_left h.2]
      exact τ.mul h ⟨g, k⟩ m
    · ext g; by_cases k : g ∈ H <;> simp [k]
  have e (h : H) (m) : δ (τ h m) = τ.ind h (δ m) := by
    ext g
    by_cases k : g ∈ H <;> simp [hδ, k, H.mul_mem_cancel_right h.2]
    exact (τ.mul ⟨g, k⟩ h m).symm
  have s (x : coind τ.ρ) : x = ∑ q : G ⧸ H, τ.ind q.out (δ (x.1 q.out⁻¹)) := by
    ext g
    simp [hδ, ← x.2 _ _, mul_out_mem]
  refine Nat.card_eq_of_bijective (fun F => ⟨F.1.comp δ, fun h m => by simp [e, F.2 _ _]⟩) ⟨fun F F' h => ?_, fun y => ?_⟩
  · ext1; ext1 x
    have (m : M) : F.1 (δ m) = F'.1 (δ m) := congr($h.1 m)
    rw [s x]; simp only [map_sum, F.2 _ _, F'.2 _ _, this]
  · obtain ⟨F, hF, k⟩ := exists_trace (H := H) τ.ind α (.mk' (fun x => y.1 (x.1 1)) (by simp)) fun h k x => by
      simpa [y.2 _ _] using congrArg y.1 (x.2 ⟨h, k⟩ 1)
    refine ⟨⟨F, hF⟩, Subtype.ext (AddMonoidHom.ext fun m => ?_)⟩
    have o (q : G ⧸ H) : q.out ∈ H ↔ q = (1 : G) := by simpa using mul_out_mem 1 q
    refine (k _).trans ((Finset.sum_eq_single ((1 : G) : G ⧸ H) (fun q _ h => ?_) (by simp)).trans ?_)
    · simp [hδ, o, h]
    · simp [hδ, o, y.2 _ _]

structure UnitData (p : ℕ) (β : σ → M →+ M) (r : σ → Y →+ Y) (U : AddSubgroup M) (ϖ : M) (lg : M → Y) : Prop where
  stable : ∀ g, ∀ u ∈ U, β g u ∈ U
  equiv : ∀ g, ∀ u ∈ U, lg (β g u) = r g (lg u)
  add : ∀ u ∈ U, ∀ v ∈ U, lg (u + v) = lg u + lg v
  surj : ∀ x, ∃ u ∈ U, lg u = x
  ker : ∀ u ∈ U, lg u = 0 → ∃ w ∈ U, p • w = u
  free : ∀ u ∈ U, p • u = 0 → u = 0
  fixed : ∀ g, β g ϖ = ϖ
  indep : ∀ n : ℤ, n • ϖ ∈ U → n = 0
  finite : ∃ t : Set M, t.Finite ∧ ∀ b, ∃ y ∈ t, ∃ n : ℤ, b - n • ϖ - y ∈ U

def reg (Y : Type) [AddCommGroup Y] (g : G) : (G → Y) →+ G → Y := .mk' (fun f x => f (g⁻¹ * x)) fun _ _ => rfl

def Act.units (G L : Type) [Group G] [Field L] [MulSemiringAction G L] : Act G (Additive Lˣ) :=
  ⟨fun g => (Units.map (MulDistribMulAction.toMonoidHom L g)).toAdditive, fun x => Units.ext (one_smul G (x.toMul : L)),
    fun a b x => Units.ext (mul_smul a b (x.toMul : L))⟩

@[simp] theorem Act.units_apply {L : Type} [Field L] [MulSemiringAction G L] (g x) :
    ((Act.units G L g x).toMul : L) = g • (x.toMul : L) := rfl

theorem card_hom_zmod [Finite M] {n : ℕ} [NeZero n] (h : ∀ m : M, n • m = 0) : Nat.card (M →+ ZMod n) = Nat.card M := by
  have := DFunLike.finite (M →+ ZMod n)
  have := DFunLike.finite ((M →+ ZMod n) →+ ZMod n)
  exact le_antisymm PoitouTate₃.card_hom_le ((Nat.card_le_card_of_injective (AddMonoidHom.eval (M := M) (N := ZMod n))
    ((injective_iff_map_eq_zero _).2 fun m e => PoitouTate₃.eq_zero_of_hom h m fun f => congr($e f))).trans PoitouTate₃.card_hom_le)

variable [TopologicalSpace G]

def Z (ρ : Act G M) : AddSubgroup (G → M) where
  carrier := {c | (∀ a b, c (a * b) = c a + ρ a (c b)) ∧ ∀ᶠ g in 𝓝 1, c g = 0}
  zero_mem' := by simp
  add_mem' x y := ⟨fun a b => by simp only [Pi.add_apply, x.1, y.1, map_add]; abel, by
    filter_upwards [x.2, y.2] with g a b; simp [a, b]⟩
  neg_mem' x := ⟨fun a b => by simp only [Pi.neg_apply, x.1, map_neg]; abel, by simpa using x.2⟩

theorem Z.one {ρ : Act G M} (c : Z ρ) : c.1 1 = 0 := c.2.2.self_of_nhds
theorem Z.mul {ρ : Act G M} (c : Z ρ) (a b) : c.1 (a * b) = c.1 a + ρ a (c.1 b) := c.2.1 a b

def Act.IsSmoothAction (ρ : Act G M) : Prop := ∀ᶠ g in 𝓝 1, ∀ m, ρ g m = m

def Act.IsSmoothAction.d {ρ : Act G M} (h : ρ.IsSmoothAction) : M →+ Z ρ :=
  .mk' (fun m => ⟨fun g => ρ g m - m, by simp, h.mono fun g k => by simp [k]⟩) fun a b => by
    ext g; simp [add_sub_add_comm]

@[simp] theorem Act.IsSmoothAction.d_apply {ρ : Act G M} (h : ρ.IsSmoothAction) (m g) : (h.d m).1 g = ρ g m - m := rfl

def psi (α : Act G Ω) (ρ : Act G M) : ℚ := Nat.card (Z ρ) / Nat.card M / Nat.card (eqv ρ α)

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

theorem exists_normal {P : G → Prop} (h : ∀ᶠ g in 𝓝 1, P g) : ∃ N : OpenNormalSubgroup G, ∀ g ∈ N.toSubgroup, P g := by
  obtain ⟨s, a, b, c⟩ := eventually_nhds_iff.1 h
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one b c
  exact ⟨N, fun g k => a g (hN k)⟩

omit [TotallyDisconnectedSpace G] in
theorem finiteIndex (hH : IsOpen (H : Set G)) : H.FiniteIndex :=
  have := H.quotient_finite_of_isOpen hH
  H.finiteIndex_of_finite_quotient

theorem ev_swap (hH : IsOpen (H : Set G)) {P : H → Prop} (h : ∀ᶠ g in 𝓝 1, P g) :
    ∀ᶠ n : G in 𝓝 1, ∀ a, ∃ h, P h ∧ a * n = h * a := by
  obtain ⟨N, hN⟩ := exists_normal (P := fun g : G => ∃ h : H, P h ∧ h = g) (hH.isOpenMap_subtype_val.image_mem_nhds h)
  filter_upwards [N.mem_nhds_one] with n hn a
  obtain ⟨h, k, e⟩ := hN _ (N.isNormal'.conj_mem n hn a)
  exact ⟨h, k, by simp [e]⟩

theorem Act.IsSmoothAction.ind {τ : Act H M} (s : τ.IsSmoothAction) (hH : IsOpen (H : Set G)) : τ.ind.IsSmoothAction :=
  (ev_swap hH s).mono fun n hn f => by
    ext a
    obtain ⟨h, k, e⟩ := hn a
    rw [Act.ind_apply, e, f.2, k]

theorem card_Z_ind {τ : Act H M} (s : τ.IsSmoothAction) (hH : IsOpen (H : Set G)) :
    Nat.card (Z τ.ind) * Nat.card M = Nat.card (coind τ.ρ) * Nat.card (Z τ) := by
  have e1 (x : coind τ.ρ) (h : H) : x.1 h = τ h (x.1 1) := by simpa using x.2 h 1
  let r : Z τ.ind →+ Z τ := .mk' (fun C => ⟨fun h => (C.1 h).1 1, fun a b => by simp [Z.mul, e1],
    ((continuous_subtype_val.tendsto (1 : H)).eventually C.2.2).mono fun h k => by simp [k]⟩) fun _ _ => rfl
  have hr (C m h) : (r.coprod (-s.d) (C, m)).1 h = (C.1 h).1 1 - (τ h m - m) := (sub_eq_add_neg _ _).symm
  rw [← Nat.card_prod, card_exact (fun x : coind τ.ρ => ((s.ind hH).d x, x.1 1)) (r.coprod (-s.d)),
    AddMonoidHom.range_eq_top.2, AddSubgroup.card_top]
  · intro c
    obtain ⟨u, hu⟩ : ∃ u : G → M, ∀ (h : H) g, u (h * g) = c.1 h + τ h (u g) :=
      ⟨fun g => c.1 (retr H g), fun h g => by simp only [retr_mul, Z.mul]⟩
    refine ⟨(⟨fun g => ⟨fun a => u (a * g) - u a, fun h a => by simp [mul_assoc, hu]⟩, fun a b => ?_, ?_⟩, u 1), ?_⟩
    · ext g; simp [mul_assoc]
    · filter_upwards [ev_swap hH (c.2.2.and s)] with n hn
      ext a
      obtain ⟨h, k, e⟩ := hn a
      simp [e, hu, k.1, k.2]
    · ext h
      have := hu h 1
      rw [mul_one] at this
      rw [hr]; simp [this]
  · intro x y h
    ext g
    have a : x.1 1 = y.1 1 := congr($h.2)
    simpa [a] using congr(($h.1.1 g).1 1)
  · rintro ⟨C, m⟩
    constructor
    · intro k
      have (h : H) : (C.1 h).1 1 = τ h m - m := by rw [← sub_eq_zero, ← hr, k]; rfl
      refine ⟨⟨fun g => (C.1 g).1 1 + m, fun h g => ?_⟩, Prod.ext ?_ (by simp [Z.one])⟩
      · simp [Z.mul, this, e1]; abel
      · ext g a; simp [Z.mul]
    · rintro ⟨x, e⟩
      ext h; rw [← e, hr]; simp [e1]

theorem psi_ind [Finite M] {τ : Act H M} (s : τ.IsSmoothAction) (hH : IsOpen (H : Set G)) (α : Act G Ω) :
    psi α τ.ind = psi (α.res H) τ := by
  have := finiteIndex hH
  have := Finite.of_equiv _ (coindEquiv τ).symm
  rw [psi, psi, card_eqv_ind]
  congr 1
  rw [div_eq_div_iff (mod_cast Nat.card_pos.ne') (mod_cast Nat.card_pos.ne')]
  exact_mod_cast (card_Z_ind s hH).trans (mul_comm _ _)

end ArtinSoluble.LocEuler
