import Gln.ArtinConjecture.AllFields.Chains.FundamentalFamily
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Ch
variable {R G Γ I J A A₀ B B₀ M : Type} [CommRing R] [Group G] [Group Γ] [AddCommGroup A] [Module R A] [AddCommGroup A₀] [Module R A₀]
  [AddCommGroup B] [Module R B] [AddCommGroup B₀] [Module R B₀] [AddCommGroup M] [Module R M]

namespace Sys
variable (Φ₀ : Sys R (G × Γ) (I × J) A₀) (Ψ₀ : Sys R Γ J B₀) (Ψ : Sys R Γ J B) (Φ : Sys R (G × Γ) (I × J) A) (μ : B → A₀ →ₗ[R] A)

abbrev cover := Φ₀.res (MonoidHom.inl G Γ)

abbrev car (s : List J) := Φ₀.cover.chainsOnVertices {i | i.2 ∈ s}

structure IsPairing : Prop where
  scalar : Φ₀.Valid
  base : Ψ.Valid
  valid : Φ.Valid
  same : Φ₀.act = Φ.act
  snd : ∀ γ i, (Φ.act γ i).2 = Ψ.act γ.2 i.2
  lin : ∀ s, s ≠ [] → LinOn (Ψ.sub s) μ
  eqv : ∀ γ s, s ≠ [] → ∀ b ∈ Ψ.sub s, ∀ r, ∀ a ∈ Φ₀.sub r, μ (Ψ.ρ γ.2 b) (Φ₀.ρ γ a) = Φ.ρ γ (μ b a)
  sub : ∀ ⦃s b r a⦄, b ∈ Ψ.sub s → r ≠ [] → (∀ i ∈ r, i.2 ∈ s) → a ∈ Φ₀.sub r → μ b a ∈ Φ.sub r
  null : ∀ ⦃s b r a⦄, b ∈ Ψ.sub s → r ≠ [] → (∀ i ∈ r, i.2 ∈ s) → a ∈ Φ₀.sub r → a ∈ Φ₀.null r ∨ b ∈ Ψ.null s → μ b a ∈ Φ.null r

def pairAt (s : List J) (b : B) : Φ₀.cover.Ch →ₗ[R] Φ.Ch := Φ₀.cover.desc fun r a => if ∀ i ∈ r, i.2 ∈ s then Φ.of r (μ b a) else 0

def pairing (F : List J → Φ₀.cover.Ch) : Ψ.Ch →ₗ[R] Φ.Ch := Ψ.desc fun s b => pairAt Φ₀ Φ μ s b (F s)

structure IsOne (o : B₀) : Prop where
  act : Ψ₀.act = Ψ.act
  inv : ∀ γ, Ψ₀.ρ γ o = o
  mem : ∀ s, ∀ b ∈ Ψ.sub s, b ≠ 0 → o ∈ Ψ₀.sub s

variable {Φ₀ Ψ₀ Ψ Φ μ} {s t : List J} {b : B} {x : Φ₀.cover.Ch} {r : List (I × J)} {a : A₀}

theorem linearMap_eq_of_mem_car (f g : Φ₀.cover.Ch →ₗ[R] M) (m : x ∈ Φ₀.car s)
    (h : ∀ r a, s ≠ [] → r ≠ [] → (∀ i ∈ r, i.2 ∈ s) → a ∈ Φ₀.sub r → f (Sys.of _ r a) = g (Sys.of _ r a)) : f x = g x := by
  refine LinearMap.eqOn_span ?_ m
  rintro _ ⟨r, a, o, rfl⟩
  by_cases n : r = []; simp [n]
  by_cases k : a ∈ Φ₀.cover.sub r
  · exact h r a (List.ne_nil_of_mem (o _ (List.head_mem n))) n o k
  · simp [of_eq_zero (.inr (.inl k))]

theorem carrier_mono (h : t ⊆ s) : Φ₀.car t ≤ Φ₀.car s := Submodule.span_mono fun _ ⟨r, a, o, e⟩ => ⟨r, a, fun i m => h (o i m), e⟩

private theorem cob_on {V : Type} {s : List V} : ∀ {f g : List V → M}, (∀ t ⊆ s, f t = g t) → cob f s = cob g s := by
  induction s with
  | nil => simp [cob]
  | cons x s ih => intro f g h; simp only [cob]; rw [h s (by simp), ih fun t m => h (x :: t) (List.cons_subset_cons _ m)]

private theorem map_cob {V : Type} (φ : M →+ A) (f : List V → M) (s) : φ (cob f s) = cob (fun t => φ (f t)) s := by
  induction s generalizing f <;> simp [cob, *]

namespace IsPairing
variable (h : IsPairing Φ₀ Ψ Φ μ)
include h

theorem of_act (hb : b ∈ Ψ.sub s) (n : r ≠ []) (o : ∀ i ∈ r, i.2 ∈ s) (ha : a ∈ Φ₀.sub r) (γ) :
    Φ.of (r.map (Φ₀.act γ)) (μ (Ψ.ρ γ.2 b) (Φ₀.ρ γ a)) = Φ.of r (μ b a) := by
  rw [h.same, h.eqv γ s (List.ne_nil_of_mem (o _ (List.head_mem n))) b hb r a ha]
  exact Φ.isCo_of.inv _ _ _ (h.sub hb n o ha) (h.valid.sub_act _ _ _ (h.sub hb n o ha))

theorem ev_of (hb : b ∈ Ψ.sub s) (o : ∀ i ∈ r, i.2 ∈ s) (ha : a ∈ Φ₀.sub r) : pairAt Φ₀ Φ μ s b (Sys.of _ r a) = Φ.of r (μ b a) := by
  refine (IsCo.desc_of (Φ := Φ₀.cover) ⟨by simp, fun r => ?_, fun r a m z => ?_, fun γ r a m _ => ?_⟩ ha).trans (if_pos o) <;> by_cases n : r = []
  · constructor <;> simp [n]
  · split_ifs with o
    · exact ⟨fun a m a' m' => by rw [map_add, (Φ.isCo_of.lin r).add _ (h.sub hb n o m) _ (h.sub hb n o m')],
        fun c a m => by rw [map_smul, (Φ.isCo_of.lin r).smul _ _ (h.sub hb n o m)]⟩
    · constructor <;> simp
  · simp [n]
  · exact ite_eq_right_iff.2 fun o => of_null (h.null hb n o m (.inl z))
  · simp [n]
  · refine if_ctx_congr ?_ (fun o => ?_) fun _ => rfl
    · rw [List.forall_mem_map]; simp only [res_act, h.same, h.snd, MonoidHom.inl_apply, h.base.act_one]
    · have := h.of_act hb n o m (γ, 1); rwa [h.base.ρ_one] at this

theorem ev_d (hb : b ∈ Ψ.sub s) (m : x ∈ Φ₀.car s) : d (pairAt Φ₀ Φ μ s b x) = pairAt Φ₀ Φ μ s b (d x) := by
  refine linearMap_eq_of_mem_car (Φ.D ∘ₗ pairAt Φ₀ Φ μ s b) (pairAt Φ₀ Φ μ s b ∘ₗ Sys.D _) m fun r a _ n o ha => ?_
  simp only [LinearMap.comp_apply, D_apply]
  rw [h.ev_of hb o ha, h.valid.d_of (h.sub hb n o ha), (h.scalar.res (.inl G Γ) fun _ _ => congrArg Prod.fst).d_of ha]
  exact (cob_on fun u l => by
    by_cases e : u = []; simp [e]
    exact (h.ev_of hb (fun i k => o i (l k)) (h.scalar.sub_anti e l ha)).symm).trans (map_cob (pairAt Φ₀ Φ μ s b).toAddMonoidHom _ _).symm

theorem ev_face (hb : b ∈ Ψ.sub s) (l : t ⊆ s) (m : x ∈ Φ₀.car t) : pairAt Φ₀ Φ μ s b x = pairAt Φ₀ Φ μ t b x :=
  linearMap_eq_of_mem_car _ _ m fun r a e _ o ha => by rw [h.ev_of hb (fun i k => l (o i k)) ha, h.ev_of (h.base.sub_anti e l hb) o ha]

theorem ev_zero (n : s ≠ []) : pairAt Φ₀ Φ μ s 0 = 0 := by
  simp only [pairAt, (h.lin s n).zero, LinearMap.zero_apply, of_zero, ite_self]
  exact hom_ext fun _ _ _ m => IsCo.desc_of ⟨by simp, fun _ => ⟨by simp, by simp⟩, by simp, by simp⟩ m

theorem ev_lin (m : x ∈ Φ₀.car s) : LinOn (Ψ.sub s) (pairAt Φ₀ Φ μ s · x) :=
  ⟨fun b hb c hc => linearMap_eq_of_mem_car _ (pairAt Φ₀ Φ μ s b + pairAt Φ₀ Φ μ s c) m fun r a e n o ha => by
    rw [LinearMap.add_apply, h.ev_of hb o ha, h.ev_of hc o ha, h.ev_of (add_mem hb hc) o ha, (h.lin s e).add _ hb _ hc]
    exact (Φ.isCo_of.lin r).add _ (h.sub hb n o ha) _ (h.sub hc n o ha),
  fun c b hb => linearMap_eq_of_mem_car _ (c • pairAt Φ₀ Φ μ s b) m fun r a e n o ha => by
    rw [LinearMap.smul_apply, h.ev_of hb o ha, h.ev_of (Submodule.smul_mem _ c hb) o ha, (h.lin s e).smul _ _ hb]
    exact (Φ.isCo_of.lin r).smul _ _ (h.sub hb n o ha)⟩

variable {τ : Representation R Γ Φ₀.cover.Ch} (hτ : ∀ γ, τ γ = Φ₀.deck _ (1, γ)) {o : B₀} (one : IsOne Ψ₀ Ψ o) {e : ℤ} {F F' : List J → B₀ → Φ₀.cover.Ch}
include hτ one

theorem isCo (hF : Ψ₀.IsLocal τ Φ₀.car e F) : Ψ.IsCo fun s b => pairAt Φ₀ Φ μ s b (F s o) := by
  have z (s) : pairAt Φ₀ Φ μ s 0 (F s o) = 0 := by by_cases n : s = []; simp [n, hF.nil]; simp [h.ev_zero n]
  have mem {s b} (hb : b ∈ Ψ.sub s) (n : b ≠ 0) := hF.mem s o (one.mem s b hb n)
  refine ⟨by simp [hF.nil], fun s => ⟨fun b hb => ?_, fun c b hb => ?_⟩, fun s b hb k => ?_, fun γ s b hb k => ?_⟩ <;>
    (by_cases n : b = 0; simp [n, z, (h.base.lin _).map_zero])
  · exact (h.ev_lin (mem hb n)).add b hb
  · exact (h.ev_lin (mem hb n)).smul c b hb
  · exact linearMap_eq_of_mem_car _ 0 (mem hb n) fun r a _ n o ha => (h.ev_of hb o ha).trans (of_null (h.null hb n o ha (.inr k)))
  have := hF.eqv γ s o (one.mem s b hb n)
  rw [one.inv, one.act] at this
  rw [this]
  refine linearMap_eq_of_mem_car (_ ∘ₗ τ γ) _ (mem hb n) fun r a _ n o ha => ?_
  rw [LinearMap.comp_apply, hτ, h.scalar.deck_of _ ⟨by rintro _ ⟨g, rfl⟩ x; exact ⟨x.1 * g * x.1⁻¹, by ext <;> simp⟩⟩,
    h.ev_of k (List.forall_mem_map.2 fun i m => by rw [h.same, h.snd]; exact List.mem_map_of_mem (o i m)) (h.scalar.sub_act _ _ _ ha)]
  exact (h.of_act hb n o ha (1, γ)).trans (h.ev_of hb o ha).symm

theorem deg (hF : Ψ₀.IsLocal τ Φ₀.car e F) : Deg e (pairing Φ₀ Ψ Φ μ (F · o)) := fun n _ => mem_of_deg _ fun s b hb l => by
  by_cases z : b = 0; simp [z]
  have m := one.mem s b hb z
  let u : ℤ → R := fun i => if i = n + e then 1 else 0
  have k := linearMap_eq_of_mem_car (pairAt Φ₀ Φ μ s b ∘ₗ Sys.scale _ u) (Φ.scale u ∘ₗ pairAt Φ₀ Φ μ s b) (hF.mem s o m) fun r a _ _ o ha => by
    simp only [LinearMap.comp_apply, h.ev_of hb o ha, scale_apply u (of_mem (s := r) (n := r.length - 1) (by simp)), map_smul]
  rw [LinearMap.comp_apply, scale_apply u (hF.deg s o m), show u _ = 1 from if_pos (by omega), one_smul, LinearMap.comp_apply] at k
  rw [pairing, (h.isCo hτ one hF).desc_of hb, k]
  induction pairAt Φ₀ Φ μ s b (F s o) using Ch.ind with
  | add x y a b => rw [map_add]; exact add_mem a b
  | of r a _ =>
    rw [scale_apply u (of_mem (n := r.length - 1) (by simp))]
    dsimp only [u]; split_ifs
    · rw [one_smul]; exact of_mem (by omega)
    · simp

theorem pairing_d (hF : Ψ₀.IsLocal τ Φ₀.car e F) (hb : b ∈ Ψ.sub s) (z : b ≠ 0) :
    pairing Φ₀ Ψ Φ μ (F · o) (d (Ψ.of s b)) = pairAt Φ₀ Φ μ s b (cob (F · o) s) := by
  refine ((h.isCo hτ one hF).desc_d h.base hb).trans ((map_cob (pairAt Φ₀ Φ μ s b).toAddMonoidHom _ _).trans (cob_on fun t l => ?_)).symm
  by_cases n : t = []; simp [n, hF.nil]
  exact h.ev_face hb l (hF.mem t o (one.mem t b (h.base.sub_anti n l hb) z))

theorem isHom (hF : Ψ₀.IsLift τ Φ₀.car e F) : IsHom e (pairing Φ₀ Ψ Φ μ (F · o)) := by
  refine ⟨h.deg hτ one hF.1, Ch.ind (fun s b hb => ?_) (by simp +contextual)⟩
  by_cases z : b = 0; simp [z]
  have m := one.mem s b hb z
  rw [h.pairing_d hτ one hF.1 hb z, pairing, (h.isCo hτ one hF.1).desc_of hb, h.ev_d hb (hF.mem s o m), hF.closed s o m]

theorem htpy (c : Ψ₀.IsCarrier τ Φ₀.car e) (hF : Ψ₀.IsLift τ Φ₀.car e F) (hF' : Ψ₀.IsLift τ Φ₀.car e F') (u : R)
    (cl : ∀ j, ∀ a ∈ Ψ₀.sub [j], Bounds (Φ₀.car [j]) e (F [j] a - u • F' [j] a)) :
    Htpy R e (pairing Φ₀ Ψ Φ μ (F · o)) ⇑(u • pairing Φ₀ Ψ Φ μ (F' · o)) := by
  have : Ψ₀.IsLift τ Φ₀.car e fun s a => u • F' s a :=
    ⟨⟨by simp [hF'.nil], fun s => ⟨fun a m b n => by rw [(hF'.lin s).add a m b n, smul_add], fun r a m => by rw [(hF'.lin s).smul r a m, smul_comm]⟩,
      fun s a m => c.isDG.smul_mem u (hF'.deg s a m), fun s a m => Submodule.smul_mem _ u (hF'.mem s a m), fun γ s a m => by simp [hF'.eqv γ s a m]⟩,
      fun s a m => by rw [d_smul, hF'.closed s a m]; exact map_cob (DistribSMul.toAddMonoidHom _ u) _ _⟩
  obtain ⟨H, hH, k⟩ := c.exists_null (hF.sub this) cl
  refine ⟨_, h.deg hτ one hH, Ch.ind (fun s b hb => ?_) fun x y a b => by simp only [map_add]; rw [add_sub_add_comm, a, b]; abel⟩
  by_cases z : b = 0; simp [z]
  have m := one.mem s b hb z
  rw [h.pairing_d hτ one hH hb z]
  simp only [pairing, LinearMap.smul_apply, (h.isCo hτ one hF.1).desc_of hb, (h.isCo hτ one hF'.1).desc_of hb, (h.isCo hτ one hH).desc_of hb]
  rw [h.ev_d hb (hH.mem s o m), ← map_add, ← k s o m, map_sub, map_smul]

end IsPairing

theorem IsPairing.ev_pull {Y W 𝒜 : Type} [AddCommGroup W] [Module R W] {Φ₀ : Sys R (G × Γ) (I × J) (Y → W)} {μ} (h : IsPairing Φ₀ Ψ Φ μ) {𝔉 : Fib G I}
    {α : G →* Equiv.Perm 𝒜} {good mv k ℓ D f} (P : 𝔉.IsPull α good Ψ₀ Φ₀ mv k ℓ) (hf : 𝔉.IsFam D α good f) {o} (ho : o ∈ Ψ₀.sub s) (hb : b ∈ Ψ.sub s) :
    pairAt Φ₀ Φ μ s b (𝔉.pull D f ℓ (Sys.of _) s (k o)) = 𝔉.pull D f ℓ (fun r a => Φ.of r (μ b a)) s (k o) :=
  (P.map_pull hf ho _ fun _ => of_zero).trans (P.pull_congr hf ho fun _ _ l _ m => h.ev_of hb (fun _ i => l (List.mem_map_of_mem i)) m)

end Sys

namespace Fib
open Sys

def tot (𝔉 : Fib G I) (act : Γ → J → J) (ρ : Representation R (G × Γ) A) (S : Submodule R A) : Sys R (G × Γ) (I × J) A :=
  ⟨fun γ => Prod.map (𝔉.act γ.1) (act γ.2), fun γ => ρ γ, fun r => if 𝔉.ok (r.map Prod.fst) then S else ⊥, fun r => if 𝔉.bd (r.map Prod.fst) then ⊤ else ⊥⟩

variable {𝔉 : Fib G I} {Ψ : Sys R Γ J B} {ρ : Representation R (G × Γ) A} {S : Submodule R A}

theorem valid_tot (v : 𝔉.Valid) (w : Ψ.Valid) (st : ∀ γ, ∀ a ∈ S, ρ γ a ∈ S) : (𝔉.tot Ψ.act ρ S).Valid :=
  Fn.valid_sys (𝔉 := (⟨fun γ => Prod.map (𝔉.act γ.1) (Ψ.act γ.2), fun r => 𝔉.ok (r.map Prod.fst), fun r => 𝔉.bd (r.map Prod.fst)⟩ : Fib (G × Γ) (I × J)))
    ⟨fun _ => Prod.ext (v.act_one _) (w.act_one _), fun _ _ _ => Prod.ext (v.act_mul ..) (w.act_mul ..),
      fun _ _ e => Prod.ext (v.free _ _ (congrArg Prod.fst e)) (w.free _ _ (congrArg Prod.snd e)),
      fun _ _ l => v.admissibleAnti₂ (List.map_subset _ l), fun _ _ l => v.bd_anti (List.map_subset _ l),
      fun γ _ k => by simpa [comp_def] using v.admissibleAct γ.1 _ k, fun γ _ k => by simpa [comp_def] using v.bd_act γ.1 _ k⟩ st

theorem isMap_tot_fst : (𝔉.tot Ψ.act ρ S).cover.IsMap (𝔉.sys (fun γ => ρ (γ, 1)) S) id Prod.fst id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => m, fun _ _ _ _ m => m⟩

theorem bounds_car_of_bounds_fibre (v : 𝔉.Valid) (w : Ψ.Valid) (st : ∀ γ, ∀ a ∈ S, ρ γ a ∈ S) {s} (ne : s ≠ []) {x e} (m : x ∈ (𝔉.tot Ψ.act ρ S).car s) (deg : x ∈ DifferentialGrading.X e)
    (cl : d x = 0) (h : ∃ y, d y = Sys.map _ (𝔉.sys (fun γ => ρ (γ, 1)) S) Prod.fst id x) : Bounds ((𝔉.tot Ψ.act ρ S).car s) e x := by
  have V := (valid_tot v w st).res (.inl G Γ) fun _ _ => congrArg Prod.fst
  have back : (𝔉.sys (fun γ => ρ (γ, 1)) S).IsMap (𝔉.tot Ψ.act ρ S).cover id (·, s.head ne) id :=
    ⟨fun _ _ => Prod.ext rfl (w.act_one _).symm, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, by simp [tot, comp_def], by simp [tot, comp_def]⟩
  obtain ⟨y, hy⟩ := h
  obtain ⟨z, hz⟩ := (isMap_tot_fst.htpy_retract back V (fun _ => rfl) fun r _ a k => by
    have l : (r.map ((·, s.head ne) ∘ Prod.fst) ++ r).map Prod.fst ⊆ r.map Prod.fst := by simp [comp_def]
    have U := Fn.valid_sys (ρ := ρ.comp (.inl G Γ)) v fun _ => st _
    exact ⟨rfl, U.sub_anti (by simp [*]) l k, (U.null_anti (by simp [*]) l ·)⟩).cycle cl
  have := (back.isHom (Fn.valid_sys (ρ := ρ.comp (.inl G Γ)) v fun _ => st _) V).comm y
  obtain ⟨y, rfl⟩ : ∃ y, d y = x := ⟨_ - z, by rw [map_sub, sub_eq_iff_eq_add]; exact this.trans (by rw [hy]; exact hz)⟩
  exact V.bounds_over (V := {i | i.2 ∈ s}) (r := fun i => (i.1, if i.2 ∈ s then i.2 else s.head ne))
    ⟨by simp [tot, w.act_one], fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, by simp [tot, comp_def], by simp [tot, comp_def]⟩
    (fun i => by split_ifs <;> simp [*]) (fun i (k : i.2 ∈ s) => by simp [k]) m deg

theorem IsFund.isCarrier {Y W 𝒜 : Type} [AddCommGroup W] [Module R W] {ρ : Representation R (G × Γ) (Y → W)} {α : G →* Equiv.Perm 𝒜} {S D good f mv ℓ}
    (h : 𝔉.IsFund D α good f) (so : IsSoft α good (ρ.comp (.inl G Γ)) mv S ℓ) (w : Ψ.Valid) (st : ∀ γ, ∀ a ∈ S, ρ γ a ∈ S)
    (pr : ∀ s, s ≠ [] → Module.Projective R (Ψ.sub s)) : ∃ τ : Representation R Γ (𝔉.tot Ψ.act ρ S).cover.Ch,
      (∀ γ, τ γ = (𝔉.tot Ψ.act ρ S).deck _ (1, γ)) ∧ Ψ.IsCarrier τ (𝔉.tot Ψ.act ρ S).car D := by
  have V := valid_tot h.valid w st
  have inj : Injective (MonoidHom.inl G Γ) := fun _ _ => congrArg Prod.fst
  have ex : (MonoidHom.inl G Γ).range = (MonoidHom.snd G Γ).ker := by ext x; simp [Prod.ext_iff, eq_comm, -MonoidHom.ker_snd]
  obtain ⟨τ, k⟩ := V.exists_deck _ _ inj ex Prod.snd_surjective
  have hτ (γ) : τ γ = _ := (k (1, γ)).1
  refine ⟨τ, hτ, w, pr, (V.res _ inj).isDifferentialGraded₂, fun γ => (k (1, γ)).2.1, fun _ _ _ => carrier_mono, fun γ s => ?_, fun s ne _ n l x m deg cl => ?_⟩
  · show (𝔉.tot Ψ.act ρ S).car s ≤ ((𝔉.tot Ψ.act ρ S).car (s.map (Ψ.act γ))).comap (τ γ)
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r, a, o, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hτ, V.deck_of _ (by rw [ex]; infer_instance)]
    exact Submodule.subset_span ⟨_, _, by exact List.forall_mem_map.2 fun i m => List.mem_map_of_mem (o i m), rfl⟩
  have H := isMap_tot_fst.isHom (V.res _ inj) (Fn.valid_sys h.valid so.stable)
  exact bounds_car_of_bounds_fibre h.valid w st ne m deg cl (h.exactAt so (n := n + 0) (by omega) _ (H.deg deg) ((H.comm x).trans (by rw [cl]; exact map_zero _)))

end ArtinAllFields.Ch.Fib
