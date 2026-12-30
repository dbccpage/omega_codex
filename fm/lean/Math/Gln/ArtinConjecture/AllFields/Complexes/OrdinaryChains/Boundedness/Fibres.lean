import Gln.ArtinConjecture.AllFields.Chains.Shapiro
import Gln.ArtinConjecture.AllFields.Chains.Corestriction
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.CompactInduction
noncomputable section
open scoped Classical Pointwise
open Function Topology
namespace ArtinAllFields.Cx.Bd
open Ch Sys
open ArtinSoluble.Z.K (map_cob cob_congr cob_sum cob_map)
variable {R Γ I Y W : Type} [CommRing R] [Group Γ] [Group Y] [AddCommGroup W] [Module R W]

theorem exists_transfer {Φ : Sys R Γ I W} (v : Φ.Valid) (H : Subgroup Γ) [Fintype (Γ ⧸ H)] : ∃ κ : Φ.Ch →ₗ[R] (Φ.res H.subtype).Ch, IsHom 0 κ ∧
    ∀ s, ∀ f ∈ Φ.sub s, κ (Φ.of s f) = ∑ c : Γ ⧸ H, (Φ.res H.subtype).of (s.map (Φ.act c.out⁻¹)) (Φ.ρ c.out⁻¹ f) := by
  have w := v.res H.subtype H.subtype_injective
  have L := (Φ.res H.subtype).isCo_of.lin
  have out (γ : Γ) (s : List I) (f) : (Φ.res H.subtype).of (s.map (Φ.act (γ : Γ ⧸ H).out⁻¹)) (Φ.ρ (γ : Γ ⧸ H).out⁻¹ f) =
      (Φ.res H.subtype).of (s.map (Φ.act γ⁻¹)) (Φ.ρ γ⁻¹ f) := by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H γ
    rw [e, mul_inv_rev, ← v.list_mul, v.ρ_mul]; exact Shapiro.of_act w h⁻¹ _ _
  have co : Φ.IsCo fun s f => ∑ c : Γ ⧸ H, (Φ.res H.subtype).of (s.map (Φ.act c.out⁻¹)) (Φ.ρ c.out⁻¹ f) := by
    refine ⟨fun _ => Finset.sum_eq_zero fun _ _ => of_nil, fun s => .of_comb fun r a ha b hb => ?_,
      fun s a _ n => Finset.sum_eq_zero fun _ _ => of_null (v.null_act _ _ _ n), fun γ s a _ _ => ?_⟩
    · rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by rw [(v.lin _).1, (v.lin _).2]; exact (L _).comb r (v.sub_act _ _ _ ha) (v.sub_act _ _ _ hb)
    · refine (Fintype.sum_bijective (γ • ·) (MulAction.bijective γ) _ _ (QuotientGroup.forall_mk.2 fun c => ?_)).symm
      rw [MulAction.Quotient.smul_mk, out, out, v.list_mul, ← v.ρ_mul, smul_eq_mul, mul_inv_rev, inv_mul_cancel_right]
  refine ⟨_, co.isHom v (fun s a _ => sum_mem fun _ _ => of_mem (by simp)) fun s _ a m => ?_, fun _ _ => co.desc_of⟩
  rw [map_sum, cob_sum]
  exact Finset.sum_congr rfl fun c _ => (w.d_of (v.sub_act _ _ _ m)).trans (cob_map ..)

variable (act : Γ → I → I) (e : Γ →* Y) (𝒮 : Submodule R (Y → W)) (Z : List I → Set Y)

def fns : Sys R Γ I (Y → W) := ⟨act, fun γ f a => f ((e γ)⁻¹ * a), fun _ => 𝒮, fun s => vanish R W (Z s)⟩

structure IsFunctionSystem : Prop where
  valid : (fns act e 𝒮 Z).Valid
  mono : ∀ ⦃t s⦄, t ⊆ s → Z t ⊆ Z s
  move : ∀ γ s, ∀ a ∈ Z (List.map (act γ) s), (e γ)⁻¹ * a ∈ Z s

variable {act e 𝒮 Z}

theorem IsFunctionSystem.res (h : IsFunctionSystem act e 𝒮 Z) (H : Subgroup Γ) : IsFunctionSystem (fun γ : H => act γ) (e.comp H.subtype) 𝒮 Z :=
  ⟨h.valid.res H.subtype H.subtype_injective, h.mono, fun γ => h.move γ⟩

theorem IsFunctionSystem.inter (h : IsFunctionSystem act e 𝒮 Z) {O : Set Y} (st : ∀ γ, ∀ a ∈ O, e γ * a ∈ O) : (fns act e 𝒮 (Z · ∩ O)).Valid :=
  { h.valid with
    null_anti := fun _ _ _ l _ z a m => z a ⟨h.mono l m.1, m.2⟩
    null_act := fun γ s _ z a m => z _ ⟨h.move γ s a m.1, map_inv e γ ▸ st _ a m.2⟩ }

variable (act e 𝒮 Z) in
theorem isMap_inter (O : Set Y) : (fns act e 𝒮 Z).IsMap (fns act e 𝒮 (Z · ∩ O)) id id id :=
  ⟨fun _ _ => rfl, fun _ _ => Corestriction₄.linOn_id, fun _ _ _ _ _ => rfl, fun _ _ _ m => m, fun _ _ _ _ z a m => z a (by simpa using m.1)⟩

theorem of_congr {s f g} (hf : f ∈ 𝒮) (hg : g ∈ 𝒮) (k : ∀ a ∈ Z s, f a = g a) : (fns act e 𝒮 Z).of s f = (fns act e 𝒮 Z).of s g := by
  rw [← sub_add_cancel f g, ((fns act e 𝒮 Z).isCo_of.lin s).add _ (𝒮.sub_mem hf hg) _ hg, add_eq_right]
  exact of_null fun a m => sub_eq_zero.2 (k a m)

theorem orbit_stable (P : Set Y) : ∀ γ, ∀ a ∈ {a | ∃ γ, e γ * a ∈ P}, e γ * a ∈ {a | ∃ γ, e γ * a ∈ P} :=
  fun γ a ⟨δ, m⟩ => ⟨δ * γ⁻¹, by simpa [mul_assoc] using m⟩

theorem IsFunctionSystem.orbit [Finite Γ] (h : IsFunctionSystem act e 𝒮 Z) {P U : Set Y} {H : Subgroup Γ} (st : ∀ γ : H, ∀ a ∈ P, e γ * a ∈ P)
    (hU : ∀ γ, ∀ a ∈ P, e γ * a ∈ U ↔ γ ∈ H) (cut : ∀ f ∈ 𝒮, U.indicator f ∈ 𝒮) {n} (ex : ExactAt ((fns act e 𝒮 (Z · ∩ P)).res H.subtype).Ch n)
    {x : (fns act e 𝒮 Z).Ch} (m : x ∈ DifferentialGrading.X n) (c : d x = 0) :
    ∃ y, x - d y ∈ Submodule.span R {x | ∃ s, ∃ f ∈ 𝒮, f ∈ vanish R W (Z s ∩ {a | ∃ γ, e γ * a ∈ P}) ∧ (fns act e 𝒮 Z).of s f = x} := by
  have := Fintype.ofFinite (Γ ⧸ H)
  have v := h.valid
  have vO := h.inter (orbit_stable (e := e) P)
  have vP : ((fns act e 𝒮 (Z · ∩ P)).res H.subtype).Valid := (h.res H).inter st
  have mO := isMap_inter act e 𝒮 Z {a | ∃ γ, e γ * a ∈ P}
  have mP : ((fns act e 𝒮 Z).res H.subtype).IsMap ((fns act e 𝒮 (Z · ∩ P)).res H.subtype) id id id :=
    isMap_inter (fun γ : H => act γ) (e.comp H.subtype) 𝒮 Z P
  have orb : ∀ a ∈ {a | ∃ γ, e γ * a ∈ P}, ∃ γ, ∃ b ∈ P, a = e γ * b := fun a ⟨γ, m⟩ => ⟨γ⁻¹, _, m, by simp⟩
  generalize {a | ∃ γ, e γ * a ∈ P} = O at *
  have L := (fns act e 𝒮 (Z · ∩ O)).isCo_of.lin
  have co : ((fns act e 𝒮 (Z · ∩ P)).res H.subtype).IsCo fun s f => (fns act e 𝒮 (Z · ∩ O)).of s (U.indicator f) := by
    refine ⟨fun _ => of_nil, fun s => .of_comb fun r f hf g hg => ?_, fun s f _ z => of_null fun a m => ?_, fun γ s f hf hg => ?_⟩
    · rw [← (L s).comb r (cut f hf) (cut g hg)]
      exact congrArg _ (funext fun a => by by_cases u : a ∈ U <;> simp [u])
    · obtain ⟨γ, b, hb, rfl⟩ := orb a m.2
      exact Set.indicator_apply_eq_zero.2 fun u => z _ ⟨m.1, st ⟨γ, (hU γ b hb).1 u⟩ b hb⟩
    · refine (of_congr (cut _ hg) (v.sub_act γ s _ (cut f hf)) fun a m => ?_).trans (Shapiro.of_act vO γ s _)
      obtain ⟨δ, b, hb, rfl⟩ := orb a m.2
      exact if_congr (by rw [← map_inv, ← mul_assoc, ← map_mul, hU _ b hb, hU _ b hb, H.mul_mem_cancel_left (H.inv_mem γ.2)]) rfl rfl
  obtain ⟨κ, hκ, κ_of⟩ := exists_transfer v H
  have hom := (mP.isHom (h.res H).valid vP).comp hκ
  obtain ⟨y, hy⟩ := ex _ (by simpa only [add_zero] using hom.deg m) ((hom.comm x).trans (by rw [c, comp_apply, map_zero, map_zero]))
  have ι_of := fun s f => co.desc_of (s := s) (a := f)
  have ι_hom := co.isHom vP (e := 0) (fun _ _ _ => of_mem (by simp)) fun s _ f m => vO.d_of (cut f m)
  generalize Sys.desc ((fns act e 𝒮 (Z · ∩ P)).res H.subtype) (fun s f => (fns act e 𝒮 (Z · ∩ O)).of s (U.indicator f)) = ι at ι_of ι_hom
  obtain ⟨z, hz⟩ : ι y ∈ LinearMap.range ((fns act e 𝒮 Z).map _ id id) :=
    Ch.ind (fun s f m => ⟨Sys.of _ s f, (mO.map_of m).trans (by simp)⟩) (fun _ _ => add_mem) (ι y)
  refine ⟨z, (mO.ker v vO).le (LinearMap.sub_mem_ker_iff.2 ?_)⟩
  rw [← (mO.isHom v vO).comm, hz, ι_hom.comm, hy, comp_apply]
  refine Ch.ind (fun s f m => ?_) (fun _ _ a b => by simp only [map_add, a, b]) x
  let g (c : Γ ⧸ H) : 𝒮 := ⟨_, v.sub_act c.out s _ (cut _ (v.sub_act c.out⁻¹ s f m))⟩
  rw [κ_of s f m, map_sum, map_sum, mO.map_of m, List.map_id]
  refine (of_congr m (∑ c, g c).2 fun a m => ?_).trans ((map_sum (L s).lm g _).trans (Finset.sum_congr rfl fun c _ => ?_))
  · obtain ⟨δ, b, hb, rfl⟩ := orb a m.2
    have (c : Γ ⧸ H) : (g c).1 (e δ * b) = if c = δ then f (e δ * b) else 0 :=
      if_congr (by rw [← map_inv, ← mul_assoc, ← map_mul, hU _ b hb, ← QuotientGroup.eq, QuotientGroup.out_eq']) (by simp [fns]) rfl
    simp [this]
  · rw [mP.map_of (v.sub_act _ _ _ m), List.map_id, id, ι_of _ _ (v.sub_act _ _ _ m), ← Shapiro.of_act vO c.out]
    exact congrArg ((fns act e 𝒮 (Z · ∩ O)).of · (g c)) ((v.list_mul c.out c.out⁻¹ s).trans (by rw [mul_inv_cancel, v.list_one])).symm

variable [TopologicalSpace Y] [IsTopologicalGroup Y] {B : Subgroup Y} {T : ℕ → Subgroup Y}

variable (B) in
def Sat (U : Set Y) : Prop := ∀ a, ∀ b ∈ B, a * b ∈ U ↔ a ∈ U

variable (𝒮 B) in
structure IsSheaf : Prop where
  smooth : ∀ f ∈ 𝒮, ∀ᶠ x in 𝓝 1, ∀ a, f (x * a) = f a
  cpt : ∀ f ∈ 𝒮, ∃ C, IsCompact C ∧ ∀ a, f a ≠ 0 → ∃ b : B, a * b ∈ C
  cut : ∀ U, IsClopen U → Sat B U → ∀ f ∈ 𝒮, U.indicator f ∈ 𝒮

theorem separate (t : Ind.Tower T) {V : Set Y} {a} (m : V ∈ 𝓝 a) (s : Sat B V) : ∃ U, IsClopen U ∧ Sat B U ∧ a ∈ U ∧ U ⊆ V := by
  obtain ⟨q, q1, -, q2, q3⟩ := t.balls B
  obtain ⟨n, hn⟩ := t.small _ ((continuous_mul_const a).tendsto' 1 a (one_mul a) m)
  refine ⟨{b | q n b = q n a}, (Ind.lc_of_smooth ((t.nhds n).mono (q2 n))).isClopen_fiber _, fun x b hb => (q3 n b hb x).congr_left, rfl, fun x hx => ?_⟩
  obtain ⟨u, hu, b, hb, rfl⟩ := (q1 n a x).1 (Eq.symm hx)
  exact (s _ b hb).2 (hn u hu)

theorem fibre_stable (a : Y) : ∀ γ : Shapiro.cosetStabilizer₂ e B a, ∀ x ∈ {x | a⁻¹ * x ∈ B}, e γ * x ∈ {x | a⁻¹ * x ∈ B} := fun γ x m => by
  simpa [mul_assoc] using B.mul_mem ((Shapiro.mem_fixer e B).1 γ.2) m

theorem IsFunctionSystem.exactAt [Finite Γ] (h : IsFunctionSystem act e 𝒮 Z) (t : Ind.Tower T) (cl : IsClosed (B : Set Y)) (sh : IsSheaf 𝒮 B)
    (hZ : ∀ s, IsClosed (Z s) ∧ Sat B (Z s)) {n}
    (ex : ∀ a : Y, ExactAt ((fns act e 𝒮 (Z · ∩ {x | a⁻¹ * x ∈ B})).res (Shapiro.cosetStabilizer₂ e B a).subtype).Ch n) : ExactAt (fns act e 𝒮 Z).Ch n := by
  let G : BooleanSubalgebra (Set Y) :=
    { carrier := {U | IsClopen U ∧ Sat B U ∧ ∀ γ a, e γ * a ∈ U ↔ a ∈ U}
      supClosed' := fun _ u _ v => ⟨u.1.union v.1, fun a b m => (u.2.1 a b m).or (v.2.1 a b m), fun γ a => (u.2.2 γ a).or (v.2.2 γ a)⟩
      infClosed' := fun _ u _ v => ⟨u.1.inter v.1, fun a b m => (u.2.1 a b m).and (v.2.1 a b m), fun γ a => (u.2.2 γ a).and (v.2.2 γ a)⟩
      compl_mem' := fun u => ⟨u.1.compl, fun a b m => (u.2.1 a b m).not, fun γ a => (u.2.2 γ a).not⟩
      bot_mem' := ⟨isClopen_empty, fun _ _ _ => .rfl, fun _ _ => .rfl⟩ }
  have mem (U : G) := sh.cut U U.2.1 U.2.2.1
  have (U : G) : ∃ k : Module.End R (fns act e 𝒮 Z).Ch, (∀ x, d (k x) = k (d x)) ∧ ∀ s, ∀ f ∈ 𝒮, k (Sys.of _ s f) = Sys.of _ s (U.1.indicator f) := by
    have : (fns act e 𝒮 Z).IsMap (fns act e 𝒮 Z) id id U.1.indicator := ⟨fun _ _ => rfl,
      fun _ _ => .of_comb fun _ _ _ _ _ => funext fun a => by by_cases u : a ∈ U.1 <;> simp [u],
      fun γ _ _ _ _ => funext fun a => if_congr (by rw [← map_inv, U.2.2.2]) rfl rfl, fun _ _ => mem U,
      fun _ _ _ _ z a m => Set.indicator_apply_eq_zero.2 fun _ => z a (by simpa using m)⟩
    exact ⟨_, (this.isHom h.valid h.valid).comm, fun s f m => (this.map_of m).trans (by simp)⟩
  choose k kd k_of using this
  intro x m c
  have loc (a : Y) : ∃ U : G, a ∈ U.1 ∧ ∃ y, d y = k U x := by
    obtain ⟨U, u1, u2, u3, u4⟩ := separate (B := B) t (V := {x | ∀ γ, γ ∉ Shapiro.cosetStabilizer₂ e B a → (e γ * a)⁻¹ * x ∉ B}) (a := a)
      (Filter.eventually_all.2 fun γ => Filter.eventually_all.2 fun n => (cl.preimage (continuous_const_mul (e γ * a)⁻¹)).compl_mem_nhds
        fun u => n ((Shapiro.mem_fixer e B).2 (by simpa [mul_assoc] using B.inv_mem u)))
      fun x b hb => by simp only [Set.mem_setOf, ← mul_assoc, B.mul_mem_cancel_right hb]
    obtain ⟨y, hy⟩ := h.orbit (U := U) (fibre_stable a) (fun γ x m => ⟨fun u => by_contra fun n => u4 u γ n (by simpa [mul_assoc] using m),
      fun u => by simpa using (u2 a _ (fibre_stable a ⟨γ, u⟩ x m)).2 u3⟩) (sh.cut U u1 u2) (ex a) m c
    suffices ∃ U : G, a ∈ U.1 ∧ ∀ V ≤ U, k V (x - d y) = 0 from
      this.imp fun U u => ⟨u.1, k U y, by rw [kd, eq_comm, ← sub_eq_zero, ← map_sub, u.2 U le_rfl]⟩
    generalize x - d y = z at hy
    induction hy using Submodule.span_induction with
    | zero => exact ⟨⊤, trivial, fun _ _ => map_zero _⟩
    | add _ _ _ _ u v =>
      obtain ⟨U, u⟩ := u
      obtain ⟨V, v⟩ := v
      exact ⟨U ⊓ V, ⟨u.1, v.1⟩, fun _ l => by rw [map_add, u.2 _ (l.trans inf_le_left), v.2 _ (l.trans inf_le_right), add_zero]⟩
    | smul _ _ _ u => exact u.imp fun _ u => ⟨u.1, fun _ l => by rw [map_smul, u.2 _ l, smul_zero]⟩
    | mem z hz =>
      obtain ⟨s, f, hf, z, rfl⟩ := hz
      have cf : IsClosed {x | ∃ b ∈ B, f (x * b) ≠ 0} := ⟨Ind.lc_of_smooth (f := fun x => ∃ b ∈ B, f (x * b) ≠ 0)
        ((sh.smooth f hf).mono fun u hu x => by simp only [mul_assoc, hu]) {q | ¬ q}⟩
      obtain ⟨V, v1, v2, v3, v4⟩ := separate (B := B) t (V := {x | ∀ γ, e γ * x ∉ Z s ∩ {x | ∃ b ∈ B, f (x * b) ≠ 0}}) (a := a)
        (Filter.eventually_all.2 fun γ => (((hZ s).1.inter cf).preimage (continuous_const_mul (e γ))).compl_mem_nhds
          fun ⟨u, b, hb, n⟩ => n (z _ ⟨((hZ s).2 _ b hb).2 u, γ⁻¹, by simpa [mul_assoc]⟩))
        fun x b hb => forall_congr' fun γ => by
          rw [← mul_assoc]
          exact (((hZ s).2 _ b hb).and ⟨fun ⟨c, hc, n⟩ => ⟨b * c, mul_mem hb hc, by rwa [← mul_assoc]⟩,
            fun ⟨c, hc, n⟩ => ⟨b⁻¹ * c, mul_mem (inv_mem hb) hc, by simpa [mul_assoc] using n⟩⟩).not
      refine ⟨⟨{x | ∃ γ, e γ * x ∈ V}, ?_, fun x b hb => exists_congr fun γ => by rw [← mul_assoc, v2 _ b hb],
        fun γ x => ⟨fun u => by simpa using orbit_stable V γ⁻¹ _ u, orbit_stable V γ x⟩⟩, ⟨1, by simpa⟩, fun V' l => ?_⟩
      · rw [Set.setOf_exists]; exact isClopen_iUnion_of_finite fun γ => v1.preimage (continuous_const_mul _)
      refine (k_of _ _ _ hf).trans (of_null fun x m => Set.indicator_apply_eq_zero.2 fun u => by_contra fun n => ?_)
      obtain ⟨γ, u⟩ := l u
      exact v4 u γ⁻¹ (by rw [map_inv, inv_mul_cancel_left]; exact ⟨m, 1, one_mem _, by rwa [mul_one]⟩)
  obtain ⟨C, cpt, hC⟩ : ∃ C, IsCompact C ∧ ∀ U : G, C ⊆ U.1 → k U x = x := Ch.ind
    (fun s f m => (sh.cpt f m).imp fun C u => ⟨u.1, fun U l => (k_of U s f m).trans (congrArg _ (Set.indicator_eq_self.2 fun a n =>
      (u.2 a n).elim fun b hb => (U.2.2.1 a b b.2).1 (l hb)))⟩)
    (fun _ _ ⟨_, u⟩ ⟨_, v⟩ => ⟨_, u.1.union v.1, fun U l => by rw [map_add, u.2 U (Set.subset_union_left.trans l), v.2 U (Set.subset_union_right.trans l)]⟩) x
  suffices ∃ U : G, C ⊆ U.1 ∧ ∃ y, d y = k U x from this.elim fun U u => hC U u.1 ▸ u.2
  refine cpt.induction_on ((loc 1).imp fun _ u => ⟨Set.empty_subset _, u.2⟩) (fun _ _ l u => u.imp fun _ u => ⟨l.trans u.1, u.2⟩) ?_
    fun a _ => (loc a).elim fun U u => ⟨U, nhdsWithin_le_nhds (U.2.1.2.mem_nhds u.1), U, le_rfl, u.2⟩
  rintro _ _ ⟨U, u, y, hy⟩ ⟨V, v, z, hz⟩
  refine ⟨U ⊔ V, Set.union_subset_union u v, y + k Uᶜ z, ?_⟩
  rw [map_add, kd, hy, hz]
  refine Ch.ind (fun s f m => ?_) (fun _ _ a b => by simp only [map_add, ← a, ← b]; abel) x
  rw [k_of _ s f m, k_of _ s f m, k_of _ s f m, k_of _ s _ (mem _ f m), ← ((fns act e 𝒮 Z).isCo_of.lin s).add _ (mem _ f m) _ (mem _ _ (mem _ f m))]
  exact congrArg _ (funext fun a => by by_cases u : a ∈ U.1 <;> by_cases v : a ∈ V.1 <;> simp [u, v])

end ArtinAllFields.Cx.Bd
