import Gln.GaussianModel.AllRanks.Units.Reduction.EnoughSections

noncomputable section

namespace Grand.Reduce
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Maass Maass.Curve Maass.Roch

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι : Type} [Finite ι] {C : Curve Ω G P}

structure Pack (v : C.Var) where
  L : Lin
  [world : World L]
  [rich : IsRich L]
  Q : Type
  [act : MulAction G Q]
  [pts : Points G Q]
  F : C.FunctionField L Q
  ρ : v.Hom F.var (.refl G)
  const_eq {ι : Type} [Finite ι] {X : Ω.Sub ι} : v.const X → ρ.emb X = F.ext.emb X
  maps {T} : T ∈ v.frames → (HaarGroup.Level.refl G).Maps (ρ.emb ·) T v.pt (F.ext.frame T) F.var.pt

attribute [instance] Pack.world Pack.rich Pack.act Pack.pts

variable [IsRich Ω]

theorem nonempty_pack (v : C.Var) : Nonempty (Pack v) := by
  obtain ⟨L, _, _, Q, _, _, ⟨F⟩⟩ := C.exists_functionField
  have mem {T} (m : T ∈ C.frames) : F.ext.frame T ∈ F.var.frames := F.frames_eq ▸ ⟨T, m, rfl⟩
  obtain ⟨ρ, c, -, h⟩ := v.exists_hom F.var (.refl G) (y' := F.ext.pt v.base) (F.ext.emb.toPartialFieldEmb _) (fun _ _ X _ => F.const_eq ▸ F.ext.emb.range_self X)
    v.rational_base fun w => let ⟨T, m, l, o⟩ := v.wide w; ⟨T, ⟨m, o⟩, _, mem m, l, F.ext.maps m _⟩
  exact ⟨L, Q, F, ρ, c, fun m => h _ m _ (mem m.1) (F.ext.maps m.1 _)⟩

@[irreducible] def pack (v : C.Var) : Pack v := (nonempty_pack v).some

namespace Pack
variable {v : C.Var} (K : Pack v) {T T' : Frame Ω G P} {E B B' : Divisor G P} {A : Ω.Sub ι}

abbrev push (E : Divisor G P) : Divisor G K.Q := E.push K.F.ext.pt K.F.ext.injective

theorem div (E : Divisor G P) : K.F.var.Div (K.push E) := fun _ n => let ⟨x, e⟩ := Divisor.mem_range_of_push _ _ n; e ▸ K.F.rational x

theorem val_eq (a : v.field A) (y) : K.F.var.val (K.F.ext.pt y) (K.ρ.emb A) = K.F.ext.emb (v.val y A) := by
  obtain ⟨T, m, l, o⟩ := v.wide 1
  exact K.ρ.val_eq (K.F.ext.emb.toPartialFieldEmb _) (fun _ _ _ c => (K.const_eq c).symm) ⟨m, o⟩ (K.F.frames_eq ▸ ⟨T, m, rfl⟩) (by linarith) (K.maps ⟨m, o⟩)
    (K.F.ext.maps m y) a

theorem frame_eq (m : T ∈ C.frames) {U} (u : U ∈ K.F.curve.frames) (e : U.restrict K.F.ext.pt K.F.ext.injective = T.map K.F.ext.emb) : K.F.ext.frame T = U := by
  have e := (K.F.ext.restrict_frame m).trans e.symm
  refine Frame.ext (K_eq_of_orbit (x := K.F.ext.pt v.base) (K.F.ext.mem m) u fun ψ => ?_) congr(($e).width) congr(($e).unit) congr(($e).sites)
  simpa using congr(($e).K (ψ.about v.base))

variable (m : T ∈ v.frames)
include m

theorem mem : K.F.ext.frame T ∈ K.F.var.frames := K.F.frames_eq ▸ ⟨T, m.1, rfl⟩

theorem fits (l : E.mass ≤ T.width) : Fits K.F.var (K.F.ext.frame T) (K.push E) := ⟨K.mem m, K.div E, by rwa [Divisor.mass_push, K.F.ext.width_eq m.1]⟩

theorem off (a : v.dom T A) : On (K.F.ext.frame T).sitesᶜ (K.ρ.emb A) := K.F.ext.sites_eq m.1 ▸ K.ρ.emb.toPPoint.on a.1 a.2

theorem Γ_eq (a : v.dom T A) : K.F.var.Γ (K.F.ext.frame T) (K.ρ.emb A) = K.F.ext.emb (v.Γ T A) :=
  (K.ρ.Γ_eq m (K.mem m) (K.maps m) a (K.F.ext.sites_eq m.1 ▸ a.2)).trans (K.const_eq (v.const_Γ ..))

theorem frame_move (g) : K.F.ext.frame (T.move g) = (K.F.ext.frame T).move g :=
  K.frame_eq (C.move_mem m.1 g) (K.F.curve.move_mem (K.mem m).1 g) <| by
    rw [Frame.restrict_move, K.F.ext.restrict_frame m.1]; apply Frame.ext <;> simp [funext_iff]

theorem frame_sub (E) : K.F.ext.frame (T.sub E) = (K.F.ext.frame T).sub (K.push E) :=
  K.frame_eq (C.sub_mem m.1 E) (K.F.curve.sub_mem (K.mem m).1 _) <| by rw [Frame.restrict_sub, K.F.ext.restrict_frame m.1]; rfl

theorem bridge (a : v.field A) (b : Bridge v T T' E B B' A) :
    Bridge K.F.var (K.F.ext.frame T) (K.F.ext.frame T') (K.push E) (K.push B) (K.push B') (K.ρ.emb A) := by
  have w := K.F.ext.width_eq m.1; have w' := K.F.ext.width_eq b.mem.1
  have h (w) : K.F.var.h0 (K.ρ.emb A) w = v.h0 A w := by simpa using K.ρ.h0_eq a w
  refine ⟨K.mem b.mem, by rw [K.F.ext.sites_eq m.1, K.F.ext.sites_eq b.mem.1]; exact b.apart, w ▸ b.pos, by simp [w, b.mass], by simp [w, w', b.mass'], ?_,
    K.off b.mem ⟨a, b.off⟩, by simp [h, w', b.full, K.ρ.emb.rk_eq a]⟩
  rw [disjoint_iff, ← Divisor.push_add, ← Divisor.push_inf, b.free.eq_bot]; exact Divisor.push_zero ..

theorem carry_eq (a : v.field A) (b : Bridge v T T' E B B' A) (α) :
    carry (K.F.ext.frame T) (K.F.ext.frame T') (K.push B) (K.push B') α (K.F.var.Γ (K.F.ext.frame T') (K.ρ.emb A) ⊔ ((K.F.ext.frame T').K (K.push E)).pow ι) =
      K.F.ext.emb (carry T T' B B' α (v.Γ T' A ⊔ (T'.K E).pow ι)) := by
  have c : cut (K.push B) α = K.push (cut B α) := by simp [cut]
  have d := K.Γ_eq m ⟨v.field_K b.mem α, On.compl (T'.on_K _) b.apart.symm⟩
  have k := (K.maps b.mem).K α
  simp only [HaarGroup.Level.profile_refl] at k
  rw [k, v.Γ_K m b.mem b.apart.symm, K.F.var.Γ_K (K.mem m) (K.mem b.mem) (K.bridge m a b).apart.symm] at d
  rw [carry, c, d, K.Γ_eq b.mem ⟨a, b.off⟩, ← Divisor.push_add]
  simp only [K.F.ext.K_push m.1, K.F.ext.K_push b.mem.1, K.F.ext.K_zero m.1]
  simp [carry]

end Pack
end Grand.Reduce

namespace Maass.Curve.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Grand.Reduce
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι : Type} [Finite ι]
  {C : Curve Ω G P} (v : C.Var)

@[irreducible] def reduce (T : Frame Ω G P) (E : Divisor G P) (A : Ω.Sub ι) : Ω.Sub ι := let K := Grand.Reduce.pack v
  Classical.epsilon fun S => IsRed K.F.world (K.F.ext.frame T) (K.push E) (red _ (K.ρ.emb A)) (K.F.ext.emb S)

@[irreducible] def excMod (E : Divisor G P) (A B : Ω.Sub ι) : ℝ := let K := Grand.Reduce.pack v; ex (K.F.world.div (K.push E)) (K.ρ.emb A) (K.ρ.emb B)

theorem isRed_reduce {T : Frame Ω G P} {E : Divisor G P} {A : Ω.Sub ι} (m : T ∈ v.frames) (w : E.mass ≤ T.width) (a : v.dom T A) :
    letI K := Grand.Reduce.pack v; IsRed K.F.world (K.F.ext.frame T) (K.push E) (red _ (K.ρ.emb A)) (K.F.ext.emb (v.reduce T E A)) := by
  rw [reduce]; let K := Grand.Reduce.pack v
  obtain ⟨S, h⟩ := exists_isRed K.F.world (K.fits m w) (K.off m a)
  obtain ⟨X, rfl⟩ := K.F.ext.emb.range_apply.1 (K.F.const_eq ▸ h.const (K.fits m w))
  exact Classical.epsilon_spec (p := fun S => IsRed _ _ _ _ (K.F.ext.emb S)) ⟨X, h⟩

end Maass.Curve.Var
