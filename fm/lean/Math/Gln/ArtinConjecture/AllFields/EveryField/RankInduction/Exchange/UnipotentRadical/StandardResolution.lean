import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.SmoothModuleDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.BruhatCochains.StandardResolution
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
open CategoryTheory Topology Filter Sh
open _root_.ArtinAllFields.Cx.StandardResolution₂ (LC con con_mem)
open ArtinSoluble.Z.K (cob cob_map map_cob)
variable {R G M N P : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup P] [Module R P]

structure Red (I : Ideal R) (g : M →ₗ[R] N) : Prop where
  surj : Function.Surjective g
  ker : LinearMap.ker g = I • ⊤

def Contr (f : M →ₗ[R] N) (g : N →ₗ[R] P) : Prop := ∃ (s : N →ₗ[R] M) (t : P →ₗ[R] N), ∀ x, f (s x) + t (g x) = x

variable (V : Rep.{0} R G) {W : Rep.{0} R G} (k : ℕ)

structure IsStd (c : List G → V) : Prop where
  len : ∀ s, s.length ≠ k → c s = 0
  lc : LC c
  sm : ∀ᶠ g in 𝓝 1, ∀ s : List G, c (s.map (g * ·)) = V.ρ g (c s)

def stdSub : Submodule R (List G → V) where
  carrier := {c | IsStd V k c}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => .const 0, by simp⟩
  add_mem' a b := ⟨fun s l => by simp [a.len s l, b.len s l], fun Y _ l => (a.lc Y l).add (b.lc Y l), (a.sm.and b.sm).mono fun _ h => by simp [h.1, h.2]⟩
  smul_mem' r _ a := ⟨fun s l => by simp [a.len s l], fun Y _ l => (a.lc Y l).comp (r • ·), a.sm.mono fun _ h => by simp [h]⟩

variable {V k} in
theorem IsStd.move {c} (h : IsStd V k c) (x : G) : IsStd V k fun s => V.ρ x (c (s.map (x⁻¹ * ·))) where
  len s l := by rw [h.len _ (by simpa), map_zero]
  lc Y _ l := by simpa [Function.comp_def] using (h.lc Y (l.map (.const Y x⁻¹ * ·))).comp (V.ρ x)
  sm := by
    have t : Tendsto (x⁻¹ * · * x) (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact (t.eventually h.sm).mono fun g e s => by simpa [mul_assoc, Function.comp_def] using congrArg (V.ρ x) (e (s.map (x⁻¹ * ·)))

def stdRho : Representation R G (stdSub V k) where
  toFun x := ((V.ρ x).compLeft _ ∘ₗ LinearMap.funLeft R V (List.map (x⁻¹ * ·))).restrict fun _ h => IsStd.move h x
  map_one' := LinearMap.ext fun c => Subtype.ext <| funext fun s => show V.ρ 1 (c.1 (s.map (1⁻¹ * ·))) = c.1 s by simp
  map_mul' x y := LinearMap.ext fun c => Subtype.ext <| funext fun s =>
    show V.ρ (x * y) (c.1 (s.map ((x * y)⁻¹ * ·))) = V.ρ x (V.ρ y (c.1 ((s.map (x⁻¹ * ·)).map (y⁻¹ * ·)))) by simp

@[simp] theorem stdRho_apply (x c s) : (stdRho V k x c).1 s = V.ρ x (c.1 (s.map (x⁻¹ * ·))) := rfl

variable {V} in
def stdMap (φ : V ⟶ W) : (stdRho V k).IntertwiningMap (stdRho W k) :=
  ⟨(φ.hom.toLinearMap.compLeft _).restrict fun c (h : IsStd V k c) => ⟨fun s l => by simp [h.len s l], fun Y _ l => (h.lc Y l).comp φ.hom,
    h.sm.mono fun _ e s => by simp [e, Rep.hom_comm_apply]⟩, fun _ => LinearMap.ext fun _ => Subtype.ext (funext fun _ => Rep.hom_comm_apply φ _ _)⟩

@[reducible] def std : Rep.{0} R G ⥤ Rep.{0} R G where
  obj V := .of (stdRho V k)
  map φ := Rep.ofHom (stdMap k φ)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (std k : Rep.{0} R G ⥤ _).Additive := ⟨rfl⟩
instance : (std k : Rep.{0} R G ⥤ _).Linear R := ⟨fun _ _ => rfl⟩

variable {V k} in
theorem std_ext {φ ψ : W ⟶ (std k).obj V} (h : ∀ w s, (φ.hom w).1 s = (ψ.hom w).1 s) : φ = ψ := by ext w s; exact h w s

theorem lin_cob {I : Type} (f : M →ₗ[R] N) (c : List I → M) (s) : f (cob c s) = cob (fun t => f (c t)) s := by rw [map_cob]

def cobMap : (stdRho V k).IntertwiningMap (stdRho V (k + 1)) :=
  ⟨⟨⟨fun c => ⟨cob c.1, fun s l => (ArtinSoluble.Z.K.cob_congr fun t _ e => IsStd.len c.2 t (by omega)).trans ArtinSoluble.Z.K.cob_zero, (IsStd.lc c.2).cob,
      (IsStd.sm c.2).mono fun g e s => by simp only [cob_map, lin_cob, e]⟩, fun _ _ => Subtype.ext (funext fun _ => ArtinSoluble.Z.K.cob_add)⟩,
    fun r c => Subtype.ext (funext fun s => (lin_cob (r • LinearMap.id (R := R)) c.1 s).symm)⟩,
    fun g => LinearMap.ext fun c => Subtype.ext <| funext fun s => show cob _ s = V.ρ g (cob c.1 (s.map _)) by rw [cob_map, lin_cob]; rfl⟩

def dS : (std k : Rep.{0} R G ⥤ _) ⟶ std (k + 1) :=
  ⟨fun V => Rep.ofHom (cobMap V k), fun _ _ φ => std_ext fun c s => (lin_cob φ.hom.toLinearMap c.1 s).symm⟩

@[simp] theorem standardDifferential_apply (c s) : (((dS k).app V).hom c).1 s = cob c.1 s := rfl
theorem dS_comp_dS_eq_zero : (dS k).app V ≫ (dS (k + 1)).app V = 0 := std_ext fun _ _ => ArtinSoluble.Z.K.cob_cob

def evS : (std 0 : Rep.{0} R G ⥤ _) ⟶ 𝟭 _ := ⟨fun V => Rep.ofHom (σ := V.ρ) ⟨.proj [] ∘ₗ (stdSub V 0).subtype, fun _ => rfl⟩, fun _ _ _ => rfl⟩

theorem contr_std {U : Subgroup G} (o : IsOpen (U : Set G)) (cp : IsCompact (U : Set G)) :
    Contr ((dS k).app V).hom.toLinearMap ((dS (k + 1)).app V).hom.toLinearMap := by
  obtain ⟨r, mem, eqv⟩ := ArtinAllFields.Cx.StandardResolution₂.exists_retract U o
  have lin : ∀ {M : Type} [AddCommGroup M] [Module R M] (f : M →ₗ[R] V) (c : List G → M) s,
      f (ArtinSoluble.Z.K.prism r id c s) = ArtinSoluble.Z.K.prism r id (fun t => f (c t)) s := fun f c s => by
    induction s generalizing c <;> simp [ArtinSoluble.Z.K.prism, *]
  have : ∀ k, ∃ h : stdSub V (k + 1) →ₗ[R] stdSub V k, ∀ c, (h c).1 = con 1 r id c.1 := fun k => by
    obtain ⟨L, hL⟩ : ∃ L : (List G → V) →ₗ[R] List G → V, ∀ c, L c = con 1 r id c :=
      ⟨.pi (con 1 r id fun t => LinearMap.proj (R := R) (φ := fun _ => V) t), fun c => funext fun s =>
        congrArg (_ + ·) (lin (LinearMap.applyₗ (R := R) c) _ s)⟩
    refine ⟨L.restrict fun c (h : IsStd _ _ c) => ?_, fun c => hL _⟩
    rw [hL]
    refine ⟨fun s l => con_mem (S := (⊥ : AddSubgroup V)) fun t e => h.len t (by omega), h.lc.con 1 r (.id _), ?_⟩
    filter_upwards [h.sm, h.lc.uniform cp 1 k, o.mem_nhds (one_mem _)] with g a b m s
    rw [con, con, ArtinAllFields.Cx.StandardResolution₂.prism_map r id (g * ·) (eqv g m) fun _ => rfl]
    simp only [a, map_add, lin, add_left_inj]
    by_cases l : s.length = k
    · rw [← b ((s.map (g * ·)).map r) (by simpa) (List.forall_mem_map.2 fun _ _ => mem _), ← a (1 :: _)]
      simp only [List.map_cons, mul_one, List.map_map, Function.comp_def, eqv g m]
    · rw [h.len _ (by simpa), h.len _ (by simpa), map_zero]
  choose h e using this
  refine ⟨h k, h _, fun c => Subtype.ext (funext fun s => ?_)⟩
  show cob (h k c).1 s + (h _ _).1 s = _
  rw [e, e]
  show cob (fun s => _ + _) s + (cob c.1 _ + ArtinSoluble.Z.K.prism r id (cob c.1) s) = _
  rw [ArtinSoluble.Z.K.cob_add, ArtinSoluble.Z.K.cob_prism, ArtinSoluble.Z.K.cob_cons, cob_map, List.map_id]; abel
end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
