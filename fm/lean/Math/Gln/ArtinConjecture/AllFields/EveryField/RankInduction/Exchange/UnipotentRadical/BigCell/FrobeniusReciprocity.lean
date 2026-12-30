import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.StandardResolution
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.CompactSection
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.BigCellCochains
open CategoryTheory Topology Filter Function Sh _root_.ArtinAllFields.Cx
open StandardResolution₂ (LC)
variable {R G H Y D : Type} [CommRing R] [TopologicalSpace G] [TopologicalSpace Y]

theorem lc_fam {C : Set G} (c : IsCompact C) {F : Y → G → D} (lc : IsLocallyConstant (uncurry F))
    (det : ∀ a, ∃ b ∈ C, ∀ y z, F y b = F z b → F y a = F z a) : IsLocallyConstant F := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => (c.eventually_forall_of_forall_eventually (P := fun y a => F y a = F z a) fun a _ => ?_).mono
    fun y h => funext fun a => let ⟨b, m, k⟩ := det a; k y z (h b m)
  filter_upwards [lc.eventually_eq (z, a), (lc.comp_continuous ((continuous_const (y := z)).prodMk continuous_snd)).eventually_eq (z, a)] with _ x y using x.trans y.symm

variable [Group G] [IsTopologicalGroup G] [Group H] (𝔅 : Set (G × H × R)) {V : Rep.{0} R G} {π : Rep.{0} R H} {k : ℕ}

def Cpt : Prop := ∃ C, IsCompact C ∧ ∀ a, ∃ b ∈ 𝔅, a * b.1 ∈ C

variable (k) in
structure IsCoch (φ : V →ₗ[R] List G → π) : Prop where
  len : ∀ f s, s.length ≠ k → φ f s = 0
  lc : ∀ f, LC (φ f)
  eqv : ∀ b ∈ 𝔅, ∀ f s, φ (V.ρ b.1 f) (List.map (b.1 * ·) s) = b.2.2 • π.ρ b.2.1 (φ f s)

variable {𝔅}

theorem lc_act (h : IsSmoothRep V) {g : Y → G} (c : Continuous g) {f : Y → V} (l : IsLocallyConstant f) : IsLocallyConstant fun y => V.ρ (g y) (f y) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
  have t : Tendsto ((g z)⁻¹ * g ·) (𝓝 z) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [t.eventually (h (f z)), l.eventually_eq z] with y a b
  simpa [b] using congrArg (V.ρ (g z)) a

variable (𝔅 π) in
theorem isSm_ind₂ : IsSmoothRep ((ind 𝔅).obj π) := fun f => ((continuous_inv.tendsto' 1 1 inv_one).eventually f.2.2.1).mono fun _ h => Subtype.ext (funext h)

theorem lc_val (f : indSub 𝔅 π) : IsLocallyConstant f.1 := Ind.lc_of_smooth f.2.2.1

def atOne (Φ : V ⟶ (std k).obj ((ind 𝔅).obj π)) : V →ₗ[R] List G → π :=
  (LinearMap.proj 1 ∘ₗ (indSub 𝔅 π).subtype).compLeft _ ∘ₗ (stdSub ((ind 𝔅).obj π) k).subtype ∘ₗ Φ.hom.toLinearMap

theorem eq_atOne (Φ : V ⟶ (std k).obj ((ind 𝔅).obj π)) (f s a) : ((Φ.hom f).1 s).1 a = atOne Φ (V.ρ a⁻¹ f) (s.map (a⁻¹ * ·)) := by
  change _ = ((Φ.hom _).1 _).1 1
  rw [Rep.hom_comm_apply]; simp

theorem atOne_ext {Φ Ψ : V ⟶ (std k).obj ((ind 𝔅).obj π)} (h : ∀ f s, atOne Φ f s = atOne Ψ f s) : Φ = Ψ :=
  std_ext fun f s => Subtype.ext <| funext fun a => by rw [eq_atOne, eq_atOne, h]

theorem atOne_standardDifferential (Φ : V ⟶ (std k).obj ((ind 𝔅).obj π)) (f s) : atOne (Φ ≫ (dS k).app _) f s = ArtinSoluble.Z.K.cob (atOne Φ f) s :=
  lin_cob (LinearMap.proj 1 ∘ₗ (indSub 𝔅 π).subtype) (Φ.hom f).1 s

theorem isCoch_atOne (Φ : V ⟶ (std k).obj ((ind 𝔅).obj π)) : IsCoch 𝔅 k (atOne Φ) where
  len f s l := congrArg (·.1 1) (IsStd.len (Φ.hom f).2 s l)
  lc f Y _ l := (IsStd.lc (Φ.hom f).2 Y l).comp (·.1 1)
  eqv b m f s := (((Φ.hom _).1 _).2.1 b m 1).symm.trans (by rw [eq_atOne]; simp)

namespace Cpt
variable (h : Cpt 𝔅)
include h

theorem lc {F : Y → G → π} (e : ∀ y, ∀ b ∈ 𝔅, ∀ a, b.2.2 • π.ρ b.2.1 (F y (a * b.1)) = F y a) (lc : IsLocallyConstant (uncurry F)) : IsLocallyConstant F :=
  let ⟨_, c, h⟩ := h
  lc_fam c lc fun a => let ⟨b, m, k⟩ := h a; ⟨_, k, fun y z x => by rw [← e y b m a, x, e z b m]⟩

theorem mem {f : G → π} (e : ∀ b ∈ 𝔅, ∀ a, b.2.2 • π.ρ b.2.1 (f (a * b.1)) = f a) (lc : IsLocallyConstant f) : f ∈ indSub 𝔅 π :=
  ⟨e, by simpa [funext_iff] using (h.lc (F := fun x a => f (x * a)) (fun x b m a => by rw [← mul_assoc, e b m]) (lc.comp_continuous continuous_mul)).eventually_eq 1,
    Exists.imp (fun _ h => ⟨h.1, fun a n => let ⟨b, m, k⟩ := h.2 a; (n b m k).elim⟩) h⟩

theorem diag {F : G → indSub 𝔅 π} (e : ∀ b ∈ 𝔅, ∀ a, F (a * b.1) = F a) (lc : IsLocallyConstant F) : (fun a => (F a).1 a) ∈ indSub 𝔅 π :=
  h.mem (fun b m a => by rw [e b m, (F a).2.1 b m]) (Par.lc_apply (F := fun a (f : indSub 𝔅 π) => f.1 a) lc_val lc)

theorem frob (sm : IsSmoothRep V) {φ : V →ₗ[R] List G → π} (co : IsCoch 𝔅 k φ) : ∃ Φ : V ⟶ (std k).obj ((ind 𝔅).obj π), atOne Φ = φ := by
  let F (f : V) (s : List G) (a : G) := φ (V.ρ a⁻¹ f) (s.map (a⁻¹ * ·))
  have e (f s) : ∀ b ∈ 𝔅, ∀ a, b.2.2 • π.ρ b.2.1 (F f s (a * b.1)) = F f s a := fun b m a => (co.eqv b m _ _).symm.trans (by simp [F])
  have j (f) (Y : Type) [TopologicalSpace Y] (l : List C(Y, G)) : IsLocallyConstant fun z : Y × G => F f (l.map (· z.1)) z.2 := by
    simpa [F, comp_def] using Par.lc_apply (fun f => co.lc f (Y × G) (l.map fun x => ⟨fun z => z.2⁻¹ * x z.1, by fun_prop⟩)) (lc_act sm continuous_snd.inv (.const f))
  let F' (f s) : (ind 𝔅).obj π := ⟨F f s, h.mem (e f s) (by simpa [comp_def] using (j f Unit (s.map (.const _))).comp_continuous (Continuous.prodMk_right ()))⟩
  have st (f) : IsStd _ k (F' f) := ⟨fun s l => Subtype.ext (funext fun a => co.len _ _ (by simpa)),
    fun Y _ l => IsLocallyConstant.desc _ Subtype.val (h.lc (fun _ => e f _) (j f Y l)) Subtype.val_injective,
    (sm f).mono fun g x s => Subtype.ext (funext fun a => by simp [F', F, x])⟩
  refine ⟨Rep.ofHom (ρ := V.ρ) ⟨⟨⟨fun f => ⟨F' f, st f⟩, fun f g => ?_⟩, fun r f => ?_⟩, fun g => ?_⟩, ?_⟩
  · ext s a; simp [F', F]
  · ext s a; simp [F', F]
  · ext f s a; simp [F', F]
  · ext f s; change F f s 1 = _; simp [F]

end Cpt

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K) (T : Set (Pl K)) [Algebra ℤ_[p] R] (δ : Fin N → (Af K)ˣ →* Rˣ)

theorem cpt_par {B : Blk N M K} (fin : B.V.Finite) : Cpt (parRel X T δ B) := by
  refine ⟨cong 1 K N, Lc.isCompact_cong, fun a => ?_⟩
  obtain ⟨b, m, k⟩ := BorelIwasawa.iwasawa a
  obtain ⟨g, t, h⟩ := Par.exists_tri X fin (Par.borel_le_parabolic (BorelIwasawa.part_mem_borel m T))
  exact ⟨_, (Par.mem_rel fin).2 ⟨t, h, rfl⟩, k⟩

theorem cpt_ps : Cpt (psRel X T δ) := Exists.imp (fun _ h => ⟨h.1, fun a => let ⟨b, ⟨t, x, _⟩, k⟩ := h.2 a; ⟨(b.1, (), _), ⟨t, Par.noBlk_tri.1 x, rfl⟩, k⟩⟩)
  (cpt_par X T δ (B := Par.noBlk N K) Set.finite_empty)

theorem exists_retr (Q : Subgroup (GA K N)) (cl : IsClosed (Q : Set (GA K N))) : ∃ r : C(GA K N, Q), ∀ (q : Q) a, r (q * a) = q * r a := by
  obtain ⟨σ, s⟩ := BorelIwasawa.tower.exists_sec cl
  exact ⟨⟨fun a => ⟨a * σ a⁻¹, by simpa using inv_mem (s.mem a⁻¹)⟩, by have := s.cont; fun_prop⟩,
    fun q a => Subtype.ext (by simp [s.inv _ _ (inv_mem q.2), mul_assoc])⟩

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.BigCellCochains
